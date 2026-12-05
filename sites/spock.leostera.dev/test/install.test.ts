import { expect, test } from 'bun:test';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const installer = resolve(import.meta.dir, '../public/install.sh');
const targets: Record<string, string> = {
  'darwin/arm64': 'aarch64-apple-darwin',
  'darwin/x64': 'x86_64-apple-darwin',
  'linux/arm64': 'aarch64-unknown-linux-musl',
  'linux/x64': 'x86_64-unknown-linux-musl',
};
const target = targets[`${process.platform}/${process.arch}`];

const cases = [
  { name: 'bare positional version, PATH entry present', args: ['0.13.0'], release: 'download/v0.13.0', path: 'alias', hint: false },
  { name: 'bare environment version, only a similarly named PATH entry', version: '0.13.0', release: 'download/v0.13.0', path: 'other', hint: true },
  { name: 'already tagged version', args: ['v0.13.0'], release: 'download/v0.13.0', path: 'exact', hint: false },
  { name: 'custom tag passes through unchanged', args: ['nightly-2026'], release: 'download/nightly-2026', path: 'exact', hint: false },
  { name: 'latest by default, PATH has no install directory', release: 'latest/download', path: 'none', hint: true },
] as const;

for (const scenario of cases) {
  test.skipIf(!target)(`installer: ${scenario.name}`, () => {
    const root = mkdtempSync(join(tmpdir(), 'spock-installer-'));
    try {
      const downloads = join(root, 'releases');
      const release = join(downloads, scenario.release);
      const archive = `spock-${target}.tar.gz`;
      const payload = '#!/bin/sh\nprintf "spock fixture\\n"\n';
      mkdirSync(release, { recursive: true });
      writeFileSync(join(root, 'spock'), payload);
      const packed = Bun.spawnSync(['tar', '-czf', join(release, archive), '-C', root, 'spock']);
      expect(packed.exitCode).toBe(0);
      const hash = createHash('sha256').update(readFileSync(join(release, archive))).digest('hex');
      writeFileSync(join(release, 'SHA256SUMS.txt'), `${hash}  ${archive}\n`);

      const dir = join(root, 'chosen bin');
      mkdirSync(dir);
      symlinkSync(dir, join(root, 'bin alias'));
      const entry = { alias: 'bin alias/', exact: dir, other: `${dir}-other`, none: '' }[scenario.path];
      const result = Bun.spawnSync(['/bin/sh', installer, ...('args' in scenario ? scenario.args : [])], {
        cwd: root,
        env: {
          HOME: root,
          TMPDIR: root,
          PATH: entry ? `${entry}:/usr/bin:/bin` : '/usr/bin:/bin',
          SPOCK_DOWNLOAD_URL: pathToFileURL(downloads).href,
          SPOCK_INSTALL_DIR: dir,
          ...('version' in scenario ? { SPOCK_VERSION: scenario.version } : {}),
        },
      });
      expect(result.stderr.toString()).toBe('');
      expect(result.exitCode).toBe(0);
      expect(result.stdout.toString()).toContain(`Installed spock fixture to ${join(dir, 'spock')}`);
      expect(result.stdout.toString().includes(`Add ${dir} to your PATH`)).toBe(scenario.hint);
      expect(readFileSync(join(dir, 'spock'), 'utf8')).toBe(payload);
    } finally {
      rmSync(root, { recursive: true, force: true });
    }
  });
}
