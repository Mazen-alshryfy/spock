#!/usr/bin/env python3
"""looprun.py IN OUT: rewrite spock_gpu's straight-line `run_actions<Sink>` (one block per action,
each with its own fault handling and an inlined `sink.emit`) into one loop over the action
index with a `switch` dispatch, so the sink and fault code appear once. Asserts the blocks
are uniform but for the action index (and the last block's deadlock tail)."""
import re, sys
s = open(sys.argv[1]).read()
start = s.index("template <typename Sink>\ninline void run_actions(")
body_start = s.index("{", start) + 1
end = s.index("\n}\n", body_start)
body = s[body_start:end]
parts = re.split(r"\n    if \(!aborted\) \{", body)
head, blocks = parts[0], parts[1:]
n = len(blocks)
marker = "\n    sink.finish(flags, aborted);"
tail = blocks[-1][blocks[-1].index(marker):]
blocks[-1] = blocks[-1][:blocks[-1].index(marker)]
# Dead-end fault-check actions (they only raise faults) ignore `_fired`: their case returns false.
dead = ["(void)_fired;" in b for b in blocks]
norm = {re.sub(r"try_action_\d+\(", "try_action_K(", b) for b, d in zip(blocks, dead) if not d}
assert len(norm) == 1, f"{len(norm)} block shapes"
loop_blk = re.sub(r"try_action_\d+\(cur, next, flags, range_id\)", "dispatch_action(k, cur, next, flags, range_id)",
                  next(b for b, d in zip(blocks, dead) if not d))
cases = "\n".join(f"        case {i}u: " + (f"(void)try_action_{i}(cur, next, flags, range_id); return false;" if d
                   else f"return try_action_{i}(cur, next, flags, range_id);") for i, d in enumerate(dead))
dispatch = ("inline bool dispatch_action(uint k, thread const uint* cur, thread uint* next, thread uint& flags, thread uint& range_id) {\n"
            "    switch (k) {\n" + cases + "\n        default: return false;\n    }\n}\n\n")
new_body = head + f"\n    for (uint k = 0u; k < {n}u && !aborted; ++k) {{" + loop_blk + tail
with open(sys.argv[2], "w") as f:
    f.write(s[:start] + dispatch + s[start:body_start] + new_body + s[end:])
print(f"{sys.argv[2]}: {n} actions", file=sys.stderr)
