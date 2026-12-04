import { test } from "bun:test";
import { assertCancellationConforms } from "./assert-cli-trace.mts";
import { caseName } from "./warehouse-fixture.mts";

test(caseName, assertCancellationConforms);
