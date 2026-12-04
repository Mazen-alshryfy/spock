import { test } from "node:test";
import { assertCancellationConforms } from "./assert-cli-trace.mts";
import { caseName } from "./warehouse-fixture.mts";

test(caseName, assertCancellationConforms);
