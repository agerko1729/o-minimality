# Reproducing the compact-family proof

The three [closed results](../papers/speissegger/compact/targets.txt) have one expected export on Windows and Linux. From the root of this checkout run

```sh
python scripts/check_extensions.py compact-speissegger --dry-run --expect-release
python scripts/check_extensions.py compact-speissegger --replay --expect-release
```

The [current receipt](receipts/2026-12-22-r3/exports.sha256) requires SHA-256 `e1a8c7fa011fc19b922d31315ede6bcfd197d3dc3ec0dafb682a9ad7f121ed44`. This is the digest from the [clean Linux job at 923c1cc](https://github.com/agerko1729/o-minimality/actions/runs/51019677502/job/157516245207). The Windows experiment below reproduced that job's byte count and digest with the same Lean 4.35.0 compiler revision, `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

## Why the cached build differed

A Windows import path supplied an older private proof from a separate build of the correspondence project. In [`Speissegger.Subanalytic.Gap.collect`](../papers/speissegger/lean/Speissegger/Subanalytic/Scales.lean#L60-L74), four conditional rewrites now use `ite_eq_left` and `ite_eq_right`. The cached proof used the deprecated aliases `if_pos` and `if_neg`. Those aliases themselves use `ite_eq_left` and `ite_eq_right`. Thus both underlying declarations were present in both dependency graphs. Only the aliases were extra.

The theorem type and public interface were unchanged. Lean stores the proof in `Scales.olean.private`. Checking the Git sources or even the bytes of `Scales.olean` alone cannot establish which proof was loaded.

| Build | Declarations visited by the audit | Bytes exported | SHA-256 prefix |
| --- | ---: | ---: | --- |
| Cached Windows build in [edition 2](receipts/2026-12-21-r2/exports.sha256) | 117,433 | 1,437,477,302 | `bda7c3c28b9f` |
| Linux, fresh checkout | 117,431 | 1,437,475,259 | `e1a8c7fa011f` |
| Windows, replacing only `Scales.olean.private` | 117,431 | 1,437,475,259 | `e1a8c7fa011f` |

## How the cause was isolated

1. Compare the two Windows builds. All 502 public project objects agreed. Two private objects differed, `Speissegger.Scalar.Split` and `Speissegger.Subanalytic.Scales`.
2. Record each name reached by the [private import audit](../scripts/AuditAdditions.lean), its direct dependencies from `getUsedConstantsAsSet` and the expression hashes of its type and value. The old graph alone contained `if_pos` and `if_neg`. Among the 117,431 common names, all type hashes agreed. Only `Gap.collect` changed its value hash or direct edges.
3. Hold the compiler, import path order, all other objects, exporter and three targets fixed. In a copy of the old project tree replace just the private Scales object with a local rebuild from the tracked source. This accounts for the entire 2,043-byte difference. Replacing the private Split object as well gave the same digest.
4. In a scratch copy of the source, revert only the four conditional rewrites on lines 60, 61, 65 and 74 to the aliases and compile with deprecation warnings allowed. This recreated the old private file byte for byte. The public and server files matched those from the tracked source in both runs.

| Windows file | SHA-256 |
| --- | --- |
| Tracked `Scales.lean` | `cc1773fe55b6509f178436c320f654bcc444b9e93d077a2b8c91ef6f712952d3` |
| Public `Scales.olean`, both builds | `802a82006fd3bd8e0502ea7f3c2f2143acb8888a37a0a362a10dc1949b7b9c84` |
| Private proof, cached and recreated | `e12ae15f8ef97b2233102bc996a04285c4b0c1d86cd98fdac5e362b4a6fb4676` |
| Private proof, rebuilt from tracked source | `de7ee326e50e979825850a7388cca493be058f1a1ddd193499d8019b91cfc72d` |

The object hashes describe this experiment. The portable check compares the complete export. Both variants were accepted by Lean with the same named types and axiom policy. This diagnosis is specific to the compact export. It says nothing about the cause of a different digest in another library.

## Recovery

The compact-family, cyclicity and analytic line-field commands discard inherited `LEAN_PATH` and `LEAN_SRC_PATH`. Their audit checks the direct dependencies of the loaded `Gap.collect` proof before exporting. If it fails, the error identifies the private file in use. Check that Lake is using this checkout. Move the affected module's generated `Scales.olean*` and `Scales.trace` files out of that build directory. Leave the source and unrelated builds alone. Set `LAKE_NO_CACHE=true` and `LAKE_ARTIFACT_CACHE=false` in the environment, then rerun the compact command above. Lake can reuse the other imports.

Alternatively, in a fresh clone with no local builds, select just this proof and disable caches through the headline driver.

```sh
python scripts/check_headlines.py speissegger --only compact-speissegger --fresh
```

The guard detects the known stale body. The kernel replay checks validity. The digest comparison checks the complete stream against the edition. None of these is a substitute for reading the mathematical statement.
