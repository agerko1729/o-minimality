# Build and replay the five headline proofs

Start in a clean Git checkout. To run all five, use

```sh
python scripts/check_headlines.py
```

The [driver](../scripts/check_headlines.py) builds the selected Lean modules, audits their theorems, creates new exports and submits them to the kernels. It can reuse local Lake builds. A **dry run** shows the working directories, required targets, commands and omissions without running Git or Lean, downloading packages or writing a receipt.

```sh
python scripts/check_headlines.py --dry-run
python scripts/check_headlines.py sharp-periods --dry-run
```

## Starting without local builds

Install Python 3.11+, Git and the [pinned Lean 4.35.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.35.0). For example, with [elan](https://github.com/leanprover/elan), run `elan toolchain install leanprover/lean4:v4.35.0`. Use a fresh clone at the revision to be tested. Keep the lockfiles and source line endings intact. Network access is needed to fetch missing Git dependencies. Allow disk space for three Lake projects, their compiled dependencies and several gigabytes of exports.

```sh
python scripts/check_headlines.py --fresh
```

This refuses an existing `.lake` in the root or a selected standalone project. It disables Lake package and artifact caches and the Mathlib cache on update. It leaves existing directories alone. These checks concern the selected checkout. They cannot certify the state of the machine or that the compiler itself was built from source. For memory pressure set `LEAN_NUM_THREADS=2` in the environment.

The driver clears `LEAN_PATH` and `LEAN_SRC_PATH`, checks the Lean release commit and looks in the selected compiler’s `bin` directory first. The official [Linux x86-64 ZIP](https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.zip) includes Lake, `leanexport`, `leanchecker`, `con-ron`, `lean4lean` and `nanoda_bin`. If an executable is missing, install the full release for your platform or put the compatible tool on `PATH`. A missing checker stops the run.

The [manual Linux workflow](../.github/workflows/headlines.yml) splits the
sphere comparison and compact proof across two runners using
`speissegger --only sphere` and `speissegger --only compact-speissegger`.
All jobs start with `--fresh`. Read the run log and verify that each job
finished with a receipt at the same commit. A partial run or a timeout
does not certify the five results.

## What is checked

Omit the paper name for all rows, or supply one name such as `python scripts/check_headlines.py sharp-ln`. Every row uses Lean’s kernel.

| Paper argument | Selection | Additional kernel checks |
| --- | --- | --- |
| `dulac` | [Root audit](../Audit.lean) and [targets](targets.txt), including physical sector maps, connected returns and transition existence | None |
| `speissegger` | [Standalone comparison](../papers/speissegger/anc/check_methods.py), including the common theorem and orbit bound. The [compact-family results](../papers/speissegger/compact/targets.txt) use the root project. | `con-ron` on the standalone proof |
| `kneser` | [Standalone comparison](../papers/kneser/lean/CrossCheck/crosscheck.py), including the isolated Kneser challenge and preservation for arbitrary solutions | `lean4lean` and `nanoda_bin` |
| `sharp-ln` | [Root audit](../SharpLNAudit.lean) and [targets](sharp-ln-targets.txt) for LN with exponentiation, then the [Pfaffian targets](pfaffian-targets.txt) including the input-cost comparison | None |
| `sharp-periods` | [ScopeCheck targets](../papers/sharp-periods/checks/targets.txt) including `SharpPeriods.theorem11` of type `SharpPeriods.Theorem11` | None |

The two standalone comparisons compile specifications separately. The Kneser package check restores two ignored helper files from the validated archive for the historical checksum tests. The two root audits select their export targets by name. The driver explicitly checks the required theorem names and, where specified, the literal proposition names. See the [claim guide](Claims.md) for proof scope, the full period supplement, additional checkers and mutation controls. Those extra checks are outside this command.

## Results and limits

The driver prints the path to a new `.lake/headlines-…/run.log`. It writes `passed.json` there only after all selected groups succeed and the Git checkout is still clean at the same revision. The receipt records the paper groups, commands, toolchain, platform, target counts, file sizes and SHA-256 hashes of the log, manifests and exports. On failure, inspect the log and any standalone checker logs under the respective project’s `.lake`. Another run gets a new log directory. The standalone and supplement exports themselves use fixed paths, so preserve them with their receipt before rerunning if you need those bytes.

A successful run checks the newly generated proof terms. It does not compare their digests with a published receipt, check every supplement or establish that the specifications capture the intended mathematics. Use the separate [release comparisons](Extensions.md#choosing-a-baseline) if byte identity matters.
