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

The [Linux workflow](../.github/workflows/headlines.yml) gives separate
runners to the standalone comparison and the two global bounds. To run
one locally use `speissegger --only sphere`, `speissegger --only compact-speissegger`
or `speissegger --only lines-speissegger`.
It runs on manual dispatch and future `review-*` tags. The
[edition 3 exception](receipts/2026-12-22-r3/checks.md) limits new checks
to affected results and preserves the edition 2 record for the rest.
For a manual GitHub run, select `sphere-supplements` for line fields,
orientation, cyclicity and the scalar window example, or
`review-speissegger` for the window alone. Select `mathematical-supplements`
for `EndpointExpansion`, `KneserFinite` and `LeafCosts` only.
Each job starts on a new
runner with build caches disabled. The headline driver writes a receipt.
The supplement steps report kernel results and digest comparisons directly
in the job log. Verify that all selected steps passed. A partial run or a timeout
does not certify the five results.

## What is checked

Omit the paper name for all rows, or supply one name such as `python scripts/check_headlines.py sharp-ln`. Every row uses Lean’s kernel.

| Paper argument | Selection | Additional kernel checks |
| --- | --- | --- |
| `dulac` | [Root audit](../Audit.lean) and [targets](targets.txt), including physical sector maps, connected returns and transition existence | None |
| `speissegger` | [Standalone comparison](../papers/speissegger/anc/check_methods.py), including the common theorem and orbit bound. The [compact vector-field](../papers/speissegger/compact/targets.txt) and [analytic singular line-field](../papers/speissegger/analytic-lines/targets.txt) results use the root project. | `con-ron` on the standalone proof |
| `kneser` | [Standalone comparison](../papers/kneser/lean/CrossCheck/crosscheck.py), including the isolated Kneser challenge and preservation for arbitrary solutions | `lean4lean` and `nanoda_bin` |
| `sharp-ln` | [Root audit](../SharpLNAudit.lean) and [targets](sharp-ln-targets.txt) for LN with exponentiation, then the [Pfaffian targets](pfaffian-targets.txt) including the input-cost comparison | None |
| `sharp-periods` | [ScopeCheck targets](../papers/sharp-periods/checks/targets.txt) including `SharpPeriods.theorem11` of type `SharpPeriods.Theorem11` | None |

The two standalone comparisons compile specifications separately. The Kneser package check restores two ignored helper files from the validated archive for the historical checksum tests. The two root audits select their export targets by name. The driver explicitly checks the required theorem names and, where specified, the literal proposition names. See the [claim guide](Claims.md) for proof scope, the full period supplement, additional checkers and mutation controls. Those extra checks are outside this command.

## Rechecking individual supplements

After the headline proofs the edition workflow also checks the
local cyclicity and orientation targets and the modules below.
To check one module separately, run the
[module driver](../scripts/check_modules.py) from the root.

~~~sh
python scripts/check_modules.py EndpointExpansion --dry-run
python scripts/check_modules.py EndpointExpansion --replay
~~~

See [all six commands and target lists](Claims.md#individual-replay-commands).
The driver builds the entry and its imports in the root project or
Kneser's separately pinned project. It audits local declarations
and their dependencies. With `--replay`, it exports the targets
and rechecks all reachable proof terms. Without that flag, it
submits each local module to `leanchecker` against trusted compiled
imports. For example, run
`python scripts/check_modules.py OvalBound --replay` for the
[Legendre oval](../papers/sharp-periods/formal/README.md#the-elliptic-integral).
The
[sphere groups](../papers/speissegger/README.md#repository-checks)
use full proof exports. Only the headline groups in the table are
included in the local headline driver and its JSON record.

## Results and limits

The driver prints the path to a new `.lake/headlines-…/run.log`. It writes `passed.json` there only after all selected groups succeed and the Git checkout is still clean at the same revision. The receipt records the paper groups, commands, toolchain, platform, target counts, file sizes and SHA-256 hashes of the log, manifests and exports. On failure, inspect the log and any standalone checker logs under the respective project’s `.lake`. Another run gets a new log directory. The standalone and supplement exports themselves use fixed paths, so preserve them with their receipt before rerunning if you need those bytes.

A successful run checks the newly generated proof terms. For both global bounds on the sphere it also requires the [published digests](Claims.md#supplement-commands). Run the [local cyclicity and orientation checks](../papers/speissegger/README.md#repository-checks) separately to export those targets. It cannot establish that the specifications capture the intended mathematics. For the other groups use the separate [release comparisons](Extensions.md#choosing-a-baseline) if byte identity matters.
