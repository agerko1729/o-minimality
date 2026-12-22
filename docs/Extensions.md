# Supplementary Lean proofs

[Find the statement, commands and recorded digest for a claim](Claims.md).
For the endpoint language, finite height, vertex limit, generated
exponential filtration, individual Rolle leaves or Legendre oval,
choose an [individual replay command](Claims.md#individual-replay-commands).
The two standalone challenge proofs use their own environments.

The [earlier main branch](https://github.com/agerko1729/o-minimality/tree/8627cd3d7ae71fcc03dc6842a45222d7d98880f3)
already contained proofs of the main results on Dulac maps,
correspondence maps and Kneser’s tetration. The LN-exponential
proof was on a [separate branch](https://github.com/agerko1729/o-minimality/tree/fda4407556d02f19a08ecd7e69783d25ca8f55a1).
The supplements extended those results, proved the general
LN–Pfaffian theorem and established the period results listed
below. The original verification records describe the scope
of the earlier proofs.

## Where to start

| Paper | Result | Statement |
| --- | --- | --- |
| Dulac, Theorem 8.2 | Definability of prescribed transitions and actual sector first hits without the resolution hypothesis | [AnalyticChartClaims](../papers/dulac/formal/SaddleCheck.lean) |
| Correspondence maps, Appendix B | Uniform strata, outgoing cells, joint progression, local endpoint equations and semialgebraic polynomial sections | [Extensions.Claims](../papers/speissegger/formal/ExtensionsQuestion.lean) |
| Kneser, §9 | Identification of the translated logarithmic cells, normalized Abel coordinate and inverse with the released function | [Identification](../papers/kneser/formal/KneserHistoryQuestion.lean) · [Proof guide](../papers/kneser/formal/README.md) |
| LN and Pfaffian structures, Theorem 1.1 | Sharp cell decomposition and component bounds for analytic Pfaffian extensions with simultaneous original charges | [OriginalClaims](../SharpPfaffian/Pfaffian/Original.lean) · [Proof guide and verification](SharpPfaffian.md) |
| LN and Pfaffian structures, §A.6 | Scalar intersection bound from the full rule graph and failure of a uniform bound from a fixed local restriction | [Charged intersections](../papers/sharp-ln/formal/ChargedCrossings.lean) · [ChargeObstruction](../papers/sharp-ln/formal/PfaffianCharge.lean) |
| Algebraic periods, Theorem 1.1 | Effective sharpness and cell decomposition for geometric scalar periods. Uniform bounds for the three explicit presentations and absolutely convergent integrals of real-valued semialgebraic functions | [Theorem](../papers/sharp-periods/formal/PeriodTheorem11.lean) · [Proof guide](../papers/sharp-periods/formal/README.md) · [Verification](SharpPeriods.md) |

The [period proof](SharpPeriods.md#geometric-periods) constructs a
regular algebraic realization of the rational perverse system on
each smooth stratum. It proves independence from the choice of
regular realization. For [mixed Hodge data](SharpPeriods.md#mixed-hodge-data)
on the Betti fibers it proves an equivalence of categories and
characterizes algebraization by a test on meromorphic arcs.
The [intrinsic filtrations](SharpPeriods.md#intrinsic-filtrations)
are proved to be mixed on every closed curve pair. In relative
degree one of arbitrary pairs there is an exact rank criterion.
[Boundary admissibility](SharpPeriods.md#boundary-admissibility)
is proved for specified families and characterized on meromorphic
discs for accepted systems on smooth strata. Saito’s general category and mixed direct-image theorem
remain outside the formalization.

The Pfaffian and period proofs both use the [LN-exponential theorem](SharpLN.md)
in the root Lake project. A [joint theorem](SharpPeriods.md#triangular-systems-over-periods)
adjoins finite triangular systems to the geometric period language
while retaining the graph bounds in the sharp base filtration.

## Checks added in the review

The [21 December 2026 review](receipts/e59218c/checks.md) gives a separate
verification record for the five manuscripts. To rebuild the additional
statements and replay their proof terms, run

```sh
python scripts/check_extensions.py reviews --replay
```

Use an individual group such as `review-kneser` in place of
`reviews` to check just one paper. The elliptic example imports
the entire proof of the scalar period theorem. The target lists live
under each paper's `checks/` directory. The separate group
`example-periods` checks the [marked logarithm](../papers/sharp-periods/examples/MarkedLogExample.lean).
The dated export checksums identify proof streams only.

## Choosing a baseline

Each [receipt](receipts/) is labeled by source revision or review edition.
The [edition record](receipts/2026-12-22-r3/checks.md) identifies the
new runs and the proof hashes carried over from earlier checks.
The smaller `sharp-periods` export is in [`dd852f7`](receipts/dd852f7/exports.sha256).
The expanded export is in [`e59218c`](receipts/e59218c/exports.sha256).
Both were written to `.lake/sharp-periods.ndjson` in their respective runs.
Select the receipt appropriate to the source and the target list. Selecting
an older baseline does not change the checked-out sources.

```sh
python scripts/check_extensions.py sharp-periods --dry-run --expect-release e59218c
python scripts/check_extensions.py sharp-periods --replay --expect-release e59218c
```

Without a revision argument, `--expect-release` uses the
[default receipt](Claims.md#supplement-commands). The driver checks the
export before and after replay. It reports kernel acceptance and agreement
with the expected bytes separately. A kernel can accept a valid proof of
a different proposition under the same name. A digest mismatch fails the
release check even when the kernels accept. Investigate differences in
definitions, compiler, export order and line endings before drawing a
mathematical conclusion. The two standalone commands compare specifications
compiled separately from the proof.

## Rebuild and replay

Run from the repository root with Git, Python 3.11 or later, the
[Lean toolchain](../lean-toolchain) and the [pinned dependencies](../lake-manifest.json).
The first build may take substantial time and disk space.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean SharpLNAudit.lean
python scripts/check_extensions.py original-supplements --replay
```

The older spelling `all` is an alias. To check just one group,
replace `original-supplements` with `periods`, `kneser`,
`speissegger`, `sharp-ln`, `sharp-periods` or `pfaffian`.

The [build script](../scripts/check_extensions.py) generates group-specific
Lake configurations in `.lake/`. For the correspondence groups it checks the
visible Lean files against the frozen submission, allowing just the Git
URL change in the two Lake files. The group `compact-speissegger`
builds three [compact analytic family theorems](../papers/speissegger/compact/CompactQuestion.lean).
For the [local cycle bounds and conditional line-field proof](../papers/speissegger/cyclicity/targets.txt)
use `cyclicity-speissegger`. The full [global line-field result](../papers/speissegger/analytic-lines/LineQuestion.lean)
is in `lines-speissegger`. Those three groups use the same [private proof check](CompactExport.md).
The [orientation theorem](../papers/speissegger/orientation/targets.txt) has its own group,
`orientation-speissegger`. It imports the line-field definitions and can be replayed without
the analytic orbit bound.
The older `speissegger` group includes both the chart files under
`papers/dulac/formal` and the correspondence supplements.
 SharpLN is available in the checkout. Its original sources
were merged from `fda4407` and use the root toolchain and dependency manifest.

Each command builds the entry module and runs the
[dependency audit](../scripts/AuditAdditions.lean). The audit requires
every supplementary module for the group to be imported and every named
target to be a theorem. A second name on a target line specifies the
name of the closed proposition required as its type. A change
inside the definition of that proposition would preserve the name.
The audit follows the types and bodies of all supplementary
declarations, including private ones. It permits only `propext`,
`Classical.choice` and `Quot.sound` as axioms. It also excludes the
three final Hilbert16 cycle theorems and the two final Dulac cycle
bounds.

With `--replay` the script exports the listed theorems and their
dependencies to `.lake/<group>.ndjson`. It checks that the stream
contains each requested proof body, with the specified closed type
where one is listed, and only allowed axioms. It then invokes
`leanchecker --from-export`. A failing build, audit or replay
stops the command. With no replay option, only the build and audit run.

To reproduce the three-kernel check, install compatible `lean4lean`
and `nanoda_bin` executables on the search path and run

```sh
python scripts/check_extensions.py pfaffian --three-kernels
python scripts/check_extensions.py sharp-periods --three-kernels
```

This option includes the default Lean replay and runs both external
checkers on the same file. Both replay options compare the SHA-256
of the file before and after the checks and print it on success.
The period export is over a gigabyte. A full rebuild and replay
can take hours.

After building these two groups, you can also recheck their entire
compiled environments, including imports outside the selected
theorems’ dependencies, in a fresh Lean kernel.

```sh
lake env leanchecker --fresh SharpPfaffian
lake -f .lake/sharp-periods.toml env leanchecker --fresh PeriodResults
```

Run the [driver tests](../scripts/test_check_extensions.py) with
`python -m unittest scripts.test_check_extensions`. They use small
sample streams to check rejection of missing bodies, changed theorem
types, unexpected axioms and changes during replay. They also check
that a kernel failure stops the driver. On Windows the script
passes the names through standard input to Python inside Lake's
environment. This keeps the long period target list intact within
the Windows command-line limit.

### Local verification on Windows

The [Pfaffian check](SharpPfaffian.md#verification) on 19 December
2026 and the [period check](SharpPeriods.md#verification) on
20 December used Lean 4.35.0. Git's ownership check prevented Lake
from loading a shared dependency checkout normally. All 13,350
tracked Lean source and configuration files across the 11
dependencies matched the pinned Git revisions, allowing for line
endings. Compiled dependencies were reused. Using the same
checkouts as local packages, Lake repeated the audits and
reproduced the exports from the direct Lean builds. The manifest
and Git trust settings were unchanged. The commands above describe
a rebuild from the pinned sources.

## Initial verification at `dd852f7`

The [Pfaffian audit](SharpPfaffian.md#verification) and the
[period audit](SharpPeriods.md#verification) record the subsequent checks.
The `sharp-periods` entry in the original checksum list below applies to
the smaller export at `dd852f7`. Use the
[current period checksum](periods-export.sha256) for the expanded target list.

The check on Windows used Lean 4.35.0 and the root dependencies at
`8627cd3`. The root `SharpPeriods` and Kneser commands above ran through
Lake. The larger projects used direct `lean -o` builds in import order
and the same audit, exporter and kernel replay commands. All new proof
modules compiled with `autoImplicit=false` and `warningAsError=true`.
The original sources generated some warnings
and Lake reported older import syntax in the Kneser project.

| Group and target list | New proof modules | Theorem targets | Declarations in new modules | Visited including dependencies |
| --- | ---: | ---: | ---: | ---: |
| [periods](period-targets.txt) | 7 | 12 | 287 | 51,468 |
| [kneser](../papers/kneser/formal/targets.txt) | 15 | 1 | 183 | 50,657 |
| [speissegger](../papers/speissegger/formal/targets.txt) | 36 | 19 | 399 | 119,444 |
| [sharp-ln](../papers/sharp-ln/formal/targets.txt) | 14 | 13 | 231 | 68,137 |
| [sharp-periods](../papers/sharp-periods/formal/targets.txt) | 15 | 30 | 558 | 68,763 |

The 75 targets include the pinned SharpLN theorem. Counts of visited
declarations overlap across groups. Four negative controls checked that
the audit rejects an unused private axiom, an incorrect expected type,
a missing target and an inductive type listed as a theorem.
Two further controls rejected an export missing the requested proof
body and an export containing an unapproved axiom.

The [SHA-256 list](extension-exports.sha256) identifies the five
proof streams checked here. Other environments may produce different
bytes. To compare exports in a POSIX shell, run
`sha256sum -c docs/extension-exports.sha256` from the root.

The [original root audit](Verification.md) passed with its recorded
counts. Re-exporting its 38 targets reproduced the release SHA-256
exactly and the default kernel accepted the export.

### Additional checkers

**Lean's default kernel, `lean4lean` and Nanoda accepted all five
exports.** Each checked the same bytes for a given group.
`con-ron --verified` also accepted `periods`, `kneser` and
`speissegger`. The two runs on exports using SharpLN were stopped
without a verdict after about 25 minutes. A progress trace for
`sharp-periods` narrowed the delay to `graph_piece`, `band_piece` and
`lift` in the pinned `SharpLN.Presentation.CompactInduction.Estimates`
namespace.

For a second replay, run `lean4lean --import .lake/<group>.ndjson`.
For a third, save the configuration below as `.lake/nanoda.json`,
change the export path to the desired group, and run
`nanoda_bin .lake/nanoda.json` from the root.

```json
{
  "use_stdin": false,
  "export_file_path": ".lake/speissegger.ndjson",
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 6,
  "nat_extension": true,
  "string_extension": true
}
```

## How the dynamics proofs fit together

The [saddle argument](../papers/dulac/formal/AnalyticSaddle.lean)
uses a small ball in the orbital chart. The chart bounds crossings and
the later sphere and plane results name the monotone passages in the
original expansion. This proves the topological saddle result at any
centre. It leaves the separate geometric resolution theorem untouched.

The [planar construction](../papers/speissegger/formal/FamilyPlanar.lean)
ranks finite boundary fibres, splits at changes of sign or tangency,
and refines vertical lines using closures in each parameter fibre.
Empty entries let one finite index set work for the whole family.
Membership and the transversality flags are jointly globally subanalytic.
Each specialized cell is also definable over the individual velocity graph.

On the sphere, the input graph need only be globally subanalytic **on
the sphere**. For tangent fields that are $C^1$ in phase, every regular
point, including the chart pole, has a unique outgoing cell.
[Forward and backward progression](../papers/speissegger/formal/JointQuestion.lean)
are jointly definable functions, with the default value recomputed for
each direction. Analytic fields retain the agreement with the maximal
leaf definition.

For the scalar equations in Theorem B, the
[endpoint result](../papers/speissegger/formal/WindowsQuestion.lean)
gives one jointly definable equation on a fibrewise open domain.
It is analytic in the endpoints and its last partial derivative is one.
The analytic phase region misses only a set with empty interior in each
fibre. This deduction uses the joint solution theorem. It leaves the
free intermediate labels of the archived proof unchanged.

The [section proof](../papers/speissegger/formal/SemialgebraicSections.lean)
uses [real Tarski–Seidenberg](../papers/speissegger/formal/SemialgebraicProjection.lean).
Semialgebraicity is generated by polynomial sign tests and Boolean
operations. Projection closure is proved. The equivalence with
ordered-field definability applies with coefficient variables free.
The [joint theorem](../papers/speissegger/formal/Extensions.lean)
uses the same germ radii and language for the earlier conclusions and
the new ones. Equality of the manuscript's and Lean's expansions
remains an open question.
