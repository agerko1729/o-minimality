# Global finiteness for analytic families on the sphere

[PDF](speissegger-arxiv.pdf) · [LaTeX](main.tex) · [Lean guide](#lean-entry-points) · [Review response](../../docs/ReviewResponse.md#correspondence-maps-germs-and-families) · [Verification and historical records](#verification-and-historical-records)

**One o-minimal expansion works throughout.** It contains the real field with restricted analytic functions and unrestricted exponentiation. A formula may use trajectory maps and almost regular germs together, with quantifiers and real parameters. Every set it defines on the line is a finite union of intervals and points.

## Results

* **[Corollary 1.1](speissegger-arxiv.pdf#page=1).** For a family of tangent fields on the sphere jointly analytic on a neighborhood of $K \times S^2$ with $K$ compact, one finite bound on the number of limit cycles works throughout $K$. The [proof](speissegger-arxiv.pdf#page=38) uses finitely many parameter boxes. The set $K$ need not be definable. This answers the question of [Ilyashenko, conclusion, p. 38](https://www.mathnet.ru/eng/rm2786) and [Ilyashenko and Yakovenko, Problem V](https://www.fieldsinstitute.ca/programs/scientific/08-09/o-minimal/geometry/Yakovenko.pdf#page=90). The bound depends on the family. [Gulkanov](https://arxiv.org/abs/2612.11525) obtains a perturbation-stable bound on an open dense class of smooth families. Corollary 1.1 uses no genericity assumption and asserts no such stability.
* **[Theorem D](speissegger-arxiv.pdf#page=1)** proves the [Global Finiteness Conjecture](https://www.wisdom.weizmann.ac.il/~yakov/ftpapers/Book/intro.pdf#page=6) for singular line fields on the sphere. The [Lean statement](analytic-lines/LineQuestion.lean) permits jointly analytic local generators on an arbitrary open cover. On each sphere the multipliers are continuous and nowhere zero on entire overlaps, even at singularities.
* **[Theorem E](speissegger-arxiv.pdf#page=1)** bounds whole cycles near any compact phase set for analytic vector fields on the sphere or in the plane. Isolation is tested in the original phase domain. Taking a single parameter and a limit periodic set gives the [Local Finiteness Conjecture](https://arxiv.org/pdf/math/0111053#page=7). See the [proofs of D and E](speissegger-arxiv.pdf#page=38).
* **Theorem A.** For analytic tangent fields on the sphere, the expansion defines the full geometric correspondences between the ends of trajectories in a cell. In analytic coordinates extending through the ends, it defines the scalar maps on sufficiently short one-sided intervals. It also defines a short representative of every almost regular germ. This addresses Speissegger's questions on [correspondences](https://math.mcmaster.ca/~speisseg/blog/?p=14380) and [germs](https://math.mcmaster.ca/~speisseg/blog/?p=14452). Oscillation at the far end of a scalar interval can prevent definability on the whole interval.
* **Theorem B.** For a globally subanalytic family $Y'=f(a,x,Y)$, the maximal solution graphs are jointly definable in the parameter $a$ and the initial point. Each phase domain must be open and the slope continuously differentiable in $(x,Y)$. No continuity in $a$ is required.
* **Theorem C.** At fixed polynomial degree, first returns to connected definable sections with any fixed number of ordered marks are jointly definable. First hits of another target are local to a prescribed oriented passage. Semialgebraic families of sections detect limit cycles by isolated fixed points of partial return maps in the common expansion. Arbitrarily many extra circuits can destroy joint definability. This is a local interpretation of [Speissegger's proposal](https://arxiv.org/abs/1804.03585).

[Kaiser, Rolin and Speissegger](https://doi.org/10.1515/crelle.2009.081) proposed a common expansion for transition maps. The [Dulac paper](../dulac/README.md) treats joint polynomial returns to connected targets. Section 1.1 identifies the inputs from that work and the [Hilbert16 exposition](https://hexagonmath.org/2612.02523v1). The paper gives no numerical limit-cycle bound as a function of degree.

[Proposition 10.2](speissegger-arxiv.pdf#page=40) gives a common Lipschitz bound for oriented parametrizations of cycles in one globally subanalytic family. If the cycles converge as sets, a subsequence of the parametrizations converges to a definable loop. The loop may retrace its path. The archived `LimitQuestion.Limits` treats supplied circuits and their subarcs. `LimitQuestion.PolynomialLimits` starts from orbit images of compactified polynomial fields. In the general case the paper chooses a least positive period. The written [counterexample](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/speissegger/ADVERSARIAL.md#would-one-jointly-smooth-family-suffice-in-proposition-102) shows why smooth dependence alone cannot guarantee the bound.

## Lean entry points

For the cycle bounds start with the first table below. For correspondence maps and almost regular germs start with [Speissegger’s two questions](anc/TwoConjectures.lean). Appendix B lists the claims checked by Lean. The [endpoint interpretation](../../docs/Proofs.md#which-endpoint-language) in §B.2 leaves equality of the two expansions open.

| Topic | Statement | Proof |
| --- | --- | --- |
| Simultaneous theorem | [Statement](anc/MethodsClaims.lean) | [Proof](anc/MethodsProof.lean) |
| Scalar initial value problems | [`InitialValue.Families`](#initial-value-question) | [Common theorem](anc/MethodsProof.lean) |
| Local cyclicity | [Compact products](cyclicity/CyclicityQuestion.lean) | [Local bounds](cyclicity/CyclicityLocal.lean) |
| Orienting generators | [Patch conditions](orientation/OrientationQuestion.lean) | [Sign choice on the sphere](orientation/OrientationProof.lean) |
| Singular line fields | [Analytic families](analytic-lines/LineQuestion.lean) | [Full bound](analytic-lines/LineProof.lean) |
| Counting after orientation | [Weighted generators](cyclicity/SignedQuestion.lean) | [Orbit and isolation equivalence](cyclicity/CyclicityProof.lean) |
| Compact analytic families | [Sphere and plane](compact/CompactQuestion.lean) | [Finite graph description](compact/CompactGraph.lean) · [Orbit bound](compact/CompactProof.lean) |
| Globally subanalytic families | [`Bounds.Claim`](anc/BoundQuestion.lean) · [Cycle count](#cycle-count) | [`Appendix.bounded`](anc/AppendixProof.lean) · [Counting](anc/BoundUniform.lean) |
| Puiseux reduction | [Cases](anc/PuiseuxQuestion.lean) · [Descent](anc/PuiseuxDescentQuestion.lean) | [Reduction](anc/PuiseuxReduction.lean) · [Fixed rectangle](anc/PuiseuxFixed.lean) |
| Separate rectangle theorem | [Statement](anc/PuiseuxStandaloneQuestion.lean) | [Proof](anc/PuiseuxStandalone.lean) |
| Polynomial sections | [Statement](anc/AlgebraicQuestion.lean) | [Proof](anc/AlgebraicProof.lean) |
| Stratification of one analytic field | [Statement](anc/StrataQuestion.lean) | [Proof](anc/StrataProof.lean) |
| Joint choice and progression | [Choice](formal/UniformQuestion.lean) · [Progression](formal/JointQuestion.lean) | [Choice](formal/UniformProof.lean) · [Progression](formal/JointProgression.lean) |
| Unique outgoing cell | [Statement](formal/OutgoingQuestion.lean) | [Analytic field](formal/Outgoing.lean) · [Smooth family](formal/OutgoingSmooth.lean) |
| Local equations for scalar endpoints | [Statement](formal/WindowsQuestion.lean) | [Proof](formal/WindowsProof.lean) · [Counterexample](checks/AnalyticWindow.lean) |
| Semialgebraic sections | [Statement](formal/ExtensionsQuestion.lean) | [Proof](formal/Extensions.lean) |

[AppendixClaims](anc/AppendixClaims.lean) includes the polycycle counterexamples. The turning argument for supplied stratifications (§6.3) is on paper.

### Initial value question

The [common theorem](anc/MethodsProof.lean) includes `InitialValue.Families` through [`Appendix.OriginalAt`](anc/AppendixClaims.lean). See the [question](lean/Speissegger/InitialValue/Question.lean) and [proof](lean/Speissegger/InitialValue.lean). `uIcc` is the closed interval between two abscissae in either order. The maximal interval is open. A solution's values outside it are immaterial.

<details>
<summary>Read the endpoint and maximality predicates in Lean</summary>

```lean
def Solves (D : Set Plane) (f : Plane → ℝ) (u : ℝ → ℝ) (s : ℝ) : Prop :=
  (s,u s) ∈ D ∧ HasDerivAt u (f (s,u s)) s

def Reaches (D : Set Plane) (f : Plane → ℝ) (x y : Plane) : Prop :=
  ∃ u : ℝ → ℝ, u x.1 = x.2 ∧ u y.1 = y.2 ∧ ∀ s ∈ uIcc x.1 y.1, Solves D f u s

def endpoints {A : Type} (D : Set (A × Plane)) (f : A × Plane → ℝ) :
    Set (A × Plane × Plane) :=
  {w | Reaches (fibre D w.1) (fun z => f (w.1,z)) w.2.1 w.2.2}

def Regular {A : Type} (D : Set (A × Plane)) (f : A × Plane → ℝ) : Prop :=
  ∀ a, IsOpen (fibre D a) ∧ ContDiffOn ℝ 1 (fun z => f (a,z)) (fibre D a)

/-- The interval is the full domain of the endpoint relation. Every
solution through the initial point agrees there and has smaller or
equal domain. Uniqueness concerns the function on this interval only. -/
def Maximal (D : Set Plane) (f : Plane → ℝ) (x : Plane) : Prop :=
  ∃ (S : Set ℝ) (u : ℝ → ℝ), IsOpen S ∧ S.OrdConnected ∧ x.1 ∈ S ∧ u x.1 = x.2 ∧
    (∀ s ∈ S, Solves D f u s) ∧
    (∀ s t, Reaches D f x (s,t) ↔ s ∈ S ∧ u s = t) ∧
    ∀ (J : Set ℝ) (v : ℝ → ℝ), J.OrdConnected → x.1 ∈ J → v x.1 = x.2 →
      (∀ s ∈ J, Solves D f v s) → J ⊆ S ∧ EqOn v u J

def Families (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (f : A × Plane → ℝ) D, Given restrictedField (graph D f) → Regular D f →
      Names L (endpoints D f) ∧
      ∀ a x, x ∈ fibre D a → Maximal (fibre D a) (fun z => f (a,z)) x
```

</details>

### Cycle count

[`Bounds.Claim`](anc/BoundQuestion.lean) uses extended cardinality. An infinite collection of isolated orbits cannot satisfy a finite bound. The proof [sums section bounds](anc/BoundProof.lean) obtained by counting isolated diagonal fixed points. The [compact-family statement](compact/CompactQuestion.lean) assumes joint analyticity at every point of the compact product. Its [proof](compact/CompactProof.lean) extends radially and describes the graphs by finitely many restricted analytic terms. The [phase hypotheses](lean/Speissegger/FamilyQuestion.lean) for the underlying family bound are separate. These [definitions](lean/Speissegger/CycleQuestion.lean) use an ambient open neighborhood and compare whole orbits contained in the phase set `M`.

<details>
<summary>Read periodicity and isolation in Lean</summary>

```lean
def Periodic (X : E → E) (C : Set E) : Prop :=
  ∃ η : ℝ → E, (∀ t, HasDerivAt η (X (η t)) t) ∧
    (∃ T > (0:ℝ), ∀ t, η (t+T) = η t) ∧ (∃ s t, η s ≠ η t) ∧ range η = C

def Orbit (M : Set E) (X : E → E) (C : Set E) := Periodic X C ∧ C ⊆ M

def LimitCycle (M : Set E) (X : E → E) (C : Set E) :=
  Orbit M X C ∧ ∃ U : Set E, IsOpen U ∧ C ⊆ U ∧
    ∀ D, Orbit M X D → D ⊆ U → D = C
```

</details>

## Rebuild and verify

### Paper

Run `pdflatex -no-shell-escape -halt-on-error main.tex` three times in `papers/speissegger`. The [arXiv ZIP](speissegger-arxiv.zip) contains the TeX and the standalone sources in `anc/`. See also the [submission metadata](metadata.txt).

From the repository root, use [the package check](checks/check_package.py) to compare the ZIP with the visible files, check the pinned proof payload and compare `TwoConjectures.lean` and the two excerpts above with their archived text. Use `--show` to read an embedded file directly. These comparisons require only Python and do not replay a proof.

~~~sh
python papers/speissegger/checks/check_package.py
python papers/speissegger/checks/check_package.py --show lean/Speissegger/InitialValue/Question.lean
~~~

Browse the [standalone sources](lean/Speissegger/) and the [Lake manifest](lean/lake-manifest.json). The ZIP contains the frozen JSON payload including the verification records. Only the Git URL for the pinned Dulac revision changes on extraction. Use `--show checks/third-party.txt` to read the archived notices. See [credits and licenses](../../CREDITS.md).

### Standalone Lean project

Use Git, Python 3.11+, Lean 4.35.0 with Lake, and the [export and replay tools](anc/README.txt). Start at the repository root. Extraction verifies the [submission ZIP](speissegger-arxiv.zip) and requires a fresh destination. Keep the extracted dependency pins and the adjacent files in `anc/`.

~~~sh
cd papers/speissegger/anc
python extract.py speissegger
cd speissegger/lean
python ../../check_sphere.py --dry-run
python ../../check_sphere.py
~~~

These commands verify the extracted sources, print all nine targets and replay
the four groups for Corollary 1.1 and Theorems D and E. For a single
group, use e.g. `python ../../check_sphere.py analytic-lines`. For the
maximal solutions, correspondence maps and germs, continue in the same directory.

~~~sh
lake build
python ../../check_methods.py --all-checkers
python ../../check_method_controls.py
~~~

The [replay script](anc/check_methods.py) compares 39 closed theorem types and audits 105 targets. The six checker modes share some code. All [six deliberately altered definitions](anc/check_method_controls.py) must fail comparison. The [ancillary guide](anc/README.txt) lists the permitted axioms, exclusions, tool versions and offline build steps.

### Repository checks

For the compact global bounds and the separate local and line-field results, run

~~~sh
python scripts/check_extensions.py compact-speissegger --replay --expect-release
python scripts/check_extensions.py lines-speissegger --replay --expect-release
python scripts/check_extensions.py cyclicity-speissegger --replay --expect-release
python scripts/check_extensions.py orientation-speissegger --replay --expect-release
~~~

To check the line-field result alone use `lines-speissegger`. Starting with the original patches, the proof constructs a [finite cover](analytic-lines/PatchCover.lean), [restricted-analytic formulas](analytic-lines/PatchGraph.lean) and [continuously differentiable fields](analytic-lines/PatchRegular.lean). The nonempty spherical slices are [connected caps](analytic-lines/PatchSigns.lean). A [double-cover argument](orientation/OrientationProof.lean) gives one choice of signs at each parameter. [Refinement](analytic-lines/PatchImages.lean) and [time change](cyclicity/CyclicityProof.lean) preserve periodic images and their isolation. The last two commands check the local vector-field bounds, the reduction for a given finite system and both orientation results separately.

The compact group requires the same digest on Linux and Windows. A mixed build can load a stale private proof even when the public objects agree. See [how to identify and rebuild the affected module](../../docs/CompactExport.md).

The modules in `formal/` and `checks/` are outside the ZIP. Return to the repository root with the [root dependencies](../../lake-manifest.json), `leanexport` and `leanchecker`.

~~~sh
python scripts/check_extensions.py speissegger --replay
python scripts/check_extensions.py review-speissegger --replay
~~~

The first command checks [joint stratification, progression, Tarski–Seidenberg and the other formal targets](formal/targets.txt). The second checks the [scalar endpoint counterexample](checks/targets.txt). Both replay the exports with Lean's kernel. See the [verification record](../../docs/receipts/e59218c/checks.md).

## Verification and historical records

- [Standalone verification record](verification.txt)
- [Kernel replay and scope of the compact-family proof](../../docs/receipts/2026-12-22-r3/checks.md)
- [Technical review response](../../docs/ReviewResponse.md#correspondence-maps-germs-and-families)
