module

public import PeriodHodgeDecomposition.Graded
public import PeriodHodgeDecomposition.Bilinear
public import PeriodHodgeBundles

@[expose] public section

/-!
# Real polarized structures on the graded fibers of an algebraic bifiltration
-/

noncomputable section

open Set Filter Function Module Matrix SharpPeriods.Exponential
open scoped Classical Topology Matrix.Norms.Operator ComplexOrder

namespace SharpPeriods.Hodge.Decomposition

open AlgebraicGeometry AlgebraicBundle HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}
  {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {A : Hodge.Germs V} (C : Comparison A F) {l : ℕ} {depth : Fin l → ℕ}
  (B : Bifiltered F depth)

abbrev weight (x) (j : Fin (l+1)) := (B.W j).space C x
abbrev high (x) (i : Fin l) := weight C B x i.succ
abbrev sub (x) (i : Fin l) := (weight C B x i.castSucc).comap (high C B x i).subtype
abbrev gr (x) (i : Fin l) := high C B x i ⧸ sub C B x i

def classOf (x) (i : Fin l) (v : V x) : gr C B x i :=
  if h : v ∈ high C B x i then (sub C B x i).mkQ ⟨v,h⟩ else 0

theorem class_mem {x i v} (h : v ∈ high C B x i) :
    classOf C B x i v = (sub C B x i).mkQ ⟨v,h⟩ := dite_eq_left h

/-- Graded polarizability. The Hodge steps are the induced steps of
the algebraic filtration. Pairing a flat vector with the conjugate
of a second flat vector is locally constant. -/
structure Graded where
  first : ∀ x, weight C B x 0 = ⊥
  last : ∀ x, weight C B x (Fin.last l) = ⊤
  H : ∀ x i, HodgeStructure (gr C B x i) (depth i)
  induced : ∀ x i j, j ≤ depth i+1 → ∀ v : high C B x i,
    v.val ∈ (B.H i j).space C x ↔ (sub C B x i).mkQ v ∈ (H x i).pure.tail j
  flat : ∀ i x, ∀ a ∈ A x, ∀ b ∈ A x, a x ∈ high C B x i → b x ∈ high C B x i →
    ∀ᶠ y in 𝓝 x, (H y i).B ((H y i).conjugate (classOf C B y i (a y))) (classOf C B y i (b y)) =
      (H x i).B ((H x i).conjugate (classOf C B x i (a x))) (classOf C B x i (b x))

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

include C in
theorem finite (x : Schemes.Point X) : FiniteDimensional ℂ (V x) := by
  obtain ⟨D,hx,_⟩ := solutions F x univ_mem
  exact FiniteDimensional.of_surjective (HodgeBundles.Flat.evaluate C D x) (HodgeBundles.Flat.onto C D hx)

theorem increases (x) : Monotone (weight C B x) :=
  Fin.monotone_iff_le_succ.mpr fun i => Part.le_space C _ _ (B.increases i) x

theorem class_eq {x : Schemes.Point X} {i : Fin l} {v w : V x}
    (hv : v ∈ high C B x i) (h : v-w ∈ weight C B x i.castSucc) :
    classOf C B x i v = classOf C B x i w := by
  have hw : w ∈ high C B x i := by
    have ht : v-w ∈ high C B x i := Part.le_space C _ _ (B.increases i) x h
    simpa using (high C B x i).sub_mem hv ht
  rw [class_mem C B hv,class_mem C B hw]
  exact (Submodule.Quotient.eq _).mpr h

end SharpPeriods.Hodge.Decomposition
