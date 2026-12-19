module

public import PeriodClosedProjective.Atlas
public import PeriodClosedProjective.Choose
public import PeriodClosedProjective.ChartChange

@[expose] public section

/-!
# Standard smoothness on the inverse images of all projective chart intersections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Closed

open scoped BigOperators

open MvPolynomial Koszul AlgebraicGeometry CategoryTheory Algebra

variable {J ι K R : Type} [Field K] [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra K R]
  {𝒜 : ℕ → Submodule K R} [GradedRing 𝒜] {p : ι → R} (h : Proj.Standard K p 𝒜) (C : Cover K p)

def atlas : Atlas (Proj.atlas K C.new) (AlgebraicGeometry.Proj 𝒜) where
  inc := C.spec 𝒜 h
  immersion _ := inferInstance
  natural g := C.spec_res 𝒜 h _ g

section Opens

variable {Z : Scheme} (v : Z ⟶ AlgebraicGeometry.Proj 𝒜) [IsClosedImmersion v]
  (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))

theorem opens (S : Face C.Dim) :
    (((atlas h C).pullback v).inc S).opensRange = v ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (prodAt C.new S.val) := by
  rw [Atlas.opens]
  exact congrArg (fun U => v ⁻¹ᵁ U) (C.opensRange 𝒜 h S)

include u g in
theorem covers (x : Z) : ∃ i, x ∈ (((atlas h C).pullback v).inc (basic i)).opensRange := by
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ((C.covers_proj 𝒜 u g).ge (Set.mem_univ (v x)))
  exact ⟨i,by rw [opens,prod_basic]; exact hi⟩

def affineCover : Z.AffineOpenCover where
  I₀ := C.Dim
  X i := .of ((atlas h C).Rings v (basic i))
  f i := ((atlas h C).pullback v).inc (basic i)
  idx x := (covers h C v u g x).choose
  covers x := (covers h C v u g x).choose_spec

theorem intersections (S : Face C.Dim) : (((atlas h C).pullback v).inc S).opensRange =
    S.val.inf (fun i => (((atlas h C).pullback v).inc (basic i)).opensRange) := by
  have he (s : Finset C.Dim) : v ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (prodAt C.new s) =
      s.inf (fun i => (((atlas h C).pullback v).inc (basic i)).opensRange) := by
    change v ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (∏ i ∈ s, C.new i) = _
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t e ih =>
      rw [Finset.prod_insert e,Finset.inf_insert,AlgebraicGeometry.Proj.basicOpen_mul,
        Scheme.Hom.preimage_inf,ih,opens h C v (basic i),prod_basic]
  exact (opens h C v S).trans (he S.val)

end Opens

section Standard

variable {Y : J → Scheme} (f : ∀ j, Y j ⟶ AlgebraicGeometry.Proj 𝒜)
  [∀ j, IsClosedImmersion (f j)] (H : Adapted h f C) (j : J)

include H in
theorem owner (a : C.Index) : IsStandardSmooth K ((atlas h C).Rings (f j) (C.cell a (C.owner a))) := by
  let i := C.owner a
  let A := old h f j i
  let B := (atlas h C).cut (f j) (C.cell a i)
  let e := A.res B (C.pull a i) (refinement h C a i)
  have ht : Proper.Localized e.toRingHom (A.proj (K := K) (C.evalOn i a)) :=
    A.localizes B (C.pull a i) (refinement h C a i) (C.principal a i)
  have : IsStandardSmooth K (Localization.Away (A.proj (K := K) (C.evalOn i a))) := H j a
  exact IsStandardSmooth.of_algEquiv (localization e ht)

include H in
theorem pieces (t : C.Dim) : IsStandardSmooth K ((atlas h C).Rings (f j) (basic t)) := by
  let D := atlas h C
  let X := D.space (f j)
  have hl : X.Localized := D.localized (f j) (Proj.localized K C.new)
  let b := C.idx (C.patch t) (C.owner (C.patch t))
  let S := basic t
  let T := basic b
  let U := Sheaves.join S T
  have : IsStandardSmooth K (D.Rings (f j) T) := owner h C f H j (C.patch t)
  have hu : IsUnit (X.factor S T) := by
    have hh := C.owner_unit (C.patch t) (C.axis t)
    rw [C.idx_inv] at hh
    have he : (Proj.atlas K C.new).factor S T = value C.new t (MvPolynomial.X b) := by
      change (∏ i ∈ {b}, Proj.affine K C.new S i) = _
      rw [Finset.prod_singleton,← Proj.eval_X]
      rfl
    rw [← D.factor,he]
    exact hh.map (D.proj (f j) S)
  have : IsStandardSmooth K (D.Rings (f j) U) :=
    away (X.res (Sheaves.right S T)) (Proper.localizes hl (Sheaves.right S T))
  let l := X.res (Sheaves.left S T)
  have he := bijective l (Proper.localizes_join hl S T U rfl _) hu
  exact IsStandardSmooth.of_algEquiv (AlgEquiv.ofBijective l he).symm

include H in
theorem standard (S : Face C.Dim) : IsStandardSmooth K ((atlas h C).Rings (f j) S) :=
  SmoothProj.intersections ((atlas h C).space (f j))
    ((atlas h C).localized (f j) (Proj.localized K C.new)) (pieces h C f H j) S

end Standard

end SharpPeriods.SmoothProj.Closed
