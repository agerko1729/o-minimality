module

public import PeriodGenericCover.Local
public import PeriodGenericCover.Retained
public import PeriodThickening.Origin

@[expose] public section

/-!
# A horizontal isomorphism for any two affine covers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair

variable {X : Scheme.{0}} {K : Type} [Field K] {l m : ℕ} {f : X ⟶ Spec (.of K)}
  {V : Member X} {U : Opens X m} {W : Opens X l} {A : Covering m K} {B : Covering l K}
  (D : Realizes f V U A) (E : Realizes f V W B)
variable [Algebra ℂ K] [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]

def Horizontal (A : Covering m K) (B : Covering l K)
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)] (k : ℕ) :=
  ∃ e : Homotopy.Cohomology A k ≃ₗ[K] Homotopy.Cohomology B k,
    ∀ τ x, e ((FormalConnection.gauss A k).apply τ x) = (FormalConnection.gauss B k).apply τ (e x)

include D E in
theorem subcover (a : Fin l → Fin m) (ha : Function.Injective a) (h : U ∘ a = W)
    (hc : Covers V W) (k : ℕ) : Horizontal A B k := by
  let e := hom D E a h
  have g := AffineDescent.bijective a e ha (local_cover D a (h.symm ▸ hc)) (closed D E a h) k
  exact ⟨LinearEquiv.ofBijective _ g,fun τ x => (FormalConnection.horizontal τ a e x).symm⟩

include D E in
/-- The construction of the common enlargement is on the schemes,
and only requires affine diagonal and local finite type. -/
theorem comparison [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] [LocallyOfFiniteType f]
    (ha : Affine U) (hb : Affine W) (hc : Covers V U) (hd : Covers V W) (k : ℕ) : Horizontal A B k := by
  let P := Fin.append U W
  have h : P ∘ Fin.castAdd l = U := funext (Fin.append_left U W)
  have t : P ∘ Fin.natAdd m = W := funext (Fin.append_right U W)
  have ht : Affine P := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [show P (Fin.castAdd l i) = U i from congrFun h i]
      exact ha i
    · rw [show P (Fin.natAdd m i) = W i from congrFun t i]
      exact hb i
  obtain ⟨C,⟨F⟩⟩ := existence f V P ht
  have (i : Index (m+l)) : Algebra.FiniteType K (C.ring i) := F.finite i
  obtain ⟨e,he⟩ := subcover F D _ (Fin.castAdd_injective _ _) h hc k
  obtain ⟨v,hv⟩ := subcover F E _ (Fin.natAdd_injective _ _) t hd k
  refine ⟨e.symm.trans v,fun τ x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [← he]
  simpa using hv τ y

theorem Horizontal.origin {n k : ℕ} (h : Horizontal A B k) (Q : Coframe.Coordinates ℂ K (Fin n)) :
    Mixed.Origin (Thickening.system Q A k) ↔ Mixed.Origin (Thickening.system Q B k) := by
  obtain ⟨e,he⟩ := h
  let g : Mixed.Hom (Thickening.system Q A k) (Thickening.system Q B k) :=
    ⟨e.toLinearMap,fun i x => he (Q.component i) x⟩
  exact ⟨g.image e.surjective,g.subspace e.injective⟩

end SharpPeriods.GenericCover
