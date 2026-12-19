module

public import PeriodGenericCover.Independence
public import PeriodReducible.Independent

@[expose] public section

/-!
# The chart opens only need to be affine on the members of the pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] {l m : ℕ} {f : X ⟶ Spec (.of K)}
  {V : Member X} {U : Opens X m} {W : Opens X l} {A : Covering m K} {B : Covering l K}
  (D : Realizes f V U A) (E : Realizes f V W B)

include D in
theorem Realizes.inter_open (i : Index m) : IsAffineOpen (V.f (role i) ⁻¹ᵁ on U i) := by
  have he : (D.chart i).inc.opensRange = V.f (role i) ⁻¹ᵁ on U i :=
    SetLike.coe_injective (D.chart i).support
  rw [← he]
  exact isAffineOpen_opensRange _

include D in
theorem Realizes.single_open (j : Fin 2) (a : Fin m) : IsAffineOpen (V.f j ⁻¹ᵁ U a) := by
  have h := D.inter_open (node ⟨j,SmoothProj.basic a⟩)
  unfold on names role at h
  rw [point_node] at h
  change IsAffineOpen (V.f j ⁻¹ᵁ ({a} : Finset (Fin m)).inf U) at h
  rwa [Finset.inf_singleton] at h

theorem inverse_open (i : Index m) (j : Fin 2) :
    V.f j ⁻¹ᵁ on U i = on (fun a => V.f j ⁻¹ᵁ U a) i := by
  unfold on
  induction names i using Finset.induction_on with
  | empty => simp
  | insert t s _ ih =>
    rw [Finset.inf_insert,Finset.inf_insert,← ih]
    rfl

variable (f V U)

theorem construct [∀ i, Scheme.IsSeparated (V.Y i)]
    (ha : ∀ i t, IsAffineOpen (V.f i ⁻¹ᵁ U t)) : ∃ A : Covering m K, Nonempty (Realizes f V U A) := by
  have H (i : Index m) : IsAffineOpen (V.f (role i) ⁻¹ᵁ on U i) := by
    rw [inverse_open]
    exact affine_inter _ (ha _) i
  let S (i : Index m) := Γ(V.Y (role i), V.f (role i) ⁻¹ᵁ on U i)
  let (i : Index m) : Algebra K (S i) := (Spec.preimage ((H i).fromSpec ≫ V.f (role i) ≫ f)).hom.toAlgebra
  let C (i : Index m) : RegionAt f V U i (S i) :=
    ⟨(H i).fromSpec,inferInstance,(H i).range_fromSpec,(Spec.map_preimage _).symm⟩
  exact ⟨diagram C,⟨realize C⟩⟩


variable {f V U}
variable [Algebra ℂ K] [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]

include D E in
/-- Affineness of the restrictions follows from the input diagrams.
The ambient opens themselves can be arbitrary. -/
theorem independent [∀ i, Scheme.IsSeparated (V.Y i)] [LocallyOfFiniteType f]
    (hc : Covers V U) (hd : Covers V W) (k : ℕ) : Horizontal A B k := by
  let P := Fin.append U W
  have h : P ∘ Fin.castAdd l = U := funext (Fin.append_left U W)
  have t : P ∘ Fin.natAdd m = W := funext (Fin.append_right U W)
  have ht (j : Fin 2) : ∀ a, IsAffineOpen (V.f j ⁻¹ᵁ P a) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [show P (Fin.castAdd l i) = U i from congrFun h i]
      exact D.single_open j i
    · rw [show P (Fin.natAdd m i) = W i from congrFun t i]
      exact E.single_open j i
  obtain ⟨C,⟨F⟩⟩ := construct f V P ht
  have (i : Index (m+l)) : Algebra.FiniteType K (C.ring i) := F.finite i
  obtain ⟨e,he⟩ := subcover F D _ (Fin.castAdd_injective _ _) h hc k
  obtain ⟨v,hv⟩ := subcover F E _ (Fin.natAdd_injective _ _) t hd k
  refine ⟨e.symm.trans v,fun τ x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [← he]
  simpa using hv τ y

end SharpPeriods.GenericCover
