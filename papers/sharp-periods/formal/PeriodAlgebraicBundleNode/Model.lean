module

public import PeriodAlgebraicBundleNode.Images

@[expose] public section

/-! # The relative forms represented in the Weyl module -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth AlgebraicBundlePush AlgebraicBundleResidue AlgebraicBundleForms

variable {K L R I : Type} [Field K] [Field L] [Algebra K L] [CommRing R]
    [Algebra K R] [Algebra L R] [IsScalarTower K L R] {n : ℕ}
    (X : Coframe.Coordinates K R (Fin n ⊕ I)) (u : Fin n → L)
    {m : ℕ} (C : AlgebraicBundlePush.Complex K (n+m))

/-- Remaining base and fiber directions are on the left of the label.
The directions on the right already belong to the complex. -/
structure Model where
  J : Type
  label : Fin (n+m) ⊕ J ≃ Fin n ⊕ I
  base : ∀ i, label (.inl (skip n m i)) = .inl i
  scalar : ∀ i, X.x (.inl i) = algebraMap L R (u i)
  code : C.E →ₗ[K] Alt.Space J R
  faithful : Injective code
  delta : ∀ v, code (C.d v) = Alt.delta (fun j => X.frame (label (.inr j))) (code v)
  x : ∀ i v, code (C.ops.x i v) = along (Affine.coordinate X (label (.inl i))) (code v)
  d : ∀ i v, code (C.ops.d i v) = along (Affine.field X (label (.inl i))) (code v)
  dense : ∀ w : Alt.Space J R, ∃ b ∈ Fraction.base (K := K) u, b ≠ 0 ∧ algebraMap L R b • w ∈ code.range

namespace Model
variable {X u C} (D : Model X u C)

theorem supports {b : L} (hb : b ∈ Fraction.base (K := K) u)
    {w : Alt.Space D.J R} (hw : w ∈ D.code.range) : algebraMap L R b • w ∈ D.code.range := by
  obtain ⟨p,rfl⟩ := hb
  change algebraMap L R (MvPolynomial.aeval u p) • w ∈ D.code.range
  induction p using MvPolynomial.induction_on generalizing w with
  | C a =>
    rw [MvPolynomial.aeval_C,← IsScalarTower.algebraMap_apply K L R,IsScalarTower.algebraMap_smul]
    exact D.code.range.smul_mem a hw
  | add p q h k =>
    rw [map_add,map_add,add_smul]
    exact D.code.range.add_mem (h hw) (k hw)
  | mul_X p j h =>
    rw [map_mul,map_mul,mul_smul,MvPolynomial.aeval_X]
    apply h
    obtain ⟨v,rfl⟩ := hw
    refine ⟨C.ops.x (skip n m j) v,?_⟩
    rw [D.x,D.base,← D.scalar]
    rfl

theorem pair (v w : Alt.Space D.J R) : ∃ b ∈ Fraction.base (K := K) u, b ≠ 0 ∧
    algebraMap L R b • v ∈ D.code.range ∧ algebraMap L R b • w ∈ D.code.range := by
  obtain ⟨a,ha,ha',hv⟩ := D.dense v
  obtain ⟨b,hb,hb',hw⟩ := D.dense w
  refine ⟨a*b,(Fraction.base u).mul_mem ha hb,mul_ne_zero ha' hb',?_,?_⟩
  · rw [mul_comm,map_mul,mul_smul]; exact D.supports hb hv
  · rw [map_mul,mul_smul]; exact D.supports ha hw

end Model

variable {X u} (e : Fin (n+m) ≃ Fin n ⊕ I) (h : ∀ i, e (skip n m i) = .inl i)
    (hu : ∀ i, X.x (.inl i) = algebraMap L R (u i)) (B : Image X e)
    (hd : AlgebraicBundleResidue.Dense (K := K) u (B.space : Set R))

def start : Model X u (AlgebraicBundlePush.Complex.zero B.weyl) where
  J := Empty
  label := (Equiv.sumEmpty _ _).trans e
  base := h
  scalar := hu
  code := ((Alt.empty (R := R)).symm.restrictScalars K).toLinearMap.comp B.space.subtype
  faithful := Alt.empty.symm.injective.comp Subtype.val_injective
  delta v := by
    apply Subtype.ext
    funext t
    cases t with
    | nil => rfl
    | cons x _ => exact Empty.elim x
  x _ _ := rfl
  d _ _ := rfl
  dense w := by
    obtain ⟨a,ha,ha',hw⟩ := hd (Alt.empty w)
    refine ⟨a,ha,ha',⟨_,hw⟩,?_⟩
    change Alt.empty.symm (a • Alt.empty w) = _
    rw [← IsScalarTower.algebraMap_smul R,map_smul,LinearEquiv.symm_apply_apply]


end SharpPeriods.AlgebraicBundleNode


end

/-! ## Making one fiber direction part of the de Rham differential -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth AlgebraicBundlePush AlgebraicBundleResidue AlgebraicBundleForms

namespace Model
variable {K L R I : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [CommRing R]
    [Algebra K R] [Algebra L R] [IsScalarTower K L R] {n m : ℕ}
    {X : Coframe.Coordinates K R (Fin n ⊕ I)} {u : Fin n → L}
    {A : AlgebraicBundlePush.Complex K (n+(m+1))} (D : Model X u (m := m+1) A)

abbrev reindex := (reorder (n+m) D.J).trans D.label

def stepCode : A.cone.E →ₗ[K] Alt.Space (Option D.J) R :=
  ((Alt.decomposition (Cartan.unit_two K R)).symm.restrictScalars K).toLinearMap.comp (D.code.prodMap D.code)

omit [IsScalarTower K L R] in
theorem stepCode_eq (v) : Alt.split (D.stepCode v) = (D.code v.1,D.code v.2) :=
  (Alt.decomposition (Cartan.unit_two K R)).apply_symm_apply _

def step : Model X u (m := m) A.cone where
  J := Option D.J
  label := D.reindex
  base := D.base
  scalar := D.scalar
  code := D.stepCode
  faithful v w h := by
    have t := congrArg Alt.split h
    rw [D.stepCode_eq,D.stepCode_eq] at t
    exact Prod.ext (D.faithful (congrArg Prod.fst t)) (D.faithful (congrArg Prod.snd t))
  delta v := by
    apply Alt.split_injective (Cartan.unit_two K R)
    apply Prod.ext
    · rw [D.stepCode_eq,Alt.split_delta,D.stepCode_eq]
      exact D.delta v.1
    apply Subtype.ext
    rw [D.stepCode_eq,Alt.split_delta₂,D.stepCode_eq]
    change (D.code (A.ops.d 0 v.1 - A.d v.2)).val = _
    rw [map_sub,D.d,D.delta]
    rfl
  x i v := by
    apply Alt.split_injective (Cartan.unit_two K R)
    rw [D.stepCode_eq,along_split,D.stepCode_eq]
    exact Prod.ext (D.x i.succ v.1) (D.x i.succ v.2)
  d i v := by
    apply Alt.split_injective (Cartan.unit_two K R)
    rw [D.stepCode_eq,along_split,D.stepCode_eq]
    exact Prod.ext (D.d i.succ v.1) (D.d i.succ v.2)
  dense w := by
    obtain ⟨b,hb,hb',⟨v,hv⟩,⟨a,ha⟩⟩ := D.pair (Alt.split w).1 (Alt.split w).2
    refine ⟨b,hb,hb',(v,a),?_⟩
    apply Alt.split_injective (Cartan.unit_two K R)
    rw [D.stepCode_eq,map_smul]
    exact Prod.ext hv ha
end Model

end SharpPeriods.AlgebraicBundleNode


end

/-! ## Horizontal action on the last relative de Rham complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth AlgebraicBundlePush AlgebraicBundleResidue AlgebraicBundleForms

namespace Model
variable {K L R I : Type} [Field K] [Field L] [Algebra K L] [CommRing R]
    [Algebra K R] [Algebra L R] {n : ℕ} {X : Coframe.Coordinates K R (Fin n ⊕ I)} {u : Fin n → L}
    {C : AlgebraicBundlePush.Complex K n} (D : Model X u (m := 0) C)

theorem retained (i : Fin n) : D.label (.inl i) = .inl i := D.base i

theorem vertical (j : D.J) : ∃ i : I, D.label (.inr j) = .inr i := by
  cases h : D.label (.inr j) with
  | inl i => exact (Sum.inl_ne_inr (D.label.injective ((D.retained i).trans h.symm))).elim
  | inr i => exact ⟨i,rfl⟩

def order' : D.J ≃ I := Equiv.ofBijective (fun j => (D.vertical j).choose) (by
  constructor
  · intro j k h
    apply Sum.inr_injective
    apply D.label.injective
    exact ((D.vertical j).choose_spec.trans (congrArg Sum.inr h)).trans (D.vertical k).choose_spec.symm
  intro i
  obtain ⟨j|j,hj⟩ := D.label.surjective (.inr i)
  · rw [D.retained] at hj
    exact (Sum.inl_ne_inr hj).elim
  exact ⟨j,Sum.inr_injective ((D.vertical j).choose_spec.symm.trans hj)⟩)

theorem order_eq (i : I) : D.label (.inr (D.order'.symm i)) = .inr i :=
  ((D.vertical _).choose_spec).trans (congrArg _ (D.order'.apply_symm_apply i))

def finish := ((Alt.change (R := R) D.order'.symm).restrictScalars K).toLinearMap.comp D.code

theorem injective : Injective D.finish := (Alt.change _).injective.comp D.faithful

theorem finish_delta (v : C.E) :
    D.finish (C.d v) = Alt.delta (fun i => X.frame (.inr i)) (D.finish v) := by
  change Alt.change _ (D.code (C.d v)) = _
  rw [D.delta]
  apply Subtype.ext
  change Alt.pull _ (Cartan.exterior _ _) = _
  rw [Alt.differential]
  have he : (fun j => X.frame (D.label (.inr j))) ∘ D.order'.symm = (fun i => X.frame (.inr i)) :=
    funext fun i => congrArg _ (D.order_eq i)
  rw [he]; rfl

theorem finish_x (i : Fin n) (v : C.E) : D.finish (C.ops.x i v) = u i • D.finish v := by
  change Alt.change _ (D.code (C.ops.x i v)) = _
  rw [D.x,D.retained,← IsScalarTower.algebraMap_smul R]
  change Alt.change _ (X.x (.inl i) • D.code v) = _
  rw [D.scalar,map_smul]; rfl

theorem finish_d (i : Fin n) (v : C.E) :
    D.finish (C.ops.d i v) = along (Affine.field X (.inl i)) (D.finish v) := by
  change Alt.change _ (D.code (C.ops.d i v)) = _
  rw [D.d,D.retained]; rfl

theorem finish_dense (w : Alt.Space I R) : ∃ b : L, b ≠ 0 ∧ b • w ∈ D.finish.range := by
  let E := Alt.change (R := R) D.order'.symm
  obtain ⟨b,_,hb,v,hv⟩ := D.dense (E.symm w)
  refine ⟨b,hb,v,?_⟩
  change E (D.code v) = _
  rw [hv,map_smul,E.apply_symm_apply,IsScalarTower.algebraMap_smul]

end Model

end SharpPeriods.AlgebraicBundleNode
