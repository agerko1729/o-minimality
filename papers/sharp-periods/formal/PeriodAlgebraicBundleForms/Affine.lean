module

public import PeriodCoframe.Diagram
public import PeriodAlgebraicBundlePush
public import PeriodAlgebraicBundleForms.Alternating

@[expose] public section

/-! # Affine coordinate fields over a characteristic-zero field -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms.Affine

open AlgebraicBundleGrowth AlgebraicBundlePush
variable {K R I : Type} [Field K] [CommRing R] [Algebra K R] (P : Coframe.Coordinates K R I)

def coordinate (i : I) : Module.End K R := Polynomials.mult K (P.x i)
def field (i : I) : Module.End K R := (P.component i).toLinearMap

theorem deriv (i : I) (a : R) : Tower.bracket (field P i) (Polynomials.mult K a) = Polynomials.mult K ((P.frame i).op a) :=
  LinearMap.ext fun b => by
    change (P.frame i).op (a*b) - a*(P.frame i).op b = _
    rw [(P.frame i).product,add_sub_cancel_right]; rfl

def action {n : ℕ} (e : Fin n ↪ I) : Weyl K n R where
  x i := coordinate P (e i)
  d i := field P (e i)
  xx _ _ := LinearMap.ext fun v => mul_left_comm _ _ v
  dd i j := LinearMap.ext fun v => P.commute (e i) (e j) v
  dx i j := by
    rw [coordinate,deriv,P.dual]
    by_cases h : i = j
    · simp only [ite_eq_left h,ite_eq_left (congrArg e h)]
      exact LinearMap.ext (one_smul R)
    simp only [ite_eq_right h,ite_eq_right (e.injective.ne h)]
    exact LinearMap.ext (zero_smul R)

theorem ordinary {n : ℕ} (e : Fin n ↪ I) (i) : Polynomials.FirstOrder R ((action P e).action i) := by
  have comm (a b : R) : Commute (Polynomials.mult (M := R) K a) (Polynomials.mult K b) :=
    LinearMap.ext (mul_left_comm a b)
  intro a b
  cases i with
  | inl i =>
    change Commute (Tower.bracket (Polynomials.mult K (P.x (e i))) (Polynomials.mult K a)) (Polynomials.mult K b)
    rw [Tower.bracket_zero (comm _ _)]
    exact Commute.zero_left _
  | inr i =>
    change Commute (Tower.bracket (field P _) (Polynomials.mult K a)) (Polynomials.mult K b)
    rw [deriv]
    exact comm _ _

variable [Fintype I] [Algebra.FiniteType K R] {n : ℕ} (e : Fin n ≃ I)

include P e in
theorem dimension : ringKrullDim R ≤ n := by
  let A := MvPolynomial (Fin n) K
  let f : A →ₐ[K] R := MvPolynomial.aeval (P.x ∘ e)
  let _ : Algebra A R := f.toRingHom.toAlgebra
  let _ : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let _ := Algebra.FiniteType.of_restrictScalars_finiteType K A R
  let D := KaehlerDifferential.D A R
  let H := Derivation.restrictScalars K D
  have hx (i) : H (P.x i) = 0 := by
    have t : P.x i = algebraMap A R (MvPolynomial.X (e.symm i)) := by
      exact ((MvPolynomial.aeval_X (P.x ∘ e) (e.symm i)).trans (congrArg P.x (e.apply_symm_apply _))).symm
    rw [t]
    exact D.map_algebraMap _
  have hz (a) : D a = 0 := by
    change H a = 0
    rw [P.rule]
    simp only [hx,smul_zero,Finset.sum_const_zero]
  have ht : (⊤ : Submodule R (KaehlerDifferential A R)) ≤ ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation]
    exact Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact hz a)
  have _ : Algebra.FormallyUnramified A R := ⟨⟨fun a b => (ht (Submodule.mem_top : a ∈ ⊤)).trans
    (ht (Submodule.mem_top : b ∈ ⊤)).symm⟩⟩
  exact (Dimension.quasi (R := A) (S := R)).trans_eq (Dimension.polynomial K n)

theorem holonomic : (action P e.toEmbedding).Holonomic := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    let _ := h
    let V : Tower K R := ⟨fun _ => ⊥,monotone_const,fun _ => inferInstance⟩
    exact ⟨V,0,fun v => ⟨0,Subsingleton.elim v 0⟩,fun _ _ _ _ => Subsingleton.elim _ 0,by simp [Tower.Bounded,Tower.size,V]⟩
  | inr h =>
    let _ := h
    exact Dimension.holonomic _ (ordinary P e.toEmbedding) (dimension P e)

end SharpPeriods.AlgebraicBundleForms.Affine


end

/-! ## Identifying coordinate cones with exterior forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms

open AlgebraicBundleGrowth AlgebraicBundlePush
variable {K R I J : Type} [Field K] [CommRing R] [Algebra K R] (P : Coframe.Coordinates K R I)
    {n : ℕ} (C : AlgebraicBundlePush.Complex K n)

def along (D : Module.End K R) (w : Alt.Space J R) : Alt.Space J R :=
  ⟨fun t => D (w.val t),fun u v i j => (congrArg D (w.property u v i j)).trans (map_neg _ _)⟩

theorem along_split (D : Module.End K R) (w : Alt.Space (Option J) R) :
    Alt.split (along D w) = (along D (Alt.split w).1,along D (Alt.split w).2) := rfl

/-- Directions on the left remain on the base. Directions on the
right have already been inserted in the relative differential. -/
structure Model where
  J : Type
  label : Fin n ⊕ J ≃ I
  code : C.E ≃ₗ[K] Alt.Space J R
  delta : ∀ v, code (C.d v) = Alt.delta (fun j => P.frame (label (.inr j))) (code v)
  x : ∀ i v, code (C.ops.x i v) = along (Affine.coordinate P (label (.inl i))) (code v)
  d : ∀ i v, code (C.ops.d i v) = along (Affine.field P (label (.inl i))) (code v)

def start (e : Fin n ≃ I) : Model P (AlgebraicBundlePush.Complex.zero (Affine.action P e.toEmbedding)) where
  J := Empty
  label := (Equiv.sumEmpty _ _).trans e
  code := (Alt.empty (R := R)).symm.restrictScalars K
  delta v := by
    apply Subtype.ext
    funext t
    cases t with
    | nil => rfl
    | cons x _ => exact Empty.elim x
  x _ _ := rfl
  d _ _ := rfl

def reorder (n : ℕ) (J : Type) : Fin n ⊕ Option J ≃ Fin (n+1) ⊕ J where
  toFun := Sum.elim (fun i => .inl i.succ) (fun j => j.elim (.inl 0) .inr)
  invFun := Sum.elim (fun i => Fin.cases (.inr none) .inl i) (fun j => .inr (some j))
  left_inv v := by rcases v with (i|_|j) <;> rfl
  right_inv v := by
    rcases v with (i|j)
    · exact Fin.cases rfl (fun _ => rfl) i
    rfl

namespace Model
variable {P C} {A : AlgebraicBundlePush.Complex K (n+1)} (D : Model P A) [CharZero K]

abbrev reindex := (reorder n D.J).trans D.label

def stepCode : A.cone.E ≃ₗ[K] Alt.Space (Option D.J) R :=
  (LinearEquiv.prodCongr D.code D.code).trans ((Alt.decomposition (Cartan.unit_two K R)).symm.restrictScalars K)

theorem stepCode_eq (v) : Alt.split (D.stepCode v) = (D.code v.1,D.code v.2) :=
  (Alt.decomposition (Cartan.unit_two K R)).apply_symm_apply _

def step : Model P A.cone where
  J := Option D.J
  label := D.reindex
  code := D.stepCode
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

end Model

end SharpPeriods.AlgebraicBundleForms


end

/-! ## Finiteness of the ordinary affine algebraic de Rham complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms

open AlgebraicBundleGrowth AlgebraicBundlePush
variable {K R I : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R] (P : Coframe.Coordinates K R I)

theorem terminal (n : ℕ) (C : AlgebraicBundlePush.Complex K n) (D : Model P C) (h : C.op.Holonomic) :
    ∃ A : AlgebraicBundlePush.Complex K 0, Nonempty (Model P A) ∧ A.op.Holonomic := by
  induction n with
  | zero => exact ⟨C,⟨D⟩,h⟩
  | succ n ih => exact ih C.cone D.step (C.projection h)

theorem finite_zero {M : Type} [AddCommGroup M] [Module K M] (W : Weyl K 0 M) (h : W.Holonomic) :
    Module.Finite K M := by
  obtain ⟨L,hL,hl⟩ := h.finite
  have hs : W.Stable L := by rintro (i|i) <;> exact Fin.elim0 i
  have he : L = ⊤ := top_unique (hl ▸ W.hull_le hs le_rfl)
  exact ⟨he ▸ hL⟩

abbrev seriesModule (K R : Type) [Field K] [CommRing R] [Algebra K R] : Module K (Coframe.Series K R) := inferInstance
attribute [local instance] seriesModule
variable [Fintype I]
namespace Model
variable {P} {C : AlgebraicBundlePush.Complex K 0} (D : Model P C)

def order : D.J ≃ I := (Equiv.emptySum _ _).symm.trans D.label

def finish : Coframe.Series K R ≃ₗ[K] C.E :=
   ((P.mixed.trans (Alt.change D.order)).restrictScalars K).trans D.code.symm

theorem finish_eq (w : Coframe.Series K R) : (D.code (D.finish w)).val = Alt.pull D.order (P.bundle w) := by
  change (D.code (D.code.symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem finish_rule (w : Coframe.Series K R) : D.finish (Coframe.differential w) = C.d (D.finish w) := by
  apply D.code.injective
  rw [D.delta]
  apply Subtype.ext
  change _ = Cartan.exterior (P.frame ∘ D.order) (D.code (D.finish w)).val
  rw [D.finish_eq,D.finish_eq,P.bundle_d,Alt.differential]

end Model

/-- A linear chain isomorphism into a square-zero complex whose
cohomology is finite dimensional. -/
structure Representation (K M : Type) [Field K] [AddCommGroup M] [Module K M] (d : M → M) where
  C : AlgebraicBundlePush.Complex K 0
  code : M ≃ₗ[K] C.E
  rule : ∀ w, code (d w) = C.d (code w)
  finite : Module.Finite K C.H

include P in
theorem affine [Algebra.FiniteType K R] : Nonempty (Representation K (Coframe.Series K R) Coframe.differential) := by
  let e := (Fintype.equivFin I).symm
  let Q := AlgebraicBundlePush.Complex.zero (Affine.action P e.toEmbedding)
  obtain ⟨C,⟨D⟩,h⟩ := terminal P _ Q (start P e) (Q.of_terms (Affine.holonomic P e))
  exact ⟨⟨C,D.finish,D.finish_rule,finite_zero _ h⟩⟩

end SharpPeriods.AlgebraicBundleForms
