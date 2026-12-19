module

public import PeriodBundle.Tangent

@[expose] public section

/-!
# Pulling a flat equation and its germs back to the chart
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Flat connections on smooth embedded strata
-/

section Ambient

open SharpLN.LN Boxes Exponential AlgebraicChart Horizontal Matrix MvPolynomial

variable {n a j r : ℕ}

/-- A matrix of one-forms on an ambient affine space. Their
restrictions to tangent vectors define the connection. -/
abbrev OneForm (j r : ℕ) := Fin j → Space j → Mat r

def contract (B : OneForm j r) (x v : Space j) := combine (fun i => B i x) v

def pullTerm (B : OneForm j r) (x v w : Space j) : Mat r :=
  fun a b => ∑ k, w k * fderiv ℂ (fun y => B k y a b) x v

structure Flat (j r : ℕ) where
  base : Set (Space j)
  form : OneForm j r
  analytic : ∀ i, HolMat (form i) base
  curvature : ∀ x ∈ base, ∀ v w, Tangent base x v → Tangent base x w →
    pullTerm form x v w + contract form x w * contract form x v =
      pullTerm form x w v + contract form x v * contract form x w

namespace Flat

variable (B : Flat j r) (A : Affine n a) (φ : Space (n+a) → Space j)

def Section (U : Set (Space j)) (X : Space j → Horizontal.Vector r) :=
  HolVec X (B.base ∩ U) ∧ ∀ x ∈ B.base ∩ U, ∀ v, Tangent B.base x v → ∀ i,
    fderiv ℂ (fun y => X y i) x v = (contract B.form x v *ᵥ X x) i

def step (i : Fin n) (x : Space (n+a)) : Space j :=
  fun k => A.logDeriv i (fun y => φ y k) x

theorem step_eq {x : Space (n+a)} (hφ : DifferentiableAt ℂ φ x) (i : Fin n) :
    step A φ i x = velocity A φ i x := funext fun k => (velocity_at hφ i k).symm

def left (i : Fin n) (x : Space (n+a)) := contract B.form (φ x) (step A φ i x)

def second (i t : Fin n) (x : Space (n+a)) : Space j :=
  fun k => A.logDeriv i (A.logDeriv t (fun y => φ y k)) x

variable {A φ} {x : Space (n+a)} (hx : x ∈ A.good) (hφ : AnalyticAt ℂ φ x)

include hx hφ in
theorem second_swap (i t : Fin n) : second A φ i t x = second A φ t i x :=
  funext fun k => log_swap i t hx ((proj_analytic k _).comp hφ)

include hx hφ in
theorem analytic_step (i : Fin n) (k : Fin j) : AnalyticAt ℂ (fun y => step A φ i y k) x :=
  analytic_delta i hx.1.1 ((proj_analytic k _).comp hφ)

include hx hφ in
theorem analytic_left (hy : φ x ∈ B.base) (i : Fin n) (p q : Fin r) :
    AnalyticAt ℂ (fun y => B.left A φ i y p q) x := by
  simp only [left,contract,combine_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (analytic_step hx hφ i k).mul ((B.analytic k p q _ hy).comp hφ)

include hx hφ in
theorem derivative_left (hy : φ x ∈ B.base) (i t : Fin n) :
    delta A i (B.left A φ t) x = contract B.form (φ x) (second A φ i t x) +
      pullTerm B.form (φ x) (step A φ i x) (step A φ t x) := by
  ext p q
  let f := fun k y => step A φ t y k
  let g := fun k y => B.form k (φ y) p q
  have hf (k) : DifferentiableAt ℂ (f k) x := (analytic_step hx hφ t k).differentiableAt
  have hg (k) : DifferentiableAt ℂ (g k) x := ((B.analytic k p q _ hy).comp hφ).differentiableAt
  have hm (k : Fin j) : DifferentiableAt ℂ (fun y => f k y * g k y) x := (hf k).mul (hg k)
  simp only [delta,left,contract,combine_apply,Matrix.add_apply,pullTerm,← Finset.sum_add_distrib]
  change fderiv ℂ (fun y => ∑ k, f k y * g k y) x (A.field i x) = _
  rw [fderiv_fun_sum (fun k _ => hm k),_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_fun_mul (hf k) (hg k),_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  have ha : fderiv ℂ (g k) x (A.field i x) = fderiv ℂ (fun y => B.form k y p q) (φ x) (step A φ i x) := by
    rw [step_eq A φ hφ.differentiableAt,velocity]
    exact DFunLike.congr_fun (fderiv_fun_comp x (B.analytic k p q _ hy).differentiableAt hφ.differentiableAt) _
  rw [ha,add_comm,mul_comm (g k x)]
  rfl

end Flat

end Ambient

/-!
## Pulling a flat equation and its germs back to the chart
-/

section Pull

open SharpLN.LN Boxes Exponential AlgebraicChart Horizontal Matrix MvPolynomial

namespace Flat

variable {n a j r : ℕ} (B : Flat j r) {A : Affine n a} {φ : Space (n+a) → Space j}
  (hφ : AnalyticOnNhd ℂ φ A.good) (hB : MapsTo φ A.good B.base)

def pull : Connection A r where
  left := B.left A φ
  analytic i p q x hx := B.analytic_left hx (hφ x hx) (hB hx) i p q
  curvature x hx i t := by
    have hd := hφ x hx
    have ht (i : Fin n) : Tangent B.base (φ x) (step A φ i x) := by
      rw [step_eq A φ hd.differentiableAt]
      exact velocity_tangent hx hd.differentiableAt hB i
    have h := B.curvature _ (hB hx) _ _ (ht i) (ht t)
    rw [B.derivative_left hx hd (hB hx),B.derivative_left hx hd (hB hx),second_swap hx hd i t]
    unfold left
    rw [add_assoc,add_assoc,h]

theorem section_pull {U : Set (Space j)} {X : Space j → Horizontal.Vector r} (h : B.Section U X) :
    (B.pull hφ hB).Section (φ ⁻¹' U) (X ∘ φ) := by
  constructor
  · exact fun i x hx => (h.1 i _ ⟨hB hx.1,hx.2⟩).comp (hφ x hx.1)
  intro x hx i k
  have hy : φ x ∈ B.base ∩ U := ⟨hB hx.1,hx.2⟩
  have hd := (hφ x hx.1).differentiableAt
  have hh := h.2 _ hy _ (velocity_tangent hx.1 hd hB i) k
  have he := DFunLike.congr_fun (fderiv_fun_comp x (h.1 k _ hy).differentiableAt hd) (A.field i x)
  change A.logDeriv i (fun w => X (φ w) k) x = (B.left A φ i x *ᵥ X (φ x)) k
  rw [left,step_eq A φ hd]
  exact he.trans hh

def Branch {α : Type*} [TopologicalSpace α] (W : Set α) (y : α → Space j) (v : α → Horizontal.Vector r) :=
  ∀ x ∈ W, ∃ U, IsOpen U ∧ y x ∈ U ∧ ∃ X, B.Section U X ∧ ∀ᶠ t in 𝓝[W] x, v t = X (y t)

theorem branch_pull {α : Type*} [TopologicalSpace α] {W : Set α} {γ : α → Space (n+a)}
    {v : α → Horizontal.Vector r} (hg : MapsTo γ W A.good) (h : B.Branch W (φ ∘ γ) v) :
    (B.pull hφ hB).Branch W γ v := by
  intro x hx
  obtain ⟨U,ho,hu,X,hX,hv⟩ := h x hx
  have hi : φ ⁻¹' U ∈ 𝓝 (γ x) := (hφ _ (hg hx)).continuousAt (ho.mem_nhds hu)
  refine ⟨interior (φ ⁻¹' U),isOpen_interior,mem_interior_iff_mem_nhds.mpr hi,X ∘ φ,?_,hv⟩
  have hs := B.section_pull hφ hB hX
  exact ⟨fun i z hz => hs.1 i _ ⟨hz.1,interior_subset hz.2⟩,
    fun z hz => hs.2 z ⟨hz.1,interior_subset hz.2⟩⟩

end Flat

end Pull

end
end SharpPeriods.Bundle
