module

public import PeriodGeometry.Model

@[expose] public section

/-!
# From horizontal germs on the open stratum to horizontal disc germs
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Logarithmic tangent directions on an étale chart
-/

section Factors

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal
open AlgebraicChart.Affine

variable {n a r l : ℕ}

/-- Differentiate entries along the logarithmic tangent field. -/
def delta (A : Affine n a) (i : Fin n) (B : Space (n+a) → Rect l r) (x : Space (n+a)) : Rect l r :=
  fun j k => A.logDeriv i (fun y => B y j k) x

/-- The matrix of an integrable connection on the open stratum.
Ambient holomorphic representatives are needed only there. -/
structure Connection (A : Affine n a) (r : ℕ) where
  left : Fin n → Space (n+a) → Mat r
  analytic : ∀ i, HolMat (left i) A.good
  curvature : ∀ x ∈ A.good, ∀ i j,
    delta A i (left j) x + left j x * left i x = delta A j (left i) x + left i x * left j x

variable {A : Affine n a} (D : A.Disc)

def scale (i : Fin n) (z : Space n) :=
  if (D.order i).val < D.s then (1 : ℂ) else (D.ρ : ℂ) / (A.u D.center i + D.ρ * z (D.order i))

theorem scale_eq {z : Space n} (hz : z ∈ polydisc n 32) (i : Fin n) :
    scale D i z = D.factor i (D.lift z) := by rw [scale,Disc.factor,D.coord hz]

theorem scale_analytic {z : Space n} (hz : z ∈ polydisc n 32) (i : Fin n) :
    AnalyticAt ℂ (scale D i) z := by
  unfold scale
  by_cases h : (D.order i).val < D.s
  · simp only [ite_eq_left h]; exact analyticAt_const
  simp only [ite_eq_right h]
  apply analyticAt_const.div (analyticAt_const.add (analyticAt_const.mul (proj_analytic _ _)))
  change A.u D.center i + (D.ρ : ℂ) * z (D.order i) ≠ 0
  rw [← D.coord hz]
  exact D.safe _ (D.within hz) i (mt (D.first i).mpr h)

theorem scale_cross {z : Space n} (hz : z ∈ polydisc n 32) {i j : Fin n} (h : i ≠ j) :
    direction (D.order i) (scale D j) z = 0 := by
  have he : (fun w => scale D j (Function.update z (D.order i) w)) = fun _ => scale D j z := by
    funext w
    simp only [scale,Function.update_of_ne (D.order.injective.ne h.symm)]
  have hd := slice_deriv (scale_analytic D hz j).differentiableAt (D.order i)
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem scale_rule {z : Space n} (hz : z ∈ polydisc n 32) {i j : Fin n} (h : i ≠ j)
    {f : Space (n+a) → ℂ} (hf : DifferentiableAt ℂ f (D.lift z)) :
    mixed D.s (fun w => scale D j w * f (D.lift w)) z (D.order i) =
      (scale D j z * scale D i z) * A.logDeriv i f (D.lift z) := by
  have ha := (scale_analytic D hz j).differentiableAt
  have hb : DifferentiableAt ℂ (fun w => f (D.lift w)) z := hf.comp z (D.selector.analytic _ hz).differentiableAt
  have hd : direction (D.order i) (fun w => scale D j w * f (D.lift w)) z =
      scale D j z * direction (D.order i) (fun w => f (D.lift w)) z := by
    have hh := DFunLike.congr_fun (fderiv_fun_mul ha hb) (Pi.single (D.order i) 1)
    change direction _ _ _ = scale D j z * direction _ _ _ + f (D.lift z) * direction (D.order i) (scale D j) z at hh
    simpa only [scale_cross D hz h,mul_zero,add_zero] using hh
  have hm := D.mixed_log hz hf i
  rw [mixed_direction hb,← scale_eq D hz i] at hm
  have hc : DifferentiableAt ℂ (fun w => scale D j w * f (D.lift w)) z := ha.mul hb
  rw [mixed_direction hc,hd,mul_left_comm,hm,mul_assoc]

end Factors

/-!
## Flat systems on the implicit polydiscs
-/

section Flat

open Matrix SharpLN.LN Boxes AlgebraicChart Horizontal

namespace Connection

variable {n a r l : ℕ} {A : Affine n a} (B : Connection A r) (D : A.Disc)

def coeff (j : Fin n) (z : Space n) := scale D (D.order.symm j) z • B.left (D.order.symm j) (D.lift z)

@[simp] theorem coeff_order (i : Fin n) (z : Space n) :
    B.coeff D (D.order i) z = scale D i z • B.left i (D.lift z) := by
  rw [coeff,Equiv.symm_apply_apply]

theorem coeff_analytic (j : Fin n) : HolMat (B.coeff D j) (regularDisc n D.s 16) := by
  intro a b z hz
  have h := Affine.Model.to_large D (by norm_num) hz
  exact (scale_analytic D h.1 _).mul ((B.analytic _ a b _ (D.into_good h)).comp (D.selector.analytic _ h.1))

theorem cross {z : Space n} (hz : z ∈ regularDisc n D.s 16) {i j : Fin n} (h : i ≠ j) :
    md D.s (D.order i) (B.coeff D (D.order j)) z =
      (scale D j z * scale D i z) • delta A i (B.left j) (D.lift z) := by
  ext t q
  simp only [md,coeff_order,Matrix.smul_apply,smul_eq_mul]
  have hy := Affine.Model.to_large D (by norm_num) hz
  exact scale_rule D hy.1 h (B.analytic _ t q _ (D.into_good hy)).differentiableAt

theorem flat {z : Space n} (hz : z ∈ regularDisc n D.s 16) (i j : Fin n) :
    md D.s i (B.coeff D j) z + B.coeff D j z * B.coeff D i z =
      md D.s j (B.coeff D i) z + B.coeff D i z * B.coeff D j z := by
  obtain ⟨i,rfl⟩ := D.order.surjective i
  obtain ⟨j,rfl⟩ := D.order.surjective j
  by_cases h : i = j
  · subst j; rfl
  have hx := D.into_good (Affine.Model.to_large D (by norm_num) hz)
  rw [B.cross D hz h,B.cross D hz (Ne.symm h),coeff_order,coeff_order,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
    ← smul_add,← smul_add,B.curvature _ hx i j,mul_comm (scale D j z)]

def system : Horizontal.System n D.s r 16 :=
  ⟨D.axes,by norm_num,B.coeff D,B.coeff_analytic D,fun _ hz => B.flat D hz⟩

/-- Intrinsic horizontal germs expressed by holomorphic representatives
in the implicit affine coordinates. -/
def Section (U : Set (Space (n+a))) (X : Space (n+a) → Horizontal.Vector r) :=
  HolVec X (A.good ∩ U) ∧ ∀ x ∈ A.good ∩ U, ∀ j k,
    A.logDeriv j (fun y => X y k) x = (B.left j x *ᵥ X x) k

theorem section_pull {U : Set (Space (n+a))} {X : Space (n+a) → Horizontal.Vector r} (h : B.Section U X) :
    (B.system D).BaseSection (regularDisc n D.s 16 ∩ D.lift ⁻¹' U) (X ∘ D.lift) := by
  constructor
  · intro i z hz
    have hh := Affine.Model.to_large D (by norm_num) hz.1
    exact (h.1 i _ ⟨D.into_good hh,hz.2⟩).comp (D.selector.analytic _ hh.1)
  · intro z hz j k
    obtain ⟨i,rfl⟩ := D.order.surjective j
    have hh := Affine.Model.to_large D (by norm_num) hz.1
    have hx : D.lift z ∈ A.good ∩ U := ⟨D.into_good hh,hz.2⟩
    change mixed D.s (fun w => X (D.lift w) k) z (D.order i) = (B.coeff D (D.order i) z *ᵥ X (D.lift z)) k
    rw [D.mixed_log hh.1 (h.1 k _ hx).differentiableAt,h.2 _ hx,coeff_order,scale_eq D hh.1,Matrix.smul_mulVec]
    rfl

end Connection

end Flat

/-!
## From horizontal germs on the open stratum to horizontal disc germs
-/

section Germ

open Matrix SharpLN.LN Boxes AlgebraicChart Horizontal

namespace Connection

variable {n a r : ℕ} {A : Affine n a} (B : Connection A r) (D : A.Disc)
  {α : Type*} [TopologicalSpace α]

def Branch (W : Set α) (z : α → Space (n+a)) (v : α → Horizontal.Vector r) :=
  ∀ x ∈ W, ∃ U, IsOpen U ∧ z x ∈ U ∧ ∃ X, B.Section U X ∧ ∀ᶠ y in 𝓝[W] x, v y = X (z y)

theorem preimage_open {U : Set (Space (n+a))} (hu : IsOpen U) :
    IsOpen (regularDisc n D.s 16 ∩ D.lift ⁻¹' U) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h := Affine.Model.to_large D (by norm_num) hz.1
  exact inter_mem ((Cover.disc_open.inter Cover.regular_open).mem_nhds hz.1)
    ((D.selector.analytic _ h.1).continuousAt (hu.mem_nhds hz.2))

theorem branch_pull {W : Set α} {z : α → Space n} {u : α → Space (n+a)} {v : α → Horizontal.Vector r}
    (h : B.Branch W u v) (he : ∀ t ∈ W, D.lift (z t) = u t) : (B.system D).Branch W z v := by
  intro x hx hz
  obtain ⟨U,ho,hu,X,hX,hv⟩ := h x hx
  have ht : z x ∈ regularDisc n D.s 16 := ⟨fun i => (hz.1 i).trans (by norm_num),hz.2⟩
  refine ⟨_,preimage_open D ho,inter_subset_left,⟨ht,?_⟩,X ∘ D.lift,B.section_pull D hX,?_⟩
  · change D.lift (z x) ∈ U; rwa [he x hx]
  filter_upwards [self_mem_nhdsWithin,hv] with y hy hh
  rwa [Function.comp_apply,he y hy]

end Connection

end Germ

end
end SharpPeriods.Bundle
