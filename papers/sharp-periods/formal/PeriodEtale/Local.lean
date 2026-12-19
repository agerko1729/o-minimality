module

public import PeriodEtale.Window
public import PeriodDescent.Open

@[expose] public section

/-!
# The pullback of a flat intrinsic equation to an ordinary ball
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN AlgebraicChart Descent Horizontal Matrix Exponential Metric

open scoped Topology
variable {n a r : ℕ} {A : Affine n a} (D : A.Disc) {Y : LocalCoeffs n a r}

def coeff (Y : LocalCoeffs n a r) (i : Fin n) := Y i ∘ back D

theorem pull_diff {f : Space (n+a) → ℂ} {z : Space n} (hz : z ∈ zone D)
    (hf : DifferentiableAt ℂ f (back D z)) (i : Fin n) :
    fderiv ℂ (f ∘ back D) z (Pi.single i 1) = partialAt A f i (back D z) := by
  rw [fderiv_comp z hf (back_analytic D hz).differentiableAt,
    ContinuousLinearMap.comp_apply,back_direction D hz]
  rfl

theorem connection (h : Descent.Regular A Y) {b : ℝ} (hb : 0 < b)
    (hi : ball 0 b ⊆ zone D) : Horizontal.Connection (coeff D Y) (ball 0 b) := by
  refine ⟨isOpen_ball,fun i => ball_stable i hb,mem_ball_self hb,?_,?_⟩
  · exact fun i j k x hx => (h.analytic i j k _ (back_into D (hi hx))).comp (back_analytic D (hi hx))
  intro x hx i j
  have hm (s t : Fin n) : dm s (coeff D Y t) x = derivative A (Y t) s (back D x) := by
    ext u v
    exact pull_diff D (hi hx) (h.analytic t u v _ (back_into D (hi hx))).differentiableAt s
  rw [hm,hm]
  exact h.flat _ (back_into D (hi hx)) i j

theorem pull {U : Set (Space (n+a))} {W : Set (Space n)}
    (hi : W ⊆ zone D) (hm : MapsTo (back D) W U)
    {X : Space (n+a) → Horizontal.Vector r} (h : Solves A Y U X) :
    Section W (coeff D Y) (X ∘ back D) := by
  have ht : MapsTo (back D) W (A.part ∩ U) := fun _ hx => ⟨back_into D (hi hx),hm hx⟩
  refine ⟨fun t x hx => (h.1 t _ (ht hx)).comp (back_analytic D (hi hx)),fun i x hx => ?_⟩
  funext t
  exact (pull_diff D (hi hx) (h.1 t _ (ht hx)).differentiableAt i).trans (h.2 _ (ht hx) i t)

def window (b : ℝ) := D.inner ∩ input D ⁻¹' ball 0 b
theorem window_open (b : ℝ) : IsOpen (window D b) :=
  D.inner_open.inter (isOpen_ball.preimage (continuous_iff_continuousAt.mpr fun z => (input_analytic D z).continuousAt))
theorem window_center {b : ℝ} (h : 0 < b) : D.center ∈ window D b :=
  ⟨D.center_inner,by change input D D.center ∈ ball 0 b; rw [input_center]; exact mem_ball_self h⟩

theorem push {b : ℝ} (hi : ball 0 b ⊆ zone D)
    {X : Space n → Horizontal.Vector r} (h : Section (ball 0 b) (coeff D Y) X) :
    Solves A Y (window D b) (X ∘ input D) := by
  refine ⟨fun t z hz => (h.1 t _ hz.2.2).comp (input_analytic D z),?_⟩
  intro z hz i j
  have he := back_input D hz.1 hz.2.1
  have hd := input_direction D (hi hz.2.2) i
  rw [he] at hd
  change fderiv ℂ ((fun y => X y j) ∘ input D) z (A.tangent i z) = _
  rw [fderiv_comp z (h.1 j _ hz.2.2).differentiableAt (input_analytic D z).differentiableAt,
    ContinuousLinearMap.comp_apply,hd]
  have hh := congrFun (h.2 i _ hz.2.2) j
  change fderiv ℂ (fun y => X y j) (input D z) (Pi.single i 1) =
    (Y i (back D (input D z)) *ᵥ X (input D z)) j at hh
  rw [he] at hh
  exact hh

end SharpPeriods.Etale
