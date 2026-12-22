module

public import Speissegger.COne.Link
public import Speissegger.COne.Overlap
public import DulacOmin.FamiliesAnchor

@[expose] public section

/-!
# The outlet normal at a physical passage

Adapted from DulacOmin.Tangency (0BSD). A physical passage
and an analytic monotone passage between the same endpoints
have a common subpassage in the intersection of their open
sets. This suffices to determine the outlet normal.
-/

noncomputable section
open Set Filter Topology Function Dulac Hilbert16 Hilbert16.Holonomy Hilbert16.Assembly
open DulacOmin.Tangency

namespace Speissegger.COne

set_option autoImplicit false

variable {V : Plane → Plane} {x y : Plane} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem residual_normal {U : Set Plane} {r : Ends → ℝ}
    (hV : AnalyticOnNhd ℝ V U) (hx : V x ≠ 0) (hy : V y ≠ 0)
    (hU : IsOpen U) (hp : Surface.Runs V U x y)
    (ha : AnalyticAt ℝ r (x, y)) (hn : fderiv ℝ r (x, y) ≠ 0)
    (he : ∀ᶠ b in 𝓝 (x, y), Surface.Runs V U b.1 b.2 → r b = 0) :
    outlet (fderiv ℝ r (x, y)) ≠ 0 ∧ outlet (fderiv ℝ r (x, y)) (V y) = 0 := by
  have hmem : x ∈ U ∧ y ∈ U := by
    obtain ⟨T,γ,hT,rfl,rfl,hh⟩ := hp
    exact ⟨(hh _ (left_mem_Icc.mpr hT.le)).2,(hh _ (right_mem_Icc.mpr hT.le)).2⟩
  obtain ⟨B⟩ := boxAt (hV x hmem.1) hx
  obtain ⟨D⟩ := boxAt (hV y hmem.2) hy
  obtain ⟨L⟩ := linkAt B D hV hy hU hp
  obtain ⟨w, hw, hw₀, heq⟩ := L.factor ha hn he
  have hz : L.residual (x, y) = 0 := by simp [Link.residual, L.zero]
  have hmul := ha.differentiableAt.hasFDerivAt.unique
    ((hw.differentiableAt.hasFDerivAt.mul L.analytic_residual.differentiableAt.hasFDerivAt
      ).congr_of_eventuallyEq heq)
  have hd := (L.analytic_residual.differentiableAt.hasFDerivAt.comp
    (f := fun z => (x, z)) y (hasFDerivAt_prodMk_right x y)).unique
      (D.analyticξ.differentiableAt.hasFDerivAt.const_sub (L.H (B.ξ x)))
  have hform (v : Plane) : outlet (fderiv ℝ r (x, y)) v =
      w (x, y) * (-fderiv ℝ D.ξ y v) := by
    have h : fderiv ℝ L.residual (x, y) (0, v) = -fderiv ℝ D.ξ y v :=
      DFunLike.congr_fun hd v
    change fderiv ℝ r (x, y) (0, v) = _
    simp [hmul, hz, h]
  constructor
  · intro h
    have he' := hform (Rotation.J (V y))
    rw [D.derivative, h] at he'
    exact hw₀ (by simpa using he'.symm)
  rw [hform, (box_field D).self_of_nhds.2, neg_zero, mul_zero]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {R : Rule P Z} {p : P} {z : Z}

theorem physical_test [FiniteDimensional ℝ Z]
    {U : Set Plane} (hr : Regular V) (ho : IsOpen U) (hV : AnalyticOnNhd ℝ V U)
    (hn : ∀ z ∈ U, (V z).1 ≠ 0) (hxy : Surface.Runs V U x y)
    (hx : V x ≠ 0) (hy : V y ≠ 0)
    (h : Physical R p V (x, y) z) : Test R p V x y z := by
  let a := fderiv ℝ (fun u => (R.eqn p ((x, y), u)).1) z
  have hi : Injective a := (LinearMap.injective_iff_surjective (f := a.toLinearMap)).mpr h.regular
  let A := (LinearEquiv.ofBijective a.toLinearMap ⟨hi, h.regular⟩).toContinuousLinearEquiv
  have hf := R.analytic_eqn p ((x, y), z) h.inside
  have hA (u) : A u = (fderiv ℝ (R.eqn p) ((x, y), z) (0, u)).1 := by
    have hd := (hf.differentiableAt.hasFDerivAt.fst.comp
      (f := fun b => ((x, y), b)) z (hasFDerivAt_prodMk_right (x, y) z)).fderiv
    exact DFunLike.congr_fun hd u
  refine ⟨h.inside, h.solves, A, hA, ?_⟩
  rw [schur_eq_fderiv hf h.analytic h.graph hA h.reduced]
  have hrun := intersection_run hr hn hxy h.passage
  have hz : ∀ᶠ b in 𝓝 (x,y), Surface.Runs V (U ∩ h.U) b.1 b.2 → h.residual b = 0 :=
    h.vanishes.mono fun _ he hp => he (DulacOmin.Monotone.runs_mono inter_subset_right hp)
  exact residual_normal (hV.mono inter_subset_left) hx hy (ho.inter h.open_U) hrun
    h.analytic h.nonzero hz

theorem physical_flip_test [FiniteDimensional ℝ Z]
    {U : Set Plane} (hr : Regular V) (ho : IsOpen U) (hV : AnalyticOnNhd ℝ V U)
    (hn : ∀ z ∈ U, (V z).1 ≠ 0) (hxy : Surface.Runs V U x y)
    (hx : V x ≠ 0) (hy : V y ≠ 0)
    (h : Physical R p V (x, y) z) : Test (flipRule R) p V y x z := by
  have h' : Physical R p (-(-V)) (x, y) z := by rw [neg_neg]; exact h
  have hr' : Regular (-V) := fun z he => (hr z (neg_ne_zero.mp he)).neg
  have hn' : ∀ z ∈ U, ((-V) z).1 ≠ 0 := fun z hz => neg_ne_zero.mpr (hn z hz)
  have ht := physical_test hr' ho hV.neg hn' (reverse_run hxy)
    (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) h'.flip
  simpa [Test] using ht

end Speissegger.COne
