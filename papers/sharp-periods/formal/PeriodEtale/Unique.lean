module

public import PeriodEtale.Local

@[expose] public section

/-!
# A horizontal vector determines its analytic germ on the smooth stratum
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN AlgebraicChart Descent Horizontal Matrix Exponential Metric

open scoped Topology
variable {n a r : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r}

theorem agree (h : Descent.Regular A Y) {U V : Set (Space (n+a))}
    {X Z : Space (n+a) → Horizontal.Vector r}
    (hX : Solves A Y U X) (hZ : Solves A Y V Z) {x : Space (n+a)}
    (hx : x ∈ A.part) (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 x) (he : X x = Z x) :
    ∀ᶠ y in 𝓝 x, y ∈ A.part → X y = Z y := by
  obtain ⟨D,hd⟩ := A.disc_exists hx
  have h0 : back D 0 = x := (back_zero D (hd ▸ hx)).trans hd
  have hlim : Tendsto (back D) (𝓝 0) (𝓝 x) := by
    simpa only [h0] using (back_analytic D (zone_zero D)).continuousAt.tendsto
  obtain ⟨b,hb,hi⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((zone_open D).mem_nhds (zone_zero D)) (hlim (inter_mem hu hv)))
  have hz : ball 0 b ⊆ zone D := fun _ hy => (hi hy).1
  have hh := (connection D h hb hz).unique (pull D hz (fun _ hy => (hi hy).2.1) hX)
    (pull D hz (fun _ hy => (hi hy).2.2) hZ) (show X (back D 0) = Z (back D 0) by rwa [h0])
  filter_upwards [(window_open D b).mem_nhds (hd ▸ window_center D hb)] with y hy hy'
  simpa only [Function.comp_apply,back_input D hy' hy.1] using hh hy.2

/-- A common neighborhood works for all choices of the initial vector. -/
structure Chart (A : Affine n a) (Y : LocalCoeffs n a r) (x : A.part) where
  U : Set (Space (n+a))
  op : IsOpen U
  mem : x.val ∈ U
  F : Horizontal.Vector r → Space (n+a) → Horizontal.Vector r
  solves : ∀ v, Solves A Y U (F v)
  bij : ∀ z ∈ A.part ∩ U, Function.Bijective (fun v => F v z)

theorem chart_exists (h : Descent.Regular A Y) (x : A.part) : Nonempty (Chart A Y x) := by
  obtain ⟨D,hd⟩ := A.disc_exists x.prop
  obtain ⟨b,hb,hi⟩ := Metric.mem_nhds_iff.mp ((zone_open D).mem_nhds (zone_zero D))
  have hc := connection D h hb hi
  obtain ⟨F,hF⟩ := hc.fundamental
  refine ⟨⟨window D b,window_open D b,hd ▸ window_center D hb,
    fun v z => F (input D z) *ᵥ v,fun v => push D hi (hF.apply v),?_⟩⟩
  intro z hz
  have hM := hc.invertible hF _ hz.2.2
  refine ⟨Matrix.mulVec_injective_iff_isUnit.mpr hM,fun v => ⟨(F (input D z))⁻¹ *ᵥ v,?_⟩⟩
  exact (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),one_mulVec])

end SharpPeriods.Etale
