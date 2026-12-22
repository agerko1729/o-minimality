module

public import Speissegger.Recovery.PoincareBase
public import Speissegger.Recovery.SphereSegment
public import Speissegger.Recovery.Time

@[expose] public section

/-!
# Velocity in the Poincaré hemisphere

On the upper hemisphere the positive factor w^d/w preserves
the direction of the original planar field. On every actual
finite segment the height coordinate stays positive, negative
or identically zero according to its starting value.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Connector DulacOmin

namespace Speissegger.Sphere.Poincare

set_option autoImplicit false

def dehom (p : Space) := (p.1.1/p.2,p.1.2/p.2)
def upper (z : Plane) := (Real.sqrt (size z))⁻¹ • ((z,1) : Space)

variable {d : ℕ} {p : Space} {γ : ℝ → Space} {t : ℝ}

theorem height_dehom (h : p.2 ≠ 0) : p.2 • ((dehom p,1) : Space) = p := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp [dehom] <;> field_simp

theorem lift_dehom (q : Data d) (h : p.2 ≠ 0) :
    lift q p = p.2^d • ((planar q (dehom p),0) : Space) := by
  calc
    _ = lift q (p.2 • ((dehom p,1) : Space)) := congrArg _ (height_dehom h).symm
    _ = _ := lift_degree q _ _

theorem upper_height (z : Plane) : 0 < (upper z).2 := by
  dsimp [upper]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (size_pos z))) zero_lt_one

theorem upper_mem (z : Plane) : upper z ∈ globe := by
  have hp := Real.sqrt_pos.mpr (size_pos z)
  have h := Real.sq_sqrt (size_pos z).le
  change dot (upper z) (upper z) = 1
  unfold upper
  rw [dot_smul,dot_swap,dot_smul]
  field_simp
  rw [h]
  dsimp [dot,size]
  ring

theorem dehom_upper (z : Plane) : dehom (upper z) = z := by
  have hp := Real.sqrt_pos.mpr (size_pos z)
  apply Prod.ext <;> dsimp [dehom,upper] <;> field_simp

theorem upper_dehom (hg : p ∈ globe) (hh : 0 < p.2) : upper (dehom p) = p := by
  have he : size (dehom p) = (p.2⁻¹)^2 := by
    unfold size dehom
    field_simp
    change p.1.1*p.1.1+p.1.2*p.1.2+p.2*p.2=1 at hg
    nlinarith
  rw [upper,he,Real.sqrt_sq (inv_nonneg.mpr hh.le),inv_inv,height_dehom hh.ne']

theorem dehom_deriv (q : Data d) (h : HasDerivAt γ (field d (q,γ t)) t) (hh : (γ t).2 ≠ 0) :
    HasDerivAt (fun s => dehom (γ s)) (((γ t).2^d/(γ t).2) • planar q (dehom (γ t))) t := by
  let x := field d (q,γ t)
  have hx : HasDerivAt (fun s => (γ s).1.1) x.1.1 t := by simpa [x] using h.hasFDerivAt.fst.fst.hasDerivAt
  have hy : HasDerivAt (fun s => (γ s).1.2) x.1.2 t := by simpa [x] using h.hasFDerivAt.fst.snd.hasDerivAt
  have hz : HasDerivAt (fun s => (γ s).2) x.2 t := by simpa [x] using h.hasFDerivAt.snd.hasDerivAt
  apply ((hx.div hz hh).prodMk (hy.div hz hh)).congr_deriv
  dsimp only [x,field]
  rw [lift_dehom q hh]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem factor_pos (p : Space) (h : 0 < p.2) (d : ℕ) : 0 < p.2^d/p.2 :=
  div_pos (pow_pos h _) h

theorem height_factor (q : Data d) {H : Set Space} {s t : ℝ}
    (h : Segment (fun z => field d (q,z)) H γ s t) :
    ∀ u ∈ Icc s t, ∃ c : ℝ, 0 < c ∧ (γ u).2 = c * (γ s).2 := by
  let f := fun z : Space => dot z (lift q z)
  have hf : Continuous f := by
    have hv (z : Space) : AnalyticAt ℝ (lift q) z :=
      (((analytic_hom (q.1,z)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).prod
        ((analytic_hom (q.2,z)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).prod analyticAt_const
    exact continuous_iff_continuousAt.mpr fun z => (analytic_dot analyticAt_id (hv z)).continuousAt
  let clip := fun u : ℝ => max s (min u t)
  have hclip : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have hc (u) : clip u ∈ Icc s t := ⟨le_max_left _ _,max_le h.lt.le (min_le_right _ _)⟩
  let g := fun u => f (γ (clip u))
  have hγ : ContinuousOn γ (Icc s t) := fun _ hu => (h.deriv _ hu).continuousAt.continuousWithinAt
  have hg : Continuous g := hf.comp (hγ.comp_continuous hclip hc)
  let F := fun u : ℝ => ∫ v in s..u, g v
  let G := fun u => Real.exp (F u) * (γ u).2
  have hd (u) (hu : u ∈ Icc s t) : HasDerivAt G 0 u := by
    have he : g u = dot (γ u) (lift q (γ u)) := by simp only [g,clip,min_eq_left hu.2,max_eq_right hu.1,f]
    have hF : HasDerivAt F (g u) u := (hg.integral_hasStrictDerivAt s u).hasDerivAt
    have hZ : HasDerivAt (fun v => (γ v).2) (field d (q,γ u)).2 u := by
      simpa using (h.deriv u hu).hasFDerivAt.snd.hasDerivAt
    apply (hF.exp.mul hZ).congr_deriv
    rw [he]
    dsimp [field,lift]
    ring
  intro u hu
  have he : G u = G s := by
    rcases hu.1.eq_or_lt with rfl | hlt
    · rfl
    have hsub : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
    obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) hlt
      (fun _ hv => (hd _ (hsub hv)).continuousAt.continuousWithinAt)
      (fun _ hv => hd _ (hsub (Ioo_subset_Icc_self hv)))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hlt).ne')
  have hs : G s = (γ s).2 := by simp [G,F]
  rw [hs] at he
  exact ⟨(Real.exp (F u))⁻¹,inv_pos.mpr (Real.exp_pos _),by rw [← he]; simp [G]⟩

end Speissegger.Sphere.Poincare
