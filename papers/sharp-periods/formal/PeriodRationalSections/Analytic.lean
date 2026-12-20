module

public import PeriodAlgebraicBundleSheet.Coordinates
public import PeriodRationalEtale.Theorem

@[expose] public section

/-!
# Local holomorphic lifts give holomorphic interpolation coefficients
-/

namespace SharpPeriods.RationalSections

open Set Function Filter RationalEtale RationalFunctions

set_option autoImplicit false

noncomputable section

/-!
## Analytic recovery of a square linear system
-/

section rSystem

open scoped Classical Topology
variable {n m : ℕ} {M : V n → Matrix (Fin m) (Fin m) ℂ} {z : V n}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) z)
include hM
theorem analytic_det : AnalyticAt ℂ (fun y => (M y).det) z := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ (fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ (fun i _ => hM (σ i) i)))

theorem analytic_solve (h : (M z).det ≠ 0) {f u : V n → V m}
    (hf : ∀ i, AnalyticAt ℂ (fun y => f y i) z)
    (hu : ∀ᶠ y in 𝓝 z, (M y).mulVec (u y) = f y) (i : Fin m) :
    AnalyticAt ℂ (fun y => u y i) z := by
  have hd := analytic_det hM
  have hc : AnalyticAt ℂ (fun y => ((M y).updateCol i (f y)).det) z := by
    apply analytic_det
    intro a b
    simp only [Matrix.updateCol_apply]
    split
    · exact hf a
    exact hM a b
  apply (hc.div hd h).congr
  filter_upwards [hu,hd.continuousAt.eventually_ne h] with y he hn
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((M y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
  have eq : (M y).cramer (f y) = (M y).det • u y := inj (by rw [Matrix.mulVec_cramer,Matrix.mulVec_smul,he])
  change ((M y).updateCol i (f y)).det / (M y).det = u y i
  rw [← Matrix.cramer_apply,eq,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hn]

end rSystem

/-!
## Local holomorphic lifts give holomorphic interpolation coefficients
-/

section rAnalytic

open scoped Classical Topology AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (t : Fin n → R)

structure Local (x : Pt R) where
  g : V n → Pt R
  center : g (coords t x) = x
  analytic : ∀ a, AnalyticAt ℂ (fun y => g y a) (coords t x)
  right : ∀ᶠ y in 𝓝 (coords t x), coords t (g y) = y
  left : ∀ᶠ y in 𝓝 x, g (coords t y) = y

def Holomorphic (f : Pt R → ℂ) := ∀ x, ∃ u : Local t x, AnalyticAt ℂ (f ∘ u.g) (coords t x)

variable {t}
def fromSheet (X : AlgebraicBundleLine.Sheet ℂ R (Fin n)) (x : Pt R) : Local X.frame.x x :=
  let u := (AlgebraicBundleSheet.inverse X x).some
  ⟨u.f,u.center,u.analytic,u.right,u.left⟩

theorem Local.tendsto {x} (u : Local t x) : Tendsto u.g (𝓝 (coords t x)) (𝓝 x) := by
  rw [AffineRings.character_embedding.isInducing.tendsto_nhds_iff]
  apply tendsto_pi_nhds.mpr
  intro a
  have hh := (u.analytic a).continuousAt
  rw [ContinuousAt,u.center] at hh
  exact hh

theorem Local.eq {x} (u v : Local t x) : u.g =ᶠ[𝓝 (coords t x)] v.g := by
  filter_upwards [u.tendsto.eventually v.left,u.right] with y hy he
  rw [he] at hy
  exact hy.symm

theorem Holomorphic.local {f : Pt R → ℂ} (hf : Holomorphic t f) {x} (u : Local t x) :
    AnalyticAt ℂ (f ∘ u.g) (coords t x) := by
  obtain ⟨v,hv⟩ := hf x
  exact hv.congr ((v.eq u).fun_comp f)

theorem analytic_coeff (T : Table t) {f : Pt R → ℂ} (hf : Holomorphic t f) (i : Fin T.m) :
    AnalyticOnNhd ℂ (fun y => T.coeff f y i) (principal T.H) := by
  intro z hz
  let p := fun j => (T.enum hz j).val
  have ep (j) : coords t (p j) = z := (T.enum hz j).property
  choose u hu using fun j => hf (p j)
  let M := fun y => T.mat (fun j => (u j).g y)
  have he : M z = T.mat p := by
    unfold M
    congr 1
    funext j
    simpa only [ep] using (u j).center
  have hd : (M z).det ≠ 0 := by rw [he]; exact T.det hz
  have ha (a b) : AnalyticAt ℂ (fun y => M y a b) z := by
    have hh := (u a).analytic (T.b b)
    rw [ep] at hh
    exact hh
  let v := fun y j => f ((u j).g y)
  refine analytic_solve ha hd (f := v) (fun j => ?_) ?_ i
  · have hh := hu j
    rw [ep] at hh
    exact hh
  have eg : ∀ᶠ y in 𝓝 z, ∀ j, coords t ((u j).g y) = y :=
    eventually_all.mpr fun j => by simpa only [ep] using (u j).right
  filter_upwards [eg,(op T.H).eventually_mem hz] with y ey hy
  funext j
  change (∑ k, (u j).g y (T.b k) * T.coeff f y k) = f ((u j).g y)
  rw [← T.represents f hy _ (ey j)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end rAnalytic

end
end SharpPeriods.RationalSections
