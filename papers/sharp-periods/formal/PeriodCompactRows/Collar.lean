module

public import PeriodCompactRows.Horizontal

@[expose] public section

/-!
# The deep upper half-plane and a punctured neighborhood of zero
-/

noncomputable section

namespace SharpPeriods.CompactRows

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)

theorem real_part (z : ℂ) : (logCoord c z).re=c-(2*Real.pi)*z.im := by
  simp [logCoord,Exponential.turn,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]

theorem deep {q : ℂ → Prop} (h : ∀ᶠ t in 𝓝[≠] 0,q t) :
    ∃ a : ℝ,0≤a ∧ ∀ z,High z a → q (atDisc (c:=c) z) := by
  obtain ⟨r,hr,p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨max 0 ((c-Real.log r)/(2*Real.pi)),le_max_left _ _,fun z e => p ?_ (Complex.exp_ne_zero _)⟩
  have k := (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mp (lt_of_le_of_lt (le_max_right _ _) e)
  rw [dist_zero_right,atDisc,Complex.norm_exp,real_part,←Real.exp_log hr,Real.exp_lt_exp]
  linarith

theorem lift (a : ℝ) (e : ℕ) (he : 0<e) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0,∃ z,0<z.im ∧ High z a ∧ logCoord c z=e*Complex.log t ∧ atDisc (c:=c) z=t^e := by
  filter_upwards [BoundaryDisc.near (c:=(c-2*Real.pi*max 0 a)/e)] with t ht
  have k := (lt_div_iff₀ (by exact_mod_cast he : (0:ℝ)<e)).mp (BoundaryDisc.real_log ht)
  have v : ((e:ℂ)*Complex.log t).re= (Complex.log t).re*e := by simp [Complex.mul_re,mul_comm]
  obtain ⟨z,hz,w⟩ := BoundaryTransport.logs (c:=c) (w:=(e:ℂ)*Complex.log t)
    (by rw [v];exact k.trans_le (sub_le_self _ (by positivity)))
  refine ⟨z,hz,?_,w,?_⟩
  · have r := congrArg Complex.re w
    rw [real_part,v] at r
    have s : 2*Real.pi*max 0 a<2*Real.pi*z.im := by linarith
    exact (le_max_right _ _).trans_lt ((mul_lt_mul_iff_right₀ (by positivity : 0<2*Real.pi)).mp s)
  simp only [atDisc,w,Complex.exp_nat_mul,Complex.exp_log ht.1]

theorem mark (a : ℝ) : ∃ z,High z a := ⟨⟨0,a+1⟩,lt_add_one a⟩
theorem next {a : ℝ} {z : ℂ} (t : High z a) : High (z+1) a := by simpa [High] using t


end SharpPeriods.CompactRows
