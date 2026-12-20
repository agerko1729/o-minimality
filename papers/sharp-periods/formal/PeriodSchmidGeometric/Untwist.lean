module

public import PeriodSchmidGeometric.Opposite

@[expose] public section

/-!
# Untwisting on the power cover using the actual coordinate change
-/

noncomputable section

namespace SharpPeriods.SchmidGeometric

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)


abbrev coord (c : ℝ) (e : ℕ) (w : ℂ) := Arc.logCoord (c/e) w
abbrev parameter (c : ℝ) (e : ℕ) (w : ℂ) := Complex.exp (coord c e w)
abbrev time (c : ℝ) (e : ℕ) (w : ℂ) := w+((c/e:ℝ):ℂ)/turn

theorem time_mul (w : ℂ) : time c e w * turn = coord c e w := by
  unfold time coord Arc.logCoord
  rw [add_mul,div_mul_cancel₀ _ Exponential.turn_ne_zero]
  ring

theorem coord_mul (he : 0<e) (w : ℂ) : (e:ℂ)*coord c e w=Arc.logCoord c (e*w) := by
  have u : (e:ℂ)≠0 := by exact_mod_cast he.ne'
  unfold coord Arc.logCoord
  push_cast
  field_simp

theorem covered (he : 0<e) (w : ℂ) : parameter c e w ^ e=Complex.exp (Arc.logCoord c (e*w)) := by
  rw [parameter,← Complex.exp_nat_mul,coord_mul he]

theorem enters {w : ℂ} (hw : w∈Hodge.upper) : parameter c e w∈BoundaryDisc.puncture (c/e) :=
  ⟨Complex.exp_ne_zero _,by rw [parameter,Complex.norm_exp,Real.exp_lt_exp];exact Arc.left hw⟩

theorem twist {w : ℂ} (hw : w∈Hodge.upper) (X : HodgeWeights.Flag P) {v : Vec C.r}
    (t : v∈BoundaryMixed.actual D C G.toGerm Q X (parameter c e w)) :
    H D C G Y (e*w) (v ᵥ* BoundaryDisc.power Q.B (coord c e w))∈X _ := by
  change _∈BoundaryTransport.flatSpace D.image (BoundaryTransport.pull D C G Y) X (e*w)
  rw [BoundaryTransport.spatial D.image C G Y (SchmidFrames.scale hw he)]
  obtain ⟨x,u,rfl⟩ := t
  rw [covered he] at u
  refine ⟨x,u,?_⟩
  change x ᵥ* Y.Y _=(x ᵥ* BoundaryDisc.frame _ _ (Complex.exp _)) ᵥ* _
  rw [vecMul_vecMul,BoundaryDisc.reconstruct _ _ Q.deck (Arc.left hw)]
  change x ᵥ* Y.Y _=x ᵥ* Y.Y ((e:ℂ)*coord c e w)
  rw [coord_mul he]

theorem aligned (w : ℂ) : time c e w=(w/Complex.I+((c/e:ℝ):ℂ)/turn/Complex.I)*Complex.I := by
  rw [add_mul,div_mul_cancel₀ _ Complex.I_ne_zero,div_mul_cancel₀ _ Complex.I_ne_zero]

abbrev offset (c : ℝ) (e : ℕ) := ((c/e:ℝ):ℂ)/turn/Complex.I

theorem tilted (t : ℝ) : time c e (SchmidPure.height t)=((t:ℂ)^2+offset c e)*Complex.I := by
  rw [aligned,SchmidPure.height,mul_div_cancel_right₀ _ Complex.I_ne_zero]

theorem tilted_bar (t : ℝ) :
    star (time c e (SchmidPure.height t))=((t:ℂ)^2+star (offset c e))*(-Complex.I) := by
  rw [tilted,star_mul',star_add,star_pow]
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.conj_I]


end SharpPeriods.SchmidGeometric
