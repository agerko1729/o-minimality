module

public import PeriodAlgebraicBundle.Disc
public import PeriodBoundaryRegular.Theorem
public import PeriodRelativeBettiDisc.Criterion

@[expose] public section

/-!
# One turn of the given punctured disc through its meromorphic chart
-/

namespace SharpPeriods.BoundaryTransport

open Set Function Filter Topology Matrix AlgebraicGeometry AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Pulling the horizontal equation along a meromorphic disc
-/

section d9tube

open SharpLN.LN Exponential
open AlgebraicBundle.Arc (axis shift analytic_shift direction logCoord left next)
open scoped Classical AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {c : ℝ}
def Wide {R : Type} [CommRing R] [Algebra ℂ R] (G : RelativeBetti.DiscMonodromy.Germ R) (c : ℝ) :=
  ∀ (z : ℂ),z≠0 → ‖z‖<Real.exp c → ∀a,AnalyticAt ℂ (fun w=>G.point w a) z

structure Tube (R : Type) [CommRing R] [Algebra ℂ R] (c : ℝ) extends RelativeBetti.DiscMonodromy.Germ R where
  wide : Wide toGerm c
variable (A : Tube C.ring c)
abbrev Tube.matrix {R : Type} [CommRing R] [Algebra ℂ R] (B : Tube R c) {r n : ℕ}
    (t : Fin n→R) (Y : Fin n → BoundaryLattice.Sq R r) := BoundaryRegular.equation B.toGerm t Y


def base (w : ℂ) := Op.point C.U (A.point (Complex.exp w))

theorem value (a : C.ring) (w : ℂ) :
    Op.value C.U a (base C A w) = A.point (Complex.exp w) a := by
  rw [base,Op.value_eq _ _ (Op.mem _ _),Op.char_point]

theorem analytic {w : ℂ} (hw : w.re < c) (a : C.ring) :
    AnalyticAt ℂ (fun z => A.point z a) (Complex.exp w) :=
  A.wide _ (Complex.exp_ne_zero _) (by rw [Complex.norm_exp]; exact Real.exp_lt_exp.mpr hw) a

theorem probe {n : ℕ} {q : Space n → ℂ} {x : Space n} (hq : AnalyticAt ℂ q x) (hw : (q x).re < c) :
    Probe (base C A ∘ q) x :=
  Op.point_probe C.U _ _ fun a => ((analytic C A hw a).comp (Complex.differentiable_exp.analyticAt _)).comp hq

theorem matrix {w : ℂ} {x : Space 1} (hw : (shift w x).re < c) :
    C.derivMatrix F (base C A ∘ shift w) x = A.matrix C.t (C.matrix F) (Complex.exp (shift w x)) := by
  let z := shift w x
  have he (a : C.ring) : Probe.rate C.U (base C A ∘ shift w) x (Pi.single 0 1) a =
      Complex.exp z * deriv (fun t => A.point t a) (Complex.exp z) := by
    have hh := ((analytic C A hw a).differentiableAt.hasDerivAt).comp z (Complex.hasDerivAt_exp z)
    rw [Probe.rate,show Op.value C.U a ∘ base C A ∘ shift w =
      ((fun t => A.point t a) ∘ Complex.exp) ∘ shift w from funext fun u => value C A _ _]
    exact (direction hh).trans (mul_comm _ _)
  ext i j
  simp only [Chart.derivMatrix,he,Function.comp_apply,value,Tube.matrix,BoundaryRegular.equation]
  rfl

variable (Y : Disc.LogSolution (A.matrix C.t (C.matrix F)) c) (v : Space C.r)

def col (z : ℂ) := Y.Y z *ᵥ v

theorem ode {w : ℂ} (hw : w.re < c) (i : Fin C.r) :
    HasDerivAt (fun z => col C F A Y v z i)
      ((A.matrix C.t (C.matrix F) (Complex.exp w) *ᵥ col C F A Y v w) i) w := by
  rw [col,mulVec_mulVec]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (Y.eqn w hw i j).mul_const (v j)

theorem hol {w : ℂ} (hw : w.re < c) (i : Fin C.r) : AnalyticAt ℂ (fun z => col C F A Y v z i) w := by
  have h : DifferentiableOn ℂ (fun z => col C F A Y v z i) {z | z.re < c} :=
    fun _ hz => (ode C F A Y v hz i).differentiableAt.differentiableWithinAt
  exact h.analyticAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw)

theorem along {w : ℂ} (hw : w.re < c) :
    ∃ O, IsOpen O ∧ base C A w ∈ O ∧ ∃ g : DualSection M, Horizontal F O g ∧
      ∀ᶠ z in 𝓝 w, col C F A Y v z = C.vector (base C A z) (g (base C A z)) := by
  let p := base C A ∘ shift w
  have he : shift w 0 = w := by simp [shift]
  obtain ⟨O,ho,hO,g,hg,h⟩ := C.pulled F p (col C F A Y v ∘ shift w) (by
    have hlt : ∀ᶠ z in 𝓝 0, (shift w z).re < c := by
      have h0 := (analytic_shift w 0).continuousAt
      rw [ContinuousAt,he] at h0
      exact h0.eventually ((isOpen_lt Complex.continuous_re continuous_const).eventually_mem hw)
    filter_upwards [hlt] with x hx
    refine ⟨probe C A (analytic_shift w x) hx,Op.mem _ _,fun i => (hol C F A Y v hx i).comp (analytic_shift w x),?_⟩
    rw [show p = base C A ∘ shift w from rfl,matrix C F A hx]
    funext i
    exact direction (ode C F A Y v hx i))
  let s := fun z : ℂ => fun _ : Fin 1 => z-w
  have hs : Tendsto s (𝓝 w) (𝓝 0) := by
    have hh : ContinuousAt s w := continuousAt_pi.mpr fun _ => continuousAt_id.sub continuousAt_const
    simpa only [ContinuousAt,show s w = 0 from funext fun _ => sub_self _] using hh
  refine ⟨O,ho,by simpa only [p,Function.comp_apply,he] using hO,g,hg,?_⟩
  filter_upwards [hs.eventually h] with z hz
  have eqn : shift w (s z) = z := by change w + (z-w) = z; abel
  rw [← eqn]
  exact hz

end d9tube

/-!
## Analytic transport of actual dual frames on the logarithmic cover
-/

section d9tr

open SharpLN.LN Exponential
open AlgebraicBundle.Arc (axis shift analytic_shift direction logCoord left next)
open scoped Classical AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {c : ℝ}
variable (A : Tube C.ring c) (Y : Disc.LogSolution (A.matrix C.t (C.matrix F)) c)

theorem periodic (w : ℂ) : base C A (w+turn) = base C A w := by
  unfold base
  rw [Complex.exp_add,turn,Complex.exp_two_pi_mul_I,mul_one]

def frame (z : ℂ) : Space C.r ≃ₗ[ℂ] Dual M (base C A z) :=
  (if h : z.re < c then
    LinearEquiv.ofInjectiveEndo (Y.Y z).mulVecLin (Matrix.mulVec_injective_iff_isUnit.mpr (Y.unit z h))
   else LinearEquiv.refl ℂ _).trans (C.linear _ (Op.mem C.U _)).symm

theorem coords {z : ℂ} (hz : z.re < c) (v : Space C.r) :
    C.vector _ (frame C F A Y z v) = col C F A Y v z := by
  change C.linear _ (Op.mem _ _) (frame C F A Y z v) = _
  rw [frame,dite_eq_left hz]
  exact (C.linear _ (Op.mem C.U _)).apply_symm_apply _

private theorem compare {x y : Schemes.Point X} (he : x = y) (hx : x ∈ Op.locus C.U)
    {v : Dual M x} {w : Dual M y} (h : C.vector x v = C.vector y w) : HEq v w := by
  subst y
  exact heq_of_eq ((C.linear x hx).injective h)

/-- The positive deck generator on the upper half-plane acts
by the original logarithmic monodromy matrix. -/
def transport : DiscTransport F Y.M where
  p := base C A ∘ logCoord c
  b z := frame C F A Y (logCoord c z)
  analytic z hz := by
    have h : AnalyticAt ℂ (logCoord c ∘ axis) (fun _ => z) :=
      analyticAt_const.add (analyticAt_const.mul (axis.analyticAt _))
    exact probe C A h (left hz)
  flat z hz v := by
    obtain ⟨O,ho,hO,g,hg,h⟩ := along C F A Y v (left (c := c) hz)
    have hc : Continuous (logCoord c) := continuous_const.add (continuous_const.mul continuous_id)
    refine ⟨O,ho,hO,g,hg,?_⟩
    filter_upwards [hc.continuousAt.eventually h,
      (isOpen_lt continuous_const Complex.continuous_im).eventually_mem hz] with u hu he
    exact (C.linear _ (Op.mem _ _)).injective ((coords C F A Y (left he) v).trans hu)
  periodic z _ := by rw [Function.comp_apply,Function.comp_apply,next,periodic]
  shift z hz v := by
    have hx := left (c := c) hz
    have hy := left (c := c) (w := z+1) (by simpa using hz)
    have he : base C A (logCoord c (z+1)) = base C A (logCoord c z) := by rw [next,periodic]
    apply compare C he (Op.mem _ _)
    rw [coords C F A Y hy,coords C F A Y hx,col,col,next,Y.deck _ hx,mulVec_mulVec]

end d9tr

/-!
## One turn of the given punctured disc through its meromorphic chart
-/

section d9turn

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical AlgebraicGeometry Schemes
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} (D : GeometricPeriods.Image P)
  (C : Chart D.M) {c r : ℝ} (A : Tube C.ring c) (Y : Disc.LogSolution (A.matrix C.t (C.matrix D.F)) c)
  (f : C(punctured r,Schemes.Point X))

theorem uniform (h : AlgebraicBundle.Rational D.F) :
    (Y.M ^ exponent C.r - 1)^C.r = 0 :=
  uniform_disc D (transport C D.F A Y) (BoundaryRegular.logarithmic _ ((rational_iff _).mp h C) Y).2

theorem generator (h : Near f C.U A.toGerm) :
    ∃(z:ℂ) (hz:0<z.im) (u:left r),Lifted (f.comp (parameter r)) u (translate r u)
      (project D (transport C D.F A Y) (straight z) (straight_upper hz)) := by
  obtain ⟨d,hr,hc,he⟩ := ((eventually_le_atBot r).and ((eventually_le_atBot c).and (CurveTest.small h))).exists
  obtain ⟨z,hz,hl⟩ := low hc
  let a := straight z
  let v : C(unitInterval,left r) :=
    ⟨fun t => ⟨Arc.logCoord c (a t),(hl t).trans_le hr⟩,
      (continuous_const.add (continuous_const.mul a.continuous)).subtype_mk _⟩
  have hv : v 1 = translate r (v 0) := by
    apply Subtype.ext
    change Arc.logCoord c (a 1) = Arc.logCoord c (a 0) + Exponential.turn
    rw [a.target,a.source,Arc.next]
  refine ⟨z,hz,v 0,⟨v,rfl,hv⟩,fun t => ?_⟩
  have hh : ‖(parameter r (v t)).val‖ < Real.exp d := by
    change ‖Complex.exp (Arc.logCoord c (a t))‖ < _
    rw [Complex.norm_exp]
    exact Real.exp_lt_exp.mpr (hl t)
  exact (he _ (parameter r (v t)).property.1 hh (parameter r (v t)).property).symm

end d9turn

end
end SharpPeriods.BoundaryTransport
