module

public import PeriodAlgebraicBundle.Local
public import PeriodAlgebraicBundle.FieldPoint
public import PeriodCurveTest.Arc
public import PeriodAlgebraicBundle.DiscTransport

@[expose] public section

/-! # Testing the horizontal equation on holomorphic probes -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open SharpLN.LN AlgebraicGeometry
open scoped AlgebraicGeometry Schemes AffineRings

variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M)
    {n : ℕ} {p : Space n → Schemes.Point X} {x v : Space n}

theorem Chart.tangent_exists (hp : Probe p x) (hx : p x ∈ Op.locus C.U) (v : Space n) :
    ∃ δ, Tangent C.U p x v δ := by
  let ψ := Op.char C.U hx
  let _ := ψ.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ C.ring ℂ := IsScalarTower.of_algebraMap_eq fun z => (ψ.commutes z).symm
  let q := fun i => Probe.rate C.U p x v (C.t i)
  let D := Variation.Coordinates.slope ψ (Probe.rate C.U p x v)
    (hp.base C.U v hx) (hp.sum C.U v hx) (hp.product C.U v hx)
  let e := fun i => algebraMap ℂ C.ring (q i)
  let δ : Derivation ℂ C.ring C.ring := ∑ i, e i • C.d i
  have eqn (j) : δ (C.t j) = e j := by
    let f : Derivation ℂ C.ring C.ring →ₗ[C.ring] C.ring :=
      { toFun := fun φ => φ (C.t j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change f (∑ i, e i • C.d i) = _
    rw [map_sum]
    change (∑ i, e i * C.d i (C.t j)) = _
    simp [C.coordinates.dual]
  have he : D = (Algebra.linearMap C.ring ℂ).compDer δ := C.coordinates.separates fun j => by
    change q j = ψ (δ (C.t j))
    rw [eqn]
    exact (ψ.commutes _).symm
  refine ⟨δ,fun a => ?_⟩
  rw [Op.value_eq _ _ hx]
  exact congrArg (fun d : Derivation ℂ C.ring ℂ => d a) he

variable {F : Connection M} {O : Set (Schemes.Point X)} {g : DualSection M}

theorem Horizontal.frame (hg : Horizontal F O g) (hp : Probe p x) (hx : p x ∈ O) (hc : p x ∈ Op.locus C.U) :
    Equation.InFrame F C g p x v := by
  obtain ⟨δ,hδ⟩ := C.tangent_exists hp hc v
  intro j
  refine ⟨hg.analytic p x hp hx _ hc _,?_⟩
  have he := hg.rule p x hp hx C.U hc v δ hδ (C.frame j)
  refine he.trans ?_
  conv_lhs => rw [Fields.expand C.coordinates δ]
  simp only [map_sum,map_smul,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply,Dual.linear _ _ hc]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hδ _).symm

theorem Horizontal.rate (hg : Horizontal F O g) (hp : Probe p x) (hx : p x ∈ O) (hc : p x ∈ Op.locus C.U)
    (i : Fin C.r) :
    fderiv ℂ (fun y => C.vector (p y) (g (p y)) i) x v =
      ∑ j, (∑ k, Probe.rate C.U p x v (C.t k) * Op.value C.U (C.matrix F k i j) (p x)) *
        C.vector (p x) (g (p x)) j := by
  refine (hg.frame C hp hx hc i).2.trans ?_
  have he (k) : Equation.read g C.U p ((F.affine C.U).apply (C.d k) (C.frame i)) x =
      ∑ j, Op.value C.U (C.matrix F k i j) (p x) * C.vector (p x) (g (p x)) j :=
    Dual.coordinates _ _ hc _ _
  simp only [he,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
end SharpPeriods.AlgebraicBundle


end

/-! ## Local uniqueness of a pulled-back horizontal section -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open SharpLN.LN AlgebraicGeometry Metric Matrix
open scoped AlgebraicGeometry Schemes AffineRings

variable {X : Schemes.Space} {M : X.left.Modules}

theorem Op.point_probe (U : Op X) {n : ℕ} (p : Space n → (Op.ring U →ₐ[ℂ] ℂ)) (x : Space n)
    (h : ∀ a, AnalyticAt ℂ (fun z => p z a) x) : Probe (Op.point U ∘ p) x := by
  have hc : ContinuousAt p x := by
    change Filter.Tendsto p _ (@nhds _ (TopologicalSpace.induced _ _) _)
    rw [nhds_induced,tendsto_comap_iff]
    exact continuousAt_pi.mpr fun a => (h a).continuousAt
  refine check_probe U _ _ (Op.mem U _) ((Op.embedding U).continuous.continuousAt.comp hc) fun a => ?_
  have he : Op.value U a ∘ Op.point U ∘ p = fun z => p z a := by
    funext z
    simp only [Function.comp_apply,Op.value_eq _ _ (Op.mem _ _),Op.char_point]
  rw [he]
  exact h a

variable (C : Chart M) (F : Connection M) (p : Space 1 → Schemes.Point X)

/-- The chain rule coefficient for one complex parameter. -/
def Chart.derivMatrix (x : Space 1) : Exponential.Mat C.r := fun i j =>
  ∑ k, Probe.rate C.U p x (Pi.single 0 1) (C.t k) * Op.value C.U (C.matrix F k i j) (p x)

theorem Chart.analytic_derivMatrix {x : Space 1} (hp : Probe p x) (hx : p x ∈ Op.locus C.U) (i j) :
    AnalyticAt ℂ (fun z => C.derivMatrix F p z i j) x := by
  apply Finset.analyticAt_fun_sum
  intro k _
  refine AnalyticAt.mul ?_ (hp.analytic C.U hx _)
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (0 : Fin 1) (1 : ℂ))).analyticAt _).comp
    (hp.analytic C.U hx (C.t k)).fderiv

/-- Any solution through a single fiber functional is the pullback
of the horizontal germ through that functional. -/
theorem Chart.pulled (u : Space 1 → Space C.r)
    (h : ∀ᶠ x in 𝓝 0, Probe p x ∧ p x ∈ Op.locus C.U ∧
      (∀ i, AnalyticAt ℂ (fun z => u z i) x) ∧
      SharpPeriods.Horizontal.dv 0 u x = C.derivMatrix F p x *ᵥ u x) :
    ∃ O, IsOpen O ∧ p 0 ∈ O ∧ ∃ g : DualSection M, Horizontal F O g ∧
      ∀ᶠ x in 𝓝 0, u x = C.vector (p x) (g (p x)) := by
  have h0 := h.self_of_nhds
  obtain ⟨D,hD,_⟩ := C.solutions F (p 0) h0.2.1 (univ_mem)
  let a := (D.basis _ hD).symm ((C.linear _ h0.2.1).symm (u 0))
  let g := D.family a
  let v := fun z => C.vector (p z) (g (p z))
  have hv : v 0 = u 0 := by
    change C.linear _ h0.2.1 (D.family a (p 0)) = _
    rw [← D.eqn _ hD]
    simp only [a,LinearEquiv.apply_symm_apply]
  obtain ⟨b,hb,hp⟩ := Metric.mem_nhds_iff.mp
    (h.and (h0.1.continuous.eventually (D.opened.eventually_mem hD)))
  let B := ball (0 : Space 1) b
  let A := fun _ : Fin 1 => C.derivMatrix F p
  have ha : SharpPeriods.Horizontal.Connection A B :=
    ⟨isOpen_ball,fun i => SharpPeriods.Horizontal.ball_stable i hb,mem_ball_self hb,
      fun _ i j x hx => C.analytic_derivMatrix F p (hp hx).1.1 (hp hx).1.2.1 i j,
      fun _ _ i j => by rw [Subsingleton.elim i j]⟩
  have hu : SharpPeriods.Horizontal.Section B A u :=
    ⟨fun i _ hx => (hp hx).1.2.2.1 i,fun k _ hx => (Fin.eq_zero k) ▸ (hp hx).1.2.2.2⟩
  have hs : SharpPeriods.Horizontal.Section B A v := by
    constructor
    · intro i x hx
      exact (D.flat a).analytic p x (hp hx).1.1 (hp hx).2 C.U (hp hx).1.2.1 (C.frame i)
    intro k x hx
    rw [Fin.eq_zero k]
    funext i
    exact (D.flat a).rate C (hp hx).1.1 (hp hx).2 (hp hx).1.2.1 i
  exact ⟨D.O,D.opened,hD,g,D.flat a,Filter.mem_of_superset (ball_mem_nhds 0 hb) (ha.unique hu hs hv.symm)⟩
end SharpPeriods.AlgebraicBundle


end

/-! ## The horizontal equation above a punctured disc -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Arc

open AlgebraicGeometry SharpLN.LN Matrix
open scoped AlgebraicGeometry Schemes AffineRings

variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {c : ℝ} (A : CurveTest.Arc C.ring c)

def base (w : ℂ) := Op.point C.U (A.point (Complex.exp w))

theorem value (a : C.ring) (w : ℂ) :
    Op.value C.U a (base C A w) = A.point (Complex.exp w) a := by
  rw [base,Op.value_eq _ _ (Op.mem _ _),Op.char_point]

theorem analytic {w : ℂ} (hw : w.re < c) (a : C.ring) :
    AnalyticAt ℂ (fun z => A.point z a) (Complex.exp w) :=
  A.analytic _ _ (Complex.exp_ne_zero _) (by rw [Complex.norm_exp]; exact Real.exp_lt_exp.mpr hw)

theorem probe {n : ℕ} {q : Space n → ℂ} {x : Space n} (hq : AnalyticAt ℂ q x) (hw : (q x).re < c) :
    Probe (base C A ∘ q) x :=
  Op.point_probe C.U _ _ fun a => ((analytic C A hw a).comp (Complex.differentiable_exp.analyticAt _)).comp hq

def axis : Space 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
def shift (w : ℂ) (z : Space 1) := w + axis z

theorem analytic_shift (w : ℂ) (x : Space 1) : AnalyticAt ℂ (shift w) x :=
  analyticAt_const.add (axis.analyticAt x)

theorem direction {w : ℂ} {x : Space 1} {f : ℂ → ℂ} {b : ℂ}
    (hd : HasDerivAt f b (shift w x)) :
    fderiv ℂ (f ∘ shift w) x (Pi.single 0 1) = b := by
  have hs : HasFDerivAt (shift w) axis x := axis.hasFDerivAt.const_add w
  rw [(hd.hasFDerivAt.comp x hs).fderiv]
  change (Pi.single 0 1 : Space 1) 0 * b = b
  simp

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
  simp only [Chart.derivMatrix,he,Function.comp_apply,value,CurveTest.Arc.matrix]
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

end SharpPeriods.AlgebraicBundle.Arc


end

/-! ## Realization of the analytic deck matrix on the dual bundle -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Arc

open AlgebraicGeometry SharpLN.LN Matrix Exponential
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {c : ℝ} (A : CurveTest.Arc C.ring c) (Y : Disc.LogSolution (A.matrix C.t (C.matrix F)) c)

def logCoord (c : ℝ) (w : ℂ) := (c : ℂ) + turn * w

theorem left {w : ℂ} (h : 0 < w.im) : (logCoord c w).re < c := by
  have he : 0 < 2 * Real.pi * w.im := mul_pos (mul_pos zero_lt_two Real.pi_pos) h
  simpa [logCoord,turn,Complex.mul_re,Complex.mul_im] using he

theorem next (w : ℂ) : logCoord c (w+1) = logCoord c w + turn := by
  simp [logCoord,mul_add,add_assoc]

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

theorem monodromy
    (h : ∀ r (N : Mat r), Nonempty (DiscTransport F N) → QuasiUnipotent N) :
    CurveTest.Monodromy C.t (C.matrix F) :=
  fun _ B S => h _ S.M ⟨transport C F B S⟩

end SharpPeriods.AlgebraicBundle.Arc
