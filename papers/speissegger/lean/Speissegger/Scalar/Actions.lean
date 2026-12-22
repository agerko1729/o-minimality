/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneActionFrame, SceneActionRoot, SceneActionMotion, SceneActionLabel)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields analytic on the square. -/
module

public import Speissegger.Scalar.Bounded

@[expose] public section

/-! # Changing from a logarithmic coordinate to an oriented action -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar.ActionData
open Dulac Diagonal Hilbert16.Interior.Scene.Action Hilbert16.Interior.Scene.Action.Data

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ} {𝒱 : System}
    {r : Fin n → ℚ} {l : ℚ} {b : Space Q n → ℝ} {p : Q} {D : Correction r l b p}
    {U : Generic 𝒱.Index} {a : 𝒱.Index → Space Q n} {B : 𝒱.Index → ℝ}
    {t z : Reading 𝒱} {e : Bool} (A : Data D U a B t)

def rate (_A : Data D U a B t) (x : Point 𝒱.Index) := D.rate (Damping.arg r a t x)

theorem realized (ht : Realized U t) : Realized U A.w := by
  have ha := (Damping.represent_arg (a := a) ht).compact A.point D.analytic_g
  have hh := (Realized.parameter U A.k).pair (ht.pair ha)
  exact hh.map (v := fun w : ℝ × Plane => w.1*Real.exp ((l:ℝ)*(w.2.1+w.2.2)))
    (Bridge.Code.first.mul ((Bridge.Code.const _).mul (Bridge.Code.second.fst.add Bridge.Code.second.snd)).exp)
    fun _ => analyticAt_fst.mul (analyticAt_const.mul
      ((analyticAt_fst.comp analyticAt_snd).add (analyticAt_snd.comp analyticAt_snd))).rexp'

omit [FiniteDimensional ℝ Q] in
theorem jacobian (hs : ∀ᶠ x in U.tested, Smooth t x) :
    ∀ᶠ x in U.tested, Smooth A.w x ∧ 0 < rate A x ∧
      ∀ v, speed A.w x v = (l:ℝ)*A.w x*rate A x*speed t x v := by
  filter_upwards [hs,A.point.eventually D.near] with x ht h
  have hd := D.action_deriv (a x.1) h (A.k x.1)
  exact ⟨hd.differentiableAt.comp x.2 (f := fun y => t (x.1,y)) ht,h.positive,
    fun _ => ht.change (f := fun u => D.action (a u) (A.k u)) hd⟩

theorem frame (H : LocalFrame 𝒱 U t z e) (hs : ∀ᶠ x in U.tested, Smooth t x) :
    ∃ b, LocalFrame 𝒱 U A.w z b := by
  obtain ⟨i,hi⟩ := sign_positive (show (l:ℝ) ≠ 0 by exact_mod_cast A.active)
  refine ⟨Damping.flip i e,realized A H.clock,H.state,H.vertical,?_,?_⟩
  · filter_upwards [jacobian A hs,H.inc,A.pos] with x hd ht hp
    rw [hd.2.2,Damping.flipped]
    convert mul_pos (mul_pos (mul_pos hi hp) hd.2.1) ht using 1; ring
  filter_upwards [H.cross,jacobian A hs] with x hc hd
  obtain ⟨v,hv,hh⟩ := hc
  exact ⟨v,by rw [hd.2.2,hv,mul_zero],hh⟩

omit [FiniteDimensional ℝ Q] in
theorem speed_eq (hs : ∀ᶠ x in U.tested, Smooth t x) :
    ∀ᶠ x in U.tested, ∀ v, sign A.e*(1+A.ratio x)*speed A.w x v =
      gain l B t x*b (Damping.arg r a t x)*speed t x v := by
  filter_upwards [jacobian A hs,A.unit,A.point.eventually D.near,A.pos] with x hd he hh hp v
  rw [hd.2.2,hh.factor,← mul_assoc (gain _ _ _ _),he]
  unfold ratio rate
  field_simp

end Speissegger.Scalar.ActionData
end

/-! # Logarithmic action for a large weighted damping term -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar.ActionRoot
open Dulac Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} {𝒱 : System}
    {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
    (D : Root.Normal r l f p y) {U : Generic 𝒱.Index}
    {a : 𝒱.Index → Space Q n} {B : 𝒱.Index → ℝ}
    {t z : Reading 𝒱} {b : Bool} (A : Action.Data D.clock U a B t)

def clock (x : Point 𝒱.Index) :=
  sign (!A.e)*(Real.log (A.k x.1)+(l:ℝ)*D.clock.time (a x.1) (t x))

theorem action {x : Point 𝒱.Index} (hp : 0 < A.k x.1) :
    Additive.action (!A.e) (clock D A x) = A.w x := by
  have he (e : Bool) (t : ℝ) : Additive.slope e (sign e*t) = t := by cases e <;> simp [Additive.slope,sign]
  rw [Additive.action,clock,he,Real.exp_add,Real.exp_log hp]
  rfl

def initial (x : 𝒱.Index) : Space Q n :=
  ((a x).1,fun i => (a x).2 i * Real.exp (-(r i/l:ℚ)*Real.log (A.k x)))

def weights (i : Fin n) := orient (!A.e) (r i / l)

theorem weight_ne (hr : ∀ i, r i ≠ 0) (i : Fin n) : weights D A i ≠ 0 :=
  orient_ne (div_ne_zero (hr i) A.active) _

theorem profiles (x : Point 𝒱.Index) :
    monomials (weights D A) (initial D A x.1) (clock D A x) =
      warp r D.clock.g (Damping.arg r a t x) := by
  unfold Damping.arg
  rw [warp_monomials]
  unfold weights clock
  rw [orient_profiles]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [monomials,Correction.time,initial,mul_assoc,← Real.exp_add,Rat.cast_div]
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast A.active
  congr 2
  field_simp
  ring

theorem dt {x : Point 𝒱.Index} (ht : Smooth t x)
    (h : D.clock.At (Damping.arg r a t x)) (v : Plane) :
    speed (clock D A) x v = sign (!A.e)*(l:ℝ)*D.clock.rate (Damping.arg r a t x)*speed t x v := by
  have he := ((((D.clock.time_deriv h).const_mul (l:ℝ)).const_add (Real.log (A.k x.1))).const_mul (sign (!A.e)))
  have hh := ht.change (v := v)
    (f := fun u s => sign (!A.e)*(Real.log (A.k u)+(l:ℝ)*D.clock.time (a u) s)) he
  unfold clock Damping.arg
  simpa only [mul_assoc] using hh

variable [FiniteDimensional ℝ Q]

theorem realized (ht : Realized U t) : Realized U (clock D A) := by
  have hc := Damping.represent_time D true ht A.point
  have hp := Realized.parameter U (fun x => Real.log (A.k x))
  have he := (hp.pair hc).map (v := fun x : Plane => sign (!A.e)*(x.1+(l:ℝ)*x.2))
    ((Bridge.Code.const _).mul (Bridge.Code.first.add ((Bridge.Code.const _).mul .second)))
    fun _ => analyticAt_const.mul (analyticAt_fst.add (analyticAt_const.mul analyticAt_snd))
  exact he.congr (.of_forall fun x => by simp [clock,Damping.time,Damping.clock,sign])

theorem frame (H : LocalFrame 𝒱 U t z b) (hs : Tendsto z U.tested (𝓝 y))
    (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x) :
    ∃ i, LocalFrame 𝒱 U (clock D A) (Damping.state D a t z) i := by
  obtain ⟨i,hi⟩ := Action.sign_positive (mul_ne_zero (Action.sign_nonzero (!A.e)) (show (l:ℝ) ≠ 0 by exact_mod_cast A.active))
  have hj := Damping.frame D H A.point hs ht true
  have hh := A.point.eventually D.clock.near
  refine ⟨Damping.flip i b,realized D A H.clock,hj.state,H.vertical,?_,?_⟩
  · filter_upwards [ht,hh,H.inc] with x hx he hp
    rw [dt D A hx.1 he,Damping.flipped]
    convert mul_pos (mul_pos hi he.positive) hp using 1; ring
  filter_upwards [ht,hh,hj.cross] with x hx he hc
  obtain ⟨v,hv,hz⟩ := hc
  rw [Damping.dt D true hx.1 he] at hv
  have h₀ := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (Action.sign_nonzero _) he.positive.ne')
  exact ⟨v,by rw [dt D A hx.1 he,h₀,mul_zero],hz⟩

end Speissegger.Scalar.ActionRoot
end

/-! # Exact pushforward to the large-action damping rule -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar.ActionRoot
open Dulac Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} {𝒱 : System}
    {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
    (D : Root.Normal r l f p y) {U : Generic 𝒱.Index}
    {a : 𝒱.Index → Space Q n} {B : 𝒱.Index → ℝ}
    {t z : Reading 𝒱} {b : Bool} (A : Action.Data D.clock U a B t) (hr : ∀ i, r i ≠ 0)

def force (w : KernelArg Q n) := (l:ℝ)⁻¹*D.coupled ((w.1,w.2.1),w.2.2)
def model := box (weights D A) (weight_ne D A hr) 0 (force D)
def param (u : 𝒱.Index) : Box.Params Q n := ((initial D A u).1,(initial D A u).2,A.γ u)

theorem analytic_force : AnalyticAt ℝ (force D) (p,0,0) := analyticAt_const.mul
  (D.analytic_coupled.comp_of_eq ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd)) rfl)

theorem input (x : Point 𝒱.Index) :
    (model D A hr).X (param D A x.1) (clock D A x) = (warp r D.clock.g (Damping.arg r a t x)).2 := by
  rw [model,param,box_X,profiles]

theorem velocity {x : Point 𝒱.Index} {s : ℝ} (hp : 0 < A.k x.1)
    (hu : Action.gain l B t x*D.clock.unit (Damping.arg r a t x) = (l:ℝ)*sign A.e*(A.w x+A.γ x.1))
    (hz : D.coupled (((a x.1).1,0),s) = 0) :
    Additive.velocity (!A.e) (model D A hr) (param D A x.1) (clock D A x) s*(sign (!A.e)*(l:ℝ)) =
      Action.gain l B t x*D.clock.unit (Damping.arg r a t x)*s +
        D.coupled (warp r D.clock.g (Damping.arg r a t x),s) := by
  let u := warp r D.clock.g (Damping.arg r a t x)
  have he : ((a x.1).1,u.2) = u := rfl
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast A.active
  rw [Additive.velocity,input,action D A hp,hu]
  change (Additive.slope (!A.e) 1 * ((l:ℝ)⁻¹*D.coupled (((a x.1).1,u.2),s)-
    (l:ℝ)⁻¹*D.coupled (((a x.1).1,0),s))-(A.w x+A.γ x.1)*s)*(sign (!A.e)*(l:ℝ)) = _ + D.coupled (u,s)
  rw [he,hz]
  cases A.e <;> simp only [Additive.slope,sign,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring

theorem motion (hs : Tendsto z U.tested (𝓝 y)) (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
    (he : ∀ᶠ x in U.tested, speed z x ((𝒱.V x.1) x.2) =
      Action.gain l B t x*f (Damping.arg r a t x,z x)*speed t x ((𝒱.V x.1) x.2)) :
    ∀ᶠ x in U.tested, speed (Damping.state D a t z) x ((𝒱.V x.1) x.2) =
      Additive.velocity (!A.e) (model D A hr) (param D A x.1) (clock D A x) (Damping.state D a t z x)*
        speed (clock D A) x ((𝒱.V x.1) x.2) := by
  filter_upwards [ht,he,(A.point.prodMk_nhds hs).eventually D.near,A.positive,A.unit,
    A.point.fst_nhds.eventually D.zero] with x ht he h hp hu hz
  rw [Damping.relation D true ht.1 ht.2 h _ he,Damping.dt D true ht.1 h.regular,dt D A ht.1 h.regular,
    ← velocity D A hr hp hu (hz _ 0).2]
  simp only [sign,↓reduceIte,one_mul,mul_assoc]

theorem limit (hs : Tendsto z U.tested (𝓝 y)) :
    Tendsto (argument (model D A hr) (param D A) (clock D A) (Damping.state D a t z)) U.tested (𝓝 (p,0,0)) := by
  have ht := D.root.hψ.continuousAt.tendsto.comp (A.point.prodMk_nhds hs)
  rw [change_anchor] at ht
  have hw := (analytic_warp r D.clock.analytic_g).continuousAt.tendsto.comp A.point
  rw [warp_zero] at hw
  refine (hw.fst_nhds.prodMk_nhds (hw.snd_nhds.prodMk_nhds ht)).congr' (.of_forall fun x => ?_)
  exact Prod.ext rfl (Prod.ext (input D A hr x).symm rfl)

end Speissegger.Scalar.ActionRoot
end

/-! # A full large-action terminal at a simple limiting root -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ} {𝒱 : System}
    {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
    {U : Generic 𝒱.Index} {a : 𝒱.Index → Space Q n} {B : 𝒱.Index → ℝ}
    {t z : Reading 𝒱} {b : Bool}

theorem LocalFrame.large (H : LocalFrame 𝒱 U t z b) (M : Box Q n) (q : 𝒱.Index → Box.Params Q n) (up : Bool)
    (hr : Bridge.listed M.layers) (ha : AnalyticAt ℝ M.f (p,0,0))
    (hl : Tendsto (argument M q t z) U.tested (𝓝 (p,0,0)))
    (hv : Tendsto (fun x => (q x.1).2.2/Additive.action up (t x)) U.tested (𝓝 0))
    (hw : ∀ L : ℝ, 0 < L → ∀ᶠ x in U.tested, L < Additive.action up (t x))
    (he : ∀ᶠ x in U.tested, speed z x ((𝒱.V x.1) x.2) =
      Additive.velocity up M (q x.1) (t x) (z x)*speed t x ((𝒱.V x.1) x.2)) : covered 𝒱 U := by
  intro T hT
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hT.large (pack Q) M up hr ha
  let δ := min (Additive.cap M.layers A.amplitude) A.G.cap
  have hd : 0 < δ := lt_min (div_pos A.positive (Real.exp_pos _)) A.G.pos
  have hi := hl.eventually (near_input ho hd)
  have hv := hv.abs.eventually_lt_const (show |(0:ℝ)| < A.width by simpa using A.pos)
  have hw := (hw (A.low+1) (by linarith [A.nonneg])).mono fun _ h => (lt_add_one _).trans h
  refine H.cover q ((he.and hi).and (hv.and hw)) fun P D g hD =>
    ⟨.large (pack Q) n M O K ρ ρ A D up g,Bridge.large g A up hD hO hC,?_⟩
  intro a p S hq hR hF hh x y hr
  have he : Additive.Relation M D up g p (oriented b (𝒱.V a)) S := by
    intro u hu
    rw [hF.time u hu,hF.state u hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1.1 b
  have hi (u) (hu : u ∈ S) :
      (g p).1 ∈ O.U ∧ ‖M.X (g p) (D.time p u)‖ < Additive.cap M.layers A.amplitude ∧ |D.state p u| < A.G.cap := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact ⟨(hh u hu).1.2.1, (hh u hu).1.2.2.1.trans_le (min_le_left ..), (hh u hu).1.2.2.2.trans_le (min_le_right ..)⟩
  have hv (u) (hu : u ∈ S) : |Additive.detuning D up g (p,u)| < A.width := by
    change |(g p).2.2/Additive.action up (D.time p u)| < _
    rw [hq,hF.time u hu]
    exact (hh _ hu).2.1
  have hw (u) (hu : u ∈ S) : A.low < Additive.action up (D.time p u) := by
    rw [hF.time u hu]
    exact (hh _ hu).2.2
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  refine ⟨hR,hv,he,fun u hu => (hi u hu).2.2.le.trans A.G.small,hx.1,hx.2.1,hy.2.1,hx.2.2,?_⟩
  unfold Additive.q peak
  split
  · exact hw _ hr.start
  exact hw _ hr.stop

namespace ActionRoot

theorem cover (D : Root.Normal r l f p y) (A : Action.Data D.clock U a B t) (hr : ∀ i, r i ≠ 0)
    (H : LocalFrame 𝒱 U t z b) (hs : Tendsto z U.tested (𝓝 y)) (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
    (he : ∀ᶠ x in U.tested, speed z x ((𝒱.V x.1) x.2) =
      Action.gain l B t x*f (Damping.arg r a t x,z x)*speed t x ((𝒱.V x.1) x.2)) : covered 𝒱 U := by
  obtain ⟨i,F⟩ := frame D A H hs ht
  refine F.large (model D A hr) (param D A) (!A.e) (profile_grid _ (weight_ne D A hr)) (analytic_force D) (limit D A hr hs) ?_ ?_ (motion D A hr hs ht he)
  · refine A.limit.congr' ?_
    filter_upwards [A.positive] with x hx
    rw [action D A hx]
    rfl
  intro L hL
  filter_upwards [A.positive,A.high L hL] with x hx hh
  rw [action D A hx]
  exact hh

end ActionRoot
end Speissegger.Scalar
end
