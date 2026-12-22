import KneserJets

/-!
# Bounds for derivatives with respect to the Abel value

If `F = A'`, then `Der F f g` says that on a tail the derivative
of `f` with respect to `A` is `g`. A bound with weight `R` allows
a power of `U` times `R`. The weights used below are one and
`exp (-U)`. Both the power and the tail may depend on the derivative
order. Closure under products and inversion lets us estimate at all
fixed orders without an explicit higher chain rule.
-/

noncomputable section
open Filter
open scoped Topology

namespace KneserJets.Tail

set_option autoImplicit false

abbrev Fn := ℝ → ℝ

def Der (F f g : Fn) : Prop := ∀ᶠ t in atTop, HasDerivAt f (F t * g t) t

def Estimate (U R f : Fn) : Prop :=
  ∀ v : Seq, Tendsto v atTop atTop → Bound (U ∘ v) (R ∘ v) (f ∘ v)

variable {U R F f g h f' g' : Fn}

def delta (F f : Fn) : Fn := fun t => deriv f t / F t

theorem Der.eq_delta (hf : Der F f g) (hF : ∀ᶠ x in atTop, F x ≠ 0) :
    g =ᶠ[atTop] delta F f := by
  filter_upwards [hf,hF] with x hx hn
  dsimp [delta]
  rw [hx.deriv, mul_div_cancel_left₀ _ hn]

theorem Der.congr_left (hf : Der F f g) (he : f =ᶠ[atTop] h) : Der F h g := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp he
  filter_upwards [hf,eventually_gt_atTop b] with x hx hx'
  apply hx.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx'] with y hy
  exact (hb y hy.le).symm

theorem Der.congr_right (hf : Der F f g) (he : g =ᶠ[atTop] h) : Der F f h := by
  filter_upwards [hf,he] with x hx hy
  rwa [← hy]

theorem Der.unique (hf : Der F f g) (hh : Der F f h) (hF : ∀ᶠ x in atTop, F x ≠ 0) :
    g =ᶠ[atTop] h :=
  (hf.eq_delta hF).trans (hh.eq_delta hF).symm

theorem Der.const (c : ℝ) : Der F (fun _ => c) 0 := by
  exact Eventually.of_forall fun x => by simpa using hasDerivAt_const x c

theorem Der.add (hf : Der F f f') (hg : Der F g g') : Der F (f + g) (f' + g') := by
  filter_upwards [hf,hg] with x hx hy
  simpa only [Pi.add_apply, mul_add] using hx.add hy

theorem Der.mul (hf : Der F f f') (hg : Der F g g') :
    Der F (f*g) (f'*g + f*g') := by
  filter_upwards [hf,hg] with x hx hy
  have he : F x * (f'*g + f*g') x = F x * f' x * g x + f x * (F x * g' x) := by
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [he]
  exact hx.mul hy

theorem Der.inv (hf : Der F f f') (hn : ∀ᶠ x in atTop, f x ≠ 0) :
    Der F f⁻¹ ((fun _ => -1)*f'*(f⁻¹*f⁻¹)) := by
  filter_upwards [hf,hn] with x hx hx'
  simpa [div_eq_mul_inv, pow_two, mul_assoc] using hx.inv hx'

theorem Estimate.congr (hf : Estimate U R f) (he : f =ᶠ[atTop] g) : Estimate U R g :=
  fun v hv => (hf v hv).congr ((hv.eventually he).mono fun _ h => congrArg abs h)

theorem Estimate.of_le (k : ℕ) (hf : ∀ᶠ t in atTop, |f t| ≤ U t ^ k * |R t|) :
    Estimate U R f := fun _ hv => ⟨k, hv.eventually hf⟩

theorem Estimate.of_poly (k : ℕ) (hf : ∀ᶠ t in atTop, |f t| ≤ U t ^ k) :
    Estimate U 1 f := Estimate.of_le k (by simpa using hf)

theorem Estimate.add (hf : Estimate U R f) (hg : Estimate U R g) (hu : Tendsto U atTop atTop) :
    Estimate U R (f+g) := fun v hv => (hf v hv).plus (hg v hv) (hu.comp hv)

theorem Estimate.mul (hf : Estimate U R f) (hg : Estimate U 1 g) :
    Estimate U R (f*g) := fun v hv => (hf v hv).times (hg v hv)

def tiny (U : Fn) : Fn := fun x => Real.exp (-U x)

theorem Estimate.decay (hf : Estimate U (tiny U) f) (hu : Tendsto U atTop atTop) :
    Tendsto (fun x => |f x|) atTop (𝓝 0) := by
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro v hv
  exact Small.decay (hf v hv) (hu.comp hv)

/-- Derivatives through order k satisfy the estimate. -/
def Jet (F U R : Fn) : ℕ → Fn → Prop
  | 0, f => Estimate U R f
  | k+1, f => Estimate U R f ∧ ∃ g, Der F f g ∧ Jet F U R k g

variable {k : ℕ}

theorem Jet.base (h : Jet F U R k f) : Estimate U R f := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem Jet.prev (h : Jet F U R (k+1) f) : Jet F U R k f := by
  induction k generalizing f with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨hb,g,hg,hj⟩ := h
    exact ⟨hb,g,hg,ih hj⟩

theorem Jet.congr (h : Jet F U R k f) (he : f =ᶠ[atTop] g) : Jet F U R k g := by
  cases k with
  | zero => exact h.base.congr he
  | succ k =>
    obtain ⟨hb,y,hy,hj⟩ := h
    exact ⟨hb.congr he,y,hy.congr_left he,hj⟩

theorem Jet.add (h : Jet F U R k f) (h' : Jet F U R k g) (hu : Tendsto U atTop atTop) :
    Jet F U R k (f+g) := by
  induction k generalizing f g with
  | zero => exact h.base.add h'.base hu
  | succ k ih =>
    obtain ⟨hb,x,hx,hj⟩ := h
    obtain ⟨hb',y,hy,hj'⟩ := h'
    exact ⟨hb.add hb' hu,_,hx.add hy,ih hj hj'⟩

theorem Jet.mul (h : Jet F U R k f) (h' : Jet F U 1 k g) (hu : Tendsto U atTop atTop) :
    Jet F U R k (f*g) := by
  induction k generalizing f g with
  | zero => exact h.base.mul h'.base
  | succ k ih =>
    have a := h.prev
    have b := h'.prev
    obtain ⟨hb,x,hx,hj⟩ := h
    obtain ⟨hb',y,hy,hj'⟩ := h'
    exact ⟨hb.mul hb',_,hx.mul hy,(ih hj b).add (ih a hj') hu⟩

theorem Jet.const (c : ℝ) (hu : Tendsto U atTop atTop) : Jet F U 1 k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact Estimate.of_poly 1 (by simpa using hu.eventually_ge_atTop |c|)
  | succ k ih => exact ⟨(ih c).base,0,Der.const c,ih 0⟩

theorem Jet.inv (h : Jet F U 1 k f) (hn : ∀ᶠ t in atTop, f t ≠ 0)
    (hb : Estimate U 1 f⁻¹) (hu : Tendsto U atTop atTop) : Jet F U 1 k f⁻¹ := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    have a := ih h.prev
    obtain ⟨_,x,hx,hj⟩ := h
    exact ⟨hb,_,hx.inv hn,((Jet.const (-1) hu).mul hj hu).mul (a.mul a hu) hu⟩

theorem Jet.of_tiny (h : Jet F U (tiny U) k f) (hu : Tendsto U atTop atTop) (V : Fn) :
    Jet F V 1 k f := by
  have hzero (f : Fn) (hf : Estimate U (tiny U) f) : Estimate V 1 f :=
    Estimate.of_poly 0 (by simpa using (hf.decay hu).eventually_le_const zero_lt_one)
  induction k generalizing f with
  | zero => exact hzero f h
  | succ k ih =>
    obtain ⟨hb,y,hy,hj⟩ := h
    exact ⟨hzero f hb,y,hy,ih hj⟩

def All (F U R f : Fn) : Prop := ∀ k, Jet F U R k f

theorem All.base (h : All F U R f) : Estimate U R f := h 0

theorem All.der (h : All F U R f) (hF : ∀ᶠ x in atTop, F x ≠ 0) : Der F f (delta F f) := by
  obtain ⟨_,g,hg,_⟩ := h 1
  exact hg.congr_right (hg.eq_delta hF)

theorem All.diff (h : All F U R f) (hF : ∀ᶠ x in atTop, F x ≠ 0) :
    All F U R (delta F f) := by
  intro k
  obtain ⟨_,g,hg,hj⟩ := h (k+1)
  exact hj.congr (hg.eq_delta hF)

theorem All.add (h : All F U R f) (h' : All F U R g) (hu : Tendsto U atTop atTop) :
    All F U R (f+g) := fun k => (h k).add (h' k) hu

theorem All.mul (h : All F U R f) (h' : All F U 1 g) (hu : Tendsto U atTop atTop) :
    All F U R (f*g) := fun k => (h k).mul (h' k) hu

theorem All.congr (h : All F U R f) (he : f =ᶠ[atTop] g) : All F U R g :=
  fun k => (h k).congr he

end KneserJets.Tail
