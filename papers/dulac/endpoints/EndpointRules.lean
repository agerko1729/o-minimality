module
public import Hilbert16.Interior.BridgeSupply

/-!
# The five equations in the endpoint comparison

Compare Definitions 4.1–4.5 of the Hilbert16 expository article with
the fields used by `Hilbert16.Interior.Bridge.Supply`. The identities
hold pointwise, also for kernels without any regularity assumption.
A uniqueness argument identifies endpoints when both inputs are
valid. Existence on suitably chosen domains is a separate step
in the comparison of structures.
-/

@[expose] public section
noncomputable section
open Set Hilbert16.Interior
namespace DulacOmin.EndpointRules
set_option autoImplicit false

variable {Q : Type} {m n : ℕ}

/-- For an exponential layer, true means based at time zero. -/
def exponential (left : Bool) (speed t : ℝ) : ℝ :=
  Real.exp (-speed * (if left then t else 1-t))

def profiles (E : Profile n) (a : Amplitudes n) (L t : ℝ) (i : Fin n) :=
  a i * exponential (E.endAt i) (E.r i * L) t

/-- Keep the gains independent, setting unused slots to zero. -/
def slots (weighted long : Bool) (L b B c : ℝ) : Fin 5 → ℝ :=
  if long then (if weighted then ![L,0,B,0,1] else ![L,b,0,c,1]) else ![L,b,0,0,1]

def BoxRule : Prop :=
  ∀ (Q : Type) (n : ℕ) (D : Box Q n) (long : Bool) (p : Q) (a : Amplitudes n)
    (L b B c t z : ℝ),
    let F := D.f (p,profiles D.layers a L t,z)
    let F₀ := D.f (p,0,z)
    let E := exponential D.start (D.lam * L) t
    (D.model long).field ((p,a,slots D.weighted long L b B c),t,z) =
      if D.weighted then (if long then L*B*E*F else b*E*F)
      else (if long then b*F₀ + L*c*(F-F₀) else b*F)

theorem box_rule : BoxRule := by
  intro Q n D long p a L b B c t z
  have hv : D.layers.val a L t = profiles D.layers a L t := rfl
  cases long <;> cases hw : D.weighted <;>
    simp [hw,slots,Box.model,Model.field,Model.tensor,Model.reset,Box.drop,
      exponential,layer,side,mul_assoc,hv]

def DampedRule : Prop :=
  ∀ (Q : Type) (n : ℕ) (D : Damped Q n) (p : Q) (a : Amplitudes n) (L W t z : ℝ),
    D.weighted = false →
    D.F ((p,a,L,W),t,z) = -W*z + L * (D.f (p,profiles D.layers a L t,z) - D.f (p,0,z))

theorem damped_rule : DampedRule := by
  intro Q n D p a L W t z hw
  have hv : D.layers.val a L t = profiles D.layers a L t := rfl
  simp [hw,Damped.F,Damped.model,Damped.encode,Model.field,Model.tensor,Model.reset,Box.drop,hv]

def mixed (C : TwoClock.Cone m n) (a : Amplitudes n) (L W t : ℝ) (j : Fin n) :=
  a j * exponential (C.fast.left j) (C.fast.α j*L + C.fast.β j*W) t

def slow (C : TwoClock.Cone m n) (b : Amplitudes m) (W t : ℝ) (i : Fin m) :=
  b i * exponential (C.slow.left i) (C.slow.β i*W) t

def TwoRule : Prop :=
  ∀ (Q : Type) (m n : ℕ) (C : TwoClock.Cone m n)
    (f : KernelArg (Q × Amplitudes m) n → ℝ) (p : Q)
    (b : Amplitudes m) (a : Amplitudes n) (L W t z : ℝ),
    (∀ i, C.slow.α i = 0 ∧ 0 < C.slow.β i) →
    ((L,W) ∈ C.region.U ↔ 0 < L ∧ C.low*L < W ∧ W < C.high*L ∧
      ∀ j, C.minimum j*L < C.fast.α j*L + C.fast.β j*W) ∧
    ((∀ i, Bridge.rational (C.slow.β i)) →
      (∀ j, Bridge.rational (C.fast.α j) ∧ Bridge.rational (C.fast.β j)) → Bridge.lattice C) ∧
    C.kernel.field f (((p,b),a,L,W),t,z) =
      L * (f ((p,slow C b W t),mixed C a L W t,z) - f ((p,slow C b W t),0,z))

theorem two_rule : TwoRule := by
  intro Q m n C f p b a L W t z hp
  have hs (i) : C.slow.speed (L,W) i = C.slow.β i*W := by
    simp [TwoClock.Rates.speed,(hp i).1]
  refine ⟨?_,?_,?_⟩
  · rw [C.mem_region]
    constructor
    · rintro ⟨hL,hl,hh,_,h⟩
      exact ⟨hL,hl,hh,h⟩
    rintro ⟨hL,hl,hh,h⟩
    have hw : 0 < W := lt_of_le_of_lt (mul_nonneg C.nonneg hL.le) hl
    exact ⟨hL,hl,hh,fun i => by rw [hs]; exact mul_pos (hp i).2 hw,h⟩
  · intro h₁ h₂
    refine ⟨1,zero_lt_one,?_,?_⟩
    · simpa using h₁
    simpa using h₂
  have hv : C.slow.val b (L,W) t = slow C b W t := by
    funext i
    simp [TwoClock.Rates.val,layer,side,hs,slow,exponential]
  have hu : C.fast.val a (L,W) t = mixed C a L W t := by
    funext i
    simp [TwoClock.Rates.val,TwoClock.Rates.speed,layer,side,mixed,exponential]
  simp [Residual.field,TwoClock.Cone.kernel,hv,hu]

open Hilbert16.Interior.Additive (Params lower corrected delta span upper clock)

/-- For absolute powers, true denotes the lower end. At the upper
end the denominator is the corrected coordinate, not the abscissa. -/
def powerProfile (low : Bool) (r : ℝ) (v : Params) (w : ℝ) : ℝ :=
  if low then (w / lower v) ^ (-r) else (w / corrected v) ^ r

def powers (E : Profile n) (a : Amplitudes n) (v : Params) (w : ℝ) (i : Fin n) :=
  a i * powerProfile (E.endAt i) (E.r i) v w

/-- Translate absolute bases to time bases. A decreasing traversal
interchanges the two ends. -/
def timeBases (E : Profile n) (up : Bool) : Profile n :=
  ⟨fun i => if E.endAt i then up else !up, E.r, E.positive⟩

/-- Include the clock recovery, the upper-amplitude correction and
the root equation for both orientations. -/
def RootRule : Prop :=
  ∀ (Q : Type) (n : ℕ) (E : Profile n) (up : Bool) (f : KernelArg Q n → ℝ)
    (p : Q) (a : Amplitudes n) (v : Params) (t z : ℝ),
    0 < lower v → lower v < corrected v → |delta v| < 1/2 →
    let V := upper v
    let U := Real.log (V / lower v)
    let w := lower v * Real.exp (U * (if up then t else 1-t))
    let T := timeBases E up
    lower v < V ∧ clock v V = corrected v ∧
    (∀ X, lower v ≤ X → clock v X = corrected v → X = V) ∧
    (∀ i, Additive.rescale T up v a i =
      if E.endAt i then a i else a i * (V / corrected v) ^ E.r i) ∧
    T.val (Additive.rescale T up v a) U t = powers E a v w ∧
    (Additive.kernel T up).field f ((p,a,v),t,z) =
      -U*(w+delta v*lower v)*z + (if up then 1 else -1)*U*(f (p,powers E a v w,z)-f (p,0,z))

private theorem root_profile (E : Profile n) (up : Bool) (a : Amplitudes n)
    {v : Params} (h : Additive.Corner v) (t : ℝ) :
    (timeBases E up).val (Additive.rescale (timeBases E up) up v a) (span v) t =
      powers E a v (Additive.point up v t) := by
  let w := Additive.point up v t
  have hp := h.pos.trans_le h.order
  have hv := h.pos.trans_le h.correct.1
  have hw : 0 < w := mul_pos h.pos (Real.exp_pos _)
  have hl : Real.log (w / lower v) = span v * side up t := by
    rw [show w = lower v * Real.exp (span v * side up t) from rfl,
      mul_div_cancel_left₀ _ h.pos.ne', Real.log_exp]
  have hu : Real.log (w / corrected v) =
      Real.log (upper v / corrected v) - span v * side (!up) t := by
    rw [Real.log_div hw.ne' hp.ne',Real.log_div hv.ne' hp.ne',
      show w = lower v * Real.exp (span v * side up t) from rfl,
      upper,Real.log_mul h.pos.ne' (Real.exp_ne_zero _),
      Real.log_mul h.pos.ne' (Real.exp_ne_zero _), Real.log_exp,Real.log_exp]
    cases up <;> simp only [side,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;> ring
  funext i
  change _ = a i * powerProfile (E.endAt i) (E.r i) v w
  have he : (!up) ≠ up := by cases up <;> decide
  cases e : E.endAt i
  · simp only [Profile.val,Additive.rescale,timeBases,e,Bool.false_eq_true,he,↓reduceIte,
      powerProfile,layer,Additive.endUnit]
    rw [Real.rpow_def_of_pos (div_pos hw hp), hu, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Profile.val,Additive.rescale,timeBases,e,↓reduceIte,powerProfile,layer]
  rw [Real.rpow_def_of_pos (div_pos hw h.pos), hl]
  congr 2
  ring

theorem root_rule : RootRule := by
  intro Q n E up f p a v t z hq ho hd
  have h : Additive.Corner v := ⟨hq,ho.le,hd⟩
  have hs : Real.log (upper v / lower v) = span v := by
    rw [upper,mul_div_cancel_left₀ _ hq.ne', Real.log_exp]
  have hp := root_profile E up a h t
  dsimp only
  rw [hs]
  refine ⟨h.strict ho, h.correct.2, fun _ hl he => (h.unique hl he).symm, ?_, hp, ?_⟩
  · intro i
    have hu : 0 < upper v / corrected v := div_pos (hq.trans_le h.correct.1) (hq.trans ho)
    have he : (!up) ≠ up := by cases up <;> decide
    cases e : E.endAt i <;>
      simp [Additive.rescale,timeBases,e,he,Additive.endUnit,Real.rpow_def_of_pos hu,mul_comm]
  simp only [Residual.field,Additive.kernel,hp,Additive.slope,Additive.point,side]
  cases up <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring

/-- In this exponential the distance uses the corrected clock.
The exponent of the power keeps the same sign at both bases. -/
def fastProfile (low : Bool) (r β : ℝ) (v : Params) (w : ℝ) : ℝ :=
  let A := if low then lower v else corrected v
  (w/A)^β * Real.exp (-4*r*|clock v w - A|)

def fast (E : Profile n) (β a : Amplitudes n) (v : Params) (w : ℝ) (i : Fin n) :=
  a i * fastProfile (E.endAt i) (E.r i) (β i) v w

def AnnulusRule : Prop :=
  ∀ (Q : Type) (m n : ℕ) (S : Profile m) (E : Profile n) (β : Amplitudes n)
    (f : KernelArg (Q × Amplitudes m) n → ℝ)
    (p : Q) (b : Amplitudes m) (a : Amplitudes n) (v : Params) (t z : ℝ),
    0 < lower v → lower v < corrected v → |delta v| < 1/2 → t ∈ Icc 0 1 →
    let w := lower v + (upper v - lower v)*t
    let y := powers S b v w
    let u := fast E β a v w
    Additive.powers S b v w = y ∧ Additive.quick E β a v w = u ∧
    (Additive.Annulus.kernel S E β).field f (((p,b),a,v),t,z) =
      (upper v - lower v)*(f ((p,y),u,z) - f ((p,y),0,z))

private theorem fast_profile {v : Params} (h : Additive.Corner v)
    {w : ℝ} (hw : w ∈ Icc (lower v) (upper v)) (e : Bool) (r β : ℝ) :
    Additive.fast e r β v w = fastProfile e r β v w := by
  have hp := h.pos.trans_le hw.1
  have hl : lower v ≤ clock v w := by
    rw [← Additive.clock_lower h.pos]
    exact h.mono.monotoneOn (mem_Ici.mpr le_rfl) hw.1 hw.1
  have hu : clock v w ≤ corrected v := by
    rw [← h.correct.2]
    exact h.mono.monotoneOn hw.1 h.correct.1 hw.2
  cases e
  · simp only [Additive.fast,Additive.exponent,Additive.anchor,rate,fastProfile,
      Bool.false_eq_true,↓reduceIte, abs_of_nonpos (sub_nonpos.mpr hu),
      Real.rpow_def_of_pos (div_pos hp (h.pos.trans_le h.order)), ← Real.exp_add]
    congr 1
    ring
  simp only [Additive.fast,Additive.exponent,Additive.anchor,rate,fastProfile,
    ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hl),
    Real.rpow_def_of_pos (div_pos hp h.pos), ← Real.exp_add]
  congr 1
  ring

theorem annulus_rule : AnnulusRule := by
  intro Q m n S E β f p b a v t z hq ho hd ht
  have h : Additive.Corner v := ⟨hq,ho.le,hd⟩
  let w := Additive.line v t
  have hw : w ∈ Icc (lower v) (upper v) := h.line_mem ht
  have hs : Additive.powers S b v w = powers S b v w := by
    funext i
    unfold Additive.powers Additive.slow powers
    rw [fast_profile h hw]
    cases S.endAt i <;> simp [rate,fastProfile,powerProfile]
  have hf : Additive.quick E β a v w = fast E β a v w := by
    funext i
    unfold Additive.quick fast
    rw [fast_profile h hw]
  refine ⟨hs,hf,?_⟩
  change (upper v-lower v)*
    (f ((p,Additive.powers S b v w),Additive.quick E β a v w,z) -
      f ((p,Additive.powers S b v w),0,z)) - 0*z = _
  rw [hs,hf,zero_mul,sub_zero]
  rfl

/-- Compare even different parameter spaces. Validity asks for
a solution on [0,1] with a jointly analytic field along its graph.
Equality of the fields is needed only at the two fixed parameters
and only for times in [0,1]. -/
def EndpointAgreement : Prop :=
  ∀ (P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (F : P × Dulac.Plane → ℝ) (G : Q × Dulac.Plane → ℝ) (p : P) (q : Q) (ζ : ℝ),
    (p,ζ) ∈ valid F → (q,ζ) ∈ valid G →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, F (p,t,z) = G (q,t,z)) →
    endpoint F (p,ζ) = endpoint G (q,ζ)

/-- As in `Dulac.GermFlow.Solution.unique`, use Lipschitz estimates on the
union of the two solution graphs. This permits a different analytic
continuation on either side of a time endpoint. -/
theorem endpoint_agreement : EndpointAgreement := by
  intro P Q _ _ _ _ F G p q ζ hF hG he
  obtain ⟨f,hf⟩ := hF
  obtain ⟨g,hg⟩ := hG
  rw [hf.endpoint,hg.endpoint]
  let x := fun t => (t,f t)
  let y := fun t => (t,g t)
  let V := fun w : Dulac.Plane => lift F (p,w)
  let W := fun w : Dulac.Plane => lift G (q,w)
  have hx (t) (ht : t ∈ Time) : HasDerivAt x (V (x t)) t := (hf.lifted t ht).1
  have hy (t) (ht : t ∈ Time) : HasDerivAt y (W (y t)) t := (hg.lifted t ht).1
  have hc : ContinuousOn x Time := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hd : ContinuousOn y Time := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  let A := x '' Time ∪ y '' Time
  have hA : IsCompact A :=
    (isCompact_Icc.image_of_continuousOn hc).union (isCompact_Icc.image_of_continuousOn hd)
  have eq : EqOn V W A := by
    rintro _ (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩) <;> exact Prod.ext rfl (he t ht _)
  have hl : LocallyLipschitzOn A V := by
    rintro _ (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · have h : ContDiffAt ℝ 1 V (x t) :=
        (hf.lifted t ht).2.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
      obtain ⟨k,B,hB,hk⟩ := h.exists_lipschitzOnWith
      exact ⟨k,B,nhdsWithin_le_nhds hB,hk⟩
    have h : ContDiffAt ℝ 1 W (y t) :=
      (hg.lifted t ht).2.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    obtain ⟨k,B,hB,hk⟩ := h.exists_lipschitzOnWith
    refine ⟨k,B ∩ A,Filter.inter_mem (nhdsWithin_le_nhds hB) self_mem_nhdsWithin,?_⟩
    intro w hw u hu
    rw [eq hw.2,eq hu.2]
    exact hk hw.1 hu.1
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hA hl
  have hxa (t) (ht : t ∈ Time) : x t ∈ A := Or.inl ⟨t,ht,rfl⟩
  have hya (t) (ht : t ∈ Time) : y t ∈ A := Or.inr ⟨t,ht,rfl⟩
  have hy' (t) (ht : t ∈ Time) : HasDerivAt y (V (y t)) t := by
    rw [eq (hya t ht)]
    exact hy t ht
  have hxy : EqOn x y Time := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => V) (s := fun _ => A) (fun _ _ => hK) hc
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hxa t (Ico_subset_Icc_self ht)) hd
    (fun t ht => (hy' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hya t (Ico_subset_Icc_self ht)) (Prod.ext rfl (hf.1.trans hg.1.symm))
  exact congrArg Prod.snd (hxy (right_mem_Icc.mpr zero_le_one))

end DulacOmin.EndpointRules
