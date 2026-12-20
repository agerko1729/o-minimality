module

public import PeriodBoundaryPull.Theorem
public import PeriodBoundaryRegular.Adic

@[expose] public section

/-!
# The invariant ring and field of a ramified disc
-/

namespace SharpPeriods.BoundaryCyclic

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Deck rotations on the field of convergent meromorphic germs
-/

section d12roots

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
abbrev Root := ↥(rootsOfUnity e ℂ)
abbrev cover := BoundaryPull.power e (NeZero.pos e)
variable {e}
abbrev val (u : Root e) : ℂ := u.val.val
abbrev cst (u : Root e) : K := algebraMap ℂ K (val u)
omit [NeZero e] in
theorem root (u : Root e) : val u^e=1 := (mem_rootsOfUnity' _ _).mp u.prop
omit [NeZero e] in
theorem not_zero (u : Root e) : val u≠0 := u.val.ne_zero
omit [NeZero e] in
theorem val_one : val (1:Root e)=1 := rfl
omit [NeZero e] in
theorem val_mul (u v:Root e) : val (u*v)=val u*val v := rfl
omit [NeZero e] in
theorem scalar_root (u : Root e) : cst u^e=1 := by rw [cst,←map_pow,root,map_one]
theorem size : Nat.card (Root e)=e := (Complex.isPrimitiveRoot_exp _ (NeZero.ne e)).card_rootsOfUnity

def rotate (u : Root e) : Change :=
  ⟨fun z=>val u*z,analyticAt_const.fun_mul analyticAt_id,mul_zero _,Filter.Eventually.mono self_mem_nhdsWithin
    fun _ h=>mul_ne_zero (not_zero _) h⟩
abbrev action (u : Root e) := (rotate u).field

omit [NeZero e] in
theorem param (u : Root e) : action u t=cst u*t := by
  apply (rotate u).parameter.unique
  rw [cst,DiscGerm.scalar]
  exact (Rep.const _).mul Rep.parameter
omit [NeZero e] in
theorem one (x:K) : action (1:Root e) x=x := by
  refine (((rotate _).rep (fn_rep x)).congr ?_).unique (fn_rep x)
  exact .of_forall fun z=>by change fn x (1*z)=fn x z;rw [one_mul]
omit [NeZero e] in
theorem mul (u v:Root e) (x:K) : action (u*v) x=action u (action v x) := by
  refine (((rotate _).rep (fn_rep x)).congr ?_).unique ((rotate u).rep ((rotate v).rep (fn_rep x)))
  exact .of_forall fun z=>by change fn x (val (u*v)*z)=fn x (val v*(val u*z));rw [val_mul,mul_comm (val u),mul_assoc]

theorem after (u:Root e) : ((cover e).after (rotate u)).field=(cover e).field :=
  Change.field_eq _ (.of_forall fun z=>by change (val u*z)^e=z^e;rw [mul_pow,root,one_mul])

theorem fixed (u:Root e) (x:K) : action u ((cover e).field x)=(cover e).field x :=
  DFunLike.congr_fun (((cover e).field_after (rotate u)).symm.trans (after u)) x

def Invariant (e:ℕ) (x:K) := ∀u:Root e,action u x=x

end d12roots

/-!
## Descent of holomorphic germs under the power map
-/

section d12quot

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
def pick (z:ℂ) := if z=0 then 0 else Complex.exp (Complex.log z/e)

omit [NeZero e] in
theorem pick_zero : pick e 0=0 := by simp [pick]
theorem power (z:ℂ) : pick e z ^ e=z := by
  by_cases he : z=0
  · simp only [he,pick_zero,zero_pow (NeZero.ne e)]
  rw [pick,ite_eq_right he,←Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne e)),Complex.exp_log he]
theorem continuous : ContinuousAt (pick e) 0 := by
  refine Metric.continuousAt_iff.mpr fun ε hε=>⟨ε^e,pow_pos hε e,fun z hz=>?_⟩
  rw [pick_zero,dist_zero_right,←pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (NeZero.ne e),←norm_pow,power]
  simpa only [dist_zero_right] using hz

theorem compare {z w:ℂ} (h:z^e=w^e) : ∃u:Root e,z=val u*w := by
  by_cases hw : w=0
  · rw [hw,zero_pow (NeZero.ne e)] at h
    exact ⟨1,by rw [hw,mul_zero];exact (pow_eq_zero_iff (NeZero.ne e)).mp h⟩
  have hz : z≠0 := fun hv=>pow_ne_zero e hw (h.symm.trans (by rw [hv,zero_pow (NeZero.ne e)]))
  let u := Units.mk0 (z/w) (div_ne_zero hz hw)
  have hu : u∈rootsOfUnity e ℂ := (mem_rootsOfUnity' _ _).mpr (by
    change (z/w)^e=1
    rw [div_pow,h,div_self (pow_ne_zero e hw)])
  exact ⟨⟨u,hu⟩,(div_mul_cancel₀ z hw).symm⟩

theorem local_pick (z:ℂ) (hz:z≠0) : ∃ f:ℂ→ℂ,AnalyticAt ℂ f z ∧ f z=pick e z ∧
    ∀ᶠw in 𝓝 z,f w^e=w := by
  let f := fun w:ℂ=>pick e z*Complex.exp (Complex.log (w/z)/e)
  have hp : AnalyticAt ℂ (fun w:ℂ=>Complex.log (w/z)) z := (analyticAt_id.div_const).clog (by simp [hz])
  refine ⟨f,analyticAt_const.mul hp.div_const.cexp,by simp [f,hz],?_⟩
  filter_upwards [eventually_ne_nhds hz] with w hw
  rw [show f w=pick e z*Complex.exp (Complex.log (w/z)/e) from rfl,mul_pow,power,
    ←Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne e)),
    Complex.exp_log (div_ne_zero hw hz),mul_div_cancel₀ _ hz]

theorem descend_hol {g:ℂ→ℂ} (hg:AnalyticAt ℂ g 0)
    (hi : ∀ᶠz in 𝓝 (0:ℂ),∀u:Root e,g (val u*z)=g z) :
    AnalyticAt ℂ (g ∘ pick e) 0 ∧ ∀ᶠz in 𝓝 (0:ℂ),g (pick e (z^e))=g z := by
  have hf : ∀ᶠz in 𝓝 (0:ℂ),∀w,w^e=z^e → g w=g z := by
    filter_upwards [hi] with z hi w hw
    obtain ⟨u,rfl⟩ := compare e hw
    exact hi u
  refine ⟨?_,hf.mono fun _ h=>h _ (power _ _)⟩
  have he : Tendsto (pick e) (𝓝 0) (𝓝 0) := by simpa only [pick_zero] using (continuous e).tendsto
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    ((show ContinuousAt g (pick e 0) by rw [pick_zero];exact hg.continuousAt).comp (continuous e))
  filter_upwards [(he.eventually (hg.eventually_analyticAt.and hf.eventually_nhds)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h hz
  obtain ⟨v,hv,he,hw⟩ := local_pick e z hz
  rw [←he] at h
  refine ((h.1.comp hv).congr ?_).differentiableAt
  filter_upwards [hw,hv.continuousAt.eventually h.2] with w hw h
  exact (h _ ((power e w).trans hw.symm)).symm

end d12quot

/-!
## The invariant ring and field of a ramified disc
-/

section d12field

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Change)
variable {r s : ℕ} (e : ℕ) [NeZero e]
theorem integral (x:O) (h : Invariant e (inc x)) : ∃b:O,(cover e).ring b=x := by
  have h' (u:Root e) : ∀ᶠz in 𝓝 (0:ℂ),eval x (val u*z)=eval x z := by
    have hv := (((rotate u).rep (Rep.regular x)).eq (Rep.regular x) (h u))
    filter_upwards [eventually_nhdsWithin_iff.mp hv] with z hz
    by_cases he : z=0
    · rw [he,mul_zero]
    exact hz he
  obtain ⟨ha,he⟩ := descend_hol e (eval_analytic x) (eventually_all.mpr h')
  refine ⟨ofAnalytic ha,IsFractionRing.injective O K ?_⟩
  rw [(cover e).square]
  exact (((cover e).rep (Rep.analytic ha)).congr (he.filter_mono nhdsWithin_le_nhds)).unique (Rep.regular x)

theorem field (x:K) (h:Invariant e x) : ∃b:K,(cover e).field b=x := by
  obtain ⟨n,a,ha⟩ := BoundaryRegular.clear x
  have hn : n≤e*n := Nat.le_mul_of_pos_left n (NeZero.pos e)
  let y := X^(e*n-n)*a
  have ht : inc y=(cover e).field (t^n)*x := by
    rw [show inc y=t^(e*n-n)*inc a by rw [show y=X^(e*n-n)*a from rfl,map_mul,map_pow],
      ←ha,←mul_assoc,←pow_add,Nat.sub_add_cancel hn,map_pow,BoundaryPull.power_parameter,pow_mul]
  have hg : Invariant e (inc y) := by
    intro u;rw [ht,map_mul,fixed,h]
  obtain ⟨b,hb⟩ := integral e y hg
  refine ⟨inc b/t^n,?_⟩
  rw [map_div₀,←(cover e).square,hb,ht,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr (pow_ne_zero _ nz))]

theorem reflects {x:K} {b:O} (h:(cover e).field x=inc b) : ∃v:O,inc v=x := by
  have hg : Invariant e (inc b) := fun u=>by rw [←h,fixed]
  obtain ⟨a,ha⟩ := integral e b hg
  exact ⟨a,(cover e).field.injective (((cover e).square a).symm.trans ((congrArg inc ha).trans h.symm))⟩

end d12field

end
end SharpPeriods.BoundaryCyclic
