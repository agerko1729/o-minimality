module

public import PeriodApparentLattice.Theorem
public import PeriodApparentMeromorphic.Disc

@[expose] public section

/-!
# Jets of regular functions along an analytic arc
-/

namespace SharpPeriods.ApparentMeromorphic

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Meromorphic inverses of fundamental matrices
-/

section mInverse

open scoped Classical Topology Matrix
variable {r : ℕ} {G : ℂ → Matrix (Fin r) (Fin r) ℂ}

def Mer (G : ℂ → Matrix (Fin r) (Fin r) ℂ) := ∀ i j, MeromorphicAt (fun z => G z i j) 0

theorem Mer.det (h : Mer G) : MeromorphicAt (fun z => (G z).det) 0 := by
  simp only [Matrix.det_apply']
  exact MeromorphicAt.fun_sum (fun _ _ => analyticAt_const.meromorphicAt.fun_mul
    (MeromorphicAt.fun_prod (fun _ _ => h _ _)))

theorem Mer.adjugate (h : Mer G) : Mer (fun z => (G z).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply Mer.det
  intro a b
  simp only [Matrix.updateRow_apply]
  split
  · exact analyticAt_const.meromorphicAt
  · exact h _ _

theorem Mer.inv (h : Mer G) : Mer (fun z => (G z)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact h.det.fun_inv.fun_mul (h.adjugate i j)

theorem dslope_analytic {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) : AnalyticAt ℂ (dslope f 0) 0 := by
  let s := {z | AnalyticAt ℂ f z}
  have hs : s ∈ 𝓝 (0 : ℂ) := h.eventually_analyticAt
  have hd : DifferentiableOn ℂ f s := fun _ hz => hz.differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope hs).mpr hd).analyticAt hs

variable {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (hz : p 0 = 0)

include hp hz in
theorem powers {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    ∀ᶠ k : ℕ in atTop, AnalyticAt ℂ (fun z => p z ^ k * f z) 0 := by
  obtain ⟨l,hl⟩ := hf
  simp only [sub_zero,smul_eq_mul] at hl
  filter_upwards [eventually_ge_atTop l] with k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  apply (((dslope_analytic hp).fun_pow l).fun_mul ((hp.fun_pow j).fun_mul hl)).congr
  refine .of_forall fun z => ?_
  have hs : z * dslope p 0 z = p z := by simpa only [sub_zero,smul_eq_mul,hz] using sub_smul_dslope p 0 z
  dsimp only
  rw [pow_add,← hs,mul_pow]
  ring

def Good (G : ℂ → Matrix (Fin r) (Fin r) ℂ) (p : ℂ → ℂ) (k : ℕ) :=
  ∀ i j, AnalyticAt ℂ (fun z => p z^k * G z i j) 0

include hp hz in
theorem Mer.poles (h : Mer G) :
    ∀ᶠ k : ℕ in atTop, Good G p k ∧ Good (fun z => (G z)⁻¹) p k := by
  have he (Y : ℂ → Matrix (Fin r) (Fin r) ℂ) (hy : Mer Y) : ∀ᶠ k : ℕ in atTop, Good Y p k :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => powers hp hz (hy i j)
  exact (he _ h).and (he _ h.inv)

end mInverse

/-!
## Holomorphic extension of punctured germs
-/

section mExtend

open scoped Classical Topology
variable {f g : ℂ → ℂ}

theorem locally {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ᶠ w in 𝓝 z, P w := by
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → P z := eventually_nhdsWithin_iff.mp h
  filter_upwards [he.eventually_nhds.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  filter_upwards [hz,eventually_ne_nhds hn] with w hw hn
  exact hw hn

def Ext (f : ℂ → ℂ) := ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g =ᶠ[𝓝[≠] (0 : ℂ)] f

theorem Ext.of (h : AnalyticAt ℂ f 0) : Ext f := ⟨f,h,.rfl⟩

theorem Ext.congr (hf : Ext f) (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : Ext g := by
  obtain ⟨_,hu,he'⟩ := hf
  exact ⟨_,hu,he'.trans he⟩

theorem Ext.mul (hf : Ext f) (hg : Ext g) : Ext (fun z => f z * g z) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,he'⟩ := hg
  exact ⟨_,ha.fun_mul hb,he.mul he'⟩

theorem Ext.sum {ι : Type} [Fintype ι] {F : ι → ℂ → ℂ} (h : ∀ i, Ext (F i)) :
    Ext (fun z => ∑ i, F i z) := by
  choose G ha he using h
  refine ⟨_,Finset.analyticAt_fun_sum Finset.univ (fun i _ => ha i),?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  exact Finset.sum_congr rfl (fun i _ => hz i)

theorem Ext.deriv (hf : Ext f) : Ext (deriv f) := by
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨_,hg.deriv,?_⟩
  filter_upwards [locally he] with z hz
  exact EventuallyEq.deriv_eq hz

end mExtend

/-!
## Jets of regular functions along an analytic arc
-/

section mArc

open scoped Classical Topology
variable {A : Type} [CommRing A] [Algebra ℂ A] (x : A →ₐ[ℂ] ℂ) (D : Derivation ℂ A A)

structure Arc where
  point : ℂ → A →ₐ[ℂ] ℂ
  center : point 0 = x
  analytic : ∀ a, AnalyticAt ℂ (fun z => point z a) 0
  velocity : ∀ a, ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasDerivAt (fun w => point w a) (point z (D a)) z

variable {x D}
namespace Arc
variable (c : Arc x D) (p a : A)

def Divides (l : ℕ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), c.point z a = c.point z p ^ l * g z

theorem zero (hp : x p = 0) {l : ℕ} (hl : c.Divides p a (l+1)) : x a = 0 := by
  obtain ⟨g,hg,he⟩ := hl
  have hu := ((c.analytic p).fun_pow (l+1)).fun_mul hg
  have hh := tendsto_nhds_unique ((c.analytic a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm he))
  simpa only [c.center,hp,zero_pow (Nat.succ_ne_zero _),zero_mul] using hh

theorem derive {l : ℕ} (hl : c.Divides p a (l+1)) : c.Divides p (D a) l := by
  obtain ⟨g,hg,he⟩ := hl
  let f := fun z => ((l+1 : ℕ) : ℂ) * c.point z (D p) * g z + c.point z p * deriv g z
  refine ⟨f,((analyticAt_const.fun_mul (c.analytic _)).fun_mul hg).fun_add ((c.analytic p).fun_mul hg.deriv),?_⟩
  filter_upwards [locally he,c.velocity a,c.velocity p,hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with z hz ha hp hd
  rw [ha.unique (((hp.fun_pow (l+1)).fun_mul hd.differentiableAt.hasDerivAt).congr_of_eventuallyEq hz)]
  dsimp only [f]
  rw [Nat.add_sub_cancel,pow_succ]
  ring

theorem jets (hp : x p = 0) {l : ℕ} (hl : c.Divides p a l) : ∀ i < l, x (D^[i] a) = 0 := by
  induction l generalizing a with
  | zero => simp
  | succ l ih =>
    intro i hi
    cases i with
    | zero => exact c.zero p a hp hl
    | succ i => exact ih _ (c.derive _ _ hl) i (by omega)
end Arc

end mArc

end
end SharpPeriods.ApparentMeromorphic
