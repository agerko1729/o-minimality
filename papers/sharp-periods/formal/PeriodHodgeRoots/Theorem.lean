module

public import PeriodHodgeCurves.Line
public import PeriodHodgeRoots.Regular

@[expose] public section

/-!
# Puiseux roots of a monic rational polynomial on the line
-/

namespace SharpPeriods.HodgeRoots

open Set Function Filter Topology Alteration

set_option autoImplicit false

noncomputable section

/-!
## Ramification and scaling of roots when the coefficients have poles
-/

section b1clear

open scoped Classical Topology
open Clusters
variable {m : ℕ}
def Lists (c : Fin m → ℂ → ℂ) (e : ℕ) :=
  ∃ v : ℂ → Fin m → ℂ, (∀i,MeromorphicAt (fun z => v z i) 0) ∧
    ∀ᶠ z in 𝓝[≠] 0,form (fun i => c i (z^e)) = Probe.factors (v z)

theorem powersNE {e : ℕ} (he : 0 < e) : Tendsto (fun z : ℂ => z^e) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun z hz => pow_ne_zero e hz⟩
  simpa only [zero_pow he.ne'] using ((continuous_pow e).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds

theorem scale (u v : Space m) (a : ℂ) (h : ∀i,v i=u i*a^(m-i.val)) :
    form v = (form u).scaleRoots a := by
  ext k
  rw [Polynomial.coeff_scaleRoots,form_nat,form_coeff,form_coeff]
  by_cases hk : k < m
  · rw [dite_eq_left hk,dite_eq_left hk]
    exact h ⟨k,hk⟩
  simp [hk,Nat.sub_eq_zero_of_le (le_of_not_gt hk)]

theorem cleared (c : Fin m → ℂ → ℂ) (q : ℂ → ℂ) (b : Space 1 → Space m)
    (hq : AnalyticAt ℂ q 0) (hb : Regular b 0)
    (he : ∀ᶠ z in 𝓝[≠] 0,q z ≠ 0 ∧ ∀i,b (diagonal 1 z) i = c i z * q z ^ (m-i.val)) :
    Lists c (common m) := by
  let e := common m
  have h : 0 < e := common_pos m
  obtain ⟨a,ha,eq⟩ := regular m b hb
  have hd : AnalyticAt ℂ (fun z : ℂ => q (z^e)) 0 := by
    have hu : AnalyticAt ℂ q ((0:ℂ)^e) := by rwa [zero_pow h.ne']
    exact hu.comp (f:=fun z : ℂ => z^e) (x:=0) (analyticAt_id.pow e)
  refine ⟨fun z i => (q (z^e))⁻¹ * a (diagonal 1 z) i,fun i => ?_,?_⟩
  · have ht := ((ha.post (axis_poly i)).pre (f:=diagonal 1) (x:=0) (diagonal_poly 1)).analytic
    exact hd.meromorphicAt.inv.mul ht.meromorphicAt
  filter_upwards [(powersNE h).eventually he,(lift_line.eventually eq).filter_mono nhdsWithin_le_nhds] with z hz hj
  change form (b (diagonal 1 (z^e))) = _ at hj
  rw [scale _ _ _ hz.2] at hj
  rw [← factors_scale,←hj,←Polynomial.scaleRoots_mul,mul_inv_cancel₀ hz.1,Polynomial.scaleRoots_one]

end b1clear

/-!
## Ramified meromorphic lists for quotients of regular implicit germs
-/

section b1local

open scoped Classical Topology
open Clusters
variable {m : ℕ}
def LocalFraction (c : ℂ → ℂ) :=
  ∃ p q : Space 1 → ℂ, Regular p 0 ∧ Regular q 0 ∧
    ∀ᶠ z in 𝓝[≠] 0, q (diagonal 1 z) ≠ 0 ∧ q (diagonal 1 z)*c z = p (diagonal 1 z)

theorem fractions (c : Fin m → ℂ → ℂ) (h : ∀i,LocalFraction (c i)) : Lists c (common m) := by
  choose p q hp hq he using h
  let b (t : Finset (Fin m)) (x : Space 1) := ∏i∈t, q i x
  let a := b Finset.univ
  let v (x : Space 1) (i : Fin m) := p i x * b (Finset.univ.erase i) x * (a x)^(m-i.val-1)
  have hb (t) : Regular (b t) 0 := Regular.prod _ fun i _ => hq i
  have ha : Regular a 0 := hb _
  have hv : Regular v 0 := Regular.vector fun i => ((hp i).mul (hb _)).mul (ha.pow _)
  refine cleared c (fun z => a (diagonal 1 z)) v (ha.pre (f:=diagonal 1) (x:=0) (diagonal_poly 1)).analytic hv ?_
  filter_upwards [eventually_all.mpr he] with z hz
  let x := diagonal 1 z
  have ha' : a x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hz i).1
  refine ⟨ha',fun i => ?_⟩
  have hi : b (Finset.univ.erase i) x * q i x = a x := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have he : q i x * c i z = p i x := (hz i).2
  have hm : m-i.val-1+1=m-i.val := by omega
  change p i x * b _ x * a x ^ (m-i.val-1) = c i z * a x ^ (m-i.val)
  rw [←he,show a x ^ (m-i.val) = a x^(m-i.val-1)*a x from hm ▸ pow_succ _ _]
  rw [←hi]
  ring

theorem eval_regular (p : Polynomial ℂ) : Regular (fun x : Space 1 => p.eval (x 0)) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    simp only [Polynomial.eval_add]
    exact h.add k
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact (Regular.const a (0:Space 1)).mul (((axis_poly (0:Fin 1)).regular 0).pow n)

theorem rational {c : ℂ → ℂ} (h : HodgeCurves.Rational c) : LocalFraction c := by
  obtain ⟨p,q,hq,h⟩ := h
  refine ⟨_,_,eval_regular p,eval_regular q,?_⟩
  filter_upwards [q.roots.toFinset.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)] with z hz
  have hn : q.eval z ≠ 0 := by simpa [Polynomial.mem_roots hq,Polynomial.IsRoot] using hz
  exact ⟨hn,h z⟩

end b1local

/-!
## Puiseux roots of a monic rational polynomial on the line
-/

section b1goal

open scoped Topology
theorem enumerate {m : ℕ} (c : Fin m → ℂ → ℂ) (h : ∀ i,HodgeCurves.Rational (c i)) :
    ∃ (e : ℕ) (v : ℂ → Fin m → ℂ),0 < e ∧ (∀ i, MeromorphicAt (fun z => v z i) 0) ∧
      ∀ᶠ z in 𝓝[≠] 0, Clusters.form (fun i => c i (z^e)) = Probe.factors (v z) := by
  obtain ⟨v,hv,he⟩ := fractions c (fun i => rational (h i))
  exact ⟨_,v,Clusters.common_pos m,hv,he⟩

structure Claims : Prop where
  regular : ∀r,Enumeration r
  local_fractions : ∀ {m : ℕ} (c : Fin m → ℂ → ℂ),(∀ i,LocalFraction (c i)) → Lists c (Clusters.common m)
  rational : ∀{m : ℕ} (c : Fin m → ℂ → ℂ),(∀ i,HodgeCurves.Rational (c i)) →
    ∃ (e : ℕ) (v : ℂ → Fin m → ℂ),0 < e ∧ (∀ i, MeromorphicAt (fun z => v z i) 0) ∧
      ∀ᶠ z in 𝓝[≠] 0,Clusters.form (fun i => c i (z^e)) = Probe.factors (v z)
theorem verified : Claims where
  regular := regular
  local_fractions := fractions
  rational := enumerate

end b1goal

end
end SharpPeriods.HodgeRoots
