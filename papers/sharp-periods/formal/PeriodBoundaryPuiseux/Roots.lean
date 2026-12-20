module

public import PeriodHodgeRoots.Theorem

@[expose] public section

/-!
# Ramified root lists for meromorphic coefficient germs
-/

namespace SharpPeriods.BoundaryPuiseux

open Set Function Filter Topology Alteration Alteration.Clusters

set_option autoImplicit false

noncomputable section

/-!
## Normalizing an analytic family at a simultaneous collision of roots
-/

section d27ord

open scoped Classical
variable {r : ℕ} {c : ℂ → Space r}

theorem tends {e : ℕ} (he : 0 < e) : Tendsto (fun z : ℂ => z^e) (𝓝 0) (𝓝 0) := by
  simpa only [zero_pow he.ne'] using (continuous_pow e).tendsto (0:ℂ)

theorem pre {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    (hf : AnalyticAt ℂ f 0) {e : ℕ} (he : 0 < e) : AnalyticAt ℂ (fun z => f (z^e)) 0 := by
  have h : AnalyticAt ℂ f ((0:ℂ)^e) := by rwa [zero_pow he.ne']
  exact h.comp (f:=fun z : ℂ => z^e) (x:=0) (analyticAt_id.pow e)

theorem component (hc : AnalyticAt ℂ c 0) (i : Fin r) : AnalyticAt ℂ (fun z => c z i) 0 :=
  ((axis_poly i).analytic (c 0)).comp hc

theorem prepare {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃(d:ℕ)(b:ℂ→ℂ),AnalyticAt ℂ b 0 ∧ (b 0=0 → b=0) ∧
      (b 0=0 ↔ ∀ᶠz in 𝓝 0,f z=0) ∧ ∀ᶠz in 𝓝 0,f z=z^d*b z := by
  by_cases h : ∀ᶠz in 𝓝 0,f z=0
  · exact ⟨0,0,analyticAt_const,fun _=>rfl,iff_of_true rfl h,h.mono fun z hz=>by simp [hz]⟩
  obtain ⟨d,b,hb,hn,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  exact ⟨d,b,hb,fun hh=>(hn hh).elim,iff_of_false hn h,by simpa only [sub_zero,smul_eq_mul] using he⟩

theorem normalize (hc : AnalyticAt ℂ c 0) (hr : 0 < r)
    (hn : ¬∀ᶠz in 𝓝 0,move (c z)=0) :
    ∃(q d : ℕ)(b : ℂ → Space r),0 < q ∧ q ≤ r ∧ AnalyticAt ℂ b 0 ∧ move (b 0) ≠ 0 ∧
      ∀ᶠz in 𝓝 0,form (move (c (z^q)))=(form (b z)).scaleRoots (z^d) := by
  let a := move ∘ c
  have ha : AnalyticAt ℂ a 0 := (move_poly.analytic (c 0)).comp hc
  choose d u hu hzero hif he using fun i=>prepare (component ha i)
  let S := Finset.univ.filter (fun i=>u i 0≠0)
  have hS (i) : i∈S ↔ u i 0≠0 := by simp [S]
  have hne : S.Nonempty := by
    by_contra h
    have hv (i) : ∀ᶠz in 𝓝 0,a z i=0 := (hif i).mp (by
      by_contra hh
      exact h ⟨i,(hS i).mpr hh⟩)
    exact hn ((eventually_all.mpr hv).mono fun _ hz=>funext hz)
  let k := fun i:Fin r=>r-i.val
  have hk (i) : 0<k i := Nat.sub_pos_of_lt i.isLt
  obtain ⟨t,ht,hmin⟩ := S.exists_min_image (fun i=>(d i:ℚ)/k i) hne
  have le (i) (hi:i∈S) : d t * k i ≤ d i * k t := by
    have hh := (div_le_div_iff₀ (Nat.cast_pos.mpr (hk t)) (Nat.cast_pos.mpr (hk i))).mp (hmin i hi)
    exact_mod_cast hh
  let b := fun (z:ℂ) i=>z^(d i*k t-d t*k i)*u i (z^k t)
  have hb : AnalyticAt ℂ b 0 := AnalyticAt.pi fun i=>(analyticAt_id.pow _).mul (pre (hu i) (hk t))
  have hb0 : b 0 t≠0 := by simpa [b,(hk t).ne'] using (hS t).mp ht
  have hz : (form (b 0)).coeff (r-1)=0 := by
    let i : Fin r := ⟨r-1,by omega⟩
    have hv : u i 0=0 := (hif i).mpr (.of_forall fun z=>by
      have ht := move_next hr (c z)
      rwa [form_coeff,dite_eq_left (by omega)] at ht)
    rw [form_coeff,dite_eq_left (by omega)]
    change b 0 i=0
    simp [b,hzero i hv]
  refine ⟨k t,d t,b,hk t,Nat.sub_le ..,hb,?_,?_⟩
  · rw [move_fixed hz]
    exact fun h=>hb0 (congrFun h t)
  filter_upwards [(tends (hk t)).eventually (eventually_all.mpr he)] with z hh
  refine HodgeRoots.scale _ _ _ fun i=>?_
  change a (z^k t) i=b z i*(z^d t)^k i
  rw [hh i]
  by_cases h : u i 0=0
  · simp [b,hzero i h]
  have hw := le i ((hS i).mpr h)
  unfold b
  rw [←pow_mul,←pow_mul,mul_right_comm,←pow_add,Nat.sub_add_cancel hw,mul_comm (k t)]

end d27ord

/-!
## Puiseux lists for arbitrary analytic coefficient germs
-/

section d27split

open scoped Classical
variable {r : ℕ} {c : ℂ → Space r}

def AnalyticRoots (c : ℂ → Space r) (N : ℕ) :=
  ∃v : ℂ → Space r,AnalyticAt ℂ v 0 ∧ ∀ᶠz in 𝓝 0,form (c (z^N))=Probe.factors (v z)

theorem enlarge {N L:ℕ} (h:AnalyticRoots c N) (hd:N∣L) (hp:0<L) : AnalyticRoots c L := by
  obtain ⟨q,rfl⟩ := hd
  have hq : 0<q := Nat.pos_of_mul_pos_left hp
  obtain ⟨a,ha,he⟩ := h
  refine ⟨_,pre ha hq,?_⟩
  filter_upwards [(tends hq).eventually he] with z hz
  rwa [←pow_mul,mul_comm] at hz

def Enumerates (r:ℕ) := ∀c:ℂ→Space r,AnalyticAt ℂ c 0 → AnalyticRoots c (common r)

theorem split (ih:∀s<r,Enumerates s) (hc:AnalyticAt ℂ c 0) (hr:0<r) (hm:move (c 0)≠0) :
    AnalyticRoots c (common (r-1)) := by
  obtain ⟨a,b,he,ha,hb,p,q,hq,hp⟩ := split_exists hr hm
  subst r
  obtain ⟨u,v,hu,hv,_,_,he⟩ := split_family (Regular.identity (c 0)) hq hp
  have hN := common_pos (a+b-1)
  obtain ⟨s,hs,he'⟩ := enlarge (ih a ha _ (hu.analytic.comp hc)) (common_dvd (Nat.le_sub_one_of_lt ha)) hN
  obtain ⟨t,ht,he''⟩ := enlarge (ih b hb _ (hv.analytic.comp hc)) (common_dvd (Nat.le_sub_one_of_lt hb)) hN
  refine ⟨fun z=>Fin.append (s z) (t z),?_,?_⟩
  · apply AnalyticAt.pi
    intro i
    cases i using Fin.addCases with
    | left i => simpa using component hs i
    | right i => simpa using component ht i
  filter_upwards [(tends hN).eventually (hc.continuousAt.eventually he),he',he''] with z hz hs ht
  rw [factors_append,←hs,←ht]
  exact hz

theorem analytic (r:ℕ) : Enumerates r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro c hc
    have hp : AnalyticAt ℂ (fun z=>mid (c z)) 0 := (mid_poly.analytic (c 0)).comp hc
    by_cases hn : ∀ᶠz in 𝓝 0,move (c z)=0
    · refine enlarge (N:=1) ?_ (one_dvd _) (common_pos _)
      refine ⟨fun z _=>mid (c z),AnalyticAt.pi (fun _=>hp),?_⟩
      filter_upwards [hn] with z hz
      have ht : form (move (c z))=Probe.factors (0:Space r) := by simp [hz,form,factors_zero]
      simpa using move_back ht
    have hr : 0<r := by
      by_contra hh
      have : r=0 := by omega
      subst r
      exact hn (.of_forall fun _=>Subsingleton.elim _ _)
    obtain ⟨q,d,b,hq,hb,hreg,hm,he⟩ := normalize hc hr hn
    let N := common (r-1)
    have hN := common_pos (r-1)
    obtain ⟨v,hv,ht⟩ := split ih hreg hr hm
    refine enlarge ?_ (common_step hq hb) (common_pos _)
    refine ⟨fun z i=>mid (c (z^(q*N))) + (z^N)^d * v z i,?_,?_⟩
    · exact AnalyticAt.pi fun i=>(pre hp (Nat.mul_pos hq hN)).add
        (((analyticAt_id.pow _).pow _).mul (component hv i))
    filter_upwards [(tends hN).eventually he,ht] with z hz ht
    rw [←pow_mul,mul_comm _ q,ht,factors_scale] at hz
    exact move_back hz

end d27split

/-!
## Ramified root lists for meromorphic coefficient germs
-/

section d27pole

open scoped Classical
variable {r : ℕ} {c : ℂ → Space r}

theorem poles {a:Fin r→ℂ→ℂ} (h:∀i,MeromorphicAt (a i) 0) :
    ∃d:ℕ,∀i,AnalyticAt ℂ (fun z=>z^d*a i z) 0 := by
  choose k hk using h
  let d:=∑i,k i
  refine ⟨d,fun i=>?_⟩
  have hi : k i≤d := Finset.single_le_sum (fun i _=>Nat.zero_le (k i)) (Finset.mem_univ i)
  have hh : AnalyticAt ℂ (fun z=>z^(k i)*a i z) 0 := by simpa only [sub_zero,smul_eq_mul] using hk i
  have hv : AnalyticAt ℂ (fun z=>z^(d-k i)*(z^(k i)*a i z)) 0 := (analyticAt_id.pow _).mul hh
  simpa only [←mul_assoc,←pow_add,Nat.sub_add_cancel hi] using hv

theorem lists (a:Fin r→ℂ→ℂ) (h:∀i,MeromorphicAt (a i) 0) : HodgeRoots.Lists a (common r) := by
  obtain ⟨d,hd⟩ := poles h
  let b := fun (z:ℂ)(i:Fin r)=>a i z*(z^d)^(r-i.val)
  have hb : AnalyticAt ℂ b 0 := by
    apply AnalyticAt.pi
    intro i
    have he : ∀z,b z i=(z^d*a i z)*(z^d)^(r-i.val-1) := by
      intro z
      unfold b
      nth_rw 1 [show r-i.val=(r-i.val-1)+1 by omega]
      rw [pow_succ]
      ring
    change AnalyticAt ℂ (fun z=>b z i) 0
    simp_rw [he]
    exact (hd i).mul ((analyticAt_id.pow _).pow _)
  let e:=common r
  obtain ⟨v,hv,he⟩ := analytic r b hb
  refine ⟨fun z i=>((z^e)^d)⁻¹*v z i,fun i=>?_,?_⟩
  · exact ((analyticAt_id.pow e).pow d).meromorphicAt.inv.mul (component hv i).meromorphicAt
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z he hz
  have hn : (z^e)^d≠0 := pow_ne_zero _ (pow_ne_zero _ hz)
  rw [HodgeRoots.scale (fun i=>a i (z^e)) (b (z^e)) ((z^e)^d) (fun _=>rfl)] at he
  rw [←factors_scale,←he,←Polynomial.scaleRoots_mul,mul_inv_cancel₀ hn,Polynomial.scaleRoots_one]

end d27pole

end
end SharpPeriods.BoundaryPuiseux
