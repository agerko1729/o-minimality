module

public import PeriodBoundaryAffine.Theorem
public import PeriodBoundaryParameter.Conductor

@[expose] public section

/-!
# Choosing a conductor element with a nonempty zero set containing the relative mark
-/

namespace SharpPeriods.BoundaryParameter

open Set Function Polynomial DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## Splitting a nonunit into the auxiliary marking and its multiplicities
-/

section d42fact

open scoped Classical
variable {E:Type}[Field E]{R:Type}[CommRing R][Algebra E R]
variable {n:ℕ}(P:Poles E n)
variable [IsAlgClosed E]
abbrev root (z:E):=P.t-P.c z

theorem factors (v:P.Ring)(hv:v≠0):
    ∃s:Finset E,(∀z∈s,z∉range P.a) ∧ (∏z∈s,root P z) ∣ v ∧
    ∃k:ℕ,v ∣ (∏z∈s,root P z)^k:=by
  obtain ⟨k,p,hp⟩:=IsLocalization.Away.surj P.den v
  have u:= (IsLocalization.Away.algebraMap_isUnit (S:=P.Ring) P.den).pow k
  have h: Associated v (P.lift p):=hp ▸ associated_mul_unit_right v _ u
  have p':p≠0:=by
    intro he
    rw [he,map_zero] at h
    exact hv (zero_dvd_iff.mp h.symm.dvd)
  have t : Associated v (p.roots.map (root P)).prod:=by
    have he: P.lift p=(p.roots.map (root P)).prod*P.c p.leadingCoeff:=by
      conv_lhs=>rw [(IsAlgClosed.splits p).eq_prod_roots,map_mul,map_multiset_prod,Multiset.map_map]
      simp only [comp_def,map_sub,P.constant]
      exact mul_comm _ _
    rw [he] at h
    exact h.trans (associated_mul_unit_left _ _ ((isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr p')).map P.c))
  let s:=p.roots.toFinset.filter (fun z=>z∉range P.a)
  have a:s.val≤p.roots:=(Multiset.le_iff_subset s.nodup).mpr (fun z hz=>Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
  have b:(s.val.map (root P)).prod ∣ (p.roots.map (root P)).prod:=
    Multiset.prod_dvd_prod_of_le (Multiset.map_le_map a)
  have g (z:E)(hz:z∈p.roots): root P z ∣ ∏w∈s,root P w:=by
    by_cases he:z∈range P.a
    · obtain ⟨i,rfl⟩:=he
      exact (P.unit i).dvd
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz,he⟩)
  have d (t:Multiset E)(ht:t⊆p.roots):(t.map (root P)).prod ∣ (∏w∈s,root P w)^t.card:=by
    induction t using Multiset.induction_on with
    | empty=>simp
    | cons z t ih=>
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ']
      exact mul_dvd_mul (g z (ht (Multiset.mem_cons_self ..))) (ih fun _ hx=>ht (Multiset.mem_cons_of_mem hx))
  exact ⟨s,fun _ hz=>(Finset.mem_filter.mp hz).2,b.trans t.symm.dvd,_,t.dvd.trans (d _ fun _ hx=>hx)⟩

theorem marking (v:P.Ring)(hv:v≠0)(hu:¬IsUnit v):
    ∃(m:ℕ)(M:Marks P m),MarkedScheme.polynomial M ∣ v ∧ ∃d:ℕ,v ∣ MarkedScheme.polynomial M^d:=by
  obtain ⟨s,hs,a,k,b⟩:=factors P v hv
  have hn:s.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty,one_pow] at b
    exact hu (isUnit_of_dvd_one b)
  obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (show Fintype.card s≠0 by rw [Fintype.card_coe];exact hn.card_ne_zero)
  let e:Fin (m+1)≃s:=(finCongr hm.symm).trans (Fintype.equivFin _).symm
  let M:Marks P m:=
    {b j:=(e j).val
     distinct i j h:=isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((Subtype.val_injective.comp e.injective).ne h))
     avoids i j:=isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h=>hs _ (e j).prop ⟨i,h.symm⟩)}
  have h:MarkedScheme.polynomial M=∏z∈s,root P z:=
    (e.prod_comp (fun z=>root P z.val)).trans (Finset.prod_coe_sort s (root P))
  exact ⟨m,M,h.symm ▸ a,k,h.symm ▸ b⟩

end d42fact

/-!
## Choosing a conductor element with a nonempty zero set containing the relative mark
-/

section d42marks

open scoped Classical
variable {E:Type}[Field E]{R:Type}[CommRing R][Algebra E R]
variable {n:ℕ}(P:Poles E n)
variable [IsAlgClosed E]
theorem point : ∃v:P.Ring,v≠0 ∧ ¬IsUnit v:=by
  obtain ⟨x,hx⟩:=(finite_range P.a).exists_notMem
  have h (i):IsUnit (x-P.a i):=isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun e=>hx ⟨i,e.symm⟩)
  let v:=P.lift (X-C x)
  refine ⟨v,(map_ne_zero_iff _ P.injective).mpr (X_sub_C_ne_zero x),fun hv=>?_⟩
  have e: P.at' x h v=0:=by rw [Poles.at_poly,eval_sub,eval_X,eval_C,sub_self]
  exact (hv.map (P.at' x h)).ne_zero e

variable [IsDomain R](U:Normalization (E:=E) (R:=R))
theorem choose_marks (v:R)(hv:v≠0):∃(m:ℕ)(M:Marks U.poles m)(d:R),
    Conductor U d ∧ U.a v ∣ U.a d ∧ MarkedScheme.polynomial M ∣ U.a d ∧
    ∃k:ℕ,U.a d ∣ MarkedScheme.polynomial M^k:=by
  obtain ⟨w,hw,hw'⟩:=point U.poles
  obtain ⟨c,hc,e⟩:=conductor U
  obtain ⟨d,hd⟩:=e (U.a v*w)
  let _:IsDomain U.poles.Ring:=(injects U.poles).isDomain (embed U.poles)
  have h:U.a d≠0:=by
    rw [hd]
    exact mul_ne_zero ((map_ne_zero_iff _ U.inj).mpr hc) (mul_ne_zero ((map_ne_zero_iff _ U.inj).mpr hv) hw)
  have h':¬IsUnit (U.a d):=by rw [hd];exact fun H=>hw' (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right H))
  obtain ⟨m,M,p,r⟩:=marking _ _ h h'
  refine ⟨m,M,d,?_,⟨U.a c*w,by rw [hd];ring⟩,p,r⟩
  intro u
  obtain ⟨b,hb⟩:=e (U.a v*w*u)
  exact ⟨b,by simp only [hd,hb,mul_assoc]⟩

end d42marks

end
end SharpPeriods.BoundaryParameter
