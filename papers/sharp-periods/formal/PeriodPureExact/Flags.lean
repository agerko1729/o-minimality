module

public import PeriodPureTransfer
public import PeriodDeligne.Real

@[expose] public section

/-! # Opposition, rationality and dimensions of two-weight extensions -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureExact
open Deligne RationalHodge
variable {U V T:Type} [AddCommGroup U][Module ℂ U] [AddCommGroup V][Module ℂ V]
    [AddCommGroup T][Module ℂ T] (i:U→ₗ[ℂ]V) (q:V→ₗ[ℂ]T)
variable (X:Flags U) (Y:Flags V) (Z:Flags T)

def W (R:Submodule ℂ V):ℕ → Submodule ℂ V
  | 0 => ⊥
  | 1 => R
  | _+2 => ⊤

theorem mixed {n:ℤ} (inj:Injective i) (e:q.ker=i.range)
    (r:∀s j,(Y.flag s j).comap i=X.flag s j) (m:∀s j,(Y.flag s j).map q=Z.flag s j)
    (u:X.Pure n)(t:Z.Pure (n+1)) (h:Y.Finite):Y.Mixed (W i.range) n 2 where
  finite:=h
  first:=rfl
  last:=rfl
  inc j p:=by interval_cases j <;> simp [W]
  spans j k s p:=by
    interval_cases j
    · simp only [W,Nat.cast_zero,add_zero,sup_bot_eq]
      rw [inf_comm _ i.range,inf_comm (Y.flag (!s) _) i.range,←Submodule.map_comap_eq,←Submodule.map_comap_eq,r,r,←Submodule.map_sup,
        (u.opposed s p).sup_eq_top,Submodule.map_top]
    simp only [W,Nat.cast_one,inf_top_eq,←e]
    rw [←Submodule.comap_map_eq,Submodule.map_sup,m,m,(t.opposed s p).sup_eq_top,Submodule.comap_top]
  disjoint j k s p a ha b hb eq:=by
    interval_cases j
    · simp only [W,Nat.cast_zero,add_zero] at ha hb eq ⊢
      obtain ⟨a',rfl⟩:=ha.2
      obtain ⟨b',rfl⟩:=hb.2
      have l:a'+b'=0:=inj (by rw [map_add,map_zero];exact eq)
      have v:a'∈X.flag s p:=by rw [←r];exact ha.1
      have w:b'∈X.flag (!s) (n+1-p):=by rw [←r];exact hb.1
      have z:a'=0:=Submodule.disjoint_def.mp (u.opposed s p).disjoint _ v
        ((eq_neg_of_add_eq_zero_left l).symm ▸ (X.flag _ _).neg_mem w)
      rw [z,map_zero];exact Submodule.zero_mem _
    simp only [W,Nat.cast_one,inf_top_eq,←e] at ha hb eq ⊢
    have v:q a∈Z.flag s p:=by rw [←m];exact ⟨a,ha,rfl⟩
    have w:q b∈Z.flag (!s) (n+1+1-p):=by rw [←m];exact ⟨b,hb,rfl⟩
    have l:q a+q b=0:=(map_add _ _ _).symm.trans eq
    exact Submodule.disjoint_def.mp (t.opposed s p).disjoint _ v
      ((eq_neg_of_add_eq_zero_left l).symm ▸ (Z.flag _ _).neg_mem w)

end SharpPeriods.PureExact
end

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureExact
open Deligne RationalHodge
variable {U V T:Type} [AddCommGroup U][Module ℂ U] [AddCommGroup V][Module ℂ V]
    [AddCommGroup T][Module ℂ T] (i:U→ₗ[ℂ]V) (q:V→ₗ[ℂ]T)
variable (X:Flags U) (Y:Flags V) (Z:Flags T)

variable {L:Set U} {M:Set V} {N:Set T} (u:Hodge.Full L) (v:Hodge.Full M) (t:Hodge.Full N)

abbrev conjugation:=Conjugation.lattice v

include u in
theorem rational (a:∀x∈L,i x∈M):Rational M i.range:=by
  have l:i.rangeRestrict '' L ⊆ within M i.range:=by rintro _ ⟨x,p,rfl⟩;exact a x p
  have b:=Submodule.span_mono (R:=ℂ) l
  rw [←Submodule.map_span,spans u,Submodule.map_top,LinearMap.range_rangeRestrict] at b
  exact top_unique b

include u v in
theorem image (e:q.ker=i.range)(a:∀x∈L,i x∈M)(s:Surjective q):Hodge.Full (q '' M):=by
  have r:Rational M q.ker:=by rw [e];exact rational i u a
  exact (exact_lattice v q s r).2

theorem real (a:∀x∈L,i x∈M): (conjugation u).Real (conjugation v) i:=
  fun x=>(natural u v i (fun y h=>⟨1,by omega,by rw [one_smul];exact a _ h⟩) x).symm

variable [Module.Finite ℂ V]
    (inj:Injective i)(e:q.ker=i.range)(m:Surjective q)
include inj e m in
theorem dimension:Module.finrank ℂ V = Module.finrank ℂ U + Module.finrank ℂ T:=by
  have a:=q.finrank_range_add_finrank_ker
  rw [e,LinearMap.range_eq_top.mpr m,finrank_top,LinearMap.finrank_range_of_inj inj] at a
  omega

include inj e m in
theorem rank (P:Submodule ℂ V)(l:P.map q=⊤):
    Module.finrank ℂ P=Module.finrank ℂ (P.comap i)+Module.finrank ℂ T:=by
  have k:=dimension i q inj e m
  have a:=Submodule.finrank_sup_add_finrank_inf_eq P i.range
  have b:P ⊔ i.range=⊤:=by rw [←e,←Submodule.comap_map_eq,l,Submodule.comap_top]
  rw [b,finrank_top,inf_comm,←Submodule.map_comap_eq,←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (f:=i.domRestrict (P.comap i)) (inj.comp Subtype.val_injective),
    LinearMap.finrank_range_of_inj inj] at a
  omega

end SharpPeriods.PureExact
end

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureExact
open Deligne RationalHodge
variable {U V T:Type} [AddCommGroup U][Module ℂ U] [AddCommGroup V][Module ℂ V]
    [AddCommGroup T][Module ℂ T] (i:U→ₗ[ℂ]V) (q:V→ₗ[ℂ]T)
variable (X:Flags U) (Y:Flags V) (Z:Flags T)

open PureDegeneration
variable {L:Set U} {M:Set V} {N:Set T} (u:Hodge.Full L) (v:Hodge.Full M) (t:Hodge.Full N)
    {A:ℤ→Submodule ℂ U} {B:ℤ→Submodule ℂ V} {C:ℤ→Submodule ℂ T}
    (a:Antitone A)(b:Antitone B)(c:Antitone C)
abbrev flags:=(conjugation v).flags B b

theorem comap (r:(conjugation u).Real (conjugation v) i)
    (l:∀p,(B p).comap i=A p)(s:Bool)(p:ℤ):
    ((flags v b).flag s p).comap i=(flags u a).flag s p:=by
  cases s
  · exact l p
  ext x
  change (conjugation v).bar (i x)∈B p ↔ (conjugation u).bar x∈A p
  rw [←r,←l];rfl

theorem map (r:(conjugation v).Real (conjugation t) q)
    (l:∀p,(B p).map q=C p)(s:Bool)(p:ℤ):
    ((flags v b).flag s p).map q=(flags t c).flag s p:=by
  cases s
  · exact l p
  ext x
  change (∃y,(conjugation v).bar y∈B p ∧q y=x)↔(conjugation t).bar x∈C p
  rw [←l]
  constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨_,hy,r y⟩
  rintro ⟨y,hy,w⟩
  exact ⟨(conjugation v).bar y,by rw [(conjugation v).invol];exact hy,
    by rw [r,w,(conjugation t).invol]⟩

theorem pure {k:ℕ} (d:Polarized v k B): (flags v b).Pure k:=by
  apply (Conjugation.pure_iff _).mpr
  refine ⟨⟨⟨d.shift,?_⟩,⟨d.shift+d.depth+1,?_⟩⟩,d.opposed⟩
  · rw [d.steps, show MixedStrictness.level d.depth d.shift d.shift =0 by unfold MixedStrictness.level;omega,
      MixedStrictness.tail_first]
  rw [d.steps,show MixedStrictness.level d.depth d.shift (d.shift+d.depth+1)=d.depth+1 by
    unfold MixedStrictness.level;omega,MixedStrictness.tail_last]

end SharpPeriods.PureExact
