module

public import PeriodPureExact.Grade

@[expose] public section

/-! # Graded polarizations for two consecutive weights -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureExact
open Deligne RationalHodge
variable {U V T:Type} [AddCommGroup U][Module ℂ U] [AddCommGroup V][Module ℂ V]
    [AddCommGroup T][Module ℂ T] (i:U→ₗ[ℂ]V) (q:V→ₗ[ℂ]T)
variable (X:Flags U) (Y:Flags V) (Z:Flags T)

open PureDegeneration
variable {L:Set U} {M:Set V} (u:Hodge.Full L) (v:Hodge.Full M) (t:Hodge.Full (q '' M))
    {A:ℤ→Submodule ℂ U} {B:ℤ→Submodule ℂ V} {C:ℤ→Submodule ℂ T}
    (a:Antitone A)(b:Antitone B)(c:Antitone C)
    (k:ℕ)(P:Polarized u k A)(Q:Polarized t (k+1) C)

structure Conclusion :Prop where
  rational : Rational M i.range
  flags : (flags v b).Mixed (W i.range) k 2
  lower : ∃D:Polarized (quotient v i.range rational).1 k (lower i.range B),
    ∀x y,D.H.B (i.rangeRestrict x) (i.rangeRestrict y)=P.H.B x y
  upper : ∃D:Polarized (quotient v i.range rational).2 (k+1) (upper i.range B),
    ∀x y,D.H.B (i.range.mkQ x) (i.range.mkQ y)=Q.H.B (q x) (q y)

include a c in
theorem graded (inj:Injective i)(e:q.ker=i.range)(sur:Surjective q)(s:∀x,i x∈M ↔ x∈L)
    (l:∀j,(B j).comap i=A j)(r:∀j,(B j).map q=C j)
    (d:(∃j,B j=⊤)∧(∃j,B j=⊥)):Conclusion i q u v t b k P Q:=by
  have g:∀x∈L,i x∈M:=fun x p=>(s x).mpr p
  have f:∀x∈M,q x∈q '' M:=fun x p=>⟨x,p,rfl⟩
  have w:=rational i u g
  refine ⟨w,?_,bottom i u _ inj s l P,top q i.range _ t e sur r Q⟩
  exact mixed i q _ _ _ inj e (comap i u v a b (real i u v g) l)
    (map q v t b c (real q v t f) r) (pure u a P)
    (by simpa using pure t c Q) (Conjugation.finite d)

structure Claims : Prop where
  graded :∀{U V T:Type}[AddCommGroup U][Module ℂ U] [AddCommGroup V][Module ℂ V]
    [AddCommGroup T][Module ℂ T](i:U→ₗ[ℂ]V)(q:V→ₗ[ℂ]T){L:Set U}{M:Set V}
    (u:Hodge.Full L)(v:Hodge.Full M)(t:Hodge.Full (q '' M))
    {A:ℤ→Submodule ℂ U}{B:ℤ→Submodule ℂ V}{C:ℤ→Submodule ℂ T}
    (_a:Antitone A)(b:Antitone B)(_c:Antitone C)(k:ℕ)(P:Polarized u k A)(Q:Polarized t (k+1) C),
    Injective i → q.ker=i.range → Surjective q → (∀x,i x∈M ↔ x∈L) →
    (∀j,(B j).comap i=A j) → (∀j,(B j).map q=C j) →
    ((∃j,B j=⊤)∧(∃j,B j=⊥)) → Conclusion i q u v t b k P Q

theorem verified :Claims:=⟨@graded⟩

end SharpPeriods.PureExact
