module

public import PeriodPureExact.Flags

@[expose] public section

/-! # Transport of polarizations to the actual subspace and quotient -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureExact
open Deligne RationalHodge
variable {U V T:Type} [AddCommGroup U][Module ℂ U] [AddCommGroup V][Module ℂ V]
    [AddCommGroup T][Module ℂ T] (i:U→ₗ[ℂ]V) (q:V→ₗ[ℂ]T)
variable (X:Flags U) (Y:Flags V) (Z:Flags T)

open PureDegeneration
variable {L:Set U} {M:Set V} (u:Hodge.Full L) (v:Hodge.Full M)
    {A:ℤ→Submodule ℂ U} {B:ℤ→Submodule ℂ V} {C:ℤ→Submodule ℂ T}
    {k:ℕ}
def push (e:U≃ₗ[ℂ]V)(p:∀x,x∈L↔e x∈M)
    (h:∀x j,x∈A j↔e x∈B j)(P:Polarized u k A):Polarized v k B:=
  { PureTransfer.push u v e p P with
    steps:=fun j=>by
      rw [←(PureTransfer.push u v e p P).steps j]
      ext y
      obtain ⟨x,rfl⟩:=e.surjective y
      rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,h] }

abbrev lower (R:Submodule ℂ V)(F:ℤ→Submodule ℂ V)(j:ℤ):=(F j).comap R.subtype
abbrev upper (R:Submodule ℂ V)(F:ℤ→Submodule ℂ V)(j:ℤ):=(F j).map R.mkQ

theorem bottom (l:Hodge.Full (within M i.range))(inj:Injective i)
    (s:∀x,i x∈M ↔x∈L)(r:∀j,(B j).comap i=A j) (P:Polarized u k A):
    ∃D:Polarized l k (lower i.range B),∀x y,D.H.B (i.rangeRestrict x) (i.rangeRestrict y)=P.H.B x y:=by
  let e:=LinearEquiv.ofInjective i inj
  have a:∀x,x∈L↔e x∈within M i.range:=fun x=>(s x).symm
  have b:∀x j,x∈A j↔e x∈lower i.range B j:=by
    intro x j;rw [←r];rfl
  exact ⟨push u l e a b P,fun x y=>PureTransfer.form_eval u e P x y⟩

theorem top (R:Submodule ℂ V) (l:Hodge.Full (R.mkQ '' M))(t:Hodge.Full (q '' M))
    (eq:q.ker=R)(sur:Surjective q)(m:∀j,(B j).map q=C j) (P:Polarized t k C):
    ∃D:Polarized l k (upper R B),∀x y,D.H.B (R.mkQ x) (R.mkQ y)=P.H.B (q x) (q y):=by
  subst R
  let e:=(q.quotKerEquivOfSurjective sur).symm
  have v (x):e (q x)=q.ker.mkQ x:=e.symm.injective (by rw [e.symm_apply_apply];rfl)
  have w (J:Set V)(x:T):x∈q '' J↔e x∈q.ker.mkQ '' J:=by
    constructor
    · rintro ⟨y,hy,rfl⟩;exact ⟨y,hy,(v y).symm⟩
    rintro ⟨y,hy,y'⟩;exact ⟨y,hy,e.injective ((v y).trans y')⟩
  have b:∀x j,x∈C j↔e x∈upper q.ker B j:=by
    intro x j;rw [←m];exact w _ x
  refine ⟨push t l e (w M) b P,fun x y=>?_⟩
  rw [←v,←v];exact PureTransfer.form_eval t e P _ _

end SharpPeriods.PureExact
