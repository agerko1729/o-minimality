module

public import PeriodPureSerre.Differentials

@[expose] public section

/-! # Global functions in the integral two-chart presentation are constant -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureSerre
open PureCurve (P L incl reverse)
open PureBirkhoff (M D w e)
open LaurentPolynomial (T)
variable {J:Type} [Fintype J] [DecidableEq J]

variable {A B C:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    [Algebra P A] [Algebra P B] [Algebra L C]
    (f:A→ₐ[ℂ]C) (g:B→ₐ[ℂ]C)

open PureLaurent (Diff)
variable [IsScalarTower ℂ P A] [IsScalarTower ℂ P B] [IsScalarTower ℂ L C]

abbrev gluing := AlgHom.equalizer (f.comp (AlgHom.fst ℂ A B)) (g.comp (AlgHom.snd ℂ A B))
abbrev global:= ↥(gluing f g)
abbrev first : global f g→ₐ[ℂ] A:=(AlgHom.fst ℂ A B).comp (gluing f g).val

namespace Split
variable {f g} (r:Split f g J)

def pairs : (A × B)≃ₗ[ℂ](J→P×P):=
  ((r.a.equivFun.restrictScalars ℂ).prodCongr (r.b.equivFun.restrictScalars ℂ)).trans (PureLaurent.transpose J)

omit [IsScalarTower ℂ L C] in
theorem equal (z:A×B):z∈gluing f g ↔ r.pairs z∈(Diff r.d).ker:=by
  have h:Diff r.d (r.pairs z)=r.c.equivFun (f z.1-g z.2):=by
    funext j
    change PureCurve.delta (r.d j) (r.a.equivFun z.1 j,r.b.equivFun z.2 j)=_
    rw [PureCurve.delta_eq,map_sub,Pi.sub_apply,r.cw,r.ce]
  change f z.1=g z.2 ↔ Diff _ _=0
  rw [h,map_eq_zero_iff _ r.c.equivFun.injective,sub_eq_zero]

def sections:global f g≃ₗ[ℂ](Diff r.d).ker:=
  r.pairs.ofSubmodules (gluing f g).toSubmodule _ (by
    ext z
    obtain ⟨x,rfl⟩:=r.pairs.surjective z
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    exact r.equal x)

omit [IsScalarTower ℂ P A] [IsScalarTower ℂ P B] [IsScalarTower ℂ L C] in
include r in
theorem embedded : Injective (first f g):=by
  have a:Injective g:=by
    intro x y k
    apply r.b.equivFun.injective;funext i
    exact PureCurve.twist_injective _ ((r.ce x i).symm.trans (k ▸ r.ce y i))
  intro x y e
  have l:f x.val.1=g x.val.2:=x.prop
  have k:f y.val.1=g y.val.2:=y.prop
  exact Subtype.ext (Prod.ext e (a (l.symm.trans ((congrArg f e).trans k))))

omit [IsScalarTower ℂ L C] in
theorem constants [IsDomain A]:PureLaurent.left r.d=1:=by
  have v:=(PureLaurent.dimensions r.d).sections.transfer r.sections
  have:=v.finite
  have:=Function.Injective.isDomain (first f g) r.embedded
  have:=Algebra.IsIntegral.of_finite ℂ (global f g)
  let k:=AlgEquiv.ofBijective (Algebra.ofId ℂ (global f g))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=ℂ))
  exact v.rank.symm.trans (k.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self ℂ))

end Split
end SharpPeriods.PureSerre
