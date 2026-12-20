module

public import PeriodPureExtension.Basis

@[expose] public section

/-! # Compatible Laurent bases from finite faithful modules over the line -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureExtension
open PureCurve (P L incl reverse)
open PureBirkhoff (M D w e)
open LaurentPolynomial (T)
variable {J:Type} [Fintype J] [DecidableEq J]

variable {A B C:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    [Algebra P A] [Algebra P B] [Algebra L C]
    (f:A→ₐ[ℂ]C) (g:B→ₐ[ℂ]C)

variable {f g} (l:Away incl f) (r:Away reverse g)
   [IsDomain A] [IsDomain B] [FaithfulSMul P A] [FaithfulSMul P B] [Module.Finite P A] [Module.Finite P B]

def raw : PureSerre.Raw f g (Fin (Module.finrank P A)) := by
  let a:=Module.finBasis P A
  let b:=Module.finBasis P B
  let c:=l.frame a left
  let d:=r.frame b right
  let e:=d.indexEquiv c
  refine ⟨⟨a,b.reindex e,c,l.bind,r.bind,fun i=>(l.eq a left i).symm⟩,d.reindex e,fun i=>?_⟩
  rw [Module.Basis.reindex_apply,Module.Basis.reindex_apply]
  exact (r.eq b right _).symm

structure Claims:Prop where
  bases : ∀{A B C:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    [Algebra P A] [Algebra P B] [Algebra L C] [IsDomain A] [IsDomain B] [FaithfulSMul P A] [FaithfulSMul P B]
    [Module.Finite P A] [Module.Finite P B] (f:A→ₐ[ℂ]C) (g:B→ₐ[ℂ]C),
    Away incl f → Away reverse g → Nonempty (PureSerre.Raw f g (Fin (Module.finrank P A)))

theorem verified:Claims where
  bases _ _ l r:=⟨raw l r⟩

end SharpPeriods.PureExtension
