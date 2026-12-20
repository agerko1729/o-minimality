module

public import PeriodPureLinkMotion.Primitives

@[expose] public section

/-! # Transport of the pairing through Betti cylinders -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkMotion
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

variable {Z:TopCat.{0}}{E:Set Y}{M:Set Z}
open RelativeBetti (pull)
structure Cylinder (D:Set X)(M:Set Z) where
  marked:pair D ⟶pair M
  onOpen:C(Part Dᶜ,Part Mᶜ)
  commutes:Square marked onOpen
namespace Cylinder
variable (a:Cylinder D M)(b:Cylinder E M)
abbrev lower:=pull 1 a.marked
abbrev higher:=map a.onOpen 1
abbrev total:=map (compactMap a.marked) 2

def Compatible (l:Rel D→ₗ[ℂ]Rel E)(r:Open D→ₗ[ℂ]Open E)(s:V X 2→ₗ[ℂ]V Y 2):=
  Function.Surjective a.lower ∧ Function.Surjective a.higher ∧
  (∀u,l (a.lower u)=b.lower u) ∧ (∀v,r (a.higher v)=b.higher v) ∧ (∀w,s (a.total w)=b.total w)
end Cylinder
variable (a:Cylinder D M)(b:Cylinder E M)(C:Pairing D)(K:Pairing E)
    (l:Rel D→ₗ[ℂ]Rel E)(r:Open D→ₗ[ℂ]Open E)(s:V X 2→ₗ[ℂ]V Y 2)

theorem transport (p:Pairing M)(h:a.Compatible b l r s)(u:Rel D)(v:Open D):
    K.cup (l u) (r v)=s (C.cup u v):=by
  obtain ⟨z,rfl⟩:=h.1 u
  obtain ⟨w,rfl⟩:=h.2.1 v
  rw [h.2.2.1,h.2.2.2.1]
  exact (natural _ _ p K b.commutes _ _).trans ((h.2.2.2.2 _).symm.trans
    (congrArg s (natural _ _ p C a.commutes _ _).symm))

structure Claims :Prop where
  compact:∀{X:TopCat.{0}}[RegularSpace X](D:Set X),IsClosed D→IsCompact D→
    (∀x∈D,PurePotential.BasisAt x)→(∀x:D,PurePotential.BasisAt x)→Potentials X→Pairing D
  cylinder:∀{X Y Z:TopCat.{0}}{D:Set X}{E:Set Y}{M:Set Z}
    (a:Cylinder D M)(b:Cylinder E M)(C:Pairing D)(K:Pairing E)
    (l:Rel D→ₗ[ℂ]Rel E)(r:Open D→ₗ[ℂ]Open E)(s:V X 2→ₗ[ℂ]V Y 2),
    Pairing M →a.Compatible b l r s →∀u v,K.cup (l u) (r v)=s (C.cup u v)
  projection:∀{X Y:TopCat.{0}}(p:C(Y,X))(_A:Atlas X),Function.Surjective (map p 1)→Potentials Y

theorem verified :Claims where
  compact _:=compact
  cylinder a b C K l r s:=transport a b C K l r s
  projection p A:=(atlas A).pull p

end SharpPeriods.PureLinkMotion
