module

public import PeriodHodgeArcs.Algebraic
public import PeriodHodgeWeights.Regular

@[expose] public section

/-!
# Regularity of a holomorphic scalar section from its behavior on all arcs
-/

noncomputable section

namespace SharpPeriods.RegularSections

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (C : Chart D.M)


variable (v : RationalEtale.Pt C.ring → ℂ)

def regular := ∃! a : C.ring,∀ x,v x=x a
def onArcs := ∀ x,HodgeArcs.Arc x → MeromorphicAt (v ∘ x) 0

theorem scalar (h : RationalSections.Holomorphic C.t v) : regular D C v ↔ onArcs D C v := by
  constructor
  · rintro ⟨b,hb,_⟩ x hx
    exact (hx b).congr (.of_forall fun z => (hb (x z)).symm)
  intro a
  let u : RationalEtale.Pt C.ring → Fin 2 → ℂ := fun x => ![1,v x]
  have hol : HodgeCoordinates.Holomorphic u C.t := by
    intro x
    obtain ⟨p,hp⟩ := h x
    refine ⟨⟨p,u ∘ p.g,?_,.of_forall fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩⟩⟩
    intro i
    fin_cases i
    · exact analyticAt_const
    exact hp
  have nz : ∀ x,u x≠0 := fun x t => one_ne_zero (congrFun t 0)
  have he : HodgeArcs.HolomorphicExtension u := by
    intro x hx
    refine HodgeArcs.remove _ (HodgeArcs.meromorphic_vector _ ?_) (.of_forall fun z => nz _)
    intro i
    fin_cases i
    · exact analyticAt_const.meromorphicAt
    exact a x hx
  have k := (HodgeArcs.algebraic u C.coordinates (RationalMorphism.storage C) hol (fun _ => ⟨0,one_ne_zero⟩)).2.mpr he
  have g : HodgeCoordinates.ratio u 1 0=v := by ext; simp [u,HodgeCoordinates.ratio]
  have f := k 1 0
  rw [g] at f
  exact AlgebraicBundleExtension.remove C.coordinates (HodgeWeights.approach D C h)
    (RationalSections.generic (SpecializationModules.etale C.coordinates) f h)


end SharpPeriods.RegularSections
