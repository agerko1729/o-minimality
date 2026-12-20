module

public import PeriodArithmeticOpen.Theorem
public import PeriodHodgeSheaf.Comparison
public import PeriodHodgeComparison.Transport

@[expose] public section

/-!
# Two de Rham realizations of the same Betti system
-/

namespace SharpPeriods.ArithmeticComparison

open Set Function Filter AlgebraicBundle HodgeComparison

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
variable [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
variable {F : Connection M} {G : Connection N}
variable {V : Schemes.Point X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} (a : Comparison A F) (b : Comparison A G)

def common : RationalTransport.Iso F G :=
  RationalTransport.Iso.ofParallel (fun x => (a.cycles x).symm.trans (b.cycles x)) (by
    intro x y p v
    obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨u,hu,h₀,h₁⟩ := path F γ v
    let w := fun t => (a.cycles (γ t)).symm (u t)
    have hw : Carries A γ w := (a.along_iff γ.continuous).mp (by
      simpa only [w,LinearEquiv.apply_symm_apply] using hu)
    let e : RationalTransport.Family M N := fun z => ((a.cycles z).symm.trans (b.cycles z)).toLinearMap
    have h : Along G γ (fun t => e (γ t) (u t)) := (b.along_iff γ.continuous).mpr hw
    exact eq_of_heq ((RationalTransport.same e γ.target h₁).symm.trans
      (along_monodromy G γ _ h (RationalTransport.same e γ.source h₀))))

def sheaves (e : (HodgeSheaf.solutions F).sheaf ≅ (HodgeSheaf.solutions G).sheaf) : RationalTransport.Iso F G :=
  common (HodgeSheaf.compare F (HodgeSheaf.solutions_system F) (.refl _))
    (HodgeSheaf.compare G (HodgeSheaf.solutions_system F) e)

def Claims : Prop :=
  ∀ (X : Schemes.Space) [Smooth X.hom] (M N : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    (F : Connection M) (G : Connection N),
    WeylKatz.Bundle.Global F → RegularSingular G →
    ∀ (e : (HodgeSheaf.solutions F).sheaf ≅ (HodgeSheaf.solutions G).sheaf),
    WeylKatz.Bundle.Global G ∧ Rational G ∧ DefinableFrames G ∧
      ∃! B : N ≅ M, RationalMorphism.Identifies (sheaves e) B ∧
        RationalMorphism.Flat F G B.hom ∧ RationalMorphism.Flat G F B.inv

theorem verified : Claims := by
  intro X _ M N _ _ _ _ F G hF hG e
  have h := ArithmeticOpen.comparison (sheaves e) hF hG
  exact ⟨h,IntegralTraits.rational G h,h.frames G,RationalMorphism.regular_iso (sheaves e)
    (IntegralTraits.rational F hF) hG⟩

end
end SharpPeriods.ArithmeticComparison
