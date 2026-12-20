module

public import PeriodAnalyticDR.Exact
public import PeriodAnalyticDR.Comparison
public import PeriodHodgeSheaf.Naturality
public import PeriodHodgeSheaf.Equivalence

@[expose] public section

/-!
# The analytic de Rham complex resolves the horizontal local system
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

attribute [local instance] HasDerivedCategory.standard
variable (F) (d : ℤ) {B : Sheaves X}

/-- The Poincaré lemma, with any common cohomological shift. -/
def realize (e : B ≅ (HodgeSheaf.solutions F).sheaf) : Realizes F B d :=
  (shiftFunctor _ d).mapIso ((leading F).realize (exact_ne F) e)

def resolution : Realizes F (HodgeSheaf.solutions F).sheaf d :=
  realize F d (Iso.refl _)

theorem sheafIso_realize (e : B ≅ (HodgeSheaf.solutions F).sheaf) :
    sheafIso F (realize F d e) = e := by
  have t : unshift F (realize F d e) = (leading F).realize (exact_ne F) e := by
    apply Iso.ext
    exact Functor.preimage_map _
  rw [sheafIso, t, Leading.solutionsIso_realize]

theorem realizes_iff (B : Sheaves X) :
    Nonempty (Realizes F B d) ↔ Nonempty (B ≅ (HodgeSheaf.solutions F).sheaf) :=
  ⟨fun ⟨e⟩ => ⟨sheafIso F e⟩, fun ⟨e⟩ => ⟨realize F d e⟩⟩

variable {V : Points X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {A : Rule V}

def fromComparison (C : Comparison A.atPoint F) : Realizes F A.sheaf d :=
  realize F d (Rule.ofFiber C.toDR C.flat)

/-- Thus every comparison of flat germs is realized by an actual
derived isomorphism, with no change to the maps on fibers. -/
theorem comparison_recovers (h : A.System) (C : Comparison A.atPoint F) :
    comparison F h (fromComparison F d C) = C := by
  have he : (comparison F h (fromComparison F d C)).toDR = C.toDR := by
    change h.onFiber (solutions_system F) (sheafIso F (fromComparison F d C)) = C.toDR
    rw [fromComparison, sheafIso_realize]
    exact funext fun x => Rule.onFiber_ofFiber (A := A) (B := HodgeSheaf.solutions F)
      C.toDR C.flat h (solutions_system F) x
  generalize comparison F h (fromComparison F d C) = A' at he ⊢
  cases A'
  cases C
  cases he
  rfl

theorem comparable_iff (h : A.System) :
    Nonempty (Realizes F A.sheaf d) ↔ Nonempty (Comparison A.atPoint F) :=
  ⟨fun ⟨e⟩ => ⟨comparison F h e⟩, fun ⟨C⟩ => ⟨fromComparison F d C⟩⟩

end SharpPeriods.AnalyticDR
