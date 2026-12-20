module

public import PeriodRelativeBetti.Scalars
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

@[expose] public section

/-!
# Computing the cohomology of a complex of presheaves objectwise
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

namespace Families

variable {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]
  (L : ShortComplex V) (F G : V ⥤ W) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private def cycles : (L.map F).cycles ⟶ F.obj L.homologyData.left.K :=
  (L.homologyData.left.map F).cyclesIso.hom

private def π : L.homologyData.left.K ⟶ L.homology := L.homologyData.left.π

private theorem projection :
    (L.map F).homologyπ ≫ (L.mapHomologyIso F).hom =
      cycles L F ≫ F.map (π L) :=
  (L.homologyData.left.map F).homologyπ_comp_homologyIso_hom

theorem natural (α : F ⟶ G) (g : L.map F ⟶ L.map G) (h : g.τ₂ = α.app L.X₂) :
    ShortComplex.homologyMap g ≫ (L.mapHomologyIso G).hom =
      (L.mapHomologyIso F).hom ≫ α.app L.homology := by
  have hf : cycles L F ≫ F.map L.homologyData.left.i =
      (L.map F).iCycles := (L.homologyData.left.map F).cyclesIso_hom_comp_i
  have hg : cycles L G ≫ G.map L.homologyData.left.i =
      (L.map G).iCycles := (L.homologyData.left.map G).cyclesIso_hom_comp_i
  have eq : ShortComplex.cyclesMap g ≫ cycles L G =
      cycles L F ≫ α.app L.homologyData.left.K := by
    rw [← cancel_mono (G.map L.homologyData.left.i),Category.assoc,Category.assoc,← α.naturality,
      hg,← Category.assoc,hf,ShortComplex.cyclesMap_i,h]
  rw [← cancel_epi (L.map F).homologyπ,ShortComplex.homologyπ_naturality_assoc,
    projection,← Category.assoc,eq,Category.assoc,← α.naturality,← Category.assoc,← projection,Category.assoc]

variable {A : Type} [SmallCategory A] (D : A ⥤ CochainComplex (ModuleCat.{0} ℂ) ℕ)

abbrev Mod := ModuleCat.{0} ℂ
abbrev sh := ComplexShape.up ℕ

def transpose : CochainComplex (A ⥤ Mod) ℕ where
  X k := D ⋙ HomologicalComplex.eval Mod sh k
  d i j := Functor.whiskerLeft D (HomologicalComplex.dNatTrans Mod sh i j)
  shape i j h := NatTrans.ext (funext fun a => (D.obj a).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun a => (D.obj a).d_comp_d i j k)

/-- Objectwise homology of a family of complexes of modules. -/
def pointwise (k : ℕ) :
    D ⋙ HomologicalComplex.homologyFunctor Mod sh k ≅ (transpose D).homology k :=
  NatIso.ofComponents (fun a => ((transpose D).sc k).mapHomologyIso ((CategoryTheory.evaluation A Mod).obj a)) (by
    intro x y g
    exact natural ((transpose D).sc k) _ _ ((CategoryTheory.evaluation A Mod).map g)
      ((HomologicalComplex.shortComplexFunctor Mod sh k).map (D.map g)) rfl)

end Families

end SharpPeriods.RelativeBetti
