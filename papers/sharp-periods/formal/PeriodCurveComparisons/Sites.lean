module

public import PeriodSaitoDiagrams
public import PeriodDeligneCurveFlags
public import PeriodDeligneCurveBase

@[expose] public section

/-!
# Regular maps of closed scheme pairs and actual integral Betti pullback
-/

noncomputable section

namespace SharpPeriods.CurveComparisons

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open DeligneMarked (Mark arrow)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Small curves)
open DeligneExceptional (pair)
open DeligneGeometry (Mixed)
open RelativeBetti (pull)
open SaitoExact (RationalMap)
open MixedProducts (Generates Separates)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open scoped Schemes Classical Topology
set_option autoImplicit false


structure Site where
  X : Space
  [finite : LocallyOfFiniteType X.hom]
  [compact : CompactSpace X.left]
  [separated : IsSeparated X.hom]
  M : Mark X
  closed : Algebraic M

attribute [instance] Site.finite Site.compact Site.separated

def scheme {X Y : Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (i : Y ⟶ X) [IsClosedImmersion i.left] : Site :=
  ⟨X,range (along i),DeligneClosedSupports.immersion i⟩

namespace Site
variable (A B C : Site) (k : ℕ)
abbrev H := RelativeBetti.Cohomology (pair A.M) k
abbrev L := RelativeBetti.lattice (pair A.M) k
abbrev Data := Mixed (A.L k)
structure Map where
  hom : A.X ⟶ B.X
  marked : MapsTo (along hom) A.M B.M

variable {A B C}
namespace Map
variable (f : A.Map B) (g : B.Map C)
def comp : A.Map C := ⟨f.hom≫g.hom,by rw [Schemes.along_comp];exact g.marked.comp f.marked⟩
def id (A : Site) : A.Map A := ⟨𝟙 A.X,fun x h => by simpa [along] using h⟩
abbrev betti : B.H k →ₗ[ℂ] A.H k := pull k (arrow f.hom f.marked)
theorem integral : MapsTo (f.betti k) (B.L k) (A.L k) := fun _ h => RelativeBetti.integral_pull _ _ h
theorem rational : RationalMap (f.betti k) (B.L k) (A.L k) := fun _ h => RationalHodge.integral _ (f.integral k h)
theorem comp_eq : (f.comp g).betti k=(f.betti k).comp (g.betti k) := by
  have e : arrow f.hom f.marked ≫ arrow g.hom g.marked=arrow (f.comp g).hom (f.comp g).marked := by
    apply Cycles.Transport.pair_ext
    ext x
    exact Category.assoc (show Point A.X from x) f.hom g.hom
  unfold betti
  rw [←e,DeligneExceptional.pull_comp]
theorem identity : (id A).betti k=LinearMap.id := by
  have e : arrow (id A).hom (id A).marked=𝟙 (pair A.M) := by
    apply Cycles.Transport.pair_ext
    ext x;exact Category.comp_id (show Point A.X from x)
  unfold betti;rw [e]
  simp [pull]
end Map
end Site


end SharpPeriods.CurveComparisons
