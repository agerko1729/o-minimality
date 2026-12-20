module

public import PeriodIntrinsicFibers.Surjection

@[expose] public section

/-!
# Intrinsic marked fibers, comparison with a product and proper étale descent
-/

noncomputable section

namespace SharpPeriods.IntrinsicFibers

open Set Function CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space along Point)
open DeligneTerms (Pure)
open DeligneMarked (Mark arrow mixed)
open DeligneStrata (Structure Variation)
open DeligneGeometry (Mixed)
open Cycles.Transport (pair pair_ext ofHomeomorph)
open RelativeBetti (pull lattice)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S T X Y Z : Space} {A : Mark X} {B : Mark Y} {k : ℕ}


structure Claims : Prop where
  functorial : ∀ {X Y : Space} {A : Mark X} {B : Mark Y} {k : ℕ} {N : Coh A k} {M : Coh B k},
    Canonical N → Canonical M → ∀ (f : X ⟶ Y) (h : MapsTo (along f) A B),M.Maps N (pull k (arrow f h))
  unique : ∀ {S : Space} [Smooth S.hom] (P : Pair S), Has P → ∃! M,System P M
  descent : ∀ {S T : Space} [Smooth S.hom] [Smooth T.hom] (P : Pair S) (g : T ⟶ S)
    [LocallyOfFiniteType (Schemes.pull P.p g).hom] [CompactSpace (Schemes.pull P.p g).left]
    (h : MixedInverseImage.Stable P g) [IsProper g.left] [Etale g.left],
    Function.Surjective g.left → Function.Surjective (along g) → Good (MixedInverseImage.change P g h) → Good P
  graphs : ∀ {S X L Z : Space} {p : L ⟶ S} {n : ℕ}
    (d : Product p X) (i : Z ⟶ L) [Smooth S.hom] [LocallyOfFiniteType L.hom] [CompactSpace L.left]
    [IsClosedImmersion i.left] [T2Space (Point X)] (b : Fin n → (S ⟶ X)) (h : ProjectiveMotion.Distinct b)
    (v : d.Above i b) (k : ℕ) [PureIntrinsic.Projective X] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom],
    Good (ProjectiveMotion.pair p i (d.graph i b h v) k)

theorem verified : Claims := ⟨@natural,@existence,fun P g _ _ h _ _ => trace P g h,
  fun d i _ _ _ _ _ b h v k _ _ _ => d.ordered i b h v k⟩


end SharpPeriods.IntrinsicFibers
