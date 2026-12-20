module

public import PeriodAlgebraicBundleBase.Points

@[expose] public section

/-! # Functoriality of integration across base changes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleBase

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleSheet
open scoped AffineRings
namespace Morphism
variable {u : K →ₐ[ℂ] L} {S : Rings K G} {U : Rings L G} (v : Morphism u S U)
abbrev abs : S.abs.block.Morphism U.abs.block where
  map i := morph (v.map i)
  commutes i j e x := by
    change (morph (v.map j)).f ((morph (S.abs.map i j e)).f x) = (morph (U.abs.map i j e)).f ((morph (v.map i)).f x)
    rw [← AlgebraicBundleDescent.comp,← AlgebraicBundleDescent.comp,
      show (v.map j).comp (S.abs.map i j e) = (U.abs.map i j e).comp (v.map i) from AlgHom.ext (v.square i j e)]

theorem project (i n x) : forget L (U.R i) n (DeRham.pull (v.map i) n x) = v.pull i n (forget K (S.R i) n x) := by
  obtain ⟨y,rfl⟩ := DeRham.symbol_surj ℂ x
  simp only [DeRham.project_sum,map_sum,DeRham.pull_smul,map_smul,pull_scale,DeRham.pull_symbol,forget_symbol,
    RelativeBase.Lift.pull_symbol];rfl

variable (X : S.Presentation) (Y : U.Presentation)
abbrev tame := (U.tame Y).pull (S.tame X) v.points U.square S.square
  (fun i _ _ h => ⟨fun _ => mem_univ _,SmoothDescent.tame_forward (X i) (Y i) (v.map i) h.2⟩)
abbrev ordinary := Evaluation.map U.square S.square v.points
theorem compatible : Map.Commutes v.ordinary.total (v.tame X Y).total (S.restrict X).total (U.restrict Y).total :=
  fun _ => rfl
theorem evaluates : Map.Commutes v.abs.total (v.tame X Y).total (S.integrate X).total (U.integrate Y).total :=
  fun t => funext fun i => AlgebraicBundleCompare.square (X i) (Y i) (v.map i) (t i)
theorem comparison (x) : U.comparison Y (v.abs.total.h x) = v.ordinary.total.h (S.comparison X x) := by
  apply (U.captures Y).1
  rw [U.determines,(v.compatible X Y).classes,S.determines,(v.evaluates X Y).classes]
theorem natural (k x b) : U.read Y k (v.abs.total.h x) b = S.read X k x (v.points.betti k b) := by
  change Evaluation.pairing _ k (U.comparison Y (v.abs.total.h x)) b = _
  rw [v.comparison X Y]
  exact Evaluation.natural _ _ _ k _ _
end Morphism

end SharpPeriods.AlgebraicBundleBase


end

/-! ## Canonical base change in diagram homology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleBase

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleSheet
open scoped AffineRings
structure Claims : Prop where
  betti : ∀ (K L : Type) [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (G : Diagram.Shape) (S : Rings K G) (y : Pt L) (k : ℕ),
    Bijective (((incl L S).fiber y).betti k)
  natural : ∀ (K L : Type) [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    (u : K →ₐ[ℂ] L) (G : Diagram.Shape) (S : Rings K G) (U : Rings L G)
    (v : Morphism u S U) (X : S.Presentation) (Y : U.Presentation) (k : ℕ) (x : S.absolute.H)
    (b : U.space.Betti k), U.read Y k (v.abs.total.h x) b = S.read X k x (v.points.betti k b)
theorem verified : Claims where
  betti _ L _ _ _ _ _ _ _ S y k := ((cartesian L S).fiber y).betti k
  natural _ _ _ _ _ _ _ _ _ _ v := v.natural

end SharpPeriods.AlgebraicBundleBase
