module

public import PeriodPureAtlas.Isomorphism

@[expose] public section

/-! # Tate Hodge structures on an absolute scheme with two projective-line charts -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureAtlas
open Schemes

open PureSpan

open PureDegeneration PureForms AlgebraicBundleCech
attribute [local instance] PureFibers.smooth PureFibers.compact smooth
abbrev LineAtlas (X : Space) := Two X PureCurve.incl PureCurve.reverse

theorem geometric {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left]
    (A : LineAtlas (pull P.p x)) : PureFibers.Conclusion P x := by
  have : LocallyOfFiniteType (pr₂ P.p x).left := inferInstanceAs (LocallyOfFiniteType (pullback.snd P.p.left x.left))
  obtain ⟨T,⟨C⟩⟩ := charted P.p P.i x A
  exact PureFibers.of_rows P x T (line_rows _ C)

variable {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
  [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
  [IsSeparated p.left] [CompactSpace X.left]

abbrev integral (k : ℕ) := PureFibers.lattice p b (specMap PureCech.idPoint) k

omit [Smooth (b ≫ p).left] [IsSeparated p.left] in
theorem full (k : ℕ) : Hodge.Full (integral p b k) := by
  have : LocallyOfFiniteType (affine ℂ).hom := by
    change LocallyOfFiniteType (Spec.map (𝟙 _))
    rw [Spec.map_id];infer_instance
  exact PureFibers.full p b (specMap PureCech.idPoint) k

def TateType := PureFibers.strict p b ∧ ∀ k,
  (∀ j,PureFibers.canonical p b k j = if 2*j ≤ (k:ℤ) then ⊤ else ⊥) ∧
  Nonempty (Polarized (full p b k) k (PureFibers.canonical p b k)) ∧
    Opposed (full p b k) k (PureFibers.canonical p b k)

theorem tate {m} {C : Cover X m} (T : Regions C b) (E : AffineRings.Layout (T.covering p).cochains)
    (h : Tate (diagram T p)) : TateType p b := by
  refine ⟨(PureFibers.strict_on _ _ T).mpr h.strict,fun k => ?_⟩
  rw [PureFibers.computes p b T E]
  refine ⟨fun j => ?_,h.polarization k (full p b k) (PureCech.integration T p E k)⟩
  change (F (diagram T p) k j).map (PureCech.integration T p E k).toLinearMap = _
  rw [h.filtration_eq]
  split
  · rw [Submodule.map_top,LinearMap.range_eq_top.mpr (PureCech.integration T p E k).surjective]
  exact Submodule.map_bot _

theorem polarized [IsEmpty Y.left] (A : LineAtlas X) : TateType p b := by
  have := locallyFinite p
  have := separated p
  let T := A.cover.regions b
  exact tate p b T (PureFibers.layout p b T) (line _ (A.charts p T))

structure Claims : Prop where
  charts : ∀ {X Y : Space} {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]
    {f g : R →ₐ[ℂ] L} (A : Two X f g) (p : X ⟶ affine ℂ) (b : Y ⟶ X) [IsEmpty Y.left]
    (T : Regions A.cover b), Nonempty (PureSpan.Charts (T.covering p) f g)
  point : ∀{X : Space} (p : X ⟶ affine ℂ) [Smooth p.left] [IsSeparated p.left] [CompactSpace X.left],
    LineAtlas X → TateType p (mark X)
  fiber : ∀{B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left],
    LineAtlas (pull P.p x) → PureFibers.Conclusion P x

theorem verified : Claims where
  charts A p _ _ T := ⟨A.charts p T⟩
  point p _ _ _ A := polarized p (mark _) A
  fiber P x _ _ _ _ := geometric P x

end SharpPeriods.PureAtlas
