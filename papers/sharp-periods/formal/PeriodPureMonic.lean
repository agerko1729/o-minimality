module

public import PeriodPureMonic.Table

@[expose] public section

/-! # Integral Hodge structures on smooth curves given by reciprocal monic equations -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureMonic
open CategoryTheory AlgebraicGeometry Schemes
attribute [local instance] AlgebraicBundleRelative.scalar
variable {m d:ℕ}

attribute [local instance] PureAtlas.smooth
variable {X Y:Space}

theorem chart {R:Type} [CommRing R] [Algebra ℂ R] [Smooth X.hom] (a:affine R ⟶ X)
    [IsOpenImmersion a.left] : Algebra.Smooth ℂ R := by
  have h:Smooth (a.left ≫ X.hom):=inferInstance
  rw [Over.w] at h
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) at h
  rw [HasRingHomProperty.Spec_iff (P:=@Smooth)] at h
  exact RingHom.smooth_algebraMap.mp h

namespace Data
variable (H:Data m d) (A:PureDuo.Two X H.u H.v)
include A

theorem regular [Smooth X.hom] : H.Regular := by
  have : Algebra.Smooth ℂ PureCurve.P := ⟨inferInstance,inferInstance⟩
  exact ⟨(PureAdjunction.criterion _ _ H.fw.monic.isRegular.left).mp (chart A.l),
    (PureAdjunction.criterion _ _ H.eg.monic.isRegular.left).mp (chart A.r)⟩

theorem smooth (h:H.Regular) : SmoothOfRelativeDimension 1 X.hom:=by
  have : Algebra.Smooth ℂ PureCurve.P := ⟨inferInstance,inferInstance⟩
  have := PureAdjunction.smooth _ _ h.w
  have := PureAdjunction.smooth _ _ h.e
  have := PurePolar.one (H.B h)
  have := PurePolar.one (H.C h)
  exact A.smooth 1

theorem curve (p:X⟶affine ℂ) (b:Y⟶X) [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)] [IsEmpty Y.left] :
    PurePolar.Realized p (DeligneCech.empty b) ∧ PureHyperHodge.Curve p b (PureLaurent.genus m d) := by
  have : Smooth X.hom:=by
    rw [←p.w]
    change Smooth (p.left ≫ Spec.map (𝟙 _))
    rw [Spec.map_id]
    change Smooth (p.left ≫ 𝟙 (affine ℂ).left)
    rw [Category.comp_id]
    infer_instance
  have h:=H.regular A
  have:=H.smooth A h
  exact PureDuo.scheme p b A (H.table h)

end Data

structure Claims : Prop where
  criterion : ∀{m d}(H:Data m d) {X:Space} (_A:PureDuo.Two X H.u H.v),
    (Smooth X.hom → H.Regular) ∧ (H.Regular → SmoothOfRelativeDimension 1 X.hom)
  dimension : ∀{m d}(H:Data m d), H.Regular → PureDuo.Data H.u H.v (PureLaurent.genus m d)
  periods : ∀{m d}(H:Data m d) {X Y:Space} (p:X⟶affine ℂ) (b:Y⟶X)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
    [CompactSpace X.left] [CompactSpace (Point X)] [IsEmpty Y.left], PureDuo.Two X H.u H.v →
      PurePolar.Realized p (DeligneCech.empty b) ∧ PureHyperHodge.Curve p b (PureLaurent.genus m d)

theorem verified : Claims where
  criterion H _ A:=⟨fun _=>H.regular A,H.smooth A⟩
  dimension:=Data.table
  periods H _ _ p b _ _ _ _ _ _ _ A:=H.curve A p b

end SharpPeriods.PureMonic
