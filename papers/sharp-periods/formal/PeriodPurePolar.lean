module

public import PeriodPurePolar.Curves

@[expose] public section

/-! # The cup product polarization for smooth reciprocal hyperelliptic models in every genus -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PurePolar
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open scoped AffineRings Schemes

open PureCup PureDisk PureRiemann PureCech PureFibers
open PureCharts (SpaceOf Algebraic)
open scoped ComplexOrder
variable {X Y:Space} {b:Y⟶X} (p:X⟶affine ℂ) (e:range (along b)=∅)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left]

open PureHyperHodge PureTwoRows
open PureHyperelliptic (Data)
attribute [local instance] PureAtlas.smooth PureFibers.smooth PureFibers.compact PureFibers.joint_smooth
variable {g:ℕ} (H:Data g)

theorem criterion [SmoothOfRelativeDimension 1 X.hom] [CompactSpace (Point X)]
    (top:Module.finrank ℂ (Dual (b:=b) p 2 idPoint)=1) :
    Realized p e ↔ PureOne.halfRank p b := by
  refine ⟨?_,fun a=>weight_one p e a top⟩
  rintro ⟨_,_,z,_,h,_,_⟩
  exact (toRiemann p e z h).half

theorem curves [SmoothOfRelativeDimension 1 X.hom] [CompactSpace (Point X)]
    (c:Numbers p b g) (s:PureFibers.strict p b) : Realized p e ∧ Curve p b g := by
  have h:=weight_one p e (by unfold PureOne.halfRank;rw [c.rank,c.forms];rfl) (c.rank 2)
  refine ⟨h,?_⟩
  obtain ⟨_,_,_,B,_⟩:=h
  exact PureHyperHodge.all p b c s ⟨B⟩

theorem isomorphic [IsEmpty Y.left] (v:PureHyperScheme.scheme H ≅ X) :
    Realized p (DeligneCech.empty b) ∧ Curve p b g := by
  have:=PureCompact.subspace v.inv
  have:=two H ((PureHyperScheme.atlas H).ofIso v)
  obtain ⟨s,c⟩:=PureHyperScheme.transfer H p b v
  exact curves p _ c s

theorem scheme : Realized (PureHyperScheme.morphism H) (DeligneCech.empty (PureHyperScheme.mark H)) ∧ SchemeHodge H :=
  isomorphic _ H (Iso.refl _)

variable {B:Space} [Smooth B.hom] (P:GeometricPeriods.Pair B) (x:Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left]

theorem fiber (v:PureHyperScheme.scheme H ≅ pull P.p x) : PureFibers.Conclusion P x := by
  have c:=(isomorphic (b:=pullMap P.p x P.i) (pr₂ P.p x) H v).2
  exact PureTransfer.pure P x c.strict (c.purity _).1

structure Claims : Prop where
  criterion : ∀ {X Y : Space} {b : Y ⟶ X} (p : X ⟶ affine ℂ) (e : range (along b) = ∅)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left] [CompactSpace X.left]
    [SmoothOfRelativeDimension 1 X.hom] [CompactSpace (Point X)],
    Module.finrank ℂ (Dual (b:=b) p 2 idPoint) = 1 → (Realized p e ↔ PureOne.halfRank p b)
  hyperelliptic : ∀ {g : ℕ} (H : Data g),
    Realized (PureHyperScheme.morphism H) (DeligneCech.empty (PureHyperScheme.mark H)) ∧ SchemeHodge H
  transfer : ∀ {X Y : Space} {b : Y ⟶ X} (p : X ⟶ affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left] [CompactSpace X.left]
    {g : ℕ} (H : Data g) [IsEmpty Y.left],
    (PureHyperScheme.scheme H ≅ X) → Realized p (DeligneCech.empty b) ∧ Curve p b g
  fiber : ∀ {g : ℕ} (H : Data g) {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left],
    (PureHyperScheme.scheme H ≅ pull P.p x) → PureFibers.Conclusion P x

theorem verified : Claims := ⟨@criterion,@scheme,@isomorphic,@fiber⟩

end SharpPeriods.PurePolar
