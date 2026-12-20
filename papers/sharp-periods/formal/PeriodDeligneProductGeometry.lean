module

public import PeriodDeligneProjectiveSources

@[expose] public section

/-! # Pullbacks and complex points of the induced map between products -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProductGeometry
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneCurveFamilyDescent (Piecewise Stratified)
open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)

variable {Y:Space} (d:Product A.p X) (e:Product B.p Y) (f:X⟶Y)
abbrev map := e.lift A.p (d.coord≫f)
omit [Algebra.FiniteType ℂ K]
theorem first : map d e f≫B.p=A.p := e.fst _ _
theorem second : map d e f≫e.coord=d.coord≫f:=e.snd _ _
theorem structureSquare : IsPullback A.p.left d.coord.left (affine K).hom X.hom := by
  let b:= (Over.forget _).mapIso d.iso
  have h : IsPullback (base (affine K) X).left (target (affine K) X).left (affine K).hom X.hom:=
    IsPullback.of_hasPullback _ _
  have t:=congrArg Over.Hom.left d.first
  exact h.of_iso' b (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (t.trans (Category.comp_id _).symm) (Category.comp_id _).symm
    ((Category.id_comp _).trans (Category.comp_id _).symm) ((Category.id_comp _).trans (Category.comp_id _).symm)
theorem cartesian : IsPullback (map d e f).left d.coord.left e.coord.left f.left := by
  have q := congrArg Over.Hom.left (second d e f)
  apply IsPullback.of_right _ q (structureSquare e)
  rw [←Over.comp_left,first,f.w]
  exact structureSquare d
instance openMap [IsOpenImmersion f.left] : IsOpenImmersion (map d e f).left :=
  IsOpenImmersion.of_isPullback (cartesian d e f).flip inferInstance
instance finiteMap [IsFinite f.left] : IsFinite (map d e f).left :=
  MorphismProperty.of_isPullback (P:=@IsFinite) (cartesian d e f).flip inferInstance

theorem image : range (along (map d e f)) = pre e.coord (range (along f)) := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨along d.coord y,?_⟩
    change (y≫d.coord)≫f=(y≫map d e f)≫e.coord
    rw [Category.assoc y _,Category.assoc y (map d e f),second]
  rintro ⟨v,a⟩
  refine ⟨d.lift (z≫B.p) v,e.ext ?_ ?_⟩
  · change (d.lift _ v≫map d e f)≫B.p=z≫B.p
    rw [Category.assoc,first,d.fst]
  change (d.lift _ v≫map d e f)≫e.coord=z≫e.coord
  rw [Category.assoc,second,←Category.assoc,d.snd]
  exact a
def into [IsOpenImmersion f.left] : Open A B := ⟨map d e f,first d e f⟩
theorem removed [IsOpenImmersion f.left] (x:Character K) :
    (into d e f).removed x=pre (e.fiberIso (specMap x)).hom (range (along f))ᶜ := by
  change pre _ (range (along (map d e f)))ᶜ=pre (inclusion _ _≫e.coord) _
  rw [image];unfold pre;rw [along_comp];rfl

end SharpPeriods.DeligneProductGeometry


end

/-! ## Product families of finite type -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProductGeometry
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneCurveFamilyDescent (Piecewise Stratified)
open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)

variable {Y:Space} (d:Product A.p X) (e:Product B.p Y) (f:X⟶Y)
variable (K X) [LocallyOfFiniteType X.hom] [CompactSpace X.left]
abbrev space := ambient (affine K) X
abbrev projection := base (affine K) X
instance : LocallyOfFiniteType (space K X).hom := by
  have : LocallyOfFiniteType (projection K X).left :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst (affine K).hom X.hom))
  rw [←(projection K X).w];infer_instance
instance : CompactSpace (space K X).left := by
  have : IsLocallyNoetherian X.left:=LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : AlgebraicGeometry.IsNoetherian X.left:=⟨⟩
  have : QuasiCompact X.hom:=inferInstance
  have : QuasiCompact (projection K X).left :=
    inferInstanceAs (QuasiCompact (Limits.pullback.fst (affine K).hom X.hom))
  exact ⟨QuasiCompact.isCompact_preimage (f:=(projection K X).left) univ isOpen_univ isCompact_univ⟩
def family : Family K where
  X:=space K X
  Y:=space K X
  p:=projection K X
  i:=𝟙 _
def product : Product (family K X).p X:=⟨Iso.refl _,Category.id_comp _⟩
instance [IsSeparated X.hom] : IsSeparated (family K X).p.left:=
  inferInstanceAs (IsSeparated (Limits.pullback.fst (affine K).hom X.hom))
instance [SmoothOfRelativeDimension 1 X.hom] : SmoothOfRelativeDimension 1 (family K X).p.left:=
  inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst (affine K).hom X.hom))

def Claims:=∀{K:Type} [CommRing K] [Algebra ℂ K] {A B:Family K} {X Y:Space}
    (d:Product A.p X) (e:Product B.p Y) (f:X⟶Y),IsPullback (map d e f).left d.coord.left e.coord.left f.left ∧
    range (along (map d e f))=pre e.coord (range (along f))
theorem verified : Claims:=fun d e f => ⟨cartesian d e f,image d e f⟩

end SharpPeriods.DeligneProductGeometry
