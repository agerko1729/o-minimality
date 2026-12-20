module

public import PeriodRelativeBettiBaseChange.Missing
public import PeriodRelativeBettiBaseChange.Scheme
public import PeriodRelativeBettiBaseChange.Computation
public import PeriodSchemes.Away

@[expose] public section

/-!
# The punctured affine line fails base change at the missing fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry LongExact Schemes Opposite
open Set Cycles.Transport
open scoped Schemes Classical AffineRings
attribute [local instance] HasDerivedCategory.standard

theorem reflects {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (A : Position S) (u : T ⟶ S) (x : Point T) (h : IsIso (higher A u)) (k : Good (target A u) x) :
    Good A (along u x) := by
  let I := (Transfer.source (Image.map u) x A.higher) ≪≫ (site x).mapIso (@asIso _ _ _ _ _ h) ≪≫ @asIso _ _ _ _ _ k
  have eq : spec A (along u x) ≫ (groups A u x).hom = I.hom := (specialization A u x).symm
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ (groups A u x).isIso_hom I.isIso_hom eq

namespace Example

abbrev R := Polynomial ℂ
abbrev b : R := Polynomial.X
abbrev line := affine R
abbrev punctured := affine (Away b)
abbrev p : punctured ⟶ line := principal b

instance line_finite : LocallyOfFiniteType line.hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap ℂ R))).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
instance punctured_finite : LocallyOfFiniteType punctured.hom := by rw [← p.w];infer_instance
instance point_finite : LocallyOfFiniteType (affine ℂ).hom := by
  rw [show (affine ℂ).hom = 𝟙 Ground from Spec.map_id _]
  exact inferInstanceAs (LocallyOfFiniteType (𝟙 Ground))

def param (z : ℂ) : Point line := specMap (Polynomial.aeval z)
def position : Position line := ⟨⟨punctured,LongExact.empty,p,noPart _⟩,0⟩

theorem cont : Continuous param := by
  apply Continuous.comp continuous_spec
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  exact f.continuous

theorem nearby : param 0 ∈ closure (range (along p)) := by
  refine map_mem_closure cont (dense_compl_singleton (0 : ℂ) 0) fun z hz => ?_
  have h : Polynomial.aeval z ∈ window b := by
    change Polynomial.aeval z Polynomial.X ≠ _
    rw [Polynomial.aeval_X]
    exact hz
  exact ⟨_,principal_fac b ⟨_,h⟩⟩

theorem absent : param 0 ∉ range (along p) := by
  rintro ⟨x,hx⟩
  have h : Schemes.origin (param 0) ∈ range p.left := ⟨Schemes.origin x,congrArg Schemes.origin hx⟩
  exact (principal_mem b _).mp h (Polynomial.aeval_X _)

theorem fails : ¬Good position (param 0) := missing _ rfl _ ⟨fun z => isEmptyElim (show LongExact.empty.left from Schemes.origin z)⟩ nearby absent

theorem fails_pull : ¬IsIso (higher position (param 0)) := by
  let B := target position (param 0)
  have : IsEmpty (Point B.X) := by
    refine ⟨fun z => ?_⟩
    have he := square_apply p (param 0) z
    have hg : along (pr₂ p (param 0)) z = 𝟙 _ := by
      apply Over.OverMorphism.ext
      have h := to_base (along (pr₂ p (param 0)) z)
      rw [show (affine ℂ).hom = 𝟙 Ground from Spec.map_id _] at h
      exact (Category.comp_id _).symm.trans h
    exact absent ⟨_,he.trans (by rw [hg,along,Category.id_comp])⟩
  have h : IsClosedMap (along B.p) := by
    intro W _
    rw [show W = ∅ from eq_empty_of_forall_notMem (fun x => isEmptyElim x),image_empty]
    exact isClosed_empty
  intro hi
  apply fails
  simpa only [along,Category.id_comp] using reflects position (param 0) (𝟙 _) hi (closed B _ h)

end Example

end SharpPeriods.RelativeBetti.BaseChange
