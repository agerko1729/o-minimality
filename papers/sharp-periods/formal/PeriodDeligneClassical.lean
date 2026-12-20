module

public import PeriodPurePolar
public import PeriodDeligneExceptionalPolarization
public import PeriodDeligneRealizations

@[expose] public section

/-! # Polarizable fibers in arbitrary genus and in every projective dimension -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneClassical
open CategoryTheory AlgebraicGeometry Schemes
open PureAtlas DeligneTerms DeligneExamples DelignePureAbsolute
open scoped Schemes
attribute [local instance] PureAtlas.smooth
variable (X:Space)
def Good := ∃(_:Pure X), Polarizable X
theorem tate [Smooth (structureMap X).left] [IsSeparated (structureMap X).left] [CompactSpace X.left]
    (h:TateType (structureMap X) (mark X)) : Good X := by
  have : Pure X := DeligneExamples.tate X h
  exact ⟨this,fun k => (h.2 k).2.1⟩

theorem proper {Y:Space} (e:Y≅X) [Smooth (structureMap Y).left] [IsProper (structureMap Y).left] :
    Smooth (structureMap X).left ∧ IsProper (structureMap X).left := by
  rw [PureActions.point_unique (structureMap X) (e.inv ≫ structureMap Y)]
  change Smooth (e.inv.left ≫ (structureMap Y).left) ∧ IsProper (e.inv.left ≫ (structureMap Y).left)
  exact ⟨inferInstance,inferInstance⟩

theorem projective {d:ℕ} (e:PureProjective.scheme d≅X) : Good X := by
  obtain ⟨_,_⟩ := proper X e
  have := QuasiCompact.compactSpace_of_compactSpace (structureMap X).left
  exact tate X (PureProjective.compute (structureMap X) (mark X) (PureProjective.isomorphic e)).hodge

theorem curve {g:ℕ} (H:PureHyperelliptic.Data g) (e:PureHyperScheme.scheme H≅X) : Good X := by
  obtain ⟨_,_⟩ := proper X e
  have := QuasiCompact.compactSpace_of_compactSpace (structureMap X).left
  have u := (PurePolar.isomorphic (b:=mark X) (structureMap X) H e).2
  have : Pure X := {strict:=u.strict,opposed:=fun k => (u.purity k).2}
  exact ⟨this,fun k => (u.purity k).1⟩

end SharpPeriods.DeligneClassical


end

/-! ## Finite étale schemes of marked points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneClassical
open CategoryTheory AlgebraicGeometry Schemes
open PureAtlas DeligneTerms DeligneExamples DelignePureAbsolute
open scoped Schemes
attribute [local instance] PureAtlas.smooth
variable (X:Space)
variable [IsFinite X.hom]
theorem points : (univ:Set (Point X)).Finite :=
  ((X.hom.finite_preimage (finite_univ (α:=Ground))).preimage origin_injective.injOn).subset (fun _ _ => mem_univ _)

theorem one : Nonempty (Cover X 1) := by
  obtain ⟨c,h⟩ := PureActions.supporting (X:=X) _ ((isAffineOpen_top Ground).preimage X.hom)
  exact ⟨⟨fun _ => c,fun x => ⟨0,h.superset (mem_univ (X.hom x))⟩⟩⟩

variable [Etale X.hom]
theorem etale : Good X := by
  let p := structureMap X
  let b := mark X
  have : Smooth p.left := inferInstanceAs (Smooth X.hom)
  have : IsSeparated p.left := inferInstanceAs (IsSeparated X.hom)
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨C⟩ := one X
  let T := C.regions b
  apply tate
  apply PureAtlas.tate p b T (PureFibers.layout p b T)
  apply DeligneExamples.diagonal
  · intro i hi
    have e : ¬Schemes.relative (show Cech.Index 1 from i) := (DeligneExamples.relative i).not.mpr (not_not.mpr hi)
    have : IsOpenImmersion (T i).into.left := AlgebraicBundleSmooth.opened _ (T i).inside fun U f hf =>
      (T i).universal U f hf fun a => (e a).elim
    have h : Etale (Schemes.affine (T i).ring).hom := by rw [←(T i).into.w];infer_instance
    have : Algebra.Etale ℂ (T i).ring := RingHom.etale_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P:=@Etale) (φ:=CommRingCat.ofHom (algebraMap ℂ (T i).ring))).mp h)
    exact inferInstanceAs (Algebra.FormallyUnramified ℂ (T i).ring)
  intro i hi
  change Subsingleton (T i).ring
  obtain ⟨v,_⟩ := (T i).factors ((DeligneExamples.relative i).mpr hi)
  by_contra! e
  have := e
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (T i).ring) := PrimeSpectrum.nonempty_iff_nontrivial.mpr e
  exact isEmptyElim (v.left x)

end SharpPeriods.DeligneClassical


end

/-! ## Families with varying projective, hyperelliptic and finite étale fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneClassical
open CategoryTheory AlgebraicGeometry Schemes
open PureAtlas DeligneTerms DeligneExamples DelignePureAbsolute
open scoped Schemes
attribute [local instance] PureAtlas.smooth
variable (X:Space)
inductive Eligible (X:Space) : Prop
| projective {d:ℕ} (e:PureProjective.scheme d≅X)
| curve {g:ℕ} (H:PureHyperelliptic.Data g) (e:PureHyperScheme.scheme H≅X)
| finite (f:IsFinite X.hom) (a:Etale X.hom)

variable {X}
theorem Eligible.good (h:Eligible X) : Good X := by
  cases h with
  | projective e => exact DeligneClassical.projective _ e
  | curve H e => exact DeligneClassical.curve _ H e
  | finite _ _ => exact etale _
theorem Eligible.pure (h:Eligible X) : Pure X := h.good.choose
theorem Eligible.polarizable [Pure X] (h:Eligible X) : Polarizable X := h.good.choose_spec

open DeligneFiberModels (XAt YAt)
open DeligneFamilies (PureAt)
variable {K:Type} [CommRing K] [Algebra ℂ K] {Y:Space}
    (p:X⟶affine K) (i:Y⟶X)
def Fibers := ∀x:K→ₐ[ℂ]ℂ,Eligible (XAt p x)
theorem pair (h:Fibers p) (g:Fibers (i≫p)) : PureAt p i :=
  {ambient:=fun x => (h x).pure,marked:=fun x => (g x).pure}
theorem finite [IsFinite p.left] [Etale p.left] : Fibers p := fun x =>
  .finite (inferInstanceAs (IsFinite (Limits.pullback.snd p.left (specMap x).left)))
    (inferInstanceAs (Etale (Limits.pullback.snd p.left (specMap x).left)))

variable [IsClosedImmersion i.left] [PureAt p i]
abbrev Graded (k:ℕ) := ∀x:K→ₐ[ℂ]ℂ,
  DeligneGradedPolarization.All (DelignePairs.mixed (DeligneFiberModels.mark p i x) k)
theorem graded [IsFinite (i≫p).left] (h:Fibers p) (k:ℕ) : Graded p i k := by
  intro x
  let j := DeligneFiberModels.mark p i x
  have : IsFinite (YAt p i x).hom := inferInstanceAs (IsFinite (Limits.pullback.snd (i≫p).left (specMap x).left))
  have t : (DelignePairs.mark j).Finite := by
    change (range (along j)).Finite
    rw [←image_univ];exact (points _).image _
  rw [←DelignePureAbsolute.identifies j t k]
  exact DeligneExceptionalPolarization.marked (h x).polarizable t k

end SharpPeriods.DeligneClassical


end

/-! ## Unconditional filtered image and pointwise graded polarization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneClassical
open CategoryTheory AlgebraicGeometry Schemes
open PureAtlas DeligneTerms DeligneExamples DelignePureAbsolute
open scoped Schemes
attribute [local instance] PureAtlas.smooth
variable (X:Space)
open DeligneFamilies (PureAt)
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [Smooth p.left] [IsSeparated p.left]
theorem family [Smooth (i≫p).left] (a:Fibers p) (b:Fibers (i≫p)) (k:ℕ) :
    ∃_:PureAt p i,DeligneRealizations.Result p i k :=
  haveI := pair p i a b
  ⟨inferInstance,DeligneRealizations.realize p i k⟩
theorem marked [IsFinite (i≫p).left] [Etale (i≫p).left] (a:Fibers p) (k:ℕ) :
    ∃_:PureAt p i,DeligneRealizations.Result p i k ∧ ∀d,Graded p i d :=
  haveI := pair p i a (finite (i≫p))
  ⟨inferInstance,DeligneRealizations.realize p i k,graded p i a⟩
structure Claims : Prop where
  polar : ∀{X:Space},Eligible X → Good X
  family : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [Smooth p.left] [IsSeparated p.left]
    [Smooth (i≫p).left],Fibers p → Fibers (i≫p) → ∀k,∃_:PureAt p i,DeligneRealizations.Result p i k
  marked : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [Smooth p.left] [IsSeparated p.left]
    [IsFinite (i≫p).left] [Etale (i≫p).left],
    Fibers p → ∀k,∃_:PureAt p i,DeligneRealizations.Result p i k ∧ ∀d,Graded p i d
theorem verified : Claims := ⟨@Eligible.good,@family,@marked⟩

end SharpPeriods.DeligneClassical
