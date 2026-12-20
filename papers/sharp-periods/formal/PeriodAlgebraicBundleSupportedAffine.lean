module

public import PeriodAlgebraicBundleSupportedAtlas
public import PeriodAffineSphere.ClosedMap
public import PeriodSchemePeriods.Automatic
public import PeriodAffineSphere.Comparison

@[expose] public section

/-! # An atlas over an affine base and its actual base changes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAffine
open AlgebraicBundleSupportedAtlas AlgebraicBundleSupportChange
open AlgebraicBundleMotion (Supported)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
variable {X Y : Space} (p : X ⟶ affine K) (i : Y⟶X)
    {m : ℕ} {C : Cover X m} (A : Regions C i)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
    {L : Type} [CommRing L] [Algebra ℂ L] (u : K→ₐ[ℂ]L)
omit [Algebra.FiniteType ℂ K] [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left] in
theorem natural : Cartesian (Pulled.morphism p i C u) := by
  refine ⟨IsPullback.of_hasPullback _ _,?_,Pulled.support _ _ _⟩
  rw [pullMap_snd]
  exact IsPullback.of_hasPullback _ _
theorem around [Nontrivial K] (h : Good A p) : Around p i := by
  let u := AlgHom.id ℂ K
  let U : Patch (affine K) := ⟨CommRingCat.of K,specMap u⟩
  let E := Pulled.cover p C u
  let T := Pulled.regions p i C u
  let B : Atlas p i U := ⟨m,E,T,T.layout _⟩
  have hd : U.enter=𝟙 (affine K) := spec_id
  have hU : IsOpenImmersion U.enter.left := by rw [hd];exact inferInstanceAs (IsOpenImmersion (𝟙 (affine K).left))
  have hg : Admits B := (natural p i (C:=C) u).good A T h
  intro x
  exact ⟨U,hU,B,by rw [hd];exact ⟨x,rfl⟩,hg⟩

end SharpPeriods.AlgebraicBundleSupportedAffine


end

/-! ## An ideal in a single affine scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAffine
open AlgebraicBundleSupportedAtlas AlgebraicBundleSupportChange
open AlgebraicBundleMotion (Supported)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
open AlgSphere.Single (projection fullCover regions)

variable {K R B : Type} [CommRing K] [Algebra ℂ K]
    [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
    [CommRing B] [Algebra ℂ B] [Algebra K B] [IsScalarTower ℂ K B]
    (I : Ideal R)
theorem descent (f : R→ₐ[K]B) (hf : Surjective f) (he : I=RingHom.ker f)
    (p : Supported K (⊥ : Ideal (R⧸I))) : Supported K (⊥:Ideal B) :=
  equiv ((Ideal.quotientEquivAlgOfEq K he).trans (Ideal.quotientKerAlgEquivOfSurjective hf)) p
theorem good (A : Regions (fullCover R) (cut I))
    (p : Supported K (⊥:Ideal R)) (q : Supported K (⊥ : Ideal (R⧸I))) : Good A (projection K) := by
  intro j
  let f : R→ₐ[K](A.covering (projection K)).ring j := (AlgSphere.Single.arrow A K).map j
  have h : Surjective f ∧ AlgSphere.Single.ideal I j = RingHom.ker f := AlgSphere.Single.closed A j
  by_cases e : relative j
  · exact descent I f h.1 (by simpa only [AlgSphere.Single.ideal,ite_eq_left e] using h.2) q
  have hi : Injective f := (RingHom.injective_iff_ker_eq_bot f).mpr
    (by simpa only [AlgSphere.Single.ideal,ite_eq_right e] using h.2.symm)
  exact equiv (AlgEquiv.ofBijective f ⟨hi,h.1⟩) p

end SharpPeriods.AlgebraicBundleSupportedAffine


end

/-! ## Completed comparison for a specified pair on a smooth affine base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAffine
open AlgebraicBundleSupportedAtlas AlgebraicBundleSupportChange
open AlgebraicBundleMotion (Supported)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
open AlgSphere.Single (projection fullCover regions)

variable (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.FiniteType ℂ R]
    (I : Ideal R)
local instance finite : LocallyOfFiniteType (affine K).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap ℂ K))).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance locally : LocallyOfFiniteType (projection (R:=R) K).left :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap K R))).mpr
    (RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.of_restrictScalars_finiteType ℂ K R))
local instance sep : IsSeparated (projection (R:=R) K).left :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap K R))))

theorem affineAround (p : Supported K (⊥:Ideal R)) (q : Supported K (⊥ : Ideal (R⧸I))) :
    Around (projection K) (cut I) := by
  intro x
  have : Nontrivial K := (show PrimeSpectrum K from x).nontrivial
  exact around (projection K) (cut I) (regions I) (good I (regions I) p q) x

variable [Smooth (affine K).hom]
    (h : RelativeBetti.Local.Stable (RelativeBetti.family (projection K) (cut I))) (k : ℕ)
abbrev pair : GeometricPeriods.Pair (affine K) :=
  GeometricPeriods.Pair.mk _ _ (projection K) (cut I) k h

theorem comparison (p : Supported K (⊥:Ideal R)) (q : Supported K (⊥ : Ideal (R⧸I))) :
    (∀d : ℤ,AlgebraicBundleSheaf.IsoClaim (GeometricGlobal.image (pair K I h k) d)) ∧
    ∀D : GeometricPeriods.Image (pair K I h k), AlgebraicBundle.RegularSingular D.F →
          AlgebraicBundleSheaf.IsoClaim D :=
  AlgebraicBundleSupportedAtlas.verified.comparison (affineAround K I p q)

end SharpPeriods.AlgebraicBundleSupportedAffine


end

/-! ## Affine comparison statements -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAffine
open AlgebraicBundleSupportedAtlas AlgebraicBundleSupportChange
open AlgebraicBundleMotion (Supported)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
open AlgSphere.Single (projection fullCover regions)

attribute [local instance] finite locally sep
structure Claims : Prop where
  atlas : ∀(K R : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.FiniteType ℂ R]
    (I : Ideal R), Supported K (⊥:Ideal R) → Supported K (⊥:Ideal (R⧸I)) →
      Around (projection K) (cut I)
  comparison : ∀(K R : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.FiniteType ℂ R]
    (I : Ideal R) [Smooth (affine K).hom]
    (h : RelativeBetti.Local.Stable (RelativeBetti.family (projection K) (cut I))) (k : ℕ),
    Supported K (⊥:Ideal R) → Supported K (⊥:Ideal (R⧸I)) →
    (∀d : ℤ,AlgebraicBundleSheaf.IsoClaim (GeometricGlobal.image (pair K I h k) d)) ∧
    ∀D : GeometricPeriods.Image (pair K I h k), AlgebraicBundle.RegularSingular D.F →
          AlgebraicBundleSheaf.IsoClaim D
theorem verified : Claims where
  atlas := fun K R _ _ _ _ _ _ _ _ I p q => affineAround K (R:=R) I p q
  comparison := fun K R _ _ _ _ _ _ _ _ I _ h k p q => comparison K (R:=R) I h k p q

end SharpPeriods.AlgebraicBundleSupportedAffine
