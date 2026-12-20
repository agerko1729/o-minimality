module

public import PeriodTransverseBetti.Divisor

@[expose] public section

/-!
# The topological and mixed algebraic nearby comparisons at a smooth divisor
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Constant jets give the same period comparison as topological restriction
-/

section n0agreement

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology Schemes AlgebraicGeometry
open AlgebraicGeometry GeometricPeriods HodgeSheaf
attribute [local instance] HasDerivedCategory.standard
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  {f : X ⟶ Y} {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
open SpecializationRelative SpecializationPiece
open TransverseSpecialization (supported Horizontal Divisor ring sectionMap)
variable (D : Image P) (E : Image Q)
  (k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M)
  (U : Op X) (V : Op Y) (h : U.val≤f.left ⁻¹ᵁ V.val)
  (g : Op.ring V) (T : Divisor (ring f U V h) g) (A : KM (D.F.affine V) g)
def value (x : Points X) (v : MixedComparison.V P (Schemes.along f x)) : MixedComparison.V Q x :=
  (actual Q x).hom ((stalk x).map (rebase C).hom
    ((fiber (onPoints f) x P.cohom).hom ((actual P (Schemes.along f x)).inv v)))

private theorem reads_eq {A B M N W : Mod} (s : M ≅ A) (t : N ⟶ B) (p : M ⟶ W) (q : W ⟶ N) (h : A ⟶ B)
    (e : p ≫ q ≫ t = s.hom ≫ h) (v : A) : t (q (p (s.inv v))) = h v := by
  exact (ConcreteCategory.congr_hom e (s.inv v)).trans (congrArg h (s.inv_hom_id_apply v))

theorem value_eq (x : Points X) (v : MixedComparison.V P (Schemes.along f x)) :
    value C x v = (MixedInverseImage.base C x).symm v :=
  reads_eq (actual P (Schemes.along f x)) (actual Q x).hom (fiber (onPoints f) x P.cohom).hom
    ((stalk x).map (rebase C).hom) (MixedInverseImage.base C x).symm.toModuleIso.hom (equals C x) v

def ConstantJets :=
  letI := TransverseSpecialization.moduleAt (M := E.M) f U V h
  letI := SpecializationSheaf.finite D.M V
  ∀e : Op.sections U E.M ≃ₗ[Op.ring V] supported A, Horizontal (k := k) f U V h D E T A e →
    ∀ (v : Op.sections V D.M) (x : Schemes.Point X), x∈Op.locus U →
      E.identify.sectionClass (e.symm (sectionMap A (TransverseSpecialization.top A T.transverse) v)) x =
        value C x (D.identify.sectionClass v (Schemes.along f x))

theorem constant_jets (hk : AlgebraicBundleInverse.Agrees f C D E k) : ConstantJets C D E k U V h g T A := by
  let _ := TransverseSpecialization.moduleAt (M := E.M) f U V h
  have _ := SpecializationSheaf.finite D.M V
  intro e he v x hx
  rw [← he.1 v,LinearEquiv.symm_apply_apply,value_eq]
  exact (MixedInverseImage.base C x).eq_symm_apply.mpr (TransverseSpecialization.agreement f U V h C D E hk v x hx)

end n0agreement

/-!
## The topological and mixed algebraic nearby comparisons at a smooth divisor
-/

section n0main

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open AlgebraicGeometry GeometricPeriods TransverseSpecialization FreeConnection
open scoped AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
variable {Y : Schemes.Space} (V : Op Y) {S : Type} [CommRing S] [Algebra ℂ S]
  (p : Op.ring V →ₐ[ℂ] S) (g : Op.ring V) (T : Divisor p g)
open HodgeSheaf (Points)
open SpecializationRelative (KM)
variable [Smooth Y.hom] [Smooth (Schemes.affine S).hom]
  {P : Pair Y} {Q : Pair (Schemes.affine S)} (C : GeometricComparison.Compatible P Q (embedding V p))
  (D : Image P) (E : Image Q)
local instance : Algebra ℂ (Op.ring (full S)) := (Op.chart (full S)).algebra

def Matched :=
  let f := embedding V p
  let W := full S
  let h := MixedInverseImage.within V p
  let t := MixedInverseImage.divisor V p T
  Nonempty (Schemes.Point (Schemes.affine S) ≃ₜ central V g) ∧ Realization C (Op.value V g) E ∧
    ∃! k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M,
      (AlgebraicBundleInverse.Agrees f C D E k ∧ AlgebraicBundleInverse.Parallel f E.F D.F k) ∧
      MixedInverseImage.Mixed C D E k ∧
      ∀A : KM (D.F.affine V) g,
        MixedInverseImage.Nearby C D E k W V h t A ∧ ConstantJets C D E k W V h g t A

theorem matched (hD : RegularSingular D.F) (hE : RegularSingular E.F) : Matched V p g T C D E := by
  have hr := GeometricComparison.rational E GeometricDirect.gaussManin hE
  obtain ⟨k,hk,hu⟩ := AlgebraicBundleInverse.geometric (embedding V p) C D E hr hD
  refine ⟨⟨homeo V p g T⟩,realization_of_smooth C (Op.value V g) E (submersion V p g T P),
    k,⟨hk,MixedInverseImage.mixed C D E hk.1 hk.2 hr hD,fun A => ?_⟩,fun _ t => hu _ t.1⟩
  exact ⟨MixedInverseImage.nearby C D E k _ V _ _ _ hk.1 hk.2 hr hD,constant_jets _ _ _ _ _ _ _ _ _ _ hk.1⟩

theorem geometric (a b : ℤ) : Matched V p g T C (GeometricGlobal.image P a) (GeometricGlobal.image Q b) :=
  matched _ _ _ _ _ _ _ (GeometricGlobal.regular P a) (GeometricGlobal.regular Q b)

end n0main

end
end SharpPeriods.TransverseBetti
