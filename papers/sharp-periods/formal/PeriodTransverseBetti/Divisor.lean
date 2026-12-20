module

public import PeriodTransverseBetti.Realization

@[expose] public section

/-!
# The divisor scheme is the entire analytic zero fiber in the affine open
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open AlgebraicGeometry GeometricPeriods TransverseSpecialization FreeConnection
open scoped AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
variable {Y : Schemes.Space} (V : Op Y) {S : Type} [CommRing S] [Algebra ℂ S]
  (p : Op.ring V →ₐ[ℂ] S) (g : Op.ring V) (T : Divisor p g)
abbrev embedding := MixedInverseImage.enter V p
def central := {y : Schemes.Point Y| y∈Op.locus V ∧ Op.value V g y = 0}

theorem on_char (a : S →ₐ[ℂ] ℂ) :
    Schemes.along (embedding V p) (Schemes.specMap a) = Op.point V (a.comp p) := by
  change Schemes.specMap a ≫ Schemes.specMap p ≫ (Op.chart V).enter =
    Schemes.specMap (a.comp p) ≫ (Op.chart V).enter
  rw [Schemes.spec_comp]
  exact (Category.assoc _ _ _).symm

include T
theorem image : range (Schemes.along (embedding V p)) = central V g := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rw [←Schemes.spec_recover x,on_char]
    refine ⟨Op.mem _ _,?_⟩
    rw [Op.value_eq _ _ (Op.mem V _),Op.char_point,AlgHom.comp_apply,(T.zero g).mpr (dvd_refl _),map_zero]
  rintro ⟨h,h₀⟩
  let b := Op.char V h
  have hk : RingHom.ker p.toRingHom ≤ RingHom.ker b.toRingHom := by
    change RingHom.ker p ≤ _
    rw [T.kernel,Ideal.span_le,singleton_subset_iff]
    exact (Op.value_eq V g h).symm.trans h₀
  refine ⟨Schemes.specMap (p.liftOfSurjective T.onto b hk),?_⟩
  rw [on_char,AlgHom.liftOfSurjective_comp]
  exact Op.point_char V h

theorem embedded : IsEmbedding (Schemes.along (embedding V p)) := by
  have _ : IsClosedImmersion (Schemes.specMap p).left := IsClosedImmersion.spec_of_surjective _ T.onto
  have ha := (Schemes.along_embedding (Op.chart V).enter).isEmbedding
  have hb := (Schemes.closed_embedding (Schemes.specMap p)).isEmbedding
  have e : Schemes.along (embedding V p) = Schemes.along (Op.chart V).enter ∘ Schemes.along (Schemes.specMap p) :=
    funext fun x => (Category.assoc x (Schemes.specMap p) (Op.chart V).enter).symm
  rw [e]
  exact ha.comp hb

def homeo : Schemes.Point (Schemes.affine S) ≃ₜ central V g :=
  (embedded V p g T).toHomeomorph.trans (Homeomorph.setCongr (image V p g T))

variable [Smooth Y.hom] [Smooth (Schemes.affine S).hom] (P : Pair Y)

include P in
theorem submersion : SmoothAlong (Y:= HodgeSheaf.Points Y) (Op.value V g) (onPoints (embedding V p)) := by
  intro x
  have h := (image V p g T).subset (mem_range_self x)
  let _ : Algebra ℂ (Op.ring (full S)) := (Op.chart (full S)).algebra
  have _ : Algebra.Smooth ℂ (Op.ring (full S)) := (show ∀U : Op (Schemes.affine S), Algebra.Smooth ℂ (Op.ring U) from fun _ => inferInstance) _
  have hg : Transverse g := (MixedInverseImage.divisor V p T).transverse
  exact ⟨transverse (GeometricGlobal.image P 0).M V g h.1 hg h.2,h.2⟩

end
end SharpPeriods.TransverseBetti
