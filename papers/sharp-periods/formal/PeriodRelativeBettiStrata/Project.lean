module

public import PeriodRelativeBettiStrata.Tests
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

@[expose] public section

/-!
# Chevalley projection and its effect on the complex points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Topology
open scoped Classical

variable {R Q : Type} [CommRing R] [Algebra ℂ R] [CommRing Q] [Algebra ℂ Q]
  (f : R →ₐ[ℂ] Q)

theorem origin_comp (x : Pt Q) :
    origin (x.comp f) = PrimeSpectrum.comap f.toRingHom (origin x) := by
  unfold origin
  rw [Schemes.spec_comp]
  rfl

variable [Algebra.FiniteType ℂ R] [Algebra.FiniteType ℂ Q]

theorem projects {W : Set (PrimeSpectrum Q)} (hw : IsLocallyClosed W) (x : Pt R) :
    origin x ∈ PrimeSpectrum.comap f.toRingHom '' W ↔
      ∃ y : Pt Q, origin y ∈ W ∧ y.comp f = x := by
  let _ : LocallyOfFiniteType (Schemes.affine R).hom :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let _ : LocallyOfFiniteType (Schemes.affine Q).hom :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  constructor
  · rintro ⟨z,hz,eq⟩
    let U := W ∩ PrimeSpectrum.comap f.toRingHom ⁻¹' {origin x}
    have hc : IsClosed {origin x} := Schemes.origin_closed (Schemes.specMap x)
    have hu : IsLocallyClosed U := hw.inter (hc.preimage (PrimeSpectrum.continuous_comap _)).isLocallyClosed
    have hn : U.Nonempty := ⟨z,hz,eq⟩
    let _ : JacobsonSpace (PrimeSpectrum Q) := LocallyOfFiniteType.jacobsonSpace (Schemes.affine Q).hom
    obtain ⟨v,⟨hv,hv'⟩,hV⟩ := nonempty_inter_closedPoints hn hu
    obtain ⟨t,ht⟩ := (Schemes.closedPoints (Schemes.affine Q)).surjective ⟨v,hV⟩
    let y := Schemes.algebraMapOf t
    have e : origin y = v := by
      unfold origin y
      rw [Schemes.spec_recover]
      exact congrArg Subtype.val ht
    refine ⟨y,e.symm ▸ hv,Schemes.spec_inj (Schemes.origin_injective ?_)⟩
    change origin (y.comp f) = origin x
    rw [origin_comp,e]
    exact hv'
  · rintro ⟨y,hy,rfl⟩
    exact ⟨origin y,hy,(origin_comp _ _).symm⟩

theorem project (hf : f.toRingHom.FinitePresentation) (W : Set (PrimeSpectrum Q))
    (hw : IsLocallyClosed W) (hw' : IsConstructible W) :
    Decides (fun x => ∃ y : Pt Q, origin y ∈ W ∧ y.comp f = x) := by
  simp only [← projects f hw]
  exact constructible (PrimeSpectrum.isConstructible_comap_image hf hw')

end SharpPeriods.RelativeBetti.Strata
