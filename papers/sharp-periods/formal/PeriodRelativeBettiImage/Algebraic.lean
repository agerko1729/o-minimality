module

public import PeriodRelativeBettiImage.Adapted
public import PeriodSchemes.Image
public import PeriodRelativeBetti.Finite

@[expose] public section

/-!
# A contraction basis for every closed pair of locally finite type complex schemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Topology Classical AffineRings Schemes
open Stokes.Description (Described)
open SharpLN.LN (RealSpace)

theorem relative_at {m : ℕ} {A Z : Set (RealSpace m)}
    (ha : Described (· ∈ A)) (hz : Described (· ∈ Z)) (x : A) (hx : x.val ∈ Z) :
    BasisAt (Subtype.val ⁻¹' Z) x := by
  obtain ⟨_,D,E,e,h,_⟩ := faces_model ha hz
  obtain ⟨y,rfl⟩ := e.surjective x
  exact (faces_at D E y ((h y).mpr hx)).map e.isOpenEmbedding h

variable {X Y : Schemes.Space}

abbrev space (X : Schemes.Space) := TopCat.of (Schemes.Point X)

def map (p : X ⟶ Y) : space X ⟶ space Y := TopCat.ofHom ⟨Schemes.along p,Schemes.continuous_along p⟩

variable [LocallyOfFiniteType X.hom]

theorem basis_closed {W : Set X.left} (hW : IsClosed W) (hc : IsClosed (Schemes.origin ⁻¹' W)) :
    Basis (Schemes.origin ⁻¹' W) := by
  intro x
  by_cases hx : Schemes.origin x ∈ W
  · let A := Schemes.Chart.above (Schemes.origin x)
    have hm : x ∈ range A.map := A.image.symm ▸ Schemes.Chart.above_mem _
    obtain ⟨y,hy⟩ := hm
    let E := AffineRings.affine A.ring
    let _ := Algebra.FiniteType.isNoetherianRing ℂ A.ring
    obtain ⟨L,hL⟩ := Schemes.finite_equations A.enter hW
    let Z : Set E.Ambient := {z | ∀ d : ↥L, E.value d.val z = 0}
    have hz : Described (· ∈ Z) :=
      Described.all fun d : ↥L => (E.polynomial d.val).eqv (AffineRings.CPoly.const 0)
    have eh : AffineRings.V (⊥ : Ideal A.ring) = univ := eq_univ_of_forall fun z =>
      show ⊥ ≤ RingHom.ker z.toRingHom from bot_le
    let e : Schemes.Character A.ring ≃ₜ E.locus ⊥ :=
      ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr eh.symm)).trans (E.homeo ⊥)
    have he (z) : (e z).val ∈ Z ↔ Schemes.origin (A.map z) ∈ W := by
      change (∀ d : ↥L, E.value d.val (E.store z) = 0) ↔ Schemes.origin (Schemes.applyAt A.enter z) ∈ W
      simpa only [AffineRings.Affine.value_store,Subtype.forall] using (hL z).symm
    have hf (z : E.locus ⊥) : z.val ∈ Z ↔ Schemes.origin (A.map (e.symm z)) ∈ W := by
      rw [← he,Homeomorph.apply_symm_apply]
    have h := relative_at (E.described ⊥) hz (e y) ((he y).mpr (hy.symm ▸ hx))
    have hs := h.map (T := Schemes.origin ⁻¹' W) (A.embedding.comp e.symm.isOpenEmbedding) hf
    simpa only [Function.comp_apply,Homeomorph.symm_apply_apply,hy] using hs
  · exact outside hc hx (contracts_scheme X x)

/-- No reducedness, separatedness or smoothness is required. -/
theorem basis_scheme (f : Y ⟶ X) [IsClosedImmersion f.left] :
    Basis (range (Schemes.along f)) := by
  let _ := IntegralChains.of_closed f
  rw [Schemes.closed_image]
  exact basis_closed f.left.isClosedEmbedding.isClosed_range
    ((Schemes.closed_image f) ▸ (Schemes.closed_embedding f).isClosed_range)

end SharpPeriods.RelativeBetti.Image
