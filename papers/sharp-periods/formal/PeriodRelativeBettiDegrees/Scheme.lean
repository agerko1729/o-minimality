module

public import PeriodRelativeBettiDegrees.Stars

@[expose] public section

/-!
# Bounds on nonseparated finite-type schemes by affine charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Degrees

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Classical AffineRings Schemes
open Stokes.Description (Described)

open IntegralChains

variable {X : Schemes.Space} [LocallyOfFiniteType X.hom]

/-- A Zariski open contained in one affine is semialgebraic in
that affine's complex point coordinates. -/
theorem model (A : Schemes.Chart X) {W : Set X.left} (hW : IsOpen W) (h : W ⊆ A.support) :
    ∃ (m : ℕ) (U : Set (SharpLN.LN.RealSpace m)), Described (· ∈ U) ∧
      Nonempty (↥U ≃ₜ ↥(Schemes.origin ⁻¹' W)) := by
  let E := AffineRings.affine A.ring
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A.ring
  let T := Schemes.origin ⁻¹' W
  have hs : T ⊆ range A.map := by rw [A.image]; exact preimage_mono h
  obtain ⟨L,hL⟩ := Schemes.finite_equations A.enter hW.isClosed_compl
  let U : Set E.Ambient := {x | x ∈ E.locus ⊥ ∧ ¬ ∀ d : ↥L, E.value d.val x = 0}
  have hu : Described (· ∈ U) := (E.described ⊥).both
    (Described.all fun d : ↥L => (E.polynomial d.val).eqv (AffineRings.CPoly.const 0)).neg
  have he (x : Schemes.Character A.ring) : x ∈ A.map ⁻¹' T ↔ E.store x ∈ U := by
    have hz := E.store_mem (show ⊥ ≤ RingHom.ker x.toRingHom from bot_le)
    change Schemes.origin (Schemes.applyAt A.enter x) ∈ W ↔ _
    simpa only [U,mem_ofPred_eq,hz,true_and,AffineRings.Affine.value_store,Subtype.forall,mem_compl_iff,
      not_not] using not_congr (hL x)
  have e : AffineRings.V (⊥ : Ideal A.ring) = univ := eq_univ_of_forall fun x =>
    show ⊥ ≤ RingHom.ker x.toRingHom from bot_le
  let v : Schemes.Character A.ring ≃ₜ E.locus ⊥ :=
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr e.symm)).trans (E.homeo ⊥)
  let w : ↥(A.map ⁻¹' T) ≃ₜ ↥((Subtype.val : E.locus ⊥ → E.Ambient) ⁻¹' U) := v.subtype he
  let y : ↥(A.map ⁻¹' T) ≃ₜ U := w.trans (unnest (fun _ hx => hx.1))
  exact ⟨_,U,hu,⟨y.symm.trans (A.embedding.isEmbedding.homeomorphOfSubsetRange hs)⟩⟩

/-- Neither separatedness nor nonsingularity is needed. Compactness
here is quasi-compactness of the underlying Zariski space. -/
theorem scheme (X : Schemes.Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] :
    Bounded (Schemes.Point X) := by
  obtain ⟨m,⟨A⟩⟩ := Schemes.exists_cover X
  let P : Fin m → Set (Schemes.Point X) := fun i => Schemes.origin ⁻¹' (A.chart i).support
  refine finite_cover P Finset.univ (fun i _ => ?_) (fun x => ?_) (fun t _ hn => ?_)
  · rw [show P i = range (A.chart i).map from (A.chart i).image.symm]
    exact (A.chart i).embedding.isOpen_range
  · obtain ⟨i,hi⟩ := A.covers (Schemes.origin x)
    exact ⟨i,Finset.mem_univ _,hi⟩
  · obtain ⟨i,hi⟩ := hn
    let W := ⋂ j ∈ t, (A.chart j).support
    have ho : IsOpen W := isOpen_biInter_finset fun j _ => (A.chart j).support_open
    have he : (⋂ j ∈ t, P j) = Schemes.origin ⁻¹' W := by simp only [W,P,preimage_iInter]
    rw [he]
    obtain ⟨_,_,hd,⟨e⟩⟩ := model (A.chart i) ho (iInter₂_subset i hi)
    exact (semialgebraic hd).homeo e

end SharpPeriods.RelativeBetti.Degrees
