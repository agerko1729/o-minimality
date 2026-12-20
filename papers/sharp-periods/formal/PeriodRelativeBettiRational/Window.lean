module

public import PeriodRelativeBettiGeometric.Windows
public import PeriodRelativeBetti.Finite

@[expose] public section

/-!
# Finite Betti groups over a semialgebraic set in a scheme chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Classical AffineRings Schemes
open Stokes.Description (Described)
open IntegralChains

variable {X S : Schemes.Space} (p : X ⟶ S) (D : Schemes.Chart S)
    (B : AffineRings.Affine D.ring) (U : Set B.Ambient)

def view := D.map '' (B.store ⁻¹' U)
abbrev above := Schemes.along p ⁻¹' view D B U

variable [LocallyOfFiniteType X.hom]

theorem finiteWindow (hu : Described (· ∈ U)) (J : Geometric.Window p D) (i : Fin J.count)
    {W : Set X.left} (hW : IsOpen W) (h : W ⊆ (J.chart i).support) :
    HasFinite (Schemes.origin ⁻¹' W ∩ above p D B U) := by
  let A := J.chart i
  let E := AffineRings.affine A.ring
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A.ring
  let T := Schemes.origin ⁻¹' W ∩ above p D B U
  have hs : T ⊆ range A.map := by rw [A.image];exact inter_subset_left.trans (preimage_mono h)
  obtain ⟨L,hL⟩ := Schemes.finite_equations A.enter hW.isClosed_compl
  let V : Set E.Ambient := {x | (x ∈ E.locus ⊥ ∧ ¬ ∀ d : ↥L, E.value d.val x = 0) ∧
    B.pre E (J.ringMap i) x ∈ U}
  have hv : Described (· ∈ V) := ((E.described ⊥).both
    (Described.all fun d : ↥L => (E.polynomial d.val).eqv (AffineRings.CPoly.const 0)).neg).both
    (hu.pull (B.pre_poly E (J.ringMap i)))
  have he (x : Schemes.Character A.ring) : x ∈ A.map ⁻¹' T ↔ E.store x ∈ V := by
    have hz := E.store_mem (show ⊥ ≤ RingHom.ker x.toRingHom from bot_le)
    refine and_congr ?_ ?_
    · change Schemes.origin (Schemes.applyAt A.enter x) ∈ W ↔ _
      simpa only [mem_ofPred_eq,hz,true_and,AffineRings.Affine.value_store,Subtype.forall,mem_compl_iff,
        not_not] using not_congr (hL x)
    change Schemes.along p ((J.chart i).map x) ∈ D.map '' _ ↔ B.pre E _ _ ∈ U
    rw [J.commutes i,B.pre_store]
    exact D.embedding.injective.mem_set_image
  have e : AffineRings.V (⊥ : Ideal A.ring) = univ := eq_univ_of_forall fun x =>
    show ⊥ ≤ RingHom.ker x.toRingHom from bot_le
  let v : Schemes.Character A.ring ≃ₜ E.locus ⊥ :=
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr e.symm)).trans (E.homeo ⊥)
  let w : ↥(A.map ⁻¹' T) ≃ₜ ↥((Subtype.val : E.locus ⊥ → E.Ambient) ⁻¹' V) := v.subtype he
  let y : ↥(A.map ⁻¹' T) ≃ₜ V := w.trans (unnest (fun _ hx => hx.1.1))
  exact FiniteType.homeo (semialgebraic hv) (y.symm.trans (A.embedding.isEmbedding.homeomorphOfSubsetRange hs))

theorem finiteAbove [CompactSpace X.left] (hu : Described (· ∈ U)) : HasFinite (above p D B U) := by
  obtain ⟨F⟩ := Geometric.windows p D
  let T := above p D B U
  let P : Fin F.count → Set T := fun i => Subtype.val ⁻¹' (Schemes.origin ⁻¹' (F.chart i).support)
  refine finite_cover P Finset.univ (fun i _ => ?_) (fun x => ?_) (fun t _ hn => ?_)
  · change IsOpen (Subtype.val ⁻¹' (Schemes.origin ⁻¹' (F.chart i).support))
    rw [← (F.chart i).image]
    exact (F.chart i).embedding.isOpen_range.preimage continuous_subtype_val
  · obtain ⟨i,hi⟩ := F.covers x.val (image_subset_range _ _ x.2)
    exact ⟨i,Finset.mem_univ _,(F.chart i).image.subset hi⟩
  · obtain ⟨i,hi⟩ := hn
    let W := ⋂ j ∈ t, (F.chart j).support
    have ho : IsOpen W := isOpen_biInter_finset fun j _ => (F.chart j).support_open
    let R := Schemes.origin ⁻¹' W ∩ T
    have he : (⋂ j ∈ t, P j) = Subtype.val ⁻¹' R := by
      ext x
      simp only [P,W,R,mem_iInter,mem_preimage,mem_inter_iff,x.2,and_true]
    rw [he]
    exact (finiteWindow p D B U hu F i ho (iInter₂_subset i hi)).homeo (unnest inter_subset_right).symm

end SharpPeriods.RelativeBetti.Rational
