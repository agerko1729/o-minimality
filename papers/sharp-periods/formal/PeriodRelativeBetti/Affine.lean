module

public import PeriodRelativeBetti.Contraction
public import PeriodSchemes.Coordinates
public import PeriodTriangulation.Hardt

@[expose] public section

/-!
# Local contractibility of singular complex schemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open SharpLN.LN AlgebraicGeometry CategoryTheory Set Filter Cycles.Transport Cycles.Transport.Flags
open scoped Topology Classical AffineRings Schemes
open Triangulating (Frame Low)
open Cycles.Size (Fits)
open Stokes.Description (Described)

theorem faces_model {m : ℕ} {A Z : Set (RealSpace m)} (ha : Described (· ∈ A)) (hz : Described (· ∈ Z)) :
    ∃ (v : ℕ) (D E : Set (Face (Fin v))) (e : ↥(unionFaces D) ≃ₜ ↥A),
      (∀ x, x.val ∈ unionFaces E ↔ (e x).val ∈ Z) ∧ unionFaces E ⊆ unionFaces D := by
  let B := Bundle.mk (fun _ : RealSpace 0 => A) (fun _ => Z)
  let F : Frame (RealSpace m) m := ⟨ContinuousMap.id _,Topology.IsEmbedding.id⟩
  let N := m + ha.choose + hz.choose
  have low (U : Set (RealSpace m)) (h : Described (· ∈ U)) (hh : h.choose ≤ N) :
      Low N 0 (· ∈ F.incidence (fun _ : RealSpace 0 => U)) := by
    change Low N 0 (fun z => Boxes.suffix z ∈ id '' U)
    rw [image_id]
    exact (Low.of_signs h.choose_spec (Fits.start hh)).copy (Volumes.Copy.right 0 m)
  obtain ⟨_,_,hg⟩ := Triangulating.hardt (B := B) (P := fun _ : Fin 0 => B.locus)
    (Fits.start (show 0+m ≤ N by unfold N; omega)) (Fits.start (by simp))
    (low A ha (by unfold N; omega)) (low Z hz (by unfold N; omega)) (fun i => Fin.elim0 i)
  obtain ⟨L⟩ := hg {0} (singleton_nonempty _) (by rintro _ rfl _ rfl; exact fun _ _ => Iff.rfl)
  let Q := L.product
  refine ⟨_,Q.parts B.locus,Q.relative,Q.fiber Q.point,Q.preserves L.relative Q.point,?_⟩
  rw [Triangulating.Trivialization.relative,Triangulating.faces_inter]
  exact inter_subset_left

theorem contracts_semialgebraic {m : ℕ} {A : Set (RealSpace m)} (ha : Described (· ∈ A)) : Contracts A := by
  obtain ⟨_,D,_,e,_⟩ := faces_model ha ha
  exact (contracts_faces D).homeo e

theorem contracts_affine (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] :
    Contracts (Schemes.Character R) := by
  let E := AffineRings.affine R
  have h := (contracts_semialgebraic (E.described ⊥)).homeo (E.homeo ⊥).symm
  have he : AffineRings.V (⊥ : Ideal R) = univ := eq_univ_of_forall fun x =>
    show ⊥ ≤ RingHom.ker x.toRingHom from bot_le
  rw [he] at h
  exact h.homeo (Homeomorph.Set.univ _)

/-- Analytic complex points, including those on singular, nonreduced
or nonseparated schemes locally of finite type. -/
theorem contracts_scheme (S : Schemes.Space) [LocallyOfFiniteType S.hom] : Contracts (Schemes.Point S) := by
  intro x
  let C := Schemes.Chart.above (Schemes.origin x)
  have hx : x ∈ range C.map := C.image.symm ▸ Schemes.Chart.above_mem _
  obtain ⟨y,hy⟩ := hx
  exact hy ▸ (contracts_affine C.ring y).map C.embedding

end SharpPeriods.RelativeBetti
