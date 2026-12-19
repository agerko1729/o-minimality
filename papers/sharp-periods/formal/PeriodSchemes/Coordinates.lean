module

public import PeriodSchemes.Ground
public import PeriodAlgebraicPairs.Points
public import PeriodCech.Constructible

@[expose] public section

/-!
# Equations of a complex affine coordinate chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Sphere (CSpace)
open MvPolynomial

variable {R : Type} [CommRing R] [Algebra ℂ R] (E : AffineRings.Affine R)

def coords (x : Character R) : CSpace E.number := x ∘ E.gen

def values (I : Ideal R) : Set (CSpace E.number) := coords E '' AffineRings.V I

theorem eval_coords (x : Character R) (a : R) : eval (coords E x) (E.lift a) = x a := by
  have h := E.value_store a x
  simp only [AffineRings.Affine.value,AffineRings.Affine.ev,AffineRings.Affine.store,
    AffineRings.decode_encode,MvPolynomial.aeval_eq_eval] at h
  exact h

theorem coords_inj : Function.Injective (coords E) :=
  fun _ _ he => E.injective (congrArg AffineRings.encode he)

theorem coords_mem (x : Character R) (I : Ideal R) : coords E x ∈ values E I ↔ x ∈ AffineRings.V I :=
  (coords_inj E).mem_set_image

theorem coords_in (x : Character R) : coords E x ∈ values E ⊥ :=
  (coords_mem E x ⊥).mpr (show ⊥ ≤ RingHom.ker x.toRingHom from bot_le)

theorem values_iff (I : Ideal R) (z : CSpace E.number) :
    z ∈ values E I ↔ AffineRings.encode z ∈ E.locus I := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact E.store_mem hx
  intro h
  obtain ⟨x,hx,he⟩ := E.locus_iff.mp h
  refine ⟨x,hx,?_⟩
  have hh := congrArg AffineRings.decode he
  simpa only [AffineRings.Affine.store,AffineRings.decode_encode,coords] using hh

theorem values_real (I : Ideal R) : Cech.realSet (values E I) = E.locus I := by
  ext x
  change AffineRings.decode x ∈ values E I ↔ _
  rw [values_iff,AffineRings.encode_decode]

theorem values_constructible (I : Ideal R) : ∃ d, Cech.Constructible (values E I) d := by
  obtain ⟨s,hs⟩ := E.finite_equations I
  let d := s.card + s.sup totalDegree
  refine ⟨d,s,Nat.le_add_right _ _,fun _ hp => (Finset.le_sup hp).trans (Nat.le_add_left _ _),?_⟩
  intro x y h
  simp only [values_iff,hs,AffineRings.Affine.ev,AffineRings.decode_encode,MvPolynomial.aeval_eq_eval]
  exact forall_congr' (fun p => imp_congr_right (h p))
end SharpPeriods.Schemes
