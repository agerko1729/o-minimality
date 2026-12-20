module

public import PeriodSchmidPrimitive.Positive

@[expose] public section

/-!
# Primitive classes of the relative grade without a choice of lift
-/

noncomputable section

namespace SharpPeriods.SchmidPrimitive

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open SchmidOrbit (Keeps Lowers Orbit space)
variable {n : ℕ} {P : Pieces r n} {D Q Z : Mat r}

open SchmidScale (weight initial head part graded lift dualForm drops Flag)
variable {d : Fin r → ℤ} {X Y : Flag r} {k : ℕ} {p : ℤ} {x y : Vec r}


def Representatives (d : Fin r → ℤ) (Z : Mat r) (X Y : Flag r) (k : ℕ) (p : ℤ) :=
  weight d (k:ℤ) ⊓ (weight d (-(k:ℤ)-3)).comap (Z^(k+1)).mulVecLin ⊓
    ((X p ⊔ weight d ((k:ℤ)-1)) ⊓ (Y (p-k+1) ⊔ weight d ((k:ℤ)-1)))

theorem movement (w : drops d Z) {i : ℤ} (m : x∈weight d i) (j : ℕ) :
    Z^j *ᵥ x∈weight d (i-2*j) ∧
    (initial d Z)^j *ᵥ (head d i *ᵥ x)=head d (i-2*j) *ᵥ (Z^j *ᵥ x) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ' Z,pow_succ' (initial d Z),← mulVec_mulVec,← mulVec_mulVec,ih.2,
      show i-2*(↑(j+1):ℤ)=i-2*j-2 by omega]
    exact ⟨SchmidScale.moves d Z w ih.1,SchmidScale.action d Z w ih.1⟩

theorem leading {i : ℤ} (m : x∈weight d i) {W : Submodule ℂ (Vec r)}
    (z : x∈W⊔weight d (i-1)) : head d i *ᵥ x∈graded d W := by
  obtain ⟨v,hv,u,hu,rfl⟩ := Submodule.mem_sup.mp z
  have e := SchmidScale.increasing d (show i-1≤ i by omega) hu
  have t := (weight d i).sub_mem m e
  rw [add_sub_cancel_right] at t
  rw [mulVec_add,(SchmidScale.lower d i u e).mpr hu,add_zero]
  exact le_iSup (part d W) i ⟨v,⟨hv,t⟩,rfl⟩

variable (w : drops d Z) (h : SchmidScale.Limit d Z Q P X Y)
include h w
theorem locus_mem (t : x∈Representatives d Z X Y k p) :
    head d k *ᵥ x∈locus P (SchmidScale.degree d) (initial d Z) k p := by
  refine ⟨⟨SchmidScale.homogeneous _ _ _,?_⟩,?_,?_⟩
  · change (initial d Z)^(k+1) *ᵥ (head d k *ᵥ x)=0
    have u := movement w t.1.1 (k+1)
    rw [show (k:ℤ)-2*↑(k+1)= -(k:ℤ)-2 by omega] at u
    rw [u.2,(SchmidScale.lower d _ _ u.1).mpr]
    rw [show -(k:ℤ)-2-1= -(k:ℤ)-3 by omega]
    exact t.1.2
  · change exp (initial d Z) *ᵥ (head d k *ᵥ x) ∈ P.top p
    rw [← h.top]
    exact ⟨_,leading t.1.1 t.2.1,rfl⟩
  change exp (-initial d Z) *ᵥ (head d k *ᵥ x) ∈ P.bottom (p-k+1)
  rw [← h.bottom]
  exact ⟨_,leading t.1.1 t.2.2,rfl⟩


end SharpPeriods.SchmidPrimitive
