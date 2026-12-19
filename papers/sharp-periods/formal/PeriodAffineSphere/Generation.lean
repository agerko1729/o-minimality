module

public import PeriodAffineSphere.Variables

@[expose] public section

/-!
# Affine generators after localization and finite extension
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Sphere Sphere.Equations MvPolynomial

theorem spans_quotient {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ S] {ι κ : Type}
    (e : κ → MvPolynomial ι R) (A : Subalgebra ℂ S) (f : Equations.Quot e →+* S)
    (hc : ∀ c, f (algebraMap R (Equations.Quot e) c) ∈ A)
    (hg : ∀ i, f (generator e i) ∈ A) (b : Equations.Quot e) : f b ∈ A := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  induction p using MvPolynomial.induction_on with
  | C c => exact hc c
  | add _ _ h h' => simpa only [map_add] using A.add_mem h h'
  | mul_X _ i h => rw [map_mul,map_mul]; exact A.mul_mem h (hg i)

variable {a n q : ℕ} (P : System a n q) (A : Subalgebra ℂ P.CoverRing)
  (h : ∀ i, coordinates P i ∈ A)

include h in
theorem base_mem (b : SphereRing a n) : algebraMap (SphereRing a n) P.CoverRing b ∈ A := by
  apply spans_quotient (sphereRel (K a) n) _ _ _ (fun i => h (.inl (.inr i)))
  intro c
  rw [← IsScalarTower.algebraMap_apply (K a) (SphereRing a n) P.CoverRing]
  induction c using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply ℂ (K a) P.CoverRing]
    exact A.algebraMap_mem _
  | add _ _ u v => rw [map_add]; exact A.add_mem u v
  | mul_X _ i u => rw [map_mul]; exact A.mul_mem u (h (.inl (.inl i)))

def productInverse := ∏ j, P.zGen j ^ 2

theorem inverse_mul : productInverse P * algebraMap (SphereRing a n) P.CoverRing P.productDen = 1 := by
  change (∏ j, P.zGen j ^ 2) * algebraMap (SphereRing a n) P.CoverRing (∏ j, P.baseDen j) = 1
  rw [map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => cover P j)

include h in
theorem open_mem (b : P.OpenRing) : algebraMap P.OpenRing P.CoverRing b ∈ A := by
  obtain ⟨k,u,he⟩ := IsLocalization.Away.surj P.productDen b
  have hh := congrArg (algebraMap P.OpenRing P.CoverRing) he
  simp only [map_mul,map_pow,← IsScalarTower.algebraMap_apply (SphereRing a n) P.OpenRing P.CoverRing] at hh
  have hu : algebraMap P.OpenRing P.CoverRing b =
      algebraMap (SphereRing a n) P.CoverRing u * productInverse P ^ k := by
    rw [← hh,mul_assoc,← mul_pow,mul_comm _ (productInverse P),inverse_mul,one_pow,mul_one]
  rw [hu]
  exact A.mul_mem (base_mem P A h _) (A.pow_mem (A.prod_mem (fun j _ => A.pow_mem (h (.inr j)) _)) _)

include h in
theorem all_mem (b : P.CoverRing) : b ∈ A :=
  spans_quotient (diagonal P.den) A (RingHom.id _) (open_mem P A h) (fun i => h (.inr i)) b
end SharpPeriods.AlgSphere
