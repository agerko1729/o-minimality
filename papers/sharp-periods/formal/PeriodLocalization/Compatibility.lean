module

public import PeriodLocalization.Completed
public import PeriodKoszul.Formal

@[expose] public section

/-! # The comparison along a specified localization morphism -/

noncomputable section
set_option autoImplicit false
open Function Set SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Localization

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (S : Submonoid A) (I : Ideal A) (J : Ideal B)

abbrev action : Algebra A B := f.toRingHom.toAlgebra

theorem tower :
    letI := action f
    IsScalarTower K A B := by
  let := action f
  exact IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm

def Localizes : Prop :=
  letI := action f
  IsLocalization S B

def Sections : Prop := Localizes f S ∧ I.map f = J

namespace Sections

variable {f S I J} (h : Sections f S I J) (n : ℕ)

def finite : LocalizedModule S (Omega K A n) ≃+ Omega K B n := by
  letI := action f
  have := tower f
  have : IsLocalization S B := h.1
  exact (Localization.finite K B S n).toAddEquiv

include h in
theorem finite_base (x : Omega K A n) : h.finite n (place K S n x) = pull f n x := by
  let := action f
  have := tower f
  have : IsLocalization S B := h.1
  exact finite_place K B S n x

def complete : AdicCompletion I (LocalizedModule S (Omega K A n)) ≃+ Completed K J n := by
  letI := action f
  have := tower f
  have : IsLocalization S B := h.1
  exact (show ideal B I = J from h.2) ▸ Localization.complete K B S I n

theorem reads {r : ℕ} {x : AdicCompletion I (LocalizedModule S (Omega K A n))} {v : LocalizedModule S (Omega K A n)}
    (hx : Adic.Lifts I r x v) : Adic.Lifts J r (h.complete n x) (h.finite n v) := by
  let := action f
  have := tower f
  have : IsLocalization S B := h.1
  have he : ideal B I = J := h.2
  subst J
  exact complete_lift K B S I n hx

variable {C : Type} [CommRing C] [Algebra K C] {g : A →ₐ[K] C} {T : Submonoid A} {L : Ideal C}
    (p : Sections g T I L) (u : B →ₐ[K] C) (he : u.comp f = g)
    (v : LocalizedModule S (Omega K A n) →ₗ[A] LocalizedModule T (Omega K A n))
    (hv : ∀ z, v (place K S n z) = place K T n z)

include he hv in
theorem pulls (x : LocalizedModule S (Omega K A n)) : pull u n (h.finite n x) = p.finite n (v x) := by
  let := action f
  let := action g
  have := tower f
  have := tower g
  have : IsLocalization S B := h.1
  have : IsLocalization T C := p.1
  exact finite_pull S n u he T v hv x

end Sections
end SharpPeriods.Localization


end

/-! # Restriction of completed sections between principal opens -/

noncomputable section
set_option autoImplicit false
open Function Set SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Localization

variable {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (I : Ideal A) (v : M →ₗ[A] N)

theorem map_reads {r : ℕ} {x : AdicCompletion I M} {z : M} (hx : Adic.Lifts I r x z) :
    Adic.Lifts I r (AdicCompletion.map I v x) (v z) := by
  change (Adic.power I N r).mkQ (v z) = (AdicCompletion.map I v x).val r
  rw [AdicCompletion.map_val_apply,show x.val r = (Adic.power I M r).mkQ z from hx.symm]
  rfl

namespace Sections

variable {K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    {f : A →ₐ[K] B} {g : A →ₐ[K] C} {S T : Submonoid A} {I} {J : Ideal B} {L : Ideal C}
    (h : Sections f S I J) (p : Sections g T I L) (n : ℕ) (u : B →ₐ[K] C) (hu : J ≤ L.comap u)
    (he : u.comp f = g) (v : LocalizedModule S (Omega K A n) →ₗ[A] LocalizedModule T (Omega K A n))
    (hv : ∀ z, v (place K S n z) = place K T n z)

include he hv in
theorem transfers (x : AdicCompletion I (LocalizedModule S (Omega K A n))) :
    transfer u hu n (h.complete n x) = p.complete n (AdicCompletion.map I v x) := by
  refine Adic.ext fun r => ?_
  obtain ⟨z,hz⟩ := Adic.exists_lift I r x
  refine ⟨_,pull_lift u hu (h.reads n hz),?_⟩
  rw [h.pulls n p u he v hv]
  exact p.reads n (map_reads I v hz)

variable {r s : A} (a : Sections f (Submonoid.powers r) I J) (b : Sections g (Submonoid.powers s) I L)

include he in
theorem restrict (hs : r ∣ s) (x : AdicCompletion I (Koszul.Away.Loc r (Omega K A n))) :
    transfer u hu n (a.complete n x) = b.complete n (AdicCompletion.map I (Koszul.Away.restrict _ hs) x) :=
  transfers a b n u hu he _ (Koszul.Away.restrict_unit (M:=Omega K A n) hs) x

end Sections

end SharpPeriods.Localization
