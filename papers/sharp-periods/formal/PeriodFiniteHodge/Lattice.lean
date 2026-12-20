module

public import PeriodFiniteHodge.Form

@[expose] public section

/-!
# Constructing a positive integral form from a full lattice
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open Hodge RationalHodge
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {L : Set V} {M : Set T}

def pull (B : Bil T) (f : V →ₗ[ℂ] T) : Bil V := LinearMap.BilinForm.comp B f f

theorem pull_eq (B : Bil T) (f : V →ₗ[ℂ] T) (a b : V) : pull B f a b = B (f a) (f b) := rfl

theorem pull_positive (f : V ≃ₗ[ℂ] T) (h : Full L) {g : Full M} (m : MapsTo f L M)
    {B : Bil T} (b : Positive g B) : Positive h (pull B f) where
  symmetric a c := b.symmetric _ _
  positive a ha := by
    change 0 < B (f.toLinearMap a) (f.toLinearMap (conjugate h a))
    rw [← natural h g f.toLinearMap (fun _ hx => integral M (m hx))]
    exact b.positive _ (fun he => ha (f.injective (he.trans (map_zero _).symm)))
  integral a ha c hc := b.integral _ (m ha) _ (m hc)

theorem standard (n : ℕ) : ∃ h : Full (range (intVector (r := n))), Positive h (dotProductBilin ℂ ℂ) := by
  have h : Full (range (intVector (r := n))) := ⟨n,LinearEquiv.refl ℂ _,rfl⟩
  have e : conjugate h = bar n := by
    symm
    exact (real_structure h).choose_spec.2 _ (by rintro _ ⟨u,rfl⟩; exact fixed u)
  refine ⟨h,fun a b => dotProduct_comm a b,fun a ha => ?_,?_⟩
  · rw [e]
    change 0 < a ⬝ᵥ star a
    rw [dotProduct_comm]
    exact Matrix.dotProduct_star_self_pos_iff.mpr ha
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  use a ⬝ᵥ b
  change ((a ⬝ᵥ b : ℤ) : ℂ) = intVector a ⬝ᵥ intVector b
  simp only [dotProduct,intVector,Int.cast_sum,Int.cast_mul]

theorem exists_form (h : Full L) : ∃ B : Bil V, Positive h B := by
  obtain ⟨n,E,hE⟩ := h
  obtain ⟨g,hg⟩ := standard n
  refine ⟨_,pull_positive E.symm _ ?_ hg⟩
  rw [hE]
  rintro _ ⟨a,rfl⟩
  exact ⟨a,(E.symm_apply_apply _).symm⟩

theorem sum_positive (h : Full L) {α : Type} {u : Finset α} (e : u.Nonempty)
    (B : α → Bil V) (m : ∀ a ∈ u, Positive h (B a)) : Positive h (∑ a ∈ u, B a) where
  symmetric x y := by
    simp only [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (m i hi).symmetric _ _
  positive x hx := by
    simp only [LinearMap.sum_apply]
    exact Finset.sum_pos (fun i hi => (m i hi).positive x hx) e
  integral x hx y hy := by
    simp only [LinearMap.sum_apply]
    exact ZC.sum_mem (fun i hi => (m i hi).integral x hx y hy)

end SharpPeriods.FiniteHodge
