module

public import PeriodSmoothCover.Points

@[expose] public section

/-!
# Extracting finitely many smooth principal opens annihilating a given ideal
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ E]

omit [Algebra ℂ A] in
theorem generators [IsNoetherianRing A] (I : Ideal A) :
    ∃ s : Finset A, 0 ∉ s ∧ Ideal.span (s : Set A) = I := by
  obtain ⟨t,h⟩ := I.fg_of_isNoetherianRing
  refine ⟨t.erase 0,by simp,?_⟩
  rw [← h]
  apply le_antisymm (Ideal.span_mono (Finset.erase_subset ..))
  apply Ideal.span_le.mpr
  intro a ha
  by_cases e : a = 0
  · subst a; exact Ideal.zero_mem _
  · exact Ideal.subset_span (Finset.mem_erase.mpr ⟨e,ha⟩)

def annihilator (s : Finset A) (f : A →ₐ[ℂ] B) : Ideal B where
  carrier := {b | ∀ a ∈ s, b*f a = 0}
  zero_mem' _ _ := zero_mul _
  add_mem' h k a ha := by rw [add_mul,h a ha,k a ha,add_zero]
  smul_mem' b _ h a ha := by rw [smul_eq_mul,mul_assoc,h a ha,mul_zero]

theorem nonzero_generator {s : Finset A} {f : A →ₐ[ℂ] B} (t : Finset B)
    (ht : Ideal.span (t : Set B) = annihilator s f) (p : Point B)
    (h : ∀ a ∈ s, ∃ c, p c ≠ 0 ∧ c*f a = 0) : ∃ c ∈ t, p c ≠ 0 := by
  choose u hu he using fun a : s => h a a.property
  let c := ∏ a, u a
  have hp : p c ≠ 0 := by
    rw [show p c = ∏ a, p (u a) from map_prod ..]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hu a
  have hc : c ∈ annihilator s f := by
    intro a ha
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ (⟨a,ha⟩ : s))
    change c = _ at hb
    rw [hb,mul_right_comm,he ⟨a,ha⟩,zero_mul]
  by_contra! e
  exact hp ((show annihilator s f ≤ RingHom.ker p by rw [← ht]; exact Ideal.span_le.mpr e) hc)

theorem kill {s : Finset A} {f : A →ₐ[ℂ] B} {b : B} (hb : b ∈ annihilator s f) :
    Ideal.span (s : Set A) ≤ RingHom.ker ((away b).comp f).toRingHom := by
  refine Ideal.span_le.mpr fun a ha => ?_
  change away b (f a) = 0
  apply (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b).mul_left_cancel
  change away b b * away b (f a) = _
  rw [← map_mul,hb a ha,map_zero,mul_zero]

/-- A smooth affine source and an algebraic map to the target. -/
structure Chart (A : Type) [CommRing A] [Algebra ℂ A] where
  R : Type
  [ring : CommRing R]
  [alg : Algebra ℂ R]
  [smooth : Algebra.Smooth ℂ R]
  map : A →ₐ[ℂ] R

attribute [instance] Chart.ring Chart.alg Chart.smooth

def Chart.Lifts (u : Chart A) (x : ℕ → Point A) (a : Point A) :=
  ∃ (φ : ℕ → ℕ) (y : ℕ → Point u.R) (b : Point u.R),
    StrictMono φ ∧ Tendsto y atTop (𝓝 b) ∧ b.comp u.map = a ∧ ∀ i, (y i).comp u.map = x (φ i)

theorem Chart.Lifts.subseq {u : Chart A} {x : ℕ → Point A} {a : Point A} {φ : ℕ → ℕ}
    (h : u.Lifts (x ∘ φ) a) (hf : StrictMono φ) : u.Lifts x a := by
  obtain ⟨ψ,y,b,hψ,hy,hb,e⟩ := h
  exact ⟨φ ∘ ψ,y,b,hf.comp hψ,hy,hb,e⟩

end SharpPeriods.SmoothCover
