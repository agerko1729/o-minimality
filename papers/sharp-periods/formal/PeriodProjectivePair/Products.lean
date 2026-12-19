module

public import PeriodSmoothProjective.Cover

@[expose] public section

/-!
# Simultaneous standard smoothness for a finite diagram of quotients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Pair

open scoped BigOperators

open MvPolynomial Koszul Algebra

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

def Good (K : Type) [Field K] [Algebra K A] (x : A) := IsStandardSmooth K (Localization.Away x)

theorem Good.zero : Good K (0:A) := by
  let T := Localization.Away (0:A)
  have h : IsUnit (0:T) := by
    rw [← map_zero (algebraMap A T)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp h
  have : Subsingleton T := subsingleton_of_zero_eq_one (by simpa only [zero_mul] using hv)
  exact (inferInstance : IsStandardSmooth K T)

theorem Good.product {a : A} (h : Good K a) (b : A) : Good K (a*b) := by
  let S := Localization.Away a
  let c := algebraMap A S b
  let T := Localization.Away c
  have : IsStandardSmooth K S := h
  have : IsStandardSmooth S T := IsStandardSmooth.localization_away c
  have : IsStandardSmooth K T := IsStandardSmooth.trans K S T
  have : IsLocalization.Away (a*b) T := IsLocalization.Away.mul' S T a b
  exact IsStandardSmooth.of_algEquiv ((IsLocalization.algEquiv (Submonoid.powers (a*b)) T
    (Localization.Away (a*b))).restrictScalars K)

theorem good_preimage (f : A →ₐ[K] B) (hf : Function.Surjective f) [Algebra.Smooth K B] :
    Ideal.span {x | Good K (f x)} = ⊤ := by
  let I := Ideal.span {x | Good K (f x)}
  have hk : RingHom.ker f.toRingHom ≤ I := by
    intro x hx
    apply Ideal.subset_span
    change Good K (f x)
    rw [show f x = 0 from hx]
    exact Good.zero
  obtain ⟨s,hs,hu⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth K B
  have hm : I.map f.toRingHom = ⊤ := by
    apply top_unique
    rw [← hs,Ideal.span_le]
    intro b hb
    obtain ⟨a,rfl⟩ := hf b
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (hu _ hb))
  have he := Ideal.comap_map_of_surjective f.toRingHom hf I
  rw [← RingHom.ker_eq_comap_bot,sup_eq_left.mpr hk,hm,Ideal.comap_top] at he
  exact he.symm

omit [Algebra K A] in
theorem joint {U V W : Set A} (hU : Ideal.span U = ⊤) (hV : Ideal.span V = ⊤)
    (hm : ∀ u ∈ U, ∀ v ∈ V, u*v ∈ W) : Ideal.span W = ⊤ := by
  have hh : Ideal.span U * Ideal.span V ≤ Ideal.span W := by
    rw [Ideal.span_mul_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact hm a ha b hb
  rw [hU,hV,Ideal.top_mul] at hh
  exact top_unique hh

variable {J : Type} [Fintype J] {T : J → Type} [∀ j, CommRing (T j)] [∀ j, Algebra K (T j)]
  (f : ∀ j, A →ₐ[K] T j)

theorem common_opens (hf : ∀ j, Function.Surjective (f j)) (hs : ∀ j, Algebra.Smooth K (T j)) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ x ∈ s, ∀ j, Good K (f j x) := by
  classical
  let U (t : Finset J) := {x : A | ∀ j ∈ t, Good K (f j x)}
  have hu (t : Finset J) : Ideal.span (U t) = ⊤ := by
    induction t using Finset.induction_on with
    | empty => simp [U]
    | insert j t _ ih =>
      have := hs j
      apply joint (good_preimage (f j) (hf j)) ih
      intro a ha b hb k hk
      rw [map_mul]
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact Good.product ha _
      · rw [mul_comm]; exact (hb _ h).product _
  obtain ⟨s,hm,ht⟩ := (Ideal.span_eq_top_iff_finite _).mp (hu Finset.univ)
  exact ⟨s,ht,fun x hx j => hm hx j (Finset.mem_univ _)⟩

end SharpPeriods.SmoothProj.Pair
