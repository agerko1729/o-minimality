module

public import PeriodSpecializationOperators.Uniform
public import PeriodGeometry.AlgebraicDerivative

@[expose] public section

/-!
# Eventual saturation of finitely generated subrings at rational primes
-/

namespace SharpPeriods.IntegralModels

open Set Function Filter Arithmetic

set_option autoImplicit false

noncomputable section

open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem ideal_pure [IsNoetherian R M] (S : Submodule R M) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ v, p • v ∈ S → v ∈ S := by
  have h : SpecializationOperators.Noetherian ∅ (⊤ : Submodule R M) := by
    refine SpecializationOperators.noetherian (fun F hf _ _ => ?_)
    obtain ⟨k,hk⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R M) ⟨F,hf⟩
    exact ⟨k,(hk (k+1) (Nat.le_succ k)).ge⟩
  have he (V : Submodule R M) : SpecializationOperators.Stable ∅ V := fun _ h => h.elim
  filter_upwards [h.prime_free (he _) (he S)] with p hp hpr v hv
  exact hp hpr v Submodule.mem_top hv

open Polynomial

def weight (r : R) (d : ℕ) := C r * X ^ d

theorem next (r : R) (k : ℕ) : weight r (k+1) = weight r k * X := by rw [weight,pow_succ,← mul_assoc,weight]

def rees (s t : Set R) := Subring.closure (insert X (C '' s ∪ (fun x => weight x 1) '' t))

variable (s t : Set R)

theorem variable_mem : X ∈ rees s t := Subring.subset_closure (mem_insert _ _)

theorem ground {r : R} (h : r ∈ Subring.closure s) : C r ∈ rees s t :=
  (show Subring.closure s ≤ (rees s t).comap C from Subring.closure_le.mpr
    fun x hx => Subring.subset_closure (.inr (.inl ⟨x,hx,rfl⟩))) h

theorem constant {r : R} (h : C r ∈ rees s t) : r ∈ Subring.closure s := by
  have he : rees s t ≤ (Subring.closure s).comap (evalRingHom 0) := by
    apply Subring.closure_le.mpr
    rintro _ (rfl | ⟨a,ha,rfl⟩ | ⟨a,_,rfl⟩)
    · simp
    · simpa using Subring.subset_closure ha
    · simp [weight]
  simpa using he h

theorem lift {r : R} (h : r ∈ Subring.closure t) : ∃ k, weight r k ∈ rees s t := by
  let S := rees s t
  have move (r : R) (k j : ℕ) (hk : weight r k ∈ S) : weight r (k+j) ∈ S := by
    rw [weight,pow_add,← mul_assoc]
    exact S.mul_mem hk (S.pow_mem (variable_mem s t) _)
  induction h using Subring.closure_induction with
  | mem r hr => exact ⟨1,Subring.subset_closure (.inr (.inr ⟨r,hr,rfl⟩))⟩
  | zero => exact ⟨0,by simp [weight]⟩
  | one => exact ⟨0,by simp [weight]⟩
  | neg _ _ hh => obtain ⟨k,hk⟩ := hh; exact ⟨k,by simpa [weight] using S.neg_mem hk⟩
  | add x y _ _ hx hy =>
    obtain ⟨k,hk⟩ := hx
    obtain ⟨l,hl⟩ := hy
    exact ⟨k+l,by simpa only [weight,map_add,add_mul,Nat.add_comm l k] using S.add_mem (move _ k l hk) (move _ l k hl)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k,hk⟩ := hx
    obtain ⟨l,hl⟩ := hy
    refine ⟨k+l,?_⟩
    rw [weight,map_mul,pow_add,mul_mul_mul_comm]
    exact S.mul_mem hk hl

theorem dehomogenize (S : Subring (Polynomial R)) [IsNoetherianRing S] (hx : X ∈ S) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ r : R, C ((p:R)*r) ∈ S → ∀ k, weight r k ∈ S → C r ∈ S := by
  let x : S := ⟨X,hx⟩
  filter_upwards [ideal_pure (Ideal.span {x})] with p hp hpr r hu k hk
  induction k with
  | zero => simpa [weight] using hk
  | succ k ih =>
    let y : S := ⟨weight r (k+1),hk⟩
    let a : S := ⟨weight ((p:R)*r) k,S.mul_mem hu (S.pow_mem hx k)⟩
    have ht : p • y ∈ Ideal.span {x} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨a,Subtype.ext ?_⟩
      change S.subtype (p • y) = S.subtype (x*a)
      rw [map_nsmul,map_mul]
      change p • weight r (k+1) = X * weight ((p:R)*r) k
      rw [nsmul_eq_mul,weight,weight,map_mul,map_natCast,pow_succ]
      ac_rfl
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (hp hpr y ht)
    have he : weight r (k+1) = X * z.val := congrArg Subtype.val hz
    rw [next,mul_comm X] at he
    exact ih ((Polynomial.isRegular_X.right he).symm ▸ z.property)

theorem generated (hs : s.Finite) (ht : t.Finite) : Generated (rees s t) := by
  unfold rees
  apply Generated.of_finite
  exact ((hs.image C).union (ht.image (fun x => weight x 1))).insert X

theorem pure_closure (hs : s.Finite) (ht : t.Finite) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ r ∈ Subring.closure t, (p:R)*r ∈ Subring.closure s → r ∈ Subring.closure s := by
  have : IsNoetherianRing (rees s t) := (generated s t hs ht).noetherian
  have h := dehomogenize (rees s t) (variable_mem s t)
  refine h.mono (fun p hp hpr r hr hu => ?_)
  obtain ⟨k,hk⟩ := lift s t hr
  exact constant s t (hp hpr r (ground s t hu) k hk)

theorem saturation {A B : Subring R} (hA : Generated A) (hB : Generated B) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ r ∈ B, (p:R)*r ∈ A → r ∈ A := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  rw [← ha,← hb]
  exact pure_closure (R := R) (a : Set R) (b : Set R) a.finite_toSet b.finite_toSet

end
end SharpPeriods.IntegralModels
