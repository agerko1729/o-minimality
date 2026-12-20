module

public import PeriodSpecializationOperators.Adjoin

@[expose] public section

/-!
# Simultaneous control of an unbounded chain of reductions
-/

namespace SharpPeriods.SpecializationOperators

open Function

set_option autoImplicit false

noncomputable section

/-!
## Removing torsion of all sufficiently large prime orders
-/

section oPrime

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (S : Submodule R M) {v : M} {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (h : k < p)

include hp hk h in
theorem cancel (ha : p • v ∈ S) (hb : k • v ∈ S) : v ∈ S := by
  obtain ⟨a,b,he⟩ := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk h)).isCoprime
  have hh := S.add_mem (S.toAddSubgroup.zsmul_mem ha a) (S.toAddSubgroup.zsmul_mem hb b)
  simpa only [← natCast_zsmul,← mul_smul,← add_smul,he,one_smul] using hh

def primeFree (B : Submodule R M) (p : ℕ) : Prop := ∀ v ∈ B, p • v ∈ S → v ∈ S

def annihilated (B : Submodule R M) (k : ℕ) : Submodule R M :=
  B ⊓ S.comap (k • (1 : Module.End R M))

variable {S} {t : Set (Module.End R M)} {B : Submodule R M}

theorem annihilated_dvd (h : k ∣ p) : annihilated S B k ≤ annihilated S B p := by
  obtain ⟨l,rfl⟩ := h
  rintro x ⟨hx,hk⟩
  refine ⟨hx,?_⟩
  change (k*l) • x ∈ S
  rw [mul_comm,mul_smul]
  exact S.toAddSubgroup.nsmul_mem hk l

theorem annihilated_stable (hb : Stable t B) (hs : Stable t S) (k : ℕ) :
    Stable t (annihilated S B k) := by
  rintro f hf x ⟨hx,hk⟩
  refine ⟨hb _ hf _ hx,?_⟩
  change k • f x ∈ S
  rw [← map_nsmul]
  exact hs _ hf _ hk

theorem Noetherian.prime_free (h : Noetherian t B) (hb : Stable t B) (hs : Stable t S) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → primeFree S B p := by
  obtain ⟨k,hk⟩ := h.stops (fun j => annihilated S B j.factorial)
    (fun _ _ h => annihilated_dvd (Nat.factorial_dvd_factorial h)) (fun _ => inf_le_left)
    (fun _ => annihilated_stable hb hs _)
  filter_upwards [Filter.eventually_gt_atTop k.factorial] with p hp hpr v hv hs'
  exact cancel S hpr (Nat.factorial_pos k) hp hs'
    (hk p (annihilated_dvd (Nat.dvd_factorial hpr.pos le_rfl) ⟨hv,hs'⟩)).2

end oPrime

/-!
## Simultaneous control of an unbounded chain of reductions
-/

section oUniform

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {t : Set (Module.End R M)} {B : Submodule R M}

theorem Noetherian.uniform (h : Noetherian t B) (hb : Stable t B) (F : ℕ → Submodule R M)
    (hm : Monotone F) (he : ∀ k, F k ≤ B) (hs : ∀ k, Stable t (F k)) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ k, primeFree (F k) B p := by
  obtain ⟨m,ht⟩ := h.stops F hm he hs
  have hv : ∀ᶠ p : ℕ in Filter.atTop, ∀ j : Fin (m+1), p.Prime → primeFree (F j.val) B p :=
    Filter.eventually_all.mpr (fun j => h.prime_free hb (hs j.val))
  refine hv.mono fun p hh hp k => ?_
  rcases le_total k m with h' | h'
  · exact hh ⟨k,Nat.lt_succ_of_le h'⟩ hp
  · rw [le_antisymm (ht k) (hm h')]
    exact hh ⟨m,Nat.lt_succ_self _⟩ hp

end oUniform

end
end SharpPeriods.SpecializationOperators
