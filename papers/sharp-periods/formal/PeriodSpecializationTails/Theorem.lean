module

public import PeriodSpecializationTails.Separation

@[expose] public section

/-!
# Arithmetic criterion in the two tails of the filtration
-/

namespace SharpPeriods.SpecializationTails

open Function SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## Extremal coefficients in Frobenius relations
-/

section vExtract

namespace Pair
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Pair R M)
  (B : Submodule R M) (p : ℕ)

/-- The leading coefficient of a sum divisible by p. -/
theorem extract {α : Type} (I : Finset α) (s : α → ℤ) (v : α → M) (i : α) (hi : i ∈ I)
    (he : ∀ j ∈ I, j ≠ i → s j < s i) (hv : ∀ j ∈ I, v j ∈ B)
    (hs : primeFree (P.V B (s i)) (⨆ j, P.V B j) p)
    (hp : ∃ y ∈ ⨆ j, P.V B j, ∑ j ∈ I, P.shift (s j) (v j) = p • y) :
    v i ∈ modp (P.low B (s i)) B p := by
  classical
  obtain ⟨y,hy,h⟩ := hp
  rw [← Finset.add_sum_erase I _ hi] at h
  have ha : ∑ j ∈ I.erase i, P.shift (s j) (v j) ∈ P.V B (s i - 1) := by
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨hu,ht⟩ := Finset.mem_erase.mp hj
    exact P.mono B (Int.le_sub_one_of_lt (he j ht hu)) (P.image B _ (hv j ht))
  have hb := P.image B (s i) (hv i hi)
  have hh : y ∈ P.V B (s i) := hs y hy (h ▸ (P.V B (s i)).add_mem hb (P.mono B (by omega) ha))
  refine (P.leading B p _ (hv i hi)).mp ?_
  rw [eq_sub_of_add_eq h]
  exact (P.gap B p _).sub_mem (multiple _ p hh) (Submodule.mem_sup_left ha)

end Pair

end vExtract

/-!
## Uniform separation of the two tails modulo primes
-/

section vIntersect

namespace Pair
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Pair R M)
  {B : Submodule R M} {t : Set (Module.End R M)} (ht : P.Free t) (hb : Stable (P.base t) B)
  (hg : Noetherian (P.base t) B)
include ht hb hg

theorem intersection : ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ i j : ℕ,
    modp (P.low B i) B p ⊓ modp (P.low B (-↑j)) B p ≤ modp (P.low B 0) B p := by
  obtain ⟨a,b,ha,he⟩ := P.bounded ht hb hg
  filter_upwards [Filter.eventually_gt_atTop (a+b)] with p hp hpr i j
  exact (inf_le_inf (modp_mono (ha i) p) (modp_mono (he j) p)).trans (P.separate (P.acts hb) hpr a b hp)

end Pair

end vIntersect

/-!
## Vanishing in the projection cokernel
-/

section vProject

namespace Pair
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Pair R M)
  (B : Submodule R M)

theorem negative : P.V B (-1) ≤ P.D.range := by
  refine iSup₂_le fun j hj => ?_
  rintro _ ⟨v,_,rfl⟩
  cases j with
  | ofNat k => change (k:ℤ) ≤ -1 at hj; omega
  | negSucc k =>
    refine ⟨(P.D^k) v,?_⟩
    change _ = (P.D^(k+1)) v
    rw [pow_succ']
    rfl

theorem project (p : ℕ) {v : M} (h : v ∈ modp (P.low B 0) B p) :
    ∃ w ∈ B, v - p • w ∈ P.D.range := by
  obtain ⟨x,hx,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
  refine ⟨w,hw,?_⟩
  change x + p • w - p • w ∈ P.D.range
  rw [add_sub_cancel_right]
  have h' : (P.X^0) x ∈ P.V B (-1) := hx.2
  rw [pow_zero,Module.End.one_apply] at h'
  exact P.negative B h'

end Pair

end vProject

/-!
## Arithmetic criterion in the two tails of the filtration
-/

section vClaim

structure Claims : Prop where
  simultaneous : ∀ (R M : Type) [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    (P : Pair R M) (t : Set (Module.End R M)) (_ : t.Finite)
    (_ : ∀ f ∈ t, ∀ g ∈ t, Compatible f g) (_ : P.Free t)
    (B : Submodule R M) (_ : Stable (P.base t) B) (_ : Generated (P.base t) B),
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → (∀ k : ℤ, primeFree (P.V B k) (⨆ j, P.V B j) p) ∧
      (∀ (i j : ℕ) (v : M), v ∈ modp (P.low B i) B p → v ∈ modp (P.low B (-↑j)) B p →
        ∃ w ∈ B, v - p • w ∈ P.D.range)

theorem verified : Claims where
  simultaneous _ _ _ _ _ _ P _ ht hc he B hb hg := by
    have hn := P.noetherian he ht hc hg
    filter_upwards [P.pure he hb hn,P.intersection he hb hn] with p h₁ h₂ hp
    exact ⟨h₁ hp,fun i j v hv hv' => P.project B p (h₂ hp i j ⟨hv,hv'⟩)⟩

end vClaim

end
end SharpPeriods.SpecializationTails
