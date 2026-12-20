module

public import PeriodHodgeCoordinates.Parameters

@[expose] public section

/-!
# Clearing a denominator locally by Krull intersection
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}

theorem divisible {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (I J : Ideal S)
    (hi : I ≠ ⊤) {a : S} (h : ∀ k : ℕ,∃ b ∈ J,a-b ∈ I^k) : a ∈ J := by
  have hh : J.mkQ a ∈ ⨅ k : ℕ,I^k • (⊤ : Submodule S (S ⧸ J)) := by
    refine Submodule.mem_iInf _ |>.mpr fun k => ?_
    obtain ⟨b,hb,he⟩ := h k
    have hv := Submodule.smul_mem_smul he (show J.mkQ 1 ∈ (⊤ : Submodule S (S ⧸ J)) from trivial)
    have he' : J.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
    rwa [← map_smul,smul_eq_mul,mul_one,map_sub,he',sub_zero] at hv
  rw [I.iInf_pow_smul_eq_bot_of_isLocalRing hi,Submodule.mem_bot] at hh
  exact (Submodule.Quotient.mk_eq_zero _).mp hh

theorem clear_local [IsNoetherianRing R] (x : Pt R) {a b : R}
    (h : ∀ k : ℕ,∃ c : R,a - b*c ∈ m x ^ k) :
    ∃ c d : R,x d ≠ 0 ∧ d*a = b*c := by
  let I := m x
  let _ : I.IsPrime := RingHom.ker_isPrime x
  let S := Localization.AtPrime I
  let e := algebraMap R S
  let J := Ideal.span {b}
  have hm : I.map e ≠ ⊤ := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal]; exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have he : e a ∈ J.map e := by
    apply divisible _ _ hm
    intro k
    obtain ⟨c,hc⟩ := h k
    refine ⟨e (b*c),Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr ⟨c,rfl⟩),?_⟩
    rw [← map_sub,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hc
  obtain ⟨d,hd,hb⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl S J a).mp he
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨c,d,hd,hc⟩

end SharpPeriods.HodgeCoordinates
