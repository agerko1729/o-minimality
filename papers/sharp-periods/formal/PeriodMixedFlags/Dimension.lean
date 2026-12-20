module

public import PeriodMixedStrictness

@[expose] public section

/-!
# Dimensions of complementary pure Hodge steps
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open Hodge.Decomposition Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  (H : HodgeStructure V n) (L : Submodule ℂ V)

theorem conjugate_le : finrank ℂ L ≤ finrank ℂ (L.comap H.conjugate) := by
  let b := finBasis ℂ L
  let v (i : Fin (finrank ℂ L)) : L.comap H.conjugate :=
    ⟨H.conjugate (b i).val,by change H.conjugate (H.conjugate _) ∈ L; rw [H.invol]; exact (b i).property⟩
  have hi : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a e i
    have he := congrArg (fun u : L.comap H.conjugate => H.conjugate u.val) e
    have hz : ∑ i,star (a i) • b i = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero,map_sum,
        map_smulₛₗ,starRingEnd_apply,v,H.invol _,map_zero] using he
    exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hz i)
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

theorem conjugate_rank : finrank ℂ (L.comap H.conjugate) = finrank ℂ L := by
  have h : (L.comap H.conjugate).comap H.conjugate = L := by
    ext v
    change H.conjugate (H.conjugate v) ∈ L ↔ v ∈ L
    rw [H.invol]
  exact le_antisymm ((conjugate_le H _).trans_eq (congrArg (fun M : Submodule ℂ V => finrank ℂ M) h))
    (conjugate_le H L)

theorem complementary (j k : ℕ) (e : j+k = n+1) :
    finrank ℂ (H.pure.tail j) + finrank ℂ (H.pure.tail k) = finrank ℂ V := by
  rw [← conjugate_rank H (H.pure.tail k)]
  exact Submodule.finrank_add_eq_of_isCompl (MixedStrictness.opposed H j k e)

end SharpPeriods.MixedFlags
