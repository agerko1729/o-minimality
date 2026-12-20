module

public import PeriodMixedFlags.Grade

@[expose] public section

/-!
# Change of Hodge dimensions across one weight step
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes)
open MixedStrictness (level level_le)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {n : Fin l → ℕ}
  (W : Fin (l+1) → Flag P) (G : ℤ → Flag P) (a : Fin l → ℤ)

open Module
theorem preimage_rank {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (L N : Submodule ℂ E) (h : L ≤ N) (A : Submodule ℂ (E ⧸ L))
    (e : A.comap L.mkQ = N) : finrank ℂ A + finrank ℂ L = finrank ℂ N := by
  have r := (L.mkQ.domRestrict N).finrank_range_add_finrank_ker
  have eq : N.map L.mkQ = A := by
    rw [← e,Submodule.map_comap_eq_of_surjective L.mkQ_surjective]
  rw [LinearMap.range_domRestrict,eq,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at r
  exact r

variable {W G a} (T : (betti W G a).Polarization n)
  (hw : ∀ i : Fin l,W i.castSucc ≤ W i.succ) (hg : Antitone G)
  (x : Schemes.Point S) (i : Fin l) (p : ℤ)
include T hw hg

theorem growth :
    rank (W i.succ ⊓ G p) x = rank (W i.castSucc ⊓ G p) x +
      finrank ℂ ((T.H x i).pure.tail (level (n i) (a i) p)) := by
  have := finite P x
  let E := (betti W G a).high x i
  let L := (betti W G a).low x i
  let N := (preimage W G i p x).comap E.subtype
  let A := (T.H x i).pure.tail (level (n i) (a i) p)
  have h : L ≤ N := Submodule.comap_mono le_sup_left
  have k : preimage W G i p x ≤ E := sup_le (hw i x) inf_le_left
  have e : A.comap L.mkQ = N := by
    ext v
    exact (quotient_step T hg x i p v).symm
  have r := preimage_rank L N h A e
  have s : finrank ℂ L = rank (W i.castSucc) x := (Submodule.comapSubtypeEquivOfLe (hw i x)).finrank_eq
  have t : finrank ℂ N = rank (preimage W G i p) x := (Submodule.comapSubtypeEquivOfLe k).finrank_eq
  rw [s,t] at r
  have u := formula (W i.castSucc) (W i.succ ⊓ G p) x
  rw [← inf_assoc,inf_eq_left.mpr (hw i)] at u
  change rank (preimage W G i p) x + _ = _ at u
  change _ = _ + finrank ℂ A
  change finrank ℂ A + rank (W i.castSucc) x = rank (preimage W G i p) x at r
  clear s t
  omega

theorem balance (q : ℤ) (h : level (n i) (a i) p + level (n i) (a i) q = n i+1) :
    rank (W i.succ ⊓ G p) x + rank (W i.succ ⊓ G q) x + rank (W i.castSucc) x =
      rank (W i.castSucc ⊓ G p) x + rank (W i.castSucc ⊓ G q) x + rank (W i.succ) x := by
  have := finite P x
  have u := growth T hw hg x i p
  have v := growth T hw hg x i q
  have c := complementary (T.H x i) _ _ h
  have s : finrank ℂ ((betti W G a).low x i) = rank (W i.castSucc) x :=
    (Submodule.comapSubtypeEquivOfLe (hw i x)).finrank_eq
  have d := ((betti W G a).low x i).finrank_quotient_add_finrank
  rw [s] at d
  change finrank ℂ ((betti W G a).grade x i) + _ = rank (W i.succ) x at d
  omega

end SharpPeriods.MixedFlags
