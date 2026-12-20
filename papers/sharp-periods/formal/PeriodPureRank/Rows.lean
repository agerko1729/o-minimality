module

public import PeriodPureRank.Edge

@[expose] public section

/-! # Rank bounds and degeneration of the Hodge spectral sequence -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureRank
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration PureGraded

open PureForms
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
variable {K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G) (k n:ℕ)

abbrev component := Module.finrank ℂ (Piece (filtration S) k n)
abbrev horizontal := Module.finrank ℂ (Horizontal S k n)
def hodgeSum := ∑j∈Finset.range (k+1),horizontal S k j

theorem rows (h : ∀ n,FiniteDimensional ℂ (Horizontal S k n)) : FiniteDimensional ℂ (S.H k) := by
  have e : ∀ m : ℕ, m ≤ k+1 → FiniteDimensional ℂ (F S k ((k+1-m:ℕ):ℤ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [separated _ _ (by omega)]
      infer_instance
    | succ m ih =>
      intro e
      let t := (k+1)-(m+1)
      have ht : (↑(k+1-m):ℤ) = (t:ℤ)+1 := by unfold t;omega
      have hv := ih (by omega)
      rw [ht] at hv
      have := h t
      have := (pageIso S k t).symm.finiteDimensional
      have := finite (filtration S) k t
      have : FiniteDimensional ℂ ((filtration S).on k ((t:ℤ)+1)) := hv
      exact LinearEquiv.finiteDimensional (V := ↥((filtration S).on k ((t:ℤ)+1)) × Piece (filtration S) k t)
        (Classical.choice (split (filtration S) k t))
  have v := e (k+1) le_rfl
  rw [Nat.sub_self,exhaustive _ _ (by omega)] at v
  exact LinearEquiv.finiteDimensional (V := ↥(⊤ : Submodule ℂ (S.H k))) Submodule.topEquiv

theorem upper [FiniteDimensional ℂ (Horizontal S k n)] : component S k n ≤ horizontal S k n := by
  have := (pageIso S k n).symm.finiteDimensional
  exact (bound (filtration S) k n).trans_eq (pageIso S k n).finrank_eq

theorem full_component [FiniteDimensional ℂ (Horizontal S k n)] (e:horizontal S k n ≤ component S k n) :
    LiftAt (filtration S) k n := by
  have := (pageIso S k n).symm.finiteDimensional
  exact enough _ _ _ ((pageIso S k n).finrank_eq.trans_le e)

theorem total [FiniteDimensional ℂ (S.H k)] :
    Module.finrank ℂ (S.H k) = ∑ j ∈ Finset.range (k+1),component S k j := by
  have h : ∀ l : ℕ,Module.finrank ℂ (S.H k) =
      (∑ n ∈ Finset.range l,component S k n) + Module.finrank ℂ (F S k l) := by
    intro l; induction l with
    | zero => rw [exhaustive _ _ (by omega),finrank_top,Finset.range_zero,Finset.sum_empty,zero_add]
    | succ l ih =>
      rw [Finset.sum_range_succ,ih,dimension (filtration S) k l,add_assoc,Int.natCast_add,Int.natCast_one]
  rw [h (k+1),separated _ _ (by omega),finrank_bot,add_zero]

theorem estimate (h : ∀ n,FiniteDimensional ℂ (Horizontal S k n)) : Module.finrank ℂ (S.H k) ≤ hodgeSum S k := by
  have:=rows S k h
  rw [total]
  exact Finset.sum_le_sum fun i _=>upper S k i

theorem degree (h:∀ n,FiniteDimensional ℂ (Horizontal S k n))
    (e:hodgeSum S k ≤ Module.finrank ℂ (S.H k)) (j:ℤ) : LiftAt (filtration S) k j := by
  by_cases a:j<0
  · intro x _
    exact ⟨0,map_zero _,show _ ∈ forms S (j+1) by rw [full S (by omega)];trivial⟩
  obtain ⟨l,rfl⟩:=Int.eq_ofNat_of_zero_le (not_lt.mp a)
  by_cases t:k<l
  · intro x hx
    have hx':x=0:=hx.degree.symm.trans (vanishes S k (by omega) hx.step)
    exact ⟨0,map_zero _,by rw [hx'];exact Submodule.sub_mem _ (Submodule.zero_mem _) (Submodule.zero_mem _)⟩
  have:=rows S k h
  rw [total] at e
  refine full_component _ _ _ (not_lt.mp fun z=>not_lt_of_ge e ?_)
  exact Finset.sum_lt_sum (fun i _=>upper S k i) ⟨l,Finset.mem_range.mpr (by omega),z⟩

theorem strict (h:∀ k n,FiniteDimensional ℂ (Horizontal S k n)) :
    (filtration S).Strict ↔ ∀k,hodgeSum S k≤Module.finrank ℂ (S.H k) := by
  constructor
  · intro s k
    have:=rows S k (h k)
    exact le_of_eq (PureGraded.total S k s).symm
  exact fun e=>(strict_iff S).mpr (fun k=>degree S k (h k) (e k))

end SharpPeriods.PureRank
