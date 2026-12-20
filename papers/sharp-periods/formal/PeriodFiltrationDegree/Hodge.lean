module

public import PeriodFiltrationDegree.Separation

@[expose] public section

/-!
# Summing the Hodge ranks over the weight grades of any subspace
-/

noncomputable section

namespace SharpPeriods.FiltrationDegree

open Set Function Module
open KashiwaraGlue (Flag Bounded)
open KashiwaraNumbers (dim jump dimension)
open scoped BigOperators Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {M W : Flag ℂ V} {A B C D : Submodule ℂ V}
open MixedSubobjects (System)
open KashiwaraLimit (restrict)
open KashiwaraNumbers (value)
variable (H : System V) (A : Submodule ℂ V) (t : H.X.Finite)


def reverse (F : Flag ℂ V) (p : ℤ) := F (-p)
def hodge (s : Bool) := weight (reverse (H.F s)) A

omit [FiniteDimensional ℂ V] in
theorem reverse_bounded (F : Flag ℂ V) (v : Antitone F) (b : (∃ i,F i=⊤) ∧ ∃ i,F i=⊥) :
    Bounded (reverse F) := by
  obtain ⟨⟨i,x⟩,j,y⟩ := b
  exact ⟨fun _ _ q => v (neg_le_neg q),⟨-j,by rwa [reverse,neg_neg]⟩,⟨-i,by rwa [reverse,neg_neg]⟩⟩

omit [FiniteDimensional ℂ V] in
theorem ranks (s : Bool) (k p : ℤ) : rowRank H A s k p=delta (rank H.M (A⊓H.F s (-p))) k := by
  simp only [rowRank,value,jump,KashiwaraLimit.restrict,delta,rank,MixedSubobjects.System.F,inf_assoc,inf_left_comm]

omit [FiniteDimensional ℂ V] in
include t in
theorem ends (s : Bool) (k : ℤ) : Ends (rowRank H A s k) (delta (rank H.M A) k) := by
  have b := reverse_bounded (H.F s) (H.X.down s) (t s)
  have e (i : ℤ) := bounded b (A⊓H.M i)
  convert (e k).sub (e (k-1)) using 1
  · ext p
    simp only [ranks,delta,rank,reverse,inf_right_comm]
  rfl

omit [FiniteDimensional ℂ V] in
include t in
theorem hodge_sum {J : Finset ℤ} (j : ∀ k,k∉J → H.M k=H.M (k-1)) (s : Bool) :
    hodge H A s=∑ k∈J,degree (rowRank H A s k) := by
  rw [←(sum J _ _ (ends H A t s)).2]
  unfold hodge weight
  congr 1
  ext p
  simp only [ranks]
  exact (dimension_sum j H.bounded _).symm

def excess (k : ℤ) := degree (rowRank H A false k)+degree (rowRank H A true k)+k*delta (rank H.M A) k

include t in
theorem gap (k : ℤ) : 0≤excess H A k ∧
    (excess H A k≤0 ↔ DeligneGeometry.Opposed H.X (restrict H.M A) k) := by
  have b := opposed (ends H A t false k) (ends H A t true k) (-k) (row_le H A k false)
  rw [neg_mul] at b
  unfold excess
  refine ⟨by omega,fun x => enough H A k ?_,fun x => ?_⟩
  · have j := b.2 (by omega)
    intro s p
    cases s
    · exact (j p).ge
    have m := j (-k-1-p)
    rw [sub_sub_cancel,add_comm] at m
    exact m.ge
  have q (p : ℤ) : rowRank H A false k p+rowRank H A true k (-k-1-p)=delta (rank H.M A) k := by
    unfold rowRank
    rw [show -(-k-1-p)=k+1-(-p) by omega]
    exact KashiwaraNumbers.opposed (fun _ _ v => inf_le_inf_left _ (H.bounded.mono v)) k x false (-p)
  have j := exact_degree (ends H A t true k) (-k) q
  rw [neg_mul] at j
  omega


end SharpPeriods.FiltrationDegree
