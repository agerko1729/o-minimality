module

public import PeriodFiltrationDegree.Spaces
public import PeriodKashiwaraNumbers.Opposition

@[expose] public section

/-!
# Equality of complementary ranks detects opposition on a subspace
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


theorem separate (t : A≤B) (j : ∀ x∈C⊓B,∀ y∈D⊓B,x+y∈A → x∈A) :
    jump A B C+jump A B D≤dim B-dim A ∧
    (dim B-dim A≤jump A B C+jump A B D → B≤C⊓B ⊔ D⊓B ⊔ A) := by
  let T := A⊔(B⊓C)
  let U := A⊔(B⊓D)
  have v : T⊓U=A := by
    refine le_antisymm ?_ (le_inf le_sup_left le_sup_left)
    rintro x ⟨p,q⟩
    obtain ⟨a,ha,c,hc,hp⟩ := Submodule.mem_sup.mp p
    obtain ⟨b,hb,d,hd,hq⟩ := Submodule.mem_sup.mp q
    have m : c + -d∈A := by
      rw [←sub_eq_add_neg,show c-d=b-a by linear_combination (norm:=abel) hp-hq]
      exact A.sub_mem hb ha
    rw [←hp]
    exact A.add_mem ha (j c ⟨hc.2,hc.1⟩ (-d) ⟨D.neg_mem hd.2,B.neg_mem hd.1⟩ m)
  have e := dimension T U
  rw [v,show dim T=_ from KashiwaraNumbers.grade_dim _ _ _ t,
    show dim U=_ from KashiwaraNumbers.grade_dim _ _ _ t] at e
  have d : T⊔U≤B := sup_le (sup_le t inf_le_left) (sup_le t inf_le_left)
  have g := mono d
  refine ⟨by omega,fun q => ?_⟩
  have b := (equality d (by omega)).ge
  simpa only [T,U,sup_assoc,sup_left_comm,sup_comm,sup_idem,sup_left_idem,inf_comm] using b

open MixedSubobjects (System)
open KashiwaraLimit (restrict)
open KashiwaraNumbers (value)
open DeligneGeometry (Opposed)

variable (H : System V) (A : Submodule ℂ V)
local notation "U" => restrict H.M A
omit [FiniteDimensional ℂ V] in
theorem disjoint (k : ℤ) (s : Bool) (p : ℤ) :
    ∀ x∈H.F s p⊓U k,∀ y∈H.F (!s) (k+1-p)⊓U k,x+y∈U (k-1) → x∈U (k-1) :=
  fun _ x _ y z => ⟨x.2.1,(H.grade k).disjoint s p _ ⟨x.1,x.2.2⟩ _ ⟨y.1,y.2.2⟩ z.2⟩

def rowRank (s : Bool) (k p : ℤ) := value H.X U s k (-p)
theorem row_le (k : ℤ) (s : Bool) (p : ℤ) :
    rowRank H A s k p+rowRank H A (!s) k (-k-1-p)≤delta (rank H.M A) k := by
  unfold rowRank
  rw [show -(-k-1-p)=k+1-(-p) by omega]
  exact (separate (inf_le_inf_left A (H.bounded.mono (by omega))) (disjoint H A k s (-p))).1

theorem enough (k : ℤ) (h : ∀ s p,delta (rank H.M A) k≤rowRank H A s k p+rowRank H A (!s) k (-k-1-p)) :
    Opposed H.X U k := by
  refine ⟨fun s p => (separate (inf_le_inf_left A (H.bounded.mono (by omega))) (disjoint H A k s p)).2 ?_,
    disjoint H A k⟩
  have t := h s (-p)
  rw [rowRank,rowRank,neg_neg,show -(-k-1- -p)=k+1-p by omega] at t
  exact t


end SharpPeriods.FiltrationDegree
