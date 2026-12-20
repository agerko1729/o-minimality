module

public import PeriodKashiwaraPrimitive.Types

@[expose] public section

/-!
# Distinct types of a pure subquotient are independent modulo its denominator
-/

noncomputable section

namespace SharpPeriods.KashiwaraPrimitive

open Function Set Module
open MixedSubobjects (System Maps ofMixed)
open DeligneGeometry (Mixed)
open scoped Classical ComplexOrder
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A B : Submodule ℂ V)
  (c : ℤ) (N : End ℂ V) (j : ℕ)


variable {H} {K D : Submodule ℂ V} {k : ℤ} (t : D≤K)
    (u : H.Sub K) (v : H.Sub D) (m : K≤H.M k) (b : K⊓H.M (k-1)≤D)
theorem cut_down (s : Bool) : Antitone (cut H K D s) :=
  fun _ _ w => sup_le_sup_right (inf_le_inf_right _ (H.X.down s w)) _

include t u v m b
theorem meet (p : ℤ) : cut H K D false p⊓cut H K D true (k+1-p)≤D := by
  have q := (MixedSubobjects.quotient v u t k).2
  have a : KashiwaraLimit.grade H.M D K k=K := by
    unfold KashiwaraLimit.grade KashiwaraLimit.restrict
    rw [inf_eq_left.mpr m,sup_eq_right.mpr t]
  have e : KashiwaraLimit.grade H.M D K (k-1)=D := sup_eq_left.mpr b
  have f (s) (p' : ℤ) : (KashiwaraLimit.flags H.X D K).flag s p'=cut H K D s p' := by
    change D⊔K⊓H.F s p'=_
    rw [inf_comm,sup_comm]
    rfl
  have g := q.disjoint false p
  rw [a,e,f,f] at g
  rintro x ⟨hx,hy⟩
  have y := (sup_le inf_le_right t : cut H K D false p≤K) hx
  exact g x ⟨hx,y⟩ (-x) ⟨(cut H K D true _).neg_mem hy,K.neg_mem y⟩ (by rw [add_neg_cancel];exact D.zero_mem)

theorem independent (p : ℤ) : types H K D k p⊓(⨆ q : {q : ℤ // q≠p},types H K D k q)≤D := by
  have q : (⨆ q : {q : ℤ // q≠p},types H K D k q) ≤
      cut H K D false (p+1)⊔cut H K D true (k+1-p) := by
    refine iSup_le fun i => ?_
    rcases lt_or_gt_of_ne i.prop with h|h
    · exact (inf_le_right.trans (cut_down true (show k+1-p≤k-i.val by omega))).trans le_sup_right
    exact (inf_le_left.trans (cut_down false (show p+1≤ i.val by omega))).trans le_sup_left
  rintro x ⟨f,g⟩
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (q g)
  have h : z∈cut H K D false p := by
    rw [eq_sub_of_add_eq' e]
    exact (cut H K D false p).sub_mem f.1 (cut_down false (by omega : p≤p+1) hy)
  have s := meet t u v m b p ⟨h,hz⟩
  have a : x∈cut H K D false (p+1) := e ▸ (cut H K D false _).add_mem hy (Submodule.mem_sup_right s)
  have f' := meet t u v m b (p+1)
  rw [show k+1-(p+1)=k-p by omega] at f'
  exact f' ⟨a,f.2⟩


end SharpPeriods.KashiwaraPrimitive
