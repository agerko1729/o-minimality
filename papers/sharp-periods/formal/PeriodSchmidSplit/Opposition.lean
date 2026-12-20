module

public import PeriodSchmidSplit.Grade

@[expose] public section

/-!
# Opposition on every homogeneous piece with the shifted weight
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}


variable {n : ℕ} {P : Pieces r n} {D A B : Mat r} {E : Type} [AddCommGroup E] [Module ℂ E]
  {k : ℤ}
namespace Grade
variable (S : Grade P D A B E k)

theorem recover (L : Submodule ℂ E) {i j : ℤ} {v : E} (e : i≠j)
    (a : S.reduce i v∈L) (b : S.reduce j v∈L) : v∈L := by
  have t := L.sub_mem b a
  have w : S.reduce j v-S.reduce i v=((i:ℂ)-j) • v := by unfold reduce;rw [sub_smul];abel
  rw [w] at t
  exact (L.smul_mem_iff (sub_ne_zero.mpr (Int.cast_injective.ne e))).mp t

theorem generate (L : Submodule ℂ E) {p q : ℤ} (a : 0≤p) (b : q≤n)
    (h : ∀ j : ℤ,p≤j → j-k<q → S.band j (j-k+1)≤L) : S.band p q≤L := by
  suffices ∀ m : ℕ,∀ i j : ℤ,p ≤ i → j≤q → (n:ℤ)-i+j≤m → S.band i j≤L from
    this ((n:ℤ)-p+q).toNat p q le_rfl le_rfl (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i j ti tj t v hv
    by_cases hi : (n:ℤ) ≤ i
    · have u := P.last (S.down hi hv.1)
      rw [show v=0 from S.injectF (u.trans (map_zero S.f).symm)];exact L.zero_mem
    by_cases hj : j≤0
    · have u := P.first (S.up hj hv.2)
      rw [show v=0 from S.injectG (u.trans (map_zero S.g).symm)];exact L.zero_mem
    by_cases z : i=j-1+k
    · rw [show j=i-k+1 by omega] at hv
      exact h i ti (by omega) hv
    let u : Fin n := ⟨i.toNat,by omega⟩
    let w : Fin n := ⟨(j-1).toNat,by omega⟩
    have eu : (u.val:ℤ)=i := by dsimp [u];omega
    have ew : (w.val:ℤ)+1=j := by dsimp [w];omega
    have r := S.forward u (q:=j) (by rw [eu];exact hv)
    have s := S.backward w (p:=i) (by rw [ew];exact hv)
    refine S.recover L (i:=2*u.val-k) (j:=2*w.val+k) (by omega) ?_ ?_
    · exact ih (m-1) (by omega) _ _ (by omega) tj (by omega) r
    exact ih (m-1) (by omega) _ _ ti (by omega) (by omega) s

theorem all (p q : ℤ) : S.band p q=S.band (max 0 p) (min n q) := by
  apply le_antisymm _ (inf_le_inf (S.down (le_max_right _ _)) (S.up (min_le_right _ _)))
  exact fun _ h => ⟨fun i t => h.1 i (by omega),fun i t => h.2 i (by have := i.isLt;omega)⟩

theorem opposed (p : ℤ) : IsCompl (S.upper p) (S.lower (p-k)) := by
  constructor
  · apply disjoint_iff_inf_le.mpr
    change S.band p (p-k)≤⊥
    rw [S.all]
    exact S.generate _ (by omega) (by omega) (by intros;omega)
  apply codisjoint_iff_le_sup.mpr
  have t : ⊤≤S.band 0 n := fun _ _ =>
    ⟨fun i e => by omega,fun i e => by have := i.isLt;omega⟩
  refine t.trans (S.generate _ le_rfl le_rfl (fun j _ _ => ?_))
  by_cases h : p≤j
  · exact inf_le_left.trans ((S.down h).trans le_sup_left)
  exact inf_le_right.trans ((S.up (by omega)).trans le_sup_right)
end Grade


end SharpPeriods.SchmidSplit
