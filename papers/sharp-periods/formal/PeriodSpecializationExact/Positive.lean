module

public import PeriodSpecializationBoundary.Ascent
public import PeriodSpecializationExact.Cokernel
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Derivative lowering on the source filtration of the graph
-/

namespace SharpPeriods.SpecializationExact

open SharpPeriods.Lattice Nearby Specialization SpecializationSmooth Submodule Function

set_option autoImplicit false

noncomputable section

/-!
## No torsion in the positive filtration of a specialized module
-/

section Torsion

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N}
  (F : Filtered E) (d : Normal E) (S : Steps F.V)

include d S in
theorem torsion_up (k : ℕ) {x : N} (hx : E.t^k • x = 0) (hp : x ∈ upper F 0) :
    x ∈ upper F 1 := by
  induction k generalizing x with
  | zero => rw [pow_zero,one_smul] at hx; rw [hx]; exact zero_mem _
  | succ k ih =>
    have hz := ih (torsion_lowers d hx) (step_stable (plus_stable F 0) _ hp)
    obtain ⟨c,hc,hh⟩ := hz
    have hv (a : ℚ) (ha : 0 < a) (hb : a ≤ 1) (hf : x ∈ F.V a) : x ∈ upper F a := by
      have hne : -1 - (k:ℚ) ≠ a-1 := by linarith only [Nat.cast_nonneg (α := ℚ) k,ha]
      exact separate F hf hne ⟨c,hb.trans_lt hc,hh⟩
    have climb (j : ℕ) (hj : j < S.m) (hm : x ∈ F.V (level S.m j)) : x ∈ upper F 1 := by
      induction j with
      | zero =>
        rw [level_zero] at hm
        exact hv 1 zero_lt_one le_rfl hm
      | succ j ih =>
        exact ih (by omega) (ascend F S j (hv _ (level_pos hj) (level_succ S.positive j).1.le hm))
    exact climb _ (Nat.sub_lt S.positive Nat.one_pos) (positive F S hp)

include d S in
/-- Strict division at fixed Hodge order and bounded torsion in that
order force multiplication by the parameter to be injective on V⁺. -/
theorem torsion_free [IsNoetherianRing R] {x : N} (hp : x ∈ upper F 0) (k : ℕ) (hk : E.t^k • x = 0) :
    x = 0 := by
  obtain ⟨p,hp'⟩ := F.H.exhaustive x
  let Q := F.H.F p ⊓ upper F 0 ⊓ SpecializationBoundary.saturate E.t ⊥
  have hq : Q.FG := (F.H.finite p).of_le (inf_le_left.trans inf_le_left)
  have hd : Q ≤ lower Q E.t := by
    rintro y ⟨⟨hf,hy⟩,n,hn⟩
    obtain ⟨a,ha,hv⟩ := torsion_up F d S n hn hy
    have hv' : y ∈ F.V (a-1+1) := by rwa [sub_add_cancel]
    obtain ⟨z,⟨hg,hz⟩,he⟩ := F.strict p (a-1) (sub_pos.mpr ha) ⟨hf,hv'⟩
    change E.t • z = y at he
    exact ⟨z,⟨⟨hg,⟨_,sub_pos.mpr ha,hz⟩⟩,n+1,by rwa [pow_succ,mul_smul,he]⟩,he⟩
  have hpow (n : ℕ) : Q ≤ lower Q (E.t^n) := by
    induction n with
    | zero => intro y hy; exact ⟨y,hy,by change E.t^0 • y = y; simp⟩
    | succ n ih =>
      rw [← lower_pow Q E.t n 1,pow_one]
      exact hd.trans (map_mono ih)
  obtain ⟨n,hn⟩ := uniform hq (fun y hy => hy.2)
  exact hn (hpow n ⟨⟨hp',hp⟩,k,hk⟩)

end Torsion

/-!
## Derivative lowering on the source filtration of the graph
-/

section Low

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N}
  (G : Graph E) (h : G.Admissible) (S : Steps G.V)

def steps : Steps (G.filtered h).V :=
  ⟨S.m,S.positive,fun j b hb => comap_mono (S.next j b hb)⟩

theorem lowers : Lowers (G.filtered h) G.D := by
  intro x hx
  change Jets.base R N (G.D.deriv x) ∈ G.V 0
  have hu := G.decreasing zero_le_one (G.tangential 1 hx)
  have hv := G.derivative 1 hx
  rw [sub_self] at hv
  have he := (G.V 0).add_mem hu hv
  rwa [Jets.along_apply,sub_add_cancel,Jets.point_base] at he

include h S in
theorem graph_cover : G.source 1 ⊔ lower ⊤ E.t = ⊤ :=
  cokernel_span (G.filtered h) G.D (steps G h S)

include h S in
theorem graph_preimage {x : N} (hx : E.t • x ∈ G.source 1) : x ∈ G.source 0 :=
  preimage (G.filtered h) G.D (steps G h S) (lowers G h) hx

end Low

end
end SharpPeriods.SpecializationExact
