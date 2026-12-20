module

public import PeriodMixedStrictness.Image

@[expose] public section

/-! # Weight grades with two opposed filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Deligne
variable (V : Type) [AddCommGroup V] [Module ℂ V]

/-- Two decreasing filtrations. The second will be conjugate to the first in rational applications. -/
structure Flags where
  flag : Bool → ℤ → Submodule ℂ V
  down : ∀ s, Antitone (flag s)

namespace Flags
variable {V} {U : Type} [AddCommGroup U] [Module ℂ U]
  (X : Flags V) (Y : Flags U) (f : V →ₗ[ℂ] U)

def Maps := ∀ s j, X.flag s j ≤ (Y.flag s j).comap f
def Strict := ∀ s j x, f x ∈ Y.flag s j → ∃ y ∈ X.flag s j, f y = f x
def Finite := ∀ s, (∃ a, X.flag s a = ⊤) ∧ (∃ a, X.flag s a = ⊥)

structure Pure (n : ℤ) : Prop where
  finite : X.Finite
  opposed : ∀ s p, IsCompl (X.flag s p) (X.flag (!s) (n+1-p))

/-- Weight i in the list has value b+i. At i=0 the source of the quotient is W 1. -/
structure Mixed (W : ℕ → Submodule ℂ V) (b : ℤ) (l : ℕ) : Prop where
  finite : X.Finite
  first : W 0 = ⊥
  last : W l = ⊤
  inc : ∀ i < l, W i ≤ W (i+1)
  spans : ∀ i < l, ∀ s p,
    W (i+1) ≤ (X.flag s p ⊓ W (i+1)) ⊔ (X.flag (!s) (b+i+1-p) ⊓ W (i+1)) ⊔ W i
  disjoint : ∀ i < l, ∀ s p, ∀ a ∈ X.flag s p ⊓ W (i+1),
    ∀ d ∈ X.flag (!s) (b+i+1-p) ⊓ W (i+1), a+d ∈ W i → a ∈ W i

variable {X Y f} {W : ℕ → Submodule ℂ V} {T : ℕ → Submodule ℂ U}
  {b : ℤ} {l : ℕ} (h : X.Mixed W b l)

def Mixed.opposed (s : Bool) : MixedStrictness.Opposed V l (fun i => b+i) where
  W := W
  F := X.flag s
  G := X.flag (!s)
  first := h.first
  last := h.last
  inc := h.inc
  order _ _ := by omega
  down := X.down s
  other := X.down (!s)
  top := (h.finite s).1
  bot := (h.finite s).2
  spans i hi := h.spans i hi s
  disjoint i hi := h.disjoint i hi s

include h
theorem Mixed.mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l) : W i ≤ W j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.inc j (by omega))

theorem Mixed.separates {i : ℕ} (hi : i ≤ l) {s : Bool} {p q : ℤ}
    (hpq : b + i ≤ p + q) {x : V} (hx : x ∈ W i)
    (hp : x ∈ X.flag s p) (hq : x ∈ X.flag (!s) q) : x = 0 := by
  induction i with
  | zero => rw [h.first] at hx; exact hx
  | succ i ih =>
    have hw := h.disjoint i (by omega) s p x ⟨hp,hx⟩ (-x)
      ⟨(X.flag (!s) _).neg_mem (X.down _ (by omega) hq), (W _).neg_mem hx⟩
      (by rw [add_neg_cancel]; exact (W i).zero_mem)
    exact ih (by omega) (by omega) hw

theorem Mixed.strict (g : Y.Mixed T b l) (m : X.Maps Y f)
    (w : ∀ i ≤ l, W i ≤ (T i).comap f) :
    X.Strict Y f ∧ ∀ i ≤ l, (W i).map f = T i ⊓ f.range := by
  have t (s : Bool) : MixedStrictness.Preserves (h.opposed s) (g.opposed s) f :=
    ⟨w,m s,m (!s)⟩
  exact ⟨fun s j x hx => MixedStrictness.liftF (t s) j x hx, MixedStrictness.weight (t false)⟩

end Flags

end SharpPeriods.Deligne


end

/-! ## Maps from the top weight -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Deligne
namespace Flags

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {X : Flags V} {Y : Flags U} {f : V →ₗ[ℂ] U} {T : ℕ → Submodule ℂ U}
  {b : ℤ} {l : ℕ}

theorem Pure.split (h : X.Pure b) (s : Bool) (p : ℤ) (a : V) :
    ∃ x ∈ X.flag s p, ∃ y ∈ X.flag (!s) (b+1-p), x+y = a :=
  Submodule.mem_sup.mp (by rw [(h.opposed s p).sup_eq_top]; exact Submodule.mem_top)

def padded (l i : ℕ) : Submodule ℂ V := if l ≤ i then ⊤ else ⊥

theorem Pure.mixed (h : X.Pure (b+l-1)) (hl : 0 < l) : X.Mixed (padded l) b l where
  finite := h.finite
  first := by rw [padded, ite_eq_right (by omega)]
  last := by rw [padded, ite_eq_left le_rfl]
  inc i hi := by rw [padded,ite_eq_right (by omega)]; exact bot_le
  spans i hi s p := by
    by_cases e : i+1=l
    · have hk : b+(i:ℤ)+1-p = (b+l-1)+1-p := by omega
      rw [e,padded,ite_eq_left le_rfl,inf_top_eq,inf_top_eq,hk,(h.opposed s p).sup_eq_top]
      exact le_sup_left
    rw [padded,ite_eq_right (by omega)]
    exact bot_le
  disjoint i hi s p x hx y hy he := by
    rw [padded,ite_eq_right (by omega)] at he ⊢
    by_cases e : i+1=l
    · have hk : b+(i:ℤ)+1-p = (b+l-1)+1-p := by omega
      rw [hk] at hy
      apply Submodule.disjoint_def.mp (h.opposed s p).disjoint x hx.1
      rw [eq_neg_of_add_eq_zero_left he]
      exact (X.flag _ _).neg_mem hy.1
    rw [padded,ite_eq_right (by omega)] at hx
    exact hx.2

theorem top_weight (h : X.Pure (b+l-1)) (g : Y.Mixed T b l) (m : X.Maps Y f) :
    X.Strict Y f ∧ ∀ i < l, Disjoint (T i) f.range := by
  by_cases hl : l=0
  · subst l
    refine ⟨fun s p x _ => ⟨0,(X.flag s p).zero_mem,?_⟩, fun i hi => by omega⟩
    rw [map_zero,eq_comm]
    have : f x ∈ T 0 := by rw [g.last]; exact Submodule.mem_top
    rw [g.first] at this
    exact this
  have w : ∀ i ≤ l, padded l i ≤ (T i).comap f := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hi
    · rw [g.last,Submodule.comap_top]; exact le_top
    rw [padded,ite_eq_right (by omega)]; exact bot_le
  obtain ⟨sf,sw⟩ := (h.mixed (by omega)).strict g m w
  refine ⟨sf,fun i hi => disjoint_iff_inf_le.mpr ?_⟩
  rw [← sw i hi.le,padded,ite_eq_right (by omega),Submodule.map_bot]

end Flags

end SharpPeriods.Deligne
