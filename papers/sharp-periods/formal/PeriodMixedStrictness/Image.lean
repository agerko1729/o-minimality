module

public import PeriodMixedStrictness.Reduction

@[expose] public section

/-!
# Strictness of morphisms for the weight and Hodge filtrations
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {l : ℕ} {k : ℕ → ℤ}
variable {H : Opposed V l k} {J : Opposed T l k} {f : V →ₗ[ℂ] T}

variable (m : Preserves H J f)
include m

theorem liftF (p : ℤ) (x : V) (e : f x ∈ J.F p) : ∃ a ∈ H.F p, f a = f x := by
  have h : x ∈ H.W l := by rw [H.last]; exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (splits H p l le_rfl h)
  have g : f b ∈ J.F p := by
    rw [show f b = f (a + b) - f a by rw [map_add]; abel]
    exact (J.F p).sub_mem e (m.F p ha.1)
  have z := Submodule.disjoint_def.mp (separates J p l le_rfl) _ g (functorial m p l le_rfl hb)
  exact ⟨a,ha.1,by rw [map_add,z,add_zero]⟩

theorem liftW (n : ℕ) (hn : n ≤ l) (p : ℤ) (x : V) (hx : x ∈ H.F p) (e : f x ∈ J.W n) :
    ∃ a ∈ H.F p ⊓ H.W n, f a = f x := by
  suffices h : ∀ j ≤ l, ∀ i ≤ j, ∀ y ∈ H.F p ⊓ H.W j, f y ∈ J.W i →
      ∃ b ∈ H.F p ⊓ H.W i, f b = f y by
    exact h l le_rfl n hn x ⟨hx,H.last.symm ▸ Submodule.mem_top⟩ e
  intro j
  induction j with
  | zero =>
    rintro _ i hi y hy _
    rw [Nat.eq_zero_of_le_zero hi]
    exact ⟨y,hy,rfl⟩
  | succ j ih =>
    intro hj i hi y hy he
    rcases lt_or_eq_of_le hi with ht | rfl
    · have gt : J.W i ≤ J.W j := by
        suffices ht : ∀ m, i ≤ m → m ≤ l → J.W i ≤ J.W m from ht j (by omega) (by omega)
        intro m him
        induction m,him using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ m _ ih => exact fun h => (ih (by omega)).trans (J.inc _ h)
      obtain ⟨a,ha,ea⟩ := reduce m j hj p y hy (gt he)
      obtain ⟨b,hb,eb⟩ := ih (by omega) i (by omega) a ha (ea.symm ▸ he)
      exact ⟨b,hb,eb.trans ea⟩
    · exact ⟨y,hy,rfl⟩

theorem joint (n : ℕ) (hn : n ≤ l) (p : ℤ) :
    (H.F p ⊓ H.W n).map f = J.F p ⊓ J.W n ⊓ f.range := by
  ext y
  constructor
  · rintro ⟨x,⟨a,b⟩,rfl⟩
    exact ⟨⟨m.F _ a,m.W _ hn b⟩,x,rfl⟩
  rintro ⟨⟨a,b⟩,x,rfl⟩
  obtain ⟨v,hv,ev⟩ := liftF m p x a
  obtain ⟨w,hw,ew⟩ := liftW m n hn p v hv (ev.symm ▸ b)
  exact ⟨w,hw,ew.trans ev⟩

theorem hodge (p : ℤ) : (H.F p).map f = J.F p ⊓ f.range := by
  simpa only [H.last,J.last,inf_top_eq] using joint m l le_rfl p

theorem weight (n : ℕ) (hn : n ≤ l) : (H.W n).map f = J.W n ⊓ f.range := by
  obtain ⟨p,hp⟩ := H.top
  obtain ⟨q,hq⟩ := J.top
  have h : H.F (min p q) = ⊤ := top_unique (hp ▸ H.down (min_le_left p q))
  have j : J.F (min p q) = ⊤ := top_unique (hq ▸ J.down (min_le_right p q))
  simpa only [h,j,top_inf_eq] using joint m n hn (min p q)

end SharpPeriods.MixedStrictness
