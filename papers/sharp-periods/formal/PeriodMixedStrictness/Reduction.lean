module

public import PeriodMixedStrictness.Opposition

@[expose] public section

/-!
# Lifting the kernel on a weight grade without changing the Hodge step
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {l : ℕ} {k : ℕ → ℤ}

structure Preserves (H : Opposed V l k) (J : Opposed T l k) (f : V →ₗ[ℂ] T) : Prop where
  W : ∀ n ≤ l, MapsTo f (H.W n) (J.W n)
  F : ∀ p, MapsTo f (H.F p) (J.F p)
  G : ∀ p, MapsTo f (H.G p) (J.G p)

variable {H : Opposed V l k} {J : Opposed T l k} {f : V →ₗ[ℂ] T} (m : Preserves H J f)
include m

theorem functorial (p : ℤ) (n : ℕ) (h : n ≤ l) : MapsTo f (other H p n) (other J p n) := by
  induction n with
  | zero =>
    intro x hx
    rw [show x = 0 from hx,map_zero]
    exact (other J p 0).zero_mem
  | succ n ih =>
    intro x hx
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,⟨m.G _ hb.1,m.W _ h hb.2⟩,_,ih (by omega) hc,rfl⟩

/-- A class whose image drops one weight can be replaced by one of higher
Hodge level up to a lower-weight term and a kernel element. -/
theorem step (n : ℕ) (hn : n < l) (p : ℤ) (x : V) (hx : x ∈ H.F p ⊓ H.W (n+1))
    (e : f x ∈ J.W n) : ∃ a ∈ H.F (p+1) ⊓ H.W (n+1), f a ∈ J.W n ∧
    ∃ b ∈ H.F p ⊓ H.W n, f x = f a + f b := by
  obtain ⟨v,hv,z,hz,ex⟩ := Submodule.mem_sup.mp (H.spans n hn (p+1) hx.2)
  obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hv
  have hh : f a + f c ∈ J.W n := by
    rw [← map_add,show a + c = x - z by rw [← ex]; abel,map_sub]
    exact (J.W n).sub_mem e (m.W n hn.le hz)
  have ea := J.disjoint n hn (p+1) (f a) ⟨m.F _ ha.1,m.W _ hn ha.2⟩
    (f c) ⟨m.G _ hc.1,m.W _ hn hc.2⟩ hh
  have ec : f c ∈ J.W n := by
    rw [show f c = (f a + f c) - f a by abel]
    exact (J.W n).sub_mem hh ea
  obtain ⟨b,hb,d,hd,rfl⟩ := Submodule.mem_sup.mp (splits H p n hn.le hz)
  have eq : c + d = x - a - b := by rw [← ex]; abel
  have he : f (c + d) ∈ J.F p := by
    apply m.F p
    rw [eq]
    exact (H.F p).sub_mem ((H.F p).sub_mem hx.1 (H.down (by omega) ha.1)) hb.1
  have ho : f (c + d) ∈ other J p n := by
    rw [map_add]
    exact (other J p n).add_mem (lower J p n hn ⟨J.other (by omega) (m.G _ hc.1),ec⟩)
      (functorial m p n hn.le hd)
  have hh' := Submodule.disjoint_def.mp (separates J p n hn.le) _ he ho
  refine ⟨a,ha,ea,b,hb,?_⟩
  rw [show x = (a + b) + (c + d) by rw [← ex]; abel,map_add,hh',add_zero,map_add]

theorem reduce (n : ℕ) (hn : n < l) (p : ℤ) (x : V) (hx : x ∈ H.F p ⊓ H.W (n+1))
    (e : f x ∈ J.W n) : ∃ b ∈ H.F p ⊓ H.W n, f b = f x := by
  obtain ⟨q,hq⟩ := H.bot
  suffices h : ∀ (t : ℕ) (u : ℤ), q ≤ u + t → ∀ a ∈ H.F u ⊓ H.W (n+1), f a ∈ J.W n →
      ∃ b ∈ H.F u ⊓ H.W n, f b = f a by
    exact h (q-p).toNat p (by omega) x hx e
  intro t
  induction t with
  | zero =>
    intro u hu a ha _
    have he : a ∈ H.F q := H.down (by omega) ha.1
    rw [hq,Submodule.mem_bot] at he
    exact ⟨0,Submodule.zero_mem _,congrArg f he.symm⟩
  | succ t ih =>
    intro u hu a ha he
    obtain ⟨b,hb,eb,c,hc,ec⟩ := step m n hn u a ha he
    obtain ⟨d,hd,ed⟩ := ih (u+1) (by omega) b hb eb
    refine ⟨d+c,Submodule.add_mem _ ⟨H.down (by omega) hd.1,hd.2⟩ hc,?_⟩
    rw [map_add,ed,ec]

end SharpPeriods.MixedStrictness
