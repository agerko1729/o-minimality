module

public import PeriodMixedStrictness

@[expose] public section

/-!
# Strictness on the inverse images of Hodge steps from each weight grade
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open MixedStrictness
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {l : ℕ} {k : ℕ → ℤ}

variable (H : Opposed V l k) (n : ℕ) (p : ℤ)

def level := H.W n ⊔ (H.W (n+1) ⊓ H.F p)

theorem level_high (hn : n < l) : level H n p ≤ H.W (n+1) := sup_le (H.inc n hn) inf_le_left

theorem level_other (hn : n < l) : level H n p ⊓ other H p (n+1) ≤ H.W n := by
  rintro v ⟨h,t⟩
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,hc,x,hx,rfl⟩ := Submodule.mem_sup.mp (MixedStrictness.splits H p n hn.le ha)
  have e : c + b = v - x := by rw [← he]; abel
  have ho : c + b ∈ other H p (n+1) := by
    rw [e]
    exact (other H p (n+1)).sub_mem t (Submodule.mem_sup_right hx)
  have z := Submodule.disjoint_def.mp (separates H p (n+1) hn) _ ((H.F p).add_mem hc.1 hb.2) ho
  have eq : v = x := sub_eq_zero.mp (e.symm.trans z)
  rw [eq]
  exact below H p n hn.le hx

variable {H n p} {J : Opposed T l k} {f : V →ₗ[ℂ] T} (m : MixedStrictness.Preserves H J f)
include m

theorem level_map (hn : n < l) : (level H n p).map f = level J n p ⊓ f.range := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨?_,v,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    exact Submodule.add_mem_sup (m.W _ hn.le ha) ⟨m.W _ hn hb.1,m.F _ hb.2⟩
  rintro ⟨hx,hf⟩
  have hp : x ∈ (H.W (n+1)).map f := by
    rw [weight m (n+1) hn]
    exact ⟨level_high J n p hn hx,hf⟩
  obtain ⟨v,hv,rfl⟩ := hp
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (MixedStrictness.splits H p (n+1) hn hv)
  have hu : f b ∈ level J n p := by
    rw [show f b = f (a+b) - f a by rw [map_add]; abel]
    exact (level J n p).sub_mem hx (Submodule.mem_sup_right ⟨m.W _ hn ha.2,m.F _ ha.1⟩)
  have hb' : f b ∈ (H.W n).map f := by
    rw [weight m n hn.le]
    exact ⟨level_other J n p hn ⟨hu,functorial m p (n+1) hn hb⟩,b,rfl⟩
  obtain ⟨c,hc,he⟩ := hb'
  exact ⟨c+a,Submodule.add_mem_sup hc ⟨ha.2,ha.1⟩,by rw [map_add,map_add,he,add_comm]⟩

end SharpPeriods.PerverseMorphisms
