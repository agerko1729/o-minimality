module

public import PeriodRelativeBettiNerve.Total

@[expose] public section

/-!
# Subordination of homogeneous total chains to an open cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Cycles.Chains Filter
open scoped Classical

variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem separate {U V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    {c : Chain X n} (hc : c ∈ supports (within (U ∪ V) n)) :
    ∀ᶠ k in atTop, repeated X n k c ∈ supports (within U n) ⊔ supports (within V n) := by
  obtain ⟨a,rfl⟩ := (mapping_range (U ∪ V) n).ge hc
  let T := U ∪ V
  let L := (Subtype.val : T → X) ⁻¹' U
  let R := (Subtype.val : T → X) ⁻¹' V
  let S := L ×ˢ L ∪ R ×ˢ R
  have hL : IsOpen L := hu.preimage continuous_subtype_val
  have hR : IsOpen R := hv.preimage continuous_subtype_val
  have ho : IsOpen S := (hL.prod hL).union (hR.prod hR)
  have hd (x : T) : (x,x) ∈ S := x.2.imp (fun t => ⟨t,t⟩) (fun t => ⟨t,t⟩)
  filter_upwards [small_chain ho hd a] with k hk
  rw [repeated_natural]
  simp only [supports,← Finsupp.supported_union]
  refine supports_push ?_ hk
  intro σ h
  by_cases hs : ∀ x, σ x ∈ L
  · exact Or.inl hs
  push Not at hs
  obtain ⟨x,hx⟩ := hs
  exact Or.inr fun y => ((h x y).resolve_left fun t => hx t.1).2

namespace Object

variable {D : Object} {z : D.chains.V} {k : ℤ}

theorem outside (h : z ∈ D.chains.grade k) (i j : ℕ) (e : k ≠ (i : ℤ)+j) : z i j = 0 :=
  h i j (by omega)

theorem bounded (h : z ∈ D.chains.grade k) (i j : ℕ) (e : z i j ≠ 0) :
    i ∈ Finset.range (k.toNat+1) ∧ j ∈ Finset.range (k.toNat+1) := by
  have he : k = (i:ℤ)+j := by_contra fun a => e (outside h i j a)
  simp only [Finset.mem_range]
  omega

end Object

namespace Over

variable {D : Object} {Y : TopCat.{0}} (p : Over D Y) {U V : Set Y} {z : D.chains.V} {k : ℤ}

def covered (U V : Set Y) (z : D.chains.V) := ∀ i j,
  z i j ∈ supports (within (p.p i ⁻¹' U) j) ⊔ supports (within (p.p i ⁻¹' V) j)

theorem small (hu : IsOpen U) (hv : IsOpen V) (h : z ∈ D.chains.cycles k) (he : z ∈ p.window (U ∪ V)) :
    ∃ v ∈ D.chains.cycles k, p.covered U V v ∧ ∃ a ∈ D.chains.grade (k+1),
      a ∈ p.window (U ∪ V) ∧ D.chains.d a = z-v := by
  let T := Finset.range (k.toNat+1)
  have hs (i j) := separate (hu.preimage (p.p i).continuous) (hv.preimage (p.p i).continuous) (he i j)
  obtain ⟨n,hn⟩ := ((eventually_all_finset T).mpr fun i _ => (eventually_all_finset T).mpr fun j _ => hs i j).exists
  obtain ⟨v,hv,_,hh,h'⟩ := p.repeated h he n
  refine ⟨v,hv,fun i j => ?_,h'⟩
  by_cases e : v i j = 0
  · rw [e];exact Submodule.zero_mem _
  obtain ⟨hi,hj⟩ := Object.bounded hv.1 i j e
  rw [hh]
  exact hn i hi j hj

end Over

end SharpPeriods.Hyperdescent
