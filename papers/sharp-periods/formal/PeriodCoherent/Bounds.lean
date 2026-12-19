module

public import PeriodCoherent.Complex
public import PeriodCoherent.Syzygies

@[expose] public section

/-!
# Finite generation modulo the image of a differential
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul Submodule

variable {A V U : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup U] [Module A U]

theorem finite_preimage [IsNoetherianRing A] (d : V →ₗ[A] U) (X : Submodule A V)
    {Y : Submodule A U} (hY : Y.FG) :
    ∃ F : Submodule A V, F ≤ X ∧ F.FG ∧ ∀ x ∈ X, d x ∈ Y → ∃ t ∈ F, d t = d x := by
  have ht : (Y ⊓ X.map d).FG := hY.of_le inf_le_left
  obtain ⟨n,g,hg⟩ := fg_iff_exists_fin_generating_family.mp ht
  have he (i : Fin n) : ∃ t ∈ X, d t = g i :=
    (show g i ∈ Y ⊓ X.map d from hg ▸ subset_span (Set.mem_range_self i)).2
  choose t h₁ h₂ using he
  refine ⟨span A (Set.range t),span_le.mpr ?_,fg_span (Set.finite_range _),fun x hx hd => ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact h₁ i
  have hy : d x ∈ span A (Set.range g) := hg.symm ▸ ⟨hd,⟨x,hx,rfl⟩⟩
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun A).mp hy
  refine ⟨∑ i, a i • t i,(mem_span_range_iff_exists_fun A).mpr ⟨a,rfl⟩,?_⟩
  simpa only [map_sum,map_smul,h₂] using ha

variable {ι M : Type*} [LinearOrder ι] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M]

namespace Pieces
variable (W : Pieces ι A M) (c : ℤ)

def bounded (n : ℕ) : Prop :=
  ∃ L : Submodule A (Cochains M (vars ι A)), L.FG ∧
    ∀ x ∈ W.sections c, High n x → boundary M (vars ι A) x = 0 →
    ∃ y ∈ W.sections c, x - boundary M (vars ι A) y ∈ L

theorem vacuous [Fintype ι] {n : ℕ} (hn : Fintype.card ι < n) : W.bounded c n := by
  refine ⟨⊥,fg_bot,fun x _ h _ => ⟨0,zero_mem _,?_⟩⟩
  rw [mem_bot,map_zero,sub_zero]
  exact funext fun S => h S (lt_of_le_of_lt S.card_le_univ hn)

omit [LinearOrder ι] in
theorem Generated.fg [Finite ι] (h : W.Generated) : (W.piece c).FG := by
  obtain ⟨j,d,f,hf⟩ := h
  rw [← hf]
  exact (fg_pi (fun _ => forms_fg _)).map _

end Pieces

end SharpPeriods.Coherent
