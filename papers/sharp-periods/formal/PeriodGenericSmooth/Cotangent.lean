module

public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Smooth.Local

@[expose] public section

/-!
# Smoothness relative to a split cotangent injection
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct KaehlerDifferential

namespace SharpPeriods.GenericSmooth

open KaehlerDifferential Algebra

variable (K R S : Type) [CommRing K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra R S] [Algebra K S] [IsScalarTower K R S]

theorem inject [FormallySmooth R S] : Injective (mapBaseChange K R S) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨y,rfl⟩ := (H1Cotangent.exact_δ_mapBaseChange K R S x).mp hx
  rw [Subsingleton.elim y 0,map_zero]

theorem of_split [FormallySmooth K S]
    (h : ∃ l, l ∘ₗ mapBaseChange K R S = LinearMap.id) : FormallySmooth R S := by
  let q := KaehlerDifferential.map K R S S
  have hq : Surjective q := map_surjective K R S
  have he := (exact_mapBaseChange_map K R S).split_tfae'
  obtain ⟨hi,hs⟩ := (he.out 2 1).mp (And.intro hq h)
  refine ⟨(Module.Projective.iff_split_of_projective q hq).mpr hs,?_⟩
  apply _root_.subsingleton_of_forall_eq 0
  intro x
  have hz : H1Cotangent.δ K R S x = 0 := by
    apply hi
    rw [map_zero]
    exact (H1Cotangent.exact_δ_mapBaseChange K R S _).mpr ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := (H1Cotangent.exact_map_δ K R S _).mp hz
  rw [Subsingleton.elim y 0,map_zero]

end SharpPeriods.GenericSmooth
