module

public import PeriodMixedStalks.Tests
public import PeriodMixedStalks.Free

@[expose] public section

/-!
# Flat images intersect split flags at complex stalks
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles
variable {S : Schemes.Space} {M N : S.left.Modules} (f : M ⟶ N) (X Y : Part N)
  (s : S.left)

abbrev step (X : Part M) := image X.i s

theorem split_step : Nonempty (Test (step s X)) := by
  obtain ⟨r,hr⟩ := X.split s
  exact ⟨retract _ r hr⟩

variable {R V : Type} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]

def Decomposed (P : Submodule R V) : Prop := Module.Free R P ∧ Module.Free R (V ⧸ P)

section Three
variable [Module.Finite R V] [Module.Free R V] (P A B C : Submodule R V)

def Modulo (v : V) := ∃ w ∈ P, v-w ∈ radical R V

theorem three (ha : Nonempty (Test A)) (hb : Nonempty (Test B)) (hc : Nonempty (Test C))
    (e : P ≤ A ⊓ B ⊓ C) (h : ∀ v, Modulo A v → Modulo B v → Modulo C v → Modulo P v) :
    P = A ⊓ B ⊓ C ∧ Decomposed P := by
  let Z : Fin 3 → Submodule R V := ![A,B,C]
  have ht (i) : Nonempty (Test (Z i)) := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have he : (⨅ i,Z i) = A ⊓ B ⊓ C := by
    apply le_antisymm
    · exact le_inf (le_inf (iInf_le Z 0) (iInf_le Z 1)) (iInf_le Z 2)
    refine le_iInf fun i => ?_
    fin_cases i
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right
  rw [← he] at e ⊢
  exact intersect_free P Z (fun i => (ht i).some) (fun i => e.trans (iInf_le Z i))
    (fun v hv => h v (hv 0) (hv 1) (hv 2))

end Three

variable [Smooth S.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] (x : Schemes.Point S)
  {F : Connection M} {G : Connection N} (hf : RationalMorphism.Flat G F f)
include hf in
theorem split_image : Nonempty (Test (image f (Schemes.origin x))) := by
  let _ : Module.Free (ring x) (Cokernel f (Schemes.origin x)) := free_cokernel hf x
  exact free_test _

end SharpPeriods.MixedStalks
