module

public import PeriodFiltrationDegree.Hodge
public import PeriodKashiwaraNumbers.Conjugate

@[expose] public section

/-!
# A numerical characterization of mixed Hodge substructures
-/

noncomputable section

namespace SharpPeriods.FiltrationDegree

open Set Function Module
open KashiwaraGlue (Flag Bounded)
open KashiwaraNumbers (dim jump dimension)
open scoped BigOperators Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {M W : Flag ℂ V} {A B C D : Submodule ℂ V}
open MixedSubobjects (System)
open KashiwaraLimit (restrict)
open KashiwaraNumbers (value)
variable (H : System V) (A : Submodule ℂ V) (t : H.X.Finite)


def score := weight H.M A+hodge H A false+hodge H A true

include t in
theorem criterion : 0≤score H A ∧ (H.Sub A ↔ score H A=0) := by
  obtain ⟨J,j⟩ := range_of H.bounded
  have v : score H A=∑ k∈J,excess H A k := by
    simp only [excess,Finset.sum_add_distrib,score,hodge_sum H A t j,weight_sum j]
    omega
  have g := gap H A t
  rw [v]
  refine ⟨Finset.sum_nonneg (fun k _ => (g k).1),fun b => Finset.sum_eq_zero ?_,fun x k => ?_⟩
  · exact fun k _ => le_antisymm ((g k).2.mpr (b k)) (g k).1
  apply (g k).2.mp
  by_cases u : k∈J
  · rw [←x];exact Finset.single_le_sum (fun i _ => (g i).1) u
  have r (s) : rowRank H A s k=fun _ => 0 := by
    ext p;rw [ranks,delta,rank,rank,j k u,sub_self]
  simp only [excess,r,degree_zero,delta,rank,j k u,sub_self,mul_zero,add_zero,le_refl]

open MixedSubobjects (ofMixed)
open DeligneGeometry (Mixed)
variable {L : Set V} (Z : Mixed L)
theorem rational (u : RationalHodge.Rational L A) :
    score (ofMixed Z) A=weight Z.W A+2*weight (reverse Z.F) A := by
  have j : rank (reverse ((ofMixed Z).F true)) A=rank (reverse Z.F) A := by
    ext i
    unfold rank reverse
    rw [inf_comm A,inf_comm A]
    exact KashiwaraNumbers.bar_dim Z.full A _ u
  change weight Z.W A+weight (reverse Z.F) A+degree _=_
  rw [j]
  unfold weight
  omega

structure Claims : Prop where
  complex : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (H : System V) (A : Submodule ℂ V),
    H.X.Finite → 0≤score H A ∧ (H.Sub A ↔ score H A=0)
  rational : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {L : Set V}
    (Z : Mixed L) (A : Submodule ℂ V),RationalHodge.Rational L A →
    0≤weight Z.W A+2*weight (reverse Z.F) A ∧
    ((ofMixed Z).Sub A ↔ weight Z.W A+2*weight (reverse Z.F) A=0)

theorem verified : Claims := ⟨@criterion,fun Z A u => by
  rw [←rational A Z u]
  exact criterion _ A (MixedSubobjects.finite Z)⟩


end SharpPeriods.FiltrationDegree
