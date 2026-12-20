module

public import PeriodMonodromyDegree.Embedding
public import PeriodMonodromyDegree.Quotient
public import PeriodFiltrationDegree.Theorem

@[expose] public section

/-!
# Admissible limits restrict to rational subspaces with the expected Hodge ranks
-/

noncomputable section

namespace SharpPeriods.MonodromyDegree

open Set Function Module
open KashiwaraGlue (Flag Bounded)
open KashiwaraNumbers (dim jump dimension)
open scoped BigOperators Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {M W : Flag ℂ V} {A B C D : Submodule ℂ V}
open FiltrationDegree (rank weight delta degree Ends mono equality)
open KashiwaraGlue (Relative stable_power move_power represent by_sub)
variable (W M : Flag ℂ V) (A : Submodule ℂ V)
variable {W M A} {N : End ℂ V} (h : Relative N W M) (q : MapsTo N A A)
local notation "X" => layer W M A
local notation "μ" => mixedRank W M A


open FiltrationDegree (reverse reverse_bounded)
open MixedSubobjects (ofMixed)
open DeligneGeometry (Mixed)
variable {L : Set V} (Z : Mixed L) (g : Relative N W Z.W)

def Inherits (N : End ℂ V) (W : Flag ℂ V) (Z : Mixed L) (A : Submodule ℂ V) :=
  Exact N W Z.W A ∧ (ofMixed Z).Sub A ∧ weight W A=weight Z.W A

include g q in
theorem inherit (v : RationalHodge.Rational L A) (r : ℤ → ℤ) (b : Ends r (dim A))
    (j : weight W A+2*degree r≤0) (p : ∀ k,r k≤rank (reverse Z.F) A k) :
    Inherits N W Z A ∧ r=rank (reverse Z.F) A := by
  have c := FiltrationDegree.compare b (FiltrationDegree.bounded (reverse_bounded Z.F Z.down Z.ends) A) p
  have d := (comparison g q).1
  have i := FiltrationDegree.verified.rational Z A v
  change weight (reverse Z.F) A≤degree r ∧ (degree r≤weight (reverse Z.F) A → _) at c
  exact ⟨⟨exact_of_le g q (by omega),i.2.mpr (by omega),by omega⟩,c.2 (by omega)⟩

structure Claims : Prop where
  degree : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {W M : Flag ℂ V} {A : Submodule ℂ V} {N : End ℂ V},Relative N W M → MapsTo N A A →
    weight M A≤weight W A ∧ (weight W A≤weight M A → Exact N W M A)
  limit : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {W : Flag ℂ V} {A : Submodule ℂ V} {N : End ℂ V} {L : Set V} (Z : Mixed L),
    Relative N W Z.W → MapsTo N A A → RationalHodge.Rational L A →
    ∀ (r : ℤ → ℤ),Ends r (dim A) → weight W A+2*FiltrationDegree.degree r≤0 →
      (∀ k,r k≤rank (reverse Z.F) A k) → Inherits N W Z A ∧ r=rank (reverse Z.F) A
  sub : ∀ {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    {W M : Flag ℂ V} {N : End ℂ V} {U : End ℂ E} (f : E →ₗ[ℂ] V),Relative N W M →
    Injective f → (∀ x,f (U x)=N (f x)) → Exact N W M f.range →
    Relative U (fun k => (W k).comap f) (fun k => (M k).comap f)
  factor : ∀ {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    {W M : Flag ℂ V} {N : End ℂ V} {U : End ℂ E} (f : V →ₗ[ℂ] E),Relative N W M →
    Surjective f → (∀ x,f (N x)=U (f x)) → Exact N W M f.ker →
    Relative U (fun k => (W k).map f) (fun k => (M k).map f)

theorem verified : Claims :=
  ⟨fun h q => ⟨(comparison h q).1,exact_of_le h q⟩,fun a b c => inherit c a b,
    fun f h => embedding h f,fun f h => quotient h f⟩


end SharpPeriods.MonodromyDegree
