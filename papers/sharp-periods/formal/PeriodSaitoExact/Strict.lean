module

public import PeriodSaitoExact.Natural

@[expose] public section

/-!
# Strictness in the original weights from exactness in the relative weights
-/

noncomputable section

namespace SharpPeriods.SaitoExact

open Set Function Module DeligneGeometry
open KashiwaraGlue (Flag Relative Bounded)
open KashiwaraNumbers (dim)
open MonodromyDegree (Inherits)
open FiltrationDegree (rank weight reverse degree Ends mono equality bounded)
open MixedSubobjects (ofMixed)
open RationalHodge (Rational fractions)
open scoped Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable {L : Set V} {K : Set E} (f : V →ₗ[ℂ] E)


variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {W : Flag ℂ V} {U : Flag ℂ E} (b : Bounded W) (c : Bounded U)
def Strict (W : Flag ℂ V) (U : Flag ℂ E) := ∀ k,(W k).map f=U k⊓f.range

include b c in
theorem strict_iff (u : ∀ k,MapsTo f (W k) (U k)) :
    weight W f.ker+weight U f.range≤weight W ⊤ ∧
    (Strict f W U ↔ weight W f.ker+weight U f.range=weight W ⊤) := by
  let g := fun k => rank W f.ker k+rank U f.range k
  have p (k) : (W k).map f≤U k⊓f.range := le_inf (Submodule.map_le_iff_le_comap.mpr (u k))
    (by rw [←Submodule.map_top];exact Submodule.map_mono le_top)
  have v (k) : rank W ⊤ k≤g k ∧ ((W k).map f=U k⊓f.range ↔ rank W ⊤ k=g k) := by
    have t := KashiwaraNumbers.nullity f (W k)
    have m := mono (p k)
    simp only [g,rank,top_inf_eq,inf_comm f.ker,inf_comm f.range]
    exact ⟨by omega,fun a => by rw [a] at t;omega,fun a => equality (p k) (by omega)⟩
  have r := KashiwaraNumbers.nullity f ⊤
  rw [Submodule.map_top,top_inf_eq] at r
  have t : Ends g (dim (⊤:Submodule ℂ V)) := by
    convert (bounded b f.ker).add (bounded c f.range) using 1
    omega
  have j := FiltrationDegree.compare (bounded b ⊤) t (fun k => (v k).1)
  have f' : degree g=weight W f.ker+weight U f.range :=
    FiltrationDegree.degree_add (bounded b f.ker) (bounded c f.range)
  rw [←f']
  exact ⟨j.1,fun s => congrArg degree (funext (fun k => ((v k).2.mp (s k)).symm)),
    fun e k => (v k).2.mpr (congrFun (j.2 e.ge) k)⟩

omit [FiniteDimensional ℂ E] in
theorem Limit.total {S : Data L} {Z : Mixed L} (z : Limit S Z) : weight Z.W ⊤=weight S.W ⊤ := by
  obtain ⟨i,t⟩ := S.bounded.last
  have m := (FiltrationDegree.verified.rational Z ⊤ (t ▸ S.defined i)).2.mp (ofMixed Z).top
  rw [z.hodge] at m
  have q := S.balance
  omega


end SharpPeriods.SaitoExact
