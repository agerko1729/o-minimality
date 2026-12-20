module

public import PeriodSaitoExact.Rational

@[expose] public section

/-!
# Weight and Hodge degree comparisons for injections and surjections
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
variable (W : Flag ℂ V) (U : Flag ℂ E)

omit [FiniteDimensional ℂ E] in
theorem dimension_map (A : Submodule ℂ V) (e : Injective f) : dim (A.map f)=dim A := by
  rw [KashiwaraNumbers.nullity,LinearMap.ker_eq_bot.mpr e,inf_bot_eq]
  simp [dim]

theorem subrank (q : ∀ k,MapsTo f (W k) (U k)) (e : Injective f) (k : ℤ) :
    rank W ⊤ k≤rank U f.range k ∧ (rank U f.range k≤rank W ⊤ k → (U k).comap f=W k) := by
  have p : (W k).map f≤f.range⊓U k := le_inf (by rw [←Submodule.map_top];exact Submodule.map_mono le_top)
    (Submodule.map_le_iff_le_comap.mpr (q k))
  have m := mono p
  unfold rank
  rw [top_inf_eq,← dimension_map f _ e]
  refine ⟨m,fun b => le_antisymm ?_ (q k)⟩
  intro y hy
  obtain ⟨x,hx,t⟩ := (equality p b).ge (show f y∈f.range⊓U k from ⟨⟨y,rfl⟩,hy⟩)
  exact e t ▸ hx

theorem factorrank (q : ∀ k,MapsTo f (W k) (U k)) (k : ℤ) :
    rank W ⊤ k-rank U ⊤ k≤rank W f.ker k ∧
    (rank W f.ker k≤rank W ⊤ k-rank U ⊤ k → (W k).map f=U k) := by
  have p : (W k).map f≤U k := Submodule.map_le_iff_le_comap.mpr (q k)
  have m := mono p
  have n := KashiwaraNumbers.nullity f (W k)
  rw [inf_comm] at n
  simp only [rank,top_inf_eq]
  exact ⟨by omega,fun t => equality p (by omega)⟩

omit [FiniteDimensional ℂ E] in
theorem sub_ends (w : Bounded W) (e : Injective f) : Ends (rank W ⊤) (dim f.range) := by
  rw [←Submodule.map_top,dimension_map f _ e]
  exact bounded w _

omit [FiniteDimensional ℂ E] in
theorem factor_ends (w : Bounded W) (u : Bounded U) (e : Surjective f) :
    Ends (fun k => rank W ⊤ k-rank U ⊤ k) (dim f.ker) := by
  have n := KashiwaraNumbers.nullity f ⊤
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr e,top_inf_eq] at n
  convert (bounded w ⊤).sub (bounded u ⊤) using 1
  omega


end SharpPeriods.SaitoExact
