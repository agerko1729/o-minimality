module

public import PeriodHodgeIncidence.Minors

@[expose] public section

/-!
# A linear map respects two holomorphic subbundles everywhere or on a countable set
-/

noncomputable section

namespace SharpPeriods.HodgeIncidence

open Set Function Filter Matrix
open Hodge (Vec)
open scoped Classical Topology
set_option autoImplicit false
variable {a b n : ℕ} {D : Set ℂ}

open Module (finrank finBasis)
abbrev Families (a : ℕ) := ℂ → Submodule ℂ (Vec a)
variable (D) (U : Families a)
def sections (z : ℂ) : Submodule ℂ (Vec a) where
  carrier := {x | ∃f,AnalyticOnNhd ℂ f D ∧ (∀w∈D,f w∈U w) ∧ f z=x}
  zero_mem' := ⟨fun _ => 0,analyticOnNhd_const,fun w _ => (U w).zero_mem,rfl⟩
  add_mem' := by
    rintro _ _ ⟨x,h,g,rfl⟩ ⟨y,s,t,rfl⟩
    exact ⟨x+y,h.add s,fun w i => (U w).add_mem (g w i) (t w i),rfl⟩
  smul_mem' := by
    rintro r _ ⟨x,h,g,rfl⟩
    exact ⟨fun z => r • x z,(show AnalyticOnNhd ℂ (fun _ => r) D from analyticOnNhd_const).smul h,fun w i => (U w).smul_mem _ (g w i),rfl⟩

structure Bundle : Prop where
  spans : ∀z∈D,U z≤sections D U z
  rank : ∀z∈D,∀w∈D,finrank ℂ (U z)=finrank ℂ (U w)

variable {D U} (h : Bundle D U) (d : IsPreconnected D)
include h d
theorem Bundle.outside {z : ℂ} (s : z∈D) {v : ℂ → Vec a} (j : AnalyticOnNhd ℂ v D) (k : v z∉U z) :
    {w∈D | v w∈U w}.Countable := by
  let n := finrank ℂ (U z)
  let B := finBasis ℂ (U z)
  choose f l t e using fun i => h.spans z s (B i).prop
  let A (y) : Fin (n+1) → Vec a := Fin.cons (v y) (fun i => f i y)
  have g : ∀i,AnalyticOnNhd ℂ (fun w => A w i) D := Fin.cases j l
  have u : LinearIndependent ℂ (A z) := by
    have r : (fun i => f i z)=(U z).subtype ∘ B := funext e
    apply (r.symm ▸ B.linearIndependent.map' _ (U z).ker_subtype).finCons
    exact fun b => k ((Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact t i z s)) b)
  apply (dependent A g d s u).mono
  rintro y ⟨p,q⟩
  refine ⟨p,fun v' => ?_⟩
  have b : ∀i,A y i∈U y := Fin.cases q fun i => t i y p
  let m (i) : U y := ⟨A y i,b i⟩
  have w : LinearIndependent ℂ m := LinearIndependent.of_comp (U y).subtype v'
  have x := w.fintype_card_le_finrank
  rw [Fintype.card_fin,h.rank y p z s] at x
  exact Nat.not_succ_le_self n x

theorem dichotomy {V : Families b} (i : Bundle D V) (f : Vec a →ₗ[ℂ] Vec b) :
    (∀z∈D,MapsTo f (U z) (V z)) ∨ {w∈D | MapsTo f (U w) (V w)}.Countable := by
  by_cases g : ∀z∈D,MapsTo f (U z) (V z)
  · exact Or.inl g
  unfold MapsTo at g
  push Not at g
  obtain ⟨z,s,x,t,j⟩ := g
  obtain ⟨v,k,l,rfl⟩ := h.spans z s t
  have n : AnalyticOnNhd ℂ (f ∘ v) D := fun w p => (f.toContinuousLinearMap.analyticAt _).comp (k w p)
  right
  apply (i.outside d s n j).mono
  exact fun w t => ⟨t.1,t.2 (l w t.1)⟩


end SharpPeriods.HodgeIncidence
