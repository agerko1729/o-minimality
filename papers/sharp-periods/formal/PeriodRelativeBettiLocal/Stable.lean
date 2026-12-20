module

public import PeriodRelativeBetti.Restriction
public import PeriodRelativeBetti.Transport

@[expose] public section

/-!
# Homological criteria for the intrinsic relative Betti local system
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Local

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter TopologicalSpace Cycles.Transport unitInterval

variable {P Q : TopPair.{0}} (k : ℕ) (f : P ⟶ Q)

theorem complex_iso (h : IsIso ((integral k).map f)) : IsIso ((singular k).map f) := by
  let _ := h
  have he := (change k).hom.naturality f
  exact IsIso.of_isIso_fac_left (hh := inferInstanceAs (IsIso (extend.map ((integral k).map f) ≫
    (change k).hom.app Q))) he.symm

theorem bijective_pull (h : IsIso ((integral k).map f)) : Function.Bijective (pull k f) := by
  let _ := complex_iso k f h
  exact ((asIso ((singular k).map f)).toLinearEquiv.dualMap).bijective

theorem lattice_pull (h : IsIso ((integral k).map f)) (v : Cohomology Q k) :
    pull k f v ∈ lattice P k ↔ v ∈ lattice Q k := by
  refine ⟨fun hp y => ?_,integral_pull k f⟩
  obtain ⟨x,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp h).2 y
  rw [inc_natural]
  exact hp x

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)

/-- Integral homology is unchanged by every fiber inclusion over
a basis of opens and by every inclusion along a path. -/
structure Invariant : Prop where
  tubes : ∀ (x : S) (W : Set S), W ∈ 𝓝 x → ∃ U : Opens S, x ∈ U ∧ (U : Set S) ⊆ W ∧
    ∀ y (hy : y ∈ U) k, IsIso ((integral k).map (F.insert hy))
  paths : ∀ {s t : S} (γ : Path s t) (i : I) k, IsIso ((integral k).map (F.bundle.includeAt γ i rfl))

/-- Both criteria act on exactly the same intrinsic sheaf and
pairings of actual chains. -/
def Stable := F.Trivializes ∨ Invariant F

theorem of_product {F : Family S X} (h : F.Trivializes) : Stable F := .inl h

theorem Invariant.stable {F : Family S X} (h : Invariant F) : Stable F := .inr h

theorem basis (h : Stable F) (hS : Contracts S) (x : S) (A : Set S) (hA : A ∈ 𝓝 x) :
    ∃ (U : Opens S) (hx : x ∈ U), (U : Set S) ⊆ A ∧ ∀ k, Function.Bijective (pull k (F.insert hx)) := by
  rcases h with h | h
  · exact F.basis h hS x A hA
  obtain ⟨U,hx,hu,hi⟩ := h.tubes x A hA
  exact ⟨U,hx,hu,fun k => bijective_pull k _ (hi x hx k)⟩

end SharpPeriods.RelativeBetti.Local
