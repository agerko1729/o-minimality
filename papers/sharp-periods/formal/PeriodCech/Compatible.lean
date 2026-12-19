module

public import PeriodCech.Pair
public import PeriodDiagram.Forms

@[expose] public section

/-!
# Semialgebraic refinement maps and tangent compatibility
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN MeasureTheory Filter

namespace Refinement

variable {X : Type} [TopologicalSpace X] {a b m l k n N : ℕ}
  {U : Cover X m} {V : Cover X l} {A : Set X}
  {D : Diagram.Bundle (shape m) (RealSpace a)} {E : Diagram.Bundle (shape l) (RealSpace b)}
  {t : RealSpace a} {s : RealSpace b}
  (F : Refinement U V) (P : U.Atlas A (D.fiber t)) (Q : V.Atlas A (E.fiber s))
  (C : Diagram.Coordinates D) (M : Diagram.Coordinates E)

def Maps := ∀ j, ∃ d, Diagram.Graph d 0 (C.place t j) ((M.place s (F.target j)) ∘ F.link P Q j)

variable {F P Q C M}

theorem Maps.tame (h : F.Maps P Q C M) {j : Index m} {σ : Simp ((D.fiber t).X j) n}
    (hσ : σ ∈ tame (C.place t j) n) :
    (F.link P Q j).comp σ ∈ tame (M.place s (F.target j)) n := by
  rw [← C.tame_eq] at hσ
  rw [← M.tame_eq]
  obtain ⟨u,hu⟩ := hσ
  obtain ⟨v,hv⟩ := h j
  let r := 4+u+v+10^(n+M.dim (F.target j)+C.dim j)
  have hle : 4+u+v ≤ r := Nat.le_add_right ..
  let _ : Fact (4 ≤ r) := ⟨by omega⟩
  have hs : Diagram.Graph r 0 Diagram.tail ((C.place t j).comp σ) := Diagram.Graph.bound hu (by omega)
  have hh := hs.post (hv.bound (show v ≤ r by omega)) (f := σ) (fun _ => rfl)
    (C.place_inj _ _) (show 10^(n+M.dim (F.target j)+C.dim j) ≤ r from Nat.le_add_left ..)
  exact ⟨_,Diagram.Graph.flatten.mpr hh⟩

theorem Maps.forward (h : F.Maps P Q C M) {x : (D.fiber t).Total} (hx : C.Tame t x) :
    M.Tame s (F.forward P Q x) := F.supports P Q (fun _ _ _ hu => h.tame hu) hx

variable (F P Q)

/-- On each fine intersection, compare its form with the signed
restriction of the coarse form, up to a fine total differential. -/
structure Compatible (k : ℕ) (ω : Diagram.Forms C) (η : Diagram.Forms M)
    (θ : Diagram.Forms C) : Prop where
  maps : F.Maps P Q C M
  first : ω.Smooth t k
  second : η.Smooth s k
  primitive : 0 < k → θ.Smooth t k.pred
  identity : ∀ n j, n+level j = k → ∀ (g : RealSpace n → (D.fiber t).X j) x,
    ContDiffAt ℝ ⊤ ((C.place t j) ∘ g) x →
    (∀ i e, ContDiffAt ℝ ⊤ ((C.place t i) ∘ (D.map i j e t) ∘ g) x) →
    ContDiffAt ℝ ⊤ ((M.place s (F.target j)) ∘ F.link P Q j ∘ g) x →
    density ((C.place t j) ∘ g) (ω.field t n j) x -
      F.weight j * density ((M.place s (F.target j)) ∘ F.link P Q j ∘ g) (η.field s n (F.target j)) x =
      θ.pull t n j g x

end Refinement
end SharpPeriods.Cech
