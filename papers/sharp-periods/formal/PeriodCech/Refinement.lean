module

public import PeriodCech.Commute
public import PeriodCech.Column

@[expose] public section

/-!
# Canonical maps between arbitrarily realized intersections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {m l k n : ℕ}
  {U : Cover X m} {V : Cover X l} {A : Set X}
  {D : Diagram.System (shape m)} {E : Diagram.System (shape l)}

/-- Choose a containing chart for every chart of the finer
cover. The index map need not preserve the order or be injective. -/
structure Refinement (U : Cover X m) (V : Cover X l) where
  chart : Fin m → Fin l
  sub : ∀ a, U.opens a ⊆ V.opens (chart a)

namespace Refinement

variable (F : Refinement U V) (P : U.Atlas A D) (Q : V.Atlas A E)

abbrev target (j : Index m) := Change.target F.chart j
abbrev weight (j : Index m) := Change.weight F.chart j

theorem contains (j : Index m) : U.intersection A j ⊆ V.intersection A (F.target j) := by
  intro x hx v hv
  rw [Change.set_target] at hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  have hh : U.part A a ⊆ V.part A (Change.place F.chart a) := by
    refine Fin.cases ?_ (fun c => ?_) a
    · simp [Cover.part]
    simpa [Cover.part] using F.sub c
  exact hh (hx a ha)

theorem lifts (j : Index m) (x : D.X j) : ∃ y, Q.map (F.target j) y = P.map j x := by
  change P.map j x ∈ range (Q.map _)
  rw [Q.image]
  apply F.contains
  rw [← P.image]
  exact mem_range_self _

def link (j : Index m) : C(D.X j,E.X (F.target j)) where
  toFun x := (F.lifts P Q j x).choose
  continuous_toFun := by
    apply (Q.embedding _).continuous_iff.mpr
    have he : (Q.map _) ∘ (fun x => (F.lifts P Q j x).choose) = P.map j :=
      funext (fun x => (F.lifts P Q j x).choose_spec)
    rw [he]
    exact (P.map j).continuous

theorem comm (j : Index m) : (Q.map _).comp (F.link P Q j) = P.map j :=
  ContinuousMap.ext (fun x => (F.lifts P Q j x).choose_spec)

theorem mapping_link (n : ℕ) (j : Index m) (x : Chain (D.X j) n) :
    Q.column _ n (mapping (F.link P Q j) n x) = P.column j n x := by
  rw [Cover.Atlas.column,← mapping_comp,F.comm]; rfl

end Refinement
end SharpPeriods.Cech
