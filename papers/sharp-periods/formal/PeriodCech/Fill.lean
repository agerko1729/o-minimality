module

public import PeriodCech.Augment

@[expose] public section

/-!
# Finite horizontal fillings on compatible chart intersections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m n : ℕ} {U : Cover X m} {A : Set X}
  {D : Diagram.System (shape m)} (T : U.Atlas A D) (z : D.Layer n)

def support := Finset.univ.biUnion (fun i : Index m => (T.column i n (z i)).support)

theorem support_iff (σ : Simp X n) : σ ∈ T.support z ↔ ∃ i, T.read z σ i ≠ 0 := by
  simp [support,read,Finsupp.mem_support_iff]

/-- Choose vertex zero for any simplex in the relative part.
Off that part choose a vertex containing the whole simplex. -/
def pivot (σ : Simp X n) : Vertex m :=
  if σ ∈ within A n then 0 else
    if h : ∃ i, T.read z σ i ≠ 0 then (active h.choose).choose else 0

theorem available {σ : Simp X n} (h : ∃ i, T.read z σ i ≠ 0) :
    σ ∈ within (U.part A (T.pivot z σ)) n := by
  by_cases ha : σ ∈ within A n
  · simp only [pivot,ha,ite_true,Cover.part,Fin.cons_zero]
  rw [pivot,ite_eq_right ha,dite_eq_left h]
  exact fun x => T.kept h.choose_spec x _ (active h.choose).choose_spec.1

def lifted (i : Index m) : Chain X n :=
  Finsupp.onFinset (T.support z) (fun σ => liftRow (T.pivot z σ) (T.read z σ) i) (fun σ h => by
    obtain ⟨j,hj,_⟩ := liftRow_support h
    exact (T.support_iff z σ).mpr ⟨j,hj⟩)

theorem lifted_within (i : Index m) : T.lifted z i ∈ supports (within (U.intersection A i) n) := by
  intro σ hσ
  obtain ⟨j,hj,_,he⟩ := liftRow_support (u := T.read z σ) (p := T.pivot z σ)
    (Finsupp.mem_support_iff.mp hσ)
  intro x a ha
  rw [he,Finset.mem_insert] at ha
  rcases ha with rfl|ha
  · exact T.available z ⟨j,hj⟩ x
  exact T.kept hj x _ ha

theorem lift_exists (i : Index m) : ∃ v, T.column i n v = T.lifted z i := by
  have h := T.lifted_within z i
  rw [← T.column_range] at h
  exact h

def fillRow : D.Layer n := fun i => (T.lift_exists z i).choose

theorem read_fill (σ : Simp X n) : T.read (T.fillRow z) σ = liftRow (T.pivot z σ) (T.read z σ) := by
  funext i
  have he := (T.lift_exists z i).choose_spec
  exact DFunLike.congr_fun he σ

end Cover.Atlas
end SharpPeriods.Cech
