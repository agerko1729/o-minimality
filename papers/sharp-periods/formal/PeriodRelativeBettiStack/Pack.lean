module

public import PeriodRelativeBettiStack.Tower
public import PeriodRelativeBettiResolve.Differential

@[expose] public section

/-!
# Restricting and extending homogeneous chains in the finite stack
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open CategoryTheory Cycles.Chains
namespace Tower
variable {G : Diagram.Shape} {S : Diagram.System G} (D : Tower S) (N : ℕ)

def extract (c : Column G) : D.grid.V →ₗ[ℂ] Chains ((D.fragment N).atCol c) where
  toFun x := x c.1 c.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pack : D.grid.V →ₗ[ℂ] (D.system N).Total :=
  LinearMap.pi fun n => LinearMap.pi fun j => (LinearMap.proj n).comp (D.extract N (slot G N j))

theorem extract_grade {k : ℤ} {x : D.grid.V} (h : x ∈ D.grid.grade k) (c : Column G) :
    D.extract N c x ∈ degree ((D.fragment N).atCol c) (k-Column.level G c) := by
  rw [show k-↑(Column.level G c) = k-↑(G.level c.1)-↑c.2 by unfold Column.level; omega]
  exact h c.1 c.2

theorem pack_grade {k : ℕ} {x : D.grid.V} (h : x ∈ D.grid.grade k) : D.pack N x ∈ (D.system N).grade k := by
  intro n i hi
  change n + Column.level G (slot G N i) ≠ k at hi
  exact D.extract_grade N h _ n (by omega)

theorem pack_zero {k : ℤ} (hk : k < N) {x : D.grid.V} (hx : x ∈ D.grid.grade k) (h : D.pack N x = 0) :
    x = 0 := by
  have hu (c : Column G) : D.extract N c x = 0 := by
    by_cases hc : c.2 < N
    · have hh : D.extract N (slot G N (node G N c hc)) x = 0 :=
        funext fun n => congrFun (congrFun h n) (node G N c hc)
      rwa [slot_node] at hh
    exact (singular _).neg_zero (D.extract_grade N hx c) (by unfold Column.level; omega)
  exact funext fun i => funext fun n => hu (i,n)

theorem injective_slot : Function.Injective (slot G N) := by
  intro i j h
  apply finProdFinEquiv.symm.injective
  have hi := congrArg Prod.fst h
  have hj := congrArg Prod.snd h
  exact Prod.ext hi (Fin.ext hj)

theorem extend_slot {V : Column G → Type} (P : ∀ c, V c → Prop) (q : ∀ c, ∃ z, P c z)
    (a : ∀ j, V (slot G N j)) (ha : ∀ j, P (slot G N j) (a j)) :
    ∃ u : ∀ c, V c, (∀ c, P c (u c)) ∧ ∀ j, u (slot G N j) = a j := by
  have h (c : Column G) : ∃ z, P c z ∧ ∀ j, (slot G N j = c) → HEq (a j) z := by
    by_cases e : c ∈ Set.range (slot G N)
    · obtain ⟨l,rfl⟩ := e
      exact ⟨a l,ha l,fun j he => by rw [injective_slot N he]⟩
    obtain ⟨z,hz⟩ := q c
    exact ⟨z,hz,fun j he => (e ⟨j,he⟩).elim⟩
  choose z hz he using h
  exact ⟨z,hz,fun j => (eq_of_heq (he _ j rfl)).symm⟩

theorem pack_onto {k : ℕ} {z : (D.system N).Total} (h : z ∈ (D.system N).grade k) :
    ∃ x ∈ D.grid.grade k, D.pack N x = z := by
  let Q (c : Column G) := degree ((D.fragment N).atCol c) ((k:ℤ)-G.level c.1-c.2)
  have he (i) : (fun j => z j i) ∈ Q (slot G N i) := fun j hj => h j i (by
    change j + (G.level (slot G N i).1 + (slot G N i).2) ≠ k
    omega)
  obtain ⟨u,hu,he⟩ := extend_slot N (fun i v => v ∈ Q i) (fun _ => ⟨0,Submodule.zero_mem _⟩) _ he
  let x : D.grid.V := fun i n => u (i,n)
  exact ⟨x,fun i n => hu (i,n),funext fun j => funext fun i => congrFun (he i) j⟩

end Tower

end SharpPeriods.Hyperdescent.Stack
