module

public import PeriodReducible.Members
public import PeriodAffineDescent

@[expose] public section

/-!
# The members and open intersections of a relative diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Cech Cech.Change FormalComparison.Pair AffineDescent

open scoped Classical

variable {X : Scheme.{0}} {l m : ℕ}

abbrev role (i : Index m) := (point i).1
abbrev names (i : Index m) := (point i).2.val

theorem relative (i : Index m) : 0 ∈ setAt i ↔ role i = 1 := by
  have h := mem_zero (point i)
  rwa [← slots_node,node_point] at h

theorem chart (i : Index m) (b : Fin m) : b.succ ∈ setAt i ↔ b ∈ names i := by
  have h := mem_next (point i) b
  rwa [← slots_node,node_point] at h

abbrev Opens (X : Scheme.{0}) (m : ℕ) := Fin m → X.Opens

variable (U : Opens X m)

def on (i : Index m) := (names i).inf U

theorem restrict {i j : Index m} (h : AlgebraicPairs.Le i j) : on U j ≤ on U i := by
  exact Finset.le_inf fun a ha => Finset.inf_le ((above h).2 ha)

theorem add_role (a : Fin m) (i : Index m) : role (addVertex a.succ i) = role i := by
  have h : role (addVertex a.succ i) = 1 ↔ role i = 1 := by
    simp [← relative,set_addVertex,Ne.symm (Fin.succ_ne_zero a)]
  omega

theorem add_names (a : Fin m) (i : Index m) : names (addVertex a.succ i) = insert a (names i) := by
  ext b
  simp [← chart,set_addVertex]

theorem add_on (a : Fin m) (i : Index m) : on U (addVertex a.succ i) = U a ⊓ on U i := by
  rw [on,add_names,Finset.inf_insert]
  rfl

variable (a : Fin l → Fin m)

theorem target_role (i : Index l) : role (target a i) = role i := by
  have h : role (target a i) = 1 ↔ role i = 1 := by
    simp [← relative,Finset.mem_image]
  omega

theorem target_names (i : Index l) : names (target a i) = (names i).image a := by
  ext t
  simp only [← chart,set_target,Finset.mem_image]
  constructor
  · rintro ⟨v,hv,he⟩
    have hn : v ≠ 0 := by rintro rfl;simpa using he.symm
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hn
    exact ⟨j,hv,Fin.succ_injective _ (by simpa using he)⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨_,hj,at_chart a j⟩

theorem target_on (i : Index l) : on U (target a i) = on (U ∘ a) i := by
  rw [on,target_names,Finset.inf_image]
  rfl

end SharpPeriods.GenericCover
