module

public import PeriodWeightRetractions.Rational

@[expose] public section

/-!
# A countable partition into closed sets on a locally connected domain
-/

noncomputable section

namespace SharpPeriods.WeightRetractions

open Function Filter Set DeligneGeometry
open scoped Classical Topology
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]


variable {X I : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [LocallyConnectedSpace X] [Countable I] (f : X → I)
  (h : ∀i,IsClosed {x | f x=i})
include h

/-- Apply the Baire theorem to the closed complement of all the interiors. -/
theorem open_fibers (i : I) : IsOpen {x | f x=i} := by
  let F (j) := {x | f x=j}
  let K := (⋃j,interior (F j))ᶜ
  have s : IsClosed K := (isOpen_iUnion fun j => isOpen_interior).isClosed_compl
  have empty : ∀x,x∉K := by
    intro a r
    have := s.locallyCompactSpace
    have : Nonempty K := ⟨⟨a,r⟩⟩
    let G (j) : Set K := Subtype.val ⁻¹' F j
    have t : ⋃ j,G j=univ := eq_univ_of_forall fun x => mem_iUnion_of_mem (f x.val) rfl
    obtain ⟨j,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
      (fun j => (h j).preimage continuous_subtype_val) t
    obtain ⟨B,b,v⟩ := isOpen_induced_iff.mp (isOpen_interior (s:=G j))
    have y : x.val∈B := by change x∈Subtype.val ⁻¹' B;rw [v];exact hx
    have w : ∀z∈K,z∈B → f z=j := by
      intro z p q
      exact (show (⟨z,p⟩:K)∈G j from interior_subset (v ▸ q))
    let A := connectedComponentIn B x.val
    have e : x.val∈A := mem_connectedComponentIn y
    have all : A⊆F j := by
      intro z hz
      by_contra u
      let k := f z
      have split : A⊆(F k)ᶜ ∪ interior (F k) := by
        intro d hd
        by_cases a : f d=k
        · right
          have o : d∉K := fun t => u (a.symm.trans (w d t (connectedComponentIn_subset _ _ hd)))
          obtain ⟨l,g⟩ := mem_iUnion.mp (not_not.mp o)
          rwa [show l=k from (show f d=l from (show d∈F l from interior_subset g)).symm.trans a] at g
        left;exact a
      have dis : Disjoint (F k)ᶜ (interior (F k)) := disjoint_left.mpr fun _ m n => m (interior_subset n)
      have init : x.val∈(F k)ᶜ := fun q => u (q.symm.trans (w _ x.prop y))
      exact (IsPreconnected.subset_left_of_subset_union (h k).isOpen_compl isOpen_interior dis split
        ⟨x.val,e,init⟩ isPreconnected_connectedComponentIn hz) rfl
    exact x.prop (mem_iUnion_of_mem j (interior_maximal all b.connectedComponentIn e))
  apply isOpen_iff_mem_nhds.mpr
  intro x e
  obtain ⟨j,u⟩ := mem_iUnion.mp (not_not.mp (empty x))
  rw [show j=i from (show f x=j from (show x∈F j from interior_subset u)).symm.trans e] at u
  exact mem_interior_iff_mem_nhds.mp u

theorem constant [PreconnectedSpace X] (x y : X) : f x=f y :=
  isPreconnected_univ.subset_isClopen ⟨h (f y),open_fibers f h (f y)⟩ ⟨y,mem_univ _,rfl⟩ (mem_univ x)


end SharpPeriods.WeightRetractions
