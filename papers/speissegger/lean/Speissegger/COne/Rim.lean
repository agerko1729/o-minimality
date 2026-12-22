module

public import Speissegger.COne.TangentTests
public import Speissegger.COne.Towers
public import DulacOmin.FamiliesPresented

@[expose] public section

/-!
# Uniform seam edges from a labelled partition

Only definability of the sets and of the physical field is
used. A separate presentation of the velocity directions is
unnecessary. Extra labels can be chosen independently of the
parameters of each trajectory.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {A B : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {L : Set Atom} {V : A × Plane → Plane} {S : Set (B × Plane)}

theorem rim_cover (ht : Tests L) (hV : DefMap L univ V)
    (hr : ∀ a, Regular (fun z => V (a,z))) (hS : Definable L S) :
    ∃ (n : ℕ) (E : Monotone.Tests L V), ∀ a b,
      ∃ (l : E.label.X) (e : Fin n → Set Plane),
        (∀ i, Cuts.Edge (fun z => V (a,z)) (E.points a l) (e i)) ∧
        ∀ z ∈ Geometry.rim (sliceAt S b), ∃ i, z ∈ e i := by
  classical
  let R := {w : (A × B) × Plane |
    w.2 ∈ Geometry.rim (sliceAt S w.1.2) ∧ (labelled V w).1 ≠ 0}
  have hR : Definable L R := by
    let p := DefMap.var (T := L) (X := (A × B) × Plane)
    exact ((p.fst.snd.pair p.snd).test (hS.inter (interior_definable hS).compl)).inter
      ((labelled_definable hV).fst.test .origin).compl
  have hT (p : A × B) : (sliceAt (towers R) p).Finite := by
    apply towers_finite ht hR p
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hi : sliceAt R p ⊆ sliceAt S p.2 := fun _ h => h.1.1
    exact (interior_subset hx).1.2 (interior_mono hi hx)
  obtain ⟨P⟩ := pieces ht (towers_definable hR)
  let _ := P.finite
  obtain ⟨D⟩ := bands ht (labelled_definable hV) (ground_definable hR) (ground_finite ht hR)
  let E := D.tests hV
  let J := Unit ⊕ P.Index ⊕ D.Index
  let _ := Fintype.ofFinite J
  let φ := Fintype.equivFin J
  refine ⟨Fintype.card J,E,fun a b => ?_⟩
  let U : J → Set Plane := fun j =>
    match j with
    | .inl _ => {x | (V (a,x)).1 = 0}
    | .inr (.inl i) => {x | ((a,b),x.1) ∈ P.piece i}
    | .inr (.inr i) => D.arc i (a,b)
  have hedge (j) : Cuts.Edge (fun z => V (a,z)) (E.points a b) (U j) := by
    rcases j with _ | (i | i)
    · intro u s t hu
      exact .inl fun z hz _ _ => ((hu z hz.1).2 hz.2).elim
    · have hi : (sliceAt (P.piece i) (a,b)).Subsingleton :=
        (hT (a,b)).countable.isTotallyDisconnected _ (fun _ h => (P.cover _).mpr ⟨i,h⟩) (P.conn i _)
      intro u r s hu
      exact vertical_edge (hr a) (D := U (.inr (.inl i))) (fun _ hx _ hy => hi hx hy) hu
    intro u r s hu
    exact D.edge hV hr (fun _ h => h.1.2) i a b hu
  have hcov (z) (hz : z ∈ Geometry.rim (sliceAt S b)) : ∃ j, z ∈ U j := by
    by_cases he : (V (a,z)).1 = 0
    · exact ⟨.inl (),he⟩
    by_cases hh : ((a,b),z.1) ∈ towers R
    · obtain ⟨i,hi⟩ := (P.cover _).mp hh
      exact ⟨.inr (.inl i),hi⟩
    have h : z ∈ sliceAt (ground R) (a,b) := ⟨⟨hz,he⟩,hh⟩
    rw [D.union] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨.inr (.inr i),hi⟩
  refine ⟨b,U ∘ φ.symm,fun i => hedge _,fun z hz => ?_⟩
  obtain ⟨j,hj⟩ := hcov z hz
  exact ⟨φ j,by simpa using hj⟩

theorem presented_edges {I : Type} {S : I → Set Plane} (ht : Tests L) (hV : DefMap L univ V)
    (hr : ∀ a, Regular (fun z => V (a,z))) (hS : Projection.Presented S) :
    ∃ (n : ℕ) (E : Monotone.Tests L V), ∀ a i,
      ∃ (l : E.label.X) (e : Fin n → Set Plane),
        (∀ j, Cuts.Edge (fun z => V (a,z)) (E.points a l) (e j)) ∧
        ∀ z ∈ Geometry.rim (S i), ∃ j, z ∈ e j := by
  obtain ⟨Q⟩ := presented_labelled (component_theorem ht) hS
  obtain ⟨n,E,hE⟩ := rim_cover ht hV hr Q.definable
  refine ⟨n,E,fun a i => ?_⟩
  have he : sliceAt Q.family (Q.value i) = S i := ext fun z => Q.exact_at i z
  rw [← he]
  exact hE a _

end Speissegger.COne
