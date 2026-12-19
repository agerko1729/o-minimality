module

public import PeriodContinuation.Patch
public import PeriodGeometry.Atlas

@[expose] public section

/-!
# Global estimates for scalar branches on arbitrary sign domains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set SharpLN.Formula

variable {k j r v b t F D : ℕ} {U : Set (RealSpace k)} {p : RealSpace k → Space j}
  {B : Ordinary j r} {f : RealSpace k → RealSpace (v+v)}
  (A : Horizontal.Atlas B U p t) (Q : Horizontal.Pairing k r v b)

/-- A full cover does not require continuity on the parameter set. -/
theorem atlas (h : Paired B U p Q f) (hq : Q.regular U)
    (hc : U ⊆ ⋃ i, (A.patch i).source) :
    Psi _ (valueGraph U f) (A.regularFormat v) (A.regularDegree b) := by
  let T := fun i => valueGraph (A.patch i).source f
  have he : valueGraph U f = ⋃ i ∈ (Finset.univ : Finset (Fin t)), T i := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hy.1)
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi,hy.2⟩
    · intro hy
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hy
      exact ⟨(A.patch i).source_sub hi.1,hi.2⟩
  rw [he]
  refine union_cost Finset.univ T _ (le_max_left _ _) fun i hi => ?_
  exact (patch (A.patch i) Q h hq).enlarge
    ((Finset.le_sup (f := fun j => (A.patch j).format v) hi).trans (le_max_right _ _)) le_rfl

/-- For a dense cover, only the output has to extend continuously. -/
theorem dense_atlas (h : Paired B U p Q f) (hq : Q.regular U) (hf : ContinuousOn f U)
    (hu : Psi k U F D) : Psi _ (valueGraph U f) (A.format v F) (A.degree b D) := by
  let g := f
  let T := fun i => valueGraph (A.patch i).source g
  let S := ⋃ i ∈ (Finset.univ : Finset (Fin t)), T i
  have hs : S ⊆ valueGraph U g := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact ⟨(A.patch i).source_sub hi.1,hi.2⟩
  have hd : U ⊆ closure (back (Nat.le_add_left k (v+v)) '' S) := by
    refine A.dense.trans (closure_mono ?_)
    rintro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine ⟨Fin.append (g x) x,?_,back_app _ _⟩
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,(mem_valueGraph _ _).mpr ⟨hi,rfl⟩⟩
  have hc : Psi ((v+v)+k) S (A.regularFormat v) (A.regularDegree b) := by
    refine union_cost Finset.univ T _ (le_max_left _ _) fun i hi => ?_
    exact (patch (A.patch i) Q h hq).enlarge
      ((Finset.le_sup (f := fun j => (A.patch j).format v) hi).trans (le_max_right _ _)) le_rfl
  exact dense_graph_cost hf hs hd hc hu

end SharpPeriods.Continuation
