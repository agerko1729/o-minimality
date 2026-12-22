module

public import Speissegger.COne.Edges
public import DulacOmin.FamiliesUnion

@[expose] public section

/-!
# Joint tangency tests for seam pieces

The graph is tested only where its derivative exists and
its tangent is parallel to the field. Auxiliary labels
need not encode regular points of the original partition.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
open DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {A B : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {L : Set Atom} {V : A × Plane → Plane} {S : Set ((A × B) × Plane)}

def labelled (V : A × Plane → Plane) (w : (A × B) × Plane) := V (w.1.1,w.2)

theorem labelled_definable (hV : DefMap L univ V) : DefMap L univ (labelled (B := B) V) := by
  let p := DefMap.var (T := L) (X := (A × B) × Plane)
  exact (p.fst.fst.pair p.snd).map hV

def tangentRel (V : A × Plane → Plane) (F : (A × B) × ℝ → ℝ) :=
  {w : ((A × B) × Plane) × ℝ | w.1.2.2 = F (w.1.1,w.1.2.1) ∧
    (w.1.1,w.1.2.1) ∈ diffSet F ∧ determinant (labelled V) F (w.1.1,w.1.2.1) = 0}

theorem tangentRel_definable {F : (A × B) × ℝ → ℝ} (hV : DefMap L univ V) (hf : DefMap L univ F) :
    Definable L (tangentRel V F) := by
  let p := DefMap.var (T := L) (X := ((A × B) × Plane) × ℝ)
  let x := p.fst.fst.pair p.fst.snd.fst
  exact (equality p.fst.snd.snd (x.map hf)).inter
    ((x.test (diffSet_definable hf)).inter ((x.map (determinant_definable (labelled_definable hV) hf)).test .origin))

def Bands.tests (D : Bands L (labelled V) S) (hV : DefMap L univ V) : Monotone.Tests L V where
  label := space B
  idx := D.Index
  aux _ := space ℝ
  relation i := tangentRel V (D.F i)
  definable i := tangentRel_definable hV (D.defValue i)
  tangent a b i u z t hn hd _ hh := by
    let f := fun x => D.F i ((a,b),x)
    let g := fun s => (u s).1
    have he : u =ᶠ[𝓝 t] path f ∘ g := hh.mono fun _ h => Prod.ext rfl h.1
    have hfst : HasDerivAt g (deriv g t) t := hd.fst.hasDerivAt
    have hf : DifferentiableAt ℝ f (g t) := hh.self_of_nhds.2.1
    have hp : HasDerivAt (path f) (vector f (g t)) (g t) := (hasDerivAt_id' _).prodMk hf.hasDerivAt
    have hv := (hp.scomp t hfst).congr_of_eventuallyEq he
    have ht : det (V (a,path f (g t))) (vector f (g t)) = 0 := hh.self_of_nhds.2.2
    rw [show path f (g t) = u t from he.self_of_nhds.symm] at ht
    obtain ⟨r,hr⟩ := Cuts.parallel_of_det hn ht
    refine ⟨deriv g t * r,?_⟩
    rw [mul_smul,hr]
    exact hv

theorem Bands.edge (D : Bands L (labelled V) S) (hV : DefMap L univ V)
    (hr : ∀ a, Regular (fun z => V (a,z))) (hn : ∀ w ∈ S, (labelled V w).1 ≠ 0)
    (i : D.Index) (a : A) (b : B) :
    Cuts.Edge (fun z => V (a,z)) ((D.tests hV).points a b) (D.arc i (a,b)) := by
  have hn' : ∀ z ∈ D.arc i (a,b), (V (a,z)).1 ≠ 0 := fun z hz => hn _ (D.subset i _ hz)
  rcases D.shape i (a,b) with hu | ⟨hs,htr | hta⟩
  · have hsub : (D.arc i (a,b)).Subsingleton := hu.image _
    intro u r s hm
    exact vertical_edge (hr a) (Z := (D.tests hV).points a b)
      (fun _ hx _ hy => congrArg Prod.fst (hsub hx hy)) hm
  · intro u r s hu
    exact transverse_graph_edge (hr a) (Z := (D.tests hV).points a b) hs hn' htr hu
  have hsub : D.arc i (a,b) ⊆ (D.tests hV).points a b := by
    rintro x ⟨t,ht,rfl⟩
    exact ⟨i,(0 : ℝ),rfl,hs.diff t ht,hta t ht⟩
  intro u r s hu
  exact tangent_graph_edge (hr a) hs hsub hn' hta hu

end Speissegger.COne
