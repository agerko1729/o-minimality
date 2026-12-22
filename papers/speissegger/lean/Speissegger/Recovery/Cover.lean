module

public import Speissegger.Recovery.Edges
public import DulacOmin.FamiliesScale

@[expose] public section

/-!
# Covering physical monotone passages

Adapted from `DulacOmin/FamiliesPartition.lean` (0BSD).
The index map need cover only fibres with a regular horizontal
velocity somewhere in the permitted region. No definability
of the index set or of the map choosing indices is required.
-/

noncomputable section
open Set Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Interior
open Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A P : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {S : Scalar.System} {L : Set Atom} {V : A × Plane → Plane} {K : Set (A × Plane)}

theorem partition_covers (hc : ComponentTheorem L)
    (hv : DefMap L univ V) (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ)
    (H : Partition S P) (hw : ∀ i, WrittenEntry (defAtoms L) (H.chart i).entry)
    (hdir : PresentedDirections S) (pid : S.Index → A)
    (heq : ∀ a, (fun y => V (pid a,y)) = S.V a)
    (hK : K ⊆ {z | z.2 ∈ Metric.ball 0 1})
    (hi : ∀ a z, (a,z) ∈ K → (V (a,z)).1 ≠ 0 → ∃ b, pid b = a) :
    ∃ E : Monotone.Tests L V, E.Covers (ContinuousLinearMap.fst ℝ ℝ ℝ) K := by
  classical
  obtain ⟨m,D,hedge⟩ := edge_family H hdir pid heq hv ha
  let R := rules H.chart 0
  have hR : ∀ i, Written (defAtoms L) (R i) := written_rules hw
  let B := Monotone.anchor hc hv hR
  let n := H.count * m
  let E := (D.copies H.count).union
    (((Monotone.Tests.singleton L V).copies (2*n+2)).union (B.copies (2*n+1)))
  refine ⟨E,?_⟩
  intro a u t ht hu
  let F := fun y => V (a,y)
  have harc : Cuts.RegularArc F u 0 t := fun s hs => ⟨(hu s hs).1,(hu s hs).2.2⟩
  obtain ⟨q,hq⟩ := hi a (u 0) (hu 0 (left_mem_Icc.mpr ht.le)).2.1
    (harc 0 (left_mem_Icc.mpr ht.le)).2
  have hF : F = S.V q := by simpa only [hq] using heq q
  have he' := hedge q
  rw [hq] at he'
  choose b e he he' using he'
  let Z := (D.copies H.count).points a b
  let φ : Fin H.count × Fin m ≃ Fin n := finProdFinEquiv
  let W := fun i : Fin n => e (φ.symm i).1 (φ.symm i).2
  let C := fun i => interior (H.set (i,q))
  have hS : ∀ j, Cuts.Edge F Z (W j) := by
    intro j
    apply Cuts.Edge.mono (he (φ.symm j).1 (φ.symm j).2)
    rw [show Z = ⋃ i, D.points a (b i) from Monotone.Tests.copies_points ..]
    exact subset_iUnion (fun i => D.points a (b i)) (φ.symm j).1
  have hcover (s) (hs : s ∈ Icc 0 t) : (∃ i, u s ∈ C i) ∨ ∃ i, u s ∈ W i := by
    obtain ⟨i,hi⟩ := H.cover q (u s) (hK (hu s hs).2.1)
    by_cases h : u s ∈ C i
    · exact .inl ⟨i,h⟩
    obtain ⟨j,hj⟩ := he' i (u s) ⟨hi,h⟩
    exact .inr ⟨φ (i,j),by simpa [W] using hj⟩
  obtain ⟨f,g,hfg⟩ := Cuts.anchors harc hS (fun i => isOpen_interior (s := H.set (i,q)))
    (H.disjoint q) hcover
  let p := H.value q
  have hphysical (j) (x y) (hr : Runs F (C j) x y) :
      ∃ i z, Nonempty (Physical (R i) p F (x,y) z) := by
    rw [hF] at hr ⊢
    obtain ⟨U,hU,hfits⟩ := H.fits q j x y hr
    exact serves _ _ hfits (Monotone.runs_mono hU hr)
  let v : Fin (2*n+1) → B.label.X := fun i => (g i,p,g i)
  refine ⟨(b,f,v),fun s hs => ?_⟩
  have hE : E.points a (b,f,v) = Z ∪
      ((⋃ i, (Monotone.Tests.singleton L V).points a (f i)) ∪ ⋃ i, B.points a (v i)) := by
    let H₁ := (Monotone.Tests.singleton L V).copies (2*n+2)
    let H₂ := B.copies (2*n+1)
    exact (Monotone.Tests.union_points (D.copies H.count) (H₁.union H₂) a b (f,v)).trans
      (congrArg (Z ∪ ·) ((H₁.union_points H₂ a f v).trans
        (congrArg₂ (· ∪ ·) ((Monotone.Tests.singleton L V).copies_points a f)
          (B.copies_points a v))))
  rw [hE]
  rcases hfg s hs with h | ⟨i,h⟩ | ⟨i,j,hx,hxy⟩
  · exact .inl h
  · refine .inr (.inl (mem_iUnion_of_mem i ?_))
    rw [Monotone.Tests.singleton_points]
    exact h
  refine .inr (.inr (mem_iUnion_of_mem i ?_))
  exact Monotone.anchor_covers hc hv hR (ha a) (fun h => hx (congrArg Prod.fst h))
    (fun h => (harc s hs).2 (congrArg Prod.fst h)) (hphysical j) hxy

end Speissegger.Recovery
