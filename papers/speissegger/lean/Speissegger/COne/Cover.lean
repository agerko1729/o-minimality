module

public import Speissegger.COne.Physical
public import Speissegger.COne.Rim
public import DulacOmin.FamiliesScale

@[expose] public section

/-!
# Monotone coverage using analytic phase patches and terminal rules

Adapted from DulacOmin.FamiliesAnchor and FamiliesPartition
(0BSD). No analytic continuation through a seam or a zero
of the horizontal component is assumed.
-/

noncomputable section
open Set Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Interior
open Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

section Anchor

open DulacOmin.Monotone (anchor ruleTest oriented_definable)

variable {A P Z ι : Type} [Finite ι]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {V : A × Plane → Plane}

variable {R : ι → Rule P Z} (hc : ComponentTheorem T) (hv : DefMap T univ V)
  (hr : ∀ i, Written (defAtoms T) (R i))

theorem anchor_covers {a : A} {p : P} {x y : Plane} {U : Set Plane}
    (hV : Regular (fun y => V (a,y))) (ho : IsOpen U)
    (ha : AnalyticOnNhd ℝ (fun y => V (a,y)) U) (hn : ∀ z ∈ U, (V (a,z)).1 ≠ 0)
    (hx : V (a, x) ≠ 0) (hy : V (a, y) ≠ 0)
    (h : ∀ x y, Runs (fun v => V (a, v)) U x y →
      ∃ i z, Nonempty (Physical (R i) p (fun v => V (a, v)) (x, y) z))
    (hxy : Tangency.SameLeaf (fun v => V (a, v)) U x y) :
    y ∈ (anchor hc hv hr).points a (x, p, x) := by
  have he := Monotone.Tests.union_points (Monotone.Tests.singleton T V) (ruleTest hv (oriented_definable hc hr))
    a x (p, x)
  change (anchor hc hv hr).points a (x, p, x) = _ at he
  rw [he, Monotone.Tests.singleton_points]
  rcases hxy with rfl | hxy | hyx
  · exact .inl rfl
  · obtain ⟨i, z, ⟨hp⟩⟩ := h _ _ hxy
    exact .inr ⟨(i, true), z, physical_test hV ho ha hn hxy hx hy hp⟩
  obtain ⟨i, z, ⟨hp⟩⟩ := h _ _ hyx
  exact .inr ⟨(i, false), z, physical_flip_test hV ho ha hn hyx hy hx hp⟩

end Anchor

variable {A P : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {I : Type} {X : I → Plane → Plane} {L : Set Atom} {V : A × Plane → Plane} {K : Set (A × Plane)}

theorem partition_covers (hT : Tests L)
    (hv : DefMap L univ V) (ha : ∀ a, Regular (fun z => V (a,z)))
    (H : Partition X P) (hw : ∀ i, WrittenEntry (defAtoms L) (H.chart i).entry)
    (pid : I → A)
    (heq : ∀ a, (fun y => V (pid a,y)) = X a)
    (hK : K ⊆ {z | z.2 ∈ Metric.ball 0 1})
    (hi : ∀ a z, (a,z) ∈ K → (V (a,z)).1 ≠ 0 → ∃ b, pid b = a) :
    ∃ E : Monotone.Tests L V, E.Covers (ContinuousLinearMap.fst ℝ ℝ ℝ) K := by
  classical
  have hc : ComponentTheorem L := component_theorem hT
  obtain ⟨m,D,hedge⟩ := presented_edges hT hv ha H.presented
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
  have hF : F = X q := by simpa only [hq] using heq q
  have he' := fun i : Fin H.count => hedge a (i,q)
  choose b e he he' using he'
  let Z := (D.copies H.count).points a b
  let φ : Fin H.count × Fin m ≃ Fin n := finProdFinEquiv
  let W := fun i : Fin n => e (φ.symm i).1 (φ.symm i).2
  let C := fun i => activeRegion (X q) (H.set (i,q))
  have hS : ∀ j, Cuts.Edge F Z (W j) := by
    intro j
    apply Cuts.Edge.mono (he (φ.symm j).1 (φ.symm j).2)
    rw [show Z = ⋃ i, D.points a (b i) from Monotone.Tests.copies_points ..]
    exact subset_iUnion (fun i => D.points a (b i)) (φ.symm j).1
  have hcover (s) (hs : s ∈ Icc 0 t) : (∃ i, u s ∈ C i) ∨ ∃ i, u s ∈ W i := by
    obtain ⟨i,hi⟩ := H.cover q (u s) (hK (hu s hs).2.1)
    by_cases h : u s ∈ interior (H.set (i,q))
    · exact .inl ⟨i,h,hF ▸ (harc s hs).2⟩
    obtain ⟨j,hj⟩ := he' i (u s) ⟨hi,h⟩
    exact .inr ⟨φ (i,j),by simpa [W] using hj⟩
  have hopen (i) : IsOpen (C i) := active_open (hF ▸ ha a) _
  have hdisj (i j) (h : i ≠ j) : Disjoint (C i) (C j) :=
    (H.disjoint q i j h).mono inter_subset_left inter_subset_left
  obtain ⟨f,g,hfg⟩ := Cuts.anchors harc hS hopen hdisj hcover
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
  have han : AnalyticOnNhd ℝ F (C j) := by rw [hF]; exact H.analytic q j
  have hreg : ∀ z ∈ C j, (F z).1 ≠ 0 := by rw [hF]; exact fun _ hz => hz.2
  exact anchor_covers hc hv hR (ha a) (hopen j) han hreg (fun h => hx (congrArg Prod.fst h))
    (fun h => (harc s hs).2 (congrArg Prod.fst h)) (hphysical j) hxy

end Speissegger.COne
