module

public import Speissegger.COne.SameLeaf

@[expose] public section

/-!
# From covered regular passages to their definable graph

Adapted from DulacOmin.FamiliesMonotone (0BSD) using
the C¹ component argument.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly
open Hilbert16.Interior Hilbert16.Interior.Bridge DulacOmin
open DulacOmin.Monotone (region CurvesTangent runs_mono)

namespace Speissegger.COne

set_option autoImplicit false

local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {V : A × Plane → Plane} (D : Monotone.Tests T V) (K : Set (A × Plane))

theorem component_sameLeaf (hT : Tests T) (hv : DefMap T univ V)
    (hs : Definable T (D.candidate Lx K)) (a : A)
    (ha : Regular (fun y => V (a, y))) (b : D.label.X) (x y : Plane)
    (hxy : y ∈ connectedComponentIn {v | ((a, b), v) ∈ D.candidate Lx K} x) :
    Tangency.SameLeaf (fun v => V (a, v)) (region V Lx K a) x y := by
  let R (i) := {w : Plane × (D.aux i).X |
    ((a, b), w.1) ∈ D.candidate Lx K ∧ (((a, b), w.1), w.2) ∈ D.relation i}
  have hd (i) : Definable T (R i) := by
    let k := DefMap.var (T := T) (X := Plane × (D.aux i).X)
    let q := (DefMap.const (a, b)).pair k.fst
    exact (q.test hs).inter ((q.pair k.snd).test (D.definable i))
  let S := {v | ((a, b), v) ∈ D.candidate Lx K}
  have hS : Definable T S := ((DefMap.const (a, b)).pair DefMap.var).test hs
  have he (v) (hv : v ∈ S) : ∃ i z, (v, z) ∈ R i := by
    obtain ⟨i, z, hz⟩ := hv.2
    exact ⟨i, z, hv, hz⟩
  have hn (v) (hv : v ∈ S) : V (a, v) ≠ 0 :=
    fun hz => hv.1.2 (by rw [hz, map_zero])
  have ht (i) : CurvesTangent (fun v => V (a, v)) (R i) := by
    intro u z t hu hz hh
    exact D.tangent a b i u z t (hn _ hh.self_of_nhds.1) hu hz (hh.mono fun _ hv => hv.2)
  let E : Lifts T (fun v => V (a,v)) S := ⟨D.idx,D.aux,R,hd,he,ht⟩
  have hfield := ((DefMap.const a).pair DefMap.var).map hv
  have h := E.component hT hfield hS ha (fun _ h => h.1.2) hxy
  have hsub : S ⊆ region V Lx K a := fun _ h => h.1
  exact h.imp id (fun h' => h'.imp (runs_mono hsub) (runs_mono hsub))

theorem runs_iff_component (hT : Tests T) (hv : DefMap T univ V)
    (hs : Definable T (D.candidate Lx K)) (hcover : D.Covers Lx K) (a : A)
    (ha : Regular (fun y => V (a, y))) (x y : Plane) :
    Runs (fun v => V (a, v)) (region V Lx K a) x y ↔
      0 < Lx (V (a, x)) * (Lx y - Lx x) ∧
      ∃ b, y ∈ connectedComponentIn {v | ((a, b), v) ∈ D.candidate Lx K} x := by
  have hn : ∀ v ∈ region V Lx K a, Lx (V (a, v)) ≠ 0 := fun _ h => h.2
  have hc : ContinuousOn (fun v => V (a,v)) (region V Lx K a) := ha.continuousOn hn
  constructor
  · intro h
    refine ⟨(forward_sign h hc Lx hn).1, ?_⟩
    obtain ⟨t, u, ht, hx, hy, hu⟩ := h
    obtain ⟨b, hb⟩ := hcover a u t ht hu
    have hd : ContinuousOn u (Icc 0 t) := fun s h => (hu s h).1.continuousAt.continuousWithinAt
    have h₁ : x ∈ u '' Icc 0 t := ⟨0, left_mem_Icc.mpr ht.le, hx⟩
    have h₂ : y ∈ u '' Icc 0 t := ⟨t, right_mem_Icc.mpr ht.le, hy⟩
    refine ⟨b, (isPreconnected_Icc.image u hd).subset_connectedComponentIn h₁ ?_ h₂⟩
    rintro _ ⟨s, h, rfl⟩
    exact ⟨(hu _ h).2, hb _ h⟩
  rintro ⟨hp, b, hxy⟩
  exact (runs_iff hc Lx hn).mpr ⟨component_sameLeaf D K hT hv hs a ha b x y hxy, hp⟩

theorem runs_definable (hv : DefMap T univ V)
    (ha : ∀ a, Regular (fun y => V (a, y))) (hk : Definable T K)
    (hT : Tests T)
    (hcover : D.Covers Lx K) :
    Definable T {w : A × Ends |
      Runs (fun y => V (w.1, y)) (region V Lx K w.1) w.2.1 w.2.2} := by
  let k := DefMap.var (T := T) (X := A × Ends)
  have hsign := ((((k.fst.pair k.snd.fst).map hv).apply Lx).smul
    ((k.snd.snd.apply Lx).sub (k.snd.fst.apply Lx))).test .positive
  have hs := D.candidate_definable Lx K hv hk
  let j := DefMap.var (T := T) (X := (A × Ends) × D.label.X)
  have hh := (((j.fst.fst.pair j.snd).pair j.fst.snd).test (family_components hT hs)).ex
  have he : {w : A × Ends | Runs (fun y => V (w.1, y)) (region V Lx K w.1) w.2.1 w.2.2} =
      {w | 0 < Lx (V (w.1, w.2.1)) * (Lx w.2.2 - Lx w.2.1)} ∩
      {w | ∃ b, w.2.2 ∈ connectedComponentIn {v | ((w.1, b), v) ∈ D.candidate Lx K} w.2.1} := by
    ext w
    exact runs_iff_component D K hT hv hs hcover _ (ha _) _ _
  rw [he]
  exact hsign.inter hh

end Speissegger.COne
