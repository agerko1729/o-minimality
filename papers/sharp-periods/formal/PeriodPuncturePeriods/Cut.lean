module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import PeriodPathCocycles
public import PeriodMarkedLine.Basic
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Restricting a period to charts on a punctured complex line
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]


theorem complement (a : Fin n → ℂ) : domain a=(range a)ᶜ := by
  ext x
  simp [domain,eq_comm]

theorem connected (a : Fin n → ℂ) : PathConnectedSpace (Line a) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  rw [complement]
  exact (finite_range a).countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex];norm_num)

def cut (a : Fin n → ℂ) (U : Set ℂ) : Set (Line a) := Subtype.val ⁻¹' U

variable {U : Set ℂ} {u : Arc (Line a) → G}

theorem cut_open (h : IsOpen U) : IsOpen (cut a U) := h.preimage continuous_subtype_val

theorem star (h : Closed u) {x : ℂ} (hs : StarConvex ℝ x U)
    (e : U ⊆ domain a) : Exact (cut a U) u := by
  rcases U.eq_empty_or_nonempty with rfl | q
  · exact ⟨fun _ => 0,fun _ h => (h 0).elim⟩
  let _ := hs.contractibleSpace q
  let f : C(U,Line a) := ⟨fun y => ⟨y.val,e y.property⟩,continuous_subtype_val.subtype_mk _⟩
  let g : C(cut a U,U) := ⟨fun y => ⟨y.val.val,y.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  exact h.chart _ f g fun _ => rfl

theorem convex (h : Closed u) (hs : Convex ℝ U) (e : U ⊆ domain a) : Exact (cut a U) u := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨fun _ => 0,fun _ h => (h 0).elim⟩
  exact star h (hs hx) e

theorem joined (hs : Convex ℝ U) (e : U⊆domain a) {x y : Line a}
    (hx : x∈cut a U) (hy : y∈cut a U) : JoinedIn (cut a U) x y := by
  obtain ⟨p,hp⟩ := (hs.isPathConnected ⟨_,hx⟩).joinedIn _ hx _ hy
  let q : Path x y := ⟨⟨fun t => ⟨p t,e (hp t)⟩,p.continuous.subtype_mk _⟩,
    Subtype.ext p.source,Subtype.ext p.target⟩
  exact ⟨q,hp⟩


end SharpPeriods.PuncturePeriods
