module

public import PeriodRelativeBettiStack.Pack

@[expose] public section

/-!
# The stacked differential through the truncation degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open CategoryTheory Cycles.Chains
namespace Tower
variable {G : Diagram.Shape} {S : Diagram.System G} (D : Tower S) (N : ℕ)

def sweep (c : Column G) (x : D.grid.V) (r : ℕ) :=
  ∑ t, ∑ e, Column.weight G c (slot G N t) e •
    mapping ((D.fragment N).atEdge c (slot G N t) (slot_le G N t) e).hom r (D.extract N (slot G N t) x r)

theorem horizontal (x : D.grid.V) (i : (shape G N).Node) (r : ℕ) :
    (D.system N).horiz r (D.pack N x r) i = D.sweep N (slot G N i) x r := by
  rw [Diagram.System.horiz_apply]
  exact Finset.sum_congr rfl fun j _ => (D.system N).edge_apply i j r _

theorem sweep_eq {k : ℤ} (hk : k < N) {x : D.grid.V} (hx : x ∈ D.grid.grade k)
    (i : G.Node) (n : ℕ) (hi : n < N) (r : ℕ) :
    D.sweep N (i,n) x r = (∑ j, ∑ e, G.weight i j e • mapping ((D.link i j e).app (n+1)) r (x j n r)) +
      G.sign i • (D.obj i).rows.tail.step n (x i (n+1)) r := by
  let v := fun b h e => Column.weight G (i,n) b e •
    mapping ((D.fragment N).atEdge (i,n) b h e).hom r (D.extract N b x r)
  refine (outgoing i n hi v).trans ?_
  simp only [v,Column.weight_same,Column.weight_next,Ladder.atEdge_same,Ladder.atEdge_next]
  refine congrArg₂ (· + ·) rfl ?_
  split
  · rw [Pair.faces_sum,Finset.smul_sum]
    simp only [smul_smul]
    rfl
  have h : x i (n+1) = 0 := ((D.obj i).rows.tail.row _).neg_zero (hx i _) (by omega)
  rw [h,Map.zero,Pi.zero_apply,smul_zero]

theorem extract_d {k : ℤ} (hk : k < N) {x : D.grid.V} (hx : x ∈ D.grid.grade k)
    (c : Column G) (hc : c.2 < N) (r : ℕ) :
    D.extract N c (D.grid.d x) r = sign (Column.level G c) • boundary _ _ (D.extract N c x (r+1)) +
      D.sweep N c x r := by
  obtain ⟨i,n⟩ := c
  rw [D.sweep_eq N hk hx i n hc]
  have hs : sign (Column.level G (i,n)) = G.sign i * sign n := pow_add _ _ _
  rw [hs]
  change D.grid.d x i n r = _
  rw [Block.d_eq]
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply]
  let a := boundary _ r (x i n (r+1))
  let b := (D.obj i).rows.tail.step n (x i (n+1)) r
  let p := ∑ j, ∑ e, G.weight i j e • mapping ((D.link i j e).app (n+1)) r (x j n r)
  change G.sign i • (b + sign n • a) + p = (G.sign i * sign n) • a + (p + G.sign i • b)
  rw [smul_add,smul_smul]
  abel

theorem pack_d {k : ℤ} (hk : k < N) {x : D.grid.V} (hx : x ∈ D.grid.grade k) :
    (D.system N).diff (D.pack N x) = D.pack N (D.grid.d x) := by
  funext n i
  rw [Diagram.System.diff_apply,Pi.add_apply,horizontal]
  exact (D.extract_d N hk hx _ (slot_le G N i) n).symm

theorem nil (h : (D.system N).Cancel) (k : ℤ) (hk : k < N) : D.grid.nil k := by
  intro x hx
  have hd := D.grid.lowers hx
  refine D.pack_zero N (by omega) (D.grid.lowers hd) ?_
  rw [← D.pack_d N (by omega) hd,← D.pack_d N hk hx,Diagram.System.squared _ h]

end Tower

end SharpPeriods.Hyperdescent.Stack
