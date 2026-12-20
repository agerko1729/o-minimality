module

public import PeriodRelativeBettiResolve.Unpack

@[expose] public section

/-!
# The total differential agrees through the available degrees
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Cycles.Chains

variable (N : ℕ) {D E : Object} (f : E.Hom D)

def test (x : f.cone.V) (i : Column) (n : ℕ) : (fragment N f).Test i (Chain ((fragment N f).atCol i) n) :=
  fun t _ e => mapping e.hom n (sectionAt N f t x n)

theorem horizontal (x : f.cone.V) (i : (shape N).Node) (n : ℕ) :
    (system N f).horiz n (pack N f x n) i = (fragment N f).sweep (slot N i) (test N f x _ n) := by
  rw [Diagram.System.horiz_apply]
  exact Finset.sum_congr rfl fun j _ => (system N f).edge_apply i j n _

theorem faces_sum (D : Object) (i n : ℕ) (x : Chains (D.X (i+2))) :
    D.rows.tail.step i x n = ∑ t, sign t.val • mapping (D.face (i+1) t) n (x n) := by
  change alternating (D.faces.face (i+1)) x n = _
  rw [alternate,Finset.sum_apply]
  rfl

theorem section_d {k : ℤ} (hk : k < N) {x : f.cone.V} (hx : x ∈ f.cone.grade k)
    (i : Column) (hi : i.index < N) (n : ℕ) :
    sectionAt N f i (f.cone.d x) n = sign i.level • boundary _ _ (sectionAt N f i x (n+1)) +
      (fragment N f).sweep i (test N f x i n) := by
  cases i with
  | a i =>
    rw [Ladder.sweep_a _ i hi]
    let a := sign i • boundary _ n (x.1 i (n+1))
    let b := mapping (f.app (i+1)) n (x.2 i n)
    change D.rows.tail.step i (x.1 (i+1)) n + a + b = a +
      ((if i+1 < N then ∑ t, sign t.val • mapping (D.face (i+1) t) n (x.1 (i+1) n) else 0) + b)
    split
    · rw [faces_sum];abel
    have h : x.1 (i+1) = 0 := (D.rows.tail.row _).neg_zero (hx.1 _) (by omega)
    rw [h,Map.zero,Pi.zero_apply,zero_add,zero_add]
  | b i =>
    rw [Ladder.sweep_b]
    let a := sign i • boundary _ n (x.2 i (n+1))
    change -(E.rows.tail.step i (x.2 (i+1)) n + a) = sign (i+1) • boundary _ n (x.2 i (n+1)) +
      (if i+1 < N then -∑ t, sign t.val • mapping (E.face (i+1) t) n (x.2 (i+1) n) else 0)
    rw [sign_next,neg_smul]
    split
    · rw [faces_sum,neg_add_rev]
    have h : x.2 (i+1) = 0 := (E.rows.tail.row _).neg_zero (hx.2 _) (by omega)
    rw [h,Map.zero,Pi.zero_apply,zero_add,add_zero]

theorem pack_d {k : ℤ} (hk : k < N) {x : f.cone.V} (hx : x ∈ f.cone.grade k) :
    (system N f).diff (pack N f x) = pack N f (f.cone.d x) := by
  funext n i
  rw [Diagram.System.diff_apply,Pi.add_apply,horizontal]
  exact (section_d N f hk hx _ (slot_le N i) n).symm

end SharpPeriods.Hyperdescent.Pair
