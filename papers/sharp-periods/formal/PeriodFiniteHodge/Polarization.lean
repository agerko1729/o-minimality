module

public import PeriodFiniteHodge.Grade

@[expose] public section

/-!
# Algebraic graded polarization compatible with the specified parallel bilinear form
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle HodgeBundles Hodge.Decomposition
open scoped Schemes AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
variable (a : ℤ) (x : Schemes.Point S) (i : Fin 1)

variable (E : Form P)

def pairing := pull (E.B x) (identify D a x i).symm.toLinearMap

theorem good : Positive (full D a x i) (pairing D a x i E) :=
  pull_positive _ _ (reverse_lattice D a x i) (E.good x)

def grading := pure (good D a x i E)

theorem representative (v : V P x) : (identify D a x i).symm (ofGr D a x i v) = v := by
  rw [← map_eq]
  exact (identify D a x i).symm_apply_apply v

theorem eval (v w : V P x) :
    (grading D a x i E).B (ofGr D a x i v) (ofGr D a x i w) = E.B x v w := by
  change E.B x ((identify D a x i).symm _) ((identify D a x i).symm _) = _
  rw [representative,representative]

theorem hermitian (v w : V P x) :
    (grading D a x i E).B ((grading D a x i E).conjugate (ofGr D a x i v)) (ofGr D a x i w) =
      E.B x (RationalHodge.conjugate (P.lattice.full x) v) w := by
  let f := (identify D a x i).symm.toLinearMap
  have he := RationalHodge.natural (full D a x i) (P.lattice.full x) f
    (fun _ h => RationalHodge.integral _ (reverse_lattice D a x i h)) (ofGr D a x i v)
  change E.B x (f (RationalHodge.conjugate (full D a x i) (ofGr D a x i v))) (f (ofGr D a x i w)) = _
  rw [← he,show f (ofGr D a x i v) = v from representative D a x i v,
    show f (ofGr D a x i w) = w from representative D a x i w]

def graded : Graded D.identify (filtration D a) where
  first x := low D a x 0
  last x := high_eq D a x 0
  H x i := grading D a x i E
  induced x i j hj v := by
    change v.val ∈ (part D (j = 0)).space D.identify x ↔
      quotient D a x i v ∈ (grading D a x i E).pure.tail j
    change j ≤ 0+1 at hj
    rcases (show j = 0 ∨ j = 0+1 by omega) with rfl | rfl
    · rw [part,ite_eq_left rfl,whole_space,MixedStrictness.tail_first]
      exact iff_of_true Submodule.mem_top Submodule.mem_top
    rw [part,ite_eq_right (by decide),empty_space,MixedStrictness.tail_last,Submodule.mem_bot,Submodule.mem_bot]
    exact ⟨fun h => by rw [show v = 0 from Subtype.ext h,map_zero],fun h =>
      (bijective D a x i).1 (h.trans (map_zero _).symm)⟩
  flat i x s hs t ht _ _ := by
    filter_upwards [E.local P s t hs ht] with y h
    exact (hermitian D a y i E _ _).trans (h.trans (hermitian D a x i E _ _).symm)

end SharpPeriods.FiniteHodge
