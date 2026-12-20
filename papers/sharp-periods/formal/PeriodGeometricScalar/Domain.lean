module

public import PeriodGeometricScalar.Cells

@[expose] public section

/-!
# Semialgebraic domains in the coordinates of an affine open
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

open Boxes
variable {S : Schemes.Space} {j : ℕ}

/-- The coordinates distinguish the points of the domain. Their inverse
on that locus is continuous. Each complex coordinate uses two real slots. -/
structure Window (S : Schemes.Space) (j : ℕ) where
  U : Op S
  coord : Fin j → Op.ring U
  Y : Set (RealSpace (j+j))
  semi : Described (· ∈ Y)
  point : C(Y,Schemes.Point S)
  mem : ∀ x, point x ∈ Op.locus U
  atPoint : ∀ (x : Y) p, p ∈ Op.locus U →
    (x.val = Grid.split (fun i => Op.value U (coord i) p) ↔ point x = p)

namespace Window
variable (W : Window S j)

def test : Test S (j+j) where
  O := W.U.val
  compact := W.U.property.isCompact
  j := j
  u := W.coord
  cut := {z | initial z ∈ W.Y ∧ initial z = suffix z}
  semi := (W.semi.pull (Tuple.copy (Copy.left _ _))).both
    ((Tuple.copy (Copy.left _ _)).eqv (Tuple.copy (Copy.right _ _)))

theorem test_coord (p : Schemes.Point S) (h : p ∈ Op.locus W.U) :
    W.test.slot p = fun i => Op.value W.U (W.coord i) p := by
  funext i
  change Fin j at i
  have hh : Schemes.origin p ∈ W.U.val := h
  change AlgebraicBundle.value (W.coord i) p = _
  rw [AlgebraicBundle.value,dite_eq_left hh,Stalk.char_germ p W.U h]

theorem allowed (x : RealSpace (j+j)) (p : Schemes.Point S) :
    W.test.allowed x p ↔ ∃ h : x ∈ W.Y, W.point ⟨x,h⟩ = p := by
  change (p ∈ Op.locus W.U ∧ initial (Fin.append x (Grid.split (W.test.slot p))) ∈ W.Y ∧
    initial (Fin.append x (Grid.split (W.test.slot p))) = suffix (Fin.append x (Grid.split (W.test.slot p)))) ↔ _
  simp only [initial_append,suffix_append]
  constructor
  · rintro ⟨h,hx,he⟩
    rw [test_coord W p h] at he
    exact ⟨hx,(W.atPoint ⟨x,hx⟩ p h).1 he⟩
  · rintro ⟨hx,he⟩
    have h := he ▸ W.mem ⟨x,hx⟩
    rw [test_coord W p h]
    exact ⟨h,hx,(W.atPoint ⟨x,hx⟩ p h).2 he⟩

abbrev locus := Locus.incidence W.test

def inc (x : W.Y) : W.locus :=
  ⟨(x.val,W.point x),(W.allowed ..).mpr ⟨x.prop,rfl⟩⟩

def fst (z : W.locus) : W.Y := ⟨z.val.1,((W.allowed ..).mp z.prop).choose⟩

theorem point_fst (z : W.locus) : W.point (W.fst z) = z.val.2 :=
  ((W.allowed ..).mp z.prop).choose_spec

def homeo : W.Y ≃ₜ W.locus where
  toFun := W.inc
  invFun := W.fst
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl (W.point_fst z))
  continuous_toFun := (continuous_subtype_val.prodMk W.point.continuous).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem domain : Locus.domain W.locus = W.Y := by
  ext x
  constructor
  · rintro ⟨z,h,rfl⟩
    exact (W.fst ⟨z,h⟩).prop
  · intro hx
    exact ⟨_,(W.inc ⟨x,hx⟩).prop,rfl⟩

end Window

end SharpPeriods.GeometricScalar
