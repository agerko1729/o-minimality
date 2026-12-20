module

public import PeriodLogarithmicLimit.Marks

@[expose] public section

/-!
# The two canonical filtrations of the mixed limit in every realization
-/

noncomputable section

namespace SharpPeriods.LogarithmicLimit

namespace Marked
open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]
open AlgebraicBundle (Op)
open MarkedVariation (frame system G a)
open RelativeBetti.Monodromy (forms)
open MarkedAdmissibility (basis)


open BoundaryTransport (Tube)
open AlgebraicBundle (Chart)
variable {d : ℤ} (D : PerversePeriods.Realization (pair M) d) (C : Chart D.image.M)
  {c : ℝ} (T : Tube C.ring c) (Y : BoundaryMixed.Solution D C T.toGerm c)
  (p : MarkedDisc.Parts ((basis M).values D.image C T.toGerm)) (hp : p.Valid c)
  {b : ℕ} {hb : 0<b} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y hb) {0}) {z : ℂ} (hz : 0<z.im)

abbrev specializeFlag (z : ℂ) (s : HodgeWeights.Flag (pair M)) :=
  (BoundaryMixed.limit D C T.toGerm Q s).map (LogarithmicLimit.read D C T Y z).toLinearMap

abbrev mixed := MarkedLimit.limit M (path D C T) p (w hz c)

theorem reads : MarkedDisc.Reads (model M) (path D C T) ((basis M).values D.image C T.toGerm) :=
  fun _ i j => ((basis M).u i j).reads C.U _

include hp hz
theorem parts (s : Set (Fin m ⊕ Fin n)) :
    specializeFlag M D C T Y Q z ((basis M).sub s)=
      part M (point D C T z) (MarkedDisc.limiting p (w hz c) 0) s :=
  specialize _ D C T Y p Q hz hp s

theorem hodge (k : ℤ) :
    specializeFlag M D C T Y Q z ((system M).G k)=(mixed M D C T p hz).F k := by
  let x := point D C T z
  let L := MarkedDisc.limiting p (w hz c) 0
  change _=DeligneTate.flag (MarkedVariation.graph M x L) k
  by_cases h : k≤0
  · have a : (system M).G k=(basis M).sub Set.univ := funext fun y =>
      (show H M y k=⊤ from ite_eq_left h).trans (MarkedAdmissibility.full M y).symm
    rw [a,parts M D C T Y p hp Q hz,univ,DeligneTate.flag,ite_eq_left h]
  by_cases h' : k=1
  · subst k
    have a : (system M).G 1=(basis M).sub (range Sum.inr) := funext (MarkedAdmissibility.upper_eq M)
    rw [a,parts M D C T Y p hp Q hz,right]
    rfl
  have a : (system M).G k=(basis M).sub ∅ := funext fun y => by
    change H M y k=_
    rw [H,ite_eq_right h,ite_eq_right h',MarkedAdmissibility.empty]
  rw [a,parts M D C T Y p hp Q hz,empty,DeligneTate.flag,ite_eq_right h,ite_eq_right h']

theorem weight (i : Fin 3) :
    specializeFlag M D C T Y Q z ((system M).W i)=W M (point D C T z) i := by
  fin_cases i
  · have a : (system M).W 0=(basis M).sub ∅ := funext fun y => (MarkedAdmissibility.empty M y).symm
    change specializeFlag M D C T Y Q z ((system M).W 0)=⊥
    rw [a,parts M D C T Y p hp Q hz,empty]
  · have a : (system M).W 1=(basis M).sub (range Sum.inl) := funext (MarkedAdmissibility.bottom_eq M)
    change specializeFlag M D C T Y Q z ((system M).W 1)=bottom M _
    rw [a,parts M D C T Y p hp Q hz,left]
  have a : (system M).W 2=(basis M).sub Set.univ := funext fun y => (MarkedAdmissibility.full M y).symm
  change specializeFlag M D C T Y Q z ((system M).W 2)=⊤
  rw [a,parts M D C T Y p hp Q hz,univ]

end Marked

end SharpPeriods.LogarithmicLimit
