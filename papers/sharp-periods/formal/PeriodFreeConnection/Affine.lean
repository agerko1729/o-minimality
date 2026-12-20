module

public import PeriodAlgebraicBundle.Connection

@[expose] public section

/-!
# Functions on an affine scheme in all its affine coordinate rings
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}


abbrev space (A : Type) [CommRing A] [Algebra ℂ A] := Schemes.affine A

abbrev full (A : Type) [CommRing A] [Algebra ℂ A] : Op (space A) :=
  ⟨⊤,isAffineOpen_top _⟩

def inclusion (U : Op (space A)) : Schemes.affine (Op.ring U) ⟶ space A := (Op.chart U).enter

def fromRing (U : Op (space A)) : A →ₐ[ℂ] Op.ring U :=
  Schemes.algebraMapOf (inclusion U)

theorem res_on (U V : Op (space A)) (h : V ≤ U) : (Op.res U V h).comp (fromRing U) = fromRing V := by
  apply Schemes.spec_inj
  rw [Schemes.spec_comp,fromRing,fromRing,Schemes.spec_recover,Schemes.spec_recover]
  apply Over.OverMorphism.ext
  exact U.property.map_fromSpec V.property (homOfLE (show V.val ≤ U.val from h)).op

def read (x : Schemes.Point (space A)) : A →ₐ[ℂ] ℂ := Schemes.algebraMapOf x

theorem chars (U : Op (space A)) {x : Schemes.Point (space A)} (hx : x ∈ Op.locus U) :
    (Op.char U hx).comp (fromRing U) = read x := by
  apply Schemes.spec_inj
  rw [Schemes.spec_comp,fromRing,read,Schemes.spec_recover,Schemes.spec_recover]
  exact Op.point_char U hx

theorem evaluate (U : Op (space A)) {x : Schemes.Point (space A)} (hx : x ∈ Op.locus U) (a : A) :
    Op.value U (fromRing U a) x = read x a := by
  rw [Op.value_eq _ _ hx,← chars U hx]
  rfl

theorem at_full (x : Schemes.Point (space A)) : x ∈ Op.locus (full A) := trivial

end SharpPeriods.FreeConnection
