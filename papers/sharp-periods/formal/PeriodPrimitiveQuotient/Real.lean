module

public import PeriodPrimitiveHermitian.Theorem

@[expose] public section

/-!
# Real structure and symmetry of Hodge types on the rational primitive quotient
-/

noncomputable section

namespace SharpPeriods.PrimitiveQuotient

open Function Set Module
open Hodge.Decomposition (HodgeStructure)
open DeligneGeometry (Mixed)
open RationalHodge (conjugate fractions Rational grade graded low)
open MixedSubobjects (ofMixed)
open KashiwaraPrimitive (types cut)
open scoped Classical ComplexOrder
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (Z : Mixed L)
  (K D : Submodule ℂ V) (w : ℤ) (a : ℤ) (n : ℕ)
local notation "R" => grade D K
local notation "π₀" => Submodule.mkQ (low D K)
local notation "H" => ofMixed Z


def part (i : Fin (n+1)) : Submodule ℂ R :=
  ((types H K D w (a+i.val)).comap K.subtype).map π₀

structure Shape : Prop where
  includes : D≤K
  numerator : Rational L K
  base : Rational L D
  index : 2*a+n=w
  sub : (H).Sub K
  sub' : (H).Sub D
  layer : K≤Z.W w
  below : K⊓Z.W (w-1)≤D
  bounds : ∀ p,∀ x∈types H K D w p,x∉D → a≤p ∧ p≤a+n

theorem stable {X : Submodule ℂ V} (u : Rational L X) : MapsTo (conjugate Z.full) X X := by
  intro x hx
  rw [RationalHodge.restricts Z.full X u ⟨x,hx⟩]
  exact Subtype.prop _

theorem flips (s : Bool) (p : ℤ) : MapsTo (conjugate Z.full) (Z.flags.flag s p) (Z.flags.flag (!s) p) := by
  cases s
  · intro x hx
    change conjugate Z.full (conjugate Z.full x)∈Z.F p
    rw [RationalHodge.involution]
    exact hx
  exact fun _ t => t

variable {Z K D w a n}
namespace Shape
variable (t : Shape Z K D w a n)
include t
theorem full : Hodge.Full (graded D K L) := RationalHodge.full_grade D K t.includes Z.full t.base t.numerator

theorem cut_bar (s : Bool) (p : ℤ) : MapsTo (conjugate Z.full) (cut H K D s p) (cut H K D (!s) p) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup ⟨flips Z _ _ hu.1,stable Z t.numerator hu.2⟩ (stable Z t.base hv)

theorem type_bar (p : ℤ) : MapsTo (conjugate Z.full) (types H K D w p) (types H K D w (w-p)) := by
  intro x v
  unfold types
  rw [sub_sub_cancel]
  exact ⟨t.cut_bar true _ v.2,t.cut_bar false _ v.1⟩

theorem swap (i : Fin (n+1)) : MapsTo (conjugate t.full) (part Z K D w a n i) (part Z K D w a n i.rev) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [RationalHodge.induces Z.full D K t.includes t.base t.numerator x]
  refine ⟨_,?_,rfl⟩
  change (conjugate (RationalHodge.quotient Z.full K t.numerator).1 x).val∈types H K D w (a+i.rev.val)
  rw [← RationalHodge.restricts Z.full K t.numerator,show a+i.rev.val=w-(a+i.val) by have := t.index;simp only [Fin.rev];omega]
  exact t.type_bar _ hx
end Shape


end SharpPeriods.PrimitiveQuotient
