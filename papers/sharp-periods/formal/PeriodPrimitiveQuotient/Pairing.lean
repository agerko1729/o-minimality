module

public import PeriodPrimitiveQuotient.Tail

@[expose] public section

/-!
# Descent of the primitive form to the quotient, independent of splitting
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


def lift : R →ₗ[ℂ] K :=
  ((π₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (low D K).mkQ_surjective)).choose

theorem projects (x : R) : π₀ (lift K D x)=x :=
  DFunLike.congr_fun
    ((π₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (low D K).mkQ_surjective)).choose_spec x

variable (Q : K →ₗ⋆[ℂ] Dual ℂ K)

def pairing : R →ₗ⋆[ℂ] Dual ℂ R := (lift K D).dualMap.comp (Q.comp (lift K D))
def Annihilates := ∀ x y:K,x.val∈D ∨ y.val∈D → Q x y=0

theorem evaluates (v : Annihilates K D Q) (x y : K) : pairing K D Q (π₀ x) (π₀ y)=Q x y := by
  have t (x' : K) : (lift K D (π₀ x')-x').val∈D := by
    apply (killed K D _).mp
    rw [map_sub,projects,sub_self]
  have f := v (lift K D (π₀ x)-x) (lift K D (π₀ y)) (.inl (t _))
  have g := v x (lift K D (π₀ y)-y) (.inr (t _))
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at f
  rw [map_sub,sub_eq_zero] at g
  exact f.trans g

structure Input : Prop where
  shape : Shape Z K D w a n
  radical : Annihilates K D Q
  phase : PrimitiveHermitian.Phase Q n (RationalHodge.within L K)
  orthogonal : ∀ p q,p≠q → ∀ x y:K,x.val∈types H K D w p → y.val∈types H K D w q → Q x y=0
  positive : ∀ p,∀ x:K,x.val∈types H K D w p → x.val∉D → 0<(-1:ℝ)^(p-a) • Q x x

variable {Z K D w a n Q}
namespace Input
variable (v : Input Z K D w a n Q)
include v
theorem data : PrimitiveHermitian.Data (pairing K D Q) (conjugate v.shape.full)
    (part Z K D w a n) (graded D K L) := by
  refine ⟨RationalHodge.spans v.shape.full,RationalHodge.conjugate_mem v.shape.full,?_,
    RationalHodge.involution v.shape.full,v.shape.spans,v.shape.swap,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [evaluates K D Q v.radical]
    exact v.phase x hx y hy
  · rintro i _ ⟨x,hx,rfl⟩ z
    rw [evaluates K D Q v.radical]
    have q := v.positive (a+i.val) x hx (mt (killed K D x).mpr z)
    rwa [add_sub_cancel_left,zpow_natCast] at q
  rintro i j w' _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [evaluates K D Q v.radical]
  exact v.orthogonal (a+i.val) (a+j.val) (by omega) x y hx hy
end Input


end SharpPeriods.PrimitiveQuotient
