module

public import PeriodPrimitiveHermitian.Hermitian

@[expose] public section

/-!
# Converting the phased primitive form into a rational bilinear polarization
-/

noncomputable section

namespace SharpPeriods.PrimitiveHermitian

open Function Set Module
open Hodge.Decomposition (HodgeStructure)
open RationalHodge (conjugate fractions)
open scoped Classical ComplexOrder
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} {n : ℕ}
   (Q : V →ₗ⋆[ℂ] Dual ℂ V) (bar : V →ₗ⋆[ℂ] V) (H : Fin (n+1) → Submodule ℂ V)


def bilinear (n : ℕ) := (-Complex.I)^n • (Q.comp bar)
def Phase (n : ℕ) (L : Set V) := ∀ x∈L,∀ y∈L,∃ a:ℚ,Q x y=Complex.I^n * (a:ℂ)

theorem cancel (k : ℕ) : (-Complex.I)^k * Complex.I^k=1 := by
  rw [← mul_pow,neg_mul,Complex.I_mul_I,neg_neg,one_pow]

theorem evaluates (x y : V) : bilinear Q bar n x y=(-Complex.I)^n * Q (bar x) y := rfl

theorem values (v : RationalHodge.Fixes L bar) (a : Phase Q n L) (x : V) (hx : x∈L) (y : V) (hy : y∈L) :
    ∃ r:ℚ,bilinear Q bar n x y=(r:ℂ) := by
  obtain ⟨r,t⟩ := a x hx y hy
  exact ⟨r,by rw [evaluates,v x hx,t,← mul_assoc,cancel,one_mul]⟩

theorem reality (A : V →ₗ[ℂ] Dual ℂ V) (u : Submodule.span ℂ L=⊤) (v : RationalHodge.Fixes L bar)
    (a : ∀ x∈L,∀ y∈L,∃ r:ℚ,A x y=(r:ℂ)) (x y : V) :
    star (A x y)=A (bar x) (bar y) := by
  have t (z : V) : z∈Submodule.span ℂ L := by rw [u]; exact Submodule.mem_top
  induction t x using Submodule.span_induction with
  | mem x hx =>
    induction t y using Submodule.span_induction with
    | mem y hy => obtain ⟨r,e⟩ := a _ hx _ hy; rw [v _ hx,v _ hy,e,star_ratCast]
    | zero => simp
    | add a b _ _ c d => rw [map_add,map_add,map_add,star_add,c,d]
    | smul r z _ c => simp only [map_smul,map_smulₛₗ,star_smul,c];rfl
  | zero => simp
  | add a b _ _ c d => simp only [map_add,LinearMap.add_apply,star_add,c,d]
  | smul r z _ c => simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,star_smul,c];rfl

theorem symmetry (h : Involutive bar) (q : ∀ x y,star (Q x y)=Q y x)
    (v : ∀ x y,star (bilinear Q bar n x y)=bilinear Q bar n (bar x) (bar y)) (x y : V) :
    bilinear Q bar n x y=(-1)^n * bilinear Q bar n y x := by
  have t := v (bar x) (bar y)
  rw [h,h,evaluates,h,star_mul,q,star_pow,star_neg,show star Complex.I= -Complex.I from Complex.conj_I,
    neg_neg] at t
  rw [← t,evaluates,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,mul_comm]


end SharpPeriods.PrimitiveHermitian
