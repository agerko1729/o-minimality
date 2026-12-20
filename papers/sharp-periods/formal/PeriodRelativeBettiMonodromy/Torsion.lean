module

public import PeriodRelativeBettiMonodromy.Integer
public import PeriodRelativeBettiMonodromy.Loops
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

/-!
# The rank bound modulo torsion and a bound on the full integral homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Set Module Function
open scoped Classical

section

variable {A B : Type} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℂ B]
  (a : A ≃ₗ[ℤ] A) (b : B ≃ₗ[ℂ] B) (f : A →+ B)

theorem integer_powers (h : ∀ v, f (a v) = b (f v)) (k j : ℕ) (x : A) :
    f (((a.toLinearMap ^ k - 1)^j) x) = ((b.toLinearMap ^ k - 1)^j) (f x) := by
  have hp : Semiconj f a.toLinearMap b.toLinearMap := h
  have hg : Semiconj f (a.toLinearMap^k-1 : End ℤ A) (b.toLinearMap^k-1 : End ℂ B) := by
    intro v
    change f ((a.toLinearMap^k) v-v) = (b.toLinearMap^k) (f v) - f v
    rw [map_sub,End.pow_apply,End.pow_apply,hp.iterate_right k v]
  rw [End.pow_apply,End.pow_apply,hg.iterate_right j]

theorem maps_torsion (v : A) : a v ∈ Universal.tor A ↔ v ∈ Universal.tor A := by
  simp only [Submodule.mem_torsion_iff]
  refine exists_congr fun r => ?_
  exact (Iff.trans (eq_iff_eq_cancel_right.mpr (a.map_smul (r:ℤ) v).symm) (a.map_eq_zero_iff))

variable [Module.Finite ℤ A]

theorem fixes_torsion (v : A) (h : v ∈ Universal.tor A) (k : ℕ) :
    (a.toLinearMap^((Nat.card (Universal.tor A)).factorial*k)) v = v := by
  let _ : Module ℤ (Universal.tor A) := Submodule.module _
  let _ : Finite (Universal.tor A) := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  let _ := Fintype.ofFinite (Universal.tor A)
  let e : Equiv.Perm (Universal.tor A) := Equiv.Perm.subtypePerm a.toEquiv (maps_torsion a)
  have hp : e ^ ((Nat.card (Universal.tor A)).factorial*k) = 1 := by
    rw [Nat.card_eq_fintype_card,← Fintype.card_perm,pow_mul,pow_card_eq_one,one_pow]
  have hg : Semiconj Subtype.val e a.toLinearMap := fun _ => rfl
  have hv := hg.iterate_right ((Nat.card (Universal.tor A)).factorial*k) ⟨v,h⟩
  rw [← Equiv.Perm.coe_pow,hp] at hv
  rw [End.pow_apply]
  exact hv.symm

end

open CategoryTheory AlgebraicGeometry GeometricPeriods
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {s : Schemes.Point S} {γ : Path s s}

abbrev integers (P : Pair S) (s : Schemes.Point S) := HZ (P.space.pair s) P.degree

abbrev monodromyZ (P : Pair S) (γ : Path s s) := (moveZ P.degree P.space P.stable γ).toLinearMap

def periodZ (P : Pair S) (s : Schemes.Point S) :=
  (Nat.card (Universal.tor (integers P s))).factorial * exponent (rank P s)

theorem periodZ_pos : 0 < periodZ P s := mul_pos (Nat.factorial_pos _) (positive _)

theorem Bound.torsion (h : Bound P γ) (m : ℕ) (x : integers P s) :
    ((monodromyZ P γ ^ (m * exponent (rank P s)) - 1) ^ rank P s) x ∈ Universal.tor (integers P s) := by
  let _ := finite_fibers P.p P.i P.degree s
  apply (Universal.kernel (universal (P.space.pair s) P.degree) _).mp
  rw [integer_powers _ _ _ (integer_value P.degree P.space P.stable γ),pow_mul,
    repeated _ h,LinearMap.zero_apply]

theorem Bound.integral (h : Bound P γ) :
    (monodromyZ P γ ^ periodZ P s - 1) ^ (rank P s + 1) = 0 := by
  let _ := finite_fibers P.p P.i P.degree s
  rw [pow_succ']
  refine LinearMap.ext fun v => ?_
  let x := ((monodromyZ P γ ^ periodZ P s - 1) ^ rank P s) v
  change (monodromyZ P γ ^ periodZ P s) x - x = 0
  exact sub_eq_zero.mpr (fixes_torsion _ x (h.torsion _ v) _)

end SharpPeriods.RelativeBetti.Monodromy
