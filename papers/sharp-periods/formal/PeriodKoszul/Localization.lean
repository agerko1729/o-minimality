module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Linear restriction and explicit fractions on principal opens
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset

namespace Away

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

abbrev Loc (r : R) (M : Type*) [AddCommGroup M] [Module R M] := LocalizedModule (Submonoid.powers r) M

variable (M) in
abbrev unit (r : R) := LocalizedModule.mkLinearMap (Submonoid.powers r) M

def power (r : R) (k : ℕ) : Submonoid.powers r := ⟨r^k,k,rfl⟩

variable (M) in
def fraction (r : R) (k : ℕ) : M →ₗ[R] Loc r M :=
  (LocalizedModule.divBy (M := M) (power r k)).comp (unit M r)

theorem fraction_eq (r : R) (k : ℕ) (m : M) : fraction M r k m = LocalizedModule.mk m (power r k) := by
  simp [fraction,unit,LocalizedModule.liftOn_mk]

theorem clear (r : R) (k : ℕ) (m : M) : r^k • fraction M r k m = unit M r m := by
  rw [fraction_eq,IsLocalizedModule.mk_eq_mk']
  exact ((IsLocalizedModule.mk'_eq_iff (f := unit M r) (s := power r k) (m := m)).mp rfl).symm

variable (M) in
theorem inject (r : R) (k : ℕ) : Function.Injective (fun x : Loc r M => r^k • x) :=
  IsLocalizedModule.smul_injective (unit M r) (power r k)

theorem represent (r : R) (x : Loc r M) : ∃ k v, fraction M r k v = x := by
  obtain ⟨k,v,h⟩ := IsLocalizedModule.Away.surj (unit M r) r x
  exact ⟨k,v,inject M r k ((clear r k v).trans h.symm)⟩

theorem vanish (r : R) {x : M} (hx : unit M r x = 0) : ∃ k : ℕ, r^k • x = 0 := by
  obtain ⟨k,hk⟩ := IsLocalizedModule.Away.exists_of_eq r (hx.trans (map_zero (unit M r)).symm)
  exact ⟨k,hk.trans (smul_zero _)⟩

theorem shift (r : R) (k t : ℕ) (v : M) :
    fraction M r (k+t) (r^t • v) = fraction M r k v := by
  apply inject M r (k+t)
  dsimp only
  rw [clear,map_smul,← clear r k v,smul_smul,← pow_add,add_comm t]

variable (M) in
theorem units {r s : R} (h : r ∣ s) (u : Submonoid.powers r) :
    IsUnit (algebraMap R (Module.End R (Loc s M)) u) := by
  obtain ⟨k,hk⟩ := u.prop
  rw [← hk,map_pow]
  refine IsUnit.pow _ ?_
  obtain ⟨c,hc⟩ := h
  have hu := IsLocalizedModule.Away.isUnit_algebraMap (unit M s) s
  let f := algebraMap R (Module.End R (Loc s M))
  have he : f s = f r * f c := (congrArg f hc).trans (map_mul f _ _)
  have he' : f s = f c * f r := (congrArg f (hc.trans (mul_comm _ _))).trans (map_mul f _ _)
  have hb : Function.Bijective (f s) := (Module.End.isUnit_iff _).mp hu
  apply (Module.End.isUnit_iff _).mpr
  constructor
  · intro x y hxy
    apply hb.1
    rw [he']
    exact congrArg (f c) hxy
  · intro y
    obtain ⟨x,hx⟩ := hb.2 y
    rw [he] at hx
    exact ⟨f c x,hx⟩

variable (M) in
def restrict {r s : R} (h : r ∣ s) : Loc r M →ₗ[R] Loc s M :=
  LocalizedModule.lift _ (unit M s) (units M h)

theorem restrict_unit {r s : R} (h : r ∣ s) (v : M) :
    restrict M h (unit M r v) = unit M s v :=
  DFunLike.congr_fun (LocalizedModule.lift_comp _ (unit M s) (units M h)) v

end Away

end SharpPeriods.Koszul
