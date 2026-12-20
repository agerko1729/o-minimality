module

public import PeriodSpecializationNearby.Nilpotence

@[expose] public section

/-!
# Adjacent grades are isomorphic away from the unipotent jump
-/

namespace SharpPeriods.SpecializationNearby

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode SpecializationCanonical SpecializationRoots SpecializationGrades

set_option autoImplicit false

noncomputable section

/-!
## Canonical and variation operators on rational grades
-/

section nPair

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable (a : ℚ)

theorem rising : Arrow A A a (a+1) (P.x 0) := moving 1 A.toPreV.x rfl

theorem falling : Arrow A A (a+1) a (P.d 0) := moving (-1)
  (fun c => by rw [← sub_eq_add_neg]; exact A.toPreV.d c) (by ring)

def X := (rising A a).map
def D := (falling A a).map

theorem linear_x : AlgebraicBundlePush.Linear (piece A a) (piece A (a+1)) (X A a) :=
  (rising A a).linear fun j v => DFunLike.congr_fun (SpecializationPush.invariant P j).symm.eq v

theorem linear_d : AlgebraicBundlePush.Linear (piece A (a+1)) (piece A a) (D A a) :=
  (falling A a).linear fun j v => DFunLike.congr_fun (P.invariant j).symm.eq v

variable [CharZero K]

theorem dx : (D A a).comp (X A a) = residue A a + (a:K) • 1 := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  apply Subtype.ext
  let u := (above A a).mkQ
  change u (P.d 0 (P.x 0 v)) = u (step P a v) + (a:K) • u v
  have hh := sub_eq_iff_eq_add'.mp (P.dx_apply 0 0 v)
  rw [ite_eq_left rfl] at hh
  rw [hh,map_add,step,SpecializationRoots.eval,Rat.cast_sub,Rat.cast_one,map_sub,map_smul,sub_smul,one_smul]
  change u (P.x 0 (P.d 0 v)) + u v = u (P.x 0 (P.d 0 v)) - ((a:K) • u v - u v) + (a:K) • u v
  abel

omit [CharZero K] in
theorem xd : (X A a).comp (D A a) = residue A (a+1) + (a:K) • 1 := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective A (a+1) w
  apply Subtype.ext
  let u := (above A (a+1)).mkQ
  change u (P.x 0 (P.d 0 v)) = u (step P (a+1) v) + (a:K) • u v
  rw [step,add_sub_cancel_right,SpecializationRoots.eval,map_sub,map_smul,sub_add_cancel]
  rfl

end nPair

/-!
## Adjacent grades are isomorphic away from the unipotent jump
-/

section nIso

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable (a : ℚ)

theorem unit (g : Module.End K M) (h : IsNilpotent g) {x : K} (hx : x ≠ 0) : IsUnit (g + x • 1) := by
  have hu := (isUnit_iff_ne_zero.mpr hx).map (algebraMap K (Module.End K M))
  have hz := hu.mul (h.smul x⁻¹).isUnit_add_one
  rwa [← Algebra.smul_def,smul_add,smul_smul,mul_inv_cancel₀ hx,one_smul] at hz

variable [CharZero K]
theorem nonzero (ha : a ≠ 0) : Bijective (X A a) ∧ Bijective (D A a) := by
  have hv : (a:K) ≠ 0 := Rat.cast_ne_zero.mpr ha
  have h₁ : Bijective ((D A a) ∘ (X A a)) := by
    change Bijective ((D A a).comp (X A a))
    rw [dx]
    exact (Module.End.isUnit_iff _).mp (unit _ (nilpotent A a) hv)
  have h₂ : Bijective ((X A a) ∘ (D A a)) := by
    change Bijective ((X A a).comp (D A a))
    rw [xd]
    exact (Module.End.isUnit_iff _).mp (unit _ (nilpotent A (a+1)) hv)
  exact ⟨⟨h₁.1.of_comp,h₂.2.of_comp⟩,h₂.1.of_comp,h₁.2.of_comp⟩

theorem variation : (D A 0).comp (X A 0) = residue A 0 ∧
    (X A 0).comp (D A 0) = residue A (0+1) := by simp [dx,xd]

end nIso

end
end SharpPeriods.SpecializationNearby
