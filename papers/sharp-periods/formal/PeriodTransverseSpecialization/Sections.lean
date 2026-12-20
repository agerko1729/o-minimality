module

public import PeriodTransverseSpecialization.Normal

@[expose] public section

/-!
# Sections supported on the smooth hypersurface
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## Primitives in the finite jet module
-/

section t9prim

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  (g : R)
open Finsupp (single)

def reciprocal (R : Type) [CommRing R] [Algebra ℂ R] (j : ℕ) := algebraMap ℂ R (↑(j+1):ℂ)⁻¹

theorem inverse (j : ℕ) : (↑(j+1):R)*reciprocal R j=1 := by
  rw [reciprocal,← map_natCast (algebraMap ℂ R),← map_mul,mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j),map_one]

def primitive (R M : Type) [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M] : Module.End R (Jet M) :=
  Finsupp.lsum R fun j => reciprocal R j • Finsupp.lsingle (j+1)

theorem integrate (j : ℕ) (v : M) : primitive R M (single j v) = reciprocal R j • single (j+1) v :=
  Finsupp.lsum_single ..

theorem integrated (v : Jet M) : down R M (primitive R M v) = v := by
  have he : down R M * primitive R M = 1 := Finsupp.lhom_ext (fun j w => by
    rw [Module.End.mul_apply,integrate,map_smul,lower,Nat.add_sub_cancel,← mul_smul,mul_comm,inverse,one_smul]
    rfl)
  exact LinearMap.congr_fun he v

theorem constant_jet (v : Jet M) (h : down R M v=0) : v=single 0 (v 0) := by
  ext j
  cases j with
  | zero => simp
  | succ j =>
    have hz := DFunLike.congr_fun h j
    rw [down_at,Finsupp.zero_apply] at hz
    rw [show v (j+1)=0 from by
      rw [← one_smul R (v (j+1)),← inverse j, mul_comm,mul_smul,hz,smul_zero]]
    simp

theorem starts (v : Jet M) : primitive R M v 0 = 0 := by
  induction v using Finsupp.induction_linear with
  | single j v => simp [integrate]
  | zero => simp
  | add _ _ a b => simp [a,b]

theorem next (v : Jet M) (j : ℕ) : primitive R M v (j+1)=reciprocal R j • v j := by
  have hh := DFunLike.congr_fun (integrated (R := R) v) j
  rw [down_at] at hh
  rw [← hh,← mul_smul,mul_comm,inverse,one_smul]

omit [Algebra ℂ R] in
theorem commute (v : Jet M) : down R M (target M g v) = target M g (down R M v) :=
  by rw [multiply,multiply,map_sub,map_smul]

omit [Algebra ℂ R] in
theorem start (v : M) : target M g (single 0 v) = single 0 (g • v) := by
  rw [multiply,lower,Nat.cast_zero,zero_smul,sub_zero,Finsupp.smul_single]

end t9prim

/-!
## Sections supported on the smooth hypersurface
-/

section t9support

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (h : A.V 1 = ⊤)
def supported := (g • (1 : Module.End R (Piece A 1))).ker
def project : Jet M →ₗ[R] Piece A 1 :=
  (above A 1).mkQ.codRestrict (piece A 1) (fun v => ⟨v,h.ge Submodule.mem_top,rfl⟩)

theorem project_zero (v : Jet M) : project A h v = 0 ↔ ∃ w,target M g w = v := by
  change mark A 1 v (h.ge Submodule.mem_top) = 0 ↔ _
  rw [zero,late A h]
  rfl

theorem kills (w : Jet M) : project A h (target M g w) = 0 := (project_zero _ _ _).mpr ⟨w,rfl⟩

theorem source (v : Jet M) : g • project A h v = project A h (down R M v) := by
  have he := kills A h v
  rw [multiply,map_sub,map_smul,sub_eq_zero] at he
  exact he

def sectionMap : M →ₗ[R] supported A :=
  ((project A h).comp (Finsupp.lsingle 0)).codRestrict _ (fun v => by
    change g • project A h (Finsupp.single 0 v) = 0
    rw [source,lower,Nat.cast_zero,zero_smul,map_zero])

theorem represent {v : Jet M} (hv : project A h v ∈ supported A) :
    ∃ w,down R M v = target M g w := by
  change g • project A h v = 0 at hv
  rw [source,project_zero] at hv
  obtain ⟨w,hw⟩ := hv
  exact ⟨w,hw.symm⟩

def reduced (g : R) (v w : Jet M) := v - target M g (primitive R M w)
theorem constant {v w : Jet M} (he : down R M v = target M g w) :
    (sectionMap A h (reduced g v w 0)).val = project A h v := by
  have hu : down R M (reduced g v w) = 0 := by rw [reduced,map_sub,commute,integrated,he,sub_self]
  change project A h (Finsupp.single 0 _) = _
  rw [← constant_jet _ hu,reduced,map_sub,kills,sub_zero]

theorem onto : Surjective (sectionMap A h) := by
  rintro ⟨x,hx⟩
  obtain ⟨v,hv,rfl⟩ := surjective A 1 x
  obtain ⟨w,hw⟩ := represent A h hx
  exact ⟨_,Subtype.ext (constant A h hw)⟩

variable [Algebra.Smooth ℂ R] [Module.Finite R M] [Module.Projective R M]
include A h in
theorem injective : Injective (target M g) := by
  have _ := SpecializationAffine.reduced (R := R)
  have he := SpecializationRelative.injective A _ (SpecializationAffine.functions_uniform g)
    (saturated_zero g) (a := 1) zero_lt_one
  exact fun _ _ e => he (h.ge Submodule.mem_top) (h.ge Submodule.mem_top) e

theorem kernel (v : M) : sectionMap A h v = 0 ↔ ∃ w,g • w = v := by
  rw [Subtype.ext_iff]
  change project A h (Finsupp.single 0 v)=0 ↔ _
  rw [project_zero]
  constructor
  · rintro ⟨w,hw⟩
    have hz : down R M w=0 := by
      apply injective A h
      rw [← commute,hw,lower,Nat.cast_zero,zero_smul,map_zero]
    rw [constant_jet _ hz,start] at hw
    exact ⟨_,Finsupp.single_injective _ hw⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,start g w⟩

end t9support

end
end SharpPeriods.TransverseSpecialization
