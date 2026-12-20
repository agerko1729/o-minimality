module

public import PeriodSpecializationRelative.Division

@[expose] public section

/-!
# Strict positive division in saturated coefficient flags
-/

namespace SharpPeriods.SpecializationRelative

open Set Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

/-!
## Lattices of filtered graph jets and cancellation by the defining function
-/

section rFlags

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable (g : R) (L : ℕ → Submodule R M)

/-- Cancellation on the union of the components where the function is not identically zero. -/
def Saturated (U : Submodule R M) :=
  ∀ v : M, (∀ r : R, r*g=0 → r • v=0) → g • v ∈ U → v ∈ U

theorem saturated_zero [Module.Projective R M] [IsReduced R] : Saturated g (⊥ : Submodule R M) := by
  intro v hv hz
  change g • v = 0 at hz
  change v = 0
  by_contra h
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero R h
  apply hf
  have hh : f v * g = 0 := by rw [mul_comm,← smul_eq_mul,← map_smul,hz,map_zero]
  apply no_square
  rw [← smul_eq_mul,← map_smul,hv _ hh,map_zero]

theorem saturated_inf {U V : Submodule R M} (h : Saturated g U) (k : Saturated g V) :
    Saturated g (U ⊓ V) := fun v hv he => ⟨h v hv he.1,k v hv he.2⟩

theorem saturated_kernel {N : Type} [AddCommGroup N] [Module R N] [Module.Projective R N]
    [IsReduced R] (f : M →ₗ[R] N) : Saturated g f.ker := by
  intro v hv hz
  apply saturated_zero g (f v) (fun r hr => by rw [← map_smul,hv r hr,map_zero])
  rwa [← map_smul]

def flag : Submodule R (Jet M) where
  carrier := {v | ∀ j, v j ∈ L j}
  zero_mem' j := (L j).zero_mem
  add_mem' h k j := (L j).add_mem (h j) (k j)
  smul_mem' r _ h j := (L j).smul_mem r (h j)

theorem flag_target (hl : Antitone L) : MapsTo (target M g) (flag L) (flag L) := by
  intro v hv j
  rw [target_at]
  exact (L j).sub_mem ((L j).smul_mem _ (hv j)) ((L j).smul_mem _ (hl (Nat.le_succ j) (hv _)))

theorem inverse_flag (hl : Antitone L) (hs : ∀ j, Saturated g (L j))
    {v : Jet M} (ha : ∀ r,r*g=0 → r • v=0) (hv : target M g v ∈ flag L) : v ∈ flag L := by
  obtain ⟨k,hk⟩ := extent v
  have ht (j) (h : v (j+1) ∈ L (j+1)) : v j ∈ L j := by
    apply hs j (v j) (fun r hr => DFunLike.congr_fun (ha r hr) j)
    have hh := hv j
    rw [target_at] at hh
    convert (L j).add_mem hh ((L j).smul_mem ((j+1:ℕ):R) (hl (Nat.le_succ j) h)) using 1
    rw [sub_add_cancel]
  intro j
  rcases le_total k j with h | h
  · rw [hk j h];exact (L j).zero_mem
  induction h using Nat.decreasingInduction with
  | self => rw [hk _ le_rfl];exact (L k).zero_mem
  | of_succ j _ ih => exact ht j ih

end rFlags

/-!
## Strict positive division in saturated coefficient flags
-/

section rDivFlag

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M] [Module.Finite R M]
variable {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (U : KM (scalar R) g) (h : Uniform U)
include h

theorem from_scalar : A.V = tensor M U := unique A (fromScalar U F h)

theorem uniform_of_scalar : Uniform A := by
  unfold Uniform
  rw [from_scalar A U h]
  exact tensor_uniform _ h

variable [IsReduced R]

theorem annihilated {a : ℚ} (ha : 0 < a) {v : Jet M} (hv : v ∈ A.V a)
    {r : R} (hr : r*g=0) : r • v = 0 := by
  let f := r • (1 : Module.End R (Jet M))
  have hh : A.V a ≤ f.ker := by
    rw [from_scalar A U h]
    refine iSup_le fun m => ?_
    rintro _ ⟨w,hw,rfl⟩
    change r • copy m w = 0
    rw [← map_smul,killed U ha hw hr,map_zero]
  exact hh hv

theorem strict_division (L : ℕ → Submodule R M) (hl : Antitone L) (hs : ∀ j,Saturated g (L j))
    {a : ℚ} (ha : 0 < a) : (A.V a ⊓ flag L).map (target M g) = A.V (a+1) ⊓ flag L := by
  apply le_antisymm
  · rintro _ ⟨w,⟨hw,hf⟩,rfl⟩
    exact ⟨A.x _ hw,flag_target g L hl hf⟩
  rintro _ ⟨hw,hf⟩
  obtain ⟨v,hv,rfl⟩ := A.positive _ ha hw
  exact ⟨v,⟨hv,inverse_flag g L hl hs (fun _ hr => annihilated A U h ha hv hr) hf⟩,rfl⟩

theorem injective (hb : Saturated g (⊥ : Submodule R M)) {a : ℚ} (ha : 0 < a) :
    InjOn (target M g) (A.V a) := by
  intro v hv w hw he
  apply sub_eq_zero.mp
  have hf := inverse_flag g (fun _ => (⊥ : Submodule R M)) antitone_const (fun _ => hb)
    (fun _ hr => annihilated A U h ha ((A.V a).sub_mem hv hw) hr)
    (by rw [map_sub,he,sub_self]; exact Submodule.zero_mem _)
  exact Finsupp.ext hf

theorem division (hb : Saturated g (⊥ : Submodule R M)) (L : ℕ → Submodule R M)
    (hl : Antitone L) (hs : ∀ j,Saturated g (L j)) {a : ℚ} (ha : 0 < a) :
    BijOn (target M g) (↑(A.V a ⊓ flag L)) (↑(A.V (a+1) ⊓ flag L)) := by
  rw [← strict_division A U h L hl hs ha]
  exact ⟨fun v hv => ⟨v,hv,rfl⟩,(injective A U h hb ha).mono (fun _ h => h.1),fun _ h => h⟩

end rDivFlag

end
end SharpPeriods.SpecializationRelative
