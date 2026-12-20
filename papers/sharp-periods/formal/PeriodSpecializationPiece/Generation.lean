module

public import PeriodSpecializationPiece.Variation

@[expose] public section

/-!
# Finite generation of the specialized tangential differential module
-/

namespace SharpPeriods.SpecializationPiece

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

open scoped Classical
variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (a : ℚ)

def invariant (F : FormalConnection.Flat R M) (U : Submodule R M) := ∀ d, MapsTo (F.apply d) U U

def Generated (F : FormalConnection.Flat R M) :=
  ∃ c : Finset M,∀ L : Submodule R M,invariant F L → (∀ u ∈ c,u ∈ L) → L = ⊤

def pull (L : Submodule R (Piece A a)) :=
  A.V a ⊓ (L.map (piece A a).subtype).comap (above A a).mkQ

theorem member (L : Submodule R (Piece A a)) {v : Jet M} (hv : v ∈ A.V a) :
    v ∈ pull A a L ↔ mark A a v hv ∈ L := by
  constructor
  · rintro ⟨_,w,hw,he⟩
    rwa [← show w = mark A a v hv from Subtype.ext he]
  exact fun h => ⟨hv,_,h,rfl⟩

theorem pull_stable (L : Submodule R (Piece A a)) (h : invariant (connection A a) L)
    (he : MapsTo (N A a) L L) : Stable F g (pull A a L) := by
  let T := A.stable a
  refine ⟨fun v hv => (member _ _ _ (T.t hv.1)).mpr ?_,fun v hv => ?_,
    fun d v hv => (member _ _ _ (T.fields d hv.1)).mpr (h d ((member _ _ _ hv.1).mp hv))⟩
  · rw [(zero A a _).mpr (enter A (lt_add_one _) (A.x _ hv.1))]
    exact L.zero_mem
  have hk := he ((member _ _ _ hv.1).mp hv)
  have hs := (member A a L (closed A a a hv.1)).mpr hk
  have e := (pull A a L).add_mem hs ((pull A a L).smul_mem (cast R a) hv)
  change (euler M g v - cast R a • v) + cast R a • v ∈ pull A a L at e
  rwa [sub_add_cancel] at e

theorem horizontal_pow {H : FormalConnection.Flat R M} {p : Module.End R M}
    (h : Horizontal H H p) (k : ℕ) : Horizontal H H (p^k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => intro d x; rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

theorem generated (h : Uniform A) : Generated (connection A a) := by
  obtain ⟨k,hk⟩ := nilpotent A a h
  obtain ⟨s,hs,he⟩ := A.coherent a
  let p := fun i : (↥s × Fin k) => (N A a ^ i.2.val) (mark A a i.1.val (hs _ i.1.prop))
  refine ⟨Finset.univ.image p,fun U hu he' => ?_⟩
  let L := ⨅ j : ℕ,U.comap (N A a ^ j)
  have iff' (w) : w ∈ L ↔ ∀ j : ℕ,(N A a ^ j) w ∈ U := Submodule.mem_iInf _
  have hi : invariant (connection A a) L := by
    intro d w hw
    apply (iff' _).mpr
    intro j
    rw [← horizontal_pow (N_horizontal A a) j]
    exact hu d ((iff' _).mp hw j)
  have hn : MapsTo (N A a) L L := fun w hw => (iff' _).mpr fun j => by
    rw [← Module.End.mul_apply,← pow_succ]
    exact (iff' _).mp hw _
  have hL : A.V a ≤ pull A a L := he _ (pull_stable A a L hi hn) (fun v hv =>
    (member _ _ _ (hs v hv)).mpr ((iff' _).mpr (fun j => by
      by_cases hl : j < k
      · exact he' _ (Finset.mem_image_of_mem p (Finset.mem_univ (⟨v,hv⟩,⟨j,hl⟩)))
      rw [← Nat.sub_add_cancel (le_of_not_gt hl),pow_add,hk,mul_zero,LinearMap.zero_apply]
      exact U.zero_mem)))
  refine top_unique (fun w _ => ?_)
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  exact (iff' _).mp ((member _ _ _ hv).mp (hL hv)) 0

end
end SharpPeriods.SpecializationPiece
