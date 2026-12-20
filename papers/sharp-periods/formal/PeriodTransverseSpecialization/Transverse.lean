module

public import PeriodSpecializationComparison.Theorem

@[expose] public section

/-!
# The entire graph occurs at index one
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## The transverse graph is concentrated at positive integral jumps
-/

section t9all

open Finsupp (single)
variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g)

def Transverse (g : R) := ∃ (d : Derivation ℂ R R) (c : R), d g = 1+c*g

theorem along_single (d : Derivation ℂ R R) (j : ℕ) (v : M) :
    along F g d (single j v) = single j (F.apply d v) - d g • single (j+1) v := by
  rw [along,AddMonoidHom.sub_apply]
  change Finsupp.mapRange (F.apply d) (F.apply d).map_zero (single j v) - d g • up R M (single j v) = _
  rw [Finsupp.mapRange_single,raise]

omit [Algebra ℂ R] in
theorem diagonal (j : ℕ) (v : M) :
    g • single (j+1) v = euler M g (single j v) + (j:R) • single j v := by
  rw [weyl,raise,multiply,lower,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  abel

theorem generated (h : Transverse g) (a : ℚ) (h₀ : ∀ v : M,single 0 v ∈ A.V a) : A.V a = ⊤ := by
  obtain ⟨d,c,hd⟩ := h
  let L := A.V a
  have all (j : ℕ) (v : M) : single j v ∈ L := by
    induction j generalizing v with
    | zero => exact h₀ v
    | succ j ih =>
      have he := L.sub_mem (ih (F.apply d v)) ((A.stable a).fields d (ih v))
      rw [along_single,sub_sub_cancel,hd,add_smul,one_smul,mul_smul,diagonal] at he
      exact (L.add_mem_iff_left (L.smul_mem c (L.add_mem ((A.stable a).E (ih v)) (L.smul_mem _ (ih v))))).mp he
  refine top_unique (fun v hv => ?_)
  clear hv
  induction v using Finsupp.induction_linear with
  | zero => exact L.zero_mem
  | add _ _ h k => exact L.add_mem h k
  | single j v => exact all j v

theorem initial [Module.Finite R M] (h : Transverse g) : ∃ a,A.V a = ⊤ := by
  classical
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  obtain ⟨a,ha⟩ := common A (s.image (single 0))
  refine ⟨a,generated A h a (fun v => ?_)⟩
  have hh : ⊤ ≤ (A.V a).comap (Finsupp.lsingle 0) := by
    rw [← hs,Submodule.span_le]
    exact fun _ hv => ha _ (Finset.mem_image_of_mem _ hv)
  exact hh Submodule.mem_top

end t9all

/-!
## The entire graph occurs at index one
-/

section t9one

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g)

theorem improve {a b : ℚ} (h : A.V a = ⊤) (hb : b ≤ 1) (ha : b ≤ a+1) : A.V b = ⊤ := by
  let _ := Module.compHom M (algebraMap ℂ R)
  let _ := IsScalarTower.of_compHom ℂ R M
  refine top_unique (fun v _ => ?_)
  have hm : v ∈ A.V a := h.ge Submodule.mem_top
  apply SpecializationRoots.strip ((pre A).stable b) (c := 0) _ ((pre A).interval a b hm)
  · rw [SpecializationRoots.eval,Rat.cast_zero,zero_smul,sub_zero]
    exact A.decreasing ha (A.x a (h.ge Submodule.mem_top))
  intro hx
  linarith [hx.2]

theorem top [Module.Finite R M] (h : Transverse g) : A.V 1 = ⊤ := by
  obtain ⟨a,ha⟩ := initial A h
  obtain ⟨k,hk⟩ := exists_nat_gt (1-a)
  have h' (j : ℕ) (hj : j ≤ k) : A.V (1-k+j)=⊤ := by
    induction j with
    | zero => exact top_unique (ha.ge.trans (A.decreasing (by push_cast;linarith)))
    | succ j ih =>
      have he : (j+1:ℚ) ≤ k := by exact_mod_cast hj
      exact improve A (ih (by omega)) (by push_cast;linarith) (by push_cast;linarith)
  simpa only [sub_add_cancel] using h' k le_rfl

variable (h : A.V 1=⊤)
include h in
theorem early {a : ℚ} (ha : a ≤ 1) : A.V a=⊤ := top_unique (h.ge.trans (A.decreasing ha))

include h in
theorem late : above A 1 = (target M g).range := by
  apply le_antisymm
  · obtain ⟨b,hb,he⟩ := gap A 1
    rw [he,← sub_add_cancel b 1,LinearMap.range_eq_map]
    exact (A.positive _ (by linarith)).trans (Submodule.map_mono le_top)
  rintro _ ⟨v,rfl⟩
  exact enter A (lt_add_one _) (A.x 1 (h.ge Submodule.mem_top))

include h in
theorem early_vanish {a : ℚ} (ha : a < 1) : Subsingleton (Piece A a) := by
  refine subsingleton_of_forall_eq 0 (fun w => ?_)
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  exact (zero _ _ _).mpr (enter A ha (h.ge Submodule.mem_top))

include h in
theorem no_residue : N A 1 = 0 := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v,hv,rfl⟩ := surjective A 1 w
  apply (zero A 1 (closed A 1 1 hv)).mpr
  rw [late A h,step,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Rat.cast_one,map_one,
    one_smul,weyl,add_sub_cancel_right]
  exact LinearMap.mem_range_self _ _

end t9one

end
end SharpPeriods.TransverseSpecialization
