module

public import PeriodAffineArithmetic.Coframe
public import PeriodRationalSections.Horizontal
public import PeriodSpecializationBaseChange.Theorem

@[expose] public section

/-!
# Detecting submodule membership on a principal cover
-/

namespace SharpPeriods.SpecializationAffine

open Set Function SpecializationRelative SpecializationBaseChange

set_option autoImplicit false

noncomputable section

/-!
## Clearing denominators in localized graph jets
-/

section dLocal

variable {R : Type} [CommRing R] [Algebra ℂ R]
abbrev Away (x : R) := _root_.Localization.Away x
def cut (x : R) : R →ₐ[ℂ] Away x := IsScalarTower.toAlgHom ℂ R (Away x)
variable (x : R)

theorem etale : (cut x).toRingHom.FormallyEtale :=
  RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization (Submonoid.powers x))
theorem unit : IsUnit (cut x x) := IsLocalization.Away.algebraMap_isUnit x

omit [Algebra ℂ R] in
theorem raised {V : Type} [AddCommGroup V] [Module R V] (Q : Submodule R V)
    {v : V} {k l : ℕ} (h : x^k • v ∈ Q) (hl : k ≤ l) : x^l • v ∈ Q := by
  rw [← Nat.sub_add_cancel hl,pow_add,mul_smul]
  exact Q.smul_mem _ h

theorem annihilator {v : Jet R} (h : push (cut x) v=0) : ∃ k,x^k • v=0 := by
  have he (j : ℕ) : ∃ k,x^k * v j=0 := by
    obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (S := Away x) x
      ((show cut x (v j) = 0 from DFunLike.congr_fun h j).trans (map_zero (cut x)).symm)
    exact ⟨k,by simpa only [mul_zero] using hk⟩
  choose k hk using he
  refine ⟨v.support.sup k,?_⟩
  ext j
  change x^_ * v j = 0
  by_cases h : j ∈ v.support
  · exact raised x (⊥ : Submodule R R) (hk j) (Finset.le_sup h)
  rw [Finsupp.notMem_support_iff.mp h,mul_zero]

def numerator (Q : Submodule R (Jet R)) (v : Jet (Away x)) :=
  ∃ (k : ℕ) (w : Jet R),w ∈ Q ∧ cut x x ^ k • v = push (cut x) w

theorem numerator_add (Q : Submodule R (Jet R)) {v w : Jet (Away x)}
    (h : numerator x Q v) (h' : numerator x Q w) : numerator x Q (v+w) := by
  obtain ⟨k,a,ha,he⟩ := h
  obtain ⟨l,b,hb,hf⟩ := h'
  refine ⟨k+l,x^l • a + x^k • b,Q.add_mem (Q.smul_mem _ ha) (Q.smul_mem _ hb),?_⟩
  rw [map_add,pushed_smul,pushed_smul,map_pow,map_pow,← he,← hf,smul_add,← mul_smul,← mul_smul,
    pow_add,mul_comm (cut x x ^ l)]

theorem numerator_smul (Q : Submodule R (Jet R)) {v : Jet (Away x)}
    (c : Away x) (h : numerator x Q v) : numerator x Q (c • v) := by
  obtain ⟨k,w,hw,he⟩ := h
  obtain ⟨l,r,hr⟩ := IsLocalization.Away.surj x c
  change c * cut x x ^ l = cut x r at hr
  refine ⟨l+k,r • w,Q.smul_mem r hw,?_⟩
  rw [pushed_smul,← he,← hr,← mul_smul,← mul_smul,pow_add,mul_comm _ c,mul_assoc]

theorem clear (Q : Submodule R (Jet R)) {v : Jet (Away x)} (hv : v ∈ expand (cut x) Q) :
    numerator x Q v := by
  change v ∈ Submodule.span (Away x) _ at hv
  induction hv using Submodule.span_induction with
  | mem _ h => obtain ⟨w,hw,rfl⟩ := h;exact ⟨0,w,hw,by simp⟩
  | zero => exact ⟨0,0,Q.zero_mem,by simp⟩
  | add _ _ _ _ h k => exact numerator_add _ _ h k
  | smul a _ _ h => exact numerator_smul _ _ a h

end dLocal

/-!
## Detecting submodule membership on a principal cover
-/

section dDetect

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (x : R) (Q : Submodule R (Jet R))

theorem detect {v : Jet R} (h : push (cut x) v ∈ expand (cut x) Q) : ∃ k,x^k • v ∈ Q := by
  obtain ⟨k,w,hw,he⟩ := clear x Q h
  have hh : push (cut x) (x^k • v - w) = 0 := by
    rw [map_sub,pushed_smul,map_pow,he,sub_self]
  obtain ⟨l,hl⟩ := annihilator x hh
  rw [smul_sub,← mul_smul,← pow_add,sub_eq_zero] at hl
  exact ⟨_,hl.symm ▸ Q.smul_mem _ hw⟩

theorem top : expand (cut x) ⊤ = ⊤ := by
  apply top_unique
  intro v hv
  clear hv
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ a b => exact Submodule.add_mem _ a b
  | single j m =>
    have h := lift (cut x) (show Finsupp.single j (1:R) ∈ (⊤ : Submodule R (Jet R)) from Submodule.mem_top)
    simpa [single] using (expand (cut x) ⊤).smul_mem m h

theorem represents (v : Jet (Away x)) : ∃ k w,cut x x ^ k • v = push (cut x) w := by
  obtain ⟨k,w,_,h⟩ := clear x ⊤ (v := v) (by rw [top];exact Submodule.mem_top)
  exact ⟨k,w,h⟩

omit [Algebra ℂ R] in
theorem cancel {M : Type} [AddCommGroup M] [Module R M] (Q : Submodule R M)
    {t : R} (h : IsUnit t) {v : M} (hv : t • v ∈ Q) : v ∈ Q := by
  obtain ⟨u,rfl⟩ := h
  simpa only [← mul_smul,Units.inv_mul,one_smul] using Q.smul_mem (↑u⁻¹ :R) hv

variable (s : Finset R) (hs : Ideal.span (s : Set R) = ⊤)
include hs in
theorem local_mem {v : Jet R} (h : ∀ i : s,push (cut i.val) v ∈ expand (cut i.val) Q) : v ∈ Q :=
  Q.mem_of_span_eq_top_of_smul_pow_mem _ hs v fun i => detect _ _ (h i)

end dDetect

end
end SharpPeriods.SpecializationAffine
