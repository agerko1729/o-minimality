module

public import PeriodSpecializationAffine.Localization

@[expose] public section

/-!
# A common scalar filtration on the affine coordinate ring
-/

namespace SharpPeriods.SpecializationAffine

open Set Function SpecializationRelative SpecializationBaseChange

set_option autoImplicit false

noncomputable section

/-!
## Comparing filtrations on the intersection of two principal opens
-/

section dOverlap

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (x y : R)

def through : Away x →ₐ[ℂ] Away (cut y x) :=
  IsLocalization.Away.liftAlgHom x (f := (cut (cut y x)).comp (cut y)) (unit _)

theorem factor {T : Type} [CommRing T] [Algebra ℂ T] (f : R →ₐ[ℂ] T) (h : IsUnit (f x)) :
    (IsLocalization.Away.liftAlgHom x h).comp (cut x) = f := by
  ext a
  exact IsLocalization.Away.lift_eq (S := Away x) x (g := f.toRingHom) h a

theorem square : (through x y).comp (cut x) = (cut (cut y x)).comp (cut y) :=
  factor x _ (unit (cut y x))

theorem through_etale : (through x y).toRingHom.FormallyEtale := by
  have he : (cut x).toRingHom.FormallyUnramified := RingHom.formallyUnramified_algebraMap.mpr inferInstance
  apply RingHom.FormallyEtale.of_comp he
  change ((through x y).comp (cut x)).toRingHom.FormallyEtale
  rw [square]
  exact (etale y).comp (etale (cut y x))

variable {g : R}
variable (A : KM (scalar (Away x)) (cut x g)) (B : KM (scalar (Away y)) (cut y g))
  [Algebra.Smooth ℂ (Away x)] [Algebra.Smooth ℂ (Away y)] (h : Uniform A) (k : Uniform B)
include h k

theorem overlap (a : ℚ) :
    expand (through x y) (A.V a) = expand (cut (cut y x)) (B.V a) :=
  agrees (through x y) A (through_etale _ _) h (AlgHom.congr_fun (square x y) g)
    (extend (cut (cut y x)) B (etale _) k) a

theorem transfer {a : ℚ} {v : Jet R} (hv : push (cut x) v ∈ A.V a) :
    ∃ n,push (cut y) (x ^ n • v) ∈ B.V a := by
  have hh := lift (through x y) hv
  rw [overlap x y A B h k,compose,square,← compose] at hh
  obtain ⟨n,hn⟩ := detect (cut y x) (B.V a) hh
  refine ⟨n,?_⟩
  rwa [pushed_smul,map_pow]

end dOverlap

/-!
## A common scalar filtration on the affine coordinate ring
-/

section dCover

open scoped Classical
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem standard [Algebra.IsStandardSmooth ℂ R] (g : R) :
    IsReduced R ∧ ∃ A : KM (scalar R) g, Uniform A := by
  obtain ⟨n,t,d,h⟩ := Variation.SmoothBase.standard_coordinates R
  let C := AffineArithmetic.coframe h
  exact ⟨RationalSections.reduced (SpecializationModules.etale h),structureSheaf C g,
    bound (SpecializationLaurent.canonical C g)⟩

structure Cover (g : R) where
  s : Finset R
  full : Ideal.span (s : Set R)=⊤
  std : ∀ i : s,Algebra.IsStandardSmooth ℂ (Away i.val)
  B : ∀ i : s,KM (scalar (Away i.val)) (cut i.val g)
  nil : ∀ i,Uniform (B i)

theorem cover [Algebra.Smooth ℂ R] (g : R) : Nonempty (Cover g) := by
  obtain ⟨s,hs,h⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth ℂ R
  obtain ⟨u,hu,hv⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  have hb (i : u) : Algebra.IsStandardSmooth ℂ (Away i.val) := h i.val (hu i.prop)
  have ht (i : u) : ∃ A : KM (scalar (Away i.val)) (cut i.val g), Uniform A := by
    let _ := hb i
    exact (standard _).2
  choose B he using ht
  exact ⟨⟨u,hv,hb,B,he⟩⟩

namespace Cover
variable {g : R} (C : Cover g)

def V (a : ℚ) := ⨅ i : C.s,pull (cut i.val) ((C.B i).V a)

theorem mem {a : ℚ} {v : Jet R} : v ∈ C.V a ↔ ∀ i,push (cut i.val) v ∈ (C.B i).V a :=
  Submodule.mem_iInf _

theorem clear {a : ℚ} (i : C.s) {v : Jet R} (h : push (cut i.val) v ∈ (C.B i).V a) :
    ∃ k,i.val ^ k • v ∈ C.V a := by
  have kj (j : C.s) : ∃ k,push (cut j.val) (i.val ^ k • v) ∈ (C.B j).V a := by
    let _ := C.std i
    let _ := C.std j
    exact transfer _ _ (C.B i) (C.B j) (C.nil i) (C.nil j) h
  choose k hk using kj
  exact ⟨Finset.univ.sup k,C.mem.mpr fun j =>
    raised _ (pull (cut j.val) ((C.B j).V a)) (hk j) (Finset.le_sup (Finset.mem_univ j))⟩

theorem numerator {a : ℚ} (i : C.s) {v : Jet (Away i.val)} (h : v ∈ (C.B i).V a) :
    SpecializationAffine.numerator i.val (C.V a) v := by
  obtain ⟨l,w,he⟩ := represents _ v
  have hh : push (cut i.val) w ∈ (C.B i).V a := by rw [← he];exact Submodule.smul_mem _ _ h
  obtain ⟨k,hk⟩ := C.clear i hh
  refine ⟨k+l,i.val^k • w,hk,?_⟩
  rw [pushed_smul,map_pow,← he,pow_add,mul_smul]

theorem recovers (i : C.s) (a : ℚ) : expand (cut i.val) (C.V a) = (C.B i).V a := by
  apply le_antisymm ((pair _ _ _).mpr (iInf_le _ i))
  intro v hv
  obtain ⟨k,w,hw,he⟩ := C.numerator i hv
  apply cancel _ ((unit _).pow k)
  rw [he]
  exact lift _ hw

end Cover

end dCover

end
end SharpPeriods.SpecializationAffine
