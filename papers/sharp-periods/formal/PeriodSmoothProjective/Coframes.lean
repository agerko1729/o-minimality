module

public import PeriodSpread.Lifts
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import PeriodProper.Theorem
public import PeriodProj.Overlaps

@[expose] public section

/-!
# Étale coframes on standard smooth projective charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj

open scoped BigOperators

open MvPolynomial

/-!
## Completing the chosen Jacobian minor with the remaining coordinates
-/

section Complete

open Matrix Algebra

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {m n : ℕ}
  (P : PreSubmersivePresentation K R (Fin m) (Fin n))

def slots := Set.range P.map

abbrev rest := ↥(slots P)ᶜ

def permutation : Fin n ⊕ rest P ≃ Fin m := by
  classical
  exact ((Equiv.ofInjective P.map P.map_inj).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)

def equations : Fin m → MvPolynomial (Fin m) K :=
  Sum.elim P.relation (fun i : rest P => X i.val) ∘ (permutation P).symm

theorem inl (u : Fin n) : permutation P (.inl u) = P.map u := rfl
theorem inr (v : rest P) : permutation P (.inr v) = v.val := rfl

theorem chosen (u : Fin n) : equations P (P.map u) = P.relation u := by
  simp only [equations,Function.comp_apply,← inl P u,Equiv.symm_apply_apply,Sum.elim_inl]

theorem complementary (v : rest P) : equations P v = X v.val := by
  unfold equations
  rw [Function.comp_apply,← inr P v,Equiv.symm_apply_apply]
  rfl

theorem relations : equations P '' slots P = Set.range P.relation := by
  simp only [slots,← Set.range_comp]
  rw [show equations P ∘ P.map = P.relation from funext (chosen P)]

def evalAt := (aeval (R := K) P.val).toRingHom
def jac := Arithmetic.jacobian (evalAt P) (equations P)
def minor : Matrix (Fin n) (Fin n) R := (P.jacobiMatrix.map (evalAt P))ᵀ

theorem equation_block (i j : Fin n) : jac P (P.map i) (P.map j) = minor P i j := by
  simp only [jac,Arithmetic.jacobian,chosen,minor,transpose_apply,Matrix.map_apply,
    PreSubmersivePresentation.jacobiMatrix_apply]

theorem parameter_block (i : rest P) (j : Fin m) : jac P i.val j = if i.val = j then 1 else 0 := by
  simp [jac,Arithmetic.jacobian,complementary,pderiv_X,Pi.single_apply,eq_comm]

theorem det_complete : (jac P).det = P.jacobian := by
  classical
  let e := permutation P
  let B : Matrix (Fin n) (rest P) R := fun i j => jac P (P.map i) j.val
  have he : (jac P).submatrix e e = fromBlocks (minor P) B 0 1 := by
    ext (i|i) (j|j)
    · exact equation_block P i j
    · rfl
    · change jac P i.val (P.map j) = 0
      rw [parameter_block,ite_eq_right (show i.val ≠ P.map j from fun h => i.prop ⟨j,h.symm⟩)]
    · change jac P i.val j.val = (1 : Matrix (rest P) (rest P) R) i j
      simp only [parameter_block,one_apply,Subtype.ext_iff]
  rw [← det_submatrix_equiv_self e,he,det_fromBlocks_zero₂₁,det_one,mul_one,minor,det_transpose,
    PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  rw [P.algebraMap_apply]
  exact ((evalAt P).map_det P.jacobiMatrix).symm

end Complete

/-!
## From a Mathlib submersive presentation to the ordinary étale coframe
-/

section Presentation

open Algebra

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {m n : ℕ}
  (P : SubmersivePresentation K R (Fin m) (Fin n))

def coordinates : Gauss.Coordinates K R where
  m := m
  poly := evalAt P.toPreSubmersivePresentation
  chart := equations P.toPreSubmersivePresentation
  unit := by change IsUnit (jac _).det; rw [det_complete]; exact P.jacobian_isUnit
  generates T h _ := by
    apply top_unique
    intro x _
    exact P.aeval_val_σ x ▸ h (P.σ x)

/-- The remaining variables give étale coordinates. -/
def presentation : Spread.Smooth K R where
  patch := coordinates P
  scalar := aeval_C P.val
  onto x := ⟨P.σ x,P.aeval_val_σ x⟩
  slots := slots P.toPreSubmersivePresentation
  equations := ⟨fun x => ⟨P.σ x,P.aeval_val_σ x⟩,by
    change RingHom.ker (evalAt P.toPreSubmersivePresentation) =
      Ideal.span (equations P.toPreSubmersivePresentation '' slots P.toPreSubmersivePresentation)
    rw [relations,P.span_range_relation_eq_ker]
    exact P.ker_eq_ker_aeval_val.symm⟩
  logarithmic := ∅

theorem ordinary [IsStandardSmooth K R] : ∃ Z : Spread.Smooth K R, Z.logarithmic = ∅ := by
  obtain ⟨ι,σ,hσ,hι,⟨Q⟩⟩ := (inferInstance : IsStandardSmooth K R).out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  exact ⟨presentation (Q.reindex (Fintype.equivFin _).symm (Fintype.equivFin _).symm),rfl⟩

end Presentation

/-!
## Étale coframes on all projective intersections from standard smooth single opens
-/

section Overlaps

open Koszul Algebra

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem away (f : A →ₐ[K] B) {q : A} (h : Proper.Localized f.toRingHom q) [IsStandardSmooth K A] :
    IsStandardSmooth K B := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have : IsLocalization.Away q B := h.away _ _
  have : IsStandardSmooth A B := IsStandardSmooth.localization_away q
  exact IsStandardSmooth.trans K A B

variable {ι : Type} [LinearOrder ι] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] (X : Sheaves.Space K R)

def basic (i : ι) : Face ι := ⟨{i},Finset.singleton_ne_empty i⟩

theorem intersections (hl : X.Localized) (h : ∀ i, IsStandardSmooth K (R (basic i)))
    (S : Face ι) : IsStandardSmooth K (R S) := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr S.prop
  have g : basic i ≤ S := Finset.singleton_subset_iff.mpr hi
  have := h i
  exact away (X.res g) (Proper.localizes hl g)

theorem frames (hl : X.Localized) (h : ∀ i, IsStandardSmooth K (R (basic i))) :
    ∃ F : ∀ i, Spread.Smooth K (R i), ∀ i, (F i).logarithmic = ∅ := by
  have hh (i : Face ι) : ∃ F : Spread.Smooth K (R i), F.logarithmic = ∅ := by
    have := intersections X hl h i
    exact ordinary
  choose F hF using hh
  exact ⟨F,hF⟩

variable (K) (p : ι → A)

def Standard := ∀ i, IsStandardSmooth K (Proj.chart K p (basic i))

variable {K p} (h : Standard K p)

def coframes : ∀ i, Spread.Smooth K (Proj.chart K p i) :=
  (frames (Proj.atlas K p) (Proj.localized K p) h).choose

theorem no_log (i : Face ι) : (coframes h i).logarithmic = ∅ :=
  (frames (Proj.atlas K p) (Proj.localized K p) h).choose_spec i

variable [Fintype ι]

def family := (Proper.no_boundary (Proj.atlas K p) (coframes h) (no_log h)).family

def atlas : Proper.Atlas (family h) :=
  (Proper.no_boundary (Proj.atlas K p) (coframes h) (no_log h)).atlas (Proj.quotient K p) (Proj.localized K p)

end Overlaps

/-!
## Composing two principal localizations with different parameters
-/

section Composite

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {f : R →+* S} {g : S →+* T} {a b : R} {q : S}

/-- Restrict a basic open further by a second basic open whose
equation comes from the first ring after clearing denominators. -/
theorem composite (hf : Proper.Localized f a) (hg : Proper.Localized g q)
    (hab : a ∣ b) {n : ℕ} (he : f b = f a ^ n * q) : Proper.Localized (g.comp f) b := by
  obtain ⟨w,hw⟩ := hab
  have clear (x : S) : ∃ k : ℕ, ∃ y : R, f y = f b ^ k * x := by
    obtain ⟨k,y,hy⟩ := hf.lift x
    exact ⟨k,w^k*y,by rw [map_mul,map_pow,hy,hw,map_mul,mul_pow]; ring⟩
  refine ⟨?_,?_,?_⟩
  · change IsUnit (g (f b))
    rw [he,map_mul,map_pow]
    exact ((hf.unit.map g).pow n).mul hg.unit
  · intro x
    obtain ⟨k,y,hy⟩ := hg.lift x
    let z := (f a^n)^k*y
    have hz : g z = g (f b)^k * x := by rw [show z = _ * y from rfl,map_mul,hy,he,map_mul,mul_pow,map_pow,mul_assoc]
    obtain ⟨l,v,hv⟩ := clear z
    refine ⟨l+k,v,?_⟩
    change g (f v) = g (f b)^(l+k) * x
    rw [hv,map_mul,map_pow,hz,pow_add,mul_assoc]
  · intro v hv
    obtain ⟨k,hk⟩ := hg.kill (f v) hv
    have hh : f (b^k*v) = 0 := by rw [map_mul,map_pow,he,mul_pow,mul_assoc,hk,mul_zero]
    obtain ⟨l,hl⟩ := hf.kill _ hh
    refine ⟨l+k,?_⟩
    rw [pow_add,mul_assoc,show b^l = w^l*a^l by rw [hw,mul_pow,mul_comm],mul_assoc,hl,mul_zero]

end Composite

end SharpPeriods.SmoothProj
