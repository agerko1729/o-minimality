module

public import PeriodAlgebraicBundleMotion
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

/-! # Weighted dilation of defining equations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCone
open AlgebraicBundleMotion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A] (w : ι → ℕ)
variable (u : ι→A) (a : A)
abbrev dilate (i : ι) := a^(w i)*u i
theorem monomial (d : ι →₀ ℕ) (b : K) :
    MvPolynomial.aeval (dilate w u a) (MvPolynomial.monomial d b) =
    a^(Finsupp.weight w d) * MvPolynomial.aeval u (MvPolynomial.monomial d b) := by
  rw [MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial,Finsupp.weight_apply]
  simp only [dilate,Finsupp.prod,Finsupp.sum,mul_pow,← pow_mul,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,smul_eq_mul]
  have e : ∑i∈d.support,w i*d i = ∑i∈d.support,d i*w i := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [e,mul_left_comm]
theorem scaling (p : Poly K ι) {k : ℕ} (h : MvPolynomial.IsWeightedHomogeneous w p k) :
    MvPolynomial.aeval (dilate w u a) p=a^k * MvPolynomial.aeval u p := by
  rw [MvPolynomial.as_sum p,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [monomial,h (MvPolynomial.mem_support_iff.mp hi)]
def Generated (I : Ideal (Poly K ι)) := ∃s : Set (Poly K ι),I=Ideal.span s ∧
    ∀p∈s,∃n,MvPolynomial.IsWeightedHomogeneous w p n
abbrev coordinate (f : Poly K ι →ₐ[K] A) (i : ι) := f (MvPolynomial.X i)
theorem coordinates (f : Poly K ι →ₐ[K] A) : MvPolynomial.aeval (coordinate f)=f :=
  MvPolynomial.algHom_ext fun _ => MvPolynomial.aeval_X ..
variable (f : Poly K ι →ₐ[K] A) (h : Generated w (RingHom.ker f))
include h in
theorem kernel : RingHom.ker f ≤ RingHom.ker (MvPolynomial.aeval (dilate w (coordinate f) a) : Poly K ι →ₐ[K] A) := by
  obtain ⟨s,he,hs⟩ := h
  rw [he,Ideal.span_le]
  intro p hp
  obtain ⟨k,hk⟩ := hs p hp
  have ht : f p=0 := show p∈RingHom.ker f from he.symm ▸ Ideal.subset_span hp
  change MvPolynomial.aeval _ p=0
  rw [scaling _ _ _ p hk,coordinates,ht,mul_zero]

end SharpPeriods.AlgebraicBundleCone


end

/-! ## The closed degree-zero locus of a weighted affine cone -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCone
open AlgebraicBundleMotion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A] (w : ι → ℕ)
variable [Algebra ℂ K] [Algebra ℂ A] [IsScalarTower ℂ K A]
    (f : Poly K ι →ₐ[K] A) (hf : Surjective f) (h : Generated w (RingHom.ker f))
def center := Ideal.span {b : A | ∃i,w i≠0 ∧ b=coordinate f i}
def base (t : ℝ) := algebraMap ℂ A (t:ℂ)
omit [Algebra ℂ K] [IsScalarTower ℂ K A] in
theorem variable_curve (i : ι) : ∃v,Curve (fun t:ℝ=>dilate w (coordinate f) (base t) i) v := by
  let a (t:ℝ) := (t:ℂ)^w i
  let b (t:ℝ) := (w i:ℂ)*(t:ℂ)^(w i-1)*1
  have ha (t) : HasDerivAt a (b t) t := Complex.ofRealCLM.hasDerivAt.pow (w i)
  have he (t) : dilate w (coordinate f) (base t) i = a t • coordinate f i := by
    rw [Algebra.smul_def,dilate,base,← map_pow]
  simp only [he]
  exact ⟨_,Curve.term _ _ _ ha (by unfold b;fun_prop)⟩
abbrev before := motion K (fun t => dilate w (coordinate f) (base t)) (variable_curve w f)
abbrev point (t : ℝ) := f.liftOfSurjective hf ((before w f).point t) (kernel w _ f h)
omit [Algebra ℂ K] [IsScalarTower ℂ K A] in
theorem rule (t : ℝ) (v : Poly K ι) : point w f hf h t (f v)=(before w f).point t v := by
  exact f.liftOfSurjective_apply hf _ _ v
def move : Motion K A A where
  point := point w f hf h
  varies x := by
    obtain ⟨v,rfl⟩ := hf x
    simp only [rule]
    exact (before w f).varies v
omit [Algebra ℂ K] [IsScalarTower ℂ K A] in
theorem eqn (t : ℝ) (i) :
    (move w f hf h).point t (coordinate f i)=(base t : A)^w i*coordinate f i :=
  (rule w f hf h t (MvPolynomial.X i)).trans (MvPolynomial.aeval_X ..)
def contraction : Contraction K (⊥:Ideal A) (center w f) where
  small := bot_le
  F := move w f hf h
  first _ := bot_le
  second t := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change (move w f hf h).point t (coordinate f i) ∈ center w f
    rw [eqn]
    exact (center w f).mul_mem_left _ (Ideal.subset_span ⟨i,hi,rfl⟩)
  zero := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change (move w f hf h).point 0 (coordinate f i)=0
    rw [eqn,base,Complex.ofReal_zero,map_zero,zero_pow hi,zero_mul]
  identity := by
    have hs : ((move w f hf h).point 1).comp f=f := by
      apply MvPolynomial.algHom_ext
      intro i
      change (move w f hf h).point 1 (coordinate f i)=coordinate f i
      rw [eqn,base,Complex.ofReal_one,map_one,one_pow,one_mul]
    apply AlgHom.ext
    intro b
    obtain ⟨u,rfl⟩ := hf b
    exact DFunLike.congr_fun hs u

end SharpPeriods.AlgebraicBundleCone


end

/-! ## Arbitrary affine cones with positive weights and no constant equations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCone
open AlgebraicBundleMotion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A] (w : ι → ℕ)
variable [Algebra ℂ K] [Algebra ℂ A] [IsScalarTower ℂ K A]
    (f : Poly K ι →ₐ[K] A) (hf : Surjective f) (h : Generated w (RingHom.ker f))
variable (hw : ∀i,w i≠0) (hw' : RingHom.ker f≤ RingHom.ker (MvPolynomial.aeval (0:ι→K) : Poly K ι →ₐ[K] K))
include hf hw hw' in
omit [Algebra ℂ K] [Algebra ℂ A] [IsScalarTower ℂ K A] in
theorem at_center : Algebra.Smooth K (A ⧸ center w f) := by
  let e := f.liftOfSurjective hf (MvPolynomial.aeval (0:ι→K)) hw'
  have he (i) : e (coordinate f i)=0 := by
    apply Eq.trans (f.liftOfSurjective_apply hf (MvPolynomial.aeval (0:ι→K)) hw' (MvPolynomial.X i))
    exact MvPolynomial.aeval_X ..
  have hi : center w f≤RingHom.ker e := Ideal.span_le.mpr (by rintro _ ⟨i,_,rfl⟩;exact he i)
  let C := A ⧸ center w f
  let q := Ideal.Quotient.mkₐ K (center w f)
  let g := IsScalarTower.toAlgHom K K C
  have hz (i) : q (coordinate f i)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,hw i,rfl⟩)
  have heq : (g.comp e).comp f=q.comp f := by
    apply MvPolynomial.algHom_ext;intro i
    change g (e (coordinate f i)) = q (coordinate f i)
    rw [he,hz,map_zero]
  have hb : Bijective g := by
    refine ⟨fun a b h' => ?_,fun y => ?_⟩
    · have hu : algebraMap K A a-algebraMap K A b∈center w f := Ideal.Quotient.eq.mp h'
      have hi' : e (algebraMap K A a-algebraMap K A b)=0 := hi hu
      rw [map_sub,e.commutes,e.commutes,sub_eq_zero] at hi'
      exact hi'
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z,rfl⟩ := hf x
    exact ⟨e (f z),DFunLike.congr_fun heq z⟩
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective g hb)

def Positive (I : Ideal (Poly K ι)) := ∃s : Set (Poly K ι),I=Ideal.span s ∧
    ∀p∈s,∃n,n≠0 ∧ MvPolynomial.IsWeightedHomogeneous w p n
omit [Algebra ℂ K] [Algebra ℂ A] [IsScalarTower ℂ K A] in
theorem Positive.generated {I : Ideal (Poly K ι)} (e : Positive w I) : Generated w I := by
  obtain ⟨s,hs,he⟩ := e
  exact ⟨s,hs,fun p hp => ⟨_,(he p hp).choose_spec.2⟩⟩
omit [Algebra ℂ K] [Algebra ℂ A] [IsScalarTower ℂ K A] in
theorem Positive.origin {I : Ideal (Poly K ι)} (e : Positive w I) :
    I≤RingHom.ker (MvPolynomial.aeval (0:ι→K) : Poly K ι →ₐ[K] K) := by
  obtain ⟨s,rfl,he⟩ := e
  apply Ideal.span_le.mpr
  intro p hp
  obtain ⟨n,hn,hp⟩ := he p hp
  have z := scaling w (0:ι→K) 0 p hp
  rw [show dilate w 0 (0:K)=0 from funext fun i => mul_zero _,zero_pow hn,zero_mul] at z
  exact z

end SharpPeriods.AlgebraicBundleCone


end

/-! ## Families of weighted affine cones over a supported center -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCone
open AlgebraicBundleMotion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A] (w : ι → ℕ)
variable [Algebra ℂ K] [Algebra ℂ A] [IsScalarTower ℂ K A]
    (f : Poly K ι →ₐ[K] A) (hf : Surjective f) (h : Generated w (RingHom.ker f))
include hf h in
omit [Algebra ℂ K] [IsScalarTower ℂ K A] in
theorem relative (p : Supported K (center w f)) : Supported K (⊥:Ideal A) :=
  .shrink (contraction w f hf h) p
include hf in
omit [Algebra ℂ K] [IsScalarTower ℂ K A] in
theorem cone (e : Positive w (RingHom.ker f)) (p : ∀i,w i≠0) : Supported K (⊥:Ideal A) :=
  relative w f hf e.generated (.pieces (.leaf (at_center w f hf p e.origin)))

structure Claims : Prop where
  positive : ∀ {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ K] [Algebra ℂ A]
    [IsScalarTower ℂ K A] (w : ι→ℕ) (f : Poly K ι →ₐ[K] A), Surjective f →
    Positive w (RingHom.ker f) → (∀i,w i≠0) → Supported K (⊥:Ideal A)
  center : ∀ {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ K] [Algebra ℂ A]
    [IsScalarTower ℂ K A] (w : ι→ℕ) (f : Poly K ι →ₐ[K] A), Surjective f →
    Generated w (RingHom.ker f) → Supported K (AlgebraicBundleCone.center w f) → Supported K (⊥:Ideal A)
theorem verified : Claims where
  positive w f hf e p := cone w f hf e p
  center w f hf h p := relative w f hf h p

end SharpPeriods.AlgebraicBundleCone
