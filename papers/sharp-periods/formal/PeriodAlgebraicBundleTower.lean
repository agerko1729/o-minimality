module

public import PeriodAlgebraicBundleCone
public import PeriodAlgebraicBundleSupportedPull

@[expose] public section

/-! # Concatenating algebraic motions with smooth scalar coefficients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTower
open AlgebraicBundleMotion AlgebraicBundleUnion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A R : Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [CommRing R] [Algebra K R] [Algebra ℂ R]

theorem adjust {V:Type} [AddCommGroup V] [Module ℂ V] {f d:ℝ→V}
    (h:Curve f d) {q:ℝ→ℝ} (s:ContDiff ℝ 1 q) : ∃v,Curve (fun t=>f (q t)) v := by
  induction h with
  | term a d b ha h' =>
    have hh (t) := (ha (q t)).scomp t ((s.differentiable (by norm_num) t).hasDerivAt)
    exact ⟨_,Curve.term (a∘q) (fun t=>deriv q t • d (q t)) b hh
      ((s.continuous_deriv le_rfl).smul (h'.comp s.continuous))⟩
  | add _ _ e k =>
    obtain ⟨_,u⟩ := e;obtain ⟨_,v⟩ := k
    exact ⟨_,u.add v⟩
def left (t:ℝ) := Real.smoothTransition (2*t)
def right (t:ℝ) := Real.smoothTransition (2*t-1)
theorem left_smooth : ContDiff ℝ 1 left :=
  (Real.smoothTransition.contDiff (n:=1)).comp (by fun_prop)
theorem right_smooth : ContDiff ℝ 1 right :=
  (Real.smoothTransition.contDiff (n:=1)).comp (by fun_prop)

namespace Bridge
variable (F G:Motion K R A) (h:F.point 1=G.point 0)
def point (t:ℝ) : R→ₐ[K]A := if 2*t≤1 then F.point (left t) else G.point (right t)
include h in
omit [Algebra ℂ R] in
theorem rule (t:ℝ) (x:R) :
    point F G t x=F.point (left t) x+G.point (right t) x+(-(G.point 0 x)) := by
  unfold point
  split_ifs with e
  · rw [show right t=0 from Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e)]
    abel
  rw [show left t=1 from Real.smoothTransition.one_of_one_le (le_of_not_ge e),h]
  abel
def join : Motion K R A where
  point := point F G
  varies x := by
    obtain ⟨_,hf⟩ := adjust (F.curve x) left_smooth
    obtain ⟨_,hg⟩ := adjust (G.curve x) right_smooth
    simp only [rule F G h]
    exact ⟨_,(hf.add hg).add (Curve.const _)⟩
omit [Algebra ℂ R] in
theorem first : (join F G h).point 0=F.point 0 := by
  change point F G 0=_
  rw [point,ite_eq_left (by norm_num),show left 0=0 from Real.smoothTransition.zero_of_nonpos (by norm_num)]
omit [Algebra ℂ R] in
theorem last : (join F G h).point 1=G.point 1 := by
  change point F G 1=_
  rw [point,ite_eq_right (by norm_num),show right 1=1 from Real.smoothTransition.one_of_one_le (by norm_num)]
omit [Algebra ℂ R] in
theorem along {I:Ideal R} {J:Ideal A} (s:F.Along I J) (t:G.Along I J) : (join F G h).Along I J := by
  intro u
  change I≤J.comap (point F G u)
  unfold point
  split_ifs
  · exact s _
  exact t _
end Bridge

end SharpPeriods.AlgebraicBundleTower


end

/-! ## Lifting contractions through a split retraction -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTower
open AlgebraicBundleMotion AlgebraicBundleUnion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A R : Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [CommRing R] [Algebra K R] [Algebra ℂ R]

variable (K A R) in
structure Retraction where
  zero : A→ₐ[K]R
  inject : R→ₐ[K]A
  move : Motion K A A
  split : LeftInverse zero inject
  start : move.point 0=inject.comp zero
  stop : move.point 1=AlgHom.id _ _
  constant : ∀t x,zero (move.point t x)=zero x

namespace Retraction
variable (S:Retraction K A R)
def extend (I:Ideal R) := I.comap S.zero
omit [Algebra ℂ R] in
theorem preserved (I:Ideal R) : S.move.Along (S.extend I) (S.extend I) := by
  intro t x hx
  change S.zero (S.move.point t x)∈I
  rw [S.constant]
  exact hx
def toCenter : Contraction K (⊥:Ideal A) (S.extend ⊥) :=
  ⟨bot_le,S.move,fun _=>bot_le,S.preserved _,S.stop,fun x hx=>by
    change S.move.point 0 x=0
    rw [S.start,AlgHom.comp_apply,show S.zero x=0 from hx,map_zero]⟩
variable [Algebra ℂ K] [IsScalarTower ℂ K A] [IsScalarTower ℂ K R]
    {I J:Ideal R} (T:Contraction K I J)
def along : Motion K A A where
  point t := S.inject.comp ((T.F.point t).comp S.zero)
  varies x := ⟨_,(T.F.curve (S.zero x)).map (S.inject.restrictScalars ℂ).toLinearMap⟩
theorem eqn : (S.along T).point 1=S.move.point 0 := by
  rw [S.start]
  apply AlgHom.ext;intro x
  change S.inject (T.F.point 1 (S.zero x))=S.inject (S.zero x)
  rw [T.identity,AlgHom.id_apply]
theorem mapAlong (t:ℝ) (U V:Ideal R) (h:U≤V.comap (T.F.point t)) :
    S.extend U≤(S.extend V).comap ((S.along T).point t) := by
  intro x hx
  change S.zero (S.inject (T.F.point t (S.zero x)))∈V
  rw [S.split]
  exact h hx
def lift : Contraction K (S.extend I) (S.extend J) where
  small := Ideal.comap_mono T.small
  F := Bridge.join (S.along T) S.move (S.eqn T)
  identity := (Bridge.last ..).trans S.stop
  zero := by rw [Bridge.first];exact S.mapAlong T 0 _ _ T.zero
  first := Bridge.along _ _ _ (fun t=>S.mapAlong T t _ _ (T.first t)) (S.preserved I)
  second := Bridge.along _ _ _ (fun t=>S.mapAlong T t _ _ (T.second t)) (S.preserved J)
theorem support (h:Supported K I) : Supported K (S.extend I) := by
  have e := S.split.surjective
  unfold extend
  induction h with
  | pieces h => exact .pieces (Pieces.pull _ e _ h)
  | same h _ a => exact .same (by rw [←Ideal.comap_radical,←Ideal.comap_radical,h]) a
  | union _ _ _ a b c => rw [join S.zero e] at c;exact .union a b c
  | shrink T _ a => exact .shrink (S.lift T) a
include S in
theorem total (h:Supported K (⊥:Ideal R)) : Supported K (⊥:Ideal A) :=
  .shrink S.toCenter (S.support h)
end Retraction

end SharpPeriods.AlgebraicBundleTower


end

/-! ## A relative family of cones over an arbitrary algebraic center -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTower
open AlgebraicBundleMotion AlgebraicBundleUnion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A R : Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [CommRing R] [Algebra K R] [Algebra ℂ R]

open AlgebraicBundleCone
variable {ι:Type} [Algebra R A] [IsScalarTower K R A]
    (w:ι→ℕ) (f:Poly R ι→ₐ[R]A) (hf:Surjective f) (h:Positive w (RingHom.ker f))
    (p:∀i,w i≠0)
def reset : A→ₐ[R]R := f.liftOfSurjective hf (MvPolynomial.aeval (0:ι→R)) h.origin
omit [Algebra ℂ A] [Algebra ℂ R] in
theorem reset_var (i:ι) : reset w f hf h (coordinate f i)=0 :=
  (f.liftOfSurjective_apply hf (MvPolynomial.aeval (0:ι→R)) h.origin (MvPolynomial.X i)).trans
    (MvPolynomial.aeval_X ..)
def relative : Motion K A A where
  point t := ((move w f hf h.generated).point t).restrictScalars K
  varies x := (move w f hf h.generated).varies x

def build : Retraction K A R where
  zero := (reset w f hf h).restrictScalars K
  inject := IsScalarTower.toAlgHom K R A
  move := relative w f hf h
  split x := (reset w f hf h).commutes x
  start := by
    have e : ((move w f hf h.generated).point 0).comp f=
        ((IsScalarTower.toAlgHom R R A).comp (reset w f hf h)).comp f := by
      apply MvPolynomial.algHom_ext
      intro i
      change (move w f hf h.generated).point 0 (coordinate f i)=
        algebraMap R A (reset w f hf h (coordinate f i))
      rw [AlgebraicBundleCone.eqn,base,Complex.ofReal_zero,map_zero,zero_pow (p i),zero_mul,reset_var,map_zero]
    apply AlgHom.ext
    intro x
    obtain ⟨z,rfl⟩ := hf x
    exact DFunLike.congr_fun e z
  stop := by
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (contraction w f hf h.generated).identity x
  constant t x := by
    have e : ((reset w f hf h).comp ((move w f hf h.generated).point t)).comp f=
        (reset w f hf h).comp f := by
      apply MvPolynomial.algHom_ext
      intro i
      change reset w f hf h ((move w f hf h.generated).point t (coordinate f i))=
        reset w f hf h (coordinate f i)
      rw [AlgebraicBundleCone.eqn,map_mul,reset_var,mul_zero]
    obtain ⟨z,rfl⟩ := hf x
    exact DFunLike.congr_fun e z

variable [Algebra ℂ K] [IsScalarTower ℂ K A] [IsScalarTower ℂ K R]
include hf h p in
theorem step (e:Supported K (⊥:Ideal R)) : Supported K (⊥:Ideal A) :=
  (build w f hf h p).total e

end SharpPeriods.AlgebraicBundleTower


end

/-! ## Iterating cones independently on the two sides of a pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTower
open AlgebraicBundleMotion AlgebraicBundleUnion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A R : Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [CommRing R] [Algebra K R] [Algebra ℂ R]

open AlgebraicBundleCone
variable [Algebra ℂ K] [IsScalarTower ℂ K A] [IsScalarTower ℂ K R]
variable (K A) in
def OverCenter := ∃(R:Type) (_:CommRing R) (_:Algebra ℂ R) (_:Algebra K R)
    (_:Algebra R A) (_:IsScalarTower ℂ K R) (_:IsScalarTower K R A),
    Supported K (⊥:Ideal R) ∧
    ∃(ι:Type) (w:ι→ℕ) (f:Poly R ι→ₐ[R]A),Surjective f ∧ Positive w (RingHom.ker f) ∧ ∀i,w i≠0
theorem OverCenter.supported (h:OverCenter K A) : Supported K (⊥:Ideal A) := by
  obtain ⟨S,_,_,_,_,_,_,a,ι,w,f,hf,he,hp⟩ := h
  exact step w f hf he hp a

open CategoryTheory AlgebraicGeometry Schemes AlgebraicBundleSupportedPull
open AlgSphere.Single (projection)
attribute [local instance] AlgebraicBundleSupportedAffine.finite AlgebraicBundleSupportedAffine.locally
    AlgebraicBundleSupportedAffine.sep
structure Claims : Prop where
  contraction : ∀{K A R:Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [CommRing R] [Algebra K R] [Algebra ℂ R] [Algebra ℂ K] [IsScalarTower ℂ K A] [IsScalarTower ℂ K R],
    Retraction K A R → Supported K (⊥:Ideal R) → Supported K (⊥:Ideal A)
  cones : ∀{K A:Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ A] [Algebra ℂ K]
    [IsScalarTower ℂ K A],OverCenter K A → Supported K (⊥:Ideal A)
  stratified : ∀{K A:Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ A] [Algebra ℂ K]
    [IsScalarTower ℂ K A] [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ A]
    (I:Ideal A), OverCenter K A → OverCenter K (A⧸I) → Stratified (projection K) (cut I)
  original : ∀{K A:Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ A] [Algebra ℂ K]
    [IsScalarTower ℂ K A] [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ A]
    (I:Ideal A) [Smooth (affine K).hom]
    (h:RelativeBetti.Local.Stable (RelativeBetti.family (projection K) (cut I))) (k:ℕ),
    OverCenter K A → OverCenter K (A⧸I) → Computed (AlgebraicBundleSupportedAffine.pair K I h k)
theorem verified : Claims where
  contraction S h := S.total h
  cones h := h.supported
  stratified I p q := affineStrata _ I p.supported q.supported
  original I _ h k p q := AlgebraicBundleSupportedAffine.comparison _ I h k p.supported q.supported

end SharpPeriods.AlgebraicBundleTower
