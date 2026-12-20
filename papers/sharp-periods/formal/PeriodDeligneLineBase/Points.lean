module

public import PeriodDeligneLineBetti

@[expose] public section

/-! # The universal algebraic map from an open line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBase
open DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
  {n m : ℕ} (P : Poles B n) (f : B →ₐ[ℂ] A)

abbrev base (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] := IsScalarTower.toAlgHom ℂ B R

variable (t : A) (h : ∀i,IsUnit (t-f (P.a i)))

include h in
theorem regular : IsUnit (Polynomial.eval₂RingHom f.toRingHom t P.den) := by
  unfold Poles.den
  rw [map_prod]
  apply IsUnit.prod_iff.mpr
  intro i _
  simpa [Poles.factor] using h i

def send : P.Ring →ₐ[ℂ] A where
  __ := IsLocalization.Away.lift P.den (regular P f t h)
  commutes' z := by
    rw [IsScalarTower.algebraMap_apply ℂ B P.Ring,← P.constant]
    change IsLocalization.Away.lift _ _ (P.lift _) = _
    rw [IsLocalization.Away.lift_eq]
    change Polynomial.eval₂ f.toRingHom t (Polynomial.C _) = _
    rw [Polynomial.eval₂_C];exact f.commutes _

theorem send_lift (p) : send P f t h (P.lift p)=Polynomial.eval₂ f.toRingHom t p :=
  IsLocalization.Away.lift_eq P.den (regular P f t h) p

theorem send_c (b : B) : send P f t h (P.c b) = f b := by
  rw [← P.constant,send_lift,Polynomial.eval₂_C];rfl

theorem send_t : send P f t h P.t = t := (send_lift P f t h Polynomial.X).trans (Polynomial.eval₂_X ..)

theorem ext {g v : P.Ring →ₐ[ℂ] A} (a : ∀b,g (P.c b)=v (P.c b)) (e : g P.t=v P.t) : g=v := by
  have u : g.toRingHom=v.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers P.den)
    apply Polynomial.ringHom_ext _ e
    intro b
    change g (P.lift (Polynomial.C b)) = v (P.lift (Polynomial.C b))
    rw [P.constant,a]
  exact AlgHom.ext fun x => DFunLike.congr_fun u x

abbrev poles := P.map f.toRingHom

def move : P.Ring →ₐ[ℂ] (poles P f).Ring :=
  send P ((base A (poles P f).Ring).comp f) (poles P f).t (poles P f).unit

theorem move_t : move P f P.t=(poles P f).t := send_t _ _ _ _
theorem move_c (b) : move P f (P.c b) = (poles P f).c (f b) := send_c _ _ _ _ _

theorem move_g (i) : move P f (P.g i)=(poles P f).g i := by rw [Poles.g,map_sub,move_t,move_c];rfl

theorem move_u (i) : move P f (P.u i)=(poles P f).u i := by
  apply ((poles P f).unit i).mul_left_cancel
  rw [(poles P f).mul,← move_g,← map_mul,P.mul,map_one]

variable {P} (M : Marks P m)
abbrev marks := M.map f.toRingHom
abbrev family := D (marks f M)

def elements : Marks.Ring B m →ₐ[ℂ] Marks.Ring A m :=
  AlgHom.pi fun j => f.comp (Pi.evalAlgHom ℂ _ j)

theorem agrees (a) : elements (m:=m) f (M.eval a) = (marks f M).eval (move P f a) := by
  have e : (elements (m:=m) f).comp (M.eval.restrictScalars ℂ) =
      ((marks f M).eval.restrictScalars ℂ).comp (move P f) := by
    apply ext P
    · intro b
      change elements f (M.eval (P.c b))=(marks f M).eval (move P f (P.c b))
      rw [move_c,M.eval.commutes,(marks f M).eval.commutes];rfl
    funext j
    change f (M.eval P.t j)=(marks f M).eval (move P f P.t) j
    rw [move_t,M.at_t,(marks f M).at_t];rfl
  exact DFunLike.congr_fun e _

end SharpPeriods.DeligneLineBase


end

/-! ## Base change of the affine period diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBase
open DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
  {n m : ℕ} (P : Poles B n) (f : B →ₐ[ℂ] A)
open AlgebraicBundleDiagram AlgebraicBundleBase
variable {P} (M : Marks P m)

abbrev sendMap (i : G.Node) : (D M).R i →ₐ[ℂ] (family f M).R i :=
  Fin.cases (move P f) (fun j => (Fin.eq_zero j).symm ▸ elements (m:=m) f) i

def morph : Morphism f (D M) (family f M) where
  map := sendMap f M
  base i b := by
    fin_cases i
    · exact move_c P f b
    rfl
  square i j e a := by
    fin_cases i <;> fin_cases j
    · exact Fin.elim0 e
    · exact agrees f M a
    · exact Fin.elim0 e
    exact Fin.elim0 e

abbrev special (x : Pt B) : Morphism x (D M) (family x M).abs :=
  (morph x M).comp (DeligneLineBetti.absolute _)

theorem special_t (x : Pt B) : (special M x).map 0 P.t = (poles P x).t := move_t P x

theorem special_eval (x : Pt B) (u : Marks.Ring B m) (j : Fin (m+1)) :
    (special M x).map 1 u j = x (u j) := rfl

end SharpPeriods.DeligneLineBase


end

/-! ## Continuous lifting of characters on punctured algebraic lines -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBase
open DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
  {n m : ℕ} (P : Poles B n) (f : B →ₐ[ℂ] A)

variable {Y : Type} [TopologicalSpace Y] (x : C(Y,Pt B)) (v : C(Y,ℂ))
    (h : ∀y i,IsUnit (v y-(x y) (P.a i)))

theorem eval_cont (p : Polynomial B) :
    Continuous (fun y => Polynomial.eval₂ (x y).toRingHom (v y) p) := by
  induction p using Polynomial.induction_on' with
  | add p q ep eq =>
    simp only [Polynomial.eval₂_add]
    exact ep.add eq
  | monomial k b =>
    simp only [Polynomial.eval₂_monomial]
    exact ((AffineRings.continuous_eval b).comp x.continuous).mul (v.continuous.pow k)

theorem continuous_send : Continuous (fun y => send P (x y) (v y) (h y)) := by
  apply (AffineRings.continuous_iff _).mpr
  intro a
  obtain ⟨k,q,e⟩ := IsLocalization.Away.surj P.den a
  have z (y) : (Polynomial.eval₂ (x y).toRingHom (v y) P.den)^k≠0 :=
    ((regular P (x y) (v y) (h y)).pow k).ne_zero
  have u (y) : send P (x y) (v y) (h y) a =
      Polynomial.eval₂ (x y).toRingHom (v y) q/(Polynomial.eval₂ (x y).toRingHom (v y) P.den)^k := by
    apply (eq_div_iff (z y)).mpr
    rw [← send_lift P _ _ (h y),← map_pow,← map_mul,e,send_lift]
  simp_rw [u]
  exact (eval_cont x v q).div ((eval_cont x v P.den).pow k) z

theorem arrange (y : C(Y,Pt A)) (z : C(Y,Pt P.Ring))
    (h : ∀t b, z t (P.c b)=y t (f b)) :
    ∃ v : C(Y,Pt (poles P f).Ring),
      (∀t b, v t ((poles P f).c b)=y t b) ∧ ∀t, (v t).comp (move P f)=z t := by
  let w : C(Y,ℂ) := ⟨fun t => z t P.t,(AffineRings.continuous_eval P.t).comp z.continuous⟩
  have a (t i) : IsUnit (w t-y t ((poles P f).a i)) := by
    change IsUnit (z t P.t - y t (f (P.a i)))
    rw [← h,← map_sub]
    exact (P.unit _).map (z t)
  refine ⟨⟨fun t => send (poles P f) (y t) (w t) (a t),continuous_send _ _ _ a⟩,
    fun t _ => send_c _ _ _ (a t) _,fun t => ?_⟩
  apply ext P
  · intro b
    change send _ _ _ (a t) (move P f (P.c b)) = _
    rw [move_c,send_c,h]
  change send _ _ _ (a t) (move P f P.t) = _
  rw [move_t,send_t];rfl

end SharpPeriods.DeligneLineBase


end

/-! ## Continuous lifting at the ordered marks -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBase
open DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
  {n m : ℕ} (P : Poles B n) (f : B →ₐ[ℂ] A)

variable {Y : Type} [TopologicalSpace Y]
abbrev prod (B : Type) (m : ℕ) := Marks.Ring B m

def key (B : Type) [CommRing B] (j : Fin (m+1)) : prod B m := Pi.single j 1

theorem at_key (j : Fin (m+1)) : elements f (key B j)=key A j := by
  funext t
  change f (key B j t)=_
  by_cases e : t=j <;> simp [key,e]

theorem expand (x : Pt (prod B m)) (a : prod B m) :
    x a = ∑ j,x (key B j)*x (algebraMap B (prod B m) (a j)) := by
  conv_lhs => rw [← Finset.univ_sum_single a,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_mul,key,multiply];rfl

theorem selected (x : Pt (prod B m)) :
    ∃j:Fin (m+1),∀a:prod B m,x a=x (algebraMap B (prod B m) (a j)) := by
  obtain ⟨j,h⟩ : ∃ j:Fin (m+1),x (key B j)≠0 := by
    by_contra! g
    have e := expand x 1
    simp only [g,zero_mul,Finset.sum_const_zero,map_one] at e
    exact one_ne_zero e
  refine ⟨j, fun a => mul_left_cancel₀ h ?_⟩
  rw [← map_mul,← map_mul,key,multiply,multiply];rfl

theorem arrange_marks (y : C(Y,Pt A)) (z : C(Y,Pt (prod B m)))
    (h : ∀t b,z t (algebraMap B (prod B m) b)=y t (f b)) :
    ∃ v : C(Y,Pt (prod A m)),
      (∀t b,v t (algebraMap A (prod A m) b)=y t b) ∧ ∀t, (v t).comp (elements f)=z t := by
  choose j hj using fun t => selected (z t)
  let g (t) : Pt (prod A m) := (y t).comp (Pi.evalAlgHom ℂ _ (j t))
  have a (t b) : g t (algebraMap A (prod A m) b)=y t b := rfl
  have b (t) : (g t).comp (elements f)=z t := AlgHom.ext fun u => ((hj t u).trans (h t _)).symm
  refine ⟨⟨g,?_⟩,a,b⟩
  apply (AffineRings.continuous_iff _).mpr;intro u
  have eq (t) : g t u=∑i,z t (key B i)*y t (u i) := by
    rw [expand]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [a,← b,← at_key f];rfl
  simp_rw [eq]
  exact continuous_finsetSum _ fun i _ =>
    ((AffineRings.continuous_eval _).comp z.continuous).mul ((AffineRings.continuous_eval _).comp y.continuous)

end SharpPeriods.DeligneLineBase


end

/-! ## Cartesian base change of complex points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBase
open DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
  {n m : ℕ} (P : Poles B n) (f : B →ₐ[ℂ] A)
open AlgebraicBundleDiagram AlgebraicBundleBase
variable {P} (M : Marks P m)

theorem cartesian : (morph f M).Cartesian where
  unique i x y h g := by
    fin_cases i
    · apply ext (poles P f)
      · exact fun a => DFunLike.congr_fun h a
      have t : x (move P f P.t)=y (move P f P.t) := DFunLike.congr_fun g P.t
      rwa [move_t] at t
    apply AlgHom.ext;intro a
    change Pt (prod A m) at x y
    change prod A m at a
    rw [expand x,expand y]
    refine Finset.sum_congr rfl fun j _ => ?_
    have t : x (elements f (key B j))=y (elements f (key B j)) := DFunLike.congr_fun g _
    rw [at_key] at t
    exact congrArg₂ (· * ·) t (DFunLike.congr_fun h _)
  joins i _ _ y z h := by
    fin_cases i
    · obtain ⟨v,a,b⟩ := arrange P f y z (fun t k => DFunLike.congr_fun (h t) k)
      exact ⟨v,fun t => AlgHom.ext (a t),b⟩
    obtain ⟨v,a,b⟩ := arrange_marks (m:=m) f y z (fun t k => DFunLike.congr_fun (h t) k)
    exact ⟨v,fun t => AlgHom.ext (a t),b⟩

theorem absolute_cartesian {G : Diagram.Shape} (S : Rings ℂ G) :
    (DeligneLineBetti.absolute S).Cartesian where
  unique _ _ _ _ h := h
  joins i _ _ y z _ := ⟨z,fun t => by ext,fun _ => rfl⟩

theorem specializes (x : Pt B) : (special M x).Cartesian :=
  (cartesian x M).comp (absolute_cartesian _)

theorem invertible (x : Pt B) : Invertible (special M x).place := (specializes M x).place

end SharpPeriods.DeligneLineBase
