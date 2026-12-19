module

public import PeriodBundle.Logarithmic
public import PeriodDescent.Inverse
public import PeriodDescent.Nilpotence

@[expose] public section

/-!
# Specializing a derivation and a matrix of ground-field fractions
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Two frames of a differential module over an extension and its ground field
-/

section Transition

open SharpPeriods.Lattice Matrix

variable {K L M ι : Type*} [Field K] [Field L] [Algebra K L] {m r : ℕ}
  [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M]
  (E : Basis K M m) (F : Basis L M r)

def rows : Matrix (Fin m) (Fin r) L := fun i => F (vec E i)

def back : Matrix (Fin r) (Fin m) L := fun i j => algebraMap K L (E (vec F i) j)

theorem convert_row (x : M) (b : Fin r) : F x b = ∑ j, algebraMap K L (E x j) * rows E F j b := by
  nth_rw 1 [expand E x]
  simp only [map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← IsScalarTower.algebraMap_smul L,map_smul]
  rfl

theorem identity : back E F * rows E F = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [back,← convert_row,vec,F.apply_symm_apply,Pi.single_apply,Matrix.one_apply,eq_comm]

variable {D : Calculus K ι} {H : Calculus L ι} (B : Connection H M) (h : Extends H D) (i : ι)

theorem intertwines : Matrix.of (fun t q => H.diff i (rows E F t q)) + rows E F * B.matrix F i =
    ((B.restrict h).matrix E i).map (algebraMap K L) * rows E F := by
  ext t q
  have he := convert_row E F (B.op i (vec E t)) q
  rw [B.action] at he
  exact he

end Transition

/-!
## Evaluation of fractions on an algebraic stratum
-/

section Value

open SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial

variable {m : ℕ} {L : Type} [Field L] (p : CPoly m →+* L)

def Represents (f : Fraction m) (z : L) := p f.num = p f.den * z

/-- Polynomial relations in the algebraic field hold at this
point. Evaluation of the entire field would be impossible. -/
def Root (x : Space m) := ∀ f : CPoly m, p f = 0 → eval x f = 0

def Eval (x : Space m) (z : L) (a : ℂ) := ∃ f : Fraction m, f.regular x ∧ Represents p f z ∧ f.value x = a

namespace Eval

variable {p} {x : Space m} {z w : L} {a b : ℂ}

theorem equal (h : Root p x) (u : Eval p x z a) (v : Eval p x z b) : a = b := by
  obtain ⟨f,hf,he,rfl⟩ := u
  obtain ⟨g,hg,ht,rfl⟩ := v
  have hz : p (f.num*g.den - g.num*f.den) = 0 := by rw [map_sub,map_mul,map_mul,he,ht]; ring
  have hy := h _ hz
  rw [map_sub,map_mul,map_mul,sub_eq_zero] at hy
  exact (div_eq_div_iff hf hg).mpr hy

theorem poly (q : CPoly m) : Eval p x (p q) (eval x q) :=
  ⟨⟨q,1⟩,by simp [Fraction.regular,Represents,Fraction.value]⟩

theorem zero : Eval p x 0 0 := by simpa only [map_zero] using poly (p := p) (x := x) 0

theorem one : Eval p x 1 1 := by simpa only [map_one] using poly (p := p) (x := x) 1

theorem ne_zero (u : Eval p x z a) (h : Root p x) (ha : a ≠ 0) : z ≠ 0 :=
  fun e => ha (equal h u (e.symm ▸ zero))

theorem add (u : Eval p x z a) (v : Eval p x w b) : Eval p x (z+w) (a+b) := by
  obtain ⟨f,hf,he,rfl⟩ := u
  obtain ⟨g,hg,ht,rfl⟩ := v
  refine ⟨⟨f.num*g.den+f.den*g.num,f.den*g.den⟩,?_,?_,?_⟩
  · simpa only [Fraction.regular,map_mul] using mul_ne_zero hf hg
  · simp only [Represents,map_add,map_mul]; rw [he,ht]; ring
  · simp only [Fraction.value,map_add,map_mul]; exact (div_add_div _ _ hf hg).symm

theorem mul (u : Eval p x z a) (v : Eval p x w b) : Eval p x (z*w) (a*b) := by
  obtain ⟨f,hf,he,rfl⟩ := u
  obtain ⟨g,hg,ht,rfl⟩ := v
  refine ⟨⟨f.num*g.num,f.den*g.den⟩,?_,?_,?_⟩
  · simpa only [Fraction.regular,map_mul] using mul_ne_zero hf hg
  · simp only [Represents,map_mul]; rw [he,ht]; ring
  · simp only [Fraction.value,map_mul,div_mul_div_comm]

theorem neg (u : Eval p x z a) : Eval p x (-z) (-a) := by
  obtain ⟨f,hf,he,rfl⟩ := u
  exact ⟨⟨-f.num,f.den⟩,hf,by simp only [Represents,map_neg]; rw [he,mul_neg],by simp [Fraction.value,neg_div]⟩

theorem sub (u : Eval p x z a) (v : Eval p x w b) : Eval p x (z-w) (a-b) := by
  simpa only [sub_eq_add_neg] using u.add v.neg

theorem inv (u : Eval p x z a) (h : Root p x) (ha : a ≠ 0) : Eval p x z⁻¹ a⁻¹ := by
  have hz := u.ne_zero h ha
  obtain ⟨f,hf,he,rfl⟩ := u
  refine ⟨⟨f.den,f.num⟩,fun hn => ha (by simp [Fraction.value,hn]),?_,by simp [Fraction.value]⟩
  change p f.den = p f.num * z⁻¹
  rw [he,mul_assoc,mul_inv_cancel₀ hz,mul_one]

theorem div (u : Eval p x z a) (v : Eval p x w b) (h : Root p x) (hb : b ≠ 0) : Eval p x (z/w) (a/b) := by
  simpa only [div_eq_mul_inv] using u.mul (v.inv h hb)

theorem sum {J : Type*} [Fintype J] {u : J → L} {v : J → ℂ} (h : ∀ i, Eval p x (u i) (v i)) :
    Eval p x (∑ i, u i) (∑ i, v i) := by
  classical
  suffices ∀ t : Finset J, Eval p x (∑ i ∈ t, u i) (∑ i ∈ t, v i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (p := p) (x := x)
  | insert i t hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end Eval

end Value

/-!
## The generic point and the Jacobian on an algebraic stratum
-/

section Field

open SharpLN.LN Boxes AlgebraicChart Horizontal Horizontal.Principal SharpPeriods.Lattice Matrix MvPolynomial

variable {n a : ℕ} {L : Type} [Field L] [Algebra (FunctionField n) L]
  (H : Calculus L (Fin n)) (A : Affine n a)

/-- The coordinates of a generic point over the function field
of the parameters. All polynomial relations at the generic point
hold on the chosen affine patch. -/
structure Generic where
  pol : CPoly (n+a) →+* L
  constants : ∀ z, pol (C z) = algebraMap (FunctionField n) L (coefficients z)
  params : ∀ i : Fin n, pol (A.eqs (i.castAdd a)) = algebraMap (FunctionField n) L (Nil.pos i)
  equations : ∀ i : Fin a, pol (A.eqs (i.natAdd n)) = 0
  points : ∀ x ∈ A.part, Root pol x
  liftDeriv : Extends H ordinary

def jacobian : Matrix (Fin (n+a)) (Fin (n+a)) (CPoly (n+a)) := fun i k => pderiv k (A.eqs i)

namespace Generic

variable {H A} (G : Generic H A)

def J := G.pol.mapMatrix (jacobian A)

def speed (i : Fin n) := fun k => H.diff i (G.pol (X k))

theorem chain (i : Fin n) (p : CPoly (n+a)) :
    H.diff i (G.pol p) = ∑ k, G.pol (pderiv k p) * G.speed i k := by
  let D : RingDerivative L := ⟨H.diff i,H.product i⟩
  refine D.chain G.pol (fun z => ?_) p
  change H.diff i (G.pol (C z)) = 0
  rw [G.constants,G.liftDeriv,Nil.diff_const,map_zero]

theorem velocity (i : Fin n) : G.J *ᵥ G.speed i = Pi.single (i.castAdd a) 1 := by
  funext j
  change ∑ k, G.pol (pderiv k (A.eqs j)) * G.speed i k = _
  rw [← G.chain]
  induction j using Fin.addCases with
  | left j =>
    rw [G.params,G.liftDeriv,Nil.diff_pos]
    by_cases e : i = j
    · simp [e]
    · simp [e,(Fin.castAdd_injective n a).ne e]
  | right j =>
    have he : j.natAdd n ≠ i.castAdd a := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp [G.equations,he]

variable {x : Space (n+a)} (hx : x ∈ A.part)

theorem eval_det : Eval G.pol x G.J.det (matrix A.eqs x).det := by
  have he := Eval.poly (p := G.pol) (x := x) (jacobian A).det
  rw [G.pol.map_det,(eval x).map_det] at he
  exact he

theorem eval_adjugate (i j : Fin (n+a)) : Eval G.pol x (G.J.adjugate i j) ((matrix A.eqs x).adjugate i j) := by
  have he := Eval.poly (p := G.pol) (x := x) ((jacobian A).adjugate i j)
  change Eval G.pol x (G.pol.mapMatrix (jacobian A).adjugate i j) ((eval x).mapMatrix (jacobian A).adjugate i j) at he
  rw [G.pol.map_adjugate,(eval x).map_adjugate] at he
  exact he

include hx in
theorem eval_speed (i : Fin n) (k : Fin (n+a)) : Eval G.pol x (G.speed i k) (A.tangent i x k) := by
  have hp := G.points x hx
  have hd : (matrix A.eqs x).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp (A.nonsingular x hx.1)).ne_zero
  have hg := (G.eval_det (x := x)).ne_zero hp hd
  have he : G.speed i = G.J⁻¹ *ᵥ Pi.single (i.castAdd a) 1 := by
    rw [← G.velocity,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),one_mulVec]
  rw [he,Affine.tangent,mulVec_single_one,mulVec_single_one]
  simp only [Matrix.col_apply,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((G.eval_det (x := x)).inv hp hd).mul (G.eval_adjugate k _)

include hx in
theorem eval_diff (i : Fin n) (p : CPoly (n+a)) :
    Eval G.pol x (H.diff i (G.pol p)) (partialAt A (fun t => eval t p) i x) := by
  rw [G.chain,partialAt,differential]
  refine Eval.sum fun k => ?_
  rw [direction_eval,mul_comm (A.tangent i x k)]
  exact (Eval.poly _).mul (G.eval_speed hx _ _)

end Generic

end Field

/-!
## Specializing a derivation and a matrix of ground-field fractions
-/

section EvalDiff

open SharpLN.LN Boxes AlgebraicChart Horizontal Horizontal.Principal SharpPeriods.Lattice Matrix MvPolynomial

variable {n a r : ℕ} {L : Type} [Field L] [Algebra (FunctionField n) L]
  {H : Calculus L (Fin n)} {A : Affine n a} (G : Generic H A) {x : Space (n+a)} (hx : x ∈ A.part)

namespace Generic

include hx in
theorem derivative (i : Fin n) {f : Fraction (n+a)} {z : L} (hr : Represents G.pol f z) (hv : f.regular x) :
    Eval G.pol x (H.diff i z) (partialAt A f.value i x) := by
  let h := G.points x hx
  have hn := (Eval.poly f.den).ne_zero h hv
  let v := fun y => eval y f.den
  let u := fun y => eval y f.num
  have he : u =ᶠ[𝓝 x] fun y => f.value y * v y :=
    ((continuous_eval f.den).continuousAt.eventually_ne hv).mono fun _ hh => (div_mul_cancel₀ _ hh).symm
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℂ)) (A.tangent i x)
  have hV : DifferentiableAt ℂ v x := (eval_analytic _ _).differentiableAt
  rw [fderiv_fun_mul (f.analytic hv).differentiableAt hV,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,smul_eq_mul,smul_eq_mul] at hd
  have he' : partialAt A f.value i x = (partialAt A u i x - partialAt A v i x * f.value x) / v x := by
    apply (eq_div_iff hv).mpr
    unfold partialAt
    rw [hd]
    ring
  have hg : H.diff i z = (H.diff i (G.pol f.num) - H.diff i (G.pol f.den) * z) / G.pol f.den := by
    apply (eq_div_iff hn).mpr
    rw [hr,H.product]
    ring
  rw [he',hg]
  have hq : Eval G.pol x z (f.value x) := ⟨f,hv,hr,rfl⟩
  exact ((G.eval_diff hx i f.num).sub ((G.eval_diff hx i f.den).mul hq)).div (Eval.poly _) h hv

theorem ground (q : CPoly n) : Eval G.pol x (algebraMap (FunctionField n) L (polyMap n q)) (eval (A.u x) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    have ht := Eval.poly (p := G.pol) (x := x) (C c)
    rw [G.constants,eval_C] at ht
    rw [eval_C]
    exact ht
  | add q p hq hp => rw [map_add,map_add,map_add]; exact hq.add hp
  | mul_X q i hq =>
    rw [map_mul,map_mul,map_mul,eval_X]
    have ht := Eval.poly (p := G.pol) (x := x) (A.eqs (i.castAdd a))
    rw [G.params] at ht
    exact hq.mul ht

include hx in
theorem entry {P : CPoly n} (C : Ordinary.Numerators n r) (hp : eval (A.u x) P ≠ 0) (i j k) :
    Eval G.pol x (algebraMap (FunctionField n) L (rationalMatrix P C i j k)) (equation P C i (A.u x) j k) := by
  rw [rationalMatrix,map_div₀]
  exact (G.ground _).div (G.ground _) (G.points x hx) hp

end Generic

end EvalDiff

end
end SharpPeriods.Descent
