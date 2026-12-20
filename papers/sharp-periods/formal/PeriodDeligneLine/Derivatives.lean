module

public import PeriodDeligneLine.Cohomology

@[expose] public section

/-! # Logarithmic differentials of units -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer
variable (B R : Type) [CommRing B] [CommRing R] [Algebra B R]

def dy : Derivation B R (Omega B R 1) :=
  ((LinearMap.applyₗ (R:=R) (M₂:=Omega B R 1)) (fn B R 1)).compDer (insertion B R 0)

theorem dy_eq (a : R) : dy B R a = symbol B (fun _ : Fin 1 => a) := by
  change wedge B a 0 (fn B R 1)=_
  rw [wedge_fn];exact one_smul R _

theorem via (a x : R) : line B R a x = x • dy B R a := by rw [dy_eq];rfl

theorem dy_fn (a : R) : d B R 0 (fn B R a)=dy B R a := by rw [d_fn,dy_eq]

theorem log_closed (a x : R) (h : x*a=1) : d B R 1 (line B R a x)=0 := by
  rw [via,leibniz,dy_eq,d_symbol,smul_zero,zero_add]
  have e : wedge B x 1 = -x^2 • wedge B a 1 :=
    (insertion B R 1).leibniz_of_mul_eq_one h
  rw [e,LinearMap.smul_apply,wedge_apply,symbol_equal B _ (i:=0) (j:=1) rfl (by decide),smul_zero]

def dlog (u : Rˣ) := line B R (u:R) (u⁻¹:Rˣ).val

theorem dlog_mul (u v : Rˣ) : dlog B R (u*v)=dlog B R u + dlog B R v := by
  rw [dlog,dlog,dlog,via,via,via,Units.val_mul,(dy B R).leibniz,smul_add,smul_smul,smul_smul]
  have e (a b : Rˣ) : ((a*b)⁻¹:Rˣ).val*(a:R)=(b⁻¹:Rˣ).val := by
    rw [mul_inv_rev,Units.val_mul,mul_assoc,Units.inv_mul,mul_one]
  rw [e,mul_comm u v,e,add_comm]

theorem dlog_one : dlog B R 1 = 0 := by
  unfold dlog;rw [via,Units.val_one,Derivation.map_one_eq_zero,smul_zero]

theorem dlog_inv (u : Rˣ) : dlog B R u⁻¹ = -dlog B R u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← dlog_mul,inv_mul_cancel,dlog_one]

theorem dlog_base (u : Bˣ) : dlog B R (Units.map (algebraMap B R).toMonoidHom u)=0 := by
  unfold dlog
  rw [via,show ((Units.map (algebraMap B R).toMonoidHom u):R)=algebraMap B R u from rfl,
    Derivation.map_algebraMap,smul_zero]

theorem idempotent {a : R} (h : a*a=a) : dy B R a = 0 := by
  let y := dy B R a
  have e : y=a • y+a • y := by
    unfold y;rw [← (dy B R).leibniz,h]
  have g : a • y=a • y+a • y := by
    conv_lhs => rw [e,smul_add,smul_smul,h]
  have z : a • y=0 := add_left_cancel (g.symm.trans (add_zero _).symm)
  exact e.trans (by rw [z,add_zero])

variable {B R} {T : Type} [CommRing T] [Algebra B T] (f : R →ₐ[B] T)
theorem dlog_pull (u : Rˣ) : pull f 1 (dlog B R u)=dlog B T (Units.map f.toMonoidHom u) := by
  rw [dlog,pull_line];rfl

end SharpPeriods.DeligneLine


end

/-! ## Absolute derivatives on the algebra of the marks -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer AlgebraicBundleDiagram
variable {B : Type} [CommRing B] [Algebra ℂ B]
open AlgebraicBundleGM AlgebraicBundleRelative
variable {r : ℕ} (T : Coframe.Coordinates ℂ B (Fin r))

variable {l : ℕ}
abbrev product (B : Type) (l : ℕ) := Fin l → B

omit [Algebra ℂ B] in
theorem multiply (x : product B l) (j : Fin l) : Pi.single j 1 * x = Pi.single j (x j) := by
  funext h
  by_cases e : h=j <;> simp [e]

theorem delta (j : Fin l) : dy ℂ (product B l) (Pi.single j 1) = 0 :=
  idempotent _ _ (by rw [multiply,Pi.single_eq_same])

def partials (i : Fin r) (x : product B l) : product B l := fun j => AlgebraicBundleGM.diff T i (x j)

theorem expand (x y : product B l) :
    line ℂ _ x y = ∑ i, line ℂ _ (t (product B l) T i) (y * partials T i x) := by
  let R := product B l
  have g (b : B) : dy ℂ R (embed B R b) = ∑ i, (embed B R (AlgebraicBundleGM.diff T i b)) • dy ℂ R (t R T i) := by
    change wedge ℂ (embed B R b) 0 (fn ℂ R 1) = _
    rw [wedge_expand R T]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have e (j : Fin l) (v : R) : Pi.single j (v j) = Pi.single j 1 * embed B R (v j) :=
    (multiply (embed B R (v j)) j).symm
  have h (j : Fin l) : dy ℂ R (Pi.single j (x j)) =
      ∑ i, (Pi.single j (partials T i x j):R) • dy ℂ R (t R T i) := by
    rw [e,(dy ℂ R).leibniz,delta,smul_zero,add_zero,g,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul,e];rfl
  have z : dy ℂ R x = ∑ i, (partials T i x) • dy ℂ R (t R T i) := by
    conv_lhs => rw [← Finset.univ_sum_single x,map_sum]
    simp_rw [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul,Finset.univ_sum_single]
  rw [via,z,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [via,smul_smul]

end SharpPeriods.DeligneLine


end

/-! ## Evaluating the relative Gauss–Manin witness -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer AlgebraicBundleDiagram
variable {B : Type} [CommRing B] [Algebra ℂ B]
open AlgebraicBundleGM AlgebraicBundleRelative
variable {r : ℕ} (T : Coframe.Coordinates ℂ B (Fin r))

variable (S : Rings B G) (h : S.Sub T)

theorem reduce_pack (k x y) : (S.family T h).π.f (pack S.abs k x y) =
    pack S k (forget B (S.R 0) (k+1) x) (forget B (S.R 1) k y) := by
  conv_lhs => rw [← homogeneous S.abs k x y,← (S.respects T h).projection,part]
  change pack S k (forget B _ (k+1) (pack S.abs k x y 0 (k+1)))
    (forget B _ k (pack S.abs k x y 1 k)) = _
  rw [pack₁,pack₂]

theorem rise_pack (i k x y) : (S.family T h).ω i (pack S.abs k x y) =
    pack S.abs (k+1) (wedge ℂ (t (S.R 0) T i) (k+1) x) (-wedge ℂ (t (S.R 1) T i) k y) := by
  conv_lhs => rw [← homogeneous S.abs k x y,(S.respects T h).exterior,part]
  change pack S.abs (k+1) (G.sign 0 • wedge ℂ (t (S.R 0) T i) (k+1) (pack S.abs k x y 0 (k+1)))
    (G.sign 1 • wedge ℂ (t (S.R 1) T i) k (pack S.abs k x y 1 k)) = _
  rw [pack₁,pack₂,show G.sign 0=1 from pow_zero _,show G.sign 1= -1 from pow_one _,one_smul,neg_one_smul]

theorem rightSum (k : ℕ) (v : Fin r → Omega ℂ (S.R 1) k) :
    (S.family T h).O.sum (fun i => pack S.abs k 0 (v i)) =
    pack S.abs (k+1) 0 (- ∑ i,wedge ℂ (t (S.R 1) T i) k (v i)) := by
  change (∑ i, (S.family T h).ω i (pack S.abs k 0 (v i))) = _
  have e (y : Omega ℂ (S.R 1) (k+1)) : pack S.abs (k+1) 0 y = leg S.abs 1 (k+1) y := by
    rw [pack,map_zero];exact zero_add (leg S.abs 1 (k+1) y)
  rw [e,← Finset.sum_neg_distrib,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rise_pack T S h i k 0 (v i),map_zero,e]

variable (R : Type) [CommRing R] [Algebra ℂ R] [Algebra B R] [IsScalarTower ℂ B R]
theorem forget_sing (k : ℕ) (x : Word R k) (a : R) : forget B R k (sing ℂ R k x a)=sing B R k x a := by
  change forget B R k (a • symbol ℂ x) = a • symbol B x
  rw [map_smul,forget_symbol]

end SharpPeriods.DeligneLine


end

/-! ## Variation of absolute closed classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer AlgebraicBundleDiagram
variable {B : Type} [CommRing B] [Algebra ℂ B]

variable {n m : ℕ} {P : Poles B n} (M : Marks P m)
open AlgebraicBundleRelative
variable {r : ℕ} (T : Coframe.Coordinates ℂ B (Fin r)) (h : (D M).Sub T)

abbrev op (i : Fin r) := (((D M).respects T h).operators 1).d i

theorem computes (v : Q P m) (x : Omega ℂ P.Ring 1) (u : Fin r → Marks.Ring B m)
    (hx : d ℂ P.Ring 1 x=0)
    (hp : forget B P.Ring 1 x=line B P.Ring P.t v.1)
    (hy : pull (M.eval.restrictScalars ℂ) 1 x-dy ℂ (Marks.Ring B m) v.2 =
      -(∑i, line ℂ _ (t (Marks.Ring B m) T i) (u i))) (i) :
    op M T h i (classOf M v) = classOf M (0,u i) := by
  let F := (D M).family T h
  let a := pack (D M).abs 0 x (fn ℂ (Marks.Ring B m) v.2)
  let b (j) := pack (D M).abs 0 0 (fn ℂ (Marks.Ring B m) (u j))
  have hw : F.O.Witness a b := by
    change (D M).absolute.d a=F.O.sum b
    unfold a b F
    rw [diff,rightSum]
    change pack (D M).abs 1 (d ℂ P.Ring 1 x)
      (pull (M.eval.restrictScalars ℂ) 1 x-d ℂ (Marks.Ring B m) 0 (fn ℂ _ v.2))=
      pack (D M).abs 1 0 (-∑i, wedge ℂ (t (Marks.Ring B m) T i) 0 (fn ℂ (Marks.Ring B m) (u i)))
    rw [hx,dy_fn,hy]
    simp only [wedge_fn]
  have ha : F.π.f a = pair M v := by
    unfold F a
    rw [reduce_pack]
    change pack (D M) 0 (forget B P.Ring 1 x) (forget B (Marks.Ring B m) 0 (fn ℂ _ v.2))=_
    rw [hp,fn,forget_sing];rfl
  have hb : F.π.f (b i) = pair M (0,u i) := by
    unfold F b
    rw [reduce_pack,map_zero]
    change pack (D M) 0 0 (forget B (Marks.Ring B m) 0 (fn ℂ _ (u i)))=
      pack (D M) 0 (line B P.Ring P.t 0) (fn B _ (u i))
    rw [map_zero,fn,forget_sing];rfl
  apply Subtype.ext
  change F.op i (classOf M v).val = _
  rw [value,value]
  exact F.O.formula hw i _ _ ha hb

theorem mark (y : Marks.Ring B m) (i) :
    op M T h i (classOf M (0,y)) = classOf M (0,partials T i y) := by
  apply computes M T h (0,y) 0 (fun j => partials T j y)
  · exact map_zero _
  · exact (map_zero _).trans (map_zero _).symm
  rw [map_zero,zero_sub]
  change -dy ℂ (Marks.Ring B m) y=_
  have e := expand T y 1
  rw [via,one_smul] at e
  simp only [one_mul] at e
  rw [e]

def slots (j : Fin n) (i : Fin r) : Marks.Ring B m :=
  M.eval (P.u j)*partials T i (M.eval (P.g j))

theorem log (j : Fin n) (i) : op M T h i (classOf M (P.u j,0)) =
    classOf M (0,-slots M T j i) := by
  apply computes M T h (P.u j,0) (line ℂ P.Ring (P.g j) (P.u j)) (fun k => -slots M T j k)
  · exact log_closed _ _ _ _ (P.mul' j)
  · change forget B P.Ring 1 (sing ℂ _ 1 _ _)=_
    rw [forget_sing]
    change line B _ (P.g j) _=line B P.Ring P.t _
    rw [via,via,P.diff_g]
  change pull (M.eval.restrictScalars ℂ) 1 _ -dy ℂ (Marks.Ring B m) 0=_
  rw [map_zero,sub_zero,pull_line]
  change line ℂ _ (M.eval (P.g j)) (M.eval (P.u j)) = _
  rw [expand T]
  simp only [map_neg,Finset.sum_neg_distrib,neg_neg]
  rfl

end SharpPeriods.DeligneLine
