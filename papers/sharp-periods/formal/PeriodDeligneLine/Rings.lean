module

public import PeriodDeligneKummer
public import PeriodDeligneGeometry
public import PeriodDeRham.Exterior

@[expose] public section

/-! # Relative diagrams of two affine algebras -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine

open AlgebraicBundleDiagram
abbrev G := Hyperdescent.Pair.shape 1

abbrev edge : G.Edge 0 1 := (0 : Fin 1)

variable (B : Type) [CommRing B] [Algebra ℂ B]

structure Term where
  R : Type
  [ring : CommRing R]
  [sc : Algebra ℂ R]
  [base : Algebra B R]
  [tower : IsScalarTower ℂ B R]
attribute [instance] Term.ring Term.sc Term.base Term.tower

abbrev term (R : Type) [CommRing R] [Algebra ℂ R] [Algebra B R] [IsScalarTower ℂ B R] :
    Term B := ⟨R⟩

variable {B} {R T : Type} [CommRing R] [Algebra ℂ R] [Algebra B R] [IsScalarTower ℂ B R]
  [CommRing T] [Algebra ℂ T] [Algebra B T] [IsScalarTower ℂ B T]
  (f : R →ₐ[B] T)

abbrev nodes (R T : Term B) (i : G.Node) := if i.val=0 then R else T

abbrev arrows (i j : G.Node) (e : G.Edge i j) :
    (nodes (term B R) (term B T) i).R →ₐ[B] (nodes (term B R) (term B T) j).R := by
  have a : i=0 := by
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact Fin.elim0 e
    exact Fin.elim0 e
  have b : j=1 := by
    fin_cases i <;> fin_cases j
    · exact Fin.elim0 e
    · rfl
    · exact Fin.elim0 e
    rfl
  subst i;subst j;exact f

theorem level (i : G.Node) : G.level i = i.val := by fin_cases i <;> rfl

abbrev rings : Rings B G where
  R i := (nodes (term B R) (term B T) i).R
  map := arrows f
  cancel i j := by
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun d _ => ?_
    have x := G.order i t e
    have y := G.order t j d
    rw [level t,level i] at x
    rw [level j,level t] at y
    have z : j.val < 2 := j.isLt
    omega

theorem applied : (rings f).map 0 1 edge = f := rfl

theorem smooth [Algebra.Smooth B R] [Algebra.Smooth B T] (i) :
    Algebra.Smooth B ((rings f).R i) := by
  fin_cases i
  · exact (inferInstance : Algebra.Smooth B R)
  · exact (inferInstance : Algebra.Smooth B T)

variable (D : Block G)

theorem left (x : D.total.E) : D.total.d x 0 = (D.X 0).d (x 0) := by
  change G.sign 0 • _ + D.h x 0 = _
  have h : D.h x 0 = 0 := by
    rw [D.horiz]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun e _ => ?_
    have r := G.order i 0 e
    rw [show G.level 0=0 from rfl] at r
    omega
  rw [h,add_zero,show G.sign 0=1 from pow_zero _,one_smul]

theorem right (x : D.total.E) :
    D.total.d x 1 = (D.map 0 1 edge).f (x 0) - (D.X 1).d (x 1) := by
  change G.sign 1 • _ + D.h x 1 = _
  have h : D.h x 1 = (D.map 0 1 edge).f (x 0) := by
    rw [D.horiz,Fin.sum_univ_two]
    change (∑ e : Fin 1,G.weight 0 1 e • (D.map 0 1 e).f (x 0)) +
      (∑ e : Fin 0,G.weight 1 1 e • (D.map 1 1 e).f (x 1)) = _
    rw [Fin.sum_univ_one,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change (1:ℂ) • _ = _
    rw [one_smul]
  rw [h,show G.sign 1= -1 from pow_one _,neg_one_smul,add_comm,← sub_eq_add_neg]

end SharpPeriods.DeligneLine


end

/-! ## Forms on the open line and on the marks -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer
variable (B R : Type) [CommRing B] [CommRing R] [Algebra B R]

abbrev sing (k : ℕ) (v : Word R k) : R →ₗ[R] Omega B R k :=
  LinearMap.toSpanSingleton R _ (symbol B v)
abbrev fn := sing B R 0 Fin.elim0
abbrev line (t : R) := sing B R 1 (fun _ => t)

theorem empty_rule : Rule B (fun _ : Word R 0 => (1:R)) where
  equal _ i := Fin.elim0 i
  base _ i := Fin.elim0 i
  sum _ i := Fin.elim0 i
  mul _ i := Fin.elim0 i

theorem deriv_rule (D : Derivation B R R) : Rule B (fun v : Word R 1 => D (v 0)) where
  equal _ i j _ h := (h (Subsingleton.elim i j)).elim
  base v i a h := by rw [Fin.eq_zero i] at h;rw [h,D.map_algebraMap]
  sum v i a b := by rw [Fin.eq_zero i];simp
  mul v i a b := by rw [Fin.eq_zero i];simp [D.leibniz]

def read : Omega B R 0 →ₗ[R] R := (empty_rule B R).descend
def contract (D : Derivation B R R) : Omega B R 1 →ₗ[R] R :=
  (deriv_rule B R D).descend

theorem read_fn (a : R) : read B R (fn B R a) = a := by
  change read B R (a • symbol B Fin.elim0) = a
  rw [map_smul,read,Rule.on_symbol,smul_eq_mul,mul_one]
theorem fn_read (v : Omega B R 0) : fn B R (read B R v) = v := by
  have h : (fn B R).comp (read B R)=LinearMap.id := DeRham.ext B fun x => by
    change read B R (symbol B x) • symbol B (A:=R) Fin.elim0 = symbol B x
    rw [read,Rule.on_symbol,one_smul,Subsingleton.elim x Fin.elim0]
  exact DFunLike.congr_fun h v

theorem d_fn (x : R) : d B R 0 (fn B R x) = symbol B (fun _ : Fin 1 => x) := by
  change d B R 0 (x • symbol B Fin.elim0) = _
  rw [d_term]
  congr 1
  funext i
  rw [Fin.eq_zero i,Fin.cons_zero]

theorem wedge_fn (a x : R) : wedge B a 0 (fn B R x)=line B R a x := by
  change wedge B a 0 (x • symbol B Fin.elim0) = x • _
  rw [map_smul,wedge_apply]
  congr 2
  funext i
  rw [Fin.eq_zero i,Fin.cons_zero]

theorem vanish (k : ℕ) (h : ∀ x : Word R k,symbol B x=0) (v : Omega B R k) : v=0 := by
  obtain ⟨y,rfl⟩ := symbol_surj B v
  simp only [project_sum,h,smul_zero,Finset.sum_const_zero]

theorem etale [Algebra.FormallyUnramified B R] (k : ℕ) (v : Omega B R (k+1)) : v=0 := by
  apply vanish B R _ _ v
  intro x
  rw [← Fin.cons_self_tail x,← wedge_apply,← act_d,Subsingleton.elim (KaehlerDifferential.D B R (x 0)) 0,map_zero,LinearMap.zero_apply]

variable {B R} {T : Type} [CommRing T] [Algebra B T] (f : R →ₐ[B] T)

theorem pull_fn (a : R) : pull f 0 (fn B R a)=fn B T (f a) := by
  change pull f 0 (a • symbol B Fin.elim0) = f a • symbol B (A:=T) Fin.elim0
  rw [pull_smul,pull_symbol,Subsingleton.elim (f ∘ Fin.elim0) Fin.elim0]

theorem pull_line (a x : R) : pull f 1 (line B R a x)=line B T (f a) (f x) := by
  change pull f 1 (x • symbol B _) = _
  rw [pull_smul,pull_symbol];rfl

end SharpPeriods.DeligneLine


end

/-! ## The relative cotangent line and the residue coefficient -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer
variable {B : Type} [CommRing B] {n : ℕ} (P : Poles B n)

theorem wedge_dx (x : P.Ring) (k : ℕ) : wedge B x k=P.dx x • wedge B P.t k := by
  rw [← act_d,P.derivation,map_smul,act_d]

theorem symbol_dx (v : Word P.Ring 1) : symbol B v = line B P.Ring P.t (P.dx (v 0)) := by
  have e := wedge_fn B P.Ring P.t (P.dx (v 0))
  rw [← e]
  conv_lhs => rw [← Fin.cons_self_tail v,← wedge_apply,wedge_dx]
  change P.dx (v 0) • wedge B P.t 0 (symbol B (Fin.tail v)) =
    wedge B P.t 0 (P.dx (v 0) • symbol B Fin.elim0)
  rw [map_smul,Subsingleton.elim (Fin.tail v) Fin.elim0]

theorem contract_line (a : P.Ring) : contract B P.Ring P.dx (line B P.Ring P.t a) = a := by
  change contract B P.Ring P.dx (a • symbol B (fun _ => P.t)) = _
  rw [map_smul,contract,Rule.on_symbol,P.dx_t,smul_eq_mul,mul_one]

theorem line_contract (v : Omega B P.Ring 1) :
    line B P.Ring P.t (contract B P.Ring P.dx v) = v := by
  have h : (line B P.Ring P.t).comp (contract B P.Ring P.dx)=LinearMap.id :=
    DeRham.ext B fun x => by
      rw [LinearMap.comp_apply,contract,Rule.on_symbol,LinearMap.id_apply,symbol_dx P x]
  exact DFunLike.congr_fun h v

theorem d_dx (x : P.Ring) : d B P.Ring 0 (fn B P.Ring x)=line B P.Ring P.t (P.dx x) := by
  rw [d_fn,symbol_dx]

theorem higher (k : ℕ) (v : Omega B P.Ring (k+2)) : v=0 := by
  apply vanish B P.Ring _ _ v
  intro x
  rw [← Fin.cons_self_tail x,← wedge_apply,← Fin.cons_self_tail (Fin.tail x),← wedge_apply,
    wedge_dx P (x 0),wedge_dx P (Fin.tail x 0),LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,basic_square,smul_zero,smul_zero]

end SharpPeriods.DeligneLine
