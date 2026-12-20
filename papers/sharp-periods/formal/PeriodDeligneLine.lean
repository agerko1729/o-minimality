module

public import PeriodDeligneLine.Derivatives

@[expose] public section

/-! # Marked coordinates and logarithmic generators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer AlgebraicBundleDiagram
variable {B : Type} [CommRing B] [Algebra ℂ B]

variable {n m : ℕ} {P : Poles B n} (M : Marks P m)

attribute [local instance] base

def edgeCoord (y : Marks.Ring B m) : V B m n :=
  Sum.elim (fun j => y 0-y j.succ) (fun _ => 0)

theorem endpoint (y : Marks.Ring B m) : classOf M (0,y) = entry M (edgeCoord y) := by
  have e : Marks.normal (edgeCoord (n:=n) y) + M.d (P.c (y 0)) = (0,y) := by
    apply Prod.ext
    · change P.logs 0+P.dx (P.c _)=0
      rw [map_zero,P.dx.map_algebraMap,add_zero]
    change Fin.cons 0 (fun j : Fin m => -(y 0-y j.succ)) + M.eval (P.c (y 0))=y
    rw [M.eval.commutes]
    funext j
    refine Fin.cases ?_ (fun t => ?_) j
    · exact zero_add _
    change -(y 0-y t.succ)+y 0 = _
    abel
  rw [← e,map_add,(vanishes M _).mpr ⟨_,rfl⟩,add_zero]
  rfl

def indicator (B : Type) [CommRing B] (j : Fin m) : Marks.Ring B m := Pi.single j.succ (-1)

theorem basis_mark (j : Fin m) : basis M (.inl j) = classOf M (0,indicator B j) := by
  rw [basis_eq,endpoint]
  congr 1
  funext k
  rcases k with k|k
  · by_cases h : j=k <;> simp [edgeCoord,indicator,h,Ne.symm (Fin.succ_ne_zero j)]
  simp [edgeCoord]

theorem basis_log (j : Fin n) : basis M (.inr j) = classOf M (P.u j,0) := by
  rw [basis_eq]
  let v : V B m n := Pi.single (.inr j) 1
  change classOf M (Marks.normal v) = _
  congr 1
  apply Prod.ext
  · change P.logs (fun i => v (.inr i))=_
    rw [← P.unit_log]
    congr 1
    funext k
    by_cases h : j=k <;> simp [v,h]
  change (Fin.cons 0 (fun i => -v (.inl i)) : Marks.Ring B m) = 0
  funext i
  refine Fin.cases rfl (fun k => ?_) i
  simp [v]

end SharpPeriods.DeligneLine


end

/-! ## The logarithmic Gauss–Manin matrix in a moving frame -/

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

attribute [local instance] base

def logder (i : Fin r) (u : Bˣ) := (u⁻¹:Bˣ).val * (T.frame i).op u

theorem logder_mul (i : Fin r) (u v : Bˣ) :
    logder T i (u*v)=logder T i u+logder T i v := by
  unfold logder
  rw [Units.val_mul,(T.frame i).product,mul_inv_rev,Units.val_mul]
  linear_combination ((u⁻¹:Bˣ).val * (T.frame i).op (u:B)) * v.inv_mul +
    ((v⁻¹:Bˣ).val * (T.frame i).op (v:B)) * u.inv_mul

omit [Algebra ℂ B] in
theorem eval_u (j : Fin n) (k : Fin (m+1)) :
    M.eval (P.u j) k = (((M.avoids j k).unit⁻¹ : Bˣ):B) := by
  apply (M.avoids j k).mul_right_cancel
  rw [show (((M.avoids j k).unit⁻¹ : Bˣ):B)*(M.b k-P.a j)=1 from (M.avoids j k).unit.inv_mul,
    ← M.at_g,← Pi.mul_apply,← map_mul,P.mul',map_one];rfl

theorem slots_eq (j i k) : slots M T j i k = logder T i (M.avoids j k).unit := by
  unfold slots partials logder;rw [Pi.mul_apply,eval_u,M.at_g];rfl

def row (i : Fin r) (j : Fin n) : V B m n :=
  Sum.elim (fun k => logder T i (M.ratio j k)) (fun _ => 0)

theorem coeff (i j) : edgeCoord (-slots M T j i)=row M T i j := by
  funext k
  rcases k with k|k
  · change -slots M T j i 0- -slots M T j i k.succ = logder T i (M.ratio j k)
    have e : M.ratio j k * (M.avoids j 0).unit = (M.avoids j k.succ).unit :=
      Units.ext (M.ratio_mul j k)
    rw [slots_eq,slots_eq,← e,logder_mul];abel
  rfl

theorem weights (i j) : op M T h i (basis M (.inl j))=0 := by
  rw [basis_mark,mark]
  have e : partials T i (indicator B j)=0 := by
    funext k;change (T.frame i).op ((Pi.single j.succ (-1:B):Marks.Ring B m) k)=0
    by_cases g : k=j.succ
    · subst k;rw [Pi.single_eq_same,map_neg,(T.frame i).one,neg_zero]
    rw [Pi.single_eq_of_ne g,map_zero]
  rw [e];exact map_zero _

theorem logarithmic (i j) : op M T h i (basis M (.inr j))=entry M (row M T i j) := by
  rw [basis_log,log,endpoint,coeff]

theorem coordinates (v : V B m n) : (basis M).equivFun (entry M v)=v := by
  change (basis M).equivFun (frame M v)=_
  simp [basis]

theorem matrix (i : Fin r) (a b : Marks.Index m n) :
    (basis M).equivFun (op M T h i (basis M a)) b =
      Sum.elim (fun _ => 0) (fun j => row M T i j b) a := by
  rcases a with a|a
  · rw [weights,LinearEquiv.map_zero];rfl
  rw [logarithmic,coordinates];rfl

end SharpPeriods.DeligneLine


end

/-! ## Relative cohomology and connection of the moving punctured line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLine
open DeRham DeligneKummer AlgebraicBundleDiagram
variable {B : Type} [CommRing B] [Algebra ℂ B]

attribute [local instance] base

structure Claims : Prop where
  smooth : ∀ {B : Type} [CommRing B] [Algebra ℂ B] {n m} {P : Poles B n} (M : Marks P m) i,
    Algebra.Smooth B ((D M).R i)
  vanished : ∀ {B : Type} [CommRing B] [Algebra ℂ B] {n m} {P : Poles B n} (M : Marks P m) {k},
    k≠1 → (D M).H k=⊥
  free : ∀ {B : Type} [CommRing B] [Algebra ℂ B] {n m} {P : Poles B n} (M : Marks P m),
    Bijective (entry M)
  derivatives : ∀ {B : Type} [CommRing B] [Algebra ℂ B] {n m} {P : Poles B n} (M : Marks P m)
    {r} (T : Coframe.Coordinates ℂ B (Fin r)) (h : (D M).Sub T) i (a b : Marks.Index m n),
    (basis M).equivFun (op M T h i (basis M a)) b =
      Sum.elim (fun _ => 0) (fun j => row M T i j b) a

theorem verified : Claims where
  smooth := sm
  vanished := other
  free := bijective
  derivatives := matrix

end SharpPeriods.DeligneLine
