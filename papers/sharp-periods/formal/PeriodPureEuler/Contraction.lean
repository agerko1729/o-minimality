module

public import PeriodPureEuler.Retraction

@[expose] public section

/-! # Contraction along the Euler field and horizontal differential forms. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureEuler
open Koszul DeRham PureTwists
variable {ι : Type} (S : Face ι)

def velocity : One ℂ (D S) →ₗ[D S] D S := (frame S).constr (D S) (X S)

def flow : Homotopy.Tangent ℂ (D S) (D S) where
  point := AlgHom.id ..
  rate := (velocity S).toAddMonoidHom.comp (KaehlerDifferential.D ℂ (D S)).toLinearMap.toAddMonoidHom
  base c := by change velocity S (KaehlerDifferential.D _ _ _) = 0; simp
  product a b := by
    change velocity S (KaehlerDifferential.D _ _ (a*b)) = _
    rw [Derivation.leibniz,map_add,(velocity S).map_smul,(velocity S).map_smul]
    rfl

abbrev rate := (flow S).rate
theorem rate_at (i : ι) : rate S (X S i) = X S i := by
  change velocity S (KaehlerDifferential.D ℂ (D S) (X S i)) = _
  rw [←frame_at,velocity,Module.Basis.constr_basis]

theorem product (x y : D S) : rate S (x*y) = x * rate S y + y * rate S x :=
  (flow S).product ..

theorem stationary (x : U S) : rate S x.val = 0 := by
  refine Proj.induction ℂ (q ι) S (P:=fun x => rate S x.val = 0)
    (fun i j hj => ?_) (flow S).base (fun _ _ h g => ?_) (fun _ _ h g => ?_) x
  · let t := Proj.ratio (q ι) S i j hj
    have e : t * X S j = X S i := Proj.clear ..
    have f := congrArg (rate S) e
    rw [product,rate_at,rate_at,e] at f
    exact (Proj.unit (q ι) S hj).mul_left_cancel ((add_eq_left.mp f).trans (mul_zero _).symm)
  · rw [Subalgebra.coe_add,map_add,h,g,add_zero]
  rw [Subalgebra.coe_mul,product,h,g,mul_zero,mul_zero,add_zero]

def contract (n : ℕ) : A S n →ₗ[D S] A S n.pred where
  toFun := (flow S).interior n
  map_add' := map_add _
  map_smul' := (flow S).interior_scale

theorem empty (x : A S 0) : contract S 0 x = 0 := by
  rw [PureCurve.represent ℂ (D S) x,(contract S 0).map_smul]
  change _ • (flow S).interior 0 _ = _
  rw [Homotopy.Tangent.interior_symbol,Homotopy.Tangent.stack,smul_zero]

theorem interior (n : ℕ) (a : D S) (x : A S n) :
    contract S (n+1) (wedge ℂ a n x) =
      rate S a • x - Homotopy.raise ℂ a n (contract S n x) := by
  let e : A S n →ₗ[D S] A S n := rate S a • LinearMap.id -
    (Homotopy.raise ℂ a n).comp (contract S n)
  have eq (v : Word (D S) n) : contract S (n+1) (wedge ℂ a n (symbol ℂ v)) = e (symbol ℂ v) := by
    rw [wedge_apply]
    exact (flow S).interior_cons a v
  change contract S (n+1) (wedge ℂ a n x) = e x
  induction x using Homotopy.induction with
  | h a v => rw [(wedge ℂ _ _).map_smul,(contract S _).map_smul,e.map_smul,eq]
  | hadd x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem horizontal (n : ℕ) (x : R S n) : contract S n (inc S n x) = 0 := by
  induction n with
  | zero => exact empty S _
  | succ n ih =>
    induction x using Homotopy.induction with
    | h a v =>
      rw [scale,(contract S _).map_smul,←Fin.cons_self_tail v,←wedge_apply,push,
        interior,stationary,ih,zero_smul,map_zero,sub_zero,smul_zero]
    | hadd x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
end SharpPeriods.PureEuler
