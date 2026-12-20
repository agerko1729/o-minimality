module

public import PeriodAlgebraicBundle.Operators
public import PeriodVariation.Coordinates

@[expose] public section

/-! # A finite splitting of the Kähler differential on any smooth affine algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

abbrev Vec (K : Type) [CommRing K] [Algebra ℂ K] := Derivation ℂ K K
structure Frame (K : Type) [CommRing K] [Algebra ℂ K] where
  I : Type
  [finite : Fintype I]
  t : I → K
  u : I → Vec K
  expand : ∀ d : Vec K, d = ∑ i,d (t i) • u i
attribute [instance] Frame.finite

namespace Frame
def ev (b : K) : Vec K →ₗ[K] K where
  toFun d := d b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem formula (F : Frame K) (d : Vec K) (b : K) :
    d b = ∑ i,d (F.t i) * F.u i b := by
  change ev b d = _
  conv_lhs => rw [F.expand d,map_sum]
  rfl

theorem smooth (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] : Nonempty (Frame K) := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := K)
  let t := fun i : ↥s => (i:K)
  let D := KaehlerDifferential.D ℂ K
  let F := Fintype.linearCombination K (D ∘ t)
  have hf : Surjective F := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination]
    let P := Submodule.span K (range (D ∘ t))
    have h (x : K) (hx : x ∈ Algebra.adjoin ℂ (s:Set K)) : D x ∈ P := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · exact fun a ha => Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
      · intro a;rw [D.map_algebraMap];exact P.zero_mem
      · intro a b _ _ ha hb;rw [map_add];exact P.add_mem ha hb
      intro a b _ _ ha hb;rw [D.leibniz];exact P.add_mem (P.smul_mem a hb) (P.smul_mem b ha)
    apply top_unique
    rw [← KaehlerDifferential.span_range_derivation,Submodule.span_le]
    rintro _ ⟨x,rfl⟩;exact h x (hs.symm ▸ Algebra.mem_top)
  obtain ⟨G,hG⟩ := Module.projective_lifting_property F LinearMap.id hf
  let u i := ((LinearMap.proj i).comp G).compDer D
  refine ⟨↥s,t,u,fun d => Derivation.ext fun b => ?_⟩
  have e := congrArg d.liftKaehlerDifferential (DFunLike.congr_fun hG (D b))
  change d.liftKaehlerDifferential (∑i,G (D b) i • D (t i)) = d.liftKaehlerDifferential (D b) at e
  simp only [map_sum,map_smul,D,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul] at e
  change d b = ev b (∑ i,d (t i) • u i)
  rw [map_sum,← e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end Frame

end SharpPeriods.AlgebraicBundleAction


end

/-! ## Euler contraction lowers the order of a differential operator -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

namespace Symbol
variable (P Q : Op K) (a b : K)
def ad (a : K) : Op K →+ Op K where
  toFun P := bracket P a
  map_zero' := bracket_zero a
  map_add' P Q := bracket_add P Q a
theorem swap : bracket (bracket P a) b = bracket (bracket P b) a := by
  ext x;simp only [acts,mul_left_comm a b]
  ring
theorem constant (h : Order 1 P) : P = left (P 1) := by
  ext x
  change P x=P 1*x
  have e := DFunLike.congr_fun (show bracket P x=0 from h x) 1
  simpa only [acts,mul_one,one_mul,LinearMap.zero_apply,sub_eq_zero,mul_comm x] using e

def field (h : Order 2 P) : Vec K :=
  Derivation.mk' (P-left (P 1)) (fun x y => by
    have e := DFunLike.congr_fun (constant _ (h x)) y
    change P (x*y)-x*P y = (P (x*1)-x*P 1)*y at e
    change P (x*y)-P 1*(x*y)=x*(P y-P 1*y)+y*(P x-P 1*x)
    rw [mul_one] at e
    linear_combination e)
theorem one (h : Order 2 P) : bracket P a = left (field P h a) := by
  rw [constant _ (h a)]
  congr 1;change P (a*1)-a*P 1=P a-P 1*a
  rw [mul_one,mul_comm]

variable (F : Frame K)
def collect := ∑i,bracket P (F.t i)*left (F.u i a)
theorem exchange : bracket (collect P a F) b = collect (bracket P b) a F := by
  change ad b (∑i,_) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change bracket _ b = _
  rw [bracket_mul,bracket_left,mul_zero,zero_add,swap]
theorem contract {m} (h : Order (m+2) P) : Order m (bracket P a - collect P a F) := by
  induction m generalizing P with
  | zero =>
    have hv : bracket P a = collect P a F := by
      unfold collect
      simp only [one P _ h]
      ext x
      rw [LinearMap.sum_apply]
      change field P h a * x = ∑i,field P h (F.t i) * (F.u i a*x)
      rw [F.formula (field P h) a,Finset.sum_mul]
      simp only [mul_assoc]
    exact sub_eq_zero.mpr hv
  | succ m ih =>
    intro b
    change Order m (ad b (_ - _))
    rw [map_sub]
    change Order m (bracket (bracket P a) b - bracket (collect P a F) b)
    rw [swap,exchange]
    exact ih _ (h b)

def euler := ∑i,bracket P (F.t i)*(F.u i).toLinearMap
theorem commute : bracket (euler P F) a = collect P a F + euler (bracket P a) F := by
  change ad a (∑i,_) = _
  rw [map_sum,collect,euler,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change bracket _ a = _
  rw [bracket_mul,bracket_derivation,swap]
theorem reduce {m} (h : Order (m+1) P) : Order m (m • P - euler P F) := by
  induction m generalizing P with
  | zero =>
    have hv (a) : bracket P a = 0 := h a
    change _=0;simp [euler,hv]
  | succ m ih =>
    intro a
    change Order m (ad a ((m+1) • P - _))
    rw [map_sub,map_nsmul]
    change Order m ((m+1) • bracket P a - bracket (euler P F) a)
    rw [commute,add_nsmul,one_nsmul,show _ + bracket P a - (collect P a F + euler (bracket P a) F) =
        (m • bracket P a - euler (bracket P a) F) + (bracket P a - collect P a F) by abel]
    exact (ih _ (h a)).add (contract P a F h)
end Symbol

end SharpPeriods.AlgebraicBundleAction
