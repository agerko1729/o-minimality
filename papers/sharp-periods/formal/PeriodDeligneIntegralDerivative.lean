module

public import PeriodDeligneReducedModification
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral

@[expose] public section

/-! # Iterated commutators with multiplication recover powers of derivatives -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralDerivative
open SharpPeriods.Lattice (RingDerivative)
variable {K:Type} [CommRing K] (D:RingDerivative K) (b:K)

def comm (f:K→K) (z:K) := f (b*z)-b*f z
def B (n:ℕ) := (comm b)^[n]
def iter (n:ℕ) := (D.op : K→K)^[n]
theorem step (n:ℕ) (f:K→K) (z:K) :
    B b (n+1) f z=B b n f (b*z)-b*B b n f z := by
  unfold B
  rw [Function.iterate_succ_apply']
  rfl
theorem expands (n:ℕ) (f:K→K) (z:K) :
    B b (n+1) (D.op ∘ f) z=D.op (B b (n+1) f z) + (n+1:ℕ)*D.op b*B b n f z := by
  induction n generalizing z with
  | zero =>
    rw [step,step]
    simp only [B,Function.iterate_zero_apply,Function.comp_apply,map_sub,D.product,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
    ring
  | succ n ih =>
    rw [step,ih,ih,step _ (n+1),map_sub,D.product,step b n f z]
    push_cast
    ring
theorem symbol (n:ℕ) (z:K) :
    B b n (iter D n) z=n.factorial*(D.op b)^n*z := by
  induction n generalizing z with
  | zero => simp [B,iter]
  | succ n ih =>
    have a : B b (n+1) (iter D n) z=0 := by rw [step,ih,ih];ring
    have u : iter D (n+1)=D.op ∘ iter D n := Function.iterate_succ' _ _
    rw [u,expands,a,map_zero,ih,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

end SharpPeriods.DeligneIntegralDerivative


end

/-! ## Two factors of the denominator clear every power of the derivative -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralDerivative
open SharpPeriods.Lattice (RingDerivative)
variable {K:Type} [CommRing K] (D:RingDerivative K) (b:K)

variable (S:Subring K)
def Works (x:K) := ∀j:ℕ,x*b^j ∈ S
theorem member {x:K} (hx:Works b S x) : x∈S := by simpa using hx 0
theorem advance {x:K} (hx:Works b S x) : Works b S (b*x) := by
  intro j
  rw [mul_comm b x,mul_assoc,←pow_succ']
  exact hx (j+1)

variable (h:∀x∈S,D.op x∈S)
include h
theorem powers (n:ℕ) (x:K) (hx:x∈S) : iter D n x∈S := by
  induction n with
  | zero => exact hx
  | succ n ih => exact (show iter D (n+1) x=D.op (iter D n x) from Function.iterate_succ_apply' _ _ _).symm ▸ h _ ih

theorem bounds (m n:ℕ) {x y:K} (a:Works b S x) (c:Works b S y) :
    x*B b m (iter D n) y∈S := by
  induction m generalizing x y with
  | zero => exact S.mul_mem (member _ _ a) (powers D S h n y (member _ _ c))
  | succ m ih =>
    rw [step,mul_sub,←mul_assoc,mul_comm x b]
    exact S.sub_mem (ih a (advance _ _ c)) (ih (advance _ _ a) c)

theorem double {x:K} (a:Works b S x) (n:ℕ) :
    (n.factorial:K)*(x*x)*(D.op b)^n∈S := by
  have t := bounds D b S h n n a a
  rw [symbol] at t
  convert t using 1
  ring

end SharpPeriods.DeligneIntegralDerivative


end

/-! ## Derivations preserve integral closure in characteristic zero -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralDerivative
open SharpPeriods.Lattice (RingDerivative)
variable {K:Type} [CommRing K] (D:RingDerivative K) (b:K)

variable {R L:Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra ℚ R]
  [Field L] [Algebra R L] [IsFractionRing R L]
theorem integral (d:RingDerivative L)
    (h:∀x∈(algebraMap R L).range,d.op x∈(algebraMap R L).range)
    {v:L} (z:IsIntegral R v) : IsIntegral R (d.op v) := by
  let g := algebraMap R L
  obtain ⟨a,ha,t⟩ := z.isAlmostIntegral
  simp only [Algebra.smul_def] at t
  apply IsAlmostIntegral.isIntegral
  refine ⟨a*a,(nonZeroDivisors R).mul_mem ha ha,fun n => ?_⟩
  have r := double d v g.range h t n
  have f : IsUnit (n.factorial:R) := by
    rw [←map_natCast (algebraMap ℚ R)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).map _
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp f
  have b := g.range.mul_mem (show g c∈g.range from ⟨c,rfl⟩) r
  rw [←mul_assoc,←mul_assoc,mul_comm (g c),←map_natCast g,←map_mul,hc,map_one,one_mul] at b
  rw [Algebra.smul_def,map_mul]
  exact b

def Claims : Prop := ∀ {R L:Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra ℚ R]
  [Field L] [Algebra R L] [IsFractionRing R L] (d:RingDerivative L),
  (∀x∈(algebraMap R L).range,d.op x∈(algebraMap R L).range) →
    ∀v:L,IsIntegral R v → IsIntegral R (d.op v)
theorem verified : Claims := @integral

end SharpPeriods.DeligneIntegralDerivative
