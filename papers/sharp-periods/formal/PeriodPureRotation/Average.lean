module

public import PeriodPureRotation.Riemann

@[expose] public section

/-! # Integral symmetric and alternating forms from a lattice endomorphism -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureRotation
open RationalHodge FiniteHodge PureDegeneration Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

variable (T : Module.End ℂ V) (B : Bil V) (m : ℕ)

theorem commute (t : MapsTo T L L) (x) : T (cc h x) = cc h (T x) :=
  (RationalHodge.natural h h T (fun _ e => ⟨1,by omega,by rw [one_smul];exact t e⟩) x).symm

theorem preserves (t : MapsTo T L L) (j : ℕ) : MapsTo (T^j : Module.End ℂ V) L L := by
  induction j with
  | zero => exact fun _ a => a
  | succ j ih =>
    rw [pow_succ]
    exact fun _ a => ih (t a)

def total : Bil V := ∑ j∈Finset.range m,LinearMap.BilinForm.comp B (T^j) (T^j)

theorem total_eq (x y : V) :
    total T B m x y = ∑ j∈Finset.range m,B ((T^j) x) ((T^j) y) := by
  simp only [total,LinearMap.sum_apply,LinearMap.BilinForm.comp_apply]

theorem positive (b : Positive h B) (t : MapsTo T L L) (n : 0<m) : Positive h (total T B m) where
  symmetric x y := by
    rw [total_eq,total_eq]
    exact Finset.sum_congr rfl fun j _ => b.symmetric _ _
  positive x hx := by
    rw [total_eq]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨0,Finset.mem_range.mpr n,b.positive x hx⟩
    rw [commute h _ (preserves T t j)]
    by_cases e : (T^j) x=0
    · rw [e,map_zero,map_zero,LinearMap.zero_apply]
    exact (b.positive _ e).le
  integral x hx y hy := by
    rw [total_eq]
    exact Submodule.sum_mem _ fun j _ => b.integral _ (preserves T t j hx) _ (preserves T t j hy)

theorem invariant (x y : V) (a : (T^m) x = x) (b : (T^m) y = y) :
    total T B m (T x) (T y) = total T B m x y := by
  rw [total_eq,total_eq]
  let f (j : ℕ) := B ((T^j) x) ((T^j) y)
  have e : f m = f 0 := by unfold f;rw [a,b];rfl
  have v := (Finset.sum_range_succ' f m).symm.trans (Finset.sum_range_succ f m)
  rw [e] at v
  have z := add_right_cancel v
  simpa only [f,pow_succ,Module.End.mul_apply] using z

def skew : Bil V :=
  LinearMap.BilinForm.comp B LinearMap.id T - LinearMap.BilinForm.comp B T LinearMap.id

theorem skew_eq (x y : V) : skew T B x y = B x (T y) - B (T x) y := rfl

theorem antisym (b : Positive h B) (x y : V) : skew T B x y = -skew T B y x := by
  rw [skew_eq,skew_eq,neg_sub,b.symmetric x,b.symmetric (T x)]

theorem real (b : Positive h B) (t : MapsTo T L L) (x y : V) :
    star (skew T B x y) = skew T B (cc h x) (cc h y) := by
  rw [skew_eq,skew_eq,star_sub,b.real,b.real,commute h T t,commute h T t]

theorem integral (b : Positive h B) (t : MapsTo T L L) (x) (hx : x∈L) (y) (hy : y∈L) :
    skew T B x y ∈ ZC :=
  ZC.sub_mem (b.integral _ hx _ (t hy)) (b.integral _ (t hx) _ hy)

end SharpPeriods.PureRotation
