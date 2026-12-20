module

public import PeriodPureCurve.Laurent

@[expose] public section

/-! # The first Čech cohomology of a twist on the projective line -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCurve
open DeRham

open Polynomial LaurentPolynomial

abbrev Width (s : ℤ) := (-1-s).toNat
abbrev Gap (s : ℤ) := Fin (Width s) → ℂ

def position {s} (j : Fin (Width s)) : ℤ := -1-(j.val:ℤ)

theorem between {s} (j : Fin (Width s)) : s < position j ∧ position j < 0 := by
  have h := j.isLt
  unfold position Width at *
  omega

theorem pos_inj {s} : Injective (position (s:=s)) := by
  intro i j h
  apply Fin.ext
  unfold position at h
  omega

/-- The Laurent coefficients missed by both affine charts of O(s). -/
def gap (s : ℤ) : L →ₗ[ℂ] Gap s where
  toFun x j := x.coeff (position j)
  map_add' _ _ := funext fun _ => by rw [Pi.add_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  map_smul' _ _ := funext fun _ => by rw [Pi.smul_apply,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply]; rfl

def fill (s : ℤ) : Gap s →ₗ[ℂ] L :=
  ∑ j, (AddMonoidAlgebra.lsingle (position j)).comp (LinearMap.proj j)

theorem fill_eq (s) (z : Gap s) : fill s z = ∑ j,term (position j) (z j) := by
  rw [fill,LinearMap.sum_apply]
  rfl

theorem filled (s) (z : Gap s) : gap s (fill s z) = z := by
  funext i
  change (fill s z).coeff (position i) = _
  rw [fill_eq,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,Finset.sum_eq_single i]
  · rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same]
  · intro j _ h
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right (pos_inj.ne h)]
  simp

theorem gap_left (s) (x) : gap s (incl x) = 0 := by
  funext j
  change (incl x).coeff (position j) = 0
  rw [left,ite_eq_right (not_le.mpr (between j).2)]

theorem gap_right (s) (x) : gap s (T s * reverse x) = 0 := by
  funext j
  change (T s * reverse x).coeff (position j) = 0
  rw [right,ite_eq_right (not_le.mpr (between j).1)]

theorem decompose (s : ℤ) (x : L) : ∃ a b, x = incl a + T s * reverse b + fill s (gap s x) := by
  suffices ∃ a b z, x = incl a + T s * reverse b + fill s z by
    obtain ⟨a,b,z,rfl⟩ := this
    exact ⟨a,b,by rw [map_add (gap s),map_add (gap s),gap_left,gap_right,filled,zero_add,zero_add]⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,0,0,by simp⟩
  | add u v hu hv =>
    obtain ⟨a,b,z,rfl⟩ := hu
    obtain ⟨c,d,w,rfl⟩ := hv
    exact ⟨a+c,b+d,z+w,by rw [map_add,map_add,map_add,mul_add]; abel⟩
  | single n a =>
    by_cases h : 0 ≤ n
    · exact ⟨monomial n.toNat a,0,0,by rw [lower,Int.toNat_of_nonneg h,map_zero,mul_zero,map_zero,add_zero,add_zero]⟩
    by_cases e : n ≤ s
    · exact ⟨0,monomial (s-n).toNat a,0,by rw [upper,show s-((s-n).toNat:ℤ) = n by omega,map_zero,map_zero,zero_add,add_zero]⟩
    let j : Fin (Width s) := ⟨(-1-n).toNat,by unfold Width; omega⟩
    have hj : position j = n := by unfold position j; dsimp; omega
    refine ⟨0,0,Pi.single j a,?_⟩
    rw [map_zero,map_zero,mul_zero,zero_add,zero_add,fill_eq,Finset.sum_eq_single j,Pi.single_eq_same,hj]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi,term,AddMonoidAlgebra.single_zero]
    simp

theorem gap_zero (s : ℤ) (x : L) : gap s x = 0 ↔ ∃ a b, x = incl a + T s * reverse b := by
  constructor
  · intro e
    obtain ⟨a,b,h⟩ := decompose s x
    rw [e,map_zero,add_zero] at h
    exact ⟨a,b,h⟩
  rintro ⟨a,b,rfl⟩
  rw [map_add,gap_left,gap_right,zero_add]

theorem splits (s : ℤ) (hs : -1 ≤ s) (x : L) : ∃ a b, x = incl a + T s * reverse b := by
  apply (gap_zero s x).mp
  funext i
  have := between i; omega

end SharpPeriods.PureCurve
