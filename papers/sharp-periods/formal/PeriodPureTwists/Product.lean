module

public import PeriodPureTwists.Fractions

@[expose] public section

/-! # The ratio chart and multiplication of twists. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwists
open Koszul Coherent

variable {ι : Type} (S : Face ι)

theorem pulled (x : B ι) : Proj.pulled ℂ (q ι) S x = a S x := by
  change a S (MvPolynomial.aeval MvPolynomial.X x) = _
  simp

theorem poly {c} {x : B ι} (h : x∈forms ι ℂ c) : a S x∈piece S c :=
  (mem S c _).mpr ⟨0,x,by simpa [weightAt],by simp⟩

theorem coordinate (i : ι) : X S i∈piece S 1 := by
  apply poly S
  simpa only [pow_one,Nat.cast_one] using var_forms (A:=ℂ) i 1

theorem multiply {b c : ℤ} {x y : D S} (hx : x∈piece S b) (hy : y∈piece S c) :
    x*y∈piece S (b+c) := by
  obtain ⟨k,u,hu,e⟩ := (mem S b _).mp hx
  obtain ⟨l,v,hv,f⟩ := (mem S c _).mp hy
  refine (mem S _ _).mpr ⟨k+l,u*v,?_,?_⟩
  · rw [show weightAt (b+c) (k+l) S.val = weightAt b k S.val + weightAt c l S.val by
      unfold weightAt
      push_cast
      ring]
    exact forms_mul hu hv
  rw [map_mul,←e,←f,pow_add]
  ring

variable [LinearOrder ι]

theorem chart (x : D S) : x∈piece S 0 ↔ x∈U S := by
  rw [mem,Proj.degree_zero]
  simp only [Proj.Represented,weightAt,pulled,Nat.cast_mul,zero_add]

theorem chart_mul {b} {x y : D S} (hx : x∈U S) (hy : y∈piece S b) : x*y∈piece S b := by
  simpa only [zero_add] using multiply S ((chart S x).mpr hx) hy

def Z (i : ι) (hi : i∈S.val) : D S := ↑((Proj.unit (q ι) S hi).unit⁻¹)

omit [LinearOrder ι] in
theorem cancel (i : ι) (hi : i∈S.val) : Z S i hi * X S i = 1 := by
  exact (Proj.unit (q ι) S hi).val_inv_mul

theorem inverse (i : ι) (hi : i∈S.val) : Z S i hi∈piece S (-1) := by
  refine (mem S _ _).mpr ⟨1,mon ℂ (S.val.erase i),?_,?_⟩
  · have e := Finset.card_erase_add_one hi
    rw [show weightAt (-1) 1 S.val = (S.val.erase i).card by unfold weightAt; omega]
    simpa only [pow_one,one_mul] using prod_forms (A:=ℂ) (S.val.erase i) 1
  rw [pow_one,show J S= _ from prod_face (q ι) hi,map_mul]
  have c := cancel S i hi
  change (X S i * a S _) * Z S i hi = _
  rw [mul_comm,←mul_assoc,c,one_mul]

omit [LinearOrder ι] in
theorem value (i j : ι) (hj : j∈S.val) : Proj.ratio (q ι) S i j hj = Z S j hj * X S i := by
  rw [show X S i = Proj.ratio (q ι) S i j hj * X S j from (Proj.clear ..).symm,mul_left_comm,cancel,mul_one]

end SharpPeriods.PureTwists
