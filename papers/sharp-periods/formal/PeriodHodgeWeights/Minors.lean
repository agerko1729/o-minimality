module

public import PeriodHodgeWeights.Travel

@[expose] public section

/-!
# Single-valued products of minors of the quotient period matrix
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}
variable (W : Flag P) (C : Chart D.M) (f g : Fin r → Fin C.r)

def minor (b : Fin r → Dual D.M x) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => C.vector x (b i) (f j)

def value (b : Fin r → Dual D.M x) := (minor D C f b).det * (minor D C g b).det

theorem independent {a b : Fin r → Dual D.M x} (ha : Fits D W a) (hb : Fits D W b) :
    value D C f g a = value D C f g b := by
  obtain ⟨T,ht,he⟩ := unimodular ha hb
  have hm (s : Fin r → Fin C.r) : T * minor D C s a = minor D C s b := by
    ext i j
    have h := congrFun (he (D.identify.sectionClass (C.frame (s j)) x)) i
    simp only [Matrix.mulVec,dotProduct,section_eq] at h
    exact h
  unfold value
  rw [← hm,← hm,Matrix.det_mul,Matrix.det_mul,mul_mul_mul_comm,ht,one_mul]

def product (x : Schemes.Point S) : ℂ :=
  if h : Available D W r x then value D C f g h.choose else 0

theorem product_eq {b : Fin r → Dual D.M x} (h : Fits D W b) :
    product D W C f g x = value D C f g b := by
  have he : Available D W r x := ⟨b,h⟩
  rw [product,dite_eq_left he]
  exact independent D W C f g he.choose_spec h

theorem product_zero (h : ¬ Available D W r x) : product D W C f g x = 0 := dite_eq_right h

end SharpPeriods.HodgeWeights
