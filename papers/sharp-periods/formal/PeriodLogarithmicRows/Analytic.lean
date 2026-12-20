module

public import PeriodLogarithmicRows.Primitive

@[expose] public section

/-!
# Analyticity of the full period matrix on any realization
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


namespace Frame
variable (A : Frame P m n)
variable (D : Image P) (C : Chart D.M)
open RegularSections (row)

theorem expands (l : Fin n → Fin m → Schemes.Point S → ℂ) (i : Fin n) (j : Fin C.r)
    (q : RationalEtale.Pt C.ring) :
    row D C (A.v (.inr i)) j q=row D C (A.flat l i) j q+
      ∑ k,l i k (Op.point C.U q) * row D C (A.v (.inl k)) j q := by
  simp only [row,flat,map_sub,map_sum,map_smul,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    sub_add_cancel]

theorem analytic (i : Fin m ⊕ Fin n) (j : Fin C.r) {q : RationalEtale.Pt C.ring}
    (u : RationalSections.Local C.t q) : AnalyticAt ℂ (row D C (A.v i) j ∘ u.g) (RationalEtale.coords C.t q) := by
  have a (k) := RegularSections.flat D C (A.v (.inl k)) u (A.flat_left k _) j
  cases i with
  | inl k => exact a k
  | inr i =>
    let l := A.logs (Op.point C.U q)
    have h := RegularSections.flat D C (A.flat l i) u (A.locally _ q i) j
    have s := Finset.analyticAt_sum Finset.univ (fun k _ => ((A.u i k).analytic D C u).mul (a k))
    refine (h.add s).congr (.of_forall fun y => ?_)
    simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,comp_apply]
    exact (A.expands D C l i j _).symm

theorem holomorphic (i : Fin m ⊕ Fin n) (j : Fin C.r) :
    RationalSections.Holomorphic C.t (row D C (A.v i) j) := by
  intro q
  obtain ⟨u⟩ := RationalMorphism.inverse C q
  exact ⟨u,A.analytic D C i j u⟩
end Frame


end SharpPeriods.LogarithmicRows
