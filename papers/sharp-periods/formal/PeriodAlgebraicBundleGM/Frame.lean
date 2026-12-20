module

public import PeriodAlgebraicBundleGM.Connection
public import PeriodAlgebraicBundleLine.LineBasis

@[expose] public section

/-! # A free principal restriction of the cohomology over an affine base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGM

open AlgebraicBundleLine AlgebraicBundleGrowth AlgebraicBundleNode
variable {n : ℕ} {A C : System}
variable {B : Type} [CommRing B] [Algebra ℂ B]
    (D : Coframe.Coordinates ℂ B (Fin n))
theorem coordinates : Variation.Coordinates D.x D.component := by
  refine ⟨D.dual,?_⟩
  refine top_unique fun w _ => ?_
  rw [← D.linear_repr w]
  let L := Submodule.span B (range fun i => KaehlerDifferential.D ℂ B (D.x i))
  exact L.sum_mem (t := Finset.univ) (fun i _ => L.smul_mem (D.repr w i) (Submodule.subset_span (mem_range_self i)))

theorem independent [Algebra.Smooth ℂ B] [Nontrivial B] : Injective (MvPolynomial.aeval (R := ℂ) D.x) :=
  Affine.independent (coordinates D)

namespace Family
variable {D} (F : Family D A C)
def certified := letI := F.module'; ∃ a : B, a ≠ 0 ∧ SpecializationFree.BasisOn a C.H
theorem basis [IsDomain B] [Algebra.Smooth ℂ B] (h : F.operators.Holonomic) : F.certified := by
  let _ := F.module'
  have : IsScalarTower ℂ B C.H := IsScalarTower.of_algebraMap_smul fun c x =>
    DFunLike.congr_fun (F.action.commutes c) x
  have hx (i) : F.operators.x i = Polynomials.mult ℂ (D.x i) := rfl
  have hd : SpecializationFree.Leibniz B (fun i => (F.operators.d i).toAddMonoidHom) :=
    fun i a v => ⟨diff D i a,F.leibniz i a v⟩
  refine SpecializationFree.generic_basis hd (Basis.generated F.operators D.x hx h) ?_
  obtain ⟨V,m,hv,ha,hc⟩ := h
  have ht (i) : V.Steps 1 (Polynomials.mult ℂ (D.x i)) := by rw [← hx];exact ha (.inl i)
  exact ⟨_,fun _ _ e => Generic.rank_bound _ (independent D) ht e hv hc⟩

structure Frame where
  rank : ℕ
  v : Fin rank → C.H
  p : B
  nz : p ≠ 0
  independent : ∀ w : Fin rank → B, (∑ i, F.action (w i) (v i)) = 0 → ∀ i, w i = 0
  support : ∀ x : C.H, ∃ (k : ℕ) (a : Fin rank → B), F.action (p^k) x = ∑ i, F.action (a i) (v i)

theorem framed [IsDomain B] [Algebra.Smooth ℂ B] (h : F.Regular) : Nonempty F.Frame := by
  let _ := F.module'
  obtain ⟨p,hp,r,v,hv,hs⟩ := F.basis h.holonomic
  refine ⟨r,v,p,hp,Fintype.linearIndependent_iff.mp hv,fun x => ?_⟩
  obtain ⟨k,hk⟩ := hs x
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hk
  exact ⟨k,a,ha.symm⟩
end Family

end SharpPeriods.AlgebraicBundleGM
