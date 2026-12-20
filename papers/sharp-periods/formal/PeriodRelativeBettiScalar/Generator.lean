module

public import PeriodRelativeBettiScalar.Cochains

@[expose] public section

/-!
# Integral singular simplices and change of coefficients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Cycles.Transport
open scoped Simplicial

variable (K : Type) [Field K] [CharZero K] (P : SSetPair.{0}) (n : ℕ) (x : Relative.points P n)

theorem send_ι :
    (extend K).map (P.right.ιChainComplex x) ≫ ((absolute K).hom.app P.right).f n =
      (baseIso (algebraMap ℤ K)).hom ≫ P.right.ιChainComplex x := by
  let u := (baseIso (algebraMap ℤ K)).hom
  change _ ≫ ((SSet.chainComplexFunctorObjCompMapIso (extend K) Z).hom.app P.right).f n ≫
    (((SSet.chainComplexFunctor _).map u).app P.right).f n = _
  rw [← Category.assoc,SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f]
  exact Sigma.ι_map (fun _ : Relative.points P n => u) x

theorem send_generator :
    (extend K).map (Relative.generator P ℤ n x) ≫ (relative K P).hom.f n =
      (baseIso (algebraMap ℤ K)).hom ≫ Relative.generator P K n x := by
  have h : (extend K).map (Relative.project P ℤ n) ≫ (relative K P).hom.f n =
      ((absolute K).hom.app P.right).f n ≫ Relative.project P K n := HomologicalComplex.congr_hom (project K P) n
  unfold Relative.generator
  rw [Functor.map_comp,Category.assoc,h,← Category.assoc,send_ι,Category.assoc]

private theorem one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (baseIso f).hom ((ModuleCat.extendRestrictScalarsAdj f).unit.app (ModuleCat.of R R) (1 : R)) = (1 : S) := by
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  let _ := f.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid_tmul S (1 : R) (1 : S)).trans (one_smul _ _)

omit [CharZero K] in
theorem unit_insert : Extension.insert (baseIso (algebraMap ℤ K)) (1 : ℤ) = (1 : K) :=
  one _

variable (Q : TopPair.{0}) (s : Relative.points (singularPair Q) n)

theorem singular_generator :
    onChains K Q n (Relative.generator (singularPair Q) ℤ n s (1 : ℤ)) =
      Relative.generator (singularPair Q) K n s (1 : K) := by
  have he := Extension.natural (baseIso (algebraMap ℤ K)) (degree K Q n)
    (Relative.generator (singularPair Q) ℤ n s) (Relative.generator (singularPair Q) K n s)
    (send_generator K (singularPair Q) n s) (1 : ℤ)
  rw [unit_insert] at he
  exact he

variable {K} {L : Type} [Field L] [CharZero L]

theorem post_generator (r : K →+ L) (a : co K Q n) :
    onCo Q n r a (Relative.generator (singularPair Q) L n s (1 : L)) =
      r (a (Relative.generator (singularPair Q) K n s (1 : K))) := by
  rw [← singular_generator L,← singular_generator K]
  exact onCo_eval _ _ _ _ _

end SharpPeriods.RelativeBetti.Scalar
