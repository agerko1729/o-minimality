module

public import PeriodAnalyticComparison.Complex

@[expose] public section

/-!
# Invertibility on the full analytic de Rham complex
-/

namespace SharpPeriods.AnalyticComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison HodgeSheaf AnalyticDR

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
open Opposite TopologicalSpace
variable {S : Schemes.Space} {M N : S.left.Modules} {F : Connection M} {G : Connection N} {f : M ⟶ N}
variable (h : RationalMorphism.Flat G F f) {x : Points S}
variable (A : M ≅ N) (u : RationalMorphism.Flat G F A.hom) (v : RationalMorphism.Flat F G A.inv)
theorem dual_inv (x : Points S) (b : Dual M x) :
    Map.dual A.hom x (Map.dual A.inv x b) = b :=
  LinearMap.ext fun t => congrArg b (MixedComparison.stalk_inv A _ t)

theorem probe_inv (a : TangentProbe F x) : probe u (probe v a) = a := by
  rcases a with ⟨n,p,z,e,hp,O,hx,g,hg⟩
  have h : (fun y => Map.dual A.hom y (Map.dual A.inv y (g y))) = g := funext fun y => dual_inv A y _
  simp only [probe,h]

theorem push_inv (k : ℕ) (s : Forms F k) : push v k (push u k s) = s := by
  funext x a
  change s x (probe u (probe v a)) = s x a
  exact eq_of_heq (congr_arg_heq (s x) (probe_inv A u v a))

theorem forms_inv (k : ℕ) : formMap u k ≫ formMap v k = 𝟙 _ := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  exact ModuleCat.hom_ext (LinearMap.ext fun t => Subtype.ext (push_inv A u v k t.val))

variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
open scoped ZeroObject

theorem chain_inv : chain u ≫ chain v = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | ofNat k => exact forms_inv A u v k
  | negSucc k => exact (isZero_zero (Sheaves S)).eq_of_src _ _

def chainIso : complex F ≅ complex G where
  hom := chain u
  inv := chain v
  hom_inv_id := chain_inv A u v
  inv_hom_id := chain_inv A.symm v u

end
end SharpPeriods.AnalyticComparison
