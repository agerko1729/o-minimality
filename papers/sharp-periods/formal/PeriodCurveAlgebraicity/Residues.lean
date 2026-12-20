module

public import PeriodCurveAlgebraicity.Line

@[expose] public section

/-!
# A specialization of the parameter collapses the residue to constants
-/

noncomputable section

namespace SharpPeriods.CurveAlgebraicity

open Set Function Filter
open SharpLN.LN AlgebraicBundleSheet Cycles Cycles.Chains Volumes Boxes Charts
open scoped BigOperators Classical Topology
set_option autoImplicit false

variable {X B : Type} [CommRing B] [Algebra ℂ B] [IsDomain B]
  (f : (X → ℂ) →ₐ[ℂ] B)

theorem constant {t:B} (h:IsAlgebraic ℂ t) : ∃c,algebraMap ℂ B c=t := by
  let K := Subalgebra.algebraicClosure ℂ B
  have : Algebra.IsIntegral ℂ K := by infer_instance
  obtain ⟨c,a⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=ℂ) (K:=K)).2 ⟨t,h⟩
  exact ⟨c,congrArg Subtype.val a⟩

theorem special (t : X → ℂ) (u:Injective t) (a:IsAlgebraic ℂ (f t)) (g:X → ℂ) :
    ∃d,algebraMap ℂ B d=f g := by
  obtain ⟨c,h⟩ := constant a
  obtain ⟨d,m⟩ : ∃d,∀x,t x=c → g x=d := by
    by_cases e:c∈range t
    · obtain ⟨y,rfl⟩ := e
      exact ⟨g y,fun x q => congrArg g (u q)⟩
    exact ⟨0,fun x q => (e ⟨x,q⟩).elim⟩
  let F := algebraMap ℂ (X → ℂ)
  have p : g-F d=(fun x => (g x-d)/(t x-c))*(t-F c) := by
    funext x
    change g x-d=(g x-d)/(t x-c)*(t x-c)
    by_cases e:t x=c
    · simp [m x e]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr e)).symm
  apply Exists.intro d
  have b := congrArg f p
  simp only [map_sub,map_mul,F,AlgHom.commutes,h,sub_self,mul_zero,sub_eq_zero] at b
  exact b.symm

theorem confined (t y:X → ℝ) (u:Injective t)
    (s:∃p:RPoly 2,p≠0 ∧ ∀x,MvPolynomial.eval ![t x,y x] p=0) :
    f (lift y)∈values (f (lift t)) := by
  by_cases e:IsAlgebraic ℂ (f (lift t))
  · obtain ⟨_,v⟩ := special f (lift t) (Complex.ofReal_injective.comp u) e (lift y)
    rw [←v];exact Subalgebra.algebraMap_mem _ _
  exact over_line _ _ e (dependent f t y s)


end SharpPeriods.CurveAlgebraicity
