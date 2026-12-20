module

public import PeriodPureTrace.Invariant

@[expose] public section

/-! # A trace formula on actual Kähler forms -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureTrace
open Matrix
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable (d:Derivation ℂ R R)

variable {S B:Type} [CommRing S] [CommRing B] [Algebra ℂ S] [Algebra ℂ B] [Algebra S B]
    [IsScalarTower ℂ S B] (c:Module.Basis J S B) (f:R→ₐ[ℂ]S) (t:A→ₐ[ℂ]B)
    (g:Derivation ℂ S S) (v:S) (eq:∀r,g (f r)=v*f (d r))

structure Transport where
  M : (Matrix J J S)ˣ
  inter : ∀x,rho c (t x)*(M:Matrix J J S)=(M:Matrix J J S)*f.mapMatrix (rho b x)

variable (U:Transport b c f t)

include U eq in
theorem differentiates (x y:A):res c g (δ B (t x)) (t y)=v*f (res b d (δ A x) y):=by
  rw [formula,formula,invariant g U.M _ _ _ _ (U.inter x) (U.inter y) (commute c _ _),change d f g v eq]

abbrev forms:DeRham.Omega ℂ A 1→ₗ[A] D R A:=(res b d).comp (PureCurve.differentials ℂ A).toLinearMap

theorem symbol (x:DeRham.Word A 1):forms b d (DeRham.symbol ℂ x)=res b d (δ A (x 0)):=by
  exact congrArg (res b d) (PureCurve.linear _ _ x)

include U eq in
theorem natural (x:DeRham.Omega ℂ A 1) (y:A):
    forms c g (DeRham.pull t 1 x) (t y)=v*f (forms b d x y):=by
  obtain ⟨w,rfl⟩:=DeRham.symbol_surj ℂ x
  rw [DeRham.project_sum,map_sum,map_sum,map_sum,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [DeRham.pull_smul,DeRham.pull_symbol,map_smul,map_smul,symbol,symbol,act,act,Function.comp_apply,←map_mul]
  exact differentiates b d c f t g v eq U _ _

end SharpPeriods.PureTrace
