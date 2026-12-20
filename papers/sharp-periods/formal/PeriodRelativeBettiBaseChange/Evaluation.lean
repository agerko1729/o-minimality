module

public import PeriodRelativeBettiBaseChange.Realization
public import PeriodRelativeBettiCoefficients.Fiber

@[expose] public section

/-!
# Evaluation of the original rational stalk on transported cycles in the original scheme fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace LongExact Schemes Opposite
open scoped Schemes Geometric AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

namespace Regular

theorem agrees {T : Space} [Smooth T.hom] (B : Position T) (h : Local.Stable B.space)
    (x : Point T) (v : stalk B x) :
    spec B x v = Coefficients.fiber (B.pair h) x v := by
  obtain ⟨U,hx,a,rfl⟩ := B.onto h x v
  exact (spec_germ B hx a).trans (B.value h hx a).symm

variable {S T : Space} [LocallyOfFiniteType S.hom] [Smooth T.hom] [CompactSpace T.left]
  {A : Node S} {u : T ⟶ S} {hg : Local.Stable (A.change u).space} {k : ℕ} {d : ℤ}
  (D : represented A u hg k d) (x : Point T)

abbrev rationalStalk := stalk (pos A k) (along u x)

def toDR : rationalStalk (A := A) (u := u) (k := k) x →ₗ[ℚ] HodgeComparison.Fibre D.M x :=
  (Coefficients.toDR D.image x).comp (atFiber (pos A k) u x).hom

def dual : betti A.p A.i (along u x) k ≃ₗ[ℂ] AlgebraicBundle.Dual D.M x :=
  (((Cycles.Transport.singular k).mapIso (BaseChange.comparison (pos A k) u x)).toLinearEquiv.symm).trans (D.dual x)

theorem rebased (v : (P A u hg k).cycles x) : dual D x (rebase A.p A.i k u x v) = D.dual x v := by
  erw [Canonical.rebase_eq A.p A.i u x k v]
  exact congrArg (D.dual x)
    (((Cycles.Transport.singular k).mapIso (BaseChange.comparison (pos A k) u x)).toLinearEquiv.symm_apply_apply v)

theorem computes (v : rationalStalk (A := A) (u := u) (k := k) x) :
    toDR D x v = D.image.identify.toDR x
      (RelativeBetti.pull k (BaseChange.comparison (pos A k) u x).hom
        (Scalar.includeQ _ _ (spec (pos A k) _ v))) := by
  let B := target (pos A k) u
  let y := atFiber (pos A k) u x v
  have he : Coefficients.fiber (P A u hg k) x y = (groups (pos A k) u x).hom (spec (pos A k) _ v) :=
    (agrees B hg x y).symm.trans (ConcreteCategory.congr_hom (commutes (pos A k) u x) v)
  exact congrArg (D.image.identify.toDR x)
    ((Coefficients.representative (P := P A u hg k) x y).symm.trans
      ((congrArg (Scalar.includeQ _ _) he).trans (Scalar.include_natural _ _ _ _)))

theorem evaluates (v : rationalStalk (A := A) (u := u) (k := k) x) (c : betti A.p A.i (along u x) k) :
    toDR D x v (dual D x c) = Scalar.includeQ _ _ (spec (pos A k) _ v) c := by
  obtain ⟨b,rfl⟩ := (rebase A.p A.i k u x).surjective c
  erw [computes,rebased D x b,Canonical.rebase_eq A.p A.i u x k b]
  exact D.image.identify.pair x _ _

variable {x} {y : Point T}

theorem paths (γ : Path x y) (b : betti A.p A.i (along u x) k) (c : betti A.p A.i (along u y) k) :
    Schemes.Travels A.p A.i k (γ.map (continuous_along u)) b c ↔
      dual D y c = AlgebraicBundle.parallel D.L.connection (.mk γ) (dual D x b) := by
  obtain ⟨v,rfl⟩ := (rebase A.p A.i k u x).surjective b
  obtain ⟨w,rfl⟩ := (rebase A.p A.i k u y).surjective c
  erw [rebased D x v,rebased D y w]
  exact (base_travels A.p A.i k u γ v w).symm.trans (D.paths γ v w)

end Regular

end SharpPeriods.RelativeBetti.BaseChange
