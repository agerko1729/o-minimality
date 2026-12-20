module

public import PeriodArithmeticPullback.Solutions

@[expose] public section

/-!
# Comparisons arising from a map of cohomology germs
-/

namespace SharpPeriods.ArithmeticPullback

open Set Function Filter AlgebraicBundle AffineArithmetic

set_option autoImplicit false

noncomputable section

/-!
## Betti identification over a pair of base maps
-/

section pbCompare1

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
  {F : Connection M} {G : Connection N}
variable {Z : Type} [TopologicalSpace Z]
  {p : Z → Schemes.Point X} {q : Z → Schemes.Point Y}

structure Identifies (F : Connection M) (G : Connection N)
    (p : Z → Schemes.Point X) (q : Z → Schemes.Point Y) where
  equiv : ∀ z, Dual M (p z) ≃ₗ[ℂ] Dual N (q z)
  carry : ∀ (γ : unitInterval → Z), Continuous γ → ∀ w, Along F (p ∘ γ) w →
    Along G (q ∘ γ) (fun t => equiv (γ t) (w t))

def Identifies.comp {B : Type} [TopologicalSpace B] (e : Identifies F G p q)
    (f : B → Z) (h : Continuous f) : Identifies F G (p ∘ f) (q ∘ f) :=
  ⟨fun z => e.equiv (f z),fun γ hh w hw => e.carry (f ∘ γ) (h.comp hh) w hw⟩

variable [Smooth X.hom] [Smooth Y.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
variable {S : Schemes.Space} {A B : S.left.Modules} [Smooth S.hom]
    [SheafOfModules.IsLocallyFree A] [SheafOfModules.IsFiniteType A]
    [SheafOfModules.IsLocallyFree B] [SheafOfModules.IsFiniteType B]
    {W : Connection A} {V : Connection B}
    {p : Schemes.Point S → Schemes.Point X} {q : Schemes.Point S → Schemes.Point Y}
    (a : Pull F W p) (b : Pull G V q)

def compare (e : Identifies F G p q) : RationalTransport.Iso W V :=
  RationalTransport.Iso.ofParallel (fun x => ((a.equiv x).symm.trans (e.equiv x)).trans (b.equiv x)) (by
    intro x y c v
    obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    obtain ⟨w,hw,h₀,h₁⟩ := path W γ v
    let z := fun t => (a.equiv (γ t)).symm (w t)
    have hz : Along F (p ∘ γ) z := a.backward z γ.continuous (by
      simpa only [z,LinearEquiv.apply_symm_apply] using hw)
    let h : RationalTransport.Family A B := fun y => (((a.equiv y).symm.trans (e.equiv y)).trans (b.equiv y)).toLinearMap
    have hu : Along V γ (fun t => h (γ t) (w t)) := b.forward _ (e.carry γ γ.continuous z hz)
    exact eq_of_heq ((RationalTransport.same h γ.target h₁).symm.trans
      (along_monodromy V γ _ hu (RationalTransport.same h γ.source h₀))))

end pbCompare1

/-!
## Comparisons arising from a map of cohomology germs
-/

section pbCompare2

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
  {F : Connection M} {G : Connection N}
variable {Z : Type} [TopologicalSpace Z]
  {p : Z → Schemes.Point X} {q : Z → Schemes.Point Y}
open HodgeComparison
variable {V : Schemes.Point X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {W : Schemes.Point Y → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  {A : Hodge.Germs V} {B : Hodge.Germs W}

structure GermIso (A : Hodge.Germs V) (B : Hodge.Germs W)
    (p : Z → Schemes.Point X) (q : Z → Schemes.Point Y) where
  equiv : ∀ z, W (q z) ≃ₗ[ℂ] V (p z)
  local' : ∀ z s, s ∈ B (q z) → ∃ t ∈ A (p z), ∀ᶠ y in 𝓝 z, equiv y (s (q y)) = t (p y)

variable [Smooth X.hom] [Smooth Y.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
def GermIso.compare (e : GermIso A B p q) (a : Comparison A F) (b : Comparison B G)
    (hp : Continuous p) (hq : Continuous q) : Identifies F G p q where
  equiv y := (((a.cycles (p y)).symm.trans (e.equiv y).dualMap).trans (b.cycles (q y)))
  carry γ hγ w hw := by
    let u := fun t => (a.cycles (p (γ t))).symm (w t)
    have hu : Carries A (p ∘ γ) u := (a.along_iff (hp.comp hγ)).mp (by
      simpa only [u,comp_apply,LinearEquiv.apply_symm_apply] using hw)
    let v := fun t => (e.equiv (γ t)).dualMap (u t)
    change Along G (q ∘ γ) (fun t => b.cycles _ (v t))
    apply (b.along_iff (hq.comp hγ)).mpr
    intro t s hs
    obtain ⟨d,hd,he⟩ := e.local' (γ t) s hs
    filter_upwards [hγ.continuousAt.eventually he,hu t d hd] with y hy hy'
    exact (congrArg (u y) hy).trans (hy'.trans (congrArg (u t) he.self_of_nhds.symm))

end pbCompare2

end
end SharpPeriods.ArithmeticPullback
