module

public import PeriodHodgeFlags.Criterion

@[expose] public section

/-!
# Griffiths transversality in a horizontal frame
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open Hodge (Vec)
open HodgeWeights (Flag Realizes)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
  (W T : Flag P) (A B : Part D.M)

/-- Differentiate arbitrary local holomorphic sections in a horizontal
frame along a holomorphic probe. -/
def Transverse : Prop :=
  ∀ (L : AlgebraicBundle.Local D.F) (n : ℕ) (p : Vec n → Schemes.Point S) (z : Vec n),
    Probe p z → p z ∈ L.O → ∀ (v : Vec n → Vec L.r),AnalyticAt ℂ v z →
    (∀ᶠ y in 𝓝 z,Flat.evaluate D.identify L (p y) (v y) ∈ W (p y)) →
    ∀ u,Flat.evaluate D.identify L (p z) (fderiv ℂ v z u) ∈ T (p z)

variable (L : AlgebraicBundle.Local D.F) {n : ℕ} {p : Vec n → Schemes.Point S} {z : Vec n}
  (hp : Probe p z) (hL : p z ∈ L.O) {U : Op S} (hx : p z ∈ Op.locus U) (s : Op.sections U D.M)
include hp hL hx

theorem period : AnalyticAt ℂ (Flat.read L s ∘ p) z :=
  AnalyticAt.pi fun i => (L.flat (Pi.single i 1)).analytic _ _ hp hL _ hx _

theorem derivative {u : Vec n} {δ : Derivation ℂ (Op.ring U) (Op.ring U)} (hδ : Tangent U p z u δ) :
    fderiv ℂ (Flat.read L s ∘ p) z u = Flat.read L ((D.F.affine U).apply δ s) (p z) := by
  funext i
  have e := (L.flat (Pi.single i 1)).rule _ _ hp hL U hx _ _ hδ s
  have hd := fderiv_apply (period D L hp hL hx s).differentiableAt i
  exact (congrArg (fun a => a u) hd).symm.trans e

theorem lowered (ht : Transverse D W T) (hs : s ∈ (HodgeWeights.fibers D W).sections U.val)
    {u : Vec n} {δ : Derivation ℂ (Op.ring U) (Op.ring U)} (hδ : Tangent U p z u δ) :
    D.identify.sectionClass ((D.F.affine U).apply δ s) (p z) ∈ T (p z) := by
  have e := ht L _ p z hp hL _ (period D L hp hL hx s) (by
    filter_upwards [hp.continuous.eventually (L.opened.eventually_mem hL),
      hp.continuous.eventually ((Op.open_locus U).eventually_mem hx)] with y hy hu
    rw [comp_apply,Flat.reading _ _ hy]; exact hs _ hu) u
  rwa [derivative D L hp hL hx s hδ,Flat.reading _ _ hL] at e

end SharpPeriods.HodgeFlags
