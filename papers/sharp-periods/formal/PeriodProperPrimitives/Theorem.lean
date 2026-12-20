module

public import PeriodProperPrimitives.Analytic

@[expose] public section

/-!
# Simultaneous primitives for any finite list of algebraic sections
-/

noncomputable section

namespace SharpPeriods.ProperPrimitives

open Set Function Filter CategoryTheory AlgebraicGeometry
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open PureCup PureDisk Cycles.Chains
open scoped Topology Classical AffineRings Schemes
set_option autoImplicit false
variable {X Y : Space} {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
  (D : Sheet ℂ R J) (a : affine R ⟶ X)
open AlgebraicBundle (Op)
open PureCharts (cm)
open DeligneCech (points)
open PureLocal (pull)
variable (f : Raw (points X) 1)
open RelativeBetti.DiscMonodromy (Germ)
open AlgebraicBundle (Probe FieldPoint)
open CurveTest.DiscGerm (O K)
open BoundaryCrossings (incl)
open scoped CurveTest CurveTest.DiscGerm
variable [Smooth X.hom] [Smooth Y.hom]


open Hodge (Vec)
variable {n : ℕ} (b : Fin n → (Y ⟶ X))
abbrev route (p : Fin n → Point X → ℂ) (x : Point Y) : Fin n → ℂ := fun j => p j (along (b j) x)
def locus (U : Fin n → Set (Point X)) : Set (Point Y) := {x | ∀ j,along (b j) x∈U j}

structure Patch where
  p : Fin n → Point X → ℂ
  U : Fin n → Set (Point X)
  pulls : ∀ j,Pulls f (p j) (U j)

namespace Patch
variable (B : Patch (n:=n) f)
def Interior (x : Point Y) := locus b B.U∈𝓝 x ∧
  ∀ {m : ℕ} (v : Hodge.Vec m → Point Y) (z : Hodge.Vec m),Probe v z → v z=x → AnalyticAt ℂ (route b B.p ∘ v) z
def Edge (V : Op Y) (A : Germ (Op.ring V)) (q : ℂ → Fin n → ℂ) :=
  AnalyticAt ℂ q 0 ∧ ∀ᶠ z in 𝓝[≠] 0,Op.point V (A.point z)∈locus b B.U ∧ route b B.p (Op.point V (A.point z))=q z
end Patch

omit [Smooth Y.hom] in
theorem interior (h : RelativePotential.Analytic f) (x : Point Y) :
    ∃ B : Patch (n:=n) f,Patch.Interior f b B x := by
  choose p t U u v using fun j => primitive f h (along (b j) x)
  refine ⟨⟨p,U,v⟩,eventually_all.mpr (fun j => (continuous_along (b j)).continuousAt.eventually (u j)),?_⟩
  exact fun z y w e => analyticAt_pi_iff.mpr fun j => t j _ _ (probes (b j) w) (congrArg (along (b j)) e)

theorem boundary [UniversallyClosed X.hom] (h : RelativePotential.Analytic f) (V : Op Y) (A : Germ (Op.ring V)) :
    ∃ (B : Patch (n:=n) f) (q : ℂ → Fin n → ℂ),Patch.Edge f b B V A q := by
  choose a w e using fun j => extension (b j) V A
  choose p t U u v using fun j => primitive f h (a j 0)
  refine ⟨⟨p,U,v⟩,fun z j => p j (a j z),analyticAt_pi_iff.mpr (fun j => At.curve (t j) (w j)),?_⟩
  have r : ∀ᶠ z in 𝓝 0,∀ j,a j z∈U j := eventually_all.mpr fun j =>
    (HodgeComparison.curve_continuous (w j)).eventually (u j)
  filter_upwards [eventually_all.mpr e,r.filter_mono nhdsWithin_le_nhds] with z hz k
  exact ⟨fun j => (hz j).symm ▸ k j,funext fun j => congrArg (p j) (hz j)⟩

def Claims : Prop := ∀ {X Y : Space} [Smooth X.hom] [Smooth Y.hom] [UniversallyClosed X.hom]
    (f : Raw (points X) 1) {n : ℕ} (b : Fin n → (Y ⟶ X)),RelativePotential.Analytic f →
    (∀ x,∃ B : Patch (n:=n) f,Patch.Interior f b B x) ∧
    (∀ V A,∃ (B : Patch (n:=n) f) (q : ℂ → Fin n → ℂ),Patch.Edge f b B V A q)

theorem verified : Claims := fun f _ b h => ⟨interior f b h,boundary f b h⟩

end SharpPeriods.ProperPrimitives
