module

public import PeriodLogarithmicFlags.Generic
public import PeriodLogarithmicFlags.Freeness

@[expose] public section

/-!
# Admissibility of the double grades of a logarithmic variation
-/

noncomputable section

namespace SharpPeriods.LogarithmicFlags

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
open LogarithmicRows
open MarkedLattice (band)
open CurveTest.DiscGerm (K O)
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ}


open RelativeBetti.DiscMonodromy (Germ)
variable {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
variable (A : Frame P m n) (T : MixedFlags.System P l k)

structure Adapted : Prop where
  hodge : ∀ p,∃ s,T.G p=A.sub s
  weight : ∀ i,∃ s,T.W i=A.sub s

namespace Adapted
variable {A T} (h : Adapted A T) (D : PerversePeriods.Realization P d) (C : Chart D.image.M)
include h

theorem filtered (p : ℤ) : HodgeFlags.Step D.image (T.G p) := by
  obtain ⟨s,hs⟩ := h.hodge p
  rw [hs]
  exact A.part _ (IntegralTraits.rational _ D.arithmetic) s

theorem covered (u : MixedFlags.Accepted T D) (g : Germ C.ring) : BoundaryMixed.covered T D C g.germ := by
  let e := A.slots D.image C (g.point 0)
  obtain ⟨V⟩ := A.lattice D.image C e g (BoundaryMixed.rational D C)
  let X := BoundaryLattice.right V.X⁻¹ (Matrix.isUnit_nonsing_inv_iff.mpr V.invertible)
  have adapt (s : Set (Fin m ⊕ Fin n)) :
      BoundaryFlag.act X (BoundaryMixed.generic D.image C g.germ (A.sub s))=band K (e ⁻¹' s) := by
    rw [generic A _ C e s (IntegralTraits.rational _ D.arithmetic) g V]
    exact undo V.X V.invertible _
  choose f hf using h.hodge
  choose w hw using h.weight
  let F := BoundaryMixed.flagF T D C g.germ
  let W := BoundaryMixed.flagW T D C g.germ
  have he : BoundaryFlag.act X ∘ F=band K ∘ (fun p => e ⁻¹' f p) := by
    funext p
    change BoundaryFlag.act X (BoundaryMixed.generic _ _ _ (T.G p))=_
    rw [hf]
    exact adapt _
  have hw' : BoundaryFlag.act X ∘ W=band K ∘ (fun i => e ⁻¹' w i) := by
    funext i
    change BoundaryFlag.act X (BoundaryMixed.generic _ _ _ (T.W i))=_
    rw [hw]
    exact adapt _
  have a : BoundaryFlag.Flags F W := BoundaryMixed.all_flags T D C u g.germ
  apply (BoundaryPull.already a V.normal).mpr
  apply (BoundaryPull.strict_iff (Matrix.isUnit_nonsing_inv_iff.mpr V.invertible) a).mpr
  change BoundaryFlag.C1 O (BoundaryFlag.act X ∘ F) (BoundaryFlag.act X ∘ W)
  rw [he,hw']
  exact free _ _ (hw' ▸ (BoundaryPull.flags X a).2.1)

theorem arcs (u : MixedFlags.Accepted T D) : BoundaryMixed.MeromorphicTest T D :=
  fun _ _ _ J g _ => h.covered D J u g
end Adapted


end SharpPeriods.LogarithmicFlags
