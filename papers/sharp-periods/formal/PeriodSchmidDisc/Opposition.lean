module

public import PeriodSchmidDisc.Pure

@[expose] public section

/-!
# Opposition on the monodromy grades of each original weight layer
-/

noncomputable section

namespace SharpPeriods.SchmidDisc

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open SchmidGeometric (Frame bar low high)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)


open SchmidCoordinates (grade)
open SchmidScale (Pair)
variable (i : Fin l)
abbrev layer := grade (low T D C G Y Q i) (high T D C G Y Q i)

include h a ha
theorem pair {M : ℤ → Submodule ℂ (Vec C.r)} (m : BoundaryTransport.R D C G Y T Q M)
    (n : BoundaryMixed.NoJump T D C G.toGerm Q) (j p : ℤ) :
    SchmidScale.Pair (layer T D C G Y Q i (F T D C G Y Q p)) (layer T D C G Y Q i (Gbar T D C G Y Q z (j+1-p)))
      (layer T D C G Y Q i (M (j-1))) (layer T D C G Y Q i (M j)) := by
  have u : Monotone (W D C G Y T Q) := (BoundaryConnection.graded T D h C G.toGerm Q).2.1
  obtain ⟨r,B,d,g,x⟩ := SchmidCoordinates.verified.frame u m i
  have v := SchmidPure.opposition (SchmidGeometric.deck T D h C G Y Q i B)
    (x.smul turn Exponential.turn_ne_zero) (SchmidGeometric.nil T D h C G Y Q i B)
    (flags T D h C G Y Q a ha i B n) (j-k i.val) (p-T.a i)
  have y (s : ℤ) : B.layer (M s)=SchmidScale.weight d (s-k i.val) := by
    simpa using g (s-k i.val)
  rw [first,second,show T.a i+(p-T.a i)=p by omega,
    show k i.val+1-(T.a i+(p-T.a i-(j-k i.val)))=j+1-p by omega,
    show j-k i.val-1=j-1-k i.val by omega,← y,← y] at v
  exact B.lift_pair v

omit h a ha
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (f : V ≃ₗ[ℂ] E)

theorem transport {X Y A B : Submodule ℂ V} (h : SchmidScale.Pair X Y A B) :
    SchmidScale.Pair (X.map f.toLinearMap) (Y.map f.toLinearMap) (A.map f.toLinearMap) (B.map f.toLinearMap) := by
  constructor
  · simp only [← Submodule.map_inf _ f.injective,← Submodule.map_sup]
    exact Submodule.map_mono h.spans
  intro x hx y hy s
  simp only [← Submodule.map_inf _ f.injective,Submodule.mem_map_equiv,map_add] at hx hy s ⊢
  exact h.disjoint _ hx _ hy s

theorem mapped (L U X : Submodule ℂ V) :
    (grade L U X).map f.toLinearMap=grade (L.map f.toLinearMap) (U.map f.toLinearMap) (X.map f.toLinearMap) := by
  rw [grade,grade,Submodule.map_sup,Submodule.map_inf _ f.injective]

theorem opposed (X : Deligne.Flags V) (M : ℤ → Submodule ℂ V) (j : ℤ)
    (p : ∀ a,SchmidScale.Pair (X.flag false a) (X.flag true (j+1-a)) (M (j-1)) (M j)) :
    Opposed X M j := by
  have t (s : Bool) (a : ℤ) : SchmidScale.Pair (X.flag s a) (X.flag (!s) (j+1-a)) (M (j-1)) (M j) := by
    cases s
    · exact p a
    simpa using (p (j+1-a)).flip
  exact ⟨fun s a => (t s a).spans,fun s a => (t s a).disjoint⟩


end SharpPeriods.SchmidDisc
