module

public import PeriodSaitoPresentations.Linear

@[expose] public section

/-!
# Boundary comparison of intrinsic systems without flatness of the test arrows
-/

noncomputable section

namespace SharpPeriods.SaitoPresentations

open Set Function AlgebraicGeometry GeometricPeriods DeligneGeometry
open MixedSubobjects (ofMixed)
open DeligneStrata (Structure Variation)
open DeligneSystems (Realized Admissible Identifies index)
open DeligneSubquotient (Has Both)
open DeligneDescentFlags (Maps)
open BoundaryProjection (Map)
open DeligneInjection (Into)
open SaitoExact (RationalMap pull push)
open scoped Schemes Classical
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S}
  {M : Structure P} {N : Structure Q} {B : Structure R} {d l t m : ℕ}


open SaitoDetection (Rank Implies Pointwise)
variable (M : Structure P) (N : Structure Q)

def Tests (b : Bool) := ∀x,∃ f : MixedComparison.V P x →ₗ[ℂ] MixedComparison.V Q x,
  (M x).Maps (N x) f ∧ Rank b f

theorem adapts {U : MixedFlags.System P l (index d)} {Y : MixedFlags.System Q m (index t)}
    (u : Identifies M d l U) (y : Identifies N t m Y) {b : Bool} (h : Tests M N b) : Pointwise U Y b := by
  intro x
  obtain ⟨f,s,w⟩ := h x
  refine ⟨f,⟨s.rational,fun k => ?_,fun p => ?_⟩,w⟩
  · rw [DeligneSubquotient.original U u,DeligneSubquotient.original Y y];exact s.weight k
  rw [u.2.1,y.2.1];exact s.hodge p

theorem into (r : Realized M d l) (v : Admissible N t m) (h : Tests M N true) : Admissible M d l := by
  obtain ⟨U,u,a⟩ := r
  obtain ⟨Y,y,b⟩ := v
  let E := PerversePeriods.canonical Q 0
  exact ⟨U,u,fun k D => ⟨a k D,(SaitoDetection.verified U Y (a k D) (b 0 E).1).sub
    (adapts M N u y h) (b 0 E).2⟩⟩

theorem onto (r : Admissible M d l) (v : Realized N t m) (h : Tests M N false) : Admissible N t m := by
  obtain ⟨U,u,a⟩ := r
  obtain ⟨Y,y,b⟩ := v
  let D := PerversePeriods.canonical P 0
  exact ⟨Y,y,fun k E => ⟨b k E,(SaitoDetection.verified U Y (a 0 D).1 (b k E)).quotient
    (adapts M N u y h) (a 0 D).2⟩⟩


end SharpPeriods.SaitoPresentations
