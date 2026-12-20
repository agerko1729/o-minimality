module

public import PeriodSpecializationBundle.Theorem
public import PeriodSpecializationCategory.Image

@[expose] public section

/-!
# Smooth stratum connections in an algebraic specialization category
-/

namespace SharpPeriods.SpecializationCategory

open CategoryTheory Limits SpecializationModules SpecializationCycles SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Iterated restrictions to smooth strata of arbitrary dimension
-/

section Generated

/-- Restrictions of possibly singular objects. Both terms of
restriction by a smooth principal hypersurface are allowed. -/
inductive Stratum (D : Family) : {A : Type} → [CommRing A] → [Algebra ℂ A] → Differential A → Prop where
  | initial {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A} : Realized D P → Stratum D P
  | iso {A : Type} [CommRing A] [Algebra ℂ A] {P Q : Differential A} :
      Stratum D P → Isomorphism Q P → Stratum D Q
  | pull {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
      [Algebra.Smooth ℂ A] [Algebra.Smooth ℂ B] {P : Differential A} {Q : Differential B} {k : ℕ}
      (F : Frame ℂ A (Fin k)) (f : A →ₐ[ℂ] B) : Stratum D P → Pullback f P Q → Stratum D Q
  | supported {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] {P : Differential A}
      (g : A) (d : Derivation ℂ A A) (hd : d g = 1) {Q : Differential (Cut g)} :
      Stratum D P → Nonempty (TorOne P g Q) → Stratum D Q

variable {D : Family} (H : Operations D) {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A}
include H

theorem Stratum.realized (h : Stratum D P) : Realized D P := by
  induction h with
  | initial h => exact h
  | iso _ e ih => exact ih.transfer e
  | pull F f _ h ih => exact ih.pullback H F h
  | supported _ d hd _ h ih => exact ih.tor H d hd h

theorem Stratum.test [Algebra.Smooth ℂ A] (h : Stratum D P) {k n r : ℕ}
    (F : Frame ℂ A (Fin k)) {S : Forms A n r} (M : Model P S) : CurveTest.Test S.u S.Y :=
  SpecializationBoundary.test H.boundary ((h.realized H).admitted H M) F M

end Generated

/-!
## Geometric period branches on strata carrying the realized connections
-/

section Scheme

open scoped AlgebraicGeometry Schemes
open AlgebraicGeometry AlgebraicBundle SpecializationBundle

variable {D : Family} (H : Operations D) {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

def Supported (D : Family) (F : Connection M) := Locally F (Stratum D)

theorem supported (hp : Locally F (Realized D)) : Supported D F := by
  intro x
  obtain ⟨U,hx,h⟩ := hp x
  exact ⟨U,hx,Stratum.initial h⟩

include H in
theorem Supported.covered (h : Supported D F) : Covered F := by
  intro x
  obtain ⟨U,hx,p⟩ := h x
  let M := model U.coordinates (moduleAt F U.U) U.frame
  exact ⟨U,hx,Member D,H.boundary,(p.realized H).admitted H M⟩

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

include H in
theorem Supported.rational (h : Supported D F) : AlgebraicBundle.Rational F :=
  (h.covered H).rational

open SharpLN.LN Volumes Converse Boxes

variable {k v m : ℕ} {U : Locus.Domain X k} {ω : Locus.Reading M k v}
  {E : Set (RealSpace ((k+m)+(v+v)))} {V : RealSpace k → RealSpace m → Prop}
  {f : RealSpace k → Space v}

include H in
theorem Supported.assemble (h : Supported D F) (hs : Locus.Charted U ω) (he : Def Leaves E)
    (hp : Locus.Period U ω F E V) : Def Leaves (Continuation.outputs (Locus.domain U) V) :=
  (h.covered H).assemble hs he hp

include H in
theorem Supported.graph (h : Supported D F) (hs : Locus.Charted U ω) (hp : Locus.Single U ω F f) :
    Def Leaves (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) :=
  (h.covered H).graph hs hp

end Scheme

/-!
## Smooth stratum connections in an algebraic specialization category
-/

section Theorem

open scoped AlgebraicGeometry Schemes
open AlgebraicGeometry AlgebraicBundle SharpLN.LN Volumes Converse Boxes

structure Claims : Prop where
  restriction : ∀ (D : Family), Operations D →
    ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
      [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] (k : ℕ) (P : Differential A),
        Member D P → Frame ℂ A (Fin k) → ∀ f : A →ₐ[ℂ] B, ∃ Q, Member D Q ∧ Pullback f P Q
  rational : ∀ (D : Family), Operations D → ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M),
      Supported D F → AlgebraicBundle.Rational F ∧ RegularSingular F
  continuation : ∀ (D : Family), Operations D → ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
    (k v m : ℕ) (U : Locus.Domain X k) (ω : Locus.Reading M k v)
    (E : Set (RealSpace ((k+m)+(v+v)))) (V : RealSpace k → RealSpace m → Prop),
      Supported D F → Locus.Charted U ω → Def Leaves E → Locus.Period U ω F E V →
      Def Leaves (Continuation.outputs (Locus.domain U) V)

theorem verified : Claims where
  restriction _ h _ _ _ _ _ _ _ _ _ _ hp F f := h.pullback hp F f
  rational _ h _ _ _ _ _ _ hp := ⟨hp.rational h,(hp.rational h).singular⟩
  continuation _ h _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs he ht := hp.assemble h hs he ht

end Theorem

end
end SharpPeriods.SpecializationCategory
