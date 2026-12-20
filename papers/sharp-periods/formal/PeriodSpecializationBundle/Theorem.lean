module

public import PeriodAlgebraicBundle.Loci
public import PeriodAlgebraicBundle.Traits
public import PeriodSpecializationBundle.Charts

@[expose] public section

/-!
# From specialization of a scheme connection to its horizontal periods
-/

namespace SharpPeriods.SpecializationBundle

open AlgebraicGeometry AlgebraicBundle SpecializationModules SpecializationBoundary

set_option autoImplicit false

noncomputable section

/-!
## Rational exponents of the intrinsic Euler action on the scheme
-/

section Rational

open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] {F : Connection M}
  {C : SpecializationModules.Class}

theorem Covered.rational (h : Covered F) : AlgebraicBundle.Rational F := by
  intro R L _ _ _ _ _ _ _ _ _ T p
  obtain ⟨U,hx,A,hb,hm⟩ := h p.center
  exact (AlgebraicBundle.Valuation.rational_iff _ (p.euler_map F T U hx)).mpr
    (finite_chart F hb U hm R L T (p.onRing U.U hx))

theorem Covered.frames (h : Covered F) : DefinableFrames F := h.rational.frames

theorem Locally.rational (hp : Locally F C) (h : Operations C) (hb : Boundary C) : AlgebraicBundle.Rational F :=
  (hp.covered h hb).rational

theorem Locally.singular (hp : Locally F C) (h : Operations C) (hb : Boundary C) : RegularSingular F :=
  (hp.rational h hb).singular

end Rational

/-!
## Definability of horizontal period relations and graphs
-/

section Period

open scoped AlgebraicGeometry Schemes
open SharpLN.LN Volumes Converse Boxes

variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] {F : Connection M} (h : Covered F)
  {k v m : ℕ} {U : Locus.Domain X k} {ω : Locus.Reading M k v}
  {E : Set (RealSpace ((k+m)+(v+v)))} {V : RealSpace k → RealSpace m → Prop}
  {f : RealSpace k → Space v}

include h in
theorem Covered.assemble (hs : Locus.Charted U ω) (he : Def Leaves E) (hp : Locus.Period U ω F E V) :
    Def Leaves (Continuation.outputs (Locus.domain U) V) :=
  Locus.assemble h.frames hs he hp

include h in
theorem Covered.graph (hs : Locus.Charted U ω) (hp : Locus.Single U ω F f) :
    Def Leaves (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) :=
  Locus.graph h.frames hs hp

end Period

/-!
## From specialization of a scheme connection to its horizontal periods
-/

section Thm

open scoped AlgebraicGeometry Schemes
open SharpLN.LN Volumes Converse Boxes

structure Claims : Prop where
  singular : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (F : Connection M) (C : SpecializationModules.Class),
      Operations C → Boundary C → Locally F C → AlgebraicBundle.Rational F ∧ RegularSingular F
  continuation : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (F : Connection M) (k v m : ℕ) (U : Locus.Domain X k) (ω : Locus.Reading M k v)
    (E : Set (RealSpace ((k+m)+(v+v)))) (V : RealSpace k → RealSpace m → Prop),
      Covered F → Locus.Charted U ω → Def Leaves E → Locus.Period U ω F E V →
      Def Leaves (Continuation.outputs (Locus.domain U) V)

theorem verified : Claims where
  singular _ _ _ _ _ _ _ h hb hp := ⟨hp.rational h hb,hp.singular h hb⟩
  continuation _ _ _ _ _ _ _ _ _ _ _ _ _ h hs he hp := h.assemble hs he hp

end Thm

end
end SharpPeriods.SpecializationBundle
