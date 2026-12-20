module

public import PeriodAlgebraicBundle.Criterion
public import PeriodAlgebraicBundle.Geometric
public import PeriodAlgebraicBundle.Operators
public import PeriodAlgebraicBundle.Loci

@[expose] public section

/-! # Sharp period languages on smooth algebraic strata -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open AlgebraicGeometry SharpLN SharpLN.LN SharpLN.Filtration Boxes Converse
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

/-- The rational-exponent curve criterion and generic geometric origin
are independent sufficient hypotheses. -/
def Admissible (F : Connection M) : Prop := Rational F ∨ Origin F

theorem Admissible.frames {F : Connection M} (h : Admissible F) : DefinableFrames F :=
  h.elim (Rational.frames F) (Origin.frames F)

theorem RegularSingular.admissible {F : Connection M} (h : RegularSingular F) (hq : Quasi F) : Admissible F :=
  .inl (RegularSingular.rational F h hq)

variable {k v m : ℕ}

/-- Membership in the output relation is invariant under transport.
The actual branch on the testing space can be multivalued. -/
inductive Stratum (V : RealSpace k → RealSpace m → Prop) : Set (RealSpace k) → Prop where
  | scheme {X : Schemes.Space} {M : X.left.Modules}
      [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
      {F : Connection M} {v : ℕ} {U : Locus.Domain X k} {ω : Locus.Reading M k v}
      {E : Set (RealSpace ((k+m)+(v+v)))} :
      Admissible F → Locus.Charted U ω → Def Leaves E → Locus.Period U ω F E V → Stratum V (Locus.domain U)
  | union {d : ℕ} {U : Fin d → Set (RealSpace k)} : (∀ i, Stratum V (U i)) → Stratum V (⋃ i, U i)

theorem Stratum.scalar {F : Connection M} {U : Locus.Domain X k} {ω : Locus.Reading M k v}
    {f : RealSpace k → Space v} (h : Admissible F) (hu : Locus.Charted U ω) (hf : Locus.Single U ω F f) :
    Stratum (fun t y => y = Grid.split (f t)) (Locus.domain U) :=
  .scheme h hu (Def.signs Leaves (Bundle.output_test k v).choose_spec) hf.period

theorem Stratum.definable {U : Set (RealSpace k)} {V : RealSpace k → RealSpace m → Prop}
    (h : Stratum V U) : Def Leaves (Continuation.outputs U V) := by
  induction h with
  | scheme a u e h => exact Locus.assemble a.frames u e h
  | union _ ih => exact General.outputs_union rfl ih

inductive Generator : (n : ℕ) → Set (RealSpace n) → Prop where
  | strata {k m : ℕ} {U : Set (RealSpace k)} {V : RealSpace k → RealSpace m → Prop} :
      Stratum V U → Generator (k+m) (Continuation.outputs U V)

def Branches : Assignment := fun n Y B D => B = n ∧ D = 1 ∧ Generator n Y

theorem branches : Included Branches Leaves := by
  refine of_atoms fun n Y B D h => ?_
  cases h.2.2 with | strata w => exact w.definable

def Generators (K : ℕ → ℕ) : Assignment := Templates.Together (General.Generators K) Branches

theorem scope (K : ℕ → ℕ) : Common.Scope (Generators K) :=
  (General.scope K).together ((Common.in_box_iff _).mpr branches)

theorem intermediate (K : ℕ → ℕ) (L : Assignment)
    (hlo : Included (Realized.Projective K) L) (hhi : Included L (Generators K)) : Realized.Conclusion L :=
  Realized.conclusion ((Realized.scope_projective K).between (scope K) hlo hhi)

/-- The geometric and analytic assertions for one vector bundle.
They refer to the given sheaf on the scheme. -/
structure Conclusions (F : Connection M) : Prop where
  coordinates : ∀ (O : X.left.Opens) x, x ∈ O → ∃ C : Chart M, x ∈ C.U.val ∧ C.U.val ≤ O
  etale : ∀ C : Chart M, C.params.toRingHom.Etale
  generic : ∀ (C : Chart M) (s : C.Pieces), (C.origin s).Generic
  transport : IsCoveringMap (Total.base (F := F))
  derivative : ∀ (L : Type) [Field L] [Algebra ℂ L] (p : FieldPoint X L) (δ : Derivation ℂ L L),
    ∃! D, p.Leibniz δ D ∧ p.Computes F δ D
  curves : RegularSingular F ↔ ∀ C : Chart M, CurveTest.Stable C.t (C.matrix F)
  rational : Rational F ↔ ∀ C : Chart M, CurveTest.Test C.t (C.matrix F)
  deck : ∀ (C : Chart M) (c : ℝ) (A : CurveTest.Arc C.ring c) (Y : Disc.LogSolution (A.matrix C.t (C.matrix F)) c),
    Nonempty (DiscTransport F Y.M)
  criterion : RegularSingular F → Quasi F → Rational F
  frames : Admissible F → DefinableFrames F
  graph : ∀ (k v : ℕ) (U : Locus.Domain X k) (ω : Locus.Reading M k v) (f : RealSpace k → Space v),
    Admissible F → Locus.Charted U ω → Locus.Single U ω F f → Def Leaves (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f))

theorem conclusions (F : Connection M) : Conclusions F where
  coordinates := shrink M
  etale C := C.etale
  generic C := C.function_field
  transport := covering F
  derivative _ _ _ p δ := p.exists_derivative F δ
  curves := singular_iff F
  rational := rational_iff F
  deck C _ A Y := ⟨Arc.transport C F A Y⟩
  criterion := RegularSingular.rational F
  frames h := h.frames
  graph _ _ _ _ _ h hu hf := Locus.graph h.frames hu hf

structure Claims : Prop where
  bundle : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M), Conclusions F
  operators : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (D : DModule M), Conclusions D.connection
  strata : ∀ k m (U : Set (RealSpace k)) (V : RealSpace k → RealSpace m → Prop),
    Stratum V U → Def Leaves (Continuation.outputs U V)
  sharp : ∀ K, Realized.Conclusion (Generators K)
  intermediate : ∀ K L, Included (Realized.Projective K) L → Included L (Generators K) → Realized.Conclusion L

theorem verified : Claims where
  bundle _ _ _ _ _ F := conclusions F
  operators _ _ _ _ _ D := conclusions D.connection
  strata _ _ _ _ h := h.definable
  sharp K := Realized.conclusion (scope K)
  intermediate := intermediate

end SharpPeriods.AlgebraicBundle
