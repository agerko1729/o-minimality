module

public import PeriodProjectivePair.Family
public import PeriodProjectivePair.Scheme
public import PeriodCoframe.Theorem

@[expose] public section

/-!
# The connecting morphism on ordinary differential forms for projective diagrams
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Pair

open scoped BigOperators

open MvPolynomial Koszul Descent SharpPeriods.Lattice AlgebraicChart Horizontal.Principal

open scoped Classical
abbrev termsAdd (K : Type) [Field K] {J : Type} (V : J → Type)
    [∀ j, CommRing (V j)] [∀ j, Algebra K (V j)] : AddCommGroup (Coframe.Terms K V) := inferInstance

attribute [local instance] termsAdd Coframe.termsModule

namespace Common

variable {ι : Type} [LinearOrder ι] [Fintype ι] {s : ℕ} {R : Fin s → Type}
  [∀ j, CommRing (R j)] {p : ∀ j, ι → R j}

section Diagrams

variable {K : Type} [Field K] [∀ j, Algebra K (R j)]
  (Z : ∀ j, ℕ → Submodule K (R j)) [∀ j, GradedRing (Z j)]
  (u : ∀ j i, p j i ∈ Z j 1) (g : ∀ j, Function.Surjective (aeval (p j) : MvPolynomial ι K →ₐ[K] R j))
  [∀ j, AlgebraicGeometry.Smooth (structureMap (Z j))]

/-- One family of polynomials for all components, constructed from the
smooth structure morphisms and the original degree-one coordinates. -/
def ofSchemes : Common K p :=
  (common_exists p (fun j => from_scheme (Z j) (p j) (u j) (g j))).some

variable (C : Common K p) (A : Cartan.Index (Fin s)) (hr : Filtered.Reflexive A) (ho : Filtered.Later A)
  (f : ∀ {i j}, A.below i j → Map K (p i) (p j))

theorem ordinary : Coframe.Ordinary (C.embedded A hr ho f).components.family :=
  fun j => (C.smooth j).choose_spec

variable (k : Type) [Field k] [Algebra k K]

local instance (priority := 20) constants (j : Filtered.Product (Fin s) (Face C.Size)) : Algebra k (C.Rings j) :=
  ((algebraMap K (C.Rings j)).comp (algebraMap k K)).toAlgebra

local instance tower (j : Filtered.Product (Fin s) (Face C.Size)) : IsScalarTower k K (C.Rings j) :=
  IsScalarTower.of_algebraMap_eq' rfl

variable {k} [CharZero k] [CharZero K] {n : ℕ} (Q : Coframe.Coordinates k K (Fin n))

/-- In ordinary Kähler forms the connection is the canonical connecting
operator. Its differential module is of mixed geometric origin. -/
theorem intrinsic :
    Coframe.Connecting (K := k) ((C.ordinary A hr ho f).complex Q) Q.x ((C.ordinary A hr ho f).connection Q) ∧
      Mixed.Origin ((C.ordinary A hr ho f).connection Q) :=
  ⟨(C.ordinary A hr ho f).connecting Q,(C.ordinary A hr ho f).origin Q (C.origin A hr ho f Q.commuting)⟩

end Diagrams

section Pairs

variable {n a r : ℕ} {A : Affine n a} (T : Point.Component A)
  {V : Fin 2 → Type} [∀ j, CommRing (V j)] [∀ j, Algebra T.K (V j)] {q : ∀ j, ι → V j}
  (C : Common T.K q) (f : Map T.K (q 0) (q 1))

attribute [local instance 20] constants tower

local instance : CharZero T.K := charZero_of_injective_algebraMap (algebraMap ℂ T.K).injective

theorem complex : (Coframe.algebraic (C.pair f).family).Complex :=
  (Coframe.ordinary_pair (C.pair f)).complex (Coframe.parameter T)

def connection : Connection T.D (C.complex T f).groups.Cohomology :=
  (Coframe.ordinary_pair (C.pair f)).connection (Coframe.parameter T)

theorem connecting :
    Coframe.Connecting (K := ℂ) (C.complex T f) (Coframe.parameter T).x (C.connection T f) ∧
      Mixed.Origin (C.connection T f) :=
  Coframe.smooth_pair (Coframe.parameter T) (C.pair f)

variable (hs : General.Semialgebraic A)

include hs in
/-- A regular matrix for the entire relative system exists on a
nonempty principal open. -/
theorem principal :
    ∃ (m : ℕ) (F : Descent.Basis T.K (C.complex T f).groups.Cohomology m)
      (b : Boxes.CPoly n) (P : Point.Equation (Point.away A b) m),
      b ≠ 0 ∧ (Point.away A b).part.Nonempty ∧
        (∀ i j k, Represents T.pol (P.map i j k) ((C.connection T f).matrix F i j k)) ∧
          General.Admissible (Point.away A b) P.localMatrix :=
  Mixed.principal T (C.connection T f) hs (C.connecting T f).2

include hs in
/-- For a prescribed regular matrix use the relative cocycle test
at the generic point. The graph theorem then applies on the full patch. -/
theorem unrestricted (P : Point.Equation A r)
    (X : Coframe.Reduction (K := ℂ) (Coframe.algebraic (C.pair f).family) (Coframe.parameter T).x (P.atPoint T)) :
    GraphsOn A P.localMatrix 1 :=
  Coframe.unrestricted T (Coframe.ordinary_pair (C.pair f)) P hs (C.relative f T.commutes) X

end Pairs

end Common

end SharpPeriods.SmoothProj.Pair
