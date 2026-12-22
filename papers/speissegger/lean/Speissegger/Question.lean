module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.ModelTheory.Definability

/-!
# Speissegger's spherical correspondence and almost regular germ conjectures

This statement imports only Mathlib. It specifies one concrete first-order
language over the reals. The symbols for a germ use every sufficiently
short representative. Longer representatives analytic through the right
endpoint are allowed too.

The course definitions are available at
https://math.mcmaster.ca/~speisseg/blog/?p=14251 ,
https://math.mcmaster.ca/~speisseg/blog/?p=14380 and
https://math.mcmaster.ca/~speisseg/blog/?p=14452 .
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Question

set_option autoImplicit false

/-! ## Geometry and velocity in stereographic coordinates -/

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

def dot (x y : Space) := x.1.1 * y.1.1 + x.1.2 * y.1.2 + x.2 * y.2
def sphere : Set Space := {x | dot x x = 1}
def reflect (n x : Space) := x - (2 * dot n x) • n
def pole (n : Space) := reflect n ((0,0),1)

def intoChart (n p : Space) : Plane :=
  let x := reflect n p
  (x.1.1 / (1-x.2), x.1.2 / (1-x.2))

def fromChart (n : Space) (z : Plane) : Space :=
  let s := 1 + z.1*z.1 + z.2*z.2
  reflect n ((2*z.1/s,2*z.2/s),1-2/s)

/-- The derivative of the position chart acts on the tangent velocity. -/
def chartVelocity (n : Space) (X : Space → Space) (z : Plane) : Plane :=
  fderiv ℝ (intoChart n) (fromChart n z) (X (fromChart n z))

/-- Tangency and local real analyticity of the intrinsic velocity.
Values of the ambient function away from the sphere are immaterial. -/
def AnalyticField (X : Space → Space) : Prop :=
  (∀ x ∈ sphere, dot x (X x) = 0) ∧
  ∀ x ∈ sphere, ∃ n ∈ sphere, x ≠ pole n ∧
    AnalyticAt ℝ (chartVelocity n X) (intoChart n x)

/-! ## The ordered real field with restricted analytic functions and exponential -/

abbrev Predicates := ∀ k : ℕ, Set (Set (Fin k → ℝ))

inductive Operation (U : Set (ℝ → ℝ)) : ℕ → Type
  | constant (a : ℝ) : Operation U 0
  | add : Operation U 2
  | multiply : Operation U 2
  | negate : Operation U 1
  | exponential : Operation U 1
  | restricted {n : ℕ} (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
      (h : AnalyticOnNhd ℝ f (Icc a b)) : Operation U n
  | unary (f : ℝ → ℝ) (h : f ∈ U) : Operation U 1

inductive Predicate (P : Predicates) : ℕ → Type
  | less : Predicate P 2
  | named {k : ℕ} (S : Set (Fin k → ℝ)) (h : S ∈ P k) : Predicate P k

def language (U : Set (ℝ → ℝ)) (P : Predicates) : FirstOrder.Language where
  Functions := Operation U
  Relations := Predicate P

def value {U} : {k : ℕ} → Operation U k → (Fin k → ℝ) → ℝ
  | _, .constant a, _ => a
  | _, .add, x => x 0 + x 1
  | _, .multiply, x => x 0 * x 1
  | _, .negate, x => -x 0
  | _, .exponential, x => Real.exp (x 0)
  | _, .restricted a b f _, x => (Icc a b).indicator f x
  | _, .unary f _, x => f (x 0)

def holds {P} : {k : ℕ} → Predicate P k → (Fin k → ℝ) → Prop
  | _, .less, x => x 0 < x 1
  | _, .named S _, x => x ∈ S

instance {U P} : (language U P).Structure ℝ where
  funMap := value
  RelMap := holds

def graph {X Y : Type} (A : Set X) (f : X → Y) : Set (X × Y) :=
  {z | z.1 ∈ A ∧ f z.1 = z.2}

/-- All linear ways to read the input and output coordinates are allowed.
In particular the field and its planar velocities have graph predicates. -/
def fields : Predicates := fun k =>
  {S | ∃ X, AnalyticField X ∧
    ((∃ e : (Fin k → ℝ) →L[ℝ] Space × Space, S = e ⁻¹' graph sphere X) ∨
     ∃ n ∈ sphere, ∃ e : (Fin k → ℝ) →L[ℝ] Plane × Plane,
        S = e ⁻¹' graph univ (chartVelocity n X))}

abbrev inputLanguage := language ∅ fields

def Described {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) : Prop :=
  ∃ (n : ℕ) (S : Set (Fin n → ℝ)) (e : (Fin n → ℝ) →L[ℝ] E),
    (univ : Set ℝ).Definable inputLanguage S ∧ A = e '' S

inductive Region : Set Space → Prop
  | ambient {H} : Described H → Region H
  | chart {H} {n : Space} : n ∈ sphere → Described H → Region (fromChart n '' H)
  | point (p : Space) : Region {p}
  | empty : Region ∅
  | union {H K} : Region H → Region K → Region (H ∪ K)

/-! ## Successive crossings and their one-sided coordinate germs -/

def Sections (W : Set Space) (C : Set (Set Space)) : Prop :=
  Region W ∧ W ⊆ sphere ∧ C.Finite ∧
  (∀ H ∈ C, H ⊆ sphere ∧ Region H ∧ (Nonempty (Plane ≃ₜ H) ∨ Nonempty (ℝ ≃ₜ H))) ∧
  ∀ H ∈ C, Disjoint W H

/-- Missing time bounds mean negative and positive infinity respectively. -/
def passage (X : Space → Space) (H : Set Space) (x y : Space) : Prop :=
  x ∈ sphere ∧ y ∈ sphere ∧ X x ≠ 0 ∧ X y ≠ 0 ∧
  ∃ (a b : Option ℝ) (γ : ℝ → Space),
    let I := a.elim univ Ioi ∩ b.elim univ Iio
    I.Nonempty ∧
    (∀ t ∈ I, HasDerivAt γ (X (γ t)) t ∧ X (γ t) ≠ 0 ∧ γ t ∈ H ∩ sphere) ∧
    Tendsto γ (a.elim atBot fun t => 𝓝[>] t) (𝓝 x) ∧
    Tendsto γ (b.elim atTop fun t => 𝓝[<] t) (𝓝 y)

def next (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (x y : Space) : Prop :=
  x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ ∃ H ∈ C, passage X H x y

/-- The ambient origin, which lies off the sphere, is the default symbol. -/
def forwardGraph (X : Space → Space) (W : Set Space) (C : Set (Set Space)) : Set (Space × Space) :=
  {p | next X W C p.1 p.2 ∨ ((¬∃ y, next X W C p.1 y) ∧ p.2 = 0)}

def Correspondence (f : ℝ → ℝ) : Prop :=
  ∃ (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (ξ η : ℝ → Space) (b : ℝ),
    AnalyticField X ∧ Sections W C ∧ AnalyticAt ℝ ξ 0 ∧ AnalyticAt ℝ η 0 ∧ 0 < b ∧
    InjOn η (Ioo 0 b) ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), next X W C (ξ t) (η (f t))

/-! ## Dulac expansions on standard quadratic domains -/

def quadratic (C : ℝ) : Set ℂ :=
  (fun w : ℂ => w + C * Complex.sqrt (1+w)) '' {w | 0 < w.re}

structure DulacSeries where
  exponent : ℕ → ℝ
  positive : 0 < exponent 0
  increasing : StrictMono exponent
  divergent : Tendsto exponent atTop atTop
  polynomial : ℕ → Polynomial ℝ
  leading : ∃ c : ℝ, 0 < c ∧ polynomial 0 = Polynomial.C c

def DulacSeries.partialSum (s : DulacSeries) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), (s.polynomial j).eval₂ (algebraMap ℝ ℂ) z *
    Complex.exp ((-s.exponent j : ℝ) * z)

/-- The last condition is uniform little-o as the real part tends to infinity
within the indicated domain. The coefficients need not have bounded degree. -/
def Expansion (f : ℝ → ℝ) (C : ℝ) (G : ℂ → ℂ) (s : DulacSeries) : Prop :=
  0 < C ∧ DifferentiableOn ℂ G (quadratic C) ∧
  (∀ᶠ t : ℝ in atTop, G t = (f (Real.exp (-t)) : ℂ)) ∧
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ z ∈ quadratic C, R ≤ z.re →
    ‖G z - s.partialSum n z‖ ≤ ε * Real.exp (-s.exponent n * z.re)

/-- A determination of the negative logarithm on the continuation domain
covers a standard quadratic domain and pulls back smaller ones. -/
def LogImage (C : ℝ) (G : ℂ → ℂ) : Prop :=
  ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (quadratic C) ∧
    (∀ z ∈ quadratic C, Complex.exp (-L z) = G z) ∧
    ∃ D > 0, quadratic D ⊆ L '' quadratic C ∧
      ∀ E > 0, quadratic E ⊆ quadratic D →
        ∃ F > 0, quadratic F ⊆ quadratic C ∩ L ⁻¹' quadratic E

def AlmostRegular (f : ℝ → ℝ) : Prop :=
  ∃ ε > 0, ∃ δ > 0, AnalyticOnNhd ℝ f (Ioo 0 ε) ∧ MapsTo f (Ioo 0 ε) (Ioo 0 δ) ∧
    Tendsto f (𝓝[>] 0) (𝓝 0) ∧ ∃ C G s, Expansion f C G s ∧ LogImage C G

/-! ## One language for all the graphs and functions -/

/-- The language includes the larger class obtained by dropping the image
condition and the real analyticity and range hypotheses. -/
def germs : Set (ℝ → ℝ) := {f | Correspondence f ∨ ∃ C G s, Expansion f C G s}

def allowed (d : germs → ℝ) (f : germs) (a : ℝ) : Prop :=
  0 < a ∧ (a < d f ∨ AnalyticOnNhd ℝ f.val (Ioc 0 a))

def functions (d : germs → ℝ) : Set (ℝ → ℝ) :=
  {g | ∃ f a, allowed d f a ∧ g = (Ioo 0 a).indicator f.val}

def predicates (d : germs → ℝ) : Predicates := fun k => fields k ∪
  {S | ∃ (X : Space → Space) (W : Set Space) (C : Set (Set Space))
      (e : (Fin k → ℝ) →L[ℝ] Space × Space),
    AnalyticField X ∧ Sections W C ∧ S = e ⁻¹' forwardGraph X W C} ∪
  {S | ∃ (f : germs) (a : ℝ) (e : (Fin k → ℝ) →L[ℝ] ℝ × ℝ),
    allowed d f a ∧ S = e ⁻¹' graph (Ioo 0 a) f.val}

abbrev expansion (d : germs → ℝ) := language (functions d) (predicates d)

def PointOrInterval (S : Set ℝ) : Prop :=
  (∃ a, S = {a}) ∨ (∃ a b, S = Ioo a b) ∨ (∃ a, S = Iio a) ∨
    (∃ a, S = Ioi a) ∨ S = univ

def OMinimal (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ A S : Set ℝ, A.Definable₁ L S →
    ∃ (n : ℕ) (P : Fin n → Set ℝ), S = (⋃ i, P i) ∧ ∀ i, PointOrInterval (P i)

/-- The radii are chosen simultaneously, before any formula or parameters. -/
def Conjecture : Prop :=
  (∀ X W C, AnalyticField X → Sections W C → ∀ x, ∃! y, (x,y) ∈ forwardGraph X W C) ∧
  (∀ f, AlmostRegular f → f ∈ germs) ∧
  ∃ d : germs → ℝ, (∀ f, 0 < d f) ∧ OMinimal (expansion d)

end Speissegger.Question
