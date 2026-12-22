module

public import DulacOmin.Theorems

@[expose] public section

/-!
# Joint transition graphs on a connected section

Both chosen endpoints belong to a preconnected set `W`. The open
trajectory stays in `H` and avoids `W`. One can subtract additional
obstacles from `H`. The chart domains, sets, and polynomial coefficients
can all vary with the parameter. The degree bound applies to each
family separately. All families use the same first-order language.
-/

noncomputable section
open Set Dulac DulacOmin Hilbert16.Assembly

namespace Speissegger

set_option autoImplicit false

/-- Parameters and section coordinates can have any finite dimensions.
Membership of the two endpoints in `W` is tested in the graph itself. -/
structure Passage (A E F : Type)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] where
  d : ℕ
  V : A × Plane → Plane
  W : Set (A × Plane)
  H : Set (A × Plane)
  I : Set (A × E)
  J : Set (A × F)
  i : A × E → Plane
  j : A × F → Plane
  polynomial : PolynomialFamily d V
  defV : DefMap sourceAtoms univ V
  defW : Definable sourceAtoms W
  defH : Definable sourceAtoms H
  connected : ∀ a, IsPreconnected (sliceAt W a)
  defi : DefMap sourceAtoms I i
  defj : DefMap sourceAtoms J j

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace Passage

variable (P : Passage A E F)

def charts : Set (A × E × F) := {w | (w.1, w.2.1) ∈ P.I ∧ (w.1, w.2.2) ∈ P.J}

def endpoints (w : A × E × F) : A × Ends :=
  (w.1, P.i (w.1, w.2.1), P.j (w.1, w.2.2))

def graph : Set (A × E × F) :=
  P.charts ∩ P.endpoints ⁻¹' Returns.returns P.V P.W (P.H \ P.W)

def marked : Set ((A × E × F) × Plane) :=
  (P.charts ×ˢ univ) ∩ (fun w => (P.endpoints w.1, w.2)) ⁻¹'
    Returns.markedReturns P.V P.W (P.H \ P.W)

/-- Exact positive-time solution semantics. The domain includes only
successful passages. Equal endpoints are permitted. -/
theorem graph_iff (a : A) (u : E) (v : F) :
    (a,u,v) ∈ P.graph ↔
      ((a,u) ∈ P.I ∧ (a,v) ∈ P.J) ∧
      (a,P.i (a,u)) ∈ P.W ∧ (a,P.j (a,v)) ∈ P.W ∧
      ∃ (t : ℝ) (γ : ℝ → Plane),
        0 < t ∧ γ 0 = P.i (a,u) ∧ γ t = P.j (a,v) ∧
        (∀ s ∈ Icc 0 t, HasDerivAt γ (P.V (a,γ s)) s) ∧
        (∀ s ∈ Icc 0 t, P.V (a,γ s) ≠ 0) ∧
        (∀ s ∈ Ioo 0 t, (a,γ s) ∈ P.H ∧ (a,γ s) ∉ P.W) := by
  constructor
  · rintro ⟨hc,hx,hy,t,γ,⟨ht,hd,hr,hi⟩,h₀,h₁⟩
    exact ⟨hc,hx,hy,t,γ,ht,h₀,h₁,hd,hr,hi⟩
  rintro ⟨hc,hx,hy,t,γ,ht,h₀,h₁,hd,hr,hi⟩
  exact ⟨hc,hx,hy,t,γ,⟨ht,hd,hr,hi⟩,h₀,h₁⟩

/-- A mark can be either endpoint or any point between them. -/
theorem marked_iff (a : A) (u : E) (v : F) (z : Plane) :
    ((a,u,v),z) ∈ P.marked ↔
      ((a,u) ∈ P.I ∧ (a,v) ∈ P.J) ∧
      (a,P.i (a,u)) ∈ P.W ∧ (a,P.j (a,v)) ∈ P.W ∧
      ∃ (t : ℝ) (γ : ℝ → Plane),
        0 < t ∧ γ 0 = P.i (a,u) ∧ γ t = P.j (a,v) ∧
        (∀ s ∈ Icc 0 t, HasDerivAt γ (P.V (a,γ s)) s) ∧
        (∀ s ∈ Icc 0 t, P.V (a,γ s) ≠ 0) ∧
        (∀ s ∈ Ioo 0 t, (a,γ s) ∈ P.H ∧ (a,γ s) ∉ P.W) ∧
        z ∈ γ '' Icc 0 t := by
  constructor
  · rintro ⟨⟨hc,_⟩,hx,hy,t,γ,⟨ht,hd,hr,hi⟩,h₀,h₁,hz⟩
    exact ⟨hc,hx,hy,t,γ,ht,h₀,h₁,hd,hr,hi,hz⟩
  rintro ⟨hc,hx,hy,t,γ,ht,h₀,h₁,hd,hr,hi,hz⟩
  exact ⟨⟨hc,mem_univ _⟩,hx,hy,t,γ,⟨ht,hd,hr,hi⟩,h₀,h₁,hz⟩

theorem defEndpoints : DefMap sourceAtoms P.charts P.endpoints := by
  let w := DefMap.var (T := sourceAtoms) (X := A × E × F)
  have hc : Definable sourceAtoms P.charts :=
    ((w.fst.pair w.snd.fst).test P.defi.domain).inter
      ((w.fst.pair w.snd.snd).test P.defj.domain)
  have z := w.restrict hc (subset_univ _)
  exact z.fst.pair ((P.defi.comp (z.fst.pair z.snd.fst) (fun _ h => h.1)).pair
    (P.defj.comp (z.fst.pair z.snd.snd) (fun _ h => h.2)))

theorem definable :
    Definable sourceAtoms P.graph ∧ Definable sourceAtoms P.marked := by
  have hh : Definable sourceAtoms (P.H \ P.W) := P.defH.inter P.defW.compl
  obtain ⟨hg,hm⟩ := common_expansion.firstReturns P.polynomial P.defV P.defW hh
    P.connected (fun _ => Set.disjoint_left.mpr fun _ h => h.2)
  exact ⟨P.defEndpoints.preimage hg, (P.defEndpoints.prod DefMap.var).preimage hm⟩

theorem firstHit {a : A} {u : E} {v : F} (h : (a,u,v) ∈ P.graph) :
    (P.i (a,u),P.j (a,v)) ∈ Transport.firstHit (fun b => P.V (a,b)) univ (sliceAt P.W a) := by
  obtain ⟨_,_,hy,t,γ,ht,h₀,h₁,hd,_,hi⟩ := (P.graph_iff a u v).mp h
  exact ⟨hy,t,γ,ht,h₀,h₁,fun s hs => ⟨hd s hs,mem_univ _⟩,fun s hs => (hi s hs).2⟩

/-- An injective outlet gives a single-valued map on the natural domain. -/
theorem unique {a : A} (hj : InjOn (fun v => P.j (a,v)) (sliceAt P.J a))
    {u : E} {v v' : F} (h : (a,u,v) ∈ P.graph) (h' : (a,u,v') ∈ P.graph) : v = v' :=
  hj h.1.2 h'.1.2 (Transport.firstHit_unique (P.polynomial.analytic a) (P.firstHit h) (P.firstHit h'))

end Passage

/-- Linear pullbacks include every finite-dimensional choice of linear
coordinates, in particular the usual coordinate ordering. -/
inductive TransitionPredicate : {n : ℕ} → Set (Fin n → ℝ) → Prop where
  | graph {n : ℕ} {A E F : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (P : Passage A E F) (e : (Fin n → ℝ) →L[ℝ] A × E × F) :
      TransitionPredicate (e ⁻¹' P.graph)
  | marked {n : ℕ} {A E F : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (P : Passage A E F) (e : (Fin n → ℝ) →L[ℝ] (A × E × F) × Plane) :
      TransitionPredicate (e ⁻¹' P.marked)

def transitions : Named.Predicates := fun _ => {S | TransitionPredicate S}

theorem transitions_definable (n : ℕ) : transitions n ⊆ Named.allRelations sourceAtoms n := by
  intro S h
  cases h with
  | graph P e => exact P.definable.1.pull e
  | marked P e => exact P.definable.2.pull e

/-- The ordered ring operations, with their standard interpretations below. -/
inductive Operations : ℕ → Type
  | zero : Operations 0
  | one : Operations 0
  | add : Operations 2
  | mul : Operations 2
  | neg : Operations 1

inductive Relations (C : Named.Predicates) : ℕ → Type
  | lt : Relations C 2
  | extra {n : ℕ} (S : Set (Fin n → ℝ)) (h : S ∈ C n) : Relations C n

def language (C : Named.Predicates) : FirstOrder.Language where
  Functions := Operations
  Relations := Relations C

def opVal : {n : ℕ} → Operations n → (Fin n → ℝ) → ℝ
  | _, .zero, _ => 0
  | _, .one, _ => 1
  | _, .add, x => x 0 + x 1
  | _, .mul, x => x 0 * x 1
  | _, .neg, x => -x 0

def relVal {C : Named.Predicates} : {n : ℕ} → Relations C n → (Fin n → ℝ) → Prop
  | _, .lt, x => x 0 < x 1
  | _, .extra S _, x => x ∈ S

instance (C : Named.Predicates) : (language C).Structure ℝ where
  funMap := opVal
  RelMap := relVal

theorem interprets {C : Named.Predicates} (hc : ∀ n, C n ⊆ Named.allRelations sourceAtoms n) :
    Interprets sourceAtoms (language C) := by
  have p {n} (i : Fin n) : DefMap sourceAtoms univ (fun x : Fin n → ℝ => x i) :=
    DefMap.linear (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  constructor
  · intro n f
    change DefMap sourceAtoms univ (opVal f)
    cases f with
    | zero => exact DefMap.const 0
    | one => exact DefMap.const 1
    | add => exact (p 0).add (p 1)
    | mul => exact (p 0).smul (p 1)
    | neg => exact ((DefMap.const (0:ℝ)).sub (p 0)).congr (fun _ _ => zero_sub _)
  intro n r
  change Definable sourceAtoms {x | relVal r x}
  cases r with
  | lt => exact (p 0).less (p 1)
  | extra S h => exact hc n h

/-- Any collection of the joint graphs may be named simultaneously. -/
theorem reducts_ominimal (C : Named.Predicates) (hc : ∀ n, C n ⊆ transitions n) :
    Named.Minimal (language C) :=
  fun _ _ h => (interprets (fun n => (hc n).trans (transitions_definable n))).unary source_oMinimal h

theorem transitions_ominimal : Named.Minimal (language transitions) :=
  reducts_ominimal transitions (fun _ => Subset.rfl)

theorem Passage.named (P : Passage A E F) :
    Named.Names (language transitions) P.graph ∧ Named.Names (language transitions) P.marked :=
  ⟨fun _ e => ⟨Relations.extra _ (.graph P e),fun _ => Iff.rfl⟩,
   fun _ e => ⟨Relations.extra _ (.marked P e),fun _ => Iff.rfl⟩⟩

end Speissegger
