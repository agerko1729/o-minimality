module

public import PeriodAffineSphere.Identify
public import PeriodAffineSphere.Evaluation
public import PeriodSchemePeriods.TruePaths
public import PeriodSchemePeriods.Atoms
public import PeriodSphere.Presentation
public import PeriodRealized
public import PeriodSphere.Generators

@[expose] public section

/-!
# Definability of sphere and intrinsic scheme periods
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

/-! ## The intrinsic Hartshorne–de Rham sphere class -/

section Intrinsic

open Set DeRham
open scoped Classical

open scoped Schemes
open Sphere Single
variable {a n q : ℕ} (P : System a n q)

instance : Algebra.Smooth (K a) P.CoverRing := P.smooth

instance : Algebra.FiniteType ℂ P.CoverRing := Algebra.FiniteType.trans (R := ℂ) (S := K a) inferInstance inferInstance

abbrev regions := Single.regions (⊤ : Ideal P.CoverRing)
abbrev data := actual (regions P) (K a) (baseFrame a)

def intrinsic (hn : 0 < n) : (regions P).Cohomology (proj P) n :=
  identify (regions P) (K a) n (globalClass P hn)

theorem intrinsic_pairing (hn : 0 < n) :
    (regions P).pairing (proj P) (data P) (intrinsic P hn) =
      (atlas P (regions P)).pairing (globalClass P hn) :=
  Single.pairing (regions P) (K a) (baseFrame a) (frame P) _

theorem intrinsic_eq (hn : 0 < n) (s : P.branch) :
    ((regions P).pairing (proj P) (data P) (intrinsic P hn)).value s.val (cycle P s) =
      P.period (read s.val) := by
  have hd {X : Type} [TopologicalSpace X] {b : ℕ} {L M : Cycles.Pairing b X}
      (h : L = M) (t : SharpLN.LN.RealSpace b) : HEq (L.value t) (M.value t) := by cases h; rfl
  have he := eq_of_heq (hd (intrinsic_pairing P hn) s.val)
  exact (DFunLike.congr_fun he (cycle P s)).trans (global_eq P s _ hn)

end Intrinsic

/-! ## The sphere class on the actual categorical fiber and its flat transport -/

section Betti

open Set DeRham
open scoped Classical

open Sphere Cycles.Transport
open scoped Schemes

variable {a n q : ℕ}

def basePoint (s : Sphere.Space a) : Schemes.Point (Schemes.affine (K a)) :=
  Schemes.specMap (MvPolynomial.aeval (read s))

theorem slot_base (s : Sphere.Space a) : Schemes.atSlot (basePoint s) (baseFrame a) = s := by
  let t : Schemes.Character (K a) := MvPolynomial.aeval (read s)
  change (baseFrame a).store (Schemes.algebraMapOf (Schemes.specMap t)) = s
  rw [show Schemes.algebraMapOf (Schemes.specMap t) = t from Schemes.affineEquiv.left_inv _]
  exact (base_store _).trans (write_read s)

theorem continuous_base : Continuous (basePoint (a := a)) := by
  apply (Schemes.coordinates_embedding (baseFrame a)).continuous_iff.mpr
  change Continuous (fun s : Sphere.Space a => Schemes.atSlot (basePoint s) (baseFrame a))
  simp only [slot_base]
  exact continuous_id

variable (P : System a n q) (s : P.branch)

theorem lifted : ∃ x : Schemes.betti (proj P) (mark P) (basePoint s.val) n,
    Schemes.sendClass (baseFrame a) (proj P) (mark P) n _ (slot_base s.val) x = cycle P s :=
  ((regions P).send_bijective (proj P) (data P) (slot_base s.val)).2 _

/-- The ordinary Betti class of the actual categorical fiber. -/
def betti := (lifted P s).choose

theorem betti_period (hn : 0 < n) :
    (regions P).period (proj P) (data P) (intrinsic P hn) (basePoint s.val) (betti P s) =
      P.period (read s.val) := by
  have he := (regions P).send_value (proj P) (data P) (intrinsic P hn) (slot_base s.val) (betti P s)
  exact he.symm.trans ((congrArg (((regions P).pairing (proj P) (data P) (intrinsic P hn)).value s.val)
    (lifted P s).choose_spec).trans (intrinsic_eq P hn s))

theorem betti_travels (t : P.branch) (γ : Path s.val t.val) (hγ : ∀ i, γ i ∈ P.branch) :
    Schemes.Travels (proj P) (mark P) n (γ.map continuous_base) (betti P s) (betti P t) := by
  refine (Schemes.send_travels (baseFrame a) (proj P) (mark P) n (slot_base s.val) (slot_base t.val)
    (γ.map continuous_base) γ (fun i => slot_base (γ i)) _ _).mpr ?_
  exact (lifted P s).choose_spec.symm ▸ (lifted P t).choose_spec.symm ▸ travel P γ hγ s.2 t.2

end Betti

/-! ## The whole complex sphere graph is an intrinsic period generator -/

section Presentation

open Set DeRham
open scoped Classical

open SharpLN.LN Sphere Cycles Boxes
open scoped Schemes
variable {a n q : ℕ} (P : System a n q) (hn : 0 < n)

theorem occurs (s : Sphere.Space a) :
    ∃ x : Schemes.Point (Schemes.affine (K a)), Schemes.atSlot x (baseFrame a) = s :=
  ⟨basePoint s,slot_base s⟩

theorem continuation {b : ℕ} (U : Set (RealSpace (b+(a+a))))
    (hU : ∀ y ∈ U, suffix y ∈ P.branch) :
    ((regions P).pairing (proj P) (data P) (intrinsic P hn)).Continuation U (fun _ => ())
      (fun y => P.period (read (suffix y))) := by
  intro y hy
  refine ⟨cycle P ⟨_,hU _ hy⟩,fun z γ hγ => ?_⟩
  have h : ∀ i, suffix (γ i) ∈ P.branch := fun i => hU _ (hγ i).1
  have hz : suffix z ∈ P.branch := by simpa using h 1
  exact ⟨cycle P ⟨_,hz⟩,travel P (γ.map continuous_suffix) h _ _,intrinsic_eq P hn ⟨_,hz⟩⟩

/-- The original complex sphere period on its open branch,
as a generator for the language of actual scheme periods. -/
def presentation : Schemes.Parameterized (proj P) (regions P) (data P) (intrinsic P hn) (a+a) 2 0 where
  Label := Unit
  label _ := ()
  domain := P.diagonal
  tests := P.diagonal_cuts.choose
  cuts := P.diagonal_cuts.choose_spec
  used y _ := occurs (suffix y)
  output := coord
  coordinates := le_rfl
  scalar y := P.period (read (suffix y))
  continued := continuation P hn _ (fun _ h => h.2.symm ▸ h.1)

theorem graph_eq : (presentation P hn).branch.graph = P.graph := P.graph_eq

theorem admitted : Schemes.Admits (presentation P hn).branch := .intrinsic _

end Presentation

/-! ## Equivalence with the projective and semialgebraic integral languages -/

section Language

open Set DeRham
open scoped Classical

open SharpLN.LN SharpLN.Filtration Converse

variable (J : ℕ → ℕ) (L : Assignment)

theorem contains (h : Included (Schemes.Generated J) L) : Sphere.Contains L := by
  intro _ _ _ P hn
  rw [← graph_eq P hn]
  exact h.atom (Cycles.Periods.graph _ (admitted P hn))

/-- First-order definability with real parameters in every
expansion of the real ordered field. -/
theorem period_language : Included (Schemes.Generated J) L ↔ Integrals L :=
  ⟨fun h => (contains J L h).primitive.integrals,Schemes.included J⟩

theorem integrals : Integrals (Schemes.Generated J) :=
  (period_language J _).mp (fun _ _ h => h)

theorem same_sets (H : ℕ → ℕ) (n : ℕ) (X : Set (RealSpace n)) :
    Def (Schemes.Generated J) X ↔ Def (Templates.Integrals H) X :=
  ⟨Schemes.included J (Common.scope_integrals H).2.integrals n X,(integrals J).include_templates H n X⟩

theorem same_projective (H : ℕ → ℕ) (n : ℕ) (X : Set (RealSpace n)) :
    Def (Schemes.Generated J) X ↔ Def (Realized.Projective H) X :=
  (same_sets J H n X).trans (Cyclic.complex_sets H H n X).symm

theorem scope : Common.Scope (Schemes.Generated J) :=
  (Common.scope_integrals J).of_equivalent (fun n X => (same_sets J J n X).mpr)
    (fun n X => (same_sets J J n X).mp)

theorem conclusion : Realized.Conclusion (Schemes.Generated J) := Realized.conclusion (scope J)

end Language

end SharpPeriods.AlgSphere
