module
public import SignedQuestion

/-!
# Orienting compatible local generators

All conditions concern a single parameter. The multiplier is tested
on the entire overlap, including common zeros. A generator can be
weighted inside its patch and extended by zero outside it.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Cyclicity
open Question
set_option autoImplicit false

abbrev Surface := {p : Space // p ∈ sphere}

/-- The case of continuous multipliers with a dense regular locus
or vanishing generators. -/
def SignChoice : Prop :=
  ∀ (A : Type) (a : A) (m : ℕ) (G : Fin m → A × Space → Space)
    (U : Fin m → Set Surface),
    (∀ i, IsOpen (U i) ∧ IsPreconnected (U i)) → (∀ x, ∃ i, x ∈ U i) →
    (∀ i (x : Surface), x ∉ U i → G i (a,x.val) = 0) →
    (∀ i j, ∃ f : Surface → ℝ, ContinuousOn f (U i ∩ U j) ∧
      ∀ x ∈ U i ∩ U j, f x ≠ 0 ∧ G j (a,x.val) = f x • G i (a,x.val)) →
    (Dense {x : Surface | ∃ i, G i (a,x.val) ≠ 0} ∨ ∀ i (x : Surface), G i (a,x.val) = 0) →
    ∃ s, Coherent G a s

/-- Local ambient analytic extensions on the interiors of the active
patches suffice. The zero extensions need not be analytic at their
boundaries. -/
def AnalyticSignChoice : Prop :=
  ∀ (A : Type) (a : A) (m : ℕ) (G : Fin m → A × Space → Space)
    (U : Fin m → Set Surface),
    (∀ i, IsOpen (U i) ∧ IsPreconnected (U i)) → (∀ x, ∃ i, x ∈ U i) →
    (∀ i (x : Surface), x ∉ U i → G i (a,x.val) = 0) →
    (∀ i j, ∃ f : Surface → ℝ, ContinuousOn f (U i ∩ U j) ∧
      ∀ x ∈ U i ∩ U j, f x ≠ 0 ∧ G j (a,x.val) = f x • G i (a,x.val)) →
    (∀ i (x : Surface), x ∈ U i → ∃ H : Space → Space,
      AnalyticAt ℝ H x.val ∧ ∀ᶠ y in 𝓝 x, H y.val = G i (a,y.val)) →
    ∃ s, Coherent G a s

end Speissegger.Cyclicity
