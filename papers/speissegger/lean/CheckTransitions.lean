module

public import Speissegger.Access
public import Speissegger.Sections
meta import Lean.Util.FoldConsts

/-!
# Checks on the section and accessibility theorems

The private-environment traversal adapts the checks in
`dulac-o-minimality/Audit.lean`, derived from Alex Gerko's Hilbert16
audit, copyright 2026 Alex Gerko, 0BSD.
-/

noncomputable section
open Set Speissegger FirstOrder.Language.Structure
set_option autoImplicit false

namespace Independent

/-- The language has the usual ring operations and order. -/
example (p : Fin 2 → ℝ) (q : Fin 1 → ℝ) (r : Fin 0 → ℝ) :
    funMap (L := language transitions) Operations.zero r = (0:ℝ) ∧
    funMap (L := language transitions) Operations.one r = (1:ℝ) ∧
    funMap (L := language transitions) Operations.add p = p 0 + p 1 ∧
    funMap (L := language transitions) Operations.mul p = p 0 * p 1 ∧
    funMap (L := language transitions) Operations.neg q = -q 0 ∧
    (RelMap (L := language transitions) Relations.lt p ↔ p 0 < p 1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩

/-- There is one language for all parameter spaces and all degrees. -/
example : ∀ A S : Set ℝ, A.Definable₁ (language transitions) S →
    ∃ n : ℕ, ∃ pieces : Fin n → Wilkie.UnaryPiece, S = ⋃ k, (pieces k).carrier :=
  transitions_ominimal

/-- The coefficients for both components of the field are independent. -/
example (d : ℕ) (p q : Fin (d+1) × Fin (d+1) → ℝ) (o x : ℝ × ℝ) (r : ℝ) :
    discField d (((p,q),o,r),x) =
      (∑ i, p i * x.1 ^ i.1.val * x.2 ^ i.2.val,
       ∑ i, q i * x.1 ^ i.1.val * x.2 ^ i.2.val) := rfl

/-- Every coefficient vector, centre and radius occur in a single
predicate at each degree, with endpoints on the Euclidean circle,
the open trajectory in the disc and the mark anywhere on the curve. -/
example (d n : ℕ) (e : (Fin n → ℝ) →L[ℝ] (DiscData d × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    ∃ R : (language transitions).Relations n, ∀ w,
    let a := (e w).1.1.1
    let o := (e w).1.1.2.1
    let r := (e w).1.1.2.2
    let x := (e w).1.2.1
    let y := (e w).1.2.2
    let z := (e w).2
    let D := fun p : ℝ × ℝ => (p.1-o.1)*(p.1-o.1) + (p.2-o.2)*(p.2-o.2)
    RelMap R w ↔ D x = r*r ∧ D y = r*r ∧
      ∃ (t : ℝ) (γ : ℝ → ℝ × ℝ), 0 < t ∧ γ 0 = x ∧ γ t = y ∧
        (∀ s ∈ Icc 0 t, HasDerivAt γ (Hilbert16.Connector.system a (γ s)) s) ∧
        (∀ s ∈ Icc 0 t, Hilbert16.Connector.system a (γ s) ≠ 0) ∧
        (∀ s ∈ Ioo 0 t, D (γ s) < r*r) ∧ z ∈ γ '' Icc 0 t := by
  obtain ⟨R,hr⟩ := (all_discs.2 d).2 n e
  refine ⟨R,fun w => (hr w).trans ?_⟩
  constructor
  · rintro ⟨h₀,h₁,t,γ,⟨hp,hd,hv,hi⟩,hx,hy,hz⟩
    exact ⟨h₀,h₁,t,γ,hp,hx,hy,hd,hv,hi,hz⟩
  rintro ⟨h₀,h₁,t,γ,hp,hx,hy,hd,hv,hi,hz⟩
  exact ⟨h₀,h₁,t,γ,⟨hp,hd,hv,hi⟩,hx,hy,hz⟩

/-- On any two sections, the named predicate tests the component
condition and the physical first hit. -/
example (m n : ℕ) (Q : HitFamily (Fin m → ℝ) ℝ ℝ)
    (e : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) × ℝ × ℝ) :
    ∃ R : (language transitions).Relations n, ∀ w,
      let a := (e w).1
      let u := (e w).2.1
      let v := (e w).2.2
      let x := Q.i (a,u)
      let y := Q.j (a,v)
      RelMap R w ↔
        ((a,u) ∈ Q.I ∧ (a,v) ∈ Q.J ∧ (a,y) ∈ Q.Y ∧
          ∃ (t : ℝ) (γ : ℝ → ℝ × ℝ), 0 < t ∧ γ 0 = x ∧ γ t = y ∧
            (∀ s ∈ Icc 0 t, HasDerivAt γ (Q.V (a,γ s)) s) ∧
            (∀ s ∈ Icc 0 t, Q.V (a,γ s) ≠ 0) ∧
            (∀ s ∈ Ioo 0 t, (a,γ s) ∈ Q.H ∧ (a,γ s) ∉ Q.Y)) ∧
        y ∈ connectedComponentIn ({z | (a,z) ∉ Q.H} ∪ {z | (a,z) ∈ Q.Y} ∪ {x}) x := by
  obtain ⟨R,hr⟩ := Q.named_accessible.1 n e
  refine ⟨R,fun w => (hr w).trans ?_⟩
  exact and_congr (Q.hits_iff _ _ _) Iff.rfl

end Independent

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `Speissegger.Access },
    { module := `Speissegger.Sections }] {} (level := .private)
  for n in #[``Speissegger.transitions_ominimal, ``Speissegger.all_discs,
      ``Speissegger.accessible_first_hits] do
    let some ci := env.find? n | throwError "Missing theorem {n}"
    unless ci.isTheorem && ci.levelParams.isEmpty && !ci.type.isForall do
      throwError "Unexpected theorem parameters for {n}"
  let roots := #[`Speissegger.Access, `Speissegger.Sections, `Speissegger.Transitions]
  let mut pending : Array Name := #[]
  for m in roots do
    unless env.header.moduleNames.contains m do throwError "Missing module {m}"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if roots.contains m then
      for n in d.constNames do pending := pending.push n
  let start := pending.size
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let excluded := #[``Hilbert16.theoremA, ``Hilbert16.H_finite, ``Hilbert16.ODE.uniform]
  let mut visited : NameSet := {}
  let mut count : Nat := 0
  while let some n := pending.back? do
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    count := count + 1
    let some ci := env.find? n | throwError "Missing dependency {n}"
    if excluded.contains n then throwError "Used the final Hilbert16 theorem {n}"
    if ci.isAxiom && !(allowed.contains n) then throwError "Unexpected axiom {n}"
    for k in ci.getUsedConstantsAsSet do
      unless visited.contains k do pending := pending.push k
  if start == 0 then throwError "Empty audit"
  logInfo m!"Audited {start} declarations and {count} total dependencies in three modules."

#print axioms Speissegger.transitions_ominimal
#print axioms Speissegger.all_discs
#print axioms Speissegger.accessible_first_hits
