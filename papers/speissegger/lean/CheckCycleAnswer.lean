module

public import Speissegger.CycleAnswer
public import Speissegger.CycleExample
meta import Lean.Util.FoldConsts

/-!
# Checks on the independent simultaneous polynomial statement

The environment traversal adapts Alex Gerko's Hilbert16
and Dulac audits, copyright 2026 Alex Gerko, 0BSD.
-/

noncomputable section
open Set Filter Topology FirstOrder.Language.Structure
open Speissegger.Question Speissegger.CycleQuestion
set_option autoImplicit false

namespace Independent

example (k : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (hp : P.totalDegree ≤ k) (hq : Q.totalDegree ≤ k) :
    ∃ a : Data k, (fun z => plane k (a,z)) = Dulac.field P Q :=
  polynomial_represents hp hq

example (k : ℕ) (a : Data k) (p : Space) (hp : p ∈ sphere) :
    dot p (compactified k (a,p)) = 0 := Speissegger.Sphere.Poincare.tangent a p hp

example (k : ℕ) (a : Data k) (γ : ℝ → Space) (t : ℝ) (hp : 0 < (γ t).2)
    (h : HasDerivAt γ (compactified k (a,γ t)) t) :
    let π := fun p : Space => (p.1.1/p.2,p.1.2/p.2)
    let r := (γ t).2^k/(γ t).2
    0 < r ∧ HasDerivAt (fun s => π (γ s)) (r • plane k (a,π (γ t))) t :=
  ⟨Speissegger.Sphere.Poincare.factor_pos _ hp k,Speissegger.Sphere.Poincare.dehom_deriv a h hp.ne'⟩

example (k : ℕ) (a : Data k) (C : Set Space) :
    LimitCycle sphere (fun z => compactified k (a,z)) C ↔
      (Dulac.IsPeriodicOrbit (fun z => compactified k (a,z)) C ∧ C ⊆ sphere) ∧
      ∃ U : Set Space, IsOpen U ∧ C ⊆ U ∧
        ∀ D, (Dulac.IsPeriodicOrbit (fun z => compactified k (a,z)) D ∧ D ⊆ sphere) → D ⊆ U → D = C := Iff.rfl

example (k : ℕ) (W : Set (Data k × Plane)) (a : Data k) (u v : ℝ) :
    (a,u,v) ∈ transition (plane k) univ univ id W ↔
      ∃ (T : ℝ) (η : ℝ → Plane), 0 < T ∧ (η 0).1 = u ∧ (η T).1 = v ∧
        (a,η 0) ∈ W ∧ (a,η T) ∈ W ∧ (∀ t ∈ Ioo 0 T, (a,η t) ∉ W) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt η (plane k (a,η t)) t) ∧ (∀ t ∈ Icc 0 T, plane k (a,η t) ≠ 0) := by
  simp only [transition,mem_ofPred_eq,sectionImage,id_eq,image_id']
  constructor
  · rintro ⟨x,y,hx,hy,hu,hv,T,η,⟨ht,hd,hn,hi,_⟩,h₀,h₁⟩
    exact ⟨T,η,ht,h₀.symm ▸ hu,h₁.symm ▸ hv,h₀.symm ▸ hx,h₁.symm ▸ hy,fun t h => (hi t h).2,hd,hn⟩
  rintro ⟨T,η,ht,hu,hv,hx,hy,hi,hd,hn⟩
  exact ⟨η 0,η T,hx,hy,hu,hv,T,η,⟨ht,hd,hn,fun t h => ⟨mem_univ _,hi t h⟩,fun _ _ => mem_univ _⟩,rfl,rfl⟩

example : ∃ (d : germs → ℝ) (P : Predicates), OMinimal (language (functions d) P) ∧
    ∀ k, ∃ (m : ℕ) (W : Fin m → Set (Data k × Plane)),
      (∀ i n (e : (Fin n → ℝ) →L[ℝ] Data k × ℝ × ℝ),
        ∃ r : (language (functions d) P).Relations n, ∀ z : Fin n → ℝ,
          RelMap r z ↔ e z ∈ transition (plane k) univ univ id (W i)) ∧
      (∀ i a u, IsolatedFixed (transition (plane k) univ univ id (W i)) a u ↔
        ∃ x, (a,x) ∈ W i ∧ x.1 = u ∧ ∃ C, Dulac.IsLimitCycle (fun z => plane k (a,z)) C ∧ x ∈ C) ∧
      (∀ a C, Dulac.IsPeriodicOrbit (fun z => plane k (a,z)) C → ∃ i, ∃ x ∈ C, (a,x) ∈ W i) := by
  obtain ⟨d,P,_,_,hm,_,hd⟩ := Speissegger.cycle_answer
  refine ⟨d,P,hm,fun k => ?_⟩
  obtain ⟨m,W,hg,hits⟩ := (hd k).1
  refine ⟨m,W,fun i => (hg i).2.1,?_,fun a C h => hits _ _ ⟨h,subset_univ _⟩⟩
  intro i a u
  simpa only [limit_iff,subset_univ,true_and,id_eq] using (hg i).2.2.2.2.2.2 a u

example : ∀ k, ∃ N : ℕ, ∀ a, {C | LimitCycle sphere (fun z => compactified k (a,z)) C}.encard ≤ N := by
  obtain ⟨_,_,_,_,_,_,hf⟩ := Speissegger.cycle_answer
  exact fun k => (hf k).2.2.2.2.2.1

example : ∃ (p : ℝ → Data 3), Continuous p ∧
    (fun z => plane 3 (p 0,z)) = Speissegger.Boundary.velocity 0 ∧
    ∀ ε > (0:ℝ), p ε ≠ p 0 ∧
      LimitCycle univ (fun z => plane 3 (p ε,z)) {z | z.1^2+z.2^2=1} := by
  obtain ⟨p,hp,h₀,_,hc,_⟩ := Speissegger.CycleExample.cubic_circle
  exact ⟨p,hp,h₀,hc⟩

end Independent

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `Speissegger.CycleExample }] {} (level := .private)
  for n in #[``Speissegger.cycle_answer, ``Speissegger.CycleExample.cubic_circle] do
    let some ci := env.find? n | throwError "Missing theorem {n}"
    unless ci.isTheorem && ci.levelParams.isEmpty && !ci.type.isForall do
      throwError "Unexpected theorem parameters for {n}"
  let mut pending : Array Name := #[]
  let mut modules : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if Name.isPrefixOf `Speissegger m then
      modules := modules + 1
      for n in d.constNames do pending := pending.push n
  let start := pending.size
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let excluded := #[``Hilbert16.theoremA, ``Hilbert16.H_finite, ``Hilbert16.ODE.uniform,
    ``DulacOmin.Returns.cycle_bound, ``DulacOmin.Returns.degree_bound]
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
  logInfo m!"Audited {start} declarations and {count} total dependencies from {modules} project modules."

#print axioms Speissegger.CycleQuestion.polynomial_represents
#print axioms Speissegger.cycle_answer
#print axioms Speissegger.CycleExample.cubic_circle
