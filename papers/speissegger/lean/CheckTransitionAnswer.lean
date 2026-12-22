module

public import Speissegger.TransitionAnswer
meta import Lean.Util.FoldConsts

/-!
# Literal checks on partial graphs, two successive motions and real defaults

The environment traversal adapts Alex Gerko's Hilbert16
and Dulac audits, copyright 2026 Alex Gerko, 0BSD.
-/

noncomputable section
open Set Filter Topology
open Speissegger.Question Speissegger.TransitionQuestion
open Speissegger.FamilyQuestion (Given Coeff fibre)
set_option autoImplicit false

namespace Independent

example (A : Type) (G H : Scalar A) (a : A) (x z : ℝ) :
    (a,x,z) ∈ composition [G,H] ↔ ∃ y, (a,x,y) ∈ G ∧ (a,y,z) ∈ H := by
  simp [composition]

example (k : ℕ) (I O : Chart (Coeff k × Coeff k) Plane) (W H : Set ((Coeff k × Coeff k) × Plane))
    (a : Coeff k × Coeff k) (u v : ℝ) :
    (a,u,v) ∈ scalar (Speissegger.FamilyQuestion.ends (Speissegger.FamilyQuestion.polynomial k) W H univ) I O ↔
    ∃ (T : ℝ) (η : ℝ → Plane), 0 < T ∧ ((a,u),η 0) ∈ I ∧ ((a,v),η T) ∈ O ∧
      (a,η 0) ∈ W ∧ (a,η T) ∈ W ∧ (∀ t ∈ Ioo 0 T, (a,η t) ∈ H) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt η (Speissegger.FamilyQuestion.polynomial k (a,η t)) t) ∧
      ∀ t ∈ Icc 0 T, Speissegger.FamilyQuestion.polynomial k (a,η t) ≠ 0 := by
  constructor
  · rintro ⟨x,y,hx,⟨_,hp,hq,T,η,⟨ht,hd,hn,hi,_⟩,he,hf,_⟩,hy⟩
    change η 0 = x at he
    change η T = y at hf
    subst x
    subst y
    exact ⟨T,η,ht,hx,hy,hp,hq,hi,hd,hn⟩
  rintro ⟨T,η,ht,hx,hy,hp,hq,hi,hd,hn⟩
  exact ⟨η 0,η T,hx,⟨η 0,hp,hq,T,η,⟨ht,hd,hn,hi,fun _ _ => mem_univ _⟩,rfl,rfl,
    0,left_mem_Icc.mpr ht.le,rfl⟩,hy⟩

example : ∃ (d : germs → ℝ) (P : Predicates), OMinimal (language (functions d) P) ∧
    ∀ k, GateTests (language (functions d) P) (Speissegger.FamilyQuestion.polynomial k) univ univ := by
  obtain ⟨d,P,_,_,hm,hf,_,hc⟩ := Speissegger.transition_answer
  exact ⟨d,P,hm,fun k => ((hc _).1 Plane).2 _ _ _ (hf.2 k).1⟩

example : ∃ (d : germs → ℝ) (P : Predicates), OMinimal (language (functions d) P) ∧
    ∀ (n : ℕ) (Gs : List (Scalar (Fin n → ℝ))),
      (∀ G ∈ Gs, Given (language (functions d) P) G) → (∀ G ∈ Gs, Single G) →
      ∀ c : ℝ, ∃ f : (Fin n → ℝ) × ℝ → ℝ,
        (∀ a x y, f (a,x) = y ↔ (a,x,y) ∈ composition Gs ∨
          ((¬∃ z, (a,x,z) ∈ composition Gs) ∧ y = c)) ∧
        ∀ m (e : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × ℝ × ℝ),
          (univ : Set ℝ).Definable (language (functions d) P)
            {v | f ((e v).1,(e v).2.1) = (e v).2.2} := by
  obtain ⟨d,P,_,_,hm,_,_,hc⟩ := Speissegger.transition_answer
  refine ⟨d,P,hm,fun n Gs hd hs c => ?_⟩
  obtain ⟨h,hf⟩ := (hc _).2.2.2 Gs hd
  obtain ⟨f,he,_,hg⟩ := h.2.2 (hf hs) c
  exact ⟨f,fun a x y => Set.ext_iff.mp he (a,x,y),hg⟩

end Independent

open Lean Elab Command

run_cmd do
  let env ← importModules #[{ module := `Speissegger.TransitionAnswer }] {} (level := .private)
  for n in #[``Speissegger.transition_answer] do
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

#print axioms Speissegger.TransitionQuestion.consequences
#print axioms Speissegger.TransitionQuestion.of_cycle_question
#print axioms Speissegger.transition_answer
