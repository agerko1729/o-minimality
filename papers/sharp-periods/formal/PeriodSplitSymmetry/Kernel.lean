module

public import PeriodSplitSymmetry.Complement

@[expose] public section

/-!
# The canonical projection onto the kernel of a mixed endomorphism is rational and filtered
-/

noncomputable section

namespace SharpPeriods.SplitSymmetry

open Function Set CategoryTheory AlgebraicGeometry
open WeightRetractions (Retracts Good Keeps Split)
open DeligneGeometry (Mixed)
open RationalHodge (Agrees fractions)
open SaitoExact (RationalMap)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} {M : Mixed L} {R : Mixed K}

variable {f : Module.End ℂ V} (h : M.Maps M f) {k : ℤ} (e : f.ker=M.W k)
include h e
theorem rational : RationalMap (π h e) L L := by
  intro x a
  obtain ⟨y,g⟩ := equation h e x
  let u := f.comp f
  have v : u y∈fractions L := by change f (f y)∈_;rw [g];exact h.rational a
  obtain ⟨z,b,c,_⟩ := DeligneEquations.preimage M.full (fun j : Empty => j.elim) (fun j => j.elim)
    M.full u (DeligneTransport.comp M h h).rational y v (fun j => j.elim)
  rw [solution h e (c.trans g)]
  exact WeightRetractions.sub M.full (RationalHodge.integral _ a) (extend h.rational b)

theorem keeps : Keeps (π h e) M.F := by
  intro p x a
  obtain ⟨y,g⟩ := equation h e x
  have c : f x∈M.F p ⊓ (f.comp f).range := ⟨h.hodge p a,y,g⟩
  rw [←((DeligneTransport.comp M h h).strict p).1] at c
  obtain ⟨z,b,t⟩ := c
  rw [solution h e t]
  exact (M.F p).sub_mem a (h.hodge p b)

theorem kernel : Split M (M.W k) := ⟨π h e,retraction h e,rational h e,keeps h e⟩

omit e
theorem fixed (u : ∀x,f x=x ↔ x∈M.W k) : Split M (M.W k) := by
  apply kernel (subtract h (identity M))
  ext y
  exact sub_eq_zero.trans (u y)


end SharpPeriods.SplitSymmetry
