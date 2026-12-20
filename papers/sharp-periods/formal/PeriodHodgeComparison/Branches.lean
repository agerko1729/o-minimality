module

public import PeriodHodgeComparison.Transport
public import PeriodAlgebraicBundle.Periods

@[expose] public section

/-!
# Single-valued period branches in Betti coordinates
-/

noncomputable section

open Set Filter Matrix SharpPeriods.Exponential AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.HodgeComparison

open AlgebraicBundle
open scoped Schemes
open Hodge (Vec Germs)

variable {X : Schemes.Space} {M : X.left.Modules}

open SharpLN.LN

variable {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {F : Connection M} {A : Germs V}
variable {k v : ℕ}

/-- A flat cycle or continuation of an initial cycle giving a common
scalar value on every allowed path. The continuation of the cycle
itself need not be path independent. -/
def Branch (A : Germs V) (T : Test X k) (ω : Fin v → ∀ x, V x) (f : RealSpace k → Vec v) : Prop :=
  ∀ a p, T.allowed a p → ∃ b : Module.Dual ℂ (V p),
    ∀ (γ : unitInterval → RealSpace k) (δ : unitInterval → Schemes.Point X),
      Continuous γ → Continuous δ → γ 0 = a → δ 0 = p → (∀ t, T.allowed (γ t) (δ t)) →
      ∃ w : ∀ t, Module.Dual ℂ (V (δ t)), HEq (w 0) b ∧ Carries A δ w ∧
        (fun i => w 1 (ω i (δ 1))) = f (γ 1)

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

/-- The Betti and horizontal graph predicates agree for every section
on the specified scheme open. -/
theorem Comparison.branch_iff (C : Comparison A F) (T : Test X k)
    (ω : Fin v → Γ(M,T.O)) (f : RealSpace k → Vec v) :
    Branch A T (fun i => C.sectionClass (ω i)) f ↔ T.Single ω F f := by
  have eqn (p) (b : Module.Dual ℂ (V p)) :
      T.read ω p (C.cycles p b) = fun i => b (C.sectionClass (ω i) p) :=
    funext fun i => C.eval _ _ _
  constructor
  · intro h a p ha
    obtain ⟨b, hb⟩ := h a p ha
    refine ⟨C.cycles p b, ?_⟩
    intro γ δ hg hd h₁ h₂ hm
    obtain ⟨w, hw, hc, he⟩ := hb γ δ hg hd h₁ h₂ hm
    refine ⟨fun t => C.cycles _ (w t), ?_, (C.along_iff hd).mpr hc, (eqn _ _).trans he⟩
    subst p
    exact heq_of_eq (congrArg (C.cycles _) (eq_of_heq hw))
  · intro h a p ha
    obtain ⟨b, hb⟩ := h a p ha
    refine ⟨(C.cycles p).symm b, ?_⟩
    intro γ δ hg hd h₁ h₂ hm
    obtain ⟨w, hw, hc, he⟩ := hb γ δ hg hd h₁ h₂ hm
    let u := fun t => (C.cycles (δ t)).symm (w t)
    refine ⟨u, ?_, (C.along_iff hd).mp ?_, ?_⟩
    · subst p
      exact heq_of_eq (congrArg (C.cycles _).symm (eq_of_heq hw))
    · simpa only [u, LinearEquiv.apply_symm_apply] using hc
    · rw [← eqn (δ 1) (u 1)]
      simpa only [u, LinearEquiv.apply_symm_apply] using he

end SharpPeriods.HodgeComparison
