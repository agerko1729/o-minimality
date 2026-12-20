module

public import PeriodWeightRetractions.Projection

@[expose] public section

/-!
# Transfer of rational filtered projectors to a chosen horizontal frame
-/

noncomputable section

namespace SharpPeriods.WeightRetractions

open Function Filter Set DeligneGeometry
open scoped Classical Topology
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

open RationalHodge (Agrees fractions)
open SaitoExact (RationalMap)
variable {L : Set V} {K : Set U} {F : ℤ → Submodule ℂ V} {G : ℤ → Submodule ℂ U}
  {A : Submodule ℂ V} {B : Submodule ℂ U} {f : Module.End ℂ V} (e : V ≃ₗ[ℂ] U)
abbrev Preserves (L : Set V) (F : ℤ → Submodule ℂ V) (A : Submodule ℂ V) (f : Module.End ℂ V) :=
  Retracts f A ∧ RationalMap f L L ∧ Keeps f F

variable (l : Agrees e L K) (a : Agrees e A B) (w : ∀ p, Agrees e (F p) (G p))
include l a w
theorem transfer : Preserves L F A f ↔ Preserves K G B (e.conj f) := by
  have t (x : V) : e.conj f (e x)=e (f x) := by rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply]
  have q := RationalHodge.agrees_fractions e l
  constructor
  · rintro ⟨h,m,n⟩
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [t];exact (a _).mpr (h.hits _)
    · intro y hy
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [t,h.fixes _ ((a _).mp hy)]
    · intro y hy
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [t];exact (q _).mpr (m ((l _).mp hy))
    · intro p y hy
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [t];exact (w _ _).mpr (n p ((w p _).mp hy))
  rintro ⟨h,m,n⟩
  exact ⟨⟨fun x => (a _).mp (t x ▸ h.hits (e x)),
    fun x y => e.injective ((t x).symm.trans (h.fixes _ ((a _).mpr y)))⟩,
    fun x y => (q _).mp (t x ▸ m ((l _).mpr y)),
    fun p x y => (w p _).mp (t x ▸ n p ((w p _).mpr y))⟩

theorem identify (v : ∃! g,Preserves K G B g) : ∃! f,Preserves L F A f := by
  obtain ⟨f,t,m⟩ := v
  obtain ⟨g,rfl⟩ := e.conj.surjective f
  exact ⟨g,(transfer e l a w).mpr t,fun b c => e.conj.injective (m _ ((transfer e l a w).mp c))⟩


end SharpPeriods.WeightRetractions
