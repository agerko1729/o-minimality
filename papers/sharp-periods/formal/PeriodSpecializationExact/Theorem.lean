module

public import PeriodSpecializationExact.Variation

@[expose] public section

/-!
# Both cohomology groups of the principal restriction via unipotent variation
-/

namespace SharpPeriods.SpecializationExact

open SharpPeriods.Lattice Nearby Specialization SpecializationSmooth Submodule Function

set_option autoImplicit false

noncomputable section

/-!
## Horizontal exact sequence for the two unipotent grades
-/

section Horiz

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N}
  (G : Graph E) (h : G.Admissible) (S : Steps G.V)
  (u : N →+ N) (hu : Tangential G u) (ht : ∀ x, u (E.t • x) = E.t • u x)

def actKernel : killed E →+ killed E :=
  (u.comp (killed E).subtype.toAddMonoidHom).codRestrict _ (fun x => by
    change E.t • u x.val = 0
    have hx : E.t • x.val = 0 := x.prop
    rw [← ht,hx,map_zero])

def actQuotient : (N ⧸ multiples E) →+ (N ⧸ multiples E) :=
  induce (multiples E) u (by rintro _ ⟨x,_,rfl⟩; exact ⟨u x,mem_top,(ht x).symm⟩)

theorem horizontal_inject (x : killed E) :
    inject G h S (actKernel u ht x) = action G 0 u hu (inject G h S x) := by
  rw [inject_rep,inject_rep,action_rep]
  rfl

include ht in
theorem horizontal_variation (x : stage G 0) :
    variation G (action G 0 u hu x) = action G 1 u hu (variation G x) := by
  obtain ⟨x,rfl⟩ := representative_surj G 0 x
  rw [action_rep,variation_rep,variation_rep,action_rep]
  exact congrArg (representative G 1) (Subtype.ext (ht x.val).symm)

theorem horizontal_quotient (x : stage G 1) :
    quotient G h (action G 1 u hu x) = actQuotient u ht (quotient G h x) := by
  obtain ⟨x,rfl⟩ := representative_surj G 1 x
  rw [action_rep,quotient_rep,quotient_rep]
  rfl

end Horiz

/-!
## Both cohomology groups of the principal restriction via unipotent variation
-/

section Theorem

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N}
  (G : Graph E) (h : G.Admissible) (S : Steps G.V)

structure Sequence : Prop where
  left : Injective (inject G h S)
  vanishing : (inject G h S).range = (variation G).ker
  nearby : (variation G).range = (quotient G h).ker
  right : Surjective (quotient G h)

theorem sequence [IsNoetherianRing R] : Sequence G h S :=
  ⟨injective G h S,inject_range G h S,(quotient_ker G h S).symm,quotient_surj G h S⟩

structure Horizontal (u : N →+ N) (hu : Tangential G u) (ht : ∀ x, u (E.t • x) = E.t • u x) : Prop where
  left : ∀ x, inject G h S (actKernel u ht x) = action G 0 u hu (inject G h S x)
  middle : ∀ x, variation G (action G 0 u hu x) = action G 1 u hu (variation G x)
  right : ∀ x, quotient G h (action G 1 u hu x) = actQuotient u ht (quotient G h x)

theorem horizontal (u : N →+ N) (hu : Tangential G u) (ht : ∀ x, u (E.t • x) = E.t • u x) :
    Horizontal G h S u hu ht :=
  ⟨horizontal_inject G h S u hu ht,horizontal_variation G u hu ht,horizontal_quotient G h u hu ht⟩

structure Claims : Prop where
  variation : ∀ (R N : Type) [CommRing R] [IsNoetherianRing R] [AddCommGroup N] [Module R N]
    (E : EulerOp R N) (G : Graph E) (h : G.Admissible) (S : Steps G.V),
      Sequence G h S ∧ ∀ (u : N →+ N) (hu : Tangential G u) (ht : ∀ x, u (E.t • x) = E.t • u x),
        Horizontal G h S u hu ht

theorem verified : Claims where
  variation _ _ _ _ _ _ _ G h S := ⟨sequence G h S,horizontal G h S⟩

end Theorem

end
end SharpPeriods.SpecializationExact
