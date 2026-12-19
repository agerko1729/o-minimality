module

public import PeriodBaseChange.Quotient

@[expose] public section

/-!
# Composition and identities on completed cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open Cech AlgebraicPairs

namespace Arrow

variable {m : ℕ} {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [CommRing M] [Algebra ℂ M] {u : K →ₐ[ℂ] L} {v : L →ₐ[ℂ] M}
  {A : Covering m K} {B : Covering m L} {C : Covering m M}
  (f : Arrow u A B) (g : Arrow v B C) (k : ℕ) (z : A.cochains.Cohomology k)

theorem compose_induced : (g.compose f).induced k z = g.induced k (f.induced k z) := by
  obtain ⟨x,rfl⟩ := A.cochains.surj k z
  simp only [induced_class]
  exact congrArg _ (Subtype.ext (f.compose_total g x.val))

theorem fixed_induced {D : Covering m K} (a : Embeddings.Hom A D) : (fixed a).induced k z = a.induced k z := by
  obtain ⟨x,rfl⟩ := A.cochains.surj k z
  rw [induced_class,Embeddings.Hom.induced_class]
  exact congrArg _ (Subtype.ext (fixed_total x.val a))

theorem identity_induced : (identity A).induced k z = z := by
  rw [identity,fixed_induced,Embeddings.Hom.id_induced]
  rfl

variable {v' : K →ₐ[ℂ] L} (h : Arrow v' A B) (he : ∀ i, (f.atNode i).map = (h.atNode i).map)

include he in
theorem congr_total (x : A.cochains.Cochain) : f.total x = h.total x :=
  funext (fun n => funext (fun i => (f.atNode i).forward_congr (h.atNode i) (he i) (f.along i) (h.along i) (x n i)))

include he in
theorem congr_induced : f.induced k z = h.induced k z := by
  obtain ⟨x,rfl⟩ := A.cochains.surj k z
  simp only [induced_class]
  exact congrArg _ (Subtype.ext (f.congr_total h he x.val))

end Arrow
end SharpPeriods.RelativeBase
