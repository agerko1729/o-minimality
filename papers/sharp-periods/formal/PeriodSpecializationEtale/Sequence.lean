module

public import PeriodSpecializationEtale.Cartier
public import PeriodSpecializationEtale.Section

@[expose] public section

/-!
# The graph of any algebra map on a smooth coordinate chart
-/

namespace SharpPeriods.SpecializationEtale

open KaehlerDifferential Function

set_option autoImplicit false

noncomputable section

/-!
## Factoring a section by smooth principal hypersurfaces and a principal open
-/

section Sequence

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

/-- From the source to the target, first take smooth principal slices,
then restrict to one principal open. -/
inductive Sequence : {A : Type} → [CommRing A] → [Algebra k A] → (A →ₐ[k] B) → ℕ → Prop where
  | principal {A : Type} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (f : A →ₐ[k] B) : Principal f → Sequence f 0
  | slice {A : Type} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (g : A) (d : Derivation k A A) (hd : d g = 1) (hg : g ∈ nonZeroDivisors A)
    (f : Cut g →ₐ[k] B) {n : ℕ} : Sequence f n → Sequence (f.comp (project k g)) (n+1)

variable [CharZero k] [Algebra.Smooth k B] {n : ℕ} {A : Type} [CommRing A] [Algebra k A]
  [Algebra B A] [IsScalarTower k B A] [Algebra.Smooth B A]

theorem sequence (F : Frame B A (Fin n)) (f : A →ₐ[B] B) :
    Sequence (f.restrictScalars k) n := by
  induction n generalizing A with
  | zero =>
    have : Algebra.Smooth k A := Algebra.Smooth.comp k B A
    exact .principal _ (F.terminal f)
  | succ n ih =>
    have : Algebra.Smooth k A := Algebra.Smooth.comp k B A
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    let c := f (F.u 0)
    let g := F.equation c
    let d := (F.dual 0).restrictScalars k
    have hd : d g = 1 := F.normal c
    have : Algebra.Smooth B (Cut g) := cut_smooth _ (F.normal c)
    have hz : f g = 0 := by rw [show g = F.u 0 - algebraMap B A c from rfl,map_sub,f.commutes]; exact sub_self _
    let p := factor f hz
    have hp : (p.restrictScalars k).comp (project k g) = f.restrictScalars k :=
      AlgHom.ext fun x => factor_apply f hz x
    rw [← hp]
    exact .slice g d hd (cartier g d hd) _ (ih (F.face c) p)

end Sequence

/-!
## The graph of any algebra map on a smooth coordinate chart
-/

section Product

open scoped TensorProduct

variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (f : A →ₐ[k] B)

def graphPoint : B ⊗[k] A →ₐ[B] B :=
  Algebra.TensorProduct.lift (AlgHom.id B B) f (fun _ _ => Commute.all _ _)

theorem graph_comp :
    ((graphPoint f).restrictScalars k).comp Algebra.TensorProduct.includeRight = f := by
  apply AlgHom.ext
  intro x
  change graphPoint f (1 ⊗ₜ[k] x) = f x
  simp [graphPoint]

variable [CharZero k] [Algebra.Smooth k A] [Algebra.Smooth k B] {n : ℕ} (F : Frame k A (Fin n))

include F in
/-- The graph restriction is a sequence of exactly n smooth hypersurfaces
followed by one principal open. This is independent of dominance. -/
theorem graph_sequence : Sequence ((graphPoint f).restrictScalars k) n := by
  let : Algebra A (B ⊗[k] A) := Algebra.TensorProduct.rightAlgebra
  have : Algebra.IsPushout k B A (B ⊗[k] A) := inferInstance
  exact sequence (F.changeBase (B ⊗[k] A) B) (graphPoint f)

end Product

end
end SharpPeriods.SpecializationEtale
