module

public import PeriodSpecializationModules.Specializable

@[expose] public section

/-!
# An ordinary nearby slice is the algebraic tensor pullback
-/

namespace SharpPeriods.SpecializationModules

open FormalConnection SharpPeriods.Lattice SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Recovering tensor pullback from reduction by a principal equation
-/

section Tensor

open scoped TensorProduct

variable {A N M : Type} [CommRing A] [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
  (g : A) [Module (Cut g) M] [IsScalarTower A (Cut g) M]

theorem simple_tensor (w : Cut g ⊗[A] N) : ∃ x, (1 : Cut g) ⊗ₜ[A] x = w := by
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨b • x,?_⟩
    rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]
    rfl
  | add _ _ h h' =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := h'
    exact ⟨x+y,TensorProduct.tmul_add _ _ _⟩

theorem base_of_reduction (f : N →ₗ[A] M) (hf : Function.Surjective f)
    (hk : f.ker ≤ lower ⊤ g) : IsBaseChange (Cut g) f := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := simple_tensor g z
    rw [TensorProduct.lift.tmul] at hz
    change (1 : Cut g) • f x = 0 at hz
    rw [one_smul] at hz
    obtain ⟨y,_,rfl⟩ := hk hz
    change (1 : Cut g) ⊗ₜ[A] (g • y) = 0
    have he : algebraMap A (Cut g) g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [← TensorProduct.smul_tmul,Algebra.smul_def,he,zero_mul,TensorProduct.zero_tmul]
  · intro y
    obtain ⟨x,rfl⟩ := hf y
    refine ⟨1 ⊗ₜ[A] x,?_⟩
    rw [TensorProduct.lift.tmul]
    exact one_smul _ _

end Tensor

/-!
## The differential module of the unipotent nearby grade
-/

section Nearby

open SpecializationSmooth

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A} {g : A} {d : Derivation ℂ A A}
  {hd : d g = 1} [Module.Finite A P.sections] (V : Specializable P g d hd)
  (Q : Differential (Cut g)) [Module A Q.sections] [IsScalarTower A (Cut g) Q.sections]

/-- The unipotent nearby module on a smooth principal hypersurface
has underlying module the kernel of g on the graph grade. Tangential
operators act on that grade by their coefficientwise graph action. -/
structure Identification where
  equiv : nearby V.graph ≃ₗ[A] Q.sections
  acts : ∀ (u : Derivation ℂ A A) (hu : u g = 0) (v : Derivation ℂ (Cut g) (Cut g)),
    (∀ x, project ℂ g (u x) = v (project ℂ g x)) → ∀ y,
    equiv (action V.graph (P.connection.apply u) (V.tangent u hu) V.top y) = Q.connection.apply v (equiv y)

namespace Identification

variable {V Q} (H : Identification V Q)

def compare : P.sections →ₗ[A] Q.sections :=
  H.equiv.toLinearMap.comp (sectionMap V.graph V.top)

omit [IsScalarTower A (Cut g) Q.sections] in
theorem kernel : H.compare.ker = lower ⊤ g := by
  have he : H.compare.ker = (sectionMap V.graph V.top).ker := by
    ext x
    change H.equiv (sectionMap V.graph V.top x) = 0 ↔ sectionMap V.graph V.top x = 0
    exact map_eq_zero_iff H.equiv H.equiv.injective
  exact he.trans (section_ker V.graph V.top V.strict)

omit [IsScalarTower A (Cut g) Q.sections] in
theorem surjective : Function.Surjective H.compare :=
  H.equiv.surjective.comp (section_surj V.graph V.top)

omit [IsScalarTower A (Cut g) Q.sections] in
theorem related {u : Derivation ℂ A A} (hu : u g = 0) {v : Derivation ℂ (Cut g) (Cut g)}
    (hv : ∀ x, project ℂ g (u x) = v (project ℂ g x)) (x : P.sections) :
    H.compare (P.connection.apply u x) = Q.connection.apply v (H.compare x) := by
  change H.equiv (sectionMap V.graph V.top (P.connection.apply u x)) = Q.connection.apply v (H.equiv _)
  rw [← action_section V.graph _ (V.tangent u hu),H.acts u hu v hv]

def change [Algebra.Smooth ℂ A] : Change P Q where
  map := H.compare
  base := base_of_reduction g H.compare H.surjective H.kernel.le
  horizontal x n s w h v := by
    obtain ⟨u,hu,hv⟩ := lift_field g d hd v
    rw [← H.related hu hv,h u,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,← IsScalarTower.algebraMap_smul (Cut g)]
    exact congrArg (· • H.compare (w i)) (hv (s i))

end Identification

end Nearby

/-!
## An ordinary nearby slice is the algebraic tensor pullback
-/

section Slice

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : Differential A) (g : A)
  (d : Derivation ℂ A A) (hd : d g = 1) [Module.Finite A P.sections]
  (Q : Differential (Cut g))

def Slice : Prop :=
  letI := Module.compHom Q.sections (algebraMap A (Cut g))
  ∃ V : Specializable P g d hd, Nonempty (Identification V Q)

variable {P g d hd Q}

theorem Slice.pullback [Algebra.Smooth ℂ A] (h : Slice P g d hd Q) :
    Pullback (project ℂ g) P Q := by
  let : Module A Q.sections := Module.compHom Q.sections (algebraMap A (Cut g))
  have : IsScalarTower A (Cut g) Q.sections := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨V,⟨H⟩⟩ := h
  exact ⟨H.change⟩

end Slice

end
end SharpPeriods.SpecializationModules
