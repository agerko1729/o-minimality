module

public import PeriodSpecializationExact.Theorem
public import PeriodSpecializationModules.Theorem

@[expose] public section

/-!
# Kernels and cokernels on the underlying differential modules
-/

namespace SharpPeriods.SpecializationCycles

open SharpPeriods.Lattice SpecializationEtale SpecializationModules SpecializationExact

set_option autoImplicit false

noncomputable section

/-!
## Differential modules over the hypersurface and their cycle representatives
-/

section Action

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A}
    {g : A} {d : Derivation ℂ A A} {hd : d g = 1} (V : Specializable P g d hd)

scoped instance cutModule (Q : Differential (Cut g)) : Module A Q.sections :=
  Module.compHom Q.sections (algebraMap A (Cut g))

scoped instance cutTower (Q : Differential (Cut g)) : IsScalarTower A (Cut g) Q.sections :=
  .of_algebraMap_smul fun _ _ => rfl

/-- The chart representation of a supported graph grade, with
the covariant action of the tangent vector fields. -/
structure Represent (a : ℚ) (Q : Differential (Cut g)) where
  equiv : stage V.graph a ≃ₗ[A] Q.sections
  acts : ∀ (u : Derivation ℂ A A) (hu : u g = 0) (v : Derivation ℂ (Cut g) (Cut g)),
    (∀ x, project ℂ g (u x) = v (project ℂ g x)) → ∀ y,
    equiv (action V.graph a (P.connection.apply u) (V.tangent u hu) y) = Q.connection.apply v (equiv y)

theorem ordinary [Module.Finite A P.sections] {Q : Differential (Cut g)}
    (H : Represent V 1 Q) : Slice P g d hd Q := by
  refine ⟨V,⟨⟨H.equiv,?_⟩⟩⟩
  exact H.acts

theorem commutes (u : Derivation ℂ A A) (h : u g = 0) (x : P.sections) :
    P.connection.apply u (g • x) = g • P.connection.apply u x := by
  rw [P.connection.leibniz,h,zero_smul,zero_add]

end Action

/-!
## Variation is a horizontal morphism between the two supported modules
-/

section Var

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A}
    {g : A} {d : Derivation ℂ A A} {hd : d g = 1} (V : Specializable P g d hd)

structure Diagonal (Y Z : Differential (Cut g)) where
  van : Represent V 0 Y
  near : Represent V 1 Z

namespace Diagonal

variable {V} {Y Z : Differential (Cut g)} (W : Diagonal V Y Z)

def morphism : Y.sections →ₗ[A] Z.sections :=
  W.near.equiv.toLinearMap.comp ((variation V.graph).comp W.van.equiv.symm.toLinearMap)

def var : Y.sections →ₗ[Cut g] Z.sections where
  toFun := W.morphism
  map_add' := map_add _
  map_smul' a x := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact W.morphism.map_smul b x

theorem var_stage (x : stage V.graph 0) : W.var (W.van.equiv x) = W.near.equiv (variation V.graph x) := by
  change W.near.equiv (variation V.graph (W.van.equiv.symm (W.van.equiv x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem horizontal [Algebra.Smooth ℂ A] (v : Derivation ℂ (Cut g) (Cut g)) (x : Y.sections) :
    W.var (Y.connection.apply v x) = Z.connection.apply v (W.var x) := by
  obtain ⟨u,hu,he⟩ := lift_field g d hd v
  obtain ⟨y,rfl⟩ := W.van.equiv.surjective x
  rw [← W.van.acts u hu v he,var_stage,var_stage,← W.near.acts u hu v he]
  exact congrArg W.near.equiv (horizontal_variation V.graph _ (V.tangent u hu) (commutes u hu) y)

end Diagonal

end Var

/-!
## Kernels and cokernels on the underlying differential modules
-/

section Exact

variable {A : Type} [CommRing A] [Algebra ℂ A] (P Q : Differential A)

structure Arrow where
  map : P.sections →ₗ[A] Q.sections
  horizontal : ∀ v x, map (P.connection.apply v x) = Q.connection.apply v (map x)

variable {P Q}

/-- A kernel on underlying differential modules. -/
structure Kernel (f : P.sections →ₗ[A] Q.sections) (T : Differential A) where
  i : Arrow T P
  injective : Function.Injective i.map
  range : i.map.range = f.ker

/-- A cokernel on underlying differential modules. -/
structure Cokernel (f : P.sections →ₗ[A] Q.sections) (T : Differential A) where
  p : Arrow Q T
  surjective : Function.Surjective p.map
  kernel : p.map.ker = f.range

variable {g : A} {d : Derivation ℂ A A} {hd : d g = 1} {V : Specializable P g d hd}
  {Y Z : Differential (Cut g)} (W : Diagonal V Y Z)

def Diagonal.arrow [Algebra.Smooth ℂ A] : Arrow Y Z := ⟨W.var,W.horizontal⟩

end Exact

end
end SharpPeriods.SpecializationCycles
