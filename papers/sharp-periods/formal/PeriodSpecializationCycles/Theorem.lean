module

public import PeriodSpecializationCycles.Cokernel

@[expose] public section

/-!
# Both principal restriction modules with their algebraic connections
-/

namespace SharpPeriods.SpecializationCycles

open SharpPeriods.Lattice SpecializationEtale SpecializationModules SpecializationExact

set_option autoImplicit false

noncomputable section

/-!
## An isomorphism between two copies of a submodule
-/

section Embed

open Function

variable {A M N T : Type} [CommRing A] [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
  [Module A M] [Module A N] [Module A T] {f : M →ₗ[A] T} {g : N →ₗ[A] T}
  (hf : Injective f) (hg : Injective g) (h : f.range = g.range)

def embedEquiv : M ≃ₗ[A] N :=
  (LinearEquiv.ofInjective f hf).trans ((LinearEquiv.ofEq _ _ h).trans (LinearEquiv.ofInjective g hg).symm)

theorem embedEquiv_apply (x : M) : g (embedEquiv hf hg h x) = f x := by
  let y := LinearEquiv.ofEq _ _ h (LinearEquiv.ofInjective f hf x)
  change g ((LinearEquiv.ofInjective g hg).symm y) = y.val
  exact congrArg Subtype.val ((LinearEquiv.ofInjective g hg).apply_symm_apply y)

end Embed

/-!
## The variation kernel is the underlying supported module
-/

section Kernel

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A}
    {g : A} {d : Derivation ℂ A A} {hd : d g = 1} {V : Specializable P g d hd}

  {Y Z Q : Differential (Cut g)} (W : Diagonal V Y Z) (H : Kernel W.var Q)

namespace Kernel

def embed : Q.sections →ₗ[A] stage V.graph 0 :=
  W.van.equiv.symm.toLinearMap.comp (H.i.map.restrictScalars A)

theorem mono : Function.Injective (H.embed W) := W.van.equiv.symm.injective.comp H.injective

theorem image : (H.embed W).range = (variation V.graph).ker := by
  ext x
  have he : x ∈ (H.embed W).range ↔ W.van.equiv x ∈ H.i.map.range :=
    exists_congr (fun _ => W.van.equiv.symm_apply_eq)
  rw [he,H.range,LinearMap.mem_ker,W.var_stage,map_eq_zero_iff _ W.near.equiv.injective]
  rfl

variable [IsNoetherianRing A]

def equiv : killed (P.euler g d hd) ≃ₗ[A] Q.sections :=
  embedEquiv (SpecializationExact.injective V.graph V.strict V.below) (H.mono W)
    ((inject_range V.graph V.strict V.below).trans (H.image W).symm)

theorem equiv_apply (x : killed (P.euler g d hd)) :
    H.i.map (H.equiv W x) = W.van.equiv (inject V.graph V.strict V.below x) := by
  rw [← W.van.equiv.symm_apply_eq]
  exact embedEquiv_apply (SpecializationExact.injective V.graph V.strict V.below) (H.mono W)
    ((inject_range V.graph V.strict V.below).trans (H.image W).symm) x

end Kernel

end Kernel

/-!
## Differential action on the kernel of a principal restriction
-/

section Tor

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A}
    {g : A} {d : Derivation ℂ A A} {hd : d g = 1} {V : Specializable P g d hd}

  {Y Z Q : Differential (Cut g)} (W : Diagonal V Y Z) (H : Kernel W.var Q)

/-- Differential identification of the sections killed by the equation. -/
structure TorOne (P : Differential A) (g : A) (Q : Differential (Cut g)) where
  i : Q.sections →ₗ[A] P.sections
  injective : Function.Injective i
  range : i.range = LinearMap.ker (g • (LinearMap.id : P.sections →ₗ[A] P.sections))
  horizontal : ∀ (u : Derivation ℂ A A), u g = 0 → ∀ (v : Derivation ℂ (Cut g) (Cut g)),
    (∀ x, project ℂ g (u x) = v (project ℂ g x)) → ∀ y, i (Q.connection.apply v y) = P.connection.apply u (i y)

namespace Kernel
variable [IsNoetherianRing A]

theorem related (u : Derivation ℂ A A) (hu : u g = 0) (v : Derivation ℂ (Cut g) (Cut g))
    (hv : ∀ x, project ℂ g (u x) = v (project ℂ g x))
    (x : killed (P.euler g d hd)) :
    H.equiv W (actKernel (E := P.euler g d hd) (P.connection.apply u) (commutes u hu) x) =
      Q.connection.apply v (H.equiv W x) := by
  apply H.injective
  rw [equiv_apply,horizontal_inject V.graph V.strict V.below _ (V.tangent u hu),
    W.van.acts u hu v hv,H.i.horizontal,equiv_apply]

def tor : TorOne P g Q where
  i := (killed (P.euler g d hd)).subtype.comp (H.equiv W).symm.toLinearMap
  injective := Subtype.val_injective.comp (H.equiv W).symm.injective
  range := by
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_subtype_top]
    rfl
  horizontal u hu v hv y := by
    obtain ⟨x,rfl⟩ := (H.equiv W).surjective y
    change ((H.equiv W).symm (Q.connection.apply v (H.equiv W x))).val =
      P.connection.apply u ((H.equiv W).symm (H.equiv W x)).val
    rw [← H.related W u hu v hv,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    rfl

end Kernel

end Tor

/-!
## Both principal restriction modules with their algebraic connections
-/

section Proof

structure Claims : Prop where
  comparison : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (P : Differential A) (g : A) (d : Derivation ℂ A A) (hd : d g = 1)
    (V : Specializable P g d hd) (Y Z : Differential (Cut g)) (W : Diagonal V Y Z),
      (∀ v x, W.var (Y.connection.apply v x) = Z.connection.apply v (W.var x)) ∧
      (∀ Q, Cokernel W.var Q → Pullback (project ℂ g) P Q) ∧
      (∀ Q, Kernel W.var Q → Nonempty (TorOne P g Q))

theorem verified : Claims where
  comparison A _ _ _ _ _ _ _ _ _ _ W := by
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
    exact ⟨W.horizontal,fun _ h => h.pullback W,fun _ h => ⟨h.tor W⟩⟩

end Proof

end
end SharpPeriods.SpecializationCycles
