module

public import PeriodSpecializationCycles.Arrow

@[expose] public section

/-!
# The variation cokernel has the pullback connection
-/

namespace SharpPeriods.SpecializationCycles

open SharpPeriods.Lattice SpecializationEtale SpecializationModules SpecializationExact

set_option autoImplicit false

noncomputable section

/-!
## Transport along two quotient maps with the same kernel
-/

section Lift

open Function

variable {A M N T : Type} [CommRing A] [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
  [Module A M] [Module A N] [Module A T] {f : M →ₗ[A] N} {g : M →ₗ[A] T}
  (hf : Surjective f) (hg : Surjective g) (h : f.ker = g.ker)

/-- Identify two targets using their common presentation. -/
def projectEquiv : N ≃ₗ[A] T := by
  let L := LinearMap.liftOfSurjective hf ⟨g,h.le⟩
  have he : ∀ x, L (f x) = g x := fun _ => LinearMap.equivOfSurjective_apply hf h.le
  refine LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := hf y
    rw [he,← LinearMap.mem_ker,← h] at hy
    exact hy
  · intro t
    obtain ⟨x,rfl⟩ := hg t
    exact ⟨f x,he x⟩

theorem projectEquiv_apply (x : M) : projectEquiv hf hg h (f x) = g x :=
  LinearMap.equivOfSurjective_apply hf h.le

end Lift

/-!
## The cokernel of the variation has the underlying module of tensor restriction
-/

section Quot

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A}
    {g : A} {d : Derivation ℂ A A} {hd : d g = 1} {V : Specializable P g d hd}

  {Y Z Q : Differential (Cut g)} (W : Diagonal V Y Z) (H : Cokernel W.var Q)

namespace Cokernel

def project : stage V.graph 1 →ₗ[A] Q.sections :=
  (H.p.map.restrictScalars A).comp W.near.equiv.toLinearMap

theorem onto : Function.Surjective (H.project W) := H.surjective.comp W.near.equiv.surjective

theorem kills : (H.project W).ker = (variation V.graph).range := by
  ext x
  change W.near.equiv x ∈ H.p.map.ker ↔ x ∈ _
  rw [H.kernel]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := W.van.equiv.surjective y
    exact ⟨z,W.near.equiv.injective ((W.var_stage z).symm.trans hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨W.van.equiv y,W.var_stage y⟩

def equiv : (P.sections ⧸ multiples (P.euler g d hd)) ≃ₗ[A] Q.sections :=
  projectEquiv (quotient_surj V.graph V.strict V.below) (H.onto W)
    ((quotient_ker V.graph V.strict V.below).trans (H.kills W).symm)

theorem equiv_apply (x : stage V.graph 1) : H.equiv W (quotient V.graph V.strict x) = H.project W x :=
  projectEquiv_apply _ _ _ x

def compare : P.sections →ₗ[A] Q.sections :=
  (H.equiv W).toLinearMap.comp (multiples (P.euler g d hd)).mkQ

theorem compare_surj : Function.Surjective (H.compare W) :=
  (H.equiv W).surjective.comp (multiples (P.euler g d hd)).mkQ_surjective

theorem compare_ker : (H.compare W).ker = lower ⊤ g := by
  ext x
  change H.equiv W ((multiples (P.euler g d hd)).mkQ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (H.equiv W).injective]
  exact Submodule.Quotient.mk_eq_zero _

end Cokernel

end Quot

/-!
## The variation cokernel has the pullback connection
-/

section Compare

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : Differential A}
    {g : A} {d : Derivation ℂ A A} {hd : d g = 1} {V : Specializable P g d hd}

  {Y Z Q : Differential (Cut g)} (W : Diagonal V Y Z) (H : Cokernel W.var Q)

namespace Cokernel

theorem related (u : Derivation ℂ A A) (hu : u g = 0) (v : Derivation ℂ (Cut g) (Cut g))
    (hv : ∀ x, SpecializationEtale.project ℂ g (u x) = v (SpecializationEtale.project ℂ g x))
    (x : P.sections) : H.compare W (P.connection.apply u x) = Q.connection.apply v (H.compare W x) := by
  let D := P.connection.apply u
  let t := V.tangent u hu
  have ht : ∀ x, D ((P.euler g d hd).t • x) = (P.euler g d hd).t • D x := commutes u hu
  let a := (multiples (P.euler g d hd)).mkQ x
  change H.equiv W (actQuotient D ht a) = Q.connection.apply v (H.equiv W a)
  obtain ⟨z,hz⟩ := quotient_surj V.graph V.strict V.below a
  rw [← hz,← horizontal_quotient V.graph V.strict D t ht,equiv_apply,equiv_apply]
  change H.p.map (W.near.equiv (action V.graph 1 _ _ z)) = Q.connection.apply v (H.p.map (W.near.equiv z))
  rw [W.near.acts u hu v hv,H.p.horizontal]

def change [Algebra.Smooth ℂ A] : Change P Q where
  map := H.compare W
  base := base_of_reduction g (H.compare W) (H.compare_surj W) (H.compare_ker W).le
  horizontal x n s w h v := by
    obtain ⟨u,hu,hv⟩ := lift_field g d hd v
    rw [← H.related W u hu v hv,h u,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,← IsScalarTower.algebraMap_smul (Cut g)]
    exact congrArg (· • H.compare W (w i)) (hv (s i))

include W H in
theorem pullback [Algebra.Smooth ℂ A] : Pullback (SpecializationEtale.project ℂ g) P Q :=
  ⟨H.change W⟩

end Cokernel

end Compare

end
end SharpPeriods.SpecializationCycles
