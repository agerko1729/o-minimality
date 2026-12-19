module

public import PeriodAffineRings.AffineMaps
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Topology on complex points

Use pointwise convergence on all algebra elements.
On finite-type algebras this is the Euclidean
topology in any finite set of generators.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set Topology
open scoped Classical

namespace SharpPeriods.AffineRings

variable {A B Y : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [TopologicalSpace Y]

scoped instance pointTopology : TopologicalSpace (A →ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced (fun p : A →ₐ[ℂ] ℂ => (p : A → ℂ)) inferInstance

abbrev Point (A : Type) [CommRing A] [Algebra ℂ A] := A →ₐ[ℂ] ℂ

def V (I : Ideal A) : Set (Point A) := {x | I ≤ RingHom.ker x.toRingHom}

theorem character_embedding : IsEmbedding (fun p : Point A => (p : A → ℂ)) :=
  ⟨⟨rfl⟩,DFunLike.coe_injective⟩

theorem continuous_iff (g : Y → Point A) : Continuous g ↔ ∀ b, Continuous (fun x => g x b) :=
  character_embedding.continuous_iff.trans continuous_pi_iff

theorem continuous_eval (b : A) : Continuous (fun p : Point A => p b) :=
  (continuous_iff id).mp continuous_id b

theorem continuous_pre (u : A →ₐ[ℂ] B) : Continuous (fun p : Point B => p.comp u) :=
  (continuous_iff _).mpr (fun a => continuous_eval (u a))

theorem closed (I : Ideal A) : IsClosed (V I) := by
  rw [show V I = ⋂ b : I, {p : Point A | p b = 0} by ext p; simp [V,IsConcreteLE.le_iff]]
  exact isClosed_iInter (fun b => isClosed_eq (continuous_eval _) continuous_const)

theorem pre_mem {I : Ideal A} {J : Ideal B} (u : A →ₐ[ℂ] B) (h : I ≤ J.comap u)
    {p : Point B} (hp : p ∈ V J) : p.comp u ∈ V I := fun _ ha => hp (h ha)

def restrict {I : Ideal A} {J : Ideal B} (u : A →ₐ[ℂ] B) (h : I ≤ J.comap u) : C(V J,V I) :=
  ⟨fun p => ⟨p.val.comp u,pre_mem u h p.2⟩,((continuous_pre u).comp continuous_subtype_val).subtype_mk _⟩

namespace Affine

variable (E : Affine A) (I : Ideal A)

theorem continuous_store : Continuous E.store := by
  refine continuous_pi fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [store,encode,Fin.append_left,Function.comp_apply]
    exact Complex.continuous_re.comp (continuous_eval (E.gen i))
  | right i =>
    simp only [store,encode,Fin.append_right,Function.comp_apply]
    exact Complex.continuous_im.comp (continuous_eval (E.gen i))

theorem point_mem {x : E.Ambient} (hx : x ∈ E.locus I) : E.point hx ∈ V I :=
  fun b hb => (E.point_value hx b).trans (E.vanishes hx hb)

theorem continuous_point : Continuous (fun x : E.locus I => E.point x.2) :=
  (continuous_iff _).mpr fun b => by
    simp only [point_value]
    exact (E.polynomial b).smooth.continuous.comp continuous_subtype_val

def homeo : V I ≃ₜ E.locus I where
  toFun x := ⟨E.store x.val,E.store_mem x.2⟩
  invFun x := ⟨E.point x.2,E.point_mem I x.2⟩
  left_inv x := Subtype.ext (E.injective (E.store_point (E.store_mem x.2)))
  right_inv x := Subtype.ext (E.store_point x.2)
  continuous_toFun := (E.continuous_store.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (E.continuous_point I).subtype_mk _

end Affine
end SharpPeriods.AffineRings

end

/-!
## Complex points of a quotient

A surjection of complex algebras induces a
homeomorphism onto the zero locus of the kernel.
-/

noncomputable section

set_option autoImplicit false

open Set Topology
open scoped Classical

namespace SharpPeriods.AffineRings

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (I : Ideal A) (f : A →ₐ[ℂ] B) (hf : Function.Surjective f) (hk : I = RingHom.ker f.toRingHom)

def factor (x : V I) : Point B :=
  AlgHom.liftOfSurjective f hf x.val (hk ▸ x.2)

theorem factor_eq (x : V I) (b : A) : factor I f hf hk x (f b) = x.val b :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

theorem continuous_factor : Continuous (factor I f hf hk) := by
  apply (continuous_iff _).mpr
  rintro b
  obtain ⟨a,rfl⟩ := hf b
  simp only [factor_eq]
  exact (continuous_eval a).comp continuous_subtype_val

include hk in
theorem factors (u : Point B) : u.comp f ∈ V I := by
  intro b hb
  have he : f b = 0 := show b ∈ RingHom.ker f.toRingHom from hk ▸ hb
  change u (f b) = 0
  rw [he,map_zero]

def surjHomeo : Point B ≃ₜ V I where
  toFun x := ⟨x.comp f,factors I f hk x⟩
  invFun := factor I f hf hk
  left_inv x := by
    refine AlgHom.ext fun b => ?_
    obtain ⟨a,rfl⟩ := hf b
    exact factor_eq _ _ _ _ _ _
  right_inv x := Subtype.ext (AlgHom.ext (factor_eq I f hf hk x))
  continuous_toFun := (continuous_pre f).subtype_mk _
  continuous_invFun := continuous_factor I f hf hk

def quotientHomeo : Point (A ⧸ I) ≃ₜ V I :=
  surjHomeo I (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective (Ideal.mk_ker).symm

end SharpPeriods.AffineRings

end

/-!
## Changing an ambient affine embedding

A surjection preserves the topology of every
closed locus defined by pullback of an ideal.
-/

noncomputable section

set_option autoImplicit false

open Set Topology
open scoped Classical

namespace SharpPeriods.AffineRings

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (hf : Function.Surjective f) (J : Ideal B)

theorem zeroKernel (x : V (J.comap f)) : x.val ∈ V (RingHom.ker f.toRingHom) := by
  intro b hb
  apply x.2
  change f b ∈ J
  rw [show f b = 0 from hb]
  exact J.zero_mem

def retractPoint (x : V (J.comap f)) : V J :=
  ⟨factor _ f hf rfl ⟨x.val,zeroKernel f J x⟩,by
    intro b hb
    obtain ⟨a,rfl⟩ := hf b
    exact (factor_eq _ f hf rfl _ _).trans (x.2 hb)⟩

def onLocus : V J ≃ₜ V (J.comap f) where
  toFun := restrict f le_rfl
  invFun := retractPoint f hf J
  left_inv x := by
    apply Subtype.ext
    refine AlgHom.ext fun b => ?_
    obtain ⟨a,rfl⟩ := hf b
    exact factor_eq _ f hf rfl _ _
  right_inv x := Subtype.ext (AlgHom.ext (factor_eq _ f hf rfl _))
  continuous_toFun := (restrict f le_rfl).continuous
  continuous_invFun := ((continuous_factor _ f hf rfl).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

end SharpPeriods.AffineRings