module

public import PeriodSpecializationEtale.Face
public import Mathlib.RingTheory.Unramified.Finite

@[expose] public section

/-!
# A section of an unramified affine morphism is a principal open immersion
-/

namespace SharpPeriods.SpecializationEtale

open KaehlerDifferential Function

set_option autoImplicit false

noncomputable section

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Between affine schemes the map on coordinate rings is a principal
open immersion in the opposite direction. -/
def Principal (f : A →ₐ[k] B) : Prop :=
  letI := f.toRingHom.toAlgebra
  ∃ x : A, IsLocalization.Away x B

theorem principal_section [Algebra.EssFiniteType k A] [Algebra.FormallyUnramified k A]
    (f : A →ₐ[k] k) : Principal f := by
  let : Algebra A k := f.toRingHom.toAlgebra
  have : IsScalarTower k A k := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : Module.Projective A k := Algebra.FormallyUnramified.projective_of_restrictScalars k A k
  let F := Algebra.linearMap A k
  have hu : Surjective F := fun x => ⟨algebraMap k A x,f.commutes x⟩
  obtain ⟨s,hs⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hu)
  let e := s 1
  have he : algebraMap A k e = 1 := DFunLike.congr_fun hs 1
  have hz (x : A) : e*x = s (algebraMap A k x) := by
    rw [mul_comm,← smul_eq_mul,← map_smul,Algebra.smul_def,mul_one]
  refine ⟨e,(isLocalization_iff (Submonoid.powers e) k).mpr ⟨?_,?_,?_⟩⟩
  · intro z
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp z.prop
    rw [← hn,map_pow,he,one_pow]
    exact isUnit_one
  · intro z
    obtain ⟨y,hy⟩ := hu z
    exact ⟨⟨y,1⟩,by rw [Submonoid.coe_one,map_one,mul_one]; exact hy.symm⟩
  · intro x y hh
    exact ⟨⟨e,Submonoid.mem_powers e⟩,by change e*x=e*y; rw [hz,hh,hz]⟩

theorem Frame.terminal [Algebra.Smooth k A] (F : Frame k A (Fin 0)) (f : A →ₐ[k] k) :
    Principal f := by
  have : Algebra.FormallyUnramified k A :=
    ⟨⟨fun x y => F.basis.repr.injective (Finsupp.ext fun i => Fin.elim0 i)⟩⟩
  exact principal_section f

end
end SharpPeriods.SpecializationEtale
