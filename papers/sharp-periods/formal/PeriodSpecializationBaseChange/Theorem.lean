module

public import PeriodSpecializationBaseChange.Scalar

@[expose] public section

/-!
# Strict compatibility on formally étale changes of coordinates
-/

namespace SharpPeriods.SpecializationBaseChange

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

/-!
## Étale changes of coefficients on coherent connections
-/

section be

variable {R S M N : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {f : R →ₐ[ℂ] S} (p : M →ₛₗ[f.toRingHom] N)

def transport : Jet M →ₛₗ[f.toRingHom] Jet N := Finsupp.mapRange.linearMap p

theorem transported (m : M) (v : Jet R) : transport p (copy m v) = copy (p m) (push f v) :=
  Finsupp.ext fun _ => p.map_smulₛₗ _ _

def change (U : Submodule R (Jet M)) := Submodule.span S (transport p '' (U : Set (Jet M)))

variable {g : R} {t : S} (A : KM (scalar R) g) (B : KM (scalar S) t) (a : ℚ)
theorem respects (h : expand f (A.V a) ≤ B.V a) : change p (tensor M A a) ≤ tensor N B a := by
  rw [change,Submodule.span_le,image_subset_iff]
  change tensor M A a ≤ (tensor N B a).comap (transport p)
  refine iSup_le fun m => ?_
  rintro _ ⟨v,hv,rfl⟩
  rw [Submodule.mem_comap,transported]
  exact into B _ (h (lift f hv))

theorem spans (h : expand f (A.V a) = B.V a) (hp : Submodule.span S (range p) = ⊤) :
    change p (tensor M A a) = tensor N B a := by
  apply le_antisymm (respects p A B a h.le)
  refine iSup_le fun n => ?_
  rintro _ ⟨w,hw,rfl⟩
  let U := change p (tensor M A a)
  have hi (m : M) : B.V a ≤ U.comap (copy (p m)) := by
    rw [← h,pair]
    intro v hv
    exact Submodule.subset_span ⟨copy m v,into A m hv,transported p m v⟩
  have hh : ⊤ ≤ U.comap (multiplyRight w) := by
    rw [← hp,Submodule.span_le]
    rintro _ ⟨m,rfl⟩
    exact hi m hw
  exact hh (Submodule.mem_top (x := n))

variable [Algebra.Smooth ℂ R] [Module.Finite R M] [Module.Finite S N]
variable {F : FormalConnection.Flat R M} {G : FormalConnection.Flat S N} (U : KM F g) (V : KM G t)

theorem natural (h : Uniform A) (he : f.toRingHom.FormallyEtale) (ht : f g = t) :
    change p (U.V a) ≤ V.V a ∧ (Submodule.span S (range p)=⊤ → change p (U.V a) = V.V a) := by
  subst t
  let C := extend f A he h
  rw [from_scalar U A h, from_scalar V C (uniform_extend f A he h)]
  exact ⟨respects p A C a le_rfl,spans p A C a rfl⟩

end be

/-!
## Strict compatibility on formally étale changes of coordinates
-/

section bf

structure Claims : Prop where
  relative : SpecializationRelative.Claims
  etale : ∀ {R S M N : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra.Smooth ℂ R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module S N] [Module.Finite S N]
    (f : R →ₐ[ℂ] S) (p : M →ₛₗ[f.toRingHom] N) (g : R) (A : KM (scalar R) g),
    f.toRingHom.FormallyEtale → Uniform A →
    ∀ (F : FormalConnection.Flat R M) (G : FormalConnection.Flat S N)
      (U : KM F g) (V : KM G (f g)) (a : ℚ),
      change p (U.V a) ≤ V.V a ∧ (Submodule.span S (range p)=⊤ → change p (U.V a) = V.V a)

theorem verified : Claims where
  relative := SpecializationRelative.verified
  etale _ p _ A he h _ _ U V a := natural p A a U V h he rfl

end bf

end
end SharpPeriods.SpecializationBaseChange
