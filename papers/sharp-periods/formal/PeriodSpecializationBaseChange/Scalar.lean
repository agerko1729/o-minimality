module

public import PeriodSpecializationBaseChange.Fields

@[expose] public section

/-!
# Étale transport of scalar filtrations
-/

namespace SharpPeriods.SpecializationBaseChange

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

/-!
## Pullback of stability, finite generation and operator identities
-/

section bc

open scoped Classical
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  (f : R →ₐ[ℂ] S) {g : R}

theorem pull_stable (h : f.toRingHom.FormallyEtale) {U : Submodule S (Jet S)}
    (hu : Stable (scalar S) (f g) U) : Stable (scalar R) g (pull f U) where
  t v hv := by change push f (target R g v) ∈ U;rw [← pushed_target];exact hu.t hv
  E v hv := by change push f (euler R g v) ∈ U;rw [← pushed_euler];exact hu.E hv
  fields d v hv := by
    obtain ⟨e,he⟩ := extends_field f g h d
    change push f (along (scalar R) g d v) ∈ U
    rw [← he]
    exact hu.fields e hv

theorem finite (h : f.toRingHom.FormallyEtale) {U : Submodule R (Jet R)}
    (hu : SpecializationRelative.Finite (scalar R) g U) :
    SpecializationRelative.Finite (scalar S) (f g) (expand f U) := by
  obtain ⟨s,hs,hg⟩ := hu
  refine ⟨s.image (push f),fun v hv => ?_,fun T hT h' => (pair _ _ _).mpr ?_⟩
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact lift f (hs _ hw)
  exact hg _ (pull_stable f h hT) (fun v hv => h' _ (Finset.mem_image_of_mem _ hv))

theorem mono : Monotone (expand f) :=
  fun _ _ h => Submodule.span_mono (image_mono h)

theorem move {U V : Submodule R (Jet R)} {u : Module.End R (Jet R)} {v : Module.End S (Jet S)}
    (h : ∀ x,v (push f x) = push f (u x)) (he : MapsTo u U V) :
    MapsTo v (expand f U) (expand f V) := by
  change expand f U ≤ (expand f V).comap v
  rw [pair]
  intro x hx
  change v (push f x) ∈ expand f V
  rw [h]
  exact lift f (he hx)

theorem image {U : Submodule R (Jet R)} {u : Module.End R (Jet R)} {v : Module.End S (Jet S)}
    (h : ∀ x,v (push f x) = push f (u x)) : (expand f U).map v = expand f (U.map u) := by
  apply le_antisymm
  · exact Submodule.map_le_iff_le_comap.mpr (move f h (fun x hx => ⟨x,hx,rfl⟩))
  rw [pair]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨push f x,lift f hx,h _⟩

theorem stable [Algebra.Smooth ℂ R] {U : Submodule R (Jet R)} (h : Stable (scalar R) g U) :
    Stable (scalar S) (f g) (expand f U) := by
  refine ⟨move f (pushed_target f g) h.t,move f (pushed_euler f g) h.E,fun d v hv => ?_⟩
  let V := expand f U
  obtain ⟨n,δ,c,hc⟩ := fields_push f g d
  change v ∈ Submodule.span S _ at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    rw [hc]
    exact V.sum_mem fun i _ => V.smul_mem _ (lift _ (h.fields _ hw))
  | zero => rw [map_zero];exact V.zero_mem
  | add _ _ _ _ a b => rw [map_add];exact V.add_mem a b
  | smul _ _ hw a => rw [leibniz];exact V.add_mem (V.smul_mem _ hw) (V.smul_mem _ a)

end bc

/-!
## Étale transport of scalar filtrations
-/

section bd

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  (f : R →ₐ[ℂ] S) {g : R} (A : KM (scalar R) g)

theorem single (j : ℕ) (x : R) : push f (Finsupp.single j x) = Finsupp.single j (f x) :=
  Finsupp.mapRange_single (hf := f.map_zero)

theorem exhaustive (v : Jet S) : ∃ a,v ∈ expand f (A.V a) := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨min a b,(expand f _).add_mem (mono f (A.decreasing (min_le_left ..)) ha)
      (mono f (A.decreasing (min_le_right ..)) hb)⟩
  | single j c =>
    obtain ⟨a,ha⟩ := A.exhaustive (Finsupp.single j 1)
    refine ⟨a,?_⟩
    simpa [single] using (expand f (A.V a)).smul_mem c (lift f ha)

theorem uniform (h : Uniform A) (a : ℚ) :
    ∃ (b : ℚ) (k : ℕ),a < b ∧ MapsTo (step S (f g) a ^ k) (expand f (A.V a)) (expand f (A.V b)) := by
  obtain ⟨b,k,hb,he⟩ := h a
  exact ⟨b,k,hb,move f (pushed_nil f g a k) he⟩

variable [Algebra.Smooth ℂ R] (he : f.toRingHom.FormallyEtale) (h : Uniform A)
def extend : KM (scalar S) (f g) where
  V a := expand f (A.V a)
  decreasing _ _ k := mono f (A.decreasing k)
  exhaustive := exhaustive f A
  m := A.m
  pos := A.pos
  grid j a k := mono f (A.grid j a k)
  coherent a := finite f he (A.coherent a)
  stable a := stable f (A.stable a)
  x a := move f (pushed_target f g) (A.x a)
  d a := move f (pushed_up f) (A.d a)
  positive a ha := by rw [image f (pushed_target f g)];exact mono f (A.positive a ha)
  nil a v hv := by
    obtain ⟨b,k,hb,hk⟩ := uniform f A h a
    exact ⟨b,k,hb,hk hv⟩

theorem uniform_extend : Uniform (extend f A he h) := uniform f A h

include he h in
theorem agrees {t : S} (ht : f g = t) (B : KM (scalar S) t) (a : ℚ) :
    expand f (A.V a) = B.V a := by
  subst t
  exact congrFun (unique (extend f A he h) B) a

end bd

end
end SharpPeriods.SpecializationBaseChange
