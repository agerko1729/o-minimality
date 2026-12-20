module

public import PeriodSpecializationPush.Extract

@[expose] public section

/-!
# Arithmeticity of coordinate pushforwards and coordinate restrictions
-/

namespace SharpPeriods.SpecializationPush

open Function AlgebraicBundleGrowth SpecializationCenter

set_option autoImplicit false

noncomputable section

/-!
## Finite horizontal models in the cokernel of a Weyl coordinate
-/

section pOutput

open scoped Classical

namespace Axis
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {n : ℕ}
  {P : Weyl K (n+1) M} {D : Module.End K M} (A : Axis P D) {Q : Weyl K n N} (f : M →ₗ[K] N)
  (hf : AlgebraicBundlePush.Linear P.tail Q f) (hz : D.range ≤ f.ker)

include hz in
theorem euler (R : Subring K) (v : M) : f ((A.pair R).E v) = -(f v) := by
  have hd : f (D (A.X v)) = 0 := hz ⟨_,rfl⟩
  have he := congrArg f ((A.pair R).d_x v)
  rw [map_add] at he
  exact eq_neg_of_add_eq_zero_left (he.symm.trans hd)

include hf hz in
theorem output (J : Model P) (v : M) : ∃ L : Model Q, ∀ w ∈ A.layer J v, f w ∈ L.L := by
  obtain ⟨c,_,hc⟩ := A.layer_finite J v
  let T := hull Q J.R (c.image f)
  refine ⟨model Q J.R J.generated (c.image f),?_⟩
  change A.layer J v ≤ T.comap (f.restrictScalars J.R)
  refine hc _ ?_ (fun w hw => mem_hull Q J.R _ (Finset.mem_image.mpr ⟨w,hw,rfl⟩))
  rintro g (rfl | ⟨i,rfl⟩) w hw
  · change f ((A.pair J.R).E w) ∈ T
    rw [A.euler f hz]
    exact T.neg_mem hw
  · change f (P.tail.action i w) ∈ T
    rw [← hf]
    exact stable_hull Q J.R _ i _ hw

include A hf hz in
theorem push (hs : Surjective f) (h : Criterion P) : Criterion Q := by
  intro e
  obtain ⟨r⟩ := relation P e A.x h
  obtain ⟨s⟩ := relation P e A.d h
  obtain ⟨k,hk⟩ := A.conic r s
  refine ⟨A.term r s,k,A.nonzero r s,hk,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := hs v
  obtain ⟨J,hj⟩ := A.divisible r s w
  obtain ⟨L,hl⟩ := A.output f hf hz J w
  refine ⟨L,hj.mono fun p ht hpr => ?_⟩
  obtain ⟨u,hu,he⟩ := ht hpr
  have h₁ := hz he
  rw [LinearMap.mem_ker,map_sub,map_nsmul,sub_eq_zero] at h₁
  exact ⟨f u,hl _ hu,(compose f hf _ _ _).trans h₁⟩

end Axis

end pOutput

/-!
## Arithmeticity of coordinate pushforwards and coordinate restrictions
-/

section pCoker

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

theorem Axis.cokernel {D : Module.End K M} (A : Axis P D) (hi : P.tail.Invariant D) (h : Criterion P) :
    Criterion (P.tail.quotient D.range (P.tail.invariant_range D hi)) :=
  A.push D.range.mkQ (P.tail.act_quotient _ _) (by rw [Submodule.ker_mkQ]) D.range.mkQ_surjective h

theorem cokernel (h : Criterion P) : Criterion P.cokernel :=
  Axis.cokernel P (integration P) P.invariant h

theorem restrict_coker (h : Criterion P) (hp : P.tail.Invariant (P.x 0)) :
    Criterion (P.tail.quotient (P.x 0).range (P.tail.invariant_range _ hp)) :=
  Axis.cokernel P (restriction P) hp h

end pCoker

end
end SharpPeriods.SpecializationPush
