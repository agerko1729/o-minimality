module

public import PeriodAlgebraicBundleResidue
public import PeriodSpecializationPush.Cokernel

@[expose] public section

/-! # Simultaneous projection and restriction of integral Weyl modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth SpecializationCenter
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {n : ℕ}

structure Regular (P : Weyl K n M) : Prop where
  criterion : Criterion P
  holonomic : P.Holonomic

namespace Regular
variable {P : Weyl K n M} {Q : Weyl K n N}

theorem image (h : Regular P) (f : M →ₗ[K] N) (he : AlgebraicBundlePush.Linear P Q f)
    (hf : Surjective f) : Regular Q := by
  refine ⟨fun e => ?_,AlgebraicBundlePush.surjective he hf h.holonomic⟩
  obtain ⟨s,k,hs,hk,hv⟩ := h.criterion e
  refine ⟨s,k,hs,hk,fun v => ?_⟩
  obtain ⟨w,rfl⟩ := hf v
  obtain ⟨L,hL⟩ := hv w
  let S := model Q L.R L.generated (L.finite.choose.image f)
  have ht : ∀ u ∈ L.L, f u ∈ S.L := by
    change L.L ≤ (hull Q L.R _).comap (f.restrictScalars L.R)
    apply L.finite.choose_spec.2
    · intro i u hu
      change f (P.action i u) ∈ S.L
      rw [← he]
      exact S.stable _ _ hu
    · intro u hu
      exact mem_hull Q L.R _ (Finset.mem_image_of_mem _ hu)
  refine ⟨S,hL.mono fun p hp hpr => ?_⟩
  obtain ⟨u,hu,eq⟩ := hp hpr
  exact ⟨f u,ht _ hu,by rw [SpecializationPush.compose f he,eq,map_nsmul]⟩

variable [CharZero K] {P : Weyl K (n+1) M} {D : Module.End K M}

theorem eliminate (h : Regular P) (A : SpecializationPush.Axis P D) :
    Regular (P.tail.quotient D.range (P.tail.invariant_range _ A.fd)) := by
  refine ⟨A.cokernel P A.fd h.criterion,?_⟩
  obtain ⟨V,C,hV,hA,hC⟩ := h.holonomic
  refine ⟨V.push D.range.mkQ,Tower.directRate n C,hV.push _ D.range.mkQ_surjective,
    P.tail.acts_quotient _ _ (P.base_acts _ hA),?_⟩
  have hD : V.Steps 1 D := A.eq ▸ hA A.d
  have hX : V.Steps 1 (A.sign • P.action A.x) := fun k v hv =>
    (V.F _).toAddSubgroup.zsmul_mem (hA A.x k v hv) _
  exact Tower.cokernel_bound hD A.bracket hC hX

end Regular

def skip (n : ℕ) : (k : ℕ) → Fin n ↪ Fin (n+k)
  | 0 => Embedding.refl _
  | k+1 => (skip n k).trans (Fin.succEmb _)

theorem order {I : Type} [Fintype I] (f : Fin n ↪ I) :
    ∃ (k : ℕ) (e : I ≃ Fin (n+k)), ∀ i, e (f i) = skip n k i := by
  have hn : n ≤ Fintype.card I := by simpa using Fintype.card_le_of_injective f f.injective
  let k := Fintype.card I - n
  let e : I ≃ Fin (n+k) := Fintype.equivFinOfCardEq (by omega)
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (e ∘ f) (skip n k) (e.injective.comp f.injective) (skip n k).injective
  exact ⟨k,e.trans p,hp⟩


end SharpPeriods.AlgebraicBundleNode


end

/-! ## Actions that survive a finite sequence of axis eliminations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {n : ℕ} (Q : Weyl K n N)

structure Projection (k : ℕ) (P : Weyl K (n+k) M) (f : M →ₗ[K] N) : Prop where
  onto : Surjective f
  acts : AlgebraicBundlePush.Linear (P.base (skip n k)) Q f
  omitted : ∀ i ∉ range (skip n k), (∀ v, f (P.x i v) = 0) ∨ (∀ v, f (P.d i v) = 0)

namespace Projection
variable {Q} {k : ℕ} {P : Weyl K (n+(k+1)) M} {f : M →ₗ[K] N}

theorem first (h : Projection Q (k+1) P f) :
    ∃ (D : Module.End K M), Nonempty (SpecializationPush.Axis P D) ∧ D.range ≤ f.ker := by
  have h₀ : (0 : Fin (n+(k+1))) ∉ range (skip n (k+1)) := by
    rintro ⟨i,hi⟩
    exact Fin.succ_ne_zero _ hi
  rcases h.omitted 0 h₀ with hx|hd
  · refine ⟨_,⟨SpecializationPush.restriction P⟩,?_⟩
    rintro _ ⟨v,rfl⟩; exact hx v
  refine ⟨_,⟨SpecializationPush.integration P⟩,?_⟩
  rintro _ ⟨v,rfl⟩; exact hd v

theorem next (h : Projection Q (k+1) P f) {D : Module.End K M}
    (A : SpecializationPush.Axis P D) (hf : D.range ≤ f.ker) :
    Projection Q k (P.tail.quotient D.range (P.tail.invariant_range _ A.fd)) (D.range.liftQ f hf) := by
  constructor
  · intro y
    obtain ⟨x,rfl⟩ := h.onto y
    exact ⟨D.range.mkQ x,rfl⟩
  · intro i v
    obtain ⟨w,rfl⟩ := D.range.mkQ_surjective v
    rcases i with i|i
    · exact h.acts (.inl i) w
    · exact h.acts (.inr i) w
  intro i hi
  have ht : i.succ ∉ range (skip n (k+1)) := by
    rintro ⟨j,hj⟩
    exact hi ⟨j,Fin.succ_injective _ hj⟩
  rcases h.omitted i.succ ht with hx|hd
  · refine Or.inl fun v => ?_
    obtain ⟨w,rfl⟩ := D.range.mkQ_surjective v
    exact hx w
  refine Or.inr fun v => ?_
  obtain ⟨w,rfl⟩ := D.range.mkQ_surjective v
  exact hd w

theorem regular [CharZero K] {k : ℕ} {W : Weyl K (n+k) M}
    (h : Projection Q k W f) (hw : Regular W) : Regular Q := by
  induction k generalizing M with
  | zero => exact hw.image f (by rintro (i|i) <;> exact h.acts _) h.onto
  | succ k ih =>
    obtain ⟨D,⟨A⟩,hD⟩ := h.first
    exact ih (h.next A hD) (hw.eliminate A)

end Projection

end SharpPeriods.AlgebraicBundleNode


end

/-! ## The Weyl image of the Jacobian residue -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth AlgebraicBundleShear AlgebraicBundleResidue AlgebraicBundleForms
variable {K R I J : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R] [Fintype I]
    {X : Coframe.Coordinates K R J} (A : Chart X I) {n : ℕ} (e : Fin n ≃ J)

abbrev op (X : Coframe.Coordinates K R J) (e : Fin n ≃ J) := Affine.action X e.toEmbedding

structure Image (X : Coframe.Coordinates K R J) (e : Fin n ≃ J) where
  space : Submodule K R
  stable : (op X e).Stable space
  regular : Regular ((op X e).submodule space stable)

namespace Image
def weyl (B : Image X e) := (op X e).submodule B.space B.stable
end Image

theorem residue : ∃ B : Image X e, range (MvPolynomial.aeval A.z : MvPolynomial I K →ₐ[K] R) ⊆ B.space := by
  let m : Fin n ↪ I ⊕ I := (e.toEmbedding.trans A.label).trans Embedding.inl
  obtain ⟨k,c,hc⟩ := order m
  let G := A.graph c
  let f := A.functional c
  have he : AlgebraicBundlePush.Linear (G.module'.base (skip n k)) (op X e) f := by
    rintro (i|i) v
    · change _ = f (G.module'.x (skip n k i) v)
      rw [← hc]
      exact (A.horizontal_x c (e i) v).symm
    · change _ = f (G.module'.d (skip n k i) v)
      rw [← hc]
      exact (A.horizontal_d c (e i) v).symm
  have hs : (op X e).Stable f.range := by
    rintro i _ ⟨v,rfl⟩
    exact ⟨_,(he i v).symm⟩
  have hf : Projection ((op X e).submodule f.range hs) k G.module' f.rangeRestrict := by
    refine ⟨f.surjective_rangeRestrict,?_,?_⟩
    · rintro (i|i) v
      · exact Subtype.ext (he (.inl i) v)
      · exact Subtype.ext (he (.inr i) v)
    intro j hj
    obtain ⟨i|i,rfl⟩ := c.surjective j
    · have hi : i ∉ range A.label := by
        rintro ⟨i',rfl⟩
        obtain ⟨a,rfl⟩ := e.surjective i'
        exact hj ⟨a,(hc a).symm⟩
      exact .inl fun v => Subtype.ext (A.normal c i hi v)
    exact .inr fun v => Subtype.ext (A.tangent c i v)
  exact ⟨⟨_,hs,hf.regular ⟨G.criterion,G.holonomic⟩⟩,A.onto c⟩


end SharpPeriods.AlgebraicBundleNode
