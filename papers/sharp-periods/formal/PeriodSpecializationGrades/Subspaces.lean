module

public import PeriodSpecializationGraph.Theorem
public import PeriodSpecializationImage.Theorem

@[expose] public section

/-!
# Exact sequences on stable submodules
-/

namespace SharpPeriods.SpecializationGrades

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode SpecializationCanonical SpecializationRoots SpecializationGraded

set_option autoImplicit false

noncomputable section

/-!
## Arithmetic holonomic subspaces and extensions
-/

section gRegular

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M}
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K n N}
  {f : M →ₗ[K] N}

def Supported (P : Weyl K n M) (U : Submodule K M) := ∃ h : P.Stable U, Regular (P.submodule U h)

theorem include' (U : Submodule K M) (h : P.Stable U) :
    AlgebraicBundlePush.Linear (P.submodule U h) P U.subtype := fun i v => (P.act_sub U h i v).symm

theorem regular_bot (P : Weyl K n M) [Subsingleton M] : Regular P := by
  constructor
  · intro e
    refine ⟨.C 1,0,by simp [SpecializationCenter.Expr.poly],MvPolynomial.isWeightedHomogeneous_C _ _,?_⟩
    obtain ⟨J,_⟩ := SpecializationCenter.collect P ∅ ∅ ∅
    exact fun _ => ⟨J,Filter.Eventually.of_forall fun _ _ => ⟨0,J.L.zero_mem,Subsingleton.elim ..⟩⟩
  let V : Tower K M := ⟨fun _ => ⊥,monotone_const,fun _ => inferInstance⟩
  exact ⟨V,0,fun _ => ⟨0,Subsingleton.elim ..⟩,fun _ _ _ _ => Subsingleton.elim ..,
    fun _ => by rw [Tower.size,finrank_bot]; omega⟩

theorem nothing (P : Weyl K n M) : Supported P ⊥ := by
  have h : P.Stable ⊥ := fun _ v hv => by rw [show v = 0 from hv,map_zero]; rfl
  exact ⟨h,regular_bot _⟩

theorem Supported.full (h : Supported P ⊤) : Regular P :=
  h.choose_spec.image _ (include' _ h.choose) (fun v => ⟨⟨v,Submodule.mem_top⟩,rfl⟩)

variable [CharZero K]
theorem inject (hf : AlgebraicBundlePush.Linear P Q f) (hi : Injective f) (h : Regular Q) : Regular P :=
  ⟨SpecializationImage.submodule _ hf hi h.criterion,AlgebraicBundlePush.injective hf hi h.holonomic⟩

theorem submodule (hp : Regular P) {S : Submodule K M} (hs : P.Stable S) : Supported P S :=
  ⟨hs,inject (include' _ hs) Subtype.val_injective hp⟩

theorem Supported.sub {S T : Submodule K M} (h : Supported P T) (hs : P.Stable S) (he : S ≤ T) :
    Supported P S := by
  obtain ⟨ht,h⟩ := h
  have hf : AlgebraicBundlePush.Linear (P.submodule S hs) (P.submodule T ht) (Submodule.inclusion he) := by
    rintro (i | i) v <;> rfl
  exact ⟨hs,inject hf (Submodule.inclusion_injective _) h⟩

theorem extension {U : Type} [AddCommGroup U] [Module K U] {R : Weyl K n U} {g : N →ₗ[K] U}
    (hf : AlgebraicBundlePush.Linear P Q f) (hg : AlgebraicBundlePush.Linear Q R g)
    (he : f.range = g.ker) (hp : Regular P) (hr : Regular R) : Regular Q :=
  ⟨SpecializationImage.extension f g hf hg he.ge hp.criterion hr.criterion,
    AlgebraicBundlePush.extension hf hg he hp.holonomic hr.holonomic⟩

theorem kernel {f : M →ₗ[K] N} (hf : AlgebraicBundlePush.Linear P Q f)
    (h : Supported P f.ker) (hg : Regular Q) : Regular P := by
  obtain ⟨hs,hr⟩ := h
  exact extension (include' _ hs) hf (Submodule.range_subtype _) hr hg

end gRegular

/-!
## Recovering an arithmetic holonomic subspace from a map
-/

section gPull

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M}
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K n N}
  {f : M →ₗ[K] N}

variable (hf : AlgebraicBundlePush.Linear P Q f)
include hf

theorem Supported.map {S : Submodule K M} (h : Supported P S) : Supported Q (S.map f) := by
  obtain ⟨hs,hp⟩ := h
  have he : Q.Stable (S.map f) := by
    rintro i w ⟨v,hv,rfl⟩
    exact ⟨_,hs i v hv,(hf i v).symm⟩
  let g : S →ₗ[K] S.map f := f.restrict (fun v hv => ⟨v,hv,rfl⟩)
  have hg : AlgebraicBundlePush.Linear (P.submodule S hs) (Q.submodule _ he) g := by
    rintro (i|i) v
    · exact Subtype.ext (hf (.inl i) v)
    · exact Subtype.ext (hf (.inr i) v)
  refine ⟨he,hp.image g hg ?_⟩
  rintro ⟨u,v,hv,rfl⟩
  exact ⟨⟨v,hv⟩,rfl⟩

variable [CharZero K]
theorem inside {T : Submodule K N} (h : Supported Q T) (hi : Injective f) (hr : f.range ≤ T) : Regular P := by
  obtain ⟨ht,hQ⟩ := h
  let g := f.codRestrict T (fun v => hr ⟨v,rfl⟩)
  have hg : AlgebraicBundlePush.Linear P (Q.submodule T ht) g := by
    rintro (i|i) v
    · exact Subtype.ext (hf (.inl i) v)
    · exact Subtype.ext (hf (.inr i) v)
  exact inject hg (fun _ _ he => hi (congrArg Subtype.val he)) hQ

theorem recover {S U : Submodule K M} (hs : P.Stable S) (hu : Supported P U) (he : S ⊓ f.ker ≤ U)
    (hr : Regular Q) : Supported P S := by
  let g := f.comp S.subtype
  let W := P.submodule S hs
  have hg : AlgebraicBundlePush.Linear W Q g := fun i v => (hf i v).trans (congrArg f (P.act_sub _ _ i v).symm)
  let k := S.subtype.comp g.ker.subtype
  have hk : AlgebraicBundlePush.Linear (W.submodule g.ker hg.ker) P k := by
    rintro (i|i) _ <;> rfl
  have hki : Injective k := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hku : k.range ≤ U := by rintro _ ⟨v,rfl⟩; exact he ⟨v.val.prop,v.prop⟩
  exact ⟨hs,kernel hg ⟨_,inside hk hu hki hku⟩ hr⟩

end gPull

/-!
## Exact sequences on stable submodules
-/

section gPart

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M}
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K n N}
  {f : M →ₗ[K] N}

variable [CharZero K]
theorem transfer {S U : Submodule K M} {T : Submodule K N}
    (hs : P.Stable S) (hu : Supported P U) (ht : Supported Q T)
    (hf : ∀ i v, v ∈ S → Q.action i (f v) = f (P.action i v))
    (hm : S ≤ T.comap f) (he : S ⊓ f.ker ≤ U) : Supported P S := by
  let W := P.submodule S hs
  let g : S →ₗ[K] T := f.restrict (fun _ hv => hm hv)
  have hg : AlgebraicBundlePush.Linear W (Q.submodule T ht.choose) g := by
    rintro (i | i) v
    · exact Subtype.ext (hf (.inl i) v v.prop)
    · exact Subtype.ext (hf (.inr i) v v.prop)
  let k := S.subtype.comp g.ker.subtype
  have hk : AlgebraicBundlePush.Linear (W.submodule g.ker hg.ker) P k := by
    rintro (i|i) _ <;> rfl
  have hki : Injective k := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hku : k.range ≤ U := by
    rintro _ ⟨v,rfl⟩
    exact he ⟨v.val.prop,congrArg Subtype.val (LinearMap.mem_ker.mp v.prop)⟩
  exact ⟨hs,kernel hg ⟨_,inside hk hu hki hku⟩ ht.choose_spec⟩

end gPart

end
end SharpPeriods.SpecializationGrades
