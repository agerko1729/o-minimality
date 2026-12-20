module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import PeriodSpecializationImage.Theorem

@[expose] public section

/-!
# Nonempty spectrum on a countably generated vector space
-/

namespace SharpPeriods.SpecializationDixmier

open Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

/-!
## Resolvents in a finite-dimensional subspace
-/

section xFinite

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

def difference (E : Module.End K M) (c : K) := E - c • 1

theorem value (E : Module.End K M) (c : K) (v : M) : difference E c v = E v - c • v := rfl

theorem kernel (E : Module.End K M) (c : K) :
    (difference E c).ker = E.eigenspace c := by
  ext x
  rw [LinearMap.mem_ker,value,sub_eq_zero,Module.End.mem_eigenspace_iff]

theorem projection (S : Submodule K M) {v : M} (hv : v ∉ S) :
    ∃ f : M →ₗ[K] S, f v = 0 ∧ ∀ x : S, f x = x := by
  let T := Submodule.span K {v}
  let g := T.mkQ.comp S.subtype
  have hg : g.ker = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero T).mp hx)
    by_cases h : c=0
    · rw [h,zero_smul] at hc
      exact Subtype.ext hc.symm
    apply False.elim
    apply hv
    rw [← inv_smul_smul₀ h v,hc]
    exact S.smul_mem _ x.prop
  obtain ⟨f,hf⟩ := g.exists_leftInverse_of_injective hg
  refine ⟨f.comp T.mkQ,?_,fun x => DFunLike.congr_fun hf x⟩
  change f (T.mkQ v) = 0
  rw [show T.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _),map_zero]

variable (E : Module.End K M)

theorem few [IsAlgClosed K] (h : ∀ c, Injective (difference E c)) (S : Submodule K M)
    [Module.Finite K S] (v : M) (hv : v ≠ 0) : {c | ∃ x ∈ S, difference E c x = v}.Finite := by
  let T := Submodule.span K {x | x ∈ S ∧ ∃ c, difference E c x = v}
  have hs : T ≤ S := Submodule.span_le.mpr fun _ hx => hx.1
  have : Module.Finite K T := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp inferInstance).of_le hs)
  have he : v ∉ T := by
    intro h'
    have : Nontrivial T := Submodule.nontrivial_iff_ne_bot.mpr ((Submodule.ne_bot_iff T).mpr ⟨v,h',hv⟩)
    have hm : T ≤ T.comap E := by
      refine Submodule.span_le.mpr ?_
      rintro x ⟨hx,c,he⟩
      change E x ∈ T
      rw [value,sub_eq_iff_eq_add] at he
      rw [he]
      exact T.add_mem h' (T.smul_mem c (Submodule.subset_span ⟨hx,c,by rwa [value,sub_eq_iff_eq_add]⟩))
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (E.restrict hm)
    obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
    have hh : x.val ∈ E.eigenspace c := Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hx.apply_eq_smul)
    rw [← kernel,LinearMap.ker_eq_bot.mpr (h c)] at hh
    exact hx.2 (Subtype.ext hh)
  obtain ⟨f,hf,ht⟩ := projection T he
  let A : Module.End K T := (f.comp E).comp T.subtype
  refine (Module.End.finite_hasEigenvalue A).subset ?_
  rintro c ⟨x,hx,hc⟩
  let y : T := ⟨x,Submodule.subset_span ⟨hx,c,hc⟩⟩
  have hn : y ≠ 0 := fun h => hv (hc.symm.trans (by rw [show x=0 from congrArg Subtype.val h,map_zero]))
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn⟩
  rw [value,sub_eq_iff_eq_add] at hc
  change f (E x) = c • y
  rw [hc,map_add,map_smul,hf,zero_add,show f x = y from ht y]

end xFinite

/-!
## Nonempty spectrum on a countably generated vector space
-/

section xSpectrum

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

def Covered (K M : Type) [Field K] [AddCommGroup M] [Module K M] : Prop :=
  ∃ V : Tower K M, V.Exhausts

theorem Covered.submodule (h : Covered K M) (S : Submodule K M) : Covered K S := by
  obtain ⟨V,h⟩ := h
  exact ⟨_,h.subspace S⟩

theorem Covered.quotient (h : Covered K M) (S : Submodule K M) : Covered K (M ⧸ S) := by
  obtain ⟨V,h⟩ := h
  exact ⟨_,h.push S.mkQ S.mkQ_surjective⟩

theorem covered {n : ℕ} {P : Weyl K n M} (h : P.Holonomic) : Covered K M := by
  obtain ⟨V,_,hv,_⟩ := h
  exact ⟨V,hv⟩

variable [IsAlgClosed K] [Uncountable K] [Nontrivial M]

theorem spectrum (h : Covered K M) (E : Module.End K M) :
    ∃ c, ¬ (Injective (difference E c) ∧ Surjective (difference E c)) := by
  by_contra! hn
  obtain ⟨V,hv⟩ := h
  obtain ⟨v,he⟩ := exists_ne (0 : M)
  let S (k : ℕ) := {c | ∃ x ∈ V.F k, difference E c x = v}
  have ht (k : ℕ) : (S k).Finite := few E (fun c => (hn c).1) _ _ he
  have hu : (⋃ k, S k) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro c
    obtain ⟨x,hx⟩ := (hn c).2 v
    obtain ⟨k,hk⟩ := hv x
    exact Set.mem_iUnion_of_mem k ⟨x,hk,hx⟩
  exact Set.not_countable_univ (hu ▸ Set.countable_iUnion (fun i => (ht i).countable))

end xSpectrum

end
end SharpPeriods.SpecializationDixmier
