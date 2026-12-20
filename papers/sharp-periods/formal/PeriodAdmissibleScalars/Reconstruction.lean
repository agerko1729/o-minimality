module

public import PeriodAdmissibleScalars.Filtered

@[expose] public section

/-!
# Reconstructing a vector from its scalar components
-/

noncomputable section

namespace SharpPeriods.AdmissibleScalars

open Set Function AdmissibleWeights
open RelativeMonodromy (Relative)

variable {K V L Z : Type} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module L Z]
  {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
  {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}

open Module
open scoped BigOperators

variable [Algebra K L] [Module K Z] [IsScalarTower K L Z] {I : Type} [Fintype I]
  (b : Basis I K V) (d : Basis I L Z) (f : V →ₗ[K] Z)
  (same : ∀ i,f (b i)=d i)
variable {J : Type} (a : Basis J K L)

theorem finite_sum (x : L) (t : Finset J) (h : (a.repr x).support ⊆ t) :
    ∑ j ∈ t, (a.coord j x) • a j = x := by
  change (∑ j ∈ t,(a.repr x j) • a j) = x
  rw [← (a.repr x).sum_of_support_subset h (fun j y => y • a j) (fun _ _ => zero_smul _ _)]
  exact a.linearCombination_repr x

theorem functional : ∃ u : L →ₗ[K] K,u 1=1 := by
  let c := Basis.ofVectorSpace K L
  have h : ∃ j,c.coord j 1≠0 := by
    by_contra! e
    have y := finite_sum c 1 _ (Finset.Subset.refl _)
    simp only [e,zero_smul,Finset.sum_const_zero,zero_ne_one] at y
  obtain ⟨j,hj⟩ := h
  exact ⟨(c.coord j 1)⁻¹ • c.coord j,inv_mul_cancel₀ hj⟩

include same

theorem reconstruction (z : Z) :
    ∃ t : Finset J, ∑ j ∈ t, a j • f (contract b d (a.coord j) z) = z := by
  classical
  let t := Finset.univ.biUnion fun i => (a.repr (d.repr z i)).support
  have e (i : I) := finite_sum a (d.repr z i) t
    (fun _ hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
  refine ⟨t,?_⟩
  change (∑ j ∈ t, a j • f (∑ i, a.coord j (d.repr z i) • b i)) = _
  simp only [map_sum,map_smul,same,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (d.sum_repr z)
  apply Finset.sum_congr rfl
  intro i _
  have p (j : J) (x : K) : a j • (x • d i) = (x • a j) • d i := by
    rw [smul_assoc,← IsScalarTower.algebraMap_smul L x,smul_comm,IsScalarTower.algebraMap_smul]
  simp only [p,← Finset.sum_smul,e]

theorem expansion (t : ∀ x,A (f x)=f (N x))
    (w : ∀ i,U i=extend f.toAddMonoidHom (W i)) : Expansion N A W U f.toAddMonoidHom := by
  refine ⟨⟨t,?_⟩,?_,?_⟩
  · intro i v hv
    rw [w]
    exact Submodule.subset_span ⟨v,hv,rfl⟩
  · obtain ⟨u,hu⟩ := functional (K:=K) (L:=L)
    refine ⟨contract b d u, backward b d f same u t w,?_⟩
    intro v
    change contract b d u (f v) = v
    rw [component b d f same,hu,one_smul]
  intro z X h
  let m := Basis.ofVectorSpace K L
  obtain ⟨s,hs⟩ := reconstruction b d f same m z
  rw [← hs]
  exact X.sum_mem fun j _ => X.smul_mem _ (h _ (backward b d f same (m.coord j) t w))


end SharpPeriods.AdmissibleScalars
