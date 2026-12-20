module

public import PeriodPureSerre

@[expose] public section

/-! # Homogeneous polynomial relations and their scaling -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureNormalization
open MvPolynomial
variable {I R A:Type} [Fintype I] [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] {d:ℕ}

abbrev Poly (I:Type):=MvPolynomial I ℂ
abbrev eval (p:I→R):Poly I→ₐ[ℂ]R:=aeval p

variable {F:Poly I} (h:F.IsHomogeneous d)

include h in
theorem total {a:I→₀ℕ} (ha:a∈F.support) : ∑i,a i=d:=by
  have e:F∈homogeneousSubmodule I ℂ d:=h
  rw [homogeneousSubmodule_eq_finsupp_supported] at e
  have v:Finsupp.degree a=d:=e ha
  rwa [Finsupp.degree_eq_sum] at v

theorem terms (G:Poly I) (u:I→A) :
    aeval u G=∑a∈G.support,algebraMap ℂ A (G.coeff a)*(∏i,u i^a i) := by
  conv_lhs=>rw [G.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [aeval_monomial,Finsupp.prod_pow]

include h in
theorem scale (u:I→A) (r:A):aeval (fun i=>r*u i) F=r^d*aeval u F:=by
  rw [terms,terms,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj=>?_
  rw [←total h hj]
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

omit [Fintype I] in
theorem post (u:I→R) (f:R→ₐ[ℂ]A) (G:Poly I) : f (aeval u G)=aeval (fun i=>f (u i)) G :=
  DFunLike.congr_fun (comp_aeval u f) G

omit [Fintype I] in
theorem relation (𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜] (q:I→R) (u:∀i,q i∈𝒜 1) (e:¬Injective (eval q)):
    ∃(d:ℕ)(G:Poly I),G.IsHomogeneous d ∧ aeval q G=0 ∧ G≠0:=by
  rw [injective_iff_map_eq_zero] at e
  push Not at e
  obtain ⟨G,a,k⟩:=e
  have t:∃n,homogeneousComponent n G≠0:=by
    by_contra! h
    apply k
    rw [←sum_homogeneousComponent G]
    exact Finset.sum_eq_zero fun j _=>h j
  obtain ⟨n,v⟩:=t
  refine ⟨_,_,homogeneousComponent_isHomogeneous _ _,?_,v⟩
  have w:=Proj.eval_proj ℂ q 𝒜 u n G
  rw [show aeval q G=0 from a,map_zero] at w
  simpa [Coherent.cut] using w.symm

end SharpPeriods.PureNormalization
