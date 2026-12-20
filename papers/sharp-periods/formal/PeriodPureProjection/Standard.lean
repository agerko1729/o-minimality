module

public import PeriodPureProjection.Atlas

@[expose] public section

/-! # Choosing the projection for a standard graded domain of dimension two -/

noncomputable section
open Set
open Function (Injective Surjective)
open scoped Classical
namespace SharpPeriods.PureProjection
open PureNormalization (Poly eval System)
open PureCurve (P L)
variable {I R:Type} [CommRing R] [Algebra ℂ R] (p:I→R) (i j:I)

theorem localFamily (S:Set R) (x:R) (h:x∈Algebra.adjoin ℂ S):
    ∃v:Finset R, ↑v⊆S ∧ x∈Algebra.adjoin ℂ (v:Set R):=by
  induction h using Algebra.adjoin_induction with
  | mem x k=>exact ⟨{x},by simpa using k,Algebra.subset_adjoin (Finset.mem_singleton_self _)⟩
  | algebraMap r=>exact ⟨∅,by simp,Subalgebra.algebraMap_mem _ _⟩
  | add x y _ _ a b=>
    obtain ⟨l,e,k⟩:=a
    obtain ⟨r,f,t⟩:=b
    refine ⟨l∪r,by rw [Finset.coe_union];exact union_subset e f,?_⟩
    rw [Finset.coe_union]
    exact Subalgebra.add_mem _ (Algebra.adjoin_mono subset_union_left k) (Algebra.adjoin_mono subset_union_right t)
  | mul x y _ _ a b=>
    obtain ⟨l,e,k⟩:=a
    obtain ⟨r,f,t⟩:=b
    refine ⟨l∪r,by rw [Finset.coe_union];exact union_subset e f,?_⟩
    rw [Finset.coe_union]
    exact Subalgebra.mul_mem _ (Algebra.adjoin_mono subset_union_left k) (Algebra.adjoin_mono subset_union_right t)

theorem finiteFamily [Algebra.FiniteType ℂ R] (S:Set R) (h:Algebra.adjoin ℂ S=⊤):
    ∃v:Finset R,↑v⊆S ∧ Algebra.adjoin ℂ (v:Set R)=⊤:=by
  obtain ⟨w,t⟩:=Algebra.FiniteType.out (R:=ℂ) (A:=R)
  choose v k l using fun x:R=>localFamily S x (by rw [h];exact Algebra.mem_top)
  refine ⟨w.biUnion v,?_,top_unique ?_⟩
  · intro x hx
    obtain ⟨y,_,a⟩:=Finset.mem_biUnion.mp hx
    exact k y a
  rw [←t]
  apply Algebra.adjoin_le
  intro x hx
  exact Algebra.adjoin_mono (fun z e=>Finset.mem_biUnion.mpr ⟨x,hx,e⟩) (l x)

variable (𝒜:ℕ→Submodule ℂ R)
def Standard:=Algebra.adjoin ℂ (𝒜 1:Set R)=⊤

theorem standard (a:∀i,p i∈𝒜 1) (b:Surjective (eval p)):Standard 𝒜:=by
  unfold Standard
  rw [←(AlgHom.range_eq_top _).mpr b]
  apply le_antisymm
  · exact fun y _=>b y
  rw [eval,MvPolynomial.aeval_range]
  exact Algebra.adjoin_mono (by rintro _ ⟨i,rfl⟩;exact a _)

theorem projection [GradedRing 𝒜] [IsDomain R] [Algebra.FiniteType ℂ R] (h:Standard 𝒜)
    (d:ringKrullDim R=2 ∨ Algebra.trdeg ℂ R=2):
    ∃(n:ℕ)(q:Fin n→R)(i j:Fin n),(∀k,q k∈𝒜 1) ∧ Surjective (eval q) ∧ Direction q i j:=by
  obtain ⟨v,k,t⟩:=finiteFamily _ h
  let u:↥(v:Set R)→R:=Subtype.val
  have a (i):u i∈𝒜 1:=k i.prop
  have b:Surjective (eval u):=by rw [←AlgHom.range_eq_top,eval,←Algebra.adjoin_eq_range];exact t
  obtain ⟨s,e⟩:=PureNormalization.chooseSystem 𝒜 u a b 2 d
  exact ⟨_,_,_,_,degree s a,onto s b,directions s e⟩

end SharpPeriods.PureProjection
