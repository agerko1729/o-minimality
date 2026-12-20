module

public import PeriodDeligneTensor

@[expose] public section

/-! # Countable generation of finite products and finitely generated algebras -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCountable
open DeligneLift DeligneTensor
variable {K M N:Type} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem image (f:M→ₗ[K]N) (h:Surjective f) (a:Small K M) : Small K N := by
  obtain ⟨s,hs,t⟩ := a
  refine ⟨f '' s,hs.image _,?_⟩
  rw [←Submodule.map_span,t,Submodule.map_top,LinearMap.range_eq_top.mpr h]

theorem algebra (A:Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] : Small K A := by
  obtain ⟨u,hu⟩ := (inferInstance:Algebra.FiniteType K A)
  refine ⟨Submonoid.closure (u:Set A),VeryGeneral.products u.finite_toSet.countable,?_⟩
  rw [←Algebra.adjoin_eq_span,hu,Algebra.top_toSubmodule]

section Product
variable {ι:Type} (P:ι→Type) [∀i,AddCommGroup (P i)] [∀i,Module K (P i)]
    (t:Finset ι) (h:∀i∉t,Subsingleton (P i))
include h
theorem sum (x:∀i,P i) : ∑i∈t,Pi.single i (x i)=x := by
  funext j
  rw [Finset.sum_apply]
  by_cases a:j∈t
  · rw [Finset.sum_eq_single j,Pi.single_eq_same]
    · intro b _ e;exact Pi.single_eq_of_ne e.symm _
    exact fun u => (u a).elim
  exact (h j a).elim _ _

theorem small (e:∀i,Small K (P i)) : Small K (∀i,P i) := by
  choose s hs g using e
  let f (i:ι) := LinearMap.single K P i
  let T := ⋃i∈t,f i '' s i
  refine ⟨T,t.finite_toSet.countable.biUnion (fun i _ => (hs i).image _),top_unique (fun x _ => ?_)⟩
  rw [←sum P t h x]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  have u : (Submodule.span K (s i)).map (f i) ≤ Submodule.span K T := by
    rw [Submodule.map_span]
    exact Submodule.span_mono (fun x hx => mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx⟩⟩)
  exact u ⟨x i,(g i).symm ▸ Submodule.mem_top,rfl⟩

theorem multiple (I:Ideal K) (x:∀i,P i) (e:∀i,x i∈multiples I (P i)) : x∈multiples I (∀i,P i) := by
  rw [←sum P t h x]
  exact Submodule.sum_mem _ (fun i _ => carries (LinearMap.single K P i) I (e i))
end Product

theorem pi {ι:Type} [Fintype ι] (P:ι→Type) [∀i,AddCommGroup (P i)] [∀i,Module K (P i)]
    (h:∀i,Small K (P i)) : Small K (∀i,P i) :=
  small P Finset.univ (by simp) h

theorem finite (A:Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [Module A M]
    [IsScalarTower K A M] [Module.Finite A M] : Small K M := by
  obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' A M
  exact image (p.restrictScalars K) hp (pi _ fun _ => algebra A)

end SharpPeriods.DeligneCountable


end

/-! ## Relative Kähler cochains are countably generated over the base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCountable
open DeligneLift DeligneTensor
variable {K M N:Type} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

open AlgebraicBundleDiagram AlgebraicBundleBase
attribute [local instance] AlgebraicBundleRelative.scalar
variable [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G)
abbrev Row (i:G.Node) := ∀n,DeRham.Omega K (S.R i) n
abbrev Rows := ∀i,Row S i
local instance cell (i:G.Node) (n:ℕ) : Module K (DeRham.Omega K (S.R i) n) := inferInstance
local instance rowModule (i:G.Node) : Module K (Row S i) := inferInstance
instance rowsModule : Module K (Rows S) := inferInstance
theorem times (a:K) (x:Rows S) : act S a x=a • x := by
  funext i n
  exact IsScalarTower.algebraMap_smul (S.R i) a (x i n)
def d : Rows S→ₗ[K]Rows S where
  toFun := S.rel.d
  map_add' := map_add S.rel.d
  map_smul' a x := by
    rw [←times,←times]
    exact (AlgebraicBundleBase.times S a).chain x

variable [∀i,Algebra.Smooth K (S.R i)]
theorem stops (i:G.Node) : ∃t:Finset ℕ,∀n∉t,Subsingleton (DeRham.Omega K (S.R i) n) := by
  obtain ⟨m,hm⟩ := AlgebraicBundleCut.bounded K (S.R i)
  exact ⟨Finset.range (m+1),fun n hn => hm n (by rw [Finset.mem_range] at hn;omega)⟩
theorem rows : Small K (Rows S) := by
  apply pi
  intro i
  obtain ⟨t,h⟩ := stops S i
  apply small _ t h
  intro n
  have := AlgebraicBundleCut.finite K (S.R i) n
  exact finite (S.R i)

theorem component (I:Ideal K) (x:Rows S) (h:∀i n,x i n∈multiples I (DeRham.Omega K (S.R i) n)) :
    x∈multiples I (Rows S) := by
  apply family
  intro i
  obtain ⟨t,h'⟩ := stops S i
  exact multiple _ t h' I (x i) (h i)

structure Claims : Prop where
  countable : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G) [∀i,Algebra.Smooth K (S.R i)],
    Small K (Rows S)
  ideal : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G:Diagram.Shape} (S:Rings K G) [∀i,Algebra.Smooth K (S.R i)]
    (I:Ideal K) (x:Rows S), (∀i n,x i n∈multiples I (DeRham.Omega K (S.R i) n)) → x∈multiples I (Rows S)
theorem verified : Claims := ⟨@rows,@component⟩

end SharpPeriods.DeligneCountable
