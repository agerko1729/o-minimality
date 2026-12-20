module

public import PeriodGraphProduct.Embedding

@[expose] public section

/-!
# Base change of an ambient product and its moving graphs
-/

noncomputable section

namespace SharpPeriods.GraphProduct

open Set Function Filter CategoryTheory Topology
open RelativeBetti
open Strata (Pull)
open Geometric (locus pos)
open Descent (level insertion)
open scoped Classical Topology
set_option autoImplicit false
variable {S X B Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {n : ℕ}


structure Product (u : X → S) (A : Set X) (n : ℕ) where
  e : X ≃ₜ S × Y
  first : ∀ x,(e x).1=u x
  m : Fin n → C(S,Y)
  distinct : ∀ s,Injective (fun i => m i s)
  marked : ∀ x,x∈A ↔ ∃ j,m j (u x)=(e x).2

namespace Product
variable {u : X → S} {A : Set X} (D : Product (Y:=Y) u A n) (g : C(B,S))
theorem base (p : S × Y) : u (D.e.symm p)=p.1 := by rw [←D.first,D.e.apply_symm_apply]

def all : B × Y ≃ₜ Pull u g where
  toFun v := ⟨(v.1,D.e.symm (g v.1,v.2)),D.base _⟩
  invFun z := (z.val.1,(D.e z.val.2).2)
  left_inv v := Prod.ext rfl (congrArg (Prod.snd : S × Y → Y) (D.e.apply_symm_apply (g v.1,v.2)))
  right_inv z := by
    refine Subtype.ext (Prod.ext rfl (D.e.injective ?_))
    exact (D.e.apply_symm_apply _).trans (Prod.ext (z.prop.symm.trans (D.first _).symm) rfl)
  continuous_toFun := (continuous_fst.prodMk (D.e.symm.continuous.comp
    ((g.continuous.comp continuous_fst).prodMk continuous_snd))).subtype_mk _
  continuous_invFun := continuous_subtype_val.fst.prodMk (D.e.continuous.comp continuous_subtype_val.snd).snd

abbrev label := graphs (fun j => (D.m j).comp g)
abbrev labels := D.all g ∘ D.label g

theorem relative : range (D.labels g)=locus u g A := by
  ext z
  obtain ⟨⟨s,y⟩,rfl⟩ := (D.all g).surjective z
  change (∃ v,D.all g (D.label g v)=D.all g (s,y)) ↔ D.e.symm (g s,y)∈A
  rw [D.marked,D.base,D.e.apply_symm_apply]
  constructor
  · rintro ⟨⟨t,j⟩,k⟩
    have w := (D.all g).injective k
    have l : t=s := congrArg Prod.fst w
    subst t
    exact ⟨j,congrArg Prod.snd w⟩
  rintro ⟨j,p⟩;exact ⟨(s,j),congrArg (D.all g) (Prod.ext rfl p)⟩

theorem chart [T2Space Y] : IsEmbedding (D.labels g) := (D.all g).isEmbedding.comp
  (graph_embedding _ (fun x => D.distinct (g x))).isEmbedding
end Product

end SharpPeriods.GraphProduct
