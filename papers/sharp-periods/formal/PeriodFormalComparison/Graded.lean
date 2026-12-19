module

public import PeriodFormalComparison.Injective

@[expose] public section

/-!
# The smooth comparison as a horizontal isomorphism in each degree
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Characterization of graded relative classes
-/

section Image

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K H : Type} [Fintype J] [Fintype H] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

variable {L : AlgebraicPairs.Covering m K} (f : Embeddings.Hom L A)
  (G : ∀ b, FormalConnection.Vector (Q.component b) L)

omit [Fintype H] in
theorem killed {x : L.cochains.Cochain} (h : f.total x = 0) : (P.comp f).base Q G x = 0 := by
  refine ext_layer (K := K) fun n => funext fun j => ?_
  rw [at_base,map_zero]
  let v := x n (P.e j)
  let a := DeRham.Adic.approx _ 1 v
  have ha : DeRham.Adic.Lifts _ 1 v a := DeRham.Adic.lifts _ 1 v
  have hp := DeRham.pull_lift (f.map _) (f.along (P.e j)) ha
  change DeRham.Adic.Lifts _ 1 (f.total x n (P.e j)) _ at hp
  rw [h] at hp
  have hc : DeRham.pull (P.map j) n (DeRham.pull (f.map (P.e j)) n a) = 0 := by
    refine Submodule.smul_induction_on hp.null (fun b hb t _ => ?_) (fun u v hu hv => ?_)
    · rw [pow_one] at hb
      rw [DeRham.pull_smul,P.zero j b hb,zero_smul]
    · rw [map_add,hu,hv,add_zero]
  change vertical ((P.comp f).piece Q G j n v) = 0
  refine ((P.comp f).component Q G j n _ a ha).trans ?_
  change P.toLabels.phase j n • (Coframe.relative _ (P.ordinary j)).encode n
    (DeRham.pull ((P.map j).comp (f.map _)) n a) = 0
  rw [DeRham.pull_comp,hc,map_zero,smul_zero]

def grade (k : ℕ) : Submodule K (Cochains S.I R) where
  carrier := {x | ∀ n j, n + Cech.level (P.e j) ≠ k → layer K _ _ n x j = 0}
  zero_mem' _ _ _ := by rw [map_zero];rfl
  add_mem' ha hb n j h := by rw [map_add,Pi.add_apply,ha _ _ h,hb _ _ h,add_zero]
  smul_mem' c _ ha n j h := by rw [map_smul,Pi.smul_apply,ha _ _ h,smul_zero]

variable {k : ℕ}

omit [Fintype H] in
theorem graded {x : A.cochains.Cochain} (h : x ∈ A.cochains.grade k) : P.base Q F x ∈ P.grade k := by
  intro n j e
  rw [P.at_base Q F x j n,h _ _ e,piece,map_zero,smul_zero,map_zero]

omit [Fintype H] in
theorem cut_grade {x : A.cochains.Cochain} (h : P.base Q F x ∈ P.grade k) :
    P.base Q F (select A k x) = P.base Q F x := by
  refine ext_layer (K := K) fun n => funext fun j => ?_
  by_cases he : n + Cech.level (P.e j) = k
  · rw [at_base,at_base,show select A k x n (P.e j) = x n (P.e j) from ite_eq_left he]
  · rw [P.graded Q F (selected A k x) n j he,h _ _ he]

def part (k : ℕ) := Submodule.map (S.absolute Q.commuting).groups.quotient
  (P.grade k ⊓ (S.absolute Q.commuting).groups.closed)

theorem subset (k : ℕ) : (P.induced Q F k).range ≤ P.part Q k := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨x,rfl⟩ := A.cochains.surj k v
  exact ⟨P.base Q F x.1,⟨P.graded Q F x.2.1,P.cycles Q F x.2⟩,(P.induced_class Q F k x).symm⟩

end Probe

end Image

/-!
## The smooth comparison as a horizontal isomorphism in each degree
-/

section Equiv

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K : Type} [Fintype J] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m n : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K (Fin n))
  [∀ i, Algebra.FiniteType K (A.ring i)]

theorem range_of_columns (k : ℕ) (h : ∀ j, Function.Bijective (P.map j))
    (hf : FormalSmooth.Columns (Embeddings.generators A).π) : (P.morph Q k).map.range = P.part Q k := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let Z := Embeddings.generators A
  let G := P.ambient
  let F := lifts (A := A) Q
  have hs (j : J) : Function.Surjective (G.map j) := (h j).2.comp (Z.surjective _)
  refine le_antisymm (G.subset Q F k) ?_
  rintro _ ⟨x,⟨hx,hc⟩,rfl⟩
  obtain ⟨w,hw⟩ := G.surjects Q F hs hc.1
  let z := select Z.ambient k w
  have hz : z ∈ Z.ambient.cochains.grade k := selected _ _ _
  have he : G.base Q F z = x := (G.cut_grade Q F (hw.symm ▸ hx)).trans hw
  have hd : G.base Q F (Z.ambient.cochains.D z) = 0 := by rw [G.differential,he]; exact hc.2
  have hy := Z.ambient.cochains.complex Z.ambient.cancel (k+1) (show Z.ambient.cochains.D z ∈ _ from ⟨z,hz,rfl⟩)
  obtain ⟨v,hv,ht,heq⟩ := hf.primitive hy (P.detects Q Z.π F h hd)
  let u : Z.ambient.cochains.cycles k := ⟨z-v,(Z.ambient.cochains.grade k).sub_mem hz hv,
    show Z.ambient.cochains.D (z-v) = 0 by rw [map_sub,heq,sub_self]⟩
  refine ⟨Z.ambient.cochains.classOf k u,?_⟩
  change G.induced Q F k _ = _
  rw [G.induced_class,show u.val = z-v from rfl,map_sub,show G.base Q F v = 0 from P.killed Q Z.π F ht,sub_zero,he]

variable [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
  [∀ i, Algebra.FormallySmooth K (A.ring i)]

theorem range (k : ℕ) (h : ∀ j, Function.Bijective (P.map j)) : (P.morph Q k).map.range = P.part Q k :=
  P.range_of_columns Q k h (FormalSmooth.columns _)

def iso (k : ℕ) (h : ∀ j, Function.Bijective (P.map j)) :
    (Embeddings.generators A).ambient.cochains.Cohomology k ≃ₗ[K] P.part Q k :=
  (LinearEquiv.ofInjective _ (P.injective Q k h)).trans (LinearEquiv.ofEq _ _ (P.range Q k h))

theorem iso_apply (k : ℕ) (h : ∀ j, Function.Bijective (P.map j)) (v) :
    (P.iso Q k h v).val = (P.morph Q k).map v := rfl

theorem iso_horizontal (k : ℕ) (h : ∀ j, Function.Bijective (P.map j)) (v) (i : Fin n) :
    (P.iso Q k h ((FormalConnection.gauss A k).apply (Q.component i) v)).val =
      (S.connection Q.commuting).op i (P.iso Q k h v).val := (P.morph Q k).rule i v

end Probe

end Equiv

end
end SharpPeriods.FormalComparison
