module

public import PeriodMixed.Operations

@[expose] public section

/-!
# Globally nilpotent connections and finite sums of modules
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

variable {K : Type} [Field K] {n d : ℕ} {D : Calculus K (Fin n)}
  [Algebra (FunctionField n) K] (F : Descent.Basis (FunctionField n) K d) (hD : Extends D ordinary)
variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {A : Connection D M} {B : Connection D N}

include F hD in
theorem image (f : Hom A B) (hf : Surjective f.map) (h : Global A) : Global B := by
  refine Global.subquotient F hD ⟨⊤,f.map,?_,fun _ _ _ => Submodule.mem_top,fun i x _ => f.rule i x⟩ h
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨x,Submodule.mem_top,rfl⟩

include F hD in
theorem subspace (f : Hom A B) (hf : Injective f.map) (h : Global B) : Global A := by
  obtain ⟨g,hg⟩ := f.map.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have he (x) : g (f.map x) = x := DFunLike.congr_fun hg x
  refine Global.subquotient F hD ⟨f.map.range,g,fun x => ⟨_,⟨x,rfl⟩,he x⟩,?_,?_⟩ h
  · rintro i _ ⟨x,rfl⟩
    exact ⟨_,f.rule i x⟩
  · rintro i _ ⟨x,rfl⟩
    rw [← f.rule,he,he]

omit [Algebra (FunctionField n) K] in
theorem zero (A : Connection D M) [Subsingleton M] : Global A :=
  Constant.global ⟨_,(Module.finBasis K M).equivFun,fun _ _ => Subsingleton.elim _ _⟩

variable {J : Type} {V : J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  (C : ∀ j, Connection D (V j))

def pi : Connection D (∀ j, V j) where
  op i :=
    { toFun x j := (C j).op i (x j)
      map_add' _ _ := funext fun j => map_add ((C j).op i) _ _
      map_zero' := funext fun j => map_zero ((C j).op i) }
  product i a x := funext fun j => (C j).product i a (x j)
  commute i k x := funext fun j => (C j).commute i k (x j)

def projection (j : J) : Hom (pi C) (C j) := ⟨LinearMap.proj j,fun _ _ => rfl⟩

omit [Algebra (FunctionField n) K] in
theorem stable_ker (f : Hom A B) : Stable A f.map.ker := by
  intro i x hx
  change f.map (A.op i x) = 0
  rw [f.rule,show f.map x = 0 from hx,map_zero]

def seq (f : Hom A B) : Sequence (stable_ker f).connection A B :=
  ⟨(stable_ker f).inclusion, f, fun x hx => ⟨⟨x,hx⟩,rfl⟩⟩

include F hD in
theorem separates (h : ∀ j, Global (C j)) (s : Finset J) :
    ∀ (U : Type) [AddCommGroup U] [Module K U] (B : Connection D U) (f : ∀ j, Hom B (C j)),
      (∀ v, (∀ j ∈ s, (f j).map v = 0) → v = 0) → Global B := by
  induction s using Finset.induction_on with
  | empty =>
    intro U _ _ B f hf
    have : Subsingleton U := ⟨fun x y => (hf x (by simp)).trans (hf y (by simp)).symm⟩
    exact zero B
  | insert i s _ ih =>
    intro U _ _ B f hf
    let W := (stable_ker (f i)).connection
    let g (j) : Hom W (C j) := ⟨(f j).map.comp (f i).map.ker.subtype,fun a x => (f j).rule a x.val⟩
    refine Global.sequence F hD (seq (f i)) (ih _ _ g ?_) (h i)
    intro v hv
    apply Subtype.ext
    refine hf v.val fun j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact v.property
    · exact hv j hj

include F hD in
theorem product [Fintype J] (h : ∀ j, Global (C j)) : Global (pi C) :=
  separates F hD C h Finset.univ _ _ (projection C) fun _ hv => funext fun j => hv j (Finset.mem_univ _)

end SharpPeriods.DiagramKatz
