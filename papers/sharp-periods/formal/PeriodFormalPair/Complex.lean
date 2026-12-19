module

public import PeriodFormalPair.Cone
public import PeriodFormalUnion.Theorem

@[expose] public section

/-!
# Comparison of the pair and its parts with smooth presentations
-/

namespace SharpPeriods.FormalPair

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A Cartesian square on the completed forms of any pair
-/

section Exact

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

variable [Algebra ℂ K]

theorem row_comm (n : ℕ) (i : Index m) (x : A.cochains.Space n i) :
    (boundary A).cell n i ((forget A).cell n i x) = (forget (repeatPart A)).cell n i ((raise A).cell n i x) := by
  have h : ∃ w : A.cochains.Cochain, w n i = x := ⟨Pi.single n (Pi.single i x),by simp⟩
  obtain ⟨w,rfl⟩ := h
  change (boundary A).total ((forget A).total w) n i = (forget (repeatPart A)).total ((raise A).total w) n i
  rw [← Hom.total_comp,← Hom.total_comp,commutes]

theorem exact_row (n : ℕ) (i : Index m) : FormalUnion.Exact ((forget A).cell n i) ((raise A).cell n i)
    ((boundary A).cell n i) ((forget (repeatPart A)).cell n i) := by
  by_cases hi : Relative i
  · have hb := relative_row A n i hi
    refine ⟨fun _ _ h => hb.1 (h.trans (map_zero _).symm),?_,?_⟩
    · intro x y _
      obtain ⟨z,rfl⟩ := hb.2 y
      exact ⟨z,(empty_row A n i hi _).trans (empty_row A n i hi _).symm,rfl⟩
    intro z
    exact ⟨0,0,by rw [map_zero,map_zero,sub_zero,empty_row _ n i hi z]⟩
  have ha := ordinary_row A n i hi
  have hd := ordinary_row (repeatPart A) n i hi
  refine ⟨fun _ h _ => ha.1 (h.trans (map_zero _).symm),?_,?_⟩
  · intro x y h
    obtain ⟨z,rfl⟩ := ha.2 x
    exact ⟨z,rfl,hd.1 ((row_comm A n i z).symm.trans h)⟩
  intro z
  obtain ⟨y,hy⟩ := hd.2 (-z)
  exact ⟨0,y,by rw [map_zero,hy,sub_neg_eq_add,zero_add]⟩

def square : FormalUnion.Square A (absolute A) (repeatPart A) (closedPart A) :=
  ⟨forget A,raise A,boundary A,forget (repeatPart A),commutes A,exact_row A⟩

def connecting := (square A).delta

theorem initial : Function.Injective ((forget A).induced 0) := by
  intro x y h
  apply (square A).base
  exact Prod.ext h ((vanishes A 0 _).trans (vanishes A 0 _).symm)

end Exact

/-!
## Long exactness of the formal pair complex
-/

section LES

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

variable [Algebra ℂ K] (k : ℕ)

theorem to_pair (x) : (square A).into k x = ((forget A).induced k x,0) :=
  Prod.ext rfl (vanishes A k _)

theorem to_closed (y) : (square A).overlap k y = (boundary A).induced k y.1 := by
  change (boundary A).induced k y.1 - (forget (repeatPart A)).induced k y.2 = _
  rw [vanishes A k y.2,map_zero,sub_zero]

theorem exact_first : ((boundary A).induced k).ker = ((forget A).induced k).range := by
  ext x
  have he : (x,0) ∈ ((square A).overlap k).ker ↔ (x,0) ∈ ((square A).into k).range := by
    rw [(square A).exact_pair]
  simpa only [LinearMap.mem_ker,to_closed,LinearMap.mem_range,to_pair,Prod.mk.injEq,and_true] using he

theorem exact_second : (connecting A k).ker = ((boundary A).induced k).range := by
  rw [connecting,(square A).exact_inter]
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨_,(to_closed A k u).symm⟩
  rintro _ ⟨u,rfl⟩
  exact ⟨(u,0),to_closed A k _⟩

theorem exact_third : ((forget A).induced (k+1)).ker = (connecting A k).range := by
  rw [connecting,← (square A).exact_union]
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,to_pair]
  exact ⟨fun he => Prod.ext he rfl,fun he => congrArg Prod.fst he⟩

end LES

/-!
## Connecting map and compatible vector fields
-/

section Action

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

open FormalConnection FormalUnion.Square
variable [Algebra ℂ K] {A} {τ : Derivation ℂ K K} (F : Vector τ A)

def outer : Vector τ (absolute A) := ⟨F.lift,F.compatible⟩

def inner : Vector τ (repeatPart A) := ⟨fun i => F.lift (upper i),fun _ _ h => F.compatible _ _ (mono h)⟩

theorem forget_rate : Along F (outer F) (forget A) := by
  intro x
  funext n i
  exact (F.lift i).natural (F.lift i) _ ((forget A).along i) (x n i) (fun _ => rfl)

theorem raise_rate : Along F (inner F) (raise A) := by
  intro x
  funext n i
  exact (F.lift i).natural (F.lift _) _ ((raise A).along i) (x n i) (F.compatible _ _ (up i))

theorem boundary_rate : Along (outer F) (outer (inner F)) (boundary A) := by
  intro x
  funext n i
  exact (F.lift i).natural (F.lift _) _ ((boundary A).along i) (x n i) (F.compatible _ _ (up i))

theorem intertwines (k : ℕ) (x : (closedPart A).cochains.Cohomology k) :
    connecting A k ((outer (inner F)).induced k x) = F.induced (k+1) (connecting A k x) :=
  (square A).horizontal F (outer F) (inner F) (outer (inner F)) (forget_rate F) (raise_rate F)
    (boundary_rate F) (forget_rate (inner F)) k x

end Action

/-!
## Comparison of the pair and its parts with smooth presentations
-/

section Smooth

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

section Instances

variable {A}

instance finite_abs [∀ i, Algebra.FiniteType K (A.ring i)] : ∀ i, Algebra.FiniteType K ((absolute A).ring i) :=
  fun i => inferInstanceAs (Algebra.FiniteType K (A.ring i))

instance finite_repeat [∀ i, Algebra.FiniteType K (A.ring i)] : ∀ i, Algebra.FiniteType K ((repeatPart A).ring i) :=
  fun i => inferInstanceAs (Algebra.FiniteType K (A.ring (upper i)))

instance smooth_abs [∀ i, Algebra.FormallySmooth K (A.ring i)] : ∀ i, Algebra.FormallySmooth K ((absolute A).ring i) :=
  fun i => inferInstanceAs (Algebra.FormallySmooth K (A.ring i))

instance smooth_repeat [∀ i, Algebra.FormallySmooth K (A.ring i)] : ∀ i, Algebra.FormallySmooth K ((repeatPart A).ring i) :=
  fun i => inferInstanceAs (Algebra.FormallySmooth K (A.ring (upper i)))

variable [Algebra ℂ K] [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]

instance scalar_abs : ∀ i, Algebra ℂ ((absolute A).ring i) := fun i => inferInstanceAs (Algebra ℂ (A.ring i))

instance scalar_repeat : ∀ i, Algebra ℂ ((repeatPart A).ring i) := fun i => inferInstanceAs (Algebra ℂ (A.ring (upper i)))

instance tower_abs : ∀ i, IsScalarTower ℂ K ((absolute A).ring i) := fun i => inferInstanceAs (IsScalarTower ℂ K (A.ring i))

instance tower_repeat : ∀ i, IsScalarTower ℂ K ((repeatPart A).ring i) :=
  fun i => inferInstanceAs (IsScalarTower ℂ K (A.ring (upper i)))

end Instances

variable {A} {B : Covering m K} (f : Hom B A)

abbrev partMap := absoluteMap (repeatMap f)

theorem part_closed (h : f.Closed) : (partMap f).Closed := absolute_closed _ (repeat_closed f h)

theorem restrict_eq : (absoluteMap f).comp (forget B) = (forget A).comp f := Hom.ext rfl

theorem boundary_eq : (partMap f).comp (boundary B) = (boundary A).comp (absoluteMap f) :=
  Hom.ext (funext fun i => (f.comm i (upper i) (up i)).symm)

variable [Algebra ℂ K] [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)] [∀ i, Algebra.FormallySmooth K (B.ring i)]
  (h : f.Closed) (k : ℕ)

def absoluteEquiv := FormalSmooth.identify (absoluteMap f) (absolute_closed f h) k

def closedEquiv := FormalSmooth.identify (partMap f) (part_closed f h) k

theorem restrict_natural (x) :
    absoluteEquiv f h k ((forget B).induced k x) = Homotopy.functor (forget A) k (FormalSmooth.identify f h k x) :=
  FormalSmooth.natural f h _ _ _ _ (by rw [restrict_eq]; exact fun _ _ => by simp) x

theorem boundary_natural (x) :
    closedEquiv f h k ((boundary B).induced k x) = Homotopy.functor (boundary A) k (absoluteEquiv f h k x) :=
  FormalSmooth.natural _ _ _ _ _ _ (by rw [boundary_eq]; exact fun _ _ => by simp) x

end Smooth

end
end SharpPeriods.FormalPair
