module

public import PeriodAlgebraicBundleCurve.Cone
public import PeriodStokes.Refine

@[expose] public section

/-!
# Restrictions and pullbacks of cochains
-/

namespace SharpPeriods.Cochains

open Set Function SharpLN.LN Cycles Cycles.Chains AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## Cochains on a family closed under faces
-/

section hKind

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

structure Kind (X : Type) [TopologicalSpace X] where
  pick : ∀ n, Set (Simp X n)
  closed : ∀ {n} {σ : Simp X (n+1)}, σ ∈ pick (n+1) → ∀ i, face σ i ∈ pick n

def ordinary (U : Set X) : Kind X :=
  ⟨within U,fun h i z => h (front i z)⟩

def active (f : C(X,RealSpace m)) (U : Set X) : Kind X :=
  ⟨fun n => within U n ∩ tame f n,fun h i => ⟨fun z => h.1 (front i z),Stokes.tame_face h.2 i⟩⟩

namespace Kind
variable (A : Kind X)
abbrev space (n : ℕ) := supports (A.pick n)
abbrev Cochain := ∀ n, ↥(A.pick n) → ℂ

def value (v : A.Cochain) (n : ℕ) (σ : Simp X n) : ℂ := by
  classical
  exact if h : σ ∈ A.pick n then v n ⟨σ,h⟩ else (0:ℂ)

def eval (v : A.Cochain) (n : ℕ) : Chain X n →ₗ[ℂ] ℂ := extend (A.value v n)

theorem at_atom (v : A.Cochain) {σ : Simp X n} (h : σ ∈ A.pick n) :
    A.eval v n (atom σ) = v n ⟨σ,h⟩ := by simp [eval,value,h]

theorem bound {c : Chain X (n+1)} (h : c ∈ A.space (n+1)) : boundary X n c ∈ A.space n :=
  boundary_support (fun _ h i => A.closed h i) h

def diff (v : A.Cochain) : A.Cochain
  | 0,_ => 0
  | n+1,σ => ∑ i, sign i * v n ⟨face σ.val i,A.closed σ.prop i⟩

def d : Module.End ℂ A.Cochain where
  toFun := A.diff
  map_add' _ _ := by funext k σ; cases k <;> simp [diff,mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by funext k σ; cases k <;> simp [diff,Finset.mul_sum,mul_left_comm]

theorem evaluate (v : A.Cochain) {c : Chain X (n+1)} (h : c ∈ A.space (n+1)) :
    A.eval (A.d v) (n+1) c = A.eval v n (boundary X n c) := by
  refine supported_ext (g := (A.eval v n).comp (boundary X n)) ?_ h
  intro σ hσ
  rw [A.at_atom _ hσ,LinearMap.comp_apply,boundary_atom,map_sum]
  change ∑ i, sign i * v n ⟨face σ i,A.closed hσ i⟩ = _
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,A.at_atom _ (A.closed hσ i),smul_eq_mul]

theorem square (v : A.Cochain) : A.d (A.d v) = 0 := by
  funext k σ
  obtain _ | _ | k := k
  · rfl
  · simp [d,diff]
  · have h := supported_atom σ.prop
    rw [← A.at_atom (A.d (A.d v)) σ.prop,A.evaluate _ h,A.evaluate _ (A.bound h),boundary_squared,map_zero]
    rfl

abbrev total : AlgebraicBundleLine.Complex ℂ 0 where
  E := A.Cochain
  add := inferInstance
  scalar := inferInstance
  d := A.d
  square := A.square
  ops := (unmarked A.d A.square).ops
  linear := (unmarked A.d A.square).linear

end Kind

end hKind

/-!
## Restrictions and pullbacks of cochains
-/

section hMap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}
  {A : Kind X} {B : Kind Y}

def Preserves (A : Kind X) (B : Kind Y) (g : C(X,Y)) : Prop :=
  ∀ k σ, σ ∈ A.pick k → g.comp σ ∈ B.pick k

def pull (g : C(X,Y)) (h : Preserves A B g) : Map B.total A.total where
  f := { toFun := fun v k σ => v k ⟨g.comp σ.val,h k _ σ.prop⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
  chain v := by funext k σ; cases k <;> rfl

def Includes (A B : Kind X) : Prop := ∀ k, A.pick k ⊆ B.pick k

def restrict {B : Kind X} (h : Includes A B) : Map B.total A.total where
  f := { toFun := fun v k σ => v k ⟨σ.val,h k σ.prop⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
  chain v := by funext k σ; cases k <;> rfl

def cut (f : C(X,RealSpace m)) {U V : Set X} (h : U ⊆ V) : Map (active f V).total (active f U).total :=
  restrict (fun _ _ hσ => ⟨fun x => h (hσ.1 x),hσ.2⟩)

def comparison (f : C(X,RealSpace m)) (U : Set X) : Map (ordinary U).total (active f U).total :=
  restrict (fun _ _ hσ => hσ.1)

theorem pull_eval (g : C(X,Y)) (h : Preserves A B g) (v : B.Cochain) {c : Chain X n}
    (hc : c ∈ A.space n) : A.eval ((pull g h).f v) n c = B.eval v n (mapping g n c) := by
  refine supported_ext (g := (B.eval v n).comp (mapping g n)) ?_ hc
  intro σ hσ
  rw [A.at_atom _ hσ,LinearMap.comp_apply,mapping_atom,B.at_atom v (h n σ hσ)]
  rfl

theorem restrict_eval {B : Kind X} (h : Includes A B) (v : B.Cochain) {c : Chain X n}
    (hc : c ∈ A.space n) : A.eval ((restrict h).f v) n c = B.eval v n c := by
  refine supported_ext ?_ hc
  intro σ hσ
  rw [A.at_atom _ hσ,B.at_atom _ (h n hσ)]
  rfl

theorem restrict_onto {B : Kind X} (h : Includes A B) : Surjective (restrict h).f := by
  intro v
  refine ⟨fun n σ => A.value v n σ.val,?_⟩
  funext n σ
  change A.value v n σ.val = _
  simp [Kind.value,σ.prop]

end hMap

end
end SharpPeriods.Cochains
