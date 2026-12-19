module

public import PeriodMixed.Operations

@[expose] public section

/-!
# Triangular cochain diagrams with geometric columns
-/

namespace SharpPeriods.Filtered

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Passing geometric origin through an invariant relation
-/

section Relation

open Descent SharpPeriods.Lattice Mixed

variable {K L M : Type} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  {n : ℕ} {D : Calculus K (Fin n)} {A : Connection D L} {B : Connection D M}

theorem kernel (f : Hom A B) : Stable A f.map.ker := by
  intro i x hx
  change f.map x = 0 at hx
  change f.map (A.op i x) = 0
  rw [f.rule,hx,map_zero]

def sequence (f : Hom A B) : Sequence (kernel f).connection A B where
  left := (kernel f).inclusion
  right := f
  le := fun x hx => ⟨⟨x,hx⟩,rfl⟩

theorem trivial [Subsingleton L] (B : Connection D L) : Origin B := by
  apply Origin.constant
  let F : Descent.Basis K L 0 := LinearEquiv.ofBijective (0 : L →ₗ[K] Row K 0)
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  exact ⟨0,F,fun _ j => j.elim0⟩

variable (U V : Submodule K L) (hu : Stable A U) (hv : Stable A V) (W : Submodule K (L × M))
  (hw : Stable (Mixed.sum A B) W)

include hw in
/-- The first projection covers the current step. The kernel
of the second injects into a lower step. -/
theorem relation (hU : ∀ x ∈ W, x.1 ∈ U) (hV : ∀ x ∈ W, x.2 = 0 → x.1 ∈ V)
    (hr : ∀ x ∈ U, ∃ y, (x,y) ∈ W) (hL : Origin hv.connection) (hM : Origin B) : Origin hu.connection := by
  let g : Hom hw.connection B := ⟨(LinearMap.snd K L M).comp W.subtype,fun _ _ => rfl⟩
  let l := (LinearMap.fst K L M).comp W.subtype
  let f : Hom hw.connection hu.connection := ⟨l.codRestrict U (fun x => hU _ x.2),fun _ _ => rfl⟩
  let e : Hom (kernel g).connection hv.connection :=
    ⟨(l.comp g.map.ker.subtype).codRestrict V (fun x => hV _ x.val.2 x.2),fun _ _ => rfl⟩
  have he : Function.Injective e.map := by
    intro x y h
    have hx : x.val.val.2 = 0 := x.2
    have hy : y.val.val.2 = 0 := y.2
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val h) (hx.trans hy.symm)))
  have hf : Function.Surjective f.map := by
    intro x
    obtain ⟨y,hy⟩ := hr x x.2
    exact ⟨⟨(x,y),hy⟩,rfl⟩
  exact f.image hf (.sequence (sequence g) (e.subspace he hL) hM)

end Relation

/-!
## Cohomological extensions from successive leading terms
-/

section Filtration

open Descent SharpPeriods.Lattice Mixed Gauss

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {n s : ℕ} {D : Calculus K (Fin n)} {C : Groups K V} (E : Lift C D)
  (M : Fin s → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)] (A : ∀ j, Connection D (M j))

/-- Cocycles with vanishing earlier components admit leading
classes in the indicated modules. If the leading class is zero
the representative improves modulo a total coboundary. -/
structure Levels where
  level : ℕ → Submodule K V
  first : C.closed ≤ level 0
  last : level s ≤ C.exact
  closed : ∀ k, level k ≤ C.closed
  stable : ∀ k i, MapsTo (E.op i) (level k) (level k)
  map : ∀ j, V →ₗ[K] M j
  rule : ∀ (j : Fin s) i x, x ∈ level j.val → map j (E.op i x) = (A j).op i (map j x)
  improve : ∀ (j : Fin s) x, x ∈ level j.val → map j x = 0 → ∃ y ∈ level (j.val+1), x-y ∈ C.exact

namespace Levels

variable {E M A} (P : Levels E M A)

def classes (k : ℕ) := (P.level k).map C.quotient

theorem horizontal (k : ℕ) : Stable E.connection (P.classes k) := by
  rintro i _ ⟨x,hx,rfl⟩
  exact ⟨_,P.stable k i hx,(E.act_eq (P.closed k hx) i).symm⟩

def pairs (j : Fin s) := (P.level j.val).map (C.quotient.prod (P.map j))

theorem invariant (j : Fin s) : Stable (Mixed.sum E.connection (A j)) (P.pairs j) := by
  rintro i _ ⟨x,hx,rfl⟩
  exact ⟨_,P.stable j.val i hx,Prod.ext (E.act_eq (P.closed _ hx) i).symm (P.rule j i x hx)⟩

theorem step (j : Fin s) (h : Mixed.Origin (A j)) (hq : Mixed.Origin (P.horizontal (j.val+1)).connection) :
    Mixed.Origin (P.horizontal j.val).connection := by
  refine relation _ _ _ _ (P.pairs j) (P.invariant j) ?_ ?_ ?_ hq h
  · rintro _ ⟨x,hx,rfl⟩; exact ⟨x,hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩ he
    obtain ⟨y,hy,hxy⟩ := P.improve j x hx he
    exact ⟨y,hy,((C.class_eq (P.closed _ hx) (P.closed _ hy)).mpr hxy).symm⟩
  · rintro _ ⟨x,hx,rfl⟩; exact ⟨P.map j x,x,hx,rfl⟩

theorem tail_origin : Mixed.Origin (P.horizontal s).connection := by
  have he (v : P.classes s) : v = 0 := by
    apply Subtype.ext
    obtain ⟨x,hx,hxy⟩ := v.2
    exact hxy.symm.trans ((C.class_zero (P.closed s hx)).mpr (P.last hx))
  let : Subsingleton (P.classes s) := subsingleton_of_forall_eq 0 he
  exact trivial _

include P in
theorem origin (h : ∀ j, Mixed.Origin (A j)) : Mixed.Origin E.connection := by
  have ho (k) : ∀ j, k+j=s → Mixed.Origin (P.horizontal j).connection := by
    induction k with
    | zero => intro j he; rw [Nat.zero_add] at he; subst j; exact P.tail_origin
    | succ k ih =>
      intro j hj
      exact P.step ⟨j,by omega⟩ (h _) (ih (j+1) (by omega))
  refine (P.horizontal 0).inclusion.image ?_ (ho s 0 rfl)
  intro x
  obtain ⟨y,hy,hx⟩ := C.rep_exists x
  exact ⟨⟨x,⟨y,P.first hy,hx⟩⟩,rfl⟩

end Levels

end Filtration

/-!
## Triangular cochain diagrams with geometric columns
-/

section Blocks

open Descent SharpPeriods.Lattice Gauss

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n s : ℕ} {D : Calculus K (Fin n)}
  {C : Groups K V} (E : Lift C D) {M : Fin s → Type} [∀ j, AddCommGroup (M j)]
  [∀ j, Module K (M j)] {G : ∀ j, Groups K (M j)} (H : ∀ j, Lift (G j) D)
  (p : ∀ j, V →ₗ[K] M j)

def higher (k : ℕ) : Submodule K V where
  carrier := {x | ∀ j : Fin s, j.val < k → p j x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy j hj := by rw [map_add,hx j hj,hy j hj,add_zero]
  smul_mem' _ _ hx j hj := by rw [map_smul,hx j hj,smul_zero]

theorem higher_le {i j : ℕ} (h : i ≤ j) : higher p j ≤ higher p i :=
  fun _ hx k hk => hx k (hk.trans_le h)

structure Blocks : Prop where
  complete : higher p s ≤ ⊥
  closed : ∀ j x, x ∈ higher p j.val → x ∈ C.closed → p j x ∈ (G j).closed
  horizontal : ∀ j i x, x ∈ higher p j.val → p j (E.op i x) = (H j).op i (p j x)
  exact : ∀ j y, y ∈ (G j).exact → ∃ x ∈ C.exact, x ∈ higher p j.val ∧ p j x = y

namespace Blocks

variable {E H p} (T : Blocks E H p)

include T in
theorem stable (i : Fin n) (k : ℕ) : MapsTo (E.op i) (higher p k) (higher p k) := by
  intro x hx j hj
  rw [T.horizontal _ _ _ (higher_le p hj.le hx),hx j hj,map_zero]

def levels : Levels E (fun j => (G j).Cohomology) (fun j => (H j).connection) where
  level k := C.closed ⊓ higher p k
  first := fun _ hx => ⟨hx,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  last := fun _ hx => (bot_le : ⊥ ≤ C.exact) (T.complete hx.2)
  closed _ := inf_le_left
  stable k i _ hx := ⟨E.closed i hx.1,T.stable i k hx.2⟩
  map j := (G j).quotient.comp (p j)
  rule j i x hx := by
    rw [LinearMap.comp_apply,T.horizontal _ _ _ hx.2]
    exact ((H j).act_eq (T.closed j x hx.2 hx.1) i).symm
  improve j x hx he := by
    have hy := ((G j).class_zero (T.closed j x hx.2 hx.1)).mp he
    obtain ⟨z,hz,hv,hp⟩ := T.exact j _ hy
    refine ⟨x-z,⟨C.closed.sub_mem hx.1 (C.le hz),fun k hk => ?_⟩,by rw [sub_sub_cancel]; exact hz⟩
    by_cases h : k = j
    · subst k; rw [map_sub,hp,sub_self]
    · have ht : k.val < j.val := by have := Fin.val_injective.ne h; omega
      rw [map_sub,hx.2 k ht,hv k ht,sub_self]

include T in
theorem origin (h : ∀ j, Mixed.Origin (H j).connection) : Mixed.Origin E.connection :=
  T.levels.origin h

end Blocks

end Blocks

end
end SharpPeriods.Filtered
