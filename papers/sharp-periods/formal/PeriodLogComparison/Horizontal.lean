module

public import PeriodCoframe.Diagram
public import PeriodMixed.Operations

@[expose] public section

/-!
# Naturality of the Gauss–Manin connecting map
-/

namespace SharpPeriods.LogComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Natural transformations of de Rham diagrams
-/

section Natural

open Cartan
open scoped Classical

variable {J : Type} [Fintype J] {B : Index J} {I L R S : J → Type}
  [∀ j, Fintype (I j)] [∀ j, Fintype (L j)] [∀ j, CommRing (R j)] [∀ j, CommRing (S j)]
  (T : Data B I R) (U : Data B L S)

/-- A chartwise pullback preserving the differential and restrictions. -/
structure Natural where
  map : ∀ j, Cartan.Map (I j) (L j) (R j) (S j)
  closed : ∀ j, (map j).Closed (T.frame j) (U.frame j)
  natural : ∀ {i j} (g : B.below i j), (U.map g).compose (map i) = (map j).compose (T.map g)

namespace Natural

variable {T U} (M : Natural T U)

def pull : Cochains I R →+ Cochains L S := combine fun j => (M.map j).pull

theorem skew {x : Cochains I R} (h : Alternates x) : Alternates (M.pull x) := fun j => (M.map j).skew (h j)

theorem signs (x : Cochains I R) : M.pull (Cartan.signs I R x) = Cartan.signs L S (M.pull x) :=
  funext fun j => (M.map j).sign _

theorem send (i j : J) (x : Form (I i) (R i)) :
    (M.map j).pull (T.diagram.send j i x) = U.diagram.send j i ((M.map i).pull x) := by
  by_cases g : B.below i j
  · simp only [Diagram.send,dite_eq_left g]
    change (M.map j).pull ((T.map g).pull x) = (U.map g).pull ((M.map i).pull x)
    rw [Map.composition,Map.composition,M.natural]
  · simp [Diagram.send,g]

theorem boundary (x : Cochains I R) : M.pull (T.boundary x) = U.boundary (M.pull x) := by
  funext j
  change (M.map j).pull (∑ i, B.sign j i • T.diagram.send j i (x i)) =
    ∑ i, B.sign j i • U.diagram.send j i ((M.map i).pull (x i))
  simp only [map_sum,map_zsmul,M.send]

theorem internal {x : Cochains I R} (h : Alternates x) : M.pull (T.internal x) = U.internal (M.pull x) :=
  funext fun j => ((M.closed j).exterior (h j)).symm

theorem differential {x : Cochains I R} (h : Alternates x) :
    M.pull (T.differential x) = U.differential (M.pull x) := by
  rw [T.differential_apply,map_add,M.signs,M.boundary,M.internal h,U.differential_apply]

end Natural

def Above (k : ℕ) (x : Cochains I R) := ∀ j, (B.degree j).val < k → x j = 0

theorem leading_d {k : ℕ} {x : Cochains I R} (h : Above (B := B) k x) (j : J) (hj : (B.degree j).val ≤ k) :
    T.differential x j = exterior (T.frame j) (x j) := by
  have he : T.boundary x j = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases e : B.sign j i = 0
    · rw [e,zero_smul]
    · rw [h i (by have := (B.lower _ _ e).2; omega),map_zero,smul_zero]
  change _ + signMap _ _ (T.boundary x j) = _
  rw [he,map_zero,add_zero]; rfl

end Natural

/-!
## Passing pole reduction through the incidence filtration
-/

section Columns

open Cartan
open scoped Classical

variable {J : Type} [Fintype J] {B : Index J} {I L R S : J → Type}
  [∀ j, Fintype (I j)] [∀ j, Fintype (L j)] [∀ j, CommRing (R j)] [∀ j, CommRing (S j)]
  {T : Data B I R} {U : Data B L S}

omit [Fintype J] [∀ j, Fintype (I j)] in
theorem minus {x y : Cochains I R} (hx : Alternates x) (hy : Alternates y) : Alternates (x-y) :=
  fun j => (forms (I j) (R j)).sub_mem (show x j ∈ forms _ _ from hx j) (show y j ∈ forms _ _ from hy j)

namespace Natural

variable (M : Natural T U)

def Local := ∀ (j : J) (w : Form (L j) (S j)) (e : Form (I j) (R j)), Skew w → Skew e →
  exterior (U.frame j) w = (M.map j).pull e →
  ∃ x : Form (I j) (R j), ∃ y : Form (L j) (S j), Skew x ∧ Skew y ∧ w + exterior (U.frame j) y = (M.map j).pull x

variable {M} (h : M.Local) {k : ℕ} {w : Cochains L S} {e : Cochains I R}

include h in
theorem Local.leading (hw : Alternates w) (he : Alternates e) (hd : U.differential w = M.pull e)
    (hz : Above (B := B) k w) :
    ∃ (x : Cochains I R) (y : Cochains L S), Alternates x ∧ Alternates y ∧
      Above (B := B) (k+1) (w + U.differential y - M.pull x) := by
  have hh (j : J) : ∃ (a : Form (I j) (R j)) (b : Form (L j) (S j)), Skew a ∧ Skew b ∧
      ((B.degree j).val < k → b = 0) ∧
      ((B.degree j).val ≤ k → w j + exterior (U.frame j) b = (M.map j).pull a) := by
    by_cases e' : (B.degree j).val = k
    · obtain ⟨x,y,hx,hy,hh⟩ := h j (w j) (e j) (hw j) (he j)
        ((leading_d U hz j e'.le).symm.trans (congrFun hd j))
      exact ⟨x,y,hx,hy,fun ht => (by omega),fun _ => hh⟩
    · refine ⟨0,0,(forms _ _).zero_mem,(forms _ _).zero_mem,fun _ => rfl,fun hj => ?_⟩
      rw [hz j (by omega),map_zero,map_zero,add_zero]
  choose x y hx hy hi hj using hh
  refine ⟨x,y,hx,hy,fun j hu => ?_⟩
  change w j + U.differential y j - (M.map j).pull (x j) = 0
  rw [leading_d U hi j (by omega),hj j (by omega),sub_self]

include h in
theorem Local.solve (m : ℕ) (hm : B.levels ≤ k + m) (hw : Alternates w) (he : Alternates e)
    (hd : U.differential w = M.pull e) (hz : Above (B := B) k w) :
    ∃ (x : Cochains I R) (y : Cochains L S), Alternates x ∧ Alternates y ∧ w + U.differential y = M.pull x := by
  induction m generalizing k w e with
  | zero =>
    have h₀ : w = 0 := funext fun j => hz j ((B.degree j).isLt.trans_le (by omega))
    exact ⟨0,0,fun _ => (forms _ _).zero_mem,fun _ => (forms _ _).zero_mem,by simp [h₀]⟩
  | succ m ih =>
    obtain ⟨x,y,hx,hy,hh⟩ := h.leading hw he hd hz
    have hr : U.differential (w + U.differential y - M.pull x) = M.pull (e - T.differential x) := by
      rw [map_sub,map_add,U.square hy,add_zero,hd,map_sub,M.differential hx]
    obtain ⟨a,b,ha,hb,hg⟩ := ih (k := k+1) (by omega) (minus (hw.add (U.skew hy)) (M.skew hx))
      (minus he (T.skew hx)) hr hh
    refine ⟨x+a,y+b,hx.add ha,hy.add hb,?_⟩
    rw [map_add,map_add,← hg]
    abel

include h in
theorem Local.reduce (hw : Alternates w) (he : Alternates e) (hd : U.differential w = M.pull e) :
    ∃ (x : Cochains I R) (y : Cochains L S), Alternates x ∧ Alternates y ∧ w + U.differential y = M.pull x :=
  h.solve B.levels (k := 0) (by omega) hw he hd (fun _ he => (Nat.not_lt_zero _ he).elim)

end Natural

end Columns

/-!
## Pullback on relative cohomology
-/

section Groups

open Cartan
open scoped Classical

namespace Natural

variable {J : Type} [Fintype J] {B : Index J} {I L R S : J → Type}
  [∀ j, Fintype (I j)] [∀ j, Fintype (L j)] [∀ j, CommRing (R j)] [∀ j, CommRing (S j)]
  {T : Data B I R} {U : Data B L S} (M : Natural T U)
  (K : Type) [Field K] [∀ j, Algebra K (R j)] [∀ j, Algebra K (S j)]

def Scalar := ∀ j a, (M.map j).ring (algebraMap K (R j) a) = algebraMap K (S j) a

variable {K} (t : T.Relative K) (u : U.Relative K)

theorem cycles {x : Cochains I R} (hx : x ∈ t.groups.closed) : M.pull x ∈ u.groups.closed := by
  refine ⟨M.skew hx.1,?_⟩
  change U.differential (M.pull x) = 0
  rw [← M.differential hx.1,show T.differential x = 0 from hx.2,map_zero]

theorem boundaries {x : Cochains I R} (hx : x ∈ t.groups.exact) : M.pull x ∈ u.groups.exact := by
  obtain ⟨w,hw,rfl⟩ := hx
  exact ⟨M.pull w,M.skew hw,(M.differential hw).symm⟩

namespace Scalar

variable {M} (s : M.Scalar K)

def linear : Cochains I R →ₗ[K] Cochains L S where
  toAddHom := M.pull.toAddHom
  map_smul' a x := by
    funext j
    change (M.map j).pull ((a • x) j) = (a • M.pull x) j
    rw [scalars,scalars,Cartan.Map.pull_smul,s]
    rfl

def toClass := u.groups.quotient.comp (s.linear.comp t.groups.closed.subtype)

theorem kernel : t.groups.coboundaries ≤ (toClass t u s).ker := by
  intro x hx
  exact (u.groups.class_zero (M.cycles t u x.2)).mpr (M.boundaries t u hx)

def induced : t.groups.Cohomology →ₗ[K] u.groups.Cohomology := t.groups.coboundaries.liftQ _ (kernel t u s)

theorem projects {x : Cochains I R} (hx : x ∈ t.groups.closed) :
    induced t u s (t.groups.quotient x) = u.groups.quotient (M.pull x) := by
  rw [show t.groups.quotient x = _ from t.groups.projects ⟨x,hx⟩]; rfl

variable (h : M.Local) (hf : Function.Injective M.pull)

include h hf in
theorem bijective : Function.Bijective (induced t u s) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    obtain ⟨a,ha,rfl⟩ := t.groups.rep_exists x
    change induced t u s (t.groups.quotient a) = 0 at hx
    rw [projects t u s ha] at hx
    obtain ⟨w,hw,hg⟩ := (u.groups.class_zero (M.cycles t u ha)).mp hx
    obtain ⟨b,y,hb,hy,he⟩ := h.reduce hw ha.1 hg
    apply (t.groups.class_zero ha).mpr
    refine ⟨b,hb,hf ?_⟩
    change M.pull (T.differential b) = _
    rw [M.differential hb,← he,map_add,U.square hy,add_zero]
    exact hg
  · intro x
    obtain ⟨w,hw,rfl⟩ := u.groups.rep_exists x
    have he : U.differential w = M.pull 0 := (show U.differential w = 0 from hw.2).trans (map_zero _).symm
    obtain ⟨b,y,hb,hy,hg⟩ := h.reduce hw.1 (alternating K I R).zero_mem he
    have hc : b ∈ t.groups.closed := by
      refine ⟨hb,hf ?_⟩
      change M.pull (T.differential b) = M.pull 0
      rw [M.differential hb,← hg,map_add,U.square hy,add_zero,he]
    refine ⟨t.groups.quotient b,?_⟩
    rw [projects t u s hc]
    exact (u.groups.class_eq (M.cycles t u hc) hw).mpr ⟨y,hy,by rw [← hg,add_sub_cancel_left]; rfl⟩

end Scalar
end Natural

end Groups

/-!
## Naturality of the Gauss–Manin connecting map
-/

section Adapted

open Cartan SharpPeriods.Lattice
open scoped Classical

namespace Natural

variable {K J H : Type} [Field K] [Fintype J] [Fintype H] {B : Index J} {I L R S : J → Type}
  [∀ j, Fintype (I j)] [∀ j, Fintype (L j)] [∀ j, CommRing (R j)] [∀ j, CommRing (S j)]
  [∀ j, Algebra K (R j)] [∀ j, Algebra K (S j)] {D : Calculus K H}
  {T : Data B (total H I) R} {U : Data B (total H L) S}
  (t : T.Absolute D) (u : U.Absolute D) (M : Natural T U)

structure Horizontal : Prop where
  adapted : ∀ j, (M.map j).Adapted
  scalar : M.Scalar K

namespace Horizontal

variable {M} (h : M.Horizontal (K := K))

def rel : Natural t.adapted.rel u.adapted.rel where
  map j := (M.map j).rel
  closed j := (h.adapted j).closed (M.closed j)
  natural g := by
    change (U.map g).rel.compose (M.map _).rel = (M.map _).rel.compose (T.map g).rel
    rw [← Map.rel_compose _ _ (u.adapted _ _ g),M.natural,Map.rel_compose _ _ (h.adapted _)]

theorem scalars : (rel t u h).Scalar K := h.scalar

theorem base (w : Cochains (total H I) R) :
    Cartan.base (M.pull w) = (rel t u h).pull (Cartan.base w) := funext fun j => (h.adapted j).vertical _

theorem one {w : Cochains (total H I) R} (hw : Cartan.base w = 0) (i : H) :
    Cartan.one i (M.pull w) = (rel t u h).pull (Cartan.one i w) := by
  funext j
  change first i ((M.map j).pull (w j)) = _
  rw [(h.adapted j).first,show vertical (w j) = 0 from congrFun hw j,Map.extra_zero,add_zero]
  rfl

def map := Scalar.induced t.relative u.relative (scalars t u h)

theorem projects {x : Cochains I R} (hx : x ∈ t.groups.closed) :
    map t u h (t.groups.quotient x) = u.groups.quotient ((rel t u h).pull x) :=
  Scalar.projects _ _ _ hx

theorem rule (i : H) (x : t.groups.Cohomology) :
    map t u h (t.connection.op i x) = u.connection.op i (map t u h x) := by
  obtain ⟨a,ha,rfl⟩ := t.groups.rep_exists x
  let v := up (H := H) a
  have hv : Alternates v := ha.1.up
  have hb : Cartan.base v = a := base_up _
  have hu : Cartan.base (M.pull v) = (rel t u h).pull a := by rw [base t u h,hb]
  have hc : Cartan.base (M.pull v) ∈ u.groups.closed := by rw [hu]; exact (rel t u h).cycles t.relative u.relative ha
  have hz : Cartan.base (T.differential v) = 0 := by rw [t.adapted.base_diff,hb]; exact ha.2
  have ht : t.connection.op i (t.groups.quotient a) = t.groups.quotient (Cartan.one i (T.differential v)) := by
    rw [← hb]; exact t.connecting hv (hb.symm ▸ ha) i
  have hd : Cartan.one i (T.differential v) ∈ t.groups.closed := t.lifts.closed i ha
  rw [ht,projects t u h hd,projects t u h ha,← hu,u.connecting (M.skew hv) hc i,← M.differential hv,one t u h hz i]

theorem bijective (hl : (rel t u h).Local) (hf : Function.Injective (rel t u h).pull) :
    Function.Bijective (map t u h) := Scalar.bijective _ _ _ hl hf

end Horizontal
end Natural

end Adapted

end
end SharpPeriods.LogComparison
