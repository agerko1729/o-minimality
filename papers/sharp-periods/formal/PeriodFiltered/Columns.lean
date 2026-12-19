module

public import PeriodFiltered.Cohomology

@[expose] public section

/-!
# Mixed connecting maps for projective columns
-/

namespace SharpPeriods.Filtered

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Ordered columns of a finite incidence diagram
-/

section Index

open Cartan
open scoped Classical

variable {s : ℕ} {J : Fin s → Type} [∀ i, Fintype (J i)] (B : Index (Σ i, J i)) (D : ∀ i, Index (J i))

/-- Off-diagonal incidences only move to later columns. -/
structure Ordered : Prop where
  within : ∀ i b c, (D i).below b c → B.below ⟨i,b⟩ ⟨i,c⟩
  same : ∀ i b c, B.sign ⟨i,b⟩ ⟨i,c⟩ = (D i).sign b c
  later : ∀ j k, B.sign j k ≠ 0 → k.1 ≤ j.1

abbrev part (M : (Σ i, J i) → Type) (i : Fin s) := fun x : J i => M ⟨i,x⟩

namespace Ordered

variable {B D} (h : Ordered B D) {V : (Σ i, J i) → Type} [∀ j, AddCommGroup (V j)]
  (T : Diagram B V) (i : Fin s)

def column : Diagram (D i) (part V i) where
  map g := T.map (h.within i _ _ g)
  comp f g := T.comp (h.within i _ _ f) (h.within i _ _ g)

theorem term (j k : J i) (x : V ⟨i,k⟩) :
    B.sign ⟨i,j⟩ ⟨i,k⟩ • T.send ⟨i,j⟩ ⟨i,k⟩ x = (D i).sign j k • (h.column T i).send j k x := by
  rw [h.same]
  by_cases he : (D i).sign j k = 0
  · simp [he]
  have hg := ((D i).lower _ _ he).1
  rw [Diagram.send,dite_eq_left (h.within i _ _ hg),Diagram.send,dite_eq_left hg]
  rfl

theorem boundary (x : ∀ j, V j) (hx : ∀ (j : Fin s), j < i → ∀ k, x ⟨j,k⟩ = 0) (a : J i) :
    T.boundary x ⟨i,a⟩ = (h.column T i).boundary (fun j => x ⟨i,j⟩) a := by
  change (∑ j, B.sign ⟨i,a⟩ j • T.send ⟨i,a⟩ j (x j)) = _
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun k _ => h.term T i a k _
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases he : B.sign ⟨i,a⟩ ⟨j,k⟩ = 0
    · rw [he,zero_smul]
    have ht : j < i := lt_of_le_of_ne (h.later _ _ he) hj
    rw [hx j ht,map_zero,smul_zero]
  · simp

end Ordered

end Index

/-!
## The column differential and the connecting operator
-/

section Data

open Cartan SharpPeriods.Lattice
open scoped Classical

namespace Ordered

variable {s : ℕ} {J : Fin s → Type} [∀ i, Fintype (J i)] {B : Index (Σ i, J i)}
  {D : ∀ i, Index (J i)} (h : Ordered B D)
  {I R : (Σ i, J i) → Type} [∀ j, Fintype (I j)] [∀ j, CommRing (R j)]
  (T : Data B I R) (i : Fin s)

def data : Data (D i) (part I i) (part R i) where
  frame j := T.frame ⟨i,j⟩
  commute j := T.commute ⟨i,j⟩
  map g := T.map (h.within i _ _ g)
  closed g := T.closed (h.within i _ _ g)
  comp f g := T.comp (h.within i _ _ f) (h.within i _ _ g)

def take (x : Cochains I R) : Cochains (part I i) (part R i) := fun j => x ⟨i,j⟩

def above (x : Cochains I R) := ∀ (j : Fin s), j < i → ∀ k, x ⟨j,k⟩ = 0

theorem differential {x : Cochains I R} (hx : above i x) :
    take i (T.differential x) = (h.data T i).differential (take i x) := by
  funext j
  have he := h.boundary T.diagram i x hx j
  change exterior _ _ + signMap _ _ (T.diagram.boundary x ⟨i,j⟩) = _
  rw [he]; rfl

variable {K : Type} [Field K] [∀ j, Algebra K (R j)] {n : ℕ} {F : Calculus K (Fin n)}
  {U : Data B (total (Fin n) I) R} (u : U.Absolute F)

include u in
theorem absolute : (h.data U i).Absolute F where
  adapted _ _ g := u.adapted _ _ (h.within i _ _ g)
  scalar _ _ g := u.scalar _ _ (h.within i _ _ g)
  const j := u.const ⟨i,j⟩
  lift j := u.lift ⟨i,j⟩

def projection : Cochains I R →ₗ[K] Cochains (part I i) (part R i) where
  toFun := take i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem deriv {x : Cochains I R} (hx : above i x) :
    take i (u.relative.d x) = (h.absolute i u).relative.d (take i x) :=
  h.differential u.adapted.rel i hx

theorem action {x : Cochains I R} (hx : above i x) (j : Fin n) :
    take i (u.lifts.op j x) = (h.absolute i u).lifts.op j (take i x) := by
  have hy : above i (up (H := Fin n) x) := by
    intro k hk l
    change embed (x ⟨k,l⟩) = 0
    rw [hx k hk l,map_zero]
  exact congrArg (Cartan.one j) (h.differential U i hy)

end Ordered

end Data

/-!
## Extension of a cochain by zero in other columns
-/

section Embed

open Cartan SharpPeriods.Lattice
open scoped Classical

namespace Ordered

variable {s : ℕ} {J : Fin s → Type} {I R : (Σ i, J i) → Type} [∀ j, CommRing (R j)] (i : Fin s)

abbrev terms (I R : (Σ i, J i) → Type) := fun k => Cochains (part I k) (part R k)

def put (x : terms I R i) : Cochains I R := fun u => Pi.single (M := terms I R) i x u.1 u.2

theorem take_put (x : terms I R i) : take i (put i x) = x :=
  Pi.single_eq_same i x

theorem take_zero {k : Fin s} (h : k ≠ i) (x : terms I R i) : take k (put i x) = 0 :=
  Pi.single_eq_of_ne h x

theorem put_alternates {x : terms I R i} (hx : Alternates x) : Alternates (put i x) := by
  rintro ⟨k,l⟩
  change Skew (take k (put i x) l)
  by_cases h : k = i
  · subst k; rw [take_put]; exact hx l
  · rw [take_zero i h]; exact (Cartan.forms _ _).zero_mem

variable {K : Type} [Field K] [∀ j, Algebra K (R j)]

def first := higher (projection (K := K) (R := R) (I := I))

theorem first_iff (x : Cochains I R) : x ∈ first (K := K) (R := R) (I := I) i.val ↔ above i x :=
  ⟨fun h j hj => congrFun (h j hj),fun h j hj => funext (h j hj)⟩

theorem put_first (x : terms I R i) : put i x ∈ first (K := K) (R := R) (I := I) i.val :=
  fun j hj => take_zero i (ne_of_lt (show j < i from hj)) x

theorem first_end : first (K := K) (R := R) (I := I) s ≤ ⊥ := by
  intro x hx
  change x = 0
  funext u
  exact congrFun (hx u.1 u.1.isLt) u.2

end Ordered

end Embed

/-!
## Geometric origin on a finite ordered diagram
-/

section Total

open Cartan SharpPeriods.Lattice
open scoped Classical

namespace Ordered

variable {s : ℕ} {J : Fin s → Type} [∀ i, Fintype (J i)] {B : Index (Σ i, J i)}
  {D : ∀ i, Index (J i)} (h : Ordered B D)
  {I R : (Σ i, J i) → Type} [∀ j, Fintype (I j)] [∀ j, CommRing (R j)]
  {K : Type} [Field K] [∀ j, Algebra K (R j)] {n : ℕ} {F : Calculus K (Fin n)}
  {U : Data B (total (Fin n) I) R} (u : U.Absolute F)

include h in
theorem upper (k : ℕ) : MapsTo u.relative.d (first (K := K) (R := R) (I := I) k) (first (K := K) (R := R) (I := I) k) := by
  intro x hx i hi
  change take i (u.relative.d x) = 0
  have ht : take i x = 0 := hx i hi
  rw [h.deriv i u ((first_iff i x).mp (higher_le _ hi.le hx)),ht,map_zero]

theorem blocks : Blocks u.lifts (fun i => (h.absolute i u).lifts) (projection (K := K) (R := R) (I := I)) where
  complete := first_end
  closed i x hx hc := by
    refine ⟨fun j => hc.1 ⟨i,j⟩,?_⟩
    change (h.absolute i u).relative.d (take i x) = 0
    rw [← h.deriv i u ((first_iff i x).mp hx),show u.relative.d x = 0 from hc.2]
    rfl
  horizontal i j x hx := h.action i u ((first_iff i x).mp hx) j
  exact i _ hy := by
    obtain ⟨x,hx,rfl⟩ := hy
    have ht := put_first (K := K) i x
    refine ⟨u.relative.d (put i x),⟨_,put_alternates i hx,rfl⟩,h.upper u i.val ht,?_⟩
    change take i (u.relative.d (put i x)) = _
    rw [h.deriv i u ((first_iff i _).mp ht),take_put]

theorem origin (g : ∀ i, Mixed.Origin (h.absolute i u).connection) : Mixed.Origin u.connection :=
  (h.blocks u).origin g

end Ordered

end Total

/-!
## Mixed connecting maps for projective columns
-/

section Projective

open Cartan SharpPeriods.Lattice Koszul
open scoped Classical

namespace Ordered

variable {s : ℕ} {J : Fin s → Type} [∀ i, Fintype (J i)] {B : Index (Σ i, J i)}
  {D : ∀ i, Index (J i)} (h : Ordered B D) {K : Type} [Field K]
  {R : (Σ i, J i) → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (T : Spread.Family K B R)

def family (i : Fin s) : Spread.Family K (D i) (part R i) where
  patch x := T.patch ⟨i,x⟩
  map g := T.map (h.within i _ _ g)
  comp f g := T.comp (h.within i _ _ f) (h.within i _ _ g)
  preserves g := T.preserves (h.within i _ _ g)

theorem family_origin {n : ℕ} {F : Calculus K (Fin n)} (u : Spread.Commuting F)
    (g : ∀ i, Mixed.Origin ((h.family T i).connection u)) : Mixed.Origin (T.connection u) :=
  h.origin (T.absolute u) g

end Ordered

variable {s : ℕ} {ι : Fin s → Type} [∀ i, LinearOrder (ι i)] [∀ i, Fintype (ι i)]
  {B : Index (Σ i, Face (ι i))} {K : Type} [Field K]
  {R : (Σ i, Face (ι i)) → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (T : Spread.Family K B R)

/-- Arbitrarily many smooth projective components. The horizontal
incidence is triangular and the vertical incidence is Čech. -/
def Projective := ∃ h : Ordered B (fun i => index (ι i)), ∀ i, Nonempty (Proper.Atlas (h.family T i))

variable {T} {n : ℕ} {F : Calculus K (Fin n)} (u : Spread.Commuting F)

theorem Projective.origin (p : Projective T) : Mixed.Origin (T.connection u) := by
  obtain ⟨h,hp⟩ := p
  exact h.family_origin T u fun i => .proper ((hp i).some.full u)

end Projective

end
end SharpPeriods.Filtered
