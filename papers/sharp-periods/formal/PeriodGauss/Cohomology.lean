module

public import PeriodDescent.Realization
public import PeriodGauss.Arithmetic

@[expose] public section

/-!
# From integral divisibility to global nilpotence
-/

namespace SharpPeriods.Gauss

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A connection on cocycles modulo coboundaries
-/

section Cycle

open SharpPeriods.Lattice Descent

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The two subspaces in one degree of the relative cochain
complex. They can also describe a horizontal subquotient. -/
structure Groups (K M : Type*) [Field K] [AddCommGroup M] [Module K M] where
  closed : Submodule K M
  exact : Submodule K M
  le : exact ≤ closed

namespace Groups

variable (C : Groups K M)

def coboundaries : Submodule K C.closed := C.exact.comap C.closed.subtype

abbrev Cohomology := C.closed ⧸ C.coboundaries

/-- Arbitrarily extend the quotient projection linearly off
the subspace of cocycles. Only its values on cocycles are used. -/
def quotient : M →ₗ[K] C.Cohomology := C.coboundaries.mkQ.exists_extend.choose

theorem projects (x : C.closed) : C.quotient x = C.coboundaries.mkQ x :=
  DFunLike.congr_fun C.coboundaries.mkQ.exists_extend.choose_spec x

theorem rep_exists (v : C.Cohomology) : ∃ x ∈ C.closed, C.quotient x = v := by
  obtain ⟨x,hx⟩ := C.coboundaries.mkQ_surjective v
  exact ⟨x,x.2,(C.projects x).trans hx⟩

def rep (v : C.Cohomology) := (C.rep_exists v).choose

theorem rep_mem (v : C.Cohomology) : C.rep v ∈ C.closed := (C.rep_exists v).choose_spec.1

@[simp] theorem quotient_rep (v : C.Cohomology) : C.quotient (C.rep v) = v := (C.rep_exists v).choose_spec.2

theorem class_zero {x : M} (hx : x ∈ C.closed) : C.quotient x = 0 ↔ x ∈ C.exact := by
  rw [show C.quotient x = _ from C.projects ⟨x,hx⟩]
  exact Submodule.Quotient.mk_eq_zero _

theorem class_eq {x y : M} (hx : x ∈ C.closed) (hy : y ∈ C.closed) : C.quotient x = C.quotient y ↔ x-y ∈ C.exact := by
  rw [← C.class_zero (C.closed.sub_mem hx hy),map_sub,sub_eq_zero]

end Groups

/-- On cochains the coordinate derivations need commute only
modulo boundaries. -/
structure Lift (C : Groups K M) (D : Calculus K ι) where
  op : ι → M →+ M
  product : ∀ i (k : K) x, op i (k • x) = D.diff i k • x + k • op i x
  closed : ∀ i, MapsTo (op i) C.closed C.closed
  exact : ∀ i, MapsTo (op i) C.exact C.exact
  commutator : ∀ i j x, x ∈ C.closed → op i (op j x) - op j (op i x) ∈ C.exact

namespace Lift

variable {C : Groups K M} {D : Calculus K ι} (L : Lift C D)

def act (i : ι) (v : C.Cohomology) := C.quotient (L.op i (C.rep v))

theorem act_eq {x : M} (hx : x ∈ C.closed) (i : ι) : L.act i (C.quotient x) = C.quotient (L.op i x) := by
  have hp := C.rep_mem (C.quotient x)
  have he := (C.class_eq hp hx).mp (C.quotient_rep _)
  refine (C.class_eq (L.closed i hp) (L.closed i hx)).mpr ?_
  rw [← map_sub]
  exact L.exact i he

def action (i : ι) : C.Cohomology →+ C.Cohomology where
  toFun := L.act i
  map_zero' := by rw [← map_zero C.quotient,L.act_eq C.closed.zero_mem,map_zero]
  map_add' u v := by
    obtain ⟨x,hx,rfl⟩ := C.rep_exists u
    obtain ⟨y,hy,rfl⟩ := C.rep_exists v
    rw [← map_add,L.act_eq (C.closed.add_mem hx hy),L.act_eq hx,L.act_eq hy,map_add,map_add]

def connection : Descent.Connection D C.Cohomology where
  op := L.action
  product i k v := by
    obtain ⟨x,hx,rfl⟩ := C.rep_exists v
    change L.act i (k • C.quotient x) = _ + k • L.act i (C.quotient x)
    rw [← map_smul,L.act_eq (C.closed.smul_mem k hx),L.act_eq hx,L.product,map_add,map_smul,map_smul]
  commute i j v := by
    obtain ⟨x,hx,rfl⟩ := C.rep_exists v
    change L.act i (L.act j (C.quotient x)) = L.act j (L.act i (C.quotient x))
    rw [L.act_eq hx,L.act_eq hx,L.act_eq (L.closed j hx),L.act_eq (L.closed i hx)]
    exact (C.class_eq (L.closed i (L.closed j hx)) (L.closed j (L.closed i hx))).mpr (L.commutator i j x hx)

theorem iterate {x : M} (hx : x ∈ C.closed) (i : ι) (k : ℕ) :
    (L.connection.op i)^[k] (C.quotient x) = C.quotient ((L.op i)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact L.act_eq ((L.closed i).iterate k hx) i

end Lift

end Cycle

/-!
## Integral relative cohomology and its coefficient ring
-/

section Lattice

open SharpPeriods.Lattice Arithmetic Descent
open scoped Classical

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (C : Groups K M)
  (S : Subring K) (Λ : Submodule S M)

namespace Groups

def integral := Λ ⊓ C.closed.restrictScalars S

def classes : Submodule S C.Cohomology := (C.integral S Λ).map (C.quotient.restrictScalars S)

theorem mem_classes (v : C.Cohomology) :
    v ∈ C.classes S Λ ↔ ∃ x ∈ Λ, x ∈ C.closed ∧ C.quotient x = v := by
  exact ⟨fun ⟨x,⟨hx,hc⟩,hv⟩ => ⟨x,hx,hc,hv⟩,fun ⟨x,hx,hc,hv⟩ => ⟨x,⟨hx,hc⟩,hv⟩⟩

/-- A model whose integral cocycle classes span and whose
image in characteristic-zero cohomology is finitely generated.
The ring may contain transcendental coefficients. -/
structure Finite : Prop where
  generated : Generated S
  finite : (C.classes S Λ).FG
  spans : ⊤ ≤ Submodule.span K (C.classes S Λ : Set C.Cohomology)

end Groups

variable {r : ℕ}

theorem coordinates (F : Descent.Basis K M r) (hs : Generated S) (hf : Λ.FG) :
    ∃ T : Subring K, Generated T ∧ ∀ x ∈ Λ, ∀ a, F x a ∈ T := by
  obtain ⟨s,rfl⟩ := hs
  obtain ⟨w,hw⟩ := hf
  let U := (s : Set K) ∪ ⋃ a, (fun x => F x a) '' (w : Set M)
  have hu : U.Finite := s.finite_toSet.union (finite_iUnion fun _ => w.finite_toSet.image _)
  let T := Subring.closure U
  have hi : Subring.closure (s : Set K) ≤ T := Subring.closure_mono subset_union_left
  refine ⟨T,Generated.of_finite hu,?_⟩
  rw [← hw]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact fun a => Subring.subset_closure (.inr (mem_iUnion.mpr ⟨a,x,hx,rfl⟩))
  | zero => intro a; rw [map_zero]; exact T.zero_mem
  | add x y _ _ hx hy => intro a; rw [map_add]; exact T.add_mem (hx a) (hy a)
  | smul a x _ hx =>
    intro b
    change F ((a:K) • x) b ∈ T
    rw [map_smul]
    exact T.mul_mem (hi a.2) (hx b)

variable {C S Λ}

theorem Groups.Finite.coordinates (h : C.Finite S Λ) (F : Descent.Basis K C.Cohomology r) :
    ∃ T : Subring K, Generated T ∧ ∀ x ∈ Λ, x ∈ C.closed → ∀ a, F (C.quotient x) a ∈ T := by
  obtain ⟨T,ht,hv⟩ := Gauss.coordinates S (C.classes S Λ) F h.generated h.finite
  exact ⟨T,ht,fun x hx hc => hv _ ((C.mem_classes S Λ _).mpr ⟨x,hx,hc,rfl⟩)⟩

end Lattice

/-!
## From integral divisibility to global nilpotence
-/

section Nil

open SharpPeriods.Lattice Arithmetic Descent Horizontal.Principal

variable {K : Type} {M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  {n r d : ℕ} {D : Calculus K (Fin n)} {C : Groups K M} (L : Lift C D) (S : Subring K) (Λ : Submodule S M)

/-- Divisibility on integral cochains, up to a characteristic-zero
coboundary. The cochain left after division need not be assumed
closed. -/
def Lift.Divisible (m : ℕ → Fin n → ℕ) :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i x, x ∈ Λ → x ∈ C.closed →
    ∃ y ∈ Λ, (L.op i)^[p*m p i] x - p • y ∈ C.exact

variable {S Λ L} (F : Descent.Basis K C.Cohomology r) {m : ℕ → Fin n → ℕ}

theorem Lift.Divisible.closed {p : ℕ} (hp : p.Prime) {x y : M} (hx : x ∈ C.closed) (he : x - p • y ∈ C.exact) :
    y ∈ C.closed := by
  have hh : (p:K) • y ∈ C.closed := by
    rw [Nat.cast_smul_eq_nsmul]
    simpa using C.closed.sub_mem hx (C.le he)
  have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simpa [smul_smul,hn] using C.closed.smul_mem (p:K)⁻¹ hh

theorem Lift.Divisible.bounded (h : L.Divisible S Λ m) (hf : C.Finite S Λ) (v : C.Cohomology)
    (hv : v ∈ C.classes S Λ) : Bounded L.connection F m v := by
  obtain ⟨x,hx,hc,rfl⟩ := (C.mem_classes S Λ v).mp hv
  obtain ⟨T,hT,ht⟩ := hf.coordinates F
  refine ⟨T,hT,?_⟩
  filter_upwards [h] with p hq hp i b
  obtain ⟨y,hy,he⟩ := hq hp i x hx hc
  have h' := (L.closed i).iterate (p*m p i) hc
  have cy := Lift.Divisible.closed hp h' he
  have hm := (C.class_eq h' (C.closed.toAddSubmonoid.nsmul_mem cy p)).mpr he
  refine ⟨F (C.quotient y) b,ht _ hy cy b,?_⟩
  rw [L.iterate hc,hm,map_nsmul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]

variable [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d) (hD : Extends D ordinary)

include E hD in
theorem Lift.Divisible.arithmetic (h : L.Divisible S Λ m) (hf : C.Finite S Λ) :
    L.connection.Arithmetic F := arithmetic_span E hD hf.spans (h.bounded F hf)

end Nil

end
end SharpPeriods.Gauss
