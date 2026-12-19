module

public import PeriodCartan.Curvature
public import PeriodGauss.Cohomology

@[expose] public section

/-!
# The Gauss–Manin action is the connecting morphism
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The relative complex over a coefficient field
-/

section Field

open SharpPeriods.Lattice
open scoped Classical

variable {K H J : Type*} {I R : J → Type*} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

theorem scalars (a : K) (x : Cochains I R) (i : J) :
    (a • x) i = algebraMap K (R i) a • x i := funext fun _ => Algebra.smul_def _ _

def alternating (K : Type*) [Field K] (I R : J → Type*) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] :
    Submodule K (Cochains I R) where
  carrier := {x | Alternates x}
  zero_mem' j := (forms _ _).zero_mem
  add_mem' hx hy := hx.add hy
  smul_mem' a x hx i := by rw [scalars]; exact (forms _ _).smul_mem _ (hx i)

theorem signs_smul (a : K) (x : Cochains I R) : signs I R (a • x) = a • signs I R x := by
  funext i
  change signMap _ _ ((a • x) i) = _
  rw [scalars,map_smul,scalars]
  rfl

theorem up_smul (a : K) (x : Cochains I R) : up (H := H) (a • x) = a • up x := by
  funext i
  change embed ((a • x) i) = _
  rw [scalars,map_smul,scalars]
  rfl

theorem one_smul (i : H) (a : K) (x : Cochains (total H I) R) : one i (a • x) = a • one i x := by
  funext j
  change first i ((a • x) j) = _
  rw [scalars,map_smul,scalars]
  rfl

namespace Data

variable [Fintype J] [∀ j, Fintype (I j)] {B : Index J} (T : Data B I R)

def Scalar (K : Type*) [Field K] [∀ j, Algebra K (R j)] :=
  ∀ i j (g : B.below i j) (a : K), (T.map g).ring (algebraMap K (R i) a) = algebraMap K (R j) a

structure Relative (K : Type*) [Field K] [∀ j, Algebra K (R j)] : Prop where
  scalar : T.Scalar K
  const : ∀ j i (k : K), (T.frame j i).op (algebraMap K (R j) k) = 0

variable {T}

theorem Scalar.boundary (h : T.Scalar K) (a : K) (x : Cochains I R) : T.boundary (a • x) = a • T.boundary x := by
  funext j
  rw [scalars]
  change (∑ i, B.sign j i • T.diagram.send j i ((a • x) i)) =
    algebraMap K (R j) a • (∑ i, B.sign j i • T.diagram.send j i (x i))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scalars,smul_comm (algebraMap K (R j) a)]
  unfold Diagram.send
  split
  · rename_i g
    exact congrArg _ (((T.map g).pull_smul _ _).trans (congrArg (· • _) (h i j g a)))
  · simp

namespace Relative

variable (h : T.Relative K)

include h in
theorem internal (a : K) (x : Cochains I R) : T.internal (a • x) = a • T.internal x := by
  funext j
  change exterior (T.frame j) ((a • x) j) = _
  rw [scalars,scalars,exterior_const _ (fun i => h.const j i a)]
  rfl

def d : Cochains I R →ₗ[K] Cochains I R where
  toAddHom := T.differential.toAddHom
  map_smul' a x := by
    change T.differential (a • x) = a • T.differential x
    rw [differential_apply,h.internal,h.scalar.boundary,signs_smul,differential_apply,smul_add]

def groups : Gauss.Groups K (Cochains I R) where
  closed := alternating K I R ⊓ h.d.ker
  exact := (alternating K I R).map h.d
  le := by rintro _ ⟨x,hx,rfl⟩; exact ⟨T.skew hx,T.square hx⟩

end Relative
end Data

end Field

/-!
## The Gauss–Manin action is the connecting morphism
-/

section Gauss

open SharpPeriods.Lattice

namespace Data

variable {K H J : Type*} {I R : J → Type*} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  [Fintype J] [Fintype H] [∀ j, Fintype (I j)] {B : Index J}
  (T : Data B (total H I) R) (D : Calculus K H)

/-- An absolute algebraic diagram over a differential coefficient
field. Horizontal vector fields are local lifts of the base directions. -/
structure Absolute : Prop where
  adapted : T.Adapted
  scalar : T.Scalar K
  const : ∀ j i (k : K), (T.frame j (.inr i)).op (algebraMap K (R j) k) = 0
  lift : ∀ j i (k : K), (T.frame j (.inl i)).op (algebraMap K (R j) k) = algebraMap K (R j) (D.diff i k)

namespace Absolute

variable {T D} (h : T.Absolute D)

theorem relative : h.adapted.rel.Relative K := ⟨h.scalar,h.const⟩

abbrev groups := h.relative.groups

include h in
theorem diagonal (i : H) (a : K) (x : Cochains I R) :
    T.diagonal i (a • x) = D.diff i a • x + a • T.diagonal i x := by
  funext j
  change act (T.frame j (.inl i)) ((a • x) j) = (D.diff i a • x) j + (a • T.diagonal i x) j
  simp only [scalars,act_smul,h.lift]
  rfl

include h in
theorem product (i : H) (a : K) (x : Cochains I R) :
    T.action i (a • x) = D.diff i a • x + a • T.action i x := by
  have he : T.link i (a • x) = a • T.link i x := by
    change one i (T.boundary (up (a • x))) = a • one i (T.boundary (up x))
    rw [up_smul,h.scalar.boundary,one_smul]
  rw [h.adapted.action_eq,h.diagonal,he,signs_smul,h.adapted.action_eq,smul_sub,add_sub_assoc]

def lifts : Gauss.Lift h.groups D where
  op := T.action
  product := h.product
  closed i x hx := by
    refine ⟨T.skew_action i hx.1,?_⟩
    change h.adapted.rel.differential (T.action i x) = 0
    rw [← h.adapted.commutes i hx.1,show h.adapted.rel.differential x = 0 from hx.2,map_zero]
  exact i x hx := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨T.action i y,T.skew_action i hy,(h.adapted.commutes i hy).symm⟩
  commutator i j x hx := by
    refine ⟨-T.homotopy i j x,(alternating K I R).neg_mem (T.skew_homotopy i j hx.1),?_⟩
    change h.adapted.rel.differential _ = _
    rw [map_neg,h.adapted.curvature _ _ hx.1,show h.adapted.rel.differential x = 0 from hx.2,map_zero,sub_zero]

def connection := h.lifts.connection

/-- The connection is obtained by lifting a relative cocycle to
*any* absolute cochain, taking its differential and extracting
the component with one base differential. -/
theorem connecting {w : Cochains (total H I) R} (hw : Alternates w) (hc : base w ∈ h.groups.closed) (i : H) :
    h.connection.op i (h.groups.quotient (base w)) = h.groups.quotient (one i (T.differential w)) := by
  have he : h.adapted.rel.differential (one i w) ∈ h.groups.exact := ⟨_,hw.one i,rfl⟩
  have hz := (h.groups.class_zero (h.groups.le he)).mpr he
  change h.lifts.act i (h.groups.quotient (base w)) = _
  rw [h.lifts.act_eq hc,h.adapted.one_diff,map_sub,hz,sub_zero]
  rfl

end Absolute
end Data

end Gauss

end
end SharpPeriods.Cartan
