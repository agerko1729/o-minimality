module

public import PeriodRelativeBettiBaseChange.Pad

@[expose] public section

/-!
# Embedding a Hausdorff union of finitely many affine charts in one Euclidean space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open SharpLN.LN Set Topology Filter Stokes.Description Hyperdescent
open scoped Classical Topology
namespace Padding

variable {X : Type} [TopologicalSpace X] {m : ℕ}

structure Collection (X : Type) [TopologicalSpace X] (m : ℕ) where
  C : Fin m → Patch X
  closed : ∀ i, IsClosed (C i).region
  covers : ∀ x, ∃ i, x ∈ range (C i).f

namespace Collection

variable (A : Collection X m)

abbrev Index := Σ i, Option (Fin (A.C i).dim)
abbrev dim := Fintype.card A.Index

def atIndex (z : RealSpace A.dim) (i : Fin m) (n : Option (Fin (A.C i).dim)) :=
  z (Fintype.equivFin A.Index ⟨i,n⟩)

def store (x : X) (j : Fin A.dim) :=
  let p := (Fintype.equivFin A.Index).symm j
  pad (A.C p.1) x p.2

theorem coords (x : X) (i : Fin m) : A.atIndex (A.store x) i = pad (A.C i) x := by
  funext j
  unfold atIndex store
  rw [Equiv.symm_apply_apply]

theorem equal {x y : RealSpace A.dim} (h : ∀ i, A.atIndex x i = A.atIndex y i) : x = y := by
  funext j
  obtain ⟨⟨i,n⟩,rfl⟩ := (Fintype.equivFin A.Index).surjective j
  exact congrFun (h i) n

theorem inj : Function.Injective A.store := by
  intro x y h
  obtain ⟨i,hi⟩ := A.covers x
  apply injects (A.C i) x y hi
  rw [← coords,← coords,h]

theorem cont [T2Space X] : Continuous A.store := by
  apply continuous_pi
  intro j
  exact (continuous_apply _).comp (continuous_pad _ (A.closed _))

abbrev ambient := range A.store

def decode (z : A.ambient) : X := z.2.choose

theorem decode' (z : A.ambient) : A.store (A.decode z) = z.val := z.2.choose_spec

def view (i : Fin m) := {z : A.ambient | 0 < A.atIndex z.val i none}

theorem view_open (i : Fin m) : IsOpen (A.view i) :=
  isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)

theorem view_iff (i : Fin m) (z : A.ambient) :
    z ∈ A.view i ↔ A.decode z ∈ range (A.C i).f := by
  change 0 < A.atIndex z.val i none ↔ _
  rw [← decode',coords,support]

def origin (i : Fin m) (z : A.view i) : (A.C i).region := ((A.view_iff i _).mp z.2).choose

theorem via (i : Fin m) (z : A.view i) : (A.C i).f (A.origin i z) = A.decode z.val :=
  ((A.view_iff i _).mp z.2).choose_spec

theorem origin_eq (i : Fin m) (z : A.view i) :
    (A.origin i z).val = read (A.C i) (A.atIndex z.val.val i) := by
  rw [← A.decode' z.1,A.coords,← via,read_on]

theorem origin_cont (i : Fin m) : Continuous (A.origin i) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : A.view i => (A.origin i z).val)
  simp only [origin_eq]
  have h (n) : Continuous (fun z : A.view i => A.atIndex z.1.1 i n) :=
    ((continuous_apply _).comp continuous_subtype_val).comp continuous_subtype_val
  exact continuous_pi fun j => (h (some j)).div (h none) fun z => z.2.ne'

theorem decode_cont : Continuous A.decode := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨i,hi⟩ := A.covers (A.decode z)
  have h : ContinuousOn A.decode (A.view i) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((A.C i).open'.continuous.comp (A.origin_cont i)).congr (A.via i)
  exact h.continuousAt ((A.view_open i).mem_nhds ((A.view_iff i z).mpr hi))

def homeo [T2Space X] : X ≃ₜ A.ambient where
  toFun x := ⟨A.store x,mem_range_self x⟩
  invFun := A.decode
  left_inv _ := A.inj (A.decode' _)
  right_inv z := Subtype.ext (A.decode' z)
  continuous_toFun := A.cont.subtype_mk _
  continuous_invFun := A.decode_cont

end Collection
end Padding

end SharpPeriods.RelativeBetti.BaseChange
