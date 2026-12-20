module

public import PeriodRelativeBettiSubmersion.Product

@[expose] public section

/-!
# Finite powers with independently chosen local coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open SharpLN.LN Set Topology
open Stokes.Description (Described Poly)
open scoped Classical

namespace Patch

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] (A : ι → Patch X)

abbrev Coord := Σ i, Fin (A i).dim

def index := Fintype.equivFin (Coord A)

abbrev slice (i : ι) (v : RealSpace (Fintype.card (Coord A))) (j : Fin (A i).dim) :=
  v (index A ⟨i,j⟩)

abbrev full := {v | ∀ i, slice A i v ∈ (A i).region}

def pack (z : ∀ i, (A i).region) (k : Fin (Fintype.card (Coord A))) :=
  Sigma.uncurry (fun i => (z i).val) ((index A).symm k)

theorem slice_pack (i : ι) (z : ∀ i, (A i).region) : slice A i (pack A z) = (z i).val := by
  funext j
  unfold slice pack
  rw [Equiv.symm_apply_apply]
  rfl

def pieces : full A ≃ₜ (∀ i, (A i).region) where
  toFun z i := ⟨slice A i z.val,z.property i⟩
  invFun z := ⟨pack A z,fun i => by rw [slice_pack]; exact (z i).2⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    obtain ⟨⟨j,k⟩,rfl⟩ := (index A).surjective i
    change slice A j (pack A (fun i => ⟨slice A i z.val,z.2 i⟩)) k = _
    rw [slice_pack]
  right_inv z := funext fun i => Subtype.ext (slice_pack A i z)
  continuous_toFun := by
    have h (i) : Continuous (fun x : full A => x.val i) := (continuous_apply i).comp continuous_subtype_val
    exact continuous_pi fun i => (continuous_pi (fun j => h (index A ⟨i,j⟩))).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => ?_
    unfold pack
    rcases (index A).symm i with ⟨j,k⟩
    change Continuous (fun z : (∀ i, (A i).region) => (z j).val k)
    exact (continuous_apply k).comp (continuous_subtype_val.comp (continuous_apply j))

def power : Patch (ι → X) where
  dim := Fintype.card (Coord A)
  region := full A
  tame := Described.all fun i => (A i).tame.pull fun j => Stokes.Description.Poly.var (index A ⟨i,j⟩)
  f := Pi.map (fun i => (A i).f) ∘ pieces A
  open' := (IsOpenEmbedding.piMap fun i => (A i).open').comp (pieces A).isOpenEmbedding

theorem slot (i : ι) : (power A).Pull (A i) (fun x => x i) :=
  ⟨slice A i,⟨fun j => index A ⟨i,j⟩,fun _ _ => rfl⟩,fun z => ⟨pieces A z i,rfl,rfl⟩⟩

theorem mem_power {x : ι → X} (h : ∀ i, x i ∈ range (A i).f) : x ∈ range (power A).f := by
  choose y hy using h
  obtain ⟨z,hz⟩ := (pieces A).surjective y
  exact ⟨z,(congrArg (Pi.map (fun i => (A i).f)) hz).trans (funext hy)⟩

end Patch

end SharpPeriods.Hyperdescent
