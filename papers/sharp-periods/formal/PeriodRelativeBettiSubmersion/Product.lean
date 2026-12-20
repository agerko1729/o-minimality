module

public import PeriodRelativeBettiSubmersion.Patch

@[expose] public section

/-!
# Products and restrictions of semialgebraic coordinate patches
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open SharpLN.LN Set Topology
open Stokes.Description (Described Poly)
open Volumes (Copy)
open scoped Classical

namespace Patch

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Patch X) (B : Patch Y)

def sub {S : Set X} (h : A.Valid (· ∈ S)) : Patch S := by
  let V := {x | x ∈ A.region ∧ h.choose x}
  have he : (Subtype.val : A.region → _) ⁻¹' V = A.f ⁻¹' S :=
    Set.ext fun z => (and_iff_right z.property).trans (h.choose_spec.2 z).symm
  let e : V ≃ₜ A.f ⁻¹' S :=
    (RelativeBetti.IntegralChains.unnest (fun _ hx => hx.1)).symm.trans (Homeomorph.setCongr he)
  exact ⟨_,V,A.tame.both h.choose_spec.1,S.restrictPreimage A.f ∘ e,
    (A.open'.restrictPreimage S).comp e.isOpenEmbedding⟩

theorem val {S : Set X} (h : A.Valid (· ∈ S)) : (A.sub h).Pull A Subtype.val :=
  ⟨id,⟨id,fun _ _ => rfl⟩,fun z => ⟨⟨z.1,z.2.1⟩,rfl,rfl⟩⟩

theorem mem_sub {S : Set X} (h : A.Valid (· ∈ S)) {x : S} (hx : x.val ∈ range A.f) :
    x ∈ range (A.sub h).f := by
  obtain ⟨z,hz⟩ := hx
  exact ⟨⟨z.val,z.2,(h.choose_spec.2 z).mp (hz.symm ▸ x.2)⟩,Subtype.ext hz⟩

abbrev domain := {v : RealSpace (A.dim + B.dim) |
  v ∘ Fin.castAdd B.dim ∈ A.region ∧ v ∘ Fin.natAdd A.dim ∈ B.region}

def blocks : domain A B ≃ₜ A.region × B.region where
  toFun z := (⟨_,z.2.1⟩,⟨_,z.2.2⟩)
  invFun z := ⟨Fin.append z.1.val z.2.val,by simp [domain,Function.comp_def]⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := by
    have h (i) : Continuous (fun x : domain A B => x.val i) := (continuous_apply i).comp continuous_subtype_val
    exact ((continuous_pi (fun i => h (Fin.castAdd B.dim i))).subtype_mk _).prodMk
      ((continuous_pi (fun i => h (Fin.natAdd A.dim i))).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left,Fin.append_right]
    · exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)

def product : Patch (X × Y) where
  dim := A.dim+B.dim
  region := domain A B
  tame := (A.tame.pull fun i => Stokes.Description.Poly.var (Fin.castAdd _ i)).both (B.tame.pull fun i => Stokes.Description.Poly.var (Fin.natAdd _ i))
  f := Prod.map A.f B.f ∘ blocks A B
  open' := (A.open'.prodMap B.open').comp (blocks A B).isOpenEmbedding

theorem left : (A.product B).Pull A Prod.fst :=
  ⟨fun z => z ∘ Fin.castAdd B.dim,⟨_,fun _ _ => rfl⟩,fun z => ⟨(blocks A B z).1,rfl,rfl⟩⟩

theorem right : (A.product B).Pull B Prod.snd :=
  ⟨fun z => z ∘ Fin.natAdd A.dim,⟨_,fun _ _ => rfl⟩,fun z => ⟨(blocks A B z).2,rfl,rfl⟩⟩

theorem mem_product {x : X × Y} (hx : x.1 ∈ range A.f) (hy : x.2 ∈ range B.f) :
    x ∈ range (A.product B).f := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨t,h⟩ := (blocks A B).surjective (u,v)
  exact ⟨t,(congrArg (Prod.map A.f B.f) h).trans (Prod.ext hu hv)⟩

end Patch

end SharpPeriods.Hyperdescent
