module

public import PeriodRelativeBettiNerve.Mixed
public import PeriodRelativeBettiNerve.Tame
public import PeriodRelativeBetti.Stars

@[expose] public section

/-!
# Semialgebraic coordinates near a whole fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open SharpLN.LN Set Topology
open Stokes.Description (Described Poly)
open Volumes (Copy)
open scoped Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure Patch (X : Type) [TopologicalSpace X] where
  dim : ℕ
  region : Set (RealSpace dim)
  tame : Described (· ∈ region)
  f : region → X
  open' : IsOpenEmbedding f

namespace Patch

variable (A : Patch X) (B : Patch Y)

def Valid (P : X → Prop) := ∃ Q : RealSpace A.dim → Prop, Described Q ∧ ∀ x, P (A.f x) ↔ Q x.val

def Pull (g : X → Y) := ∃ u : RealSpace A.dim → RealSpace B.dim, Copy u ∧
  ∀ z, ∃ w, B.f w = g (A.f z) ∧ w.val = u z.val

variable {A B} {P Q : X → Prop} {g : X → Y}

theorem Valid.and (h : A.Valid P) (k : A.Valid Q) : A.Valid (fun x => P x ∧ Q x) :=
  ⟨_,h.choose_spec.1.both k.choose_spec.1,fun x => and_congr (h.choose_spec.2 x) (k.choose_spec.2 x)⟩

theorem Valid.all {ι : Type} [Fintype ι] {P : ι → X → Prop} (h : ∀ i, A.Valid (P i)) :
    A.Valid (fun x => ∀ i, P i x) :=
  ⟨_,Described.all (fun i => (h i).choose_spec.1),fun x => forall_congr' fun i => (h i).choose_spec.2 x⟩

theorem equal (A : Patch X) (x : X) : A.Valid (· = x) := by
  by_cases h : x ∈ range A.f
  · obtain ⟨y,rfl⟩ := h
    exact ⟨(· = y.val),Stokes.Description.Tuple.eqv Stokes.Description.Poly.var (fun i => Stokes.Description.Poly.const (y.val i)),
      fun z => A.open'.injective.eq_iff.trans Subtype.ext_iff⟩
  exact ⟨fun _ => False,Described.const _,fun z => iff_false_intro (fun e => h ⟨z,e⟩)⟩

theorem Pull.comp {C : Patch Z} {u : Y → Z} (h : B.Pull C u) (k : A.Pull B g) : A.Pull C (u ∘ g) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hh⟩ := k
  refine ⟨_,hp.comp hq,fun z => ?_⟩
  obtain ⟨w,hw,hv⟩ := hh z
  obtain ⟨t,ht,hu⟩ := he w
  exact ⟨t,ht.trans (congrArg u hw),hu.trans (congrArg p hv)⟩

theorem Valid.pull {P : Y → Prop} (h : B.Valid P) (k : A.Pull B g) : A.Valid (P ∘ g) := by
  obtain ⟨u,hu,he⟩ := k
  obtain ⟨Q,hq,hv⟩ := h
  refine ⟨_,hq.pull (Stokes.Description.Tuple.copy hu),fun z => ?_⟩
  obtain ⟨w,hw,hh⟩ := he z
  simpa only [hw,hh,Function.comp_apply] using hv w

theorem deform {S : Set X} (h : A.Valid (· ∈ S)) (hs : S ⊆ range A.f) : Deforms S :=
  (deforms_real A.tame (B := {x | h.choose x}) h.choose_spec.1).map A.open' hs
    (fun x => (h.choose_spec.2 x).symm)

end Patch

end SharpPeriods.Hyperdescent
