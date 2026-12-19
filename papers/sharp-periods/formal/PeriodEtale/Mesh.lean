module

public import PeriodEtale.Faces
public import PeriodStokes.Description

@[expose] public section

/-!
# A semialgebraic triangulation compatible with the good locus
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes Cycles.Transport.Flags Stokes.Description

open scoped Topology Classical
variable {m : ℕ} {B G : Set (RealSpace m)}

structure Mesh (B G : Set (RealSpace m)) where
  k : ℕ
  D : Set (Face (Fin k))
  E : Set (Face (Fin k))
  e : ↥(unionFaces D) ≃ₜ B
  good : ∀ x, x.val ∈ unionFaces E ↔ (e x).val ∈ G
  signs : ∀ L : Finset (Fin k), Described (fun y => ∃ h : y ∈ B, support (e.symm ⟨y,h⟩).val = L)

namespace Mesh
variable (T : Mesh B G)

abbrev Label := Finset (Fin T.k)
def index (x : B) : T.Label := support (T.e.symm x).val
def side (L : T.Label) := {x | ∃ h : x ∈ B, T.index ⟨x,h⟩ = L}

theorem side_iff {x : B} {L : T.Label} : x.val ∈ T.side L ↔ T.index x = L :=
  ⟨fun h => h.choose_spec,fun h => ⟨x.prop,h⟩⟩

theorem side_sub (L : T.Label) : T.side L ⊆ B := fun _ h => h.choose

theorem side_good {x : B} (hx : x.val ∈ G) : T.side (T.index x) ⊆ G := by
  rintro y ⟨hy,he⟩
  let u := T.e.symm x
  let v := T.e.symm ⟨y,hy⟩
  have hu : u.val ∈ unionFaces T.E := (T.good u).mpr (by simpa only [u,Homeomorph.apply_symm_apply] using hx)
  obtain ⟨L,hL,hx'⟩ := hu.2
  have h : v.val ∈ unionFaces T.E := ⟨v.prop.1,L,hL,he.trans hx'⟩
  simpa only [v,Homeomorph.apply_symm_apply] using (T.good v).mp h

theorem larger {x : B} (hg : G ⊆ B) (hd : x.val ∈ closure G) :
    ∃ y : B, y.val ∈ G ∧ T.index x ⊆ T.index y := by
  have he : Subtype.val '' {y : B | y.val ∈ G} = G :=
    Subset.antisymm (fun _ ⟨_,h,e⟩ => e ▸ h) (fun y hy => ⟨⟨y,hg hy⟩,hy,rfl⟩)
  have hk : x ∈ closure {y : B | y.val ∈ G} := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,he]
    exact hd
  have h : ∀ᶠ y in 𝓝 x, T.index x ⊆ T.index y :=
    T.e.symm.continuous.continuousAt.eventually (larger_near (T.e.symm x))
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hk _ h
  exact ⟨y,hy',hy⟩

theorem side_closure {L : T.Label} {y : B} (h : L ⊆ T.index y) :
    T.side L ⊆ closure (T.side (T.index y)) := by
  rintro x ⟨hx,he⟩
  let u := T.e.symm ⟨x,hx⟩
  let v := T.e.symm y
  have hh : support u.val ⊆ support v.val := (show support u.val = L from he).subset.trans h
  let f := Subtype.val ∘ T.e
  have hf : Continuous f := continuous_subtype_val.comp T.e.continuous
  have hm : MapsTo f {z | support z.val = support v.val} (T.side (T.index y)) := by
    intro z hz
    refine T.side_iff.mpr ?_
    simpa only [index,v,mem_ofPred_eq,Homeomorph.symm_apply_apply] using hz
  simpa only [f,u,Function.comp_apply,Homeomorph.apply_symm_apply] using
    hf.continuousAt.continuousWithinAt.mem_closure (approach hh) hm

end Mesh

end SharpPeriods.Etale
