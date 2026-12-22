module

public import Speissegger.Correspondence.Log
public import Mathlib.Topology.Separation.Regular

/-!
# Nonseparation in a compactified plane

A subset of the sphere on which every nonvanishing complex function
has a continuous logarithm has connected complement, if nonempty.
Neither closedness nor local flatness of the subset is required.
-/

@[expose] public section
noncomputable section
open Set Topology
namespace Speissegger.Frontier

variable {X : Type} [TopologicalSpace X] {G H : Set X}

/-- Any continuous nonvanishing complex function has a continuous logarithm. -/
def Logarithms (X : Type) [TopologicalSpace X] : Prop :=
  ∀ f : C(X,ℂ), (∀ x, f x ≠ 0) → ∃ l : C(X,ℂ), ∀ x, Complex.exp (l x) = f x

theorem logarithms_empty [IsEmpty X] : Logarithms X :=
  fun f _ => ⟨f,fun x => isEmptyElim x⟩

theorem logarithms_homeomorph {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] (e : Y ≃ₜ X) : Logarithms X := by
  intro f hf
  obtain ⟨l,hl⟩ := branch (f.comp ⟨e,e.continuous⟩) (fun y => hf (e y))
  refine ⟨l.comp ⟨e.symm,e.symm.continuous⟩,fun x => ?_⟩
  simpa using hl (e.symm x)

structure Chart (G : Set X) (q : X) where
  enter : ℂ → X
  leave : X → ℂ
  continuous : Continuous enter
  regular : ContinuousOn leave (G \ {q})
  inside : ∀ z, enter z ∈ G
  left : ∀ z, leave (enter z) = z
  right : ∀ x ∈ G \ {q}, enter (leave x) = x

lemma Chart.obstruction (hG : IsCompact G) (hH : H ⊆ G) (hl : Logarithms H)
    {S T : Set X} (hS : IsOpen S) (hT : IsOpen T) (hd : Disjoint S T)
    (hk : G \ H ⊆ S ∪ T) {p q : X} (hp : p ∈ G \ H) (hs : p ∈ S)
    (hq : q ∈ G \ H) (ht : q ∈ T) (e : Chart G q) : False := by
  let U := e.enter ⁻¹' S
  let V := e.enter ⁻¹' T
  have hu : IsOpen U := hS.preimage e.continuous
  have hv : IsOpen V := hT.preimage e.continuous
  have hdis : Disjoint U V := disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd hx hy
  have hq' : G \ T ⊆ G \ {q} := fun _ hx => ⟨hx.1,fun he => hx.2 (he.symm ▸ ht)⟩
  have hp' : p ∈ G \ {q} := hq' ⟨hp.1,disjoint_left.mp hd hs⟩
  have hh : H ⊆ G \ {q} := fun _ hx => ⟨hH hx,fun he => hq.2 (he ▸ hx)⟩
  let a := e.leave p
  have ha : a ∈ U := by
    change e.enter (e.leave p) ∈ S
    rwa [e.right p hp']
  have hb : Bornology.IsBounded U := by
    apply ((hG.diff hT).image_of_continuousOn (e.regular.mono hq')).isBounded.subset
    exact fun z hz => ⟨e.enter z,⟨e.inside z,disjoint_left.mp hd hz⟩,e.left z⟩
  have hm : MapsTo e.enter (frontier U) H := by
    intro z hz
    by_contra h
    rcases hk ⟨e.inside z,h⟩ with h | h
    · exact hz.2 (hu.interior_eq.symm ▸ (show z ∈ U from h))
    exact disjoint_left.mp (hdis.closure_left hv) hz.1 h
  let m : C(frontier U,H) := ⟨fun z => ⟨e.enter z,hm z.property⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let f : C(H,ℂ) := ⟨fun x => e.leave x - a,
    ((e.regular.mono hh).domRestrict).sub continuous_const⟩
  have hn (x : H) : f x ≠ 0 := by
    intro hx
    have he : e.leave x = e.leave p := sub_eq_zero.mp hx
    have hv : x.val = p := (e.right _ (hh x.property)).symm.trans
      ((congrArg e.enter he).trans (e.right _ hp'))
    exact hp.2 (hv ▸ x.property)
  obtain ⟨l,he⟩ := hl f hn
  refine no_log_frontier hb ha (l.comp m) fun z => ?_
  exact (he (m z)).trans (congrArg (fun x => x-a) (e.left z))

theorem nonseparating [CompletelyNormalSpace X] (hG : IsCompact G) (hH : H ⊆ G)
    (he : ∀ q ∈ G, Nonempty (Chart G q)) (hl : Logarithms H) : IsPreconnected (G \ H) := by
  let W := G \ H
  intro U V hu hv hk ⟨p,hp,hpu⟩ ⟨q,hq,hqv⟩
  by_contra h
  have h₁ : Disjoint (W ∩ U) V := disjoint_left.mpr fun x hx hy => h ⟨x,hx.1,hx.2,hy⟩
  have h₂ : Disjoint U (W ∩ V) := disjoint_left.mpr fun x hx hy => h ⟨x,hy.1,hx,hy.2⟩
  obtain ⟨S,T,hS,hT,hs,ht,hd⟩ := separatedNhds_iff_disjoint.mpr (completely_normal
    ((h₁.closure_left hv).mono_right inter_subset_right)
    ((h₂.closure_right hu).mono_left inter_subset_right))
  have hst : G \ H ⊆ S ∪ T := by
    intro x hx
    rcases hk hx with h | h
    · exact .inl (hs ⟨hx,h⟩)
    exact .inr (ht ⟨hx,h⟩)
  obtain ⟨e⟩ := he q hq.1
  exact e.obstruction hG hH hl hS hT hd hst hp (hs ⟨hp,hpu⟩) hq (ht ⟨hq,hqv⟩)

end Speissegger.Frontier
