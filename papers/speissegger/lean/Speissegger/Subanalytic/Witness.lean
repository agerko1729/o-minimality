module

public import Speissegger.Subanalytic.Witness.Algebra
public import Speissegger.Subanalytic.Compatible
public import Speissegger.Subanalytic.Extension

/-!
# Existential quantification and unique scalar witnesses

If the witness agrees with an old function, compatibility lifts its
graph directly. Otherwise, over the lifted place only strict cuts
are imposed. The extended algebra transfers membership to a
nonempty open interval in each eventual fibre. This proves projection
and rules out the second case for a single-valued graph.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Place X} {S : Set (E × ℝ)}

theorem Compatible.witness (h : Compatible S) (K : Algebra p) {f : X → E}
    (hf : K.Maps f) (v : X → ℝ) (hv : ∀ᶠ x in p.u, (f x,v x) ∈ S) :
    (∃ b, K.mem b ∧ ∀ᶠ x in p.l, (f x,b x) ∈ S) ∨
      ∀ᶠ x in p.l, ∃ I : Set ℝ, I.Nonempty ∧ IsOpen I ∧ ∀ y ∈ I, (f x,y) ∈ S := by
  by_cases he : ∃ b, K.mem b ∧ v =ᶠ[p.u] b
  · obtain ⟨b,hb,he⟩ := he
    refine .inl ⟨b,hb,h K (K.maps_pair hf (K.maps_real hb)) ?_⟩
    filter_upwards [hv,he] with x hx he
    rwa [he] at hx
  right
  have hn : ∀ b, K.mem b → ¬ v =ᶠ[p.u] b := fun b hb hv => he ⟨b,hb,hv⟩
  obtain ⟨J,hJ,hy⟩ := (Witness.cuts K v).algebra (Witness.distinct hn)
  have hf' : J.Maps (fun z => f z.1) := fun L => hJ _ (Witness.Pulled.basic (hf L))
  have hv' : ∀ᶠ z : X × ℝ in (Witness.place K v).u, (f z.1,z.2) ∈ S := Witness.actual.mpr hv
  exact Witness.open_fibre (h J (J.maps_pair hf' (J.maps_real hy)) hv')

theorem Compatible.ex (h : Compatible S) : Compatible {x | ∃ y, (x,y) ∈ S} := by
  classical
  intro X p K f hf he
  let v := fun x => if h : ∃ y, (f x,y) ∈ S then h.choose else 0
  have hv : ∀ᶠ x in p.u, (f x,v x) ∈ S := by
    filter_upwards [he] with x hx
    change ∃ y, (f x,y) ∈ S at hx
    rw [show v x = hx.choose from dite_eq_left hx]
    exact hx.choose_spec
  rcases h.witness K hf v hv with ⟨b,_,he⟩ | h
  · exact he.mono fun x hx => ⟨b x,hx⟩
  filter_upwards [h] with x hx
  obtain ⟨_,⟨y,hy⟩,_,hh⟩ := hx
  exact ⟨y,hh y hy⟩

theorem Compatible.apply {g : E → ℝ} (h : Compatible {z : E × ℝ | g z.1 = z.2})
    (K : Algebra p) {f : X → E} (hf : K.Maps f) : K.mem (g ∘ f) := by
  rcases h.witness K hf (g ∘ f) (.of_forall fun _ => rfl) with ⟨b,hb,he⟩ | hh
  · exact K.congr hb (he.mono fun _ h => h.symm)
  obtain ⟨x,I,⟨a,ha⟩,ho,hv⟩ := hh.exists
  have hi : ∀ᶠ b in 𝓝[>] a, b ∈ I := nhdsWithin_le_nhds (ho.mem_nhds ha)
  obtain ⟨b,hb,hab⟩ := (hi.and self_mem_nhdsWithin).exists
  exact ((ne_of_lt hab) ((hv a ha).symm.trans (hv b hb))).elim

theorem Compatible.respects {g : E → ℝ} (h : Compatible {z : E × ℝ | g z.1 = z.2}) :
    Respects g := fun K _ hf => K.maps_real (h.apply K hf)

end Speissegger.Subanalytic
