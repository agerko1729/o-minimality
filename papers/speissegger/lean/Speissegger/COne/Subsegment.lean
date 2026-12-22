module

public import Speissegger.COne.Depth
public import Speissegger.ItineraryVisit

@[expose] public section

/-! # Uniform depth in the original interior mask of a subsegment -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns

namespace Speissegger.COne

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Set Atom} {V : A × Plane → Plane} {W : Set (A × Plane)}

theorem global_subsegment_depth (hb : Tests L)
    (ha : ∀ a, Regular (fun z => V (a,z))) (hv : DefMap L univ V)
    (hw : Definable L W) :
    ∃ n, ∀ (a : A) (D H : Set Plane) (γ : ℝ → Plane) (u v s t : ℝ),
      let X := fun p => V (a,p)
      let S := sliceAt W a
      IsPreconnected S → Disjoint D S → Segment X D γ u v → γ u ∈ S → γ v ∈ S →
      u ≤ s → t ≤ v → Disjoint H S → Segment X H γ s t → Chain X H n (γ s) (γ t) := by
  obtain ⟨n,hn⟩ := depth_of_crossings hb hv ha hw
  refine ⟨n,fun a D H γ u v s t hc hd h hu hv' hus htv hH hseg => ?_⟩
  let X := fun p => V (a,p)
  let g := fun r => γ (r+u)
  let f := fun r => γ (r+s)
  have hX : Regular X := ha a
  have hfull : Segment X D g 0 (v-u) := Itinerary.shift h
  have h₀ : g 0 ∈ sliceAt W a := by simpa [g] using hu
  have h₁ : g (v-u) ∈ sliceAt W a := by simpa [g] using hv'
  have htime {r} (hr : r ∈ Ioo 0 (t-s)) : r+s-u ∈ Ioo 0 (v-u) :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have he (r) : g (r+s-u) = f r := by simp [g,f]
  have hi : InjOn f (Ioo 0 (t-s)) := by
    intro r hr q hq heq
    have hh := inj_open hfull hX h₀ hd (htime hr) (htime hq)
      ((he r).trans (heq.trans (he q).symm))
    linarith
  have hcross (S : Set Plane) (htr : Geometry.TransversePiece X S) (hd' : Disjoint S (sliceAt W a)) :
      (f '' Ioo 0 (t-s) ∩ S).Subsingleton := by
    apply (single hfull hX hc h₀ h₁ hd htr hd').anti
    rintro _ ⟨⟨r,hr,rfl⟩,hm⟩
    exact ⟨⟨r+s-u,htime hr,he r⟩,hm⟩
  have hk := hn a H hH f (t-s) (Itinerary.shift hseg) hi (fun S ht hd' _ => hcross S ht hd')
  simpa [f] using hk 0 (t-s) le_rfl (sub_pos.mpr hseg.lt) le_rfl

end Speissegger.COne
