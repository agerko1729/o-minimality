module

public import Speissegger.Subanalytic.Maps

@[expose] public section

/-!
# Sets whose membership is determined by base tests

The algebra determines the sign of each of its members in the coarser
filter. Changing the ultrafilter while keeping that filter fixed does
not change the algebra. Thus compatibility is preserved by complements.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace Speissegger.Subanalytic

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Place X}

def Compatible (S : Set E) : Prop :=
  ∀ {X : Type} {p : Place X} (K : Algebra p) {f : X → E}, K.Maps f →
    (∀ᶠ x in p.u, f x ∈ S) → ∀ᶠ x in p.l, f x ∈ S

def Respects (f : E → F) : Prop :=
  ∀ {X : Type} {p : Place X} (K : Algebra p) {g : X → E}, K.Maps g → K.Maps (f ∘ g)

theorem Respects.linear (f : E →L[ℝ] F) : Respects f := fun _ _ h L => h (L.comp f)

theorem Algebra.le (K : Algebra p) {f g : X → ℝ} (hf : K.mem f) (hg : K.mem g)
    (hle : ∀ᶠ x in p.u, f x ≤ g x) : ∀ᶠ x in p.l, f x ≤ g x := by
  by_cases he : f =ᶠ[p.u] g
  · exact (K.eq hf hg he).mono fun _ h => h.le
  have hh := (hle.and (Ultrafilter.eventually_not.mpr he)).mono fun _ h => lt_of_le_of_ne h.1 h.2
  exact (K.lt hf hg hh).mono fun _ h => h.le

def Algebra.replace (K : Algebra p) (u : Ultrafilter X) (hu : ↑u ≤ p.l) :
    Algebra ⟨u,p.l,hu⟩ where
  mem := K.mem
  congr := K.congr
  const := K.const
  add := K.add
  mul := K.mul
  div := K.div
  power := K.power
  comp := K.comp
  positive {f} hf hp := by
    apply K.positive hf
    by_contra h
    have ht := K.le hf (K.const 0) ((Ultrafilter.eventually_not.mpr h).mono fun _ h => le_of_not_gt h)
    obtain ⟨x,h₁,h₂⟩ := (hp.and (ht.filter_mono hu)).exists
    exact h₁.not_ge h₂
  zero hf hz := by
    rcases K.either hf with hh | hh
    · exact hh
    obtain ⟨x,h₁,h₂⟩ := (hz.and (hh.filter_mono hu)).exists
    exact (h₂ h₁).elim

namespace Compatible
variable {S T : Set E}

theorem empty : Compatible (∅ : Set E) := by
  intro X p K f _ hf
  obtain ⟨x,hx⟩ := hf.exists
  exact hx.elim

theorem compl (h : Compatible S) : Compatible Sᶜ := by
  intro X p K f hf hs
  apply mem_iff_ultrafilter.mpr
  intro u hu
  change ∀ᶠ x in u, f x ∉ S
  apply Ultrafilter.eventually_not.mpr
  intro he
  have ht : ∀ᶠ x in p.l, f x ∈ S := h (K.replace u hu) hf he
  obtain ⟨x,hn,hx⟩ := (hs.and (ht.filter_mono p.le)).exists
  exact hn hx

theorem inter (h : Compatible S) (k : Compatible T) : Compatible (S ∩ T) := by
  intro X p K f hf he
  exact (h K hf (he.mono fun _ hx => hx.1)).and (k K hf (he.mono fun _ hx => hx.2))

theorem imp {P Q : E → Prop} (h : Compatible {x | P x}) (k : Compatible {x | Q x}) :
    Compatible {x | P x → Q x} := by
  have he : {x | P x → Q x} = ({x | P x} ∩ {x | Q x}ᶜ)ᶜ := by ext; simp
  rw [he]
  intro X p K f hf hs
  exact compl (inter h (compl k)) K hf hs

theorem preimage {g : F → E} (h : Compatible S) (hg : Respects g) : Compatible (g ⁻¹' S) := by
  intro X p K f hf hs
  exact h K (hg K hf) hs

theorem pull (h : Compatible S) (L : F →L[ℝ] E) : Compatible (L ⁻¹' S) :=
  h.preimage (Respects.linear L)

theorem box {ι : Type} [Fintype ι] (a b : ι → ℝ) : Compatible (Icc a b) := by
  intro X p K f hf hs
  have h₁ (i) := K.le (K.const (a i)) (K.component hf i) (hs.mono fun _ h => h.1 i)
  have h₂ (i) := K.le (K.component hf i) (K.const (b i)) (hs.mono fun _ h => h.2 i)
  exact (eventually_all.mpr h₁).and (eventually_all.mpr h₂)

end Compatible
end Speissegger.Subanalytic
