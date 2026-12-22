module

public import Speissegger.COne.Enumeration
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

/-!
# Unary ultrafilter limits

A uniform finite cover by interval fibres passes to the
ultrafilter one piece at a time. Completeness of the real
order makes each of the resulting intervals definable.
-/

noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Limits

set_option autoImplicit false

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : Set Atom}

theorem lower_definable {S : Set ℝ} (hs : ∀ x y, x ≤ y → y ∈ S → x ∈ S) : Definable L S := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · exact .empty
  by_cases hb : BddAbove S
  · let c := sSup S
    have hi (x : ℝ) (hx : x < c) : x ∈ S := by
      obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup h hx
      exact hs x y hxy.le hy
    by_cases hc : c ∈ S
    · have he : S = (Ioi c)ᶜ := by
        ext x
        exact ⟨fun hx => (le_csSup hb hx).not_gt,fun hx => hs x c (le_of_not_gt hx) hc⟩
      rw [he]
      exact ((DefMap.const c).less DefMap.var).compl
    have he : S = Iio c := by
      ext x
      exact ⟨fun hx => lt_of_le_of_ne (le_csSup hb hx) (fun he => hc (he ▸ hx)),hi x⟩
    rw [he]
    exact DefMap.var.less (DefMap.const c)
  have he : S = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,hxy⟩ := not_bddAbove_iff.mp hb x
    exact hs x y hxy.le hy
  rw [he]
  exact .full

theorem interval_definable {S : Set ℝ} (hs : S.OrdConnected) : Definable L S := by
  let U := {x | ∃ t ∈ S, x ≤ t}
  let V := {x | ∀ t ∈ S, x < t}
  have hu : Definable L U := lower_definable fun _ _ h ⟨t,ht,hh⟩ => ⟨t,ht,h.trans hh⟩
  have hv : Definable L V := lower_definable fun _ _ h hh t ht => h.trans_lt (hh t ht)
  have he : S = U ∩ Vᶜ := by
    ext x
    constructor
    · exact fun hx => ⟨⟨x,hx,le_rfl⟩,fun h => lt_irrefl x (h x hx)⟩
    rintro ⟨⟨b,hb,hxb⟩,ha⟩
    change ¬∀ t ∈ S, x < t at ha
    push Not at ha
    obtain ⟨a,ha,hax⟩ := ha
    exact hs.out ha hb ⟨hax,hxb⟩
  rw [he]
  exact hu.inter hv.compl

variable {I : Type} {u : Ultrafilter I} {a : I → A}

def trace (u : Ultrafilter I) (a : I → A) (S : Set (A × E)) : Set E :=
  {x | ∀ᶠ i in u, (a i,x) ∈ S}

theorem unary_trace (ht : Tests L) (u : Ultrafilter I) (a : I → A)
    {S : Set (A × ℝ)} (hs : Definable L S) : Definable L (trace u a S) := by
  obtain ⟨K⟩ := pieces ht hs
  let _ := K.finite
  have he : trace u a S = ⋃ j, trace u a (K.piece j) := by
    ext x
    simp only [trace,mem_ofPred_eq,mem_iUnion,K.cover,Ultrafilter.eventually_exists_iff]
  rw [he]
  refine .finite_iUnion fun j => interval_definable ⟨?_⟩
  intro x hx y hy z hz
  change ∀ᶠ i in u, (a i,z) ∈ K.piece j
  filter_upwards [hx,hy] with i h₀ h₁
  exact (K.conn j (a i)).ordConnected.out h₀ h₁ hz

def Tested (L : Set Atom) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Set F) : Prop :=
  ∀ f : E → F, DefMap L univ f → Definable L (f ⁻¹' C)

theorem Tested.pull {C : Set F} (h : Tested L E C) {f : A → F} (hf : DefMap L univ f) :
    Tested L E (f ⁻¹' C) :=
  fun _ hg => h _ (hg.map hf)

theorem line_trace (ht : Tests L) (u : Ultrafilter I) (a : I → A) {S : Set (A × E)}
    (hs : Definable L S) : Tested L ℝ (trace u a S) := by
  intro f hf
  let p := DefMap.var (T := L) (X := A × ℝ)
  exact unary_trace ht u a ((p.fst.pair (p.snd.map hf)).test hs)

end Speissegger.Limits
