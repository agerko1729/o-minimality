module

public import Speissegger.Frechet.Itinerary

@[expose] public section

/-! # Strict oriented neighborhoods measured in the original coordinates -/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet

set_option autoImplicit false

variable {M : Gauge} {A : Type} {V : A × Plane → Plane} {S : Set (A × Plane)}
  {γ : ℝ → Plane} {B : Set A} {a : A} {δ : ℝ}

/-- A direct endpoint condition, without any itinerary. Time is
positive, and only the open arc must avoid the obstacle. -/
def cut (M : Gauge) (V : A × Plane → Plane) (γ : ℝ → Plane) (B : Set A) (δ : ℝ) (S : Set (A × Plane)) :
    Set ((A × Ends) × ℝ) :=
  {w | w.1.1 ∈ B ∧ w.2 ∈ Ioo 0 δ ∧ ∃ T η, Segment (field V w.1.1) univ η 0 T ∧
    η 0 = w.1.2.1 ∧ η T = w.1.2.2 ∧ (∀ q ∈ Ioo 0 T, (w.1.1,η q) ∉ S) ∧
    Close M γ η 0 1 0 T w.2}

theorem measured_distance {X : Plane → Plane} {H : Set Plane} {η : ℝ → Plane} {T e : ℝ}
    (hc : ContinuousOn γ I) (h : Segment X H η 0 T) :
    Close M γ η 0 1 0 T e ↔ distance (M.φ ∘ γ) (M.φ ∘ η ∘ linear 0 T) < e := by
  have hr := change_linear h.lt
  have ht : ContinuousOn η (Icc 0 T) := fun u hu => (h.deriv u hu).continuousAt.continuousWithinAt
  have hl : Change id 0 1 0 1 := ⟨zero_lt_one,continuousOn_id,fun _ _ _ _ h => h,rfl,rfl⟩
  exact (close_change hl hr).symm.trans (distance_lt (M.continuous.comp_continuousOn hc)
    (M.continuous.comp_continuousOn (ht.comp hr.cont hr.maps)) e).symm

theorem physical_distance {X : Plane → Plane} {H : Set Plane} {η : ℝ → Plane} {T e : ℝ}
    (hc : ContinuousOn γ I) (h : Segment X H η 0 T) :
    Itinerary.Near γ η 0 1 0 T e ↔ distance γ (η ∘ linear 0 T) < e := by
  have hr := change_linear h.lt
  have ht : ContinuousOn η (Icc 0 T) := fun u hu => (h.deriv u hu).continuousAt.continuousWithinAt
  have hl : Change id 0 1 0 1 := ⟨zero_lt_one,continuousOn_id,fun _ _ _ _ h => h,rfl,rfl⟩
  exact (near_change hl hr).symm.trans (distance_lt hc (ht.comp hr.cont hr.maps) e).symm

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

def Local (M : Gauge) (V : A × Plane → Plane) (a : A) (γ : ℝ → Plane) : Prop :=
  ∃ B ∈ 𝓝 a, Definable sourceAtoms B ∧ ∃ δ > (0:ℝ),
    ∀ S, Definable sourceAtoms S →
      Definable sourceAtoms (cut M V γ B δ S) ∧
      Definable sourceAtoms {w ∈ cut M V γ B δ S | (w.1.1,w.1.2.2) ∈ S}

theorem local_of_itinerary (hm : M.Compatible) (hc : ContinuousOn γ I) {E : Set (A × Ends)} {bs : List (Itinerary.Block A)} (hδ : 0 < δ)
    (hd : ∀ S, Definable sourceAtoms S → Definable sourceAtoms (passages M V (fun _ => γ) E bs S))
    (hk : ∀ a' T η, dist a' a < δ → Itinerary.Near γ η 0 1 0 T δ →
      (a',η 0,η T) ∈ E ∧ Itinerary.Tracks a' η bs 0 T) : Local M V a γ := by
  obtain ⟨B,hB,hb,hs⟩ := Itinerary.named_neighborhood (L := sourceAtoms) (Metric.ball_mem_nhds a hδ)
  obtain ⟨τ,hτ,ht⟩ := M.uniform hm (isCompact_Icc.image_of_continuousOn hc) hδ
  refine ⟨B,hB,hb,τ,hτ,fun S hS => ?_⟩
  let w := DefMap.var (T := sourceAtoms) (X := (A × Ends) × ℝ)
  have ht : Definable sourceAtoms (cut M V γ B τ S) := by
    have hcut := (w.fst.fst.test hb).inter
      ((((DefMap.const 0).less w.snd).inter (w.snd.less (DefMap.const τ))).inter (hd S hS))
    convert hcut using 1
    refine Set.ext fun ⟨⟨a',x,y⟩,ε⟩ => and_congr_right fun hb => and_congr_right fun hε => ?_
    constructor
    · rintro ⟨T,η,h,hx,hy,ho,hn⟩
      have hnear : Itinerary.Near γ η 0 1 0 T δ := by
        obtain ⟨f,hc,hm,h₀,h₁,hdist⟩ := hn
        exact ⟨f,hc,hm,h₀,h₁,fun q hq =>
          ht _ (mem_image_of_mem _ hq) _ ((hdist q hq).trans hε.2)⟩
      obtain ⟨he,htr⟩ := hk a' T η (hs hb) hnear
      rw [hx,hy] at he
      exact ⟨he,T,η,h,hx,hy,htr,ho,hn⟩
    rintro ⟨_,T,η,h,hx,hy,_,ho,hn⟩
    exact ⟨T,η,h,hx,hy,ho,hn⟩
  exact ⟨ht,ht.inter ((w.fst.fst.pair w.fst.snd.snd).test hS)⟩

theorem polynomial_local (hm : M.Compatible) {d : ℕ} (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    (hg : DefMap sourceAtoms I γ) (hc : ContinuousOn γ I)
    (h₀ : ContinuousAt V (a,γ 0)) (h₁ : ContinuousAt V (a,γ 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Local M V a γ := by
  obtain ⟨δ,hδ,E,_,cs,hn,hE,hk,_,_,_,hb⟩ := Itinerary.localized hp hv hc h₀ h₁ hx hy 1 zero_lt_one
  exact local_of_itinerary hm hc hδ
    (fun _ hS => polynomial_passages hp hv (reference_const .full hg hc) hE hn hk hS)
    (fun a' T η => (hb a' T η).1)

end Speissegger.Frechet
