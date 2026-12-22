module

public import Speissegger.Recovery.SphereWitness
public import Speissegger.Recovery.SpherePunctured

@[expose] public section

/-!
# Spherical first returns and their marks

The velocity is analytic near the compact parameter set times the
sphere and tangent there. The section is an arbitrary preconnected
definable subset of the sphere. Compact scalar coverage is required
with an extra compact parameter giving the stereographic frame.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Recovery

namespace Speissegger.Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Space → Space} {H W : Set (A × Space)}

theorem returns_of_marks (hm : Definable sourceAtoms (markedReturns V W H)) :
    Definable sourceAtoms (returns V W H) := by
  have he : returns V W H = {w | (w,w.2.1) ∈ markedReturns V W H} :=
    Set.ext fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨Travel.first,Marked.travel⟩
  rw [he]
  let p := DefMap.var (T := sourceAtoms) (X := A × Pair)
  exact (p.pair p.snd.fst).test hm

theorem visible_marks (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe))
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H) (hsw : W ⊆ B ×ˢ globe)
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a))
    (he : ∀ a ∈ B, CanSee (fun z => V (a,z)) (sliceAt W a) (sliceAt H a)) :
    Definable sourceAtoms (markedReturns V W H) := by
  obtain ⟨k,hk⟩ := evidence_complete hB hb ha ht hw hsw hd he
  rw [hk]
  exact (register_definable.restrict (evidence_definable hc hB hb ha hw hh k) (subset_univ _)).image

theorem analytic_marked_returns (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe))
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H) (hsw : W ⊆ B ×ˢ globe)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a))
    (hex : ∀ a ∈ B, Exposed (fun z => V (a,z)) (sliceAt W a) (sliceAt H a)) :
    Definable sourceAtoms (markedReturns V W H) :=
  visible_marks hc hB hb ha ht hw hh hsw hd
    (fun a hab => (hex a hab).canSee (fun _ hz => (hsw hz).2) (hconn a hab))

theorem analytic_returns (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe))
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H) (hsw : W ⊆ B ×ˢ globe)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a))
    (hex : ∀ a ∈ B, Exposed (fun z => V (a,z)) (sliceAt W a) (sliceAt H a)) :
    Definable sourceAtoms (returns V W H) :=
  returns_of_marks (analytic_marked_returns hc hB hb ha ht hw hh hsw hconn hd hex)

theorem arbitrary_marks (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe))
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H) (hsw : W ⊆ B ×ˢ globe)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (markedReturns V W H) := by
  apply visible_marks hc hB hb ha ht hw hh hsw hd
  intro a hab γ t h _ _
  exact h.good_frame (hconn a hab) (fun _ hz => (hsw hz).2)

theorem arbitrary_returns (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe))
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H) (hsw : W ⊆ B ×ˢ globe)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (returns V W H) :=
  returns_of_marks (arbitrary_marks hc hB hb ha ht hw hh hsw hconn hd)

end Speissegger.Sphere
