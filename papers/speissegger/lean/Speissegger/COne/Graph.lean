module

public import Speissegger.COne.Leaf
public import Speissegger.COne.Bands
public import Speissegger.Recovery.Time

@[expose] public section

/-!
# Realizing a tangent graph in physical time

No hypotheses beyond continuity and horizontal regularity
of the field along the graph are needed.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly
open DulacOmin
open DulacOmin.Tangency (SameLeaf)

namespace Speissegger.COne

set_option autoImplicit false

variable {V : Plane → Plane} {K : Set Plane} {a b : ℝ} {f : ℝ → ℝ} {I : Set ℝ}

def ratio (V : Plane → Plane) (x : Plane) := (V x).2 / (V x).1

theorem ratio_cont (hc : ContinuousOn V K) (hn : ∀ x ∈ K, (V x).1 ≠ 0) :
    ContinuousOn (ratio V) K := hc.snd.div hc.fst hn

theorem derivative_of_tangent (hd : DifferentiableAt ℝ f a) (hn : (V (path f a)).1 ≠ 0)
    (ht : testDet V f a = 0) : HasDerivAt f (ratio V (path f a)) a := by
  apply hd.hasDerivAt.congr_deriv
  apply (eq_div_iff hn).mpr
  simpa [testDet,det,vector,mul_comm,sub_eq_zero] using ht

theorem graph_run (hab : a < b) (hc : ContinuousOn V K)
    (hp : ∀ x ∈ K, 0 < (V x).1) (hm : ∀ t ∈ Icc a b, path f t ∈ K)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (ratio V (path f t)) t) :
    Runs V K (path f a) (path f b) := by
  let X := fun z => ((1:ℝ),ratio V z)
  have h : Runs X K (path f a) (path f b) :=
    Cone.subarc hab (fun t ht => ⟨(hasDerivAt_id' t).prodMk (hd t ht),hm t ht⟩)
  apply Recovery.runs_speed hc.fst hp _ h
  intro z hz
  apply Prod.ext
  · simp [X]
  dsimp [X,ratio]
  field_simp [(hp z hz).ne']

theorem graph_leaf (hI : I.OrdConnected) (hc : ContinuousOn V K)
    (hn : ∀ x ∈ K, (V x).1 ≠ 0) (hm : ∀ t ∈ I, path f t ∈ K)
    (hd : ∀ t ∈ I, HasDerivAt f (ratio V (path f t)) t) (ha : a ∈ I) (hb : b ∈ I) :
    SameLeaf V K (path f a) (path f b) := by
  let D := path f '' I
  have hD : D ⊆ K := image_subset_iff.mpr hm
  have hp : IsPreconnected D := hI.isPreconnected.image _ (fun t ht =>
    ((hasDerivAt_id' t).prodMk (hd t ht)).continuousAt.continuousWithinAt)
  have hsign {x y : Plane} (hx : x ∈ D) (hy : y ∈ D) : ¬ ((V x).1 ≤ 0 ∧ 0 ≤ (V y).1) := by
    intro he
    obtain ⟨z,hz,he⟩ := hp.intermediate_value hx hy (hc.fst.mono hD) he
    exact hn z (hD hz) he
  have run {r s : ℝ} (hr : r ∈ I) (hs : s ∈ I) (hrs : r < s) :
      SameLeaf V K (path f r) (path f s) := by
    have hsub := hI.out hr hs
    have hmem : ∀ u ∈ Icc r s, path f u ∈ D := fun _ h => mem_image_of_mem _ (hsub h)
    rcases lt_or_gt_of_ne (hn _ (hm r hr)) with hneg | hpos
    · have hspeed : ∀ z ∈ D, 0 < ((-V) z).1 := fun z hz =>
        neg_pos.mpr (lt_of_not_ge fun he => hsign (mem_image_of_mem _ hr) hz ⟨hneg.le,he⟩)
      have hder (u : ℝ) (hu : u ∈ Icc r s) : HasDerivAt f (ratio (-V) (path f u)) u := by
        simpa [ratio] using hd u (hsub hu)
      have hrun := graph_run hrs (hc.neg.mono hD) hspeed hmem hder
      have he : SameLeaf (-V) K (path f r) (path f s) := .inr (.inl (Monotone.runs_mono hD hrun))
      simpa using he.neg
    have hspeed : ∀ z ∈ D, 0 < (V z).1 := fun z hz =>
      lt_of_not_ge fun he => hsign hz (mem_image_of_mem _ hr) ⟨he,hpos.le⟩
    have hrun := graph_run hrs (hc.mono hD) hspeed hmem (fun u hu => hd u (hsub hu))
    exact .inr (.inl (Monotone.runs_mono hD hrun))
  rcases lt_trichotomy a b with h | rfl | h
  · exact run ha hb h
  · exact .inl rfl
  exact (run hb ha h).symm

end Speissegger.COne
