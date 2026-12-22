module

public import Speissegger.Limits.Cluster
public import DulacOmin.Source
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Hausdorff limits in the common o-minimal expansion

The sequence of parameters need not be definable.
For extended Hausdorff distance any closed limit and
any proper parameter filter suffice. The ordinary
real-valued distance requires finite extended distance.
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

open Metric

variable {I : Type} {l : Filter I} [l.NeBot] {a : I → A}
  {S : Set (A × E)} {K : Set E}

theorem definable_of_approximation (ht : Tests L) (hs : Definable L S) (hK : IsClosed K)
    (h₀ : ∀ x ∈ K, ∀ r > (0:ℝ), ∀ᶠ i in l, ∃ y ∈ sliceAt S (a i), dist y x < r)
    (h₁ : ∀ r > (0:ℝ), ∀ᶠ i in l, ∀ x ∈ sliceAt S (a i), ∃ y ∈ K, dist x y < r) :
    Definable L K := by
  have he : cluster (Ultrafilter.of l) a S = K := cluster_eq hK
    (fun x hx r hr => (h₀ x hx r hr).filter_mono (Ultrafilter.of_le l))
    (fun r hr => (h₁ r hr).filter_mono (Ultrafilter.of_le l))
  rw [← he]
  exact definable_cluster ht _ _ hs

theorem definable_of_hausdorffEDist (ht : Tests L) (hs : Definable L S) (hK : IsClosed K)
    (h : Tendsto (fun i => hausdorffEDist (sliceAt S (a i)) K) l (𝓝 0)) :
    Definable L K := by
  have hh (r : ℝ) (hr : 0 < r) : ∀ᶠ i in l, hausdorffEDist (sliceAt S (a i)) K < ENNReal.ofReal r :=
    h.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hr))
  refine definable_of_approximation (a := a) (l := l) ht hs hK ?_ ?_
  · intro x hx r hr
    filter_upwards [hh r hr] with i hi
    rw [hausdorffEDist_comm] at hi
    obtain ⟨y,hy,hd⟩ := exists_edist_lt_of_hausdorffEDist_lt hx hi
    rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hr,dist_comm] at hd
    exact ⟨y,hy,hd⟩
  intro r hr
  filter_upwards [hh r hr] with i hi x hx
  obtain ⟨y,hy,hd⟩ := exists_edist_lt_of_hausdorffEDist_lt hx hi
  rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hr] at hd
  exact ⟨y,hy,hd⟩

theorem definable_of_hausdorffDist (ht : Tests L) (hs : Definable L S) (hK : IsClosed K)
    (hf : ∀ᶠ i in l, hausdorffEDist (sliceAt S (a i)) K ≠ ⊤)
    (h : Tendsto (fun i => hausdorffDist (sliceAt S (a i)) K) l (𝓝 0)) :
    Definable L K := by
  refine definable_of_approximation (a := a) (l := l) ht hs hK ?_ ?_
  · intro x hx r hr
    filter_upwards [h.eventually (eventually_lt_nhds hr),hf] with i hi hfin
    exact exists_dist_lt_of_hausdorffDist_lt' hx hi hfin
  intro r hr
  filter_upwards [h.eventually (eventually_lt_nhds hr),hf] with i hi hfin x hx
  exact exists_dist_lt_of_hausdorffDist_lt hx hi hfin

/-- A Hausdorff limit of nonempty compact fibres in the common expansion. -/
theorem hausdorff_limit {a : ℕ → A} (hs : Definable sourceAtoms S) (hK : IsCompact K)
    (hcomp : ∀ n, IsCompact (sliceAt S (a n))) (hne : ∀ n, (sliceAt S (a n)).Nonempty)
    (h : Tendsto (fun n => hausdorffDist (sliceAt S (a n)) K) atTop (𝓝 0)) :
    Definable sourceAtoms K := by
  rcases K.eq_empty_or_nonempty with rfl | hK'
  · exact .empty
  refine definable_of_hausdorffDist source_tests hs hK.isClosed (.of_forall fun i => ?_) h
  exact hausdorffEDist_ne_top_of_nonempty_of_bounded (hne i) hK' (hcomp i).isBounded hK.isBounded

end Speissegger.Limits
