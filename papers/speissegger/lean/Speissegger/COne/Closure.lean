module

public import Speissegger.COne.Graph
public import Speissegger.COne.Extend

@[expose] public section

/-!
# Joining a tangent branch to a regular limit point

With bounded slope, the graph has a Lipschitz extension. The
differential equation then extends its derivative to either
endpoint where the field is continuous and horizontally regular.
This works at junctions between different analytic patches.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface
open DulacOmin.Tangency (SameLeaf)

namespace Speissegger.COne

set_option autoImplicit false

variable {V : Plane → Plane} {K : Set Plane} {I : Set ℝ} {f : ℝ → ℝ} {x y : Plane} {a b : ℝ}

theorem between_closure (hI : I.OrdConnected) (ha : a ∈ closure I) (hb : b ∈ closure I) :
    Ioo a b ⊆ I := by
  intro t ht
  obtain ⟨p,hp,hp'⟩ := mem_closure_iff.mp ha (Iio t) isOpen_Iio ht.1
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp hb (Ioi t) isOpen_Ioi ht.2
  exact hI.out hp' hq' ⟨hp.le,hq.le⟩

theorem graph_closure_leaf (hI : I.OrdConnected) (hc : ContinuousOn V K)
    (hn : ∀ z ∈ K, (V z).1 ≠ 0) (hm : ∀ t ∈ I, path f t ∈ K)
    (hd : ∀ t ∈ I, HasDerivAt f (ratio V (path f t)) t)
    {C : NNReal} (hC : ∀ t ∈ I, ‖ratio V (path f t)‖₊ ≤ C)
    (hx : x ∈ K ∩ closure (path f '' I)) (hy : y ∈ K ∩ closure (path f '' I)) :
    SameLeaf V K x y := by
  have hLip : LipschitzOnWith C f I := by
    apply hI.convex.lipschitzOnWith_of_nnnorm_deriv_le (fun t ht => (hd t ht).differentiableAt)
    intro t ht
    rw [(hd t ht).deriv]
    exact hC t ht
  obtain ⟨g,hg,he⟩ := hLip.extend_real
  have hc' : Continuous (path g) := continuous_id.prodMk hg.continuous
  have hsub : closure (path f '' I) ⊆ {w : Plane | path g w.1 = w} ∩ Prod.fst ⁻¹' closure I := by
    apply closure_minimal _ ((isClosed_eq (hc'.comp continuous_fst) continuous_id).inter
      (isClosed_closure.preimage continuous_fst))
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨Prod.ext rfl (he hu).symm,subset_closure hu⟩
  have hab {u v : Plane} (hu : u ∈ K ∩ closure (path f '' I)) (hv : v ∈ K ∩ closure (path f '' I))
      (hlt : u.1 < v.1) : SameLeaf V K u v := by
    let D := Icc u.1 v.1
    let J := Ioo u.1 v.1
    have hJ : J ⊆ I := between_closure hI (hsub hu.2).2 (hsub hv.2).2
    have h₁ : path g u.1 = u := (hsub hu.2).1
    have h₂ : path g v.1 = v := (hsub hv.2).1
    have h₃ (t) (ht : t ∈ J) : path g t = path f t := Prod.ext rfl (he (hJ ht)).symm
    have hms : MapsTo (path g) D K := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | hl
      · rw [h₁]; exact hu.1
      rcases ht.2.eq_or_lt with rfl | hr
      · rw [h₂]; exact hv.1
      rw [h₃ t ⟨hl,hr⟩]
      exact hm t (hJ ⟨hl,hr⟩)
    let w := fun t => ratio V (path g t)
    have hw : ContinuousOn w D := (ratio_cont hc hn).comp hc'.continuousOn hms
    have hder (t) (ht : t ∈ J) : HasDerivAt g (w t) t := by
      rw [show w t = ratio V (path f t) by simp only [w,h₃ t ht]]
      apply (hd t (hJ ht)).congr_of_eventuallyEq
      exact (isOpen_Ioo.eventually_mem ht).mono fun _ ht' => (he (hJ ht')).symm
    obtain ⟨q,hq,hdq⟩ := extend_deriv hlt hg.continuous.continuousOn hw hder
    have hval (t) (ht : t ∈ D) : path q t = path g t := Prod.ext rfl (hq ht)
    have hpath (t) (ht : t ∈ D) : path q t ∈ K := (hval t ht).symm ▸ hms ht
    have hder' (t) (ht : t ∈ D) : HasDerivAt q (ratio V (path q t)) t := by
      rw [hval t ht]
      exact hdq t ht
    have hL := left_mem_Icc.mpr hlt.le
    have hR := right_mem_Icc.mpr hlt.le
    have h := graph_leaf ordConnected_Icc hc hn hpath hder' hL hR
    rwa [hval _ hL,hval _ hR,h₁,h₂] at h
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact hab hx hy h
  · exact .inl ((hsub hx.2).1.symm.trans ((congrArg (path g) h).trans (hsub hy.2).1))
  exact (hab hy hx h).symm

end Speissegger.COne
