module
public import CompactQuestion
public import CompactGraph
public import Speissegger.Intrinsic.Chart
public import AppendixProof

/-!
# Uniform finiteness for compact analytic families

For the sphere use the radial extension of the velocity and subtract
its normal component. This ensures tangency even at parameters of the
definable neighborhood outside the compact set. For the parameters of
interest, neither operation changes any orbit on the sphere.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.CompactFamily
open Question FamilyQuestion CycleQuestion
set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M C : Set E} {X Y : E → E}

private theorem orbit_transfer (h : EqOn X Y M) (hc : Orbit M X C) : Orbit M Y C := by
  obtain ⟨⟨η, hd, hp, hn, he⟩, hs⟩ := hc
  refine ⟨⟨η, ?_, hp, hn, he⟩, hs⟩
  intro t
  rw [← h (hs (he ▸ mem_range_self t))]
  exact hd t

private theorem cycle_transfer (h : EqOn X Y M) (hc : LimitCycle M X C) :
    LimitCycle M Y C := by
  obtain ⟨hc, U, ho, hs, hu⟩ := hc
  exact ⟨orbit_transfer h hc, U, ho, hs, fun D hd => hu D (orbit_transfer h.symm hd)⟩

/-- An orbit stays isolated after changing the open phase domain
provided the entire orbit is still present. -/
private theorem cycle_change_domain {D : Set E} (ho : IsOpen M)
    (hc : LimitCycle M X C) (hs : C ⊆ D) : LimitCycle D X C := by
  obtain ⟨⟨hc, hm⟩, U, hu, hcu, hi⟩ := hc
  refine ⟨⟨hc, hs⟩, U ∩ M, hu.inter ho, subset_inter hcu hm, ?_⟩
  intro B hb hsub
  exact hi B ⟨hb.1, hsub.trans inter_subset_right⟩ (hsub.trans inter_subset_left)

variable {A : Type}

private def project (V : A × Space → Space) (w : A × Space) :=
  V w - dot w.2 (V w) • w.2

private theorem project_tangent (V : A × Space → Space) (a : A) (p : Space)
    (hp : p ∈ sphere) : dot p (project V (a,p)) = 0 := by
  change Sphere.dot p (V (a,p) - Sphere.dot p (V (a,p)) • p) = 0
  rw [Sphere.dot_sub, Sphere.dot_smul, show Sphere.dot p p = 1 from hp, mul_one, sub_self]

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem projected_analytic {V : A × Space → Space} {w : A × Space}
    (h : AnalyticAt ℝ V w) : AnalyticAt ℝ (project V) w :=
  h.sub ((Sphere.analytic_dot analyticAt_snd h).smul analyticAt_snd)

private theorem spherical {D : Set (A × Space)} {V : A × Space → Space}
    (ho : IsOpen D) (ha : AnalyticOnNhd ℝ (project V) D) :
    Spherical D (project V) := by
  have hc (a : A) (n : Space) (z : Plane) :
      AnalyticAt ℝ (fun x => (a, fromChart n x)) z :=
    analyticAt_const.prod (Sphere.analytic_paint n z)
  refine ⟨?_, ?_, fun a p hp _ => project_tangent V a p hp⟩
  · intro a n _
    exact ho.preimage (continuous_iff_continuousAt.mpr fun z => (hc a n z).continuousAt)
  intro a n _ z hz
  exact ((ha _ hz).comp_of_eq (hc a n z) rfl).contDiffAt.contDiffWithinAt

/-- No regularity of the compact parameter set is required. -/
theorem global_finiteness : GlobalFiniteness := by
  intro A _ _ _ K V hk ha ht
  have hi : Sphere.Intrinsic K V := by
    intro a ha' p hp
    obtain ⟨n, hn, hv, han⟩ := ha a ha' p hp
    exact ⟨n, hn, ⟨hp, hv⟩, han⟩
  let W := project (Sphere.extend V)
  have hw : AnalyticOnNhd ℝ W (K ×ˢ sphere) :=
    fun w h => projected_analytic (hi.extended w h)
  obtain ⟨D, ho, hs, hd, hg⟩ := given_near_compact (hk.prod Sphere.globe_compact) hw
  obtain ⟨N, hb⟩ := (Appendix.bounded A).2 W D hg (spherical ho hd)
  refine ⟨N, fun a ha' => ?_⟩
  have hm : sphere ∩ fibre D a = sphere :=
    inter_eq_left.mpr (fun p hp => hs ⟨ha',hp⟩)
  have he : EqOn (fun p => V (a,p)) (fun p => W (a,p)) sphere := by
    intro p hp
    change V (a,p) = Sphere.extend V (a,p) - dot p (Sphere.extend V (a,p)) • p
    rw [Sphere.extend_eq V a hp, ht a ha' p hp, zero_smul, sub_zero]
  apply le_trans _ (hb a)
  apply encard_mono
  intro C hC
  change LimitCycle (sphere ∩ fibre D a) (fun p => W (a,p)) C
  rw [hm]
  exact cycle_transfer he hC

theorem ambient_finiteness : AmbientFiniteness := by
  intro A _ _ _ K V hk ha ht
  apply global_finiteness A K V hk _ ht
  intro a h p hp
  obtain ⟨n, hn, hv, hj⟩ := Sphere.intrinsic_of_ambient ha a h p hp
  exact ⟨n, hn, hv.2, hj⟩

/-- Count planar cycles contained in a given compact set, uniformly on
a compact set of parameters. -/
theorem planar_finiteness : PlanarFiniteness := by
  intro A _ _ _ K H U V hk hh hu ha
  obtain ⟨D, ho, hs, hd, hg⟩ := given_near_compact (hk.prod hh) ha
  have hv : Planar D V := by
    intro a
    refine ⟨ho.preimage (continuous_const.prodMk continuous_id), ?_⟩
    intro z hz
    exact ((hd _ hz).comp (analyticAt_const.prod analyticAt_id)).contDiffAt.contDiffWithinAt
  obtain ⟨N, hb⟩ := (Appendix.bounded A).1 V D hg hv
  refine ⟨N, fun a h => le_trans ?_ (hb a)⟩
  apply encard_mono
  rintro C ⟨hc, hsub⟩
  exact cycle_change_domain (hu a h) hc (fun p hp => ⟨mem_univ _, hs ⟨h, hsub hp⟩⟩)

end Speissegger.CompactFamily
