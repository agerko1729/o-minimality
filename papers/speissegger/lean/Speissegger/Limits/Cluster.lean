module

public import Speissegger.Limits.Trace

@[expose] public section

/-!
# Ultrafilter limits of definable families of sets

The ambient norm need not be definable. Euclidean balls
in fixed linear coordinates give a definable basis of
the same topology.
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

open Hilbert16

variable {I : Type} {u : Ultrafilter I} {a : I → A} {S : Set (A × E)}

def box (x : E) (r : ℝ) := {y | Domain.quad (x-y) < r*r}

theorem box_nhds (x : E) {r : ℝ} (hr : 0 < r) : box x r ∈ 𝓝 x := by
  let e := Domain.coords E
  have he : box x r = e ⁻¹' Metric.ball (e x) r := by
    ext y
    change Domain.quad (x-y) < r*r ↔ dist (e y) (e x) < r
    rw [dist_comm,Domain.quad,map_sub,← pow_two,dist_eq_norm,sq_lt_sq₀ (norm_nonneg _) hr.le]
  rw [he]
  exact e.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)

theorem box_basis {x : E} {U : Set E} (h : U ∈ 𝓝 x) : ∃ r > (0:ℝ), box x r ⊆ U := by
  by_contra! hn
  have hc : x ∈ closure Uᶜ := by
    apply mem_closure_quad.mpr
    intro r hr
    obtain ⟨y,hy,hu⟩ := Set.not_subset.mp (hn r hr)
    exact ⟨y,hu,hy⟩
  rw [closure_compl] at hc
  exact hc (mem_interior_iff_mem_nhds.mpr h)

def cluster (u : Ultrafilter I) (a : I → A) (S : Set (A × E)) : Set E :=
  {x | ∀ U ∈ 𝓝 x, ∀ᶠ i in u, ∃ y ∈ U, (a i,y) ∈ S}

theorem definable_cluster (ht : Tests L) (u : Ultrafilter I) (a : I → A)
    (hs : Definable L S) : Definable L (cluster u a S) := by
  let T := {w : A × E × ℝ | ∃ y ∈ box w.2.1 w.2.2, (w.1,y) ∈ S}
  let p := DefMap.var (T := L) (X := (A × E × ℝ) × E)
  have hT : Definable L T :=
    (((p.fst.snd.fst.sub p.snd).quad.less (p.fst.snd.snd.smul p.fst.snd.snd)).inter
      ((p.fst.fst.pair p.snd).test hs)).ex
  have h := definable_trace ht u a hT
  have he : cluster u a S = {x | ∀ r : ℝ, 0 < r → (x,r) ∈ trace u a T} := by
    ext x
    constructor
    · exact fun h r hr => h _ (box_nhds x hr)
    intro h U hU
    obtain ⟨r,hr,hsub⟩ := box_basis hU
    filter_upwards [h r hr] with i hi
    obtain ⟨y,hy,hm⟩ := hi
    exact ⟨y,hsub hy,hm⟩
  rw [he]
  exact ((DefMap.var.snd.test .positive).imp h).every

variable {K : Set E}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cluster_eq (hK : IsClosed K)
    (h₀ : ∀ x ∈ K, ∀ r > (0:ℝ), ∀ᶠ i in u, ∃ y ∈ sliceAt S (a i), dist y x < r)
    (h₁ : ∀ r > (0:ℝ), ∀ᶠ i in u, ∀ x ∈ sliceAt S (a i), ∃ y ∈ K, dist x y < r) :
    cluster u a S = K := by
  ext x
  constructor
  · intro hx
    rw [← hK.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro r hr
    have hk := hx _ (Metric.ball_mem_nhds x (half_pos hr))
    obtain ⟨i,⟨v,hv,hv'⟩,hi⟩ := (hk.and (h₁ _ (half_pos hr))).exists
    obtain ⟨y,hy,hy'⟩ := hi v hv'
    change dist v x < r/2 at hv
    exact ⟨y,hy,by linarith [dist_triangle x v y,dist_comm x v]⟩
  intro hx U hU
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [h₀ _ hx _ hr] with i hi
  obtain ⟨y,hy,hy'⟩ := hi
  exact ⟨y,hsub hy',hy⟩

end Speissegger.Limits
