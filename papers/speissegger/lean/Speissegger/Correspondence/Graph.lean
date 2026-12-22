module

public import Speissegger.Correspondence.Field

/-!
# Complement of a graph in a spherical chart

If each vertical line meets a graph at most once, from any point
off the graph one vertical half-line misses it. The omitted pole
lies in the closure of that half-line. The argument is the same
for a horizontal graph and requires no regularity of the graph.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere

variable {X Y : Space → Space} {H J : Set Space} {x y z : Space}


def GraphCell (H : Set Space) : Prop :=
  ∃ n ∈ globe, pole n ∉ H ∧
    (InjOn Prod.fst (paint n ⁻¹' H) ∨ InjOn Prod.snd (paint n ⁻¹' H))

lemma pole_mem_closure {n : Space} (hn : n ∈ globe) {S : Set Plane}
    (hs : ∀ b : ℝ, ∃ z ∈ S, b < ‖z‖) : pole n ∈ closure (paint n '' S) := by
  by_contra hh
  let K := closure (paint n '' S)
  have hk : K ⊆ globe := closure_minimal
    (image_subset_iff.mpr (fun z _ => (paint_visible hn z).1)) globe_compact.isClosed
  have hc : IsCompact K := globe_compact.of_isClosed_subset isClosed_closure hk
  have hr : ContinuousOn (read n) K := fun z hz =>
    (read_continuousAt hn ⟨hk hz,fun he => hh (he ▸ hz)⟩).continuousWithinAt
  obtain ⟨b,hb⟩ := (hc.image_of_continuousOn hr).isBounded.exists_norm_le
  obtain ⟨z,hz,hz'⟩ := hs b
  exact hz'.not_ge (hb z ⟨paint n z,subset_closure ⟨z,hz,rfl⟩,read_paint hn z⟩)

private lemma missing_ray {a : ℝ} {S : Set ℝ} (hn : a ∉ S) (h : S.Subsingleton) :
    ∃ U : Set ℝ, a ∈ U ∧ Disjoint U S ∧ IsPreconnected U ∧ ∀ b : ℝ, ∃ c ∈ U, b < |c| := by
  by_cases hh : ∃ z ∈ S, a ≤ z
  · obtain ⟨z,hz,haz⟩ := hh
    have hlt : a < z := lt_of_le_of_ne haz (fun e => hn (e.symm ▸ hz))
    refine ⟨Iic a,le_rfl,?_,isPreconnected_Iic,?_⟩
    · exact Set.disjoint_left.mpr fun u hu hs => hlt.not_ge (h hs hz ▸ hu)
    intro b
    refine ⟨min a (-b-1),min_le_left _ _,?_⟩
    linarith [min_le_right a (-b-1),neg_le_abs (min a (-b-1))]
  refine ⟨Ici a,le_rfl,Set.disjoint_left.mpr (fun u hu hs => hh ⟨u,hs,hu⟩),isPreconnected_Ici,?_⟩
  intro b
  exact ⟨max a (b+1),le_max_left _ _,(lt_add_one b).trans_le ((le_max_right _ _).trans (le_abs_self _))⟩

private lemma line_through {S : Set Plane} (hinj : InjOn Prod.fst S ∨ InjOn Prod.snd S) (z : Plane) :
    ∃ (f : ℝ → Plane) (a : ℝ), f a = z ∧ Continuous f ∧
      (∀ t, |t| ≤ ‖f t‖) ∧ (f ⁻¹' S).Subsingleton := by
  rcases hinj with h | h
  · refine ⟨fun u => (z.1,u),z.2,rfl,continuous_const.prodMk continuous_id,?_,?_⟩
    · intro t
      exact le_max_right _ _
    exact fun u hu v hv => congrArg Prod.snd (h hu hv rfl)
  refine ⟨fun u => (u,z.2),z.1,rfl,continuous_id.prodMk continuous_const,?_,?_⟩
  · intro t
    exact le_max_left _ _
  exact fun u hu v hv => congrArg Prod.fst (h hu hv rfl)

theorem GraphCell.complement (h : GraphCell H) : IsPreconnected (globe \ H) := by
  obtain ⟨n,hn,hp,hi⟩ := h
  have h₀ : pole n ∈ globe \ H := ⟨reflect_mem hn north_mem,hp⟩
  have hpaint : Continuous (paint n) := continuous_iff_continuousAt.mpr
    (fun z => (analytic_paint n z).continuousAt)
  apply isPreconnected_of_forall (pole n)
  intro z hz
  by_cases he : z = pole n
  · exact ⟨{pole n},singleton_subset_iff.mpr h₀,rfl,he,isPreconnected_singleton⟩
  let w := read n z
  have hw : paint n w = z := paint_read hn ⟨hz.1,he⟩
  obtain ⟨f,a,ha,hf,hb,hsub⟩ := line_through hi w
  have ha' : a ∉ f ⁻¹' (paint n ⁻¹' H) := by simpa [ha,hw] using hz.2
  obtain ⟨U,hu,hd,hpre,hun⟩ := missing_ray ha' hsub
  let K := paint n '' (f '' U)
  have hK : K ⊆ globe \ H := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨(paint_visible hn _).1, Set.disjoint_left.mp hd ht⟩
  have hk : IsPreconnected K := (hpre.image f hf.continuousOn).image _ hpaint.continuousOn
  have hp : pole n ∈ closure K := by
    apply pole_mem_closure hn
    intro b
    obtain ⟨c,hc,hc'⟩ := hun b
    exact ⟨f c,⟨c,hc,rfl⟩,hc'.trans_le (hb c)⟩
  have hz' : z ∈ K := ⟨w,⟨a,hu,ha⟩,hw⟩
  exact ⟨insert (pole n) K,insert_subset h₀ hK,mem_insert _ _,mem_insert_of_mem _ hz',
    hk.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)⟩

end Speissegger.Sphere
