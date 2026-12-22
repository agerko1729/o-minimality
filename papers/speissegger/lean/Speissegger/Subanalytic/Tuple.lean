module

public import Speissegger.Subanalytic.Maps
public import Speissegger.Prepare.Maximum

/-! # Combining and normalising finite tuples over the local algebra -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}


namespace Algebra
variable (K : Algebra p) {ι : Type} [Fintype ι]

theorem maps_product {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {f : X → (i : ι) → E i}
    (h : ∀ i, K.Maps (fun x => f x i)) : K.Maps f := by
  classical
  intro L
  have hs := K.sum Finset.univ fun i _ => h i (L.comp (ContinuousLinearMap.single ℝ E i))
  exact K.congr hs (.of_forall fun x => ContinuousLinearMap.sum_comp_single ℝ E L (f x))

theorem normalize {f : X → ι → ℝ} (hf : ∀ i, K.mem (fun x => f x i)) :
    f =ᶠ[p.l] 0 ∨ ∃ (d : X → ℝ) (a : ι → ℝ),
      K.mem d ∧ (∀ᶠ x in p.l, d x ≠ 0) ∧ Tendsto (fun x i => f x i / d x) p.l (𝓝 a) ∧ a ≠ 0 := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · exact .inl (.of_forall fun _ => Subsingleton.elim _ _)
  obtain ⟨j,hj⟩ := Prepare.maximal_index p.u (fun x i => |f x i|)
  rcases K.either (hf j) with hz | hn
  · left
    have hh (i : ι) : (fun x => f x i) =ᶠ[p.l] 0 := by
      apply K.zero (hf i)
      filter_upwards [hj,hz.filter_mono p.le] with x hx he
      simpa [he] using hx i
    exact (eventually_all.mpr hh).mono fun _ h => funext h
  right
  let d := fun x => f x j
  have h (i : ι) : ∃ u, Tendsto (fun x => f x i / d x) p.l (𝓝 u) :=
    K.divided (hf j) (hf i) (hj.mono fun _ h => h i)
  choose a ha using h
  have he : Tendsto (fun x => f x j / d x) p.l (𝓝 1) :=
    tendsto_const_nhds.congr' (hn.mono fun _ h => (div_self h).symm)
  refine ⟨d,a,hf j,hn,tendsto_pi_nhds.mpr ha,?_⟩
  intro hz
  have hh := tendsto_nhds_unique (ha j) he
  simp [hz] at hh

end Algebra
end Speissegger.Subanalytic
