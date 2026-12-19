module

public import PeriodEtale.Cut
public import PeriodVolumes.Generic

@[expose] public section

/-!
# Nonvanishing on a dense subset in étale coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description MvPolynomial Metric

open scoped Topology
variable {n a k : ℕ} {P : CPoly n}

theorem nonzero_dense (hp : P ≠ 0) : Dense {z : Space n | eval z P ≠ 0} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra! hh
  apply hp
  let s i := ball (x i) ε
  have hs : ∀ i, (s i).Infinite := fun i => infinite_of_mem_nhds (x i) (ball_mem_nhds _ hε)
  refine MvPolynomial.funext_set s hs fun y hy => ?_
  rw [map_zero]
  by_contra h
  have hd : dist y x < ε := (dist_pi_lt_iff hε).mpr fun i => hy i (mem_univ i)
  exact hd.not_ge (by simpa only [dist_comm] using hh y h)

theorem dense (A : Affine n a) (hp : P ≠ 0) : base A k ⊆ closure (good A P k) := by
  intro x hx
  let z := Grid.join x
  obtain ⟨D,hd⟩ := A.disc_exists hx
  let q := A.u z
  change D.center = z at hd
  have hn : q ∈ neighborhood D := by unfold q; rw [← hd]; exact neighborhood_mem D
  have hi : unscale D q = z := unscale_left D hx (hd ▸ D.center_inner)
  let g := fun y => Fin.append (initial x) (Grid.split (unscale D y))
  have he : g q = x := by
    simp only [g,hi,z,split_join,append_split]
  have hg : ContinuousAt g q :=
    SharpLN.Presentation.continuous_join.continuousAt.comp
      ((continuousAt_const (y := initial x)).prodMk (split_cont.continuousAt.comp (unscale_analytic D hn).continuousAt))
  rw [mem_closure_iff_nhds]
  intro V hV
  have h : g ⁻¹' V ∈ 𝓝 q := hg (he.symm ▸ hV)
  obtain ⟨u,⟨hu,hV'⟩,hu'⟩ := mem_closure_iff_nhds.mp (nonzero_dense hp q) _
    (inter_mem ((neighborhood_open D).mem_nhds hn) h)
  refine ⟨g u,hV',?_⟩
  change Grid.join (g u) ∈ A.part ∧ eval (A.u (Grid.join (g u))) P ≠ 0
  rw [show Grid.join (g u) = unscale D u from Grid.join_split _ _,unscale_right D hu]
  exact ⟨unscale_into D hu,hu'⟩

end SharpPeriods.Etale
