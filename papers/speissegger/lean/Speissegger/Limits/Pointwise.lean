module

public import Speissegger.Limits.Cluster

@[expose] public section

/-!
# Graphs of pointwise limits

For each input the family need only represent the
values eventually. Neither uniform convergence nor
any definability of the parameter sequence is required.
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

variable {I : Type} {l : Filter I} [l.NeBot] {a : I → A} {D : Set F}
  {S : Set (A × F × E)} {η : I → F → E} {p : F → E}

theorem pointwise_limit (ht : Tests L) (hs : Definable L S) (hd : Definable L D)
    (hη : ∀ t ∈ D, ∀ᶠ k in l, ∀ z, (a k,t,z) ∈ S ↔ η k t = z)
    (hp : ∀ t ∈ D, Tendsto (fun k => η k t) l (𝓝 (p t))) :
    Definable L (graphOn D p) := by
  let u := Ultrafilter.of l
  let T := {w : A × (F × E) × ℝ | ∃ z ∈ box w.2.1.2 w.2.2, (w.1,w.2.1.1,z) ∈ S}
  have hT : Definable L T := by
    let q := DefMap.var (T := L) (X := (A × (F × E) × ℝ) × E)
    exact (((q.fst.snd.fst.snd.sub q.snd).quad.less (q.fst.snd.snd.smul q.fst.snd.snd)).inter
      ((q.fst.fst.pair (q.fst.snd.fst.fst.pair q.snd)).test hs)).ex
  have he : graphOn D p = {w : F × E | w.1 ∈ D ∧ ∀ r : ℝ, 0 < r → (w,r) ∈ trace u a T} := by
    ext ⟨t,z⟩
    refine and_congr_right fun hdom => ?_
    have hseq : Tendsto (fun k => η k t) (u : Filter I) (𝓝 (p t)) :=
      (hp _ hdom).mono_left (Ultrafilter.of_le l)
    have hsol := (hη _ hdom).filter_mono (Ultrafilter.of_le l)
    constructor
    · intro h r hr
      change p t = z at h
      rw [h] at hseq
      change ∀ᶠ i in u, ∃ y ∈ box z r, (a i,t,y) ∈ S
      filter_upwards [hseq.eventually (box_nhds z hr),hsol] with i hi h
      exact ⟨η i t,hi,(h _).mpr rfl⟩
    intro h
    have htend : Tendsto (fun k => η k t) (u : Filter I) (𝓝 z) := by
      intro U hU
      obtain ⟨r,hr,hsub⟩ := box_basis hU
      change ∀ᶠ i in u, η i t ∈ U
      filter_upwards [h r hr,hsol] with i hi h
      obtain ⟨y,hy,hs⟩ := hi
      rw [(h _).mp hs]
      exact hsub hy
    exact tendsto_nhds_unique hseq htend
  rw [he]
  have h := definable_trace ht u a hT
  exact (DefMap.var.fst.test hd).inter ((DefMap.var.snd.test .positive).imp h).every

theorem path_limit (ht : Tests L) {S : Set (A × ℝ × E)} (hs : Definable L S)
    {a : ℕ → A} {η : ℕ → ℝ → E} {p : ℝ → E}
    (hη : ∀ k, ∀ t ∈ Icc 0 1, ∀ z, (a k,t,z) ∈ S ↔ η k t = z)
    (hp : ∀ t ∈ Icc 0 1, Tendsto (fun k => η k t) atTop (𝓝 (p t))) :
    Definable L (graphOn (Icc 0 1) p) :=
  pointwise_limit ht hs (interval_definable ordConnected_Icc)
    (fun t h => .of_forall (fun k => hη k t h)) hp

end Speissegger.Limits
