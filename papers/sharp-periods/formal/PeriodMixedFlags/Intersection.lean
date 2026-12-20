module

public import PeriodMixedFlags.Generation

@[expose] public section

/-!
# Joint lifting of two flags of constant intersection rank
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}

theorem intersection (h : Generated D W) (k : Generated D T) (hc : Constant (W ⊔ T)) :
    Generated D (W ⊓ T) := by
  intro x O hx v hv
  obtain ⟨C,B,hy,_,hf,he⟩ := columns D W T h k hc hx
  obtain ⟨s,hs,ha⟩ := h x B.O hy v hv.1
  obtain ⟨t,ht,hb⟩ := k x B.O hy v hv.2
  have hu : s - t ∈ sections D (W ⊔ T) B.O.val :=
    Submodule.sub_mem _ (shift D _ _ le_sup_left hs) (shift D _ _ le_sup_right ht)
  obtain ⟨a,ea⟩ := B.expansion hf _ hu
  have hz (i) : MixedStalks.scalar x hy (a i) = 0 := by
    apply Fintype.linearIndependent_iff.mp (B.good hy) (fun i => MixedStalks.scalar x hy (a i)) _ i
    have eh := congrArg (read D x hy) ea
    rw [map_sum,map_sub,ha,hb,sub_self] at eh
    simpa only [scalar,Columns.v,comp_apply] using eh
  choose p hp q hq hr using fun i => Submodule.mem_sup.mp (he i)
  let w := s - ∑ i,a i • p i
  have hw : w ∈ sections D (W ⊓ T) B.O.val := by
    rw [meet]
    refine ⟨Submodule.sub_mem _ hs (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hp i)),?_⟩
    have e : w = t + ∑ i,a i • q i := by
      simp only [← hr,smul_add,Finset.sum_add_distrib] at ea
      unfold w
      rw [← sub_eq_zero,show s - _ - (t + _) = (s-t) - ((∑ i,a i • p i) + ∑ i,a i • q i) by abel,ea,sub_self]
    rw [e]
    exact Submodule.add_mem _ ht (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i))
  obtain ⟨b,hm,eg⟩ := global D _ O hx hy hw
  refine ⟨b,hm,?_⟩
  simp only [eg,w,map_sub,map_sum,scalar,hz,zero_smul,Finset.sum_const_zero,sub_zero,ha]

theorem steps (h : HodgeFlags.Step D W) (k : HodgeFlags.Step D T) (hc : Constant (W ⊓ T)) :
    HodgeFlags.Step D (W ⊔ T) ∧ HodgeFlags.Step D (W ⊓ T) := by
  obtain ⟨hw,ha⟩ := (step_iff D W).mp h
  obtain ⟨ht,hb⟩ := (step_iff D T).mp k
  have he := add_rank W T ha hb hc
  exact ⟨algebraic D _ (sum D W T hw ht) he,algebraic D _ (intersection D W T hw ht he) hc⟩

end SharpPeriods.MixedFlags
