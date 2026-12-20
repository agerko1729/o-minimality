module

public import PeriodMixedFlags.Sections

@[expose] public section

/-!
# Extending flag sections to a prescribed affine open
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}

omit [Smooth S.hom] in
theorem constant (O : Op S) (hx : Schemes.origin x ∈ O.val) (c : ℂ) :
    MixedStalks.scalar x hx (algebraMap ℂ (Op.ring O) c) = c := by
  change Stalk.char x (Stalk.scalar _ hx _) = _
  rw [Stalk.char_germ x O hx,Op.value_eq _ _ hx,AlgHom.commutes]
  rfl

theorem extension (O : Op S) (a : Op.ring O) (v : Op.sections (Op.basic O a) D.M)
    (hv : v ∈ sections D W (Op.basic O a).val) :
    ∃ n : ℕ,∃ s ∈ sections D W O.val,0 < n ∧ MixedStalks.Extends a v le_rfl n s := by
  obtain ⟨n,s,hn,hs⟩ := MixedStalks.extension a v O.prop
  refine ⟨n,s,?_,hn,hs⟩
  intro x hx
  rw [hs x hx]
  by_cases h : Schemes.origin x ∈ S.left.basicOpen a
  · exact (fibers D W x).smul_mem _ (hv x h)
  rw [not_ne_iff.mp (mt (MixedStalks.basic x hx a).mpr h),zero_pow hn.ne',zero_smul]
  exact Submodule.zero_mem _

theorem global (O : Op S) (hx : Schemes.origin x ∈ O.val) (hy : Schemes.origin x ∈ U)
    {v : Γ(D.M,U)} (hv : v ∈ sections D W U) :
    ∃ s ∈ sections D W O.val, read D x hx s = read D x hy v := by
  obtain ⟨a,k,hu⟩ := O.prop.exists_basicOpen_le ⟨_,hy⟩ hx
  obtain ⟨n,s,hs,_,he⟩ := extension D W O a _ (restrict D W k hv)
  let c := MixedStalks.scalar x hx a ^ n
  have hc : c ≠ 0 := pow_ne_zero _ ((MixedStalks.basic x hx a).mp hu)
  have eq : read D x hx s = c • read D x hy v := by
    rw [value,value,Comparison.sectionClass,he x hx,MixedStalks.restrict_value x k hu,map_smul]
    rfl
  refine ⟨algebraMap ℂ (Op.ring O) c⁻¹ • s,Submodule.smul_mem _ _ hs,?_⟩
  rw [scalar,constant,eq,inv_smul_smul₀ hc]

theorem generated (h : HodgeFlags.Step D W) : Generated D W := by
  obtain ⟨Y,hy⟩ := (HodgeFlags.criterion _ _).mp h
  intro x O hx v hv
  obtain ⟨C,hc,⟨E⟩⟩ := Flat.joint D.M Y.N x
  obtain ⟨s,hs,rfl⟩ := MixedStrictness.sections D x C.U hc Y E v (by rwa [hy])
  have ht : s ∈ sections D W C.U.val := by rw [sections,← HodgeWeights.sections _ _ hy]; exact hs
  obtain ⟨w,hw,he⟩ := global D W O hx hc ht
  exact ⟨w,hw,he.trans (value ..)⟩

end SharpPeriods.MixedFlags
