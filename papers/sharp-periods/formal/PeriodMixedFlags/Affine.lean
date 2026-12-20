module

public import PeriodMixedFlags.Intersection

@[expose] public section

/-!
# Equality of the algebraic sum on every affine open
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}

theorem clear (O : Op S) (v : Op.sections O D.M) (a : Op.ring O)
    (hh : Stalk.cut D.M (Op.basic_le O a) v ∈ sumModule D W T (Op.basic O a).val) :
    ∃ n : ℕ,a^n • v ∈ sumModule D W T O.val := by
  obtain ⟨s,hs,t,ht,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨m,u,hu,hm,hv⟩ := extension D W O a s hs
  obtain ⟨n,w,hw,hn,hz⟩ := extension D T O a t ht
  have ha := MixedStalks.raise a s (Nat.le_add_right m n) hv
  have hb := MixedStalks.raise a t (Nat.le_add_left n m) hz
  let p := Stalk.cutRing (le_refl O.val) a
  have eq : a^(m+n) • v = p^(m+n-m) • u + p^(m+n-n) • w := by
    refine MixedStalks.eq_sections _ _ fun x hx => ?_
    rw [MixedStalks.multiple x hx,map_pow,MixedInverseImage.value_add,ha x hx,hb x hx,← smul_add]
    change _ = MixedStalks.scalar x hx a ^ (m+n) • (sectionValue s x + sectionValue t x)
    rw [← MixedInverseImage.value_add s t x,he]
    by_cases h : Schemes.origin x ∈ (Op.basic O a).val
    · rw [MixedStalks.restrict_value x _ h]
    rw [not_ne_iff.mp (mt (MixedStalks.basic x hx a).mpr h),zero_pow (by omega),zero_smul,zero_smul]
  exact ⟨_,eq.symm ▸ Submodule.add_mem_sup (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw)⟩

theorem affine (h : Generated D W) (k : Generated D T) (hc : Constant (W ⊔ T)) (O : Op S) :
    sections D (W ⊔ T) O.val = sumModule D W T O.val := by
  refine le_antisymm ?_ (subset D W T)
  intro v hv
  refine MixedStalks.cleared O.prop _ v fun s hs => ?_
  obtain ⟨x,hx,ho⟩ := MixedStalks.specializes s hs
  obtain ⟨C,B,hy,j,hf,he⟩ := columns D W T h k hc hx
  have hh : Stalk.cut D.M j v ∈ sumModule D W T B.O.val := by
    obtain ⟨u,hu⟩ := B.expansion hf _ (restrict D _ j hv)
    rw [← hu]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i)
  obtain ⟨a,l,ha⟩ := O.prop.exists_basicOpen_le ⟨s,ho.mem_open B.O.val.isOpen hy⟩ hs
  have hl := restrict_sum D W T l hh
  rw [AlgebraicBundleFree.Presented.cut_cut] at hl
  obtain ⟨n,hn⟩ := clear D W T O v a hl
  exact ⟨a,n,ha,hn⟩

end SharpPeriods.MixedFlags
