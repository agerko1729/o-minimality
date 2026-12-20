module

public import PeriodMixedFlags.Tile
public import PeriodMixedFlags.Semicontinuity

@[expose] public section

/-!
# Characterization of algebraic flags by local rank and fiber generation
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}

theorem constant_chart (hc : Constant W) (hx : Schemes.origin x ∈ U) :
    ∃ C : Chart D.M,Schemes.origin x ∈ C.U.val ∧ C.U.val ≤ U ∧
      ∀ y,Schemes.origin y ∈ C.U.val → rank W y = rank W x := by
  obtain ⟨Z,hz,he⟩ := area (hc x)
  obtain ⟨C,ht,k⟩ := shrink D.M (U ⊓ Z) _ ⟨hx,hz⟩
  exact ⟨C,ht,k.trans inf_le_left,fun y hy => he y (k hy).2⟩

theorem algebraic (h : Generated D W) (hc : Constant W) : HodgeFlags.Step D W := by
  have hg : (fibers D W).Covered := by
    intro s
    obtain ⟨x,hx,ho⟩ := MixedStalks.specializes s (show s ∈ ⊤ from trivial)
    obtain ⟨C,hc',_,he⟩ := constant_chart D W hc hx
    obtain ⟨B,ha,hb,_⟩ := choose D W C hc' _ le_rfl (h x C.U hc')
    have hf : B.Full := fun y hy => ((he y (B.k hy)).trans ha.symm).le
    exact ⟨B.tile hf,ho.mem_open B.O.val.isOpen hb⟩
  exact (HodgeFlags.criterion D W).mpr ⟨_,HodgeWeights.space_eq D W hg⟩

theorem step_iff : HodgeFlags.Step D W ↔ Generated D W ∧ Constant W :=
  ⟨fun h => ⟨generated D W h,locally_constant D W h⟩,fun h => algebraic D W h.1 h.2⟩

theorem restrict_sum (k : V' ≤ U) {s : Γ(D.M,U)} (h : s ∈ sumModule D W T U) :
    Stalk.cut D.M k s ∈ sumModule D W T V' := by
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.add_mem_sup (restrict D W k hs) (restrict D T k ht)

theorem columns (h : Generated D W) (k : Generated D T) (hc : Constant (W ⊔ T))
    (hx : Schemes.origin x ∈ U) :
    ∃ (C : Chart D.M) (B : Columns D (W ⊔ T) C),
      Schemes.origin x ∈ B.O.val ∧ B.O.val ≤ U ∧ B.Full ∧ ∀ i,B.vec i ∈ sumModule D W T B.O.val := by
  obtain ⟨C,hy,j,he⟩ := constant_chart D _ hc hx
  obtain ⟨B,ha,hb,ht⟩ := choose D _ C hy _ (subset D W T) (lifts D W T h k C.U hy)
  exact ⟨C,B,hb,le_trans B.k j,fun y hy => ((he y (B.k hy)).trans ha.symm).le,
    fun i => restrict_sum D W T B.k (ht i)⟩

end SharpPeriods.MixedFlags
