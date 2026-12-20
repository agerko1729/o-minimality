module

public import PeriodMixedFlags.Basis

@[expose] public section

/-!
# Semicontinuity of intersections and sums of subbundles
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}

def sumModule (U : S.left.Opens) := sections D W U ⊔ sections D T U

theorem subset : sumModule D W T U ≤ sections D (W ⊔ T) U :=
  sup_le (shift D _ _ le_sup_left) (shift D _ _ le_sup_right)

theorem lifts (h : Generated D W) (k : Generated D T) (C : Op S) (hx : Schemes.origin x ∈ C.val)
    (v : V P x) (hv : v ∈ (W ⊔ T) x) : ∃ s ∈ sumModule D W T C.val, read D x hx s = v := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨s,hs,rfl⟩ := h x C hx a ha
  obtain ⟨t,ht,rfl⟩ := k x C hx b hb
  exact ⟨s+t,Submodule.add_mem_sup hs ht,map_add _ _ _⟩

theorem sum (h : Generated D W) (k : Generated D T) : Generated D (W ⊔ T) := by
  intro x C hx v hv
  obtain ⟨s,hs,he⟩ := lifts D W T h k C hx v hv
  exact ⟨s,subset D W T hs,he⟩

theorem lower (h : Generated D W) (x : Schemes.Point S) : ∀ᶠ y in near x,rank W x ≤ rank W y := by
  obtain ⟨C,hx⟩ := neighborhood D.M x
  obtain ⟨B,he,hb,_⟩ := choose D W C hx _ le_rfl (h x C.U hx)
  filter_upwards [within hb] with y hy
  rw [← he]
  exact B.lower hy

theorem upper (h : HodgeFlags.Step D W) (k : HodgeFlags.Step D T) (x : Schemes.Point S) :
    ∀ᶠ y in near x,rank (W ⊓ T) y ≤ rank (W ⊓ T) x := by
  filter_upwards [locally_constant D W h x,locally_constant D T k x,
    lower D _ (sum D W T (generated D W h) (generated D T k)) x] with y hy ht he
  have ha := formula W T x
  have hb := formula W T y
  omega

theorem add_rank (a : Constant W) (b : Constant T) (h : Constant (W ⊓ T)) : Constant (W ⊔ T) := by
  intro x
  filter_upwards [a x,b x,h x] with y hy ht he
  have ha := formula W T x
  have hb := formula W T y
  omega

end SharpPeriods.MixedFlags
