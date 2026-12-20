module

public import PeriodMixedStalks.Numerators

@[expose] public section

/-!
# Extension across a basic open by positive powers of its defining equation
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles HodgeComparison AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} {U V : S.left.Opens}

variable (a : Γ(S.left,U))
local notation "D" => S.left.basicOpen a
local notation "j" => S.left.basicOpen_le a
variable (z : Γ(M,S.left.basicOpen a))

def Extends (k : V ≤ U) (n : ℕ) (v : Γ(M,V)) : Prop :=
  ∀ (x : Schemes.Point S) (h : Schemes.origin x ∈ V),
    sectionValue v x = scalar x (k h) a ^ n • sectionValue z x

theorem raise {k : V ≤ U} {n m : ℕ} (hn : n ≤ m) {v : Γ(M,V)} (h : Extends a z k n v) :
    Extends a z k m (Stalk.cutRing k a ^ (m-n) • v) := by
  intro x hx
  rw [multiple x hx,map_pow,restrict_scalar,h x hx,smul_smul,← pow_add,Nat.sub_add_cancel hn]

theorem local_power (k : V ≤ U) (hV : IsAffineOpen V) (B : Frame.Basis M V) :
    ∃ (n : ℕ) (v : Γ(M,V)), 0 < n ∧ Extends a z k n v := by
  let b := Stalk.cutRing k a
  let W := S.left.basicOpen b
  let l : W ≤ V := S.left.basicOpen_le b
  have e : W = V ⊓ D := S.left.basicOpen_res a (homOfLE k).op
  let q : W ≤ D := e.le.trans inf_le_right
  obtain ⟨n,v,hv⟩ := on_frame b hV B (Stalk.cut M q z)
  refine ⟨n+1,b • v,Nat.zero_lt_succ _,fun x hx => ?_⟩
  have eb : scalar x hx b = scalar x (k hx) a := restrict_scalar x k hx a
  rw [multiple x hx,eb,pow_succ']
  by_cases h : Schemes.origin x ∈ W
  · have hg := congrArg (fun t : Γ(M,W) => sectionValue t x) hv
    rw [restrict_value x l h,multiple x h,map_pow,restrict_scalar x l h,restrict_value x q h,eb] at hg
    rw [hg,smul_smul]
  have hz : scalar x (k hx) a = 0 := eb ▸ not_ne_iff.mp (mt (basic x hx b).mpr h)
  rw [hz,zero_mul,zero_smul,zero_smul]

end SharpPeriods.MixedStalks
