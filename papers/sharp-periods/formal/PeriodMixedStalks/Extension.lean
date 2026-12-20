module

public import PeriodMixedStalks.Powers

@[expose] public section

/-!
# Clearing poles of arbitrary vector bundle sections on an affine open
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

variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem extension (hU : IsAffineOpen U) : ∃ (n : ℕ) (v : Γ(M,U)), 0 < n ∧ Extends a z le_rfl n v := by
  have h (x : U) : ∃ (V : S.left.Opens) (k : V ≤ U) (n : ℕ) (v : Γ(M,V)),
      x.val ∈ V ∧ Extends a z k n v := by
    obtain ⟨A,ha,⟨B⟩⟩ := Frame.local_basis M x.val
    obtain ⟨V,hv,hV⟩ := Op.neighborhood (U ⊓ A) x.val ⟨x.prop,ha⟩
    obtain ⟨n,v,_,he⟩ := local_power a z (hV.trans inf_le_left) V.prop (B.restrict (hV.trans inf_le_right))
    exact ⟨V.val,_,n,v,hv,he⟩
  choose V k n v hV hv using h
  obtain ⟨T,hT⟩ := hU.isCompact.elim_finite_subcover (fun x => (V x : Set S.left))
    (fun x => (V x).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hV ⟨x,hx⟩⟩)
  let m := T.sup n + 1
  let A (i : T) := V i.val
  let w (i : T) := Stalk.cutRing (k i.val) a ^ (m - n i.val) • v i.val
  have hw (i : T) : Extends a z (k i.val) m (w i) :=
    raise a z (le_trans (Finset.le_sup i.prop) (Nat.le_succ _)) (hv i.val)
  have hc : U ≤ iSup A := by
    intro x hx
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hT hx)
    exact (le_iSup A ⟨i,hi⟩) he
  have hj : M.presheaf.IsCompatible A w := by
    intro i l
    change Stalk.cut M (show A i ⊓ A l ≤ A i from inf_le_left) (w i) = Stalk.cut M inf_le_right (w l)
    refine eq_sections _ _ fun x hx => ?_
    rw [restrict_value x _ hx,restrict_value x _ hx,hw i x hx.1,hw l x hx.2]
  obtain ⟨b,hb,_⟩ := (RationalMorphism.sheaf M).existsUnique_gluing' A U (fun i => homOfLE (k i.val)) hc w hj
  refine ⟨m,b,Nat.zero_lt_succ _,fun x hx => ?_⟩
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hT hx)
  have e : Stalk.cut M (k i) b = w ⟨i,hi⟩ := hb ⟨i,hi⟩
  rw [← restrict_value x (k i) he b,e]
  exact hw ⟨i,hi⟩ x he

end SharpPeriods.MixedStalks
