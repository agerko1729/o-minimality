module

public import PeriodMixedStalks.Maps

@[expose] public section

/-!
# Realizing a joint filtered germ on a common neighborhood
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles GeometricPeriods
variable {S : Schemes.Space} {M N : S.left.Modules} (f : M ⟶ N) (X Y : Part M) (A B : Part N)
  (s : S.left)

open AlgebraicBundleFree.Stalks
variable {U V : S.left.Opens}

abbrev piece (X : Part M) (U : S.left.Opens) := (Map.app X.i U).range

theorem cut_range (k : V ≤ U) {v : Γ(N,U)} (h : v ∈ (Map.app f U).range) :
    Stalk.cut N k v ∈ (Map.app f V).range := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,(Map.cut f k a).symm⟩

theorem germ_range (hs : s ∈ U) {v : Γ(N,U)} (h : v ∈ (Map.app f U).range) :
    Stalk.germ N s hs v ∈ image f s := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,Map.germ f s hs a⟩

theorem realize (hs : s ∈ U) (v : Γ(N,U)) (h : Stalk.germ N s hs v ∈ image f s) :
    ∃ (V : S.left.Opens) (k : V ≤ U), s ∈ V ∧ Stalk.cut N k v ∈ (Map.app f V).range := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨V,k,hv,a,ha,_⟩ := preimage s hs f v u hu
  exact ⟨V,k,hv,a,ha⟩

theorem both (hs : s ∈ U) (a : Γ(M,U)) (h : Stalk.germ M s hs a ∈ step s X ⊓ step s Y) :
    ∃ (V : S.left.Opens) (k : V ≤ U), s ∈ V ∧ Stalk.cut M k a ∈ piece X V ⊓ piece Y V := by
  obtain ⟨W,j,hw,he⟩ := realize X.i s hs a h.1
  obtain ⟨V,k,hv,hi⟩ := realize Y.i s hw (Stalk.cut M j a) (by rw [Stalk.germ_cut];exact h.2)
  exact ⟨V,k.trans j,hv,(cut_cut M j k a) ▸ ⟨cut_range X.i k he,hi⟩⟩

def Near (s : S.left) (v : Γ(N,U)) := ∃ (V : S.left.Opens) (k : V ≤ U),
  s ∈ V ∧ Stalk.cut N k v ∈ (piece X V ⊓ piece Y V).map (Map.app f V)

theorem near_iff (hs : s ∈ U) (v : Γ(N,U)) :
    Near f X Y s v ↔ Stalk.germ N s hs v ∈ partImage f X Y s := by
  constructor
  · rintro ⟨V,k,hv,a,ha,he⟩
    refine ⟨Stalk.germ M s hv a,⟨germ_range _ _ _ ha.1,germ_range _ _ _ ha.2⟩,?_⟩
    exact (Map.germ f s hv a).trans ((congrArg _ he).trans (Stalk.germ_cut N s k hv v))
  rintro ⟨w,hw,he⟩
  obtain ⟨V,k,hv,a,ha,hg⟩ := preimage s hs f v w he
  obtain ⟨W,j,hb,hc⟩ := both X Y s hv a (hg.symm ▸ hw)
  refine ⟨W,j.trans k,hb,_,hc,?_⟩
  rw [← Map.cut,ha,cut_cut]

end SharpPeriods.MixedStalks
