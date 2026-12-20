module

public import PeriodMixedStalks.Exact

@[expose] public section

/-!
# Extending stalk statements from complex points in any prescribed open set
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} (s : S.left) {U : S.left.Opens} (h : s ∈ U)

include h in
theorem specializes [Smooth S.hom] : ∃ x : Schemes.Point S, Schemes.origin x ∈ U ∧ s ⤳ Schemes.origin x := by
  obtain ⟨A,hs,ha⟩ := Op.neighborhood U s h
  let j := (Op.chart A).enter
  have he : range j.left = (A.val : Set S.left) := A.property.range_fromSpec
  obtain ⟨t,rfl⟩ := he.superset hs
  let _ : Smooth (Schemes.affine (Op.ring A)).hom := j.w ▸ inferInstanceAs (Smooth (j.left ≫ S.hom))
  obtain ⟨x,hx⟩ := AlgebraicBundleFree.specializes (X := Schemes.affine (Op.ring A)) t
  exact ⟨x ≫ j,ha (he.subset ⟨x.center,rfl⟩),hx.map j.left.continuous⟩

theorem equal_near (a b : Γ(M,U)) (e : Stalk.germ M s h a = Stalk.germ M s h b) :
    ∃ (V : S.left.Opens) (k : V ≤ U), s ∈ V ∧ Stalk.cut M k a = Stalk.cut M k b := by
  obtain ⟨V,k,hk,he⟩ := Stalk.null M s h (a := a-b) (by rw [map_sub,e,sub_self])
  exact ⟨V,k,hk,sub_eq_zero.mp ((map_sub _ a b).symm.trans he)⟩

theorem preimage (f : M ⟶ N) (b : Γ(N,U)) (v : Stalk.space M s)
    (e : Map.stalk f s v = Stalk.germ N s h b) :
    ∃ (V : S.left.Opens) (k : V ≤ U) (hv : s ∈ V) (a : Γ(M,V)),
      Map.app f V a = Stalk.cut N k b ∧ Stalk.germ M s hv a = v := by
  obtain ⟨W,j,hw,w,ew⟩ := representatives M s h (fun _ : Unit => v)
  have he : Stalk.germ N s hw (Map.app f W (w ())) = Stalk.germ N s hw (Stalk.cut N j b) := by
    rw [Stalk.germ_cut,← Map.germ,ew]
    exact e
  obtain ⟨V,k,hv,hk⟩ := equal_near s hw _ _ he
  exact ⟨V,k.trans j,hv,Stalk.cut M k (w ()),(Map.cut _ _ _).symm.trans (hk.trans (cut_cut _ _ _ _)),
    (Stalk.germ_cut M s k hv _).trans (ew ())⟩

end SharpPeriods.MixedStalks
