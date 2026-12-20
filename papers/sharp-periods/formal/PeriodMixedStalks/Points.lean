module

public import PeriodMixedStalks.Spread
public import PeriodMixedStalks.Strict

@[expose] public section

/-!
# Strictness at every Zariski stalk and local lifting over arbitrary opens
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles GeometricPeriods
variable {S : Schemes.Space} {M N : S.left.Modules} (f : M ⟶ N) (X Y : Part M) (A B : Part N)
  (s : S.left)

variable [Smooth S.hom] (ha : Into f X A) (hb : Into f Y B)
  (h : ∀ x : Schemes.Point S, StrictAt f X Y A B (Schemes.origin x))

include h in
theorem local_lift {U : S.left.Opens} (hs : s ∈ U) (v : Γ(N,U))
    (hv : v ∈ piece A U ⊓ piece B U ⊓ (Map.app f U).range) : Near f X Y s v := by
  obtain ⟨x,hx,hc⟩ := specializes s hs
  have he : Stalk.germ N _ hx v ∈ partImage f X Y (Schemes.origin x) := by
    rw [h x]
    exact ⟨⟨germ_range _ _ _ hv.1.1,germ_range _ _ _ hv.1.2⟩,germ_range _ _ _ hv.2⟩
  obtain ⟨V,k,hy,e⟩ := (near_iff f X Y _ hx v).mpr he
  exact ⟨V,k,hc.mem_open V.isOpen hy,e⟩

include h ha hb in
theorem strict_all : StrictAt f X Y A B s := by
  apply le_antisymm (included _ _ _ _ _ _ ha hb)
  rintro _ ⟨hw,u,rfl⟩
  obtain ⟨U,hu,a,rfl⟩ := M.presheaf.exists_germ_eq u
  let v := Map.app f U a
  have e : Map.stalk f s (Stalk.germ M s hu a) = Stalk.germ N s hu v := Map.germ f s hu a
  obtain ⟨W,k,hk,he⟩ := both A B s hu v (e ▸ hw)
  have hd := local_lift f X Y A B s h hk (Stalk.cut N k v)
    ⟨he,cut_range f k (show v ∈ (Map.app f U).range from ⟨a,rfl⟩)⟩
  have ht := (near_iff f X Y s hk _).mp hd
  rw [Stalk.germ_cut,← e] at ht
  exact ht

structure Strict : Prop where
  stalks : ∀ s, StrictAt f X Y A B s
  split : ∀ x : Schemes.Point S, Decomposed (partImage f X Y (Schemes.origin x))
  localSections : ∀ {U : S.left.Opens} (v : Γ(N,U)) (s : S.left) (hs : s ∈ U),
    Near f X Y s v ↔ Stalk.germ N s hs v ∈ step s A ⊓ step s B ⊓ image f s

include ha hb in
theorem strict (hf : ∀ x, SplitAt f X Y A B x) : Strict f X Y A B := by
  have t (s) := strict_all f X Y A B s ha hb fun x => (hf x).1
  exact ⟨t,fun x => (hf x).2,fun v s hs => (near_iff f X Y s hs v).trans (by rw [t s])⟩

end SharpPeriods.MixedStalks
