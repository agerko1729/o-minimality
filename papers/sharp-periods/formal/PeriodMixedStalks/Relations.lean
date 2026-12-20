module

public import PeriodMixedStalks.Neighborhood

@[expose] public section

/-!
# Realizing relations modulo the image of a bundle map
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles AlgebraicBundleFree.Stalks

variable {S : Schemes.Space} {M N : S.left.Modules} (f : M ⟶ N) (x : S.left)

abbrev image := (Map.stalk f x).range

theorem relation (O : Op S) (ho : x ∈ O.val) {m : ℕ} (v : Fin m → Stalk.space N x)
    (a : Fin m → Stalk.ring x) (e : ∑ i,a i • v i ∈ image f x) :
    ∃ (U : Op S) (_ : U ≤ O) (h : x ∈ U.val) (s : Fin m → Op.sections U N) (b : Fin m → Op.ring U)
      (y : Op.sections U M), (∀ i, Stalk.germ N x h (s i) = v i) ∧
      (∀ i, Stalk.scalar x h (b i) = a i) ∧ ∑ i,b i • s i = Map.app f U.val y := by
  obtain ⟨W,j,hw,w,ew⟩ := representatives N x ho v
  obtain ⟨V,k,hv,c,ec⟩ := Stalk.coefficients x hw a
  let t := fun i => Stalk.cut N k (w i)
  have et (i) : Stalk.germ N x hv (t i) = v i := (Stalk.germ_cut N x k hv _).trans (ew i)
  obtain ⟨z,hz⟩ := e
  have he : Map.stalk f x z = Stalk.germ N x hv (∑ i,c i • t i) := by
    simp only [map_sum,Stalk.germ_smul,et,ec]
    exact hz
  obtain ⟨A,l,hA,y,hy,_⟩ := preimage x hv f _ z he
  obtain ⟨U,hu,r⟩ := Op.neighborhood A x hA
  let m' := r.trans l
  refine ⟨U,(m'.trans k).trans j,hu,fun i => Stalk.cut N m' (t i),
    fun i => Stalk.cutRing m' (c i),Stalk.cut M r y,
    fun i => (Stalk.germ_cut N x m' hu _).trans (et i),
    fun i => (Stalk.scalar_cut x m' hu _).trans (ec i),?_⟩
  rw [← Map.cut,hy,cut_cut,map_sum]
  exact Finset.sum_congr rfl fun i _ => (cut_smul N m' (c i) (t i)).symm

end SharpPeriods.MixedStalks
