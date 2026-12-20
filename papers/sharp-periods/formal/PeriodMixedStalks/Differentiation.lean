module

public import PeriodMixedStalks.Relations
public import PeriodPerverseMorphisms

@[expose] public section

/-!
# Flat maps differentiate all stalk relations of their cokernels
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} (f : M ⟶ N) (x : S.left)

abbrev Cokernel := (Stalk.space N x : Type) ⧸ image f x

variable {F : Connection M} {G : Connection N} (h : RationalMorphism.Flat G F f)
  [Algebra ℂ (Stalk.ring x)] (O : Op S) (ho : x ∈ O.val) {n : ℕ}
  (d : Fin n → Derivation ℂ (Stalk.ring x) (Stalk.ring x))

include h ho in
theorem stable (hd : LocalFields x O d) (m : ℕ) (v : Fin m → Cokernel f x) :
    AlgebraicBundleFree.Stable d v := by
  intro a ha k
  let q := (image f x).mkQ
  choose w hw using fun i => (image f x).mkQ_surjective (v i)
  have he : ∑ i,a i • w i ∈ image f x := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (image f x).mkQ _ = 0
    simp only [map_sum,map_smul,hw]
    exact ha
  obtain ⟨U,hU,hu,s,b,y,es,eb,e⟩ := relation f x O ho w a he
  obtain ⟨δ,hδ⟩ := hd k U hU hu
  have ez (t : Op.sections U M) : q (Stalk.germ N x hu (Map.app f U.val t)) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨_,Map.germ f x hu t⟩
  have ef : (G.affine U).apply δ (Map.app f U.val y) = Map.app f U.val ((F.affine U).apply δ y) := h U δ y
  have et (i) : q (w i) = v i := hw i
  refine ⟨fun i => q (Stalk.germ N x hu ((G.affine U).apply δ (s i))),?_⟩
  have hh := congrArg (fun t => q (Stalk.germ N x hu ((G.affine U).apply δ t))) e
  simpa only [map_sum,ef,ez,(G.affine U).leibniz,map_add,Stalk.germ_smul,← hδ,es,eb,map_smul,et] using hh

end SharpPeriods.MixedStalks
