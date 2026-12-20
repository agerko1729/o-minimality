module

public import PeriodMixedStalks.Maps

@[expose] public section

/-!
# Strictness at a complex stalk from strictness on its Betti fiber
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles GeometricPeriods

variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} (D : Image P) (E : Image Q)
  (f : D.M ⟶ E.M) (X Y : Part D.M) (A B : Part E.M) (x : Schemes.Point S)
  (r : MixedComparison.V P x →ₗ[ℂ] MixedComparison.V Q x)

theorem read_modulo {u : germs D.M x} (h : Modulo (atPoint D x X) u) : read D x u ∈ fiber D x X := by
  obtain ⟨v,hv,e⟩ := h
  rw [(read_equal D x _ _).mpr e]
  exact read_step D x X hv

/-- Freeness of the cokernel uses the connection. Splitting of the
subbundles and strictness on the fiber then suffice for local lifting. -/
theorem lift_strict (hf : RationalMorphism.Flat E.F D.F f) (ha : Into f X A) (hb : Into f Y B)
    (he : ∀ u, read E x (Map.stalk f (Schemes.origin x) u) = r (read D x u))
    (hl : Lifts D x X Y)
    (hr : (fiber D x X ⊓ fiber D x Y).map r = fiber E x A ⊓ fiber E x B ⊓ r.range) :
    SplitAt f X Y A B x := by
  apply three _ _ _ _ (split_step A _) (split_step B _) (split_image f x hf) (included f X Y A B _ ha hb)
  intro v hA hB hI
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := hI
  have hm : read E x v ∈ (fiber D x X ⊓ fiber D x Y).map r := by
    rw [hr]
    exact ⟨⟨read_modulo E A x hA,read_modulo E B x hB⟩,
      read D x c,(he c).symm.trans ((read_equal E x _ _).mpr hc).symm⟩
  obtain ⟨b,hb',eb⟩ := hm
  obtain ⟨a,hx,ea⟩ := hl b hb'
  exact ⟨_,⟨a,hx,rfl⟩,(read_equal E x _ _).mp (by rw [he,ea,eb])⟩

end SharpPeriods.MixedStalks
