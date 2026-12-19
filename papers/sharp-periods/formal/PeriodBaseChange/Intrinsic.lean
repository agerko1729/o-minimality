module

public import PeriodBaseChange.Dual
public import PeriodBaseChange.Choices

@[expose] public section

/-!
# The intrinsic algebraic pairing after change of base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open scoped AffineRings
open AlgebraicPairs AffineRings Cech Cycles.Transport CategoryTheory

theorem pairing_value_eq {a k : ℕ} {X : Type} [TopologicalSpace X] {D : Bundle (SharpLN.LN.RealSpace a) X}
    {v w : ∀ t, (singular k).obj (D.fiber t) →ₗ[ℂ] ℂ}
    (h : Cycles.Pairing.mk D k v = Cycles.Pairing.mk D k w) {t} (x : (singular k).obj (D.fiber t)) :
    v t x = w t x := by
  have he : v = w := by simpa only [Cycles.Pairing.mk.injEq,heq_iff_eq,true_and] using h
  rw [he]

namespace Arrow

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering m K} {B : Covering m L}
  [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ L (B.ring i)]
  (f : Arrow u A B)
  [Nontrivial K] [Nontrivial L] {k : ℕ} {E : Layout A.cochains} {F : Layout B.cochains}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {D : Bundle E.base.Ambient X} {U : Set E.base.Ambient} {T : Family D U m}
  {G : Bundle F.base.Ambient Y} {V : Set F.base.Ambient} {S : Family G V m}
  (P : A.Atlas E T) (Q : B.Atlas F S) (s : Point L)
  (hu : E.base.store (s.comp u) ∈ U) (hv : F.base.store s ∈ V)
  (g : G.fiber (F.base.store s) ⟶ D.fiber (E.base.store (s.comp u)))

  [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L]
  (R : Embeddings.Generators A) (W : Embeddings.Generators B)

/-- The equality of pairings on ordinary Betti classes is
independent of the polynomial embeddings on both sides. -/
theorem action_pairs (h : (Q.realize.fiber hv).Commutes (P.realize.fiber hu) (f.mapFiber E F s) g)
    (z : R.H k) (v : (singular k).obj (G.fiber (F.base.store s))) :
    ((R.atlas P).pairing z).value _ ((singular k).map g v) =
      ((W.atlas Q).pairing (f.action R W k z)).value _ v := by
  have he := f.square_induced R W k z
  have ha := pairing_value_eq (R.restriction P z) ((singular k).map g v)
  have hb := pairing_value_eq (W.restriction Q (f.action R W k z)) v
  refine ha.symm.trans ((f.pairs P Q s hu hv g h (R.π.induced k z) v).trans (Eq.trans ?_ hb))
  exact congrArg (fun c : B.cochains.Cohomology k => (Q.pairing c).value (F.base.store s) v) he.symm

end Arrow
end SharpPeriods.RelativeBase
