module

public import PeriodAffineArithmetic.Restriction
public import PeriodApparentArcs.Incidence
public import PeriodRationalMorphism.Inverse

@[expose] public section

/-!
# A semialgebraic curve with a prescribed velocity through a smooth point
-/

namespace SharpPeriods.ApparentArcs

open Set Function Filter ApparentDivisor ApparentMeromorphic RationalEtale

set_option autoImplicit false

noncomputable section

/-!
## Analytic inverse germs of arbitrary exact coordinate systems
-/

section xOpen

open scoped Classical Topology AffineRings
variable {A : Type} [CommRing A] [Algebra ℂ A]
  {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)

open AlgebraicGeometry AlgebraicBundle FreeConnection
open scoped AlgebraicGeometry Schemes AffineArithmetic

theorem etale (U : Op (space A)) : (fromRing U).toRingHom.Etale := by
  have he := congrArg CategoryTheory.Over.Hom.left (Schemes.spec_recover (inclusion U))
  change Spec.map (CommRingCat.ofHom (fromRing U).toRingHom) = U.prop.fromSpec at he
  apply (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)
    (φ := CommRingCat.ofHom (fromRing U).toRingHom)).mp
  rw [he]
  have hU : IsAffineOpen U.val := U.property
  exact inferInstanceAs (AlgebraicGeometry.Etale hU.fromSpec)

include h in
theorem local_inverse [Algebra.Smooth ℂ A] (x : Pt A) : Nonempty (RationalSections.Local t x) := by
  let p := Schemes.specMap x
  obtain ⟨U,hU,_,hS⟩ := Op.standard (X := space A) ⊤ (Schemes.origin p) trivial
  have hx : p ∈ Op.locus U := hU
  have := Frame.nontrivial hU
  let B := Op.ring U
  let f := fromRing U
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have : Algebra.Etale A B := RingHom.etale_algebraMap.mp (etale U)
  have hc : Variation.Coordinates (f ∘ t) (Variation.Localization.prolong A B ∘ d) := Fields.transported h
  let C : Chart (sheaf A 1) := ⟨U,(frame A 1).restrict le_top,n,_,_,hc,(Variation.SmoothBase.smooth_equations hc).some⟩
  let b := Op.char U hx
  let u : RationalSections.Local (f ∘ t) b := (RationalMorphism.inverse C b).some
  have he : b.comp f = x := (chars U hx).trans (AffineArithmetic.map_spec x)
  have hz : coords (f ∘ t) b = coords t x := congrArg (coords t) he
  let g := fun z => (u.g z).comp f
  refine ⟨⟨g,?_,?_,?_,?_⟩⟩
  · rw [← hz,show g _ = _ from congrArg (fun y : Pt B => y.comp f) u.center,he]
  · intro a
    rw [← hz]
    exact u.analytic (f a)
  · rw [← hz]
    exact u.right
  have hh : ∀ᶠ y in 𝓝 p, g (coords t (FreeConnection.read y)) = FreeConnection.read y := by
    rw [← Op.point_char U hx,← (Op.embedding U).map_nhds_eq,eventually_map]
    filter_upwards [u.left] with y hy
    have he' : FreeConnection.read (Op.point U y) = y.comp f := by rw [← chars U (Op.mem U y),Op.char_point]
    rw [he']
    exact congrArg (fun a : Pt B => a.comp f) hy
  filter_upwards [Schemes.continuous_spec.continuousAt.eventually hh] with y hy
  simpa only [FreeConnection.read,AffineArithmetic.map_spec] using hy

end xOpen

/-!
## A semialgebraic curve with a prescribed velocity through a smooth point
-/

section xTheorem

open scoped Classical Topology AffineRings
variable {A : Type} [CommRing A] [Algebra ℂ A]
  {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  (q : A) [IsLocalization.Away q B]

open scoped AlgebraicGeometry Schemes
open CurveComparison
variable [Algebra.FormallyEtale A B] (x : Pt A) (D : Derivation ℂ A A) (O : Set (Pt A))

structure Curve extends Arc x D where
  s : ℝ
  pos : 0 < s
  y : ℂ → Pt B
  projects : ∀ z ∈ disc s, down (y z) = point z
  inside : ∀ z ∈ disc s, point z ∈ O
  hol : ∀ z ∈ disc s, Analytic y z
  moves : ∀ z ∈ disc s, Moves y z (ApparentLattice.prolong A B D)
  T : AlgebraicBundle.Test (FreeConnection.space B) 2
  all : T.O = ⊤
  selects : ∀ b w, T.allowed b w ↔ number b ∈ disc s ∧ w = Schemes.specMap (y (number b))

include h in
theorem curves [Algebra.Smooth ℂ A] (hO : O ∈ 𝓝 x) (v : Fin n → ℂ) {p : A} {l : ℕ}
    (hq : q ∣ p^l) (hd : x (direction d v p) ≠ 0) : Nonempty (Curve (B := B) x (direction d v) O) := by
  let u := (local_inverse h x).some
  obtain ⟨y,hy⟩ := exists_lift (B := B) q (avoids h u v hq hd)
  have hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), down (y z) = line u v z ∧ line u v z ∈ O ∧
      Analytic y z ∧ Moves y z (ApparentLattice.prolong A B (direction d v)) := by
    filter_upwards [hy,locally hy,((limit u v).eventually hO).filter_mono nhdsWithin_le_nhds,
      (analytic_nhds _ _ (analytic u v)).filter_mono nhdsWithin_le_nhds,
      (moving h u v).filter_mono nhdsWithin_le_nhds] with z hz he hm ha hb
    exact ⟨hz,hm,lift_analytic q he ha,lift_moves h q he ha hb⟩
  obtain ⟨s,T,hs,ht,hc,he⟩ := select q u v y hy hp
  exact ⟨⟨arc h u v,s,hs,y,fun z hz => (ht z hz).1,fun z hz => (ht z hz).2.1,
    fun z hz => (ht z hz).2.2.1,fun z hz => (ht z hz).2.2.2,T,hc,he⟩⟩

def Claims : Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
    (q : A) [IsLocalization.Away q B] (n : ℕ) (t : Fin n → A) (d : Fin n → Derivation ℂ A A),
    Variation.Coordinates t d → ∀ (x : Pt A) (O : Set (Pt A)), O ∈ 𝓝 x →
    ∀ (v : Fin n → ℂ) (p : A) (l : ℕ), q ∣ p^l → x (direction d v p) ≠ 0 →
    Nonempty (Curve (B := B) x (direction d v) O)

theorem verified : Claims := by
  intro A B _ _ _ _ _ _ _ _ q _ n t d h x O hO v p l hq hd
  exact curves h q x O hO v hq hd

end xTheorem

end
end SharpPeriods.ApparentArcs
