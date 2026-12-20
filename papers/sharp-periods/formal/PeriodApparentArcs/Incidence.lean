module

public import PeriodAffineArithmetic.Valuation
public import PeriodAlgebraicBundle.Loci
public import PeriodApparentArcs.Lift

@[expose] public section

/-!
# Selecting the unique lifted arc by a semialgebraic test
-/

namespace SharpPeriods.ApparentArcs

open Set Function Filter ApparentDivisor ApparentMeromorphic RationalEtale

set_option autoImplicit false

noncomputable section

/-!
## Polynomial incidence of a transverse arc on a principal open
-/

section xChart

open scoped Classical Topology AffineRings
variable {A : Type} [CommRing A] [Algebra ℂ A]
  {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  (q : A) [IsLocalization.Away q B]

open SharpLN.LN Stokes.Description Boxes AffineRings Volumes CurveComparison
open AlgebraicBundle (Test)
open scoped AlgebraicGeometry Schemes

theorem small {k j : ℕ} {f : RealSpace k → RealSpace j} (hf : Tuple f) (c : RealSpace j) {a : ℝ} (ha : 0 < a) :
    Described (fun x => f x ∈ Metric.ball c a) := by
  simp only [Metric.mem_ball,dist_pi_lt_iff ha,Real.dist_eq,abs_lt]
  refine Described.all fun i => ?_
  have hi := (hf i).sub (Stokes.Description.Poly.const (c i))
  exact ((hi.le (.const _)).neg.both ((Stokes.Description.Poly.const _).le hi).neg).of_iff
    (fun _ => and_congr not_le not_le)

theorem disc_test {k : ℕ} {f : RealSpace k → ℂ} (hf : CPoly f) {s : ℝ} (hs : 0 < s) :
    Described (fun x => f x ∈ disc s) := by
  simpa only [disc,mem_inter_iff,mem_ball_zero_iff,mem_compl_iff,mem_singleton_iff] using
    (Bundle.less_norm (f := f) ⟨hf.real,hf.imag⟩ hs).both (hf.eqv (CPoly.const 0)).neg

theorem function_value (b : B) (y : Schemes.Point (FreeConnection.space B)) :
    AlgebraicBundle.value (FreeConnection.fromRing (FreeConnection.full B) b) y = FreeConnection.read y b := by
  have hy := FreeConnection.at_full y
  rw [AlgebraicBundle.value,dite_eq_left (show Schemes.origin y ∈ (FreeConnection.full B).val from hy),
    AlgebraicBundle.Stalk.char_germ y (FreeConnection.full B) hy,FreeConnection.evaluate _ hy]

variable (E : AffineRings.Affine A) (t : Fin n → A) (x : Pt A) (v : Fin n → ℂ) {s a : ℝ}

def cut (s a : ℝ) : Set (RealSpace (2+E.dim)) :=
  {b | number (initial b) ∈ disc s ∧ suffix b ∈ Metric.ball (E.store x) a ∧
    ∀ i, E.value (t i) (suffix b) = x (t i) + number (initial b) * v i}

theorem test (hs : 0 < s) (ha : 0 < a) : Described (· ∈ cut E t x v s a) := by
  have hc := RationalSections.cnumber.copy (Copy.left 2 E.dim)
  have he := Copy.right 2 E.dim
  exact (disc_test hc hs).both ((small (Tuple.copy he) _ ha).both (Described.all fun i =>
    ((E.polynomial (t i)).copy he).eqv ((CPoly.const (x (t i))).add (hc.mul (CPoly.const (v i))))))

def region (hs : 0 < s) (ha : 0 < a) : Test (FreeConnection.space B) 2 where
  O := ⊤
  compact := (FreeConnection.full B).property.isCompact
  j := E.number
  u i := FreeConnection.fromRing (FreeConnection.full B) (algebraMap A B (E.gen i))
  cut := cut E t x v s a
  semi := test E t x v hs ha

theorem allowed (hs : 0 < s) (ha : 0 < a) (b : RealSpace 2) (y : Schemes.Point (FreeConnection.space B)) :
    (region E t x v hs ha).allowed b y ↔ number b ∈ disc s ∧
      E.store (down (FreeConnection.read y)) ∈ Metric.ball (E.store x) a ∧
      coords t (down (FreeConnection.read y)) = coords t x + number b • v := by
  let T := region (B := B) E t x v hs ha
  have he : T.slot y = down (FreeConnection.read y) ∘ E.gen := funext fun i => function_value _ y
  change _ ∧ Bundle.related T.cut b (T.slot y) ↔ _
  rw [he]
  change True ∧ Fin.append b (E.store (down (FreeConnection.read y))) ∈ cut E t x v s a ↔ _
  simp only [true_and,cut,mem_ofPred_eq,initial_append,suffix_append,Affine.value_store,funext_iff]
  rfl

end xChart

/-!
## Selecting the unique lifted arc by a semialgebraic test
-/

section xSelect

open scoped Classical Topology AffineRings
variable {A : Type} [CommRing A] [Algebra ℂ A]
  {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  (q : A) [IsLocalization.Away q B]

open SharpLN.LN CurveComparison
open scoped AlgebraicGeometry Schemes
variable {x : Pt A} (u : RationalSections.Local t x) (v : Fin n → ℂ) [Algebra.FiniteType ℂ A]

include q in
theorem select (y : ℂ → Pt B) (hy : down ∘ y =ᶠ[𝓝[≠] (0 : ℂ)] line u v)
    {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z) :
    ∃ (s : ℝ) (T : AlgebraicBundle.Test (FreeConnection.space B) 2),
      0 < s ∧ (∀ z ∈ disc s, P z) ∧ T.O = ⊤ ∧
      ∀ b w, T.allowed b w ↔ number b ∈ disc s ∧ w = Schemes.specMap (y (number b)) := by
  let E := AffineRings.affine A
  have hi : Topology.IsInducing E.store := (AlgebraicBundleSheet.frame E).embedding.isInducing
  have hu := u.left
  rw [hi.nhds_eq_comap] at hu
  obtain ⟨a,ha,hl⟩ := ((Metric.nhds_basis_ball (x := E.store x)).comap E.store).eventually_iff.mp hu
  have hv : ∀ᶠ z in 𝓝 (0 : ℂ), E.store (line u v z) ∈ Metric.ball (E.store x) a :=
    (E.continuous_store.continuousAt.tendsto.comp (limit u v)).eventually (Metric.ball_mem_nhds _ ha)
  obtain ⟨s,hs,ht⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).eventually_iff.mp
    (hp.and (hy.and ((hv.and (projects u v)).filter_mono nhdsWithin_le_nhds)))
  refine ⟨s,region E t x v hs ha,hs,fun z hz => (ht hz).1,rfl,?_⟩
  intro b w
  rw [allowed]
  constructor
  · rintro ⟨hz,ha',he⟩
    refine ⟨hz,?_⟩
    have hc : down (FreeConnection.read w) = line u v (number b) := (hl ha').symm.trans (congrArg u.g he)
    have he' := down_injective q (hc.trans (ht hz).2.1.symm)
    rw [← he']
    exact (Schemes.spec_recover w).symm
  · rintro ⟨hz,rfl⟩
    refine ⟨hz,?_⟩
    rw [FreeConnection.read,AffineArithmetic.map_spec,show down (y (number b)) = _ from (ht hz).2.1]
    exact (ht hz).2.2

end xSelect

end
end SharpPeriods.ApparentArcs
