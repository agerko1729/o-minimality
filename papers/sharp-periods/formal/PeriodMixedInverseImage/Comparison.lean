module

public import PeriodMixedInverseImage.Integral
public import PeriodMixedInverseImage.Strict

@[expose] public section

/-!
# Specialization and the algebraic Hodge and weight subbundles on the divisor
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Graded-polarizable variation under arbitrary compatible smooth-base morphisms
-/

section i0main

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
open Hodge.Decomposition AlgebraicBundleInverse

def Preserves (k : Inverse f D.M ≅ E.M) (K : Bifiltered E.F depth) :=
  K.shift=B.shift ∧
    (∀i, Pulled D E k (B.W i) (K.W i)) ∧
    (∀p, Pulled D E k (B.G p) (K.G p)) ∧
    ∀i j,Pulled D E k (B.H i j) (K.H i j)

def Polarized (t : Graded D.identify B) {K : Bifiltered E.F depth}
    (h : Corresponds C D E B K) (u : Graded E.identify K) :=
  (∀x i, u.H x i = Pure.transferred (grade h x i) (t.H (Schemes.along f x) i)) ∧
  (Rational C → RationalHodge.RationalData (MixedComparison.data t) → RationalHodge.RationalData (MixedComparison.data u)) ∧
  (Integral C → ∀x a,RationalHodge.Scaled (MixedComparison.data t) (Schemes.along f x) a →
    RationalHodge.Scaled (MixedComparison.data u) x a)

theorem carries_polarization (t : Graded D.identify B) {K : Bifiltered E.F depth}
    (h : Corresponds C D E B K) : ∃! u,Polarized C D E B t h u := by
  refine ⟨graded h t,⟨fun x i => polarization h x i t,rational h t,fun r x => integral_value h x t r⟩,?_⟩
  intro w hw
  have e : w.H = (graded h t).H := funext₂ hw.1
  cases w
  generalize graded h t = v at e ⊢
  cases v
  cases e
  rfl

def Mixed (k : Inverse f D.M ≅ E.M) :=
  ∀ {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth),
    (∀ K,Preserves D E B k K ↔ Corresponds C D E B K) ∧
    ∀ t : Graded D.identify B,∃ K,∃ h : Corresponds C D E B K,
      Preserves D E B k K ∧ ∃! u,Polarized C D E B t h u

theorem mixed {k : Inverse f D.M ≅ E.M} (hk : Agrees f C D E k) (hp : Parallel f E.F D.F k)
    (hE : AlgebraicBundle.Rational E.F) (hD : RegularSingular D.F) : Mixed C D E k := by
  intro l depth B
  have eq (K : Bifiltered E.F depth) : Preserves D E B k K ↔ Corresponds C D E B K := by
    unfold Preserves
    simp only [strict_iff C D E hk hE hD]
    exact ⟨fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩,fun a => ⟨a.shift,a.W,a.G,a.H⟩⟩
  refine ⟨eq,fun t => ?_⟩
  let K := filtration C D E hk hE hD hp B t
  have b : Corresponds C D E B K := corresponds C D E hk hE hD hp B t
  exact ⟨K,b,(eq K).mpr b,carries_polarization C D E B t b⟩

end i0main

/-!
## Specialization and the algebraic Hodge and weight subbundles on the divisor
-/

section i0near

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
open Hodge.Decomposition AlgebraicBundleInverse
open SpecializationRelative SpecializationPiece TransverseSpecialization
variable (k : Inverse f D.M ≅ E.M) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
  {g : Op.ring V} (T : Divisor (ring f U V h) g) (A : KM (D.F.affine V) g)

def Filtrations (e : Op.sections U E.M → supported A) :=
  ∀ {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
      (K : Bifiltered E.F depth),Corresponds C D E B K →
    (∀i w,(e w).val∈SpecializationMonodromy.W B A 1 i ↔ w∈(K.W i).sections U) ∧
    (∀p w,(e w).val∈SpecializationMonodromy.H B A 1 p ↔ w∈(K.G (p+1)).sections U)

def Nearby :=
  letI := moduleAt (M := E.M) f U V h
  letI := SpecializationSheaf.finite D.M V
  Window (k := k) f U V h C D E T A ∧
    ∃! e : Op.sections U E.M ≃ₗ[Op.ring V] supported A,
      TransverseSpecialization.Horizontal (k := k) f U V h D E T A e ∧ Filtrations C D E U V A e

theorem nearby (hk : Agrees f C D E k) (hp : Parallel f E.F D.F k)
    (hE : AlgebraicBundle.Rational E.F) (hD : RegularSingular D.F) : Nearby C D E k U V h T A := by
  let _ := moduleAt (M := E.M) f U V h
  let _ := SpecializationSheaf.finite D.M V
  have a := window f U V h C D E hk T A hp
  obtain ⟨e,⟨he,b⟩,he'⟩ := a.2.2.2
  refine ⟨a,e,⟨he,?_⟩,fun v hv => he' v ⟨hv.1,fun B => Hodge f U V h C D E hk T A B v hv.1⟩⟩
  intro l depth B K r
  have eq (X : Part D.M) (Y : Part E.M) (j : Equal C D E X Y) :=
    (equal_iff C D E hk hE hD X Y).mp j U
  exact ⟨fun i w => ((b B).1 i w).trans (eq _ _ (r.W i) w).symm,
    fun p w => ((b B).2.1 p w).trans (eq _ _ (r.G (p+1)) w).symm⟩

def Comparison :=
  ∃! k : Inverse f D.M ≅ E.M,(Agrees f C D E k ∧ Parallel f E.F D.F k) ∧ Mixed C D E k ∧
    ∀ (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
      (g : Op.ring V) (T : Divisor (ring f U V h) g) (A : KM (D.F.affine V) g),
      Nearby C D E k U V h T A

theorem comparison (hD : RegularSingular D.F) (hE : RegularSingular E.F) : Comparison C D E := by
  have he := GeometricComparison.rational E GeometricDirect.gaussManin hE
  obtain ⟨k,hk,hu⟩ := AlgebraicBundleInverse.geometric f C D E he hD
  exact ⟨k,⟨hk,mixed C D E hk.1 hk.2 he hD,
    fun U V h _ T A => nearby C D E k U V h T A hk.1 hk.2 he hD⟩,fun _ hw => hu _ hw.1⟩

theorem global (a b : ℤ) : Comparison C (GeometricGlobal.image P a) (GeometricGlobal.image Q b) :=
  comparison _ _ _ (GeometricGlobal.regular P a) (GeometricGlobal.regular Q b)

end i0near

end
end SharpPeriods.MixedInverseImage
