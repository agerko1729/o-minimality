module

public import PeriodMarkedScheme.C2

@[expose] public section

/-!
# The moving affine scheme pair and its rational monodromy filtration
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


variable [Smooth (affine B).hom]
open RelativeBetti.Monodromy (forms)
open MarkedWeights (centers)
open AdmissibleBetti (NC NQ TC Q rational C2)
open RelativeMonodromy (Relative)
open AdmissibleGraded (level)

structure Result : Prop where
  weight : AdmissibleBetti.Weights (W M) centers
  transport : ∀ {x y : Pt B} (γ : Path x y) v,
    forms (pair M) γ (read M x v)=read M y ((model M).move γ v)
  lattice : ∀ x v,read M x v∈(pair M).lattice.carrier x ↔ v∈RelativeBetti.lattice ((model M).space.pair x) 1
  logs : ∀ {x : Pt B} (γ : Path x x),
    (TC (pair M) γ-1)^2=0 ∧ NC (pair M) γ=TC (pair M) γ-1 ∧
    ∀ v,NC (pair M) γ (read M x v)=read M x (MarkedWeights.N (model M) γ v)
  complex : ∀ {x : Pt B} (γ : Path x x) L,Relative (NC (pair M) γ) (W M x) centers L ↔ L=level (W M x) centers
  rational : ∀ {x : Pt B} (γ : Path x x) L,
    Relative (NQ (pair M) γ) (rational (W M) x) centers L ↔ L=level (rational (W M) x) centers
  condition : ∀ {x : Pt B} (γ : Path x x),C2 γ (W M) centers

theorem result : Result M where
  weight := weights M
  transport := natural M
  lattice := integral M
  logs γ := ⟨square M γ,log M γ,fun v => by rw [log,difference]⟩
  complex γ := formula ((weights M).complex γ) (lowers M γ)
  rational := relative M
  condition := admissible M

structure Claims : Prop where
  model : ∀ {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m),
    IsClosedImmersion (inclusion M).left ∧ (actual M).Trivializes ∧
    Nonempty (BettiModel.Model (actual M) (model M).space)
  pair : ∀ {B : Type} [CommRing B] [Algebra ℂ B] [Smooth (affine B).hom]
    {n m : ℕ} {P : Poles B n} (M : Marks P m), Result M

theorem verified : Claims where
  model M := ⟨closed M,products M,⟨comparison M⟩⟩
  pair M := result M


end SharpPeriods.MarkedScheme
