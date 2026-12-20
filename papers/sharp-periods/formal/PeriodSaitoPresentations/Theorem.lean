module

public import PeriodSaitoPresentations.Exact
public import PeriodSaitoPresentations.Detect

@[expose] public section

/-!
# Constructing both filtrations and admissibility from presentations of actual pairs
-/

noncomputable section

namespace SharpPeriods.SaitoPresentations

open Set Function AlgebraicGeometry GeometricPeriods DeligneGeometry
open MixedSubobjects (ofMixed)
open DeligneStrata (Structure Variation)
open DeligneSystems (Realized Admissible Identifies index)
open DeligneSubquotient (Has Both)
open DeligneDescentFlags (Maps)
open BoundaryProjection (Map)
open DeligneInjection (Into)
open SaitoExact (RationalMap pull push)
open scoped Schemes Classical
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S}
  {M : Structure P} {N : Structure Q} {B : Structure R} {d l t m : ℕ}


structure Claims : Prop where
  embedding : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {N : Structure Q} (f : Map P Q),
    Into f → ((∃M,Embedded f M N) ↔ Rational f ∧ Image f N)
  generation : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {M : Structure P} (f : Map P Q),
    f.Onto → ((∃N,Generated f M N) ↔ Rational f ∧ Relations f M)
  kernel : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {N : Structure Q} {B : Structure R}
    (f : Map P Q) (g : Map Q R),Into f → Rational f → Exact f g → Maps g N B → ∃M,Embedded f M N
  cokernel : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {M : Structure P} {N : Structure Q}
    (f : Map P Q) (g : Map Q R),g.Onto → Rational g → Exact f g → Maps f M N → ∃B,Generated g N B
  image : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {M : Structure P} {B : Structure R}
    (f : Map P Q) (g : Map Q R),f.Onto → Into g → Rational f → Rational g → Through f g M B →
      ∃! N,Generated f M N ∧ Embedded g N B
  into : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d l t m : ℕ} (M : Structure P) (N : Structure Q),
    Realized M d l → Admissible N t m → Tests M N true → Admissible M d l
  onto : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d l t m : ℕ} (M : Structure P) (N : Structure Q),
    Admissible M d l → Realized N t m → Tests M N false → Admissible N t m

theorem verified : Claims := ⟨@embedding,@generation,@kernel,@cokernel,@image,@into,@onto⟩


end SharpPeriods.SaitoPresentations
