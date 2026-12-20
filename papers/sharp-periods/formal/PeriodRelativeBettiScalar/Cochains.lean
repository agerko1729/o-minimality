module

public import PeriodRelativeBettiScalar.Adjunction
public import PeriodRelativeBettiScalar.Rational

@[expose] public section

/-!
# Rational cochains split naturally off the complex cochains over the rationals
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory Module Cycles.Transport

variable (K : Type) [Field K] [CharZero K] (P : TopPair.{0}) (k : ℕ)

abbrev chain (R : Type) [CommRing R] (P : TopPair.{0}) := (chainFunctor R).obj P
abbrev co (R : Type) [CommRing R] (P : TopPair.{0}) (k : ℕ) := Dual R ((chain R P).X k)

def degree : (extend K).obj ((chain ℤ P).X k) ≅ (chain K P).X k :=
  (HomologicalComplex.eval _ (.down ℕ) k).mapIso (relative K (singularPair P))

abbrev onChains := Extension.insert (degree K P k)

theorem inc_d (j : ℕ) (x : (chain ℤ P).X k) :
    onChains K P j ((chain ℤ P).d k j x) = (chain K P).d k j (onChains K P k x) :=
  Extension.natural _ _ _ _ ((relative K (singularPair P)).hom.comm k j).symm x

theorem inc_map {Q : TopPair.{0}} (f : P ⟶ Q) (x : (chain ℤ P).X k) :
    onChains K Q k (((chainFunctor ℤ).map f).f k x) = ((chainFunctor K).map f).f k (onChains K P k x) :=
  Extension.natural (degree K P k) (degree K Q k) (((chainFunctor ℤ).map f).f k) (((chainFunctor K).map f).f k)
    (HomologicalComplex.congr_hom (natural K (singularPairs.map f)) k) x

variable {K} {L : Type} [Field L] [CharZero L] (r : K →+ L)

def onCo : co K P k →+ co L P k := Extension.map (degree K P k) (degree L P k) r

theorem onCo_eval (a : co K P k) (x : (chain ℤ P).X k) :
    onCo P k r a (onChains L P k x) = r (a (onChains K P k x)) := Extension.value _ _ _ _ _

theorem onCo_left (s : L →+ K) (hs : Function.LeftInverse s r) :
    Function.LeftInverse (onCo P k s) (onCo P k r) := Extension.left _ _ _ _ hs

theorem onCo_d (j : ℕ) (a : co K P k) :
    onCo P j r ((cochains K P).d k j a) = (cochains L P).d k j (onCo P k r a) := by
  refine Extension.ext (degree L P j) fun x => ?_
  change onCo P j r (a.comp ((chain K P).d j k).hom) (onChains L P j x) =
    onCo P k r a ((chain L P).d j k (onChains L P j x))
  rw [onCo_eval,LinearMap.comp_apply,← inc_d,← inc_d,onCo_eval]

theorem onCo_map {Q : TopPair.{0}} (f : P ⟶ Q) (a : co K Q k) :
    onCo P k r (((cochainFunctor K).map f.op).f k a) =
      ((cochainFunctor L).map f.op).f k (onCo Q k r a) := by
  refine Extension.ext (degree L P k) fun x => ?_
  change onCo P k r (a.comp (((chainFunctor K).map f).f k).hom) (onChains L P k x) =
    onCo Q k r a (((chainFunctor L).map f).f k (onChains L P k x))
  rw [onCo_eval,LinearMap.comp_apply,← inc_map,← inc_map,onCo_eval]

end SharpPeriods.RelativeBetti.Scalar
