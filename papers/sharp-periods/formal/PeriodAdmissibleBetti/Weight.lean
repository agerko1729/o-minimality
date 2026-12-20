module

public import PeriodAdmissibleBetti.Scalar

@[expose] public section

/-!
# Rational parallel weight filtrations on the relative cohomology sheaf
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)


abbrev Filtration (l : ℕ) := ∀ x,Fin (l+1) → Submodule ℂ (V P x)

variable {P s} {l : ℕ}

structure Weights (W : Filtration P l) (c : Fin l → ℤ) : Prop where
  first : ∀ x,W x 0=⊥
  last : ∀ x,W x (Fin.last l)=⊤
  increases : ∀ x,Monotone (W x)
  centers : Monotone c
  parallel : ∀ i,Hodge.Parallel P.germs (fun x v => v ∈ W x i)
  defined : ∀ x i,RationalHodge.Rational (RationalHodge.fractions (P.lattice.carrier x)) (W x i)

def rational (W : Filtration P l) (x : Schemes.Point S) (i : Fin (l+1)) : Submodule ℚ (Q P x) :=
  ((W x i).restrictScalars ℚ).comap (scalar P x)

variable {c : Fin l → ℤ}

theorem from_graded {depth : Fin l → ℕ} {z : MixedComparison.Data P depth}
    (w : RationalHodge.Weights z) (r : RationalHodge.RationalData z) (a : Monotone c) :
    Weights z.1.W c :=
  ⟨z.2.first,z.2.last,fun x => Fin.monotone_iff_le_succ.mpr (w.le x),a,w.parallel,r.rational⟩

namespace Weights

variable {W : Filtration P l} (h : Weights W c) {t : Schemes.Point S}
include h

theorem transport (γ : Path s t) (i : Fin (l+1)) (v : V P s) :
    forms P γ v ∈ W t i ↔ v ∈ W s i :=
  RationalHodge.transport P.space P.degree P.stable γ 1 γ.target (contracts_scheme S).joins
    (fun x => W x i) (h.parallel i) v

theorem transportQ (γ : Path s t) (i : Fin (l+1)) (v : Q P s) :
    moveQ P γ v ∈ rational W t i ↔ v ∈ rational W s i := by
  change scalar P t (moveQ P γ v) ∈ W t i ↔ scalar P s v ∈ W s i
  rw [Monodromy.move_value,h.transport]

theorem complex (γ : Path s s) : AdmissibleWeights.Chain (forms P γ).toLinearMap (W s) c :=
  ⟨h.first _,h.last _,h.increases _,h.centers,fun i v hv => (h.transport γ i v).mpr hv⟩

theorem stalk (γ : Path s s) : AdmissibleWeights.Chain (moveQ P γ).toLinearMap (rational W s) c := by
  refine ⟨?_,?_,?_,h.centers,fun i v hv => (h.transportQ γ i v).mpr hv⟩
  · apply bot_unique
    intro v hv
    change scalar P s v ∈ W s 0 at hv
    rw [h.first] at hv
    exact (Monodromy.injective P s) (hv.trans (map_zero (scalar P s)).symm)
  · apply top_unique
    intro v _
    change scalar P s v ∈ W s (Fin.last l)
    rw [h.last]
    exact Submodule.mem_top
  exact fun _ _ p _ hv => h.increases _ p hv

end Weights


end SharpPeriods.AdmissibleBetti
