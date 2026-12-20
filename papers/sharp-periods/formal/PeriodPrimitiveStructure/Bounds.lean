module

public import PeriodPrimitiveStructure.Shape

@[expose] public section

/-!
# Sharp bounds for primitive types and lengths of monodromy strings
-/

noncomputable section

namespace SharpPeriods.PrimitiveStructure

open Set Function AlgebraicGeometry GeometricPeriods DeligneGeometry
open MixedComparison (V)
open MixedFlags (betti)
open MixedSubobjects (ofMixed)
open RationalHodge (fractions)
open AdmissibleBetti (NC)
open scoped Schemes Classical ComplexOrder
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (s : Schemes.Point S) (i : Fin l)
variable {s} (γ : Path s s) (Z : Mixed (P.lattice.carrier s)) (j : ℕ)
local notation "A" => MixedFlags.System.W T (Fin.castSucc i) s
local notation "B" => PrimitiveBetti.upper T s i
local notation "L" => ofMixed Z
local notation "N" => NC P γ
local notation "u" => k (Fin.val i)
open PrimitiveBetti (layer primitive base types form Comparison Polarized)
open PrimitiveQuotient (Shape Realizes)
local notation "K" => primitive T i γ Z j
local notation "D₀" => base T i Z j
local notation "w₀" => u+(j:ℤ)
local notation "a₀" => MixedFlags.System.a T i
local notation "n₀" => MixedFlags.System.n T i


def Sharp := ∀ (p : ℤ) (x : V P s),x∈types T i γ Z j p → x∉D₀ → a₀+j≤p ∧ p≤a₀+n₀

variable (x : Comparison T i γ Z j) (y : Polarized T i γ Z j) (b : Bounds T i γ Z j)
include x y b

theorem sharp : Sharp T i γ Z j := by
  intro p v t e
  have f := shape T i γ Z j x y b
  have a' : RationalHodge.conjugate Z.full v∉D₀ := by
    intro w
    exact e ((RationalHodge.involution Z.full v) ▸ PrimitiveQuotient.stable Z f.base w)
  have g := (b _ _ (f.type_bar p t) a').2
  have u' := T.index i
  exact ⟨by omega,(b _ _ t e).2⟩

theorem vanishes (w : n₀<j) : K=D₀ := by
  refine le_antisymm ?_ y.decomposition.contains
  rw [← (show (⨆ p,types T i γ Z j p)=K from y.decomposition.types)]
  refine iSup_le fun p v d' => ?_
  by_contra t
  obtain ⟨o,q⟩ := sharp T i γ Z j x y b _ _ d' t
  omega


end SharpPeriods.PrimitiveStructure
