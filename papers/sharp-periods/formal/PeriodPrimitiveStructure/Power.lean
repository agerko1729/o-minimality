module

public import PeriodPrimitiveStructure.Monodromy

@[expose] public section

/-!
# The Hodge range bounds every unipotent power on the original Betti stalk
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


section
variable {J E : Type} [Field J] [CharZero J] [AddCommGroup E] [Module J E]
  (R : Module.End J E) {F : Fin (l+1) → Submodule J E}
  {v : Fin l → ℤ} {M : ℤ → Submodule J E} {n e : ℕ}

def Index (d' : ℕ) := ∀ t:ℕ,IsNilpotent (R^t-1) → (R^t-1)^d'=0

theorem powers (q : AdmissibleOperator.Result R F v n e)
    (r : RelativeMonodromy.Relative (AdmissibleOperator.monodromy n e R) F v M)
    {a b : ℤ} (low : M (2*a-1)=⊥) (high : M (2*b)=⊤) : Index R ((b-a).toNat+1) := by
  intro t ⟨m,hm⟩
  by_cases h' : t=0
  · simp [h']
  have d' := q.ramification 1 m t one_ne_zero h'
  rw [pow_one] at d'
  have w := (AdmissibleOperator.monodromy_iff h' hm).mp ((d' hm M).mpr r)
  apply LinearMap.ext
  intro x
  have y : x∈M (2*b) := high.symm ▸ Submodule.mem_top
  have z := KashiwaraGlue.move_power w.move ((b-a).toNat+1) y
  exact (le_of_eq low) (w.monotone (by omega) z)
end

open AdmissibleBetti (TQ TC NQ)
structure Whole (a b : ℤ) : Prop where
  low : Z.W (2*a-1)=⊥
  high : Z.W (2*b)=⊤
  log : N^((b-a).toNat+1)=0
  rational : Index (TQ P γ) ((b-a).toNat+1)
  complex : Index (TC P γ) ((b-a).toNat+1)

include h in
theorem whole (p : SaitoNearby.Stalk γ (BoundaryMixed.weights T) (KashiwaraDisc.centers k) Z)
    (r : RelativeMonodromy.Relative N (BoundaryMixed.weights T s) (KashiwaraDisc.centers k) Z.W)
    (t : RelativeBetti.Monodromy.Conclusion P γ) (u' : ∀ i',Grade T i' γ Z)
    (a b : ℤ) (m : Amplitude T a b) : Whole γ Z a b := by
  obtain ⟨x,y,z⟩ := global T D h γ Z p u' a b m
  have v := AdmissibleBetti.result (BoundaryMixed.admissibleWeights T h) t
  have j' := (v.rational _).mpr ⟨((v.solution _).mp r).1,rfl⟩
  refine ⟨x,y,z,powers _ v.q j' ?_ ?_,powers _ v.complex r x y⟩
  · apply bot_unique
    intro w hw
    have b' := (v.contracts _ w).mpr hw
    rw [←p.comparison,x] at b'
    exact RelativeBetti.Monodromy.injective P s
      (b'.trans (map_zero (RelativeBetti.Monodromy.scalar P s)).symm)
  apply top_unique
  intro w _
  rw [←v.contracts,←p.comparison,y]
  exact Submodule.mem_top


end SharpPeriods.PrimitiveStructure
