module

public import PeriodPrimitiveQuotient.Theorem
public import PeriodPrimitiveDisc.Theorem

@[expose] public section

/-!
# The rational primitive quotient as an actual Hodge structure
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


def Bounds := ∀ (p : ℤ) (x : V P s),x∈types T i γ Z j p → x∉D₀ → a₀≤p ∧ p≤a₀+n₀
def Witness := Realizes Z K D₀ w₀ a₀ (n₀+j) (form T i γ j)

theorem defined {Y : Submodule ℚ (AdmissibleBetti.Q P s)} {X : Submodule ℂ (V P s)}
    (v : SaitoNearby.Matches (RelativeBetti.Monodromy.scalar P s).toAddMonoidHom Y X) :
    RationalHodge.Rational (P.lattice.carrier s) X := by
  rw [RationalHodge.rational_iff,← AdmissibleBetti.fractions,v.1]
  exact DeligneTate.generated (image_subset_range _ _)

variable (x : Comparison T i γ Z j) (y : Polarized T i γ Z j) (b : Bounds T i γ Z j)
include x y b
theorem shape : Shape Z K D₀ w₀ a₀ (n₀+j) := by
  refine ⟨y.decomposition.contains,defined x.1,defined x.2,?_,y.decomposition.sub,y.decomposition.base,
    inf_le_left.trans inf_le_right,fun _ v => ⟨v.1.1,Submodule.mem_sup_right v.2⟩,fun p v hv e => ?_⟩
  · have := T.index i
    omega
  obtain ⟨m,r⟩ := b p v hv e
  exact ⟨m,by omega⟩

theorem canonical : ∃! S',Witness T i γ Z j S' := by
  obtain ⟨f,t⟩ := y.sesqui
  let l' := Submodule.inclusion (show K≤B from inf_le_left.trans inf_le_left)
  let q := l'.dualMap.comp (f.comp l')
  have e (v z : K) : q v z=form T i γ j v.val z.val := t (l' v) (l' z)
  have m : PrimitiveQuotient.Input Z K D₀ w₀ a₀ (n₀+j) q := by
    refine ⟨shape T i γ Z j x y b,fun v z w => ?_,fun v hv z hz => ?_,fun p p' d' v z s' z' => ?_,
      fun p v s' r => ?_⟩
    · rw [e];exact y.relations.lower _ v.prop.1 _ z.prop.1 w
    · rw [e];exact y.phase _ _ v.prop.1.1 z.prop.1.1 (RationalHodge.integral _ hv) (RationalHodge.integral _ hz)
    · rw [e];exact y.relations.orthogonal p p' d' _ s' _ z'
    rw [e];exact y.relations.positive p _ s' r
  exact PrimitiveQuotient.canonical m e


end SharpPeriods.PrimitiveStructure
