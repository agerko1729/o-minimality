module

public import PeriodPrimitiveStructure.Bounds
public import PeriodPrimitiveStructure.Width

@[expose] public section

/-!
# Sharp monodromy bounds on the original geometric weights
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


structure Grade : Prop where
  construct : ∀ m,∃! S',Witness T i γ Z m S'
  bounds : ∀ m,Sharp T i γ Z m
  vanishes : ∀ m,n₀<m → primitive T i γ Z m=base T i Z m
  first : B⊓Z.W (2*a₀-1)≤A
  last : B≤A⊔(B⊓Z.W (2*(a₀+n₀)))
  log : MapsTo (N^(n₀+1)) B A

variable (p : SaitoNearby.Stalk γ (BoundaryMixed.weights T) (KashiwaraDisc.centers k) Z)
include p h
theorem grade (q : ∀ m,Comparison T i γ Z m ∧ Polarized T i γ Z m ∧ Bounds T i γ Z m) :
    Grade T i γ Z := by
  have v (m) := vanishes T i γ Z m (q m).1 (q m).2.1 (q m).2.2
  obtain ⟨a,b⟩ := PrimitiveBetti.total T D h i p
  have z := clipped a b v
  have j' := T.index i
  rw [show u-n₀-1=2*a₀-1 by omega,show u+n₀=2*(a₀+n₀) by omega] at z
  exact ⟨fun m => canonical T i γ Z m (q m).1 (q m).2.1 (q m).2.2,
    fun m => sharp T i γ Z m (q m).1 (q m).2.1 (q m).2.2,v,z.1,z.2,nil_index a b v⟩

def Amplitude (a b : ℤ) := ∀ r:Fin l,a≤T.a r ∧ T.a r+T.n r≤b

theorem global (t : ∀ r,Grade T r γ Z) (a b : ℤ) (m : Amplitude T a b) :
    Z.W (2*a-1)=⊥ ∧ Z.W (2*b)=⊤ ∧ N^((b-a).toNat+1)=0 := by
  have w := BoundaryMixed.admissibleWeights T h
  have v (r : Fin (l+1)) : BoundaryMixed.weights T s r⊓Z.W (2*a-1)≤⊥ ∧
      BoundaryMixed.weights T s r≤Z.W (2*b) := by
    induction r using Fin.induction with
    | zero => rw [w.first,bot_inf_eq];exact ⟨bot_le,bot_le⟩
    | succ r ih =>
      have g := m r
      refine ⟨fun x hx => ih.1 ⟨(t r).first ⟨hx.1,Z.up (by omega) hx.2⟩,hx.2⟩,?_⟩
      exact (t r).last.trans (sup_le ih.2 (inf_le_right.trans (Z.up (by omega))))
  have q := v (Fin.last l)
  rw [w.last,top_inf_eq] at q
  refine ⟨bot_unique q.1,top_unique q.2,?_⟩
  apply LinearMap.ext
  intro x
  have b' := KashiwaraGlue.move_power p.nearby.relative.move ((b-a).toNat+1) (q.2 (Submodule.mem_top (x:=x)))
  exact q.1 (Z.up (by omega) b')


end SharpPeriods.PrimitiveStructure
