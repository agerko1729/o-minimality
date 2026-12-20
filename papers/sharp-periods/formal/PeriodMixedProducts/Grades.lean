module

public import PeriodMixedProducts.Pieces
public import PeriodMixedProducts.Recovery

@[expose] public section

/-!
# Joint separation survives passage to every original weight subquotient
-/

noncomputable section

namespace SharpPeriods.MixedProducts

open Set Function Module DeligneGeometry
open MixedSubobjects (ofMixed)
open Hodge (Full Vec intVector)
open SaitoExact (RationalMap)
open RationalHodge (Rational fractions conjugate)
open scoped BigOperators Classical
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  {L : (i : ι) → Set (V i)}
  {E : Type} [AddCommGroup E] [Module ℂ E] {K : Set E}

open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open DeligneGradedMap (Grade map)
variable {M : ∀i,Mixed (L i)} {X : Mixed K} {a b : ℤ} {n : ℕ}
  (q : From E V) (s : ∀i,X.Maps (M i) (q i))
  (A : ∀i,Grade (M i) a b n)

abbrev fibers (M : ∀i,Mixed (L i)) (a b : ℤ) := fun i => DeligneGradedMap.Space (M i) a b
abbrev integral (M : ∀i,Mixed (L i)) (a b : ℤ) := fun i => DeligneGradedMap.lattice (M i) a b
abbrev induced (M : ∀i,Mixed (L i)) (a b : ℤ) := flag (fun i => DeligneGradedMap.F (M i) a b)
abbrev gradeMap (a b : ℤ) := collect (fun i => map (s i) a b)

theorem injective (v : Separates q) (a b : ℤ) : Injective (gradeMap q s a b) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro y z
  obtain ⟨x,rfl⟩ := (RationalHodge.low (X.W a) (X.W b)).mkQ_surjective y
  have t (i) : q i x.val∈(M i).W a := by
    have g : DeligneGradedMap.pr (M i) a b (DeligneGradedMap.step (s i) b x)=0 := congrFun z i
    exact (Submodule.Quotient.mk_eq_zero (RationalHodge.low ((M i).W a) ((M i).W b))).mp g
  have g : x.val∈X.W a := by
    rw [(pull q v s a).1]
    exact (Submodule.mem_iInf _).mpr t
  exact (Submodule.Quotient.mk_eq_zero _).mpr g

include A in
theorem integral_full : Full (lattice (integral M a b)) := full (fun i => (A i).full)

def sumGrade : PureDegeneration.Polarized (integral_full A) n (induced M a b) where
  depth := n
  shift := 0
  weight := by omega
  H := pure (fun i => (A i).H)
  real := by
    apply LinearMap.ext
    intro x
    apply funext
    intro i
    change (A i).H.conjugate (x i)=conjugate (integral_full A) x i
    rw [(A i).real]
    exact RationalHodge.natural (integral_full A) (A i).full (component i) (fun _ h => RationalHodge.integral _ (h i)) x
  integral x h y g := by
    change form _ x y∈_
    rw [form_apply]
    exact RationalHodge.ZC.sum_mem fun i _ => (A i).integral _ (h i) _ (g i)
  steps p := by
    rw [tail]
    exact congrArg layers (funext fun i => (A i).steps p)


end SharpPeriods.MixedProducts
