module

public import PeriodAdmissibleBetti.Pure

@[expose] public section

/-!
# The boundary monodromy condition on the actual cohomology local systems
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)


open Filter CategoryTheory
open scoped Topology
open Monodromy (punctured left)
open DiscMonodromy (GoodLift Visits Meromorphic)

structure Claims : Prop where
  graded : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
    {z : MixedComparison.Data P depth} {c : Fin l → ℤ},
    RationalHodge.Weights z → RationalHodge.RationalData z → Monotone c → Weights z.1.W c
  disc : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {W : Filtration P l}
    {c : Fin l → ℤ} {r : ℝ} (f : C(punctured r,Schemes.Point S)), Weights W c → Meromorphic f →
    (∀ (b : punctured r) (δ : Path b b),Result (δ.map f.continuous) W c) ∧
    (∀ z : left r,All f W c ↔ Test ((turn z).map f.continuous) W c) ∧
    (∀ (m : ℕ) (hm : 0<m), All (f.comp (power r hm)) W c ↔ All f W c) ∧
    (Single W → All f W c)
  analytic : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {W : Filtration P l}
    {c : Fin l → ℤ} {r : ℝ} (f : C(punctured r,Schemes.Point S)), Weights W c → Meromorphic f →
    ∀ {p : ℂ → ℂ},AnalyticAt ℂ p 0 → p 0=0 → (¬ ∀ᶠ z in 𝓝 (0:ℂ),p z=0) →
    ∀ᶠ q in atBot,∃! b : C(punctured q,punctured r),
      (∀ z,(b z).val=p z.val) ∧ (All (f.comp b) W c ↔ All f W c)
  boundary : ∀ {S T : Schemes.Space} [Smooth S.hom] [LocallyOfFiniteType T.hom]
    (i : S ⟶ T) [IsImmersion i.left] (g : ℂ → Schemes.Point T)
    {P : Pair S} {l : ℕ} {W : Filtration P l} {c : Fin l → ℤ},
    Weights W c → HodgeComparison.Curve g 0 → Visits g i → ∀ᶠ r in atBot,∃! f, GoodLift g i r f ∧
      (∀ z : left r,AtGerm i g W c ↔ Test ((turn z).map f.continuous) W c) ∧
      ∀ (b : punctured r) (δ : Path b b),Result (δ.map f.continuous) W c

theorem verified : Claims where
  graded := fun w r e => from_graded w r e
  disc := fun f w h => ⟨fun _ δ => disc f w h δ,generator f w h,fun _ hm => ramify f w h hm,
    fun a => pure w a f h⟩
  analytic := fun f w h _ p a n => analytic f w h p a n
  boundary := fun i _ g _ _ _ _ w p v => boundary i g w p v


end SharpPeriods.AdmissibleBetti
