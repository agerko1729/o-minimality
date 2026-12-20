module

public import PeriodSaitoExact.Data
public import PeriodSaitoExact.Push

@[expose] public section

/-!
# Existence and strict descent to a rational quotient variation
-/

noncomputable section

namespace SharpPeriods.SaitoExact

open Set Function Module DeligneGeometry
open KashiwaraGlue (Flag Relative Bounded)
open KashiwaraNumbers (dim)
open MonodromyDegree (Inherits)
open FiltrationDegree (rank weight reverse degree Ends mono equality bounded)
open MixedSubobjects (ofMixed)
open RationalHodge (Rational fractions)
open scoped Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable {L : Set V} {K : Set E} (f : V →ₗ[ℂ] E)
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {f} {S : Data L} {T : Data K} (h : Maps f S T)
  {Y : Mixed K} {Z : Mixed L}
include h


theorem image (e : Surjective f) (z : Limit S Z) :
    Inherits S.N S.W Z f.ker ∧ push f S.W=T.W ∧ push f Z.F=T.F := by
  let w := fun k => rank S.W ⊤ k-rank T.W ⊤ k
  let r := fun k => rank (reverse S.F) ⊤ k-rank (reverse T.F) ⊤ k
  have dw : degree w=weight S.W ⊤-weight T.W ⊤ :=
    FiltrationDegree.degree_sub (bounded S.bounded ⊤) (bounded T.bounded ⊤)
  have dr : degree r=weight (reverse S.F) ⊤-weight (reverse T.F) ⊤ :=
    FiltrationDegree.degree_sub (bounded S.reverse ⊤) (bounded T.reverse ⊤)
  have v := factorrank f S.W T.W h.weight
  have t := factorrank f (reverse S.F) (reverse T.F) (fun k => h.hodge (-k))
  have a := FiltrationDegree.compare (factor_ends f _ _ S.bounded T.bounded e) (bounded S.bounded f.ker)
    (fun k => (v k).1)
  change weight S.W f.ker≤degree w ∧ (degree w≤weight S.W f.ker → _) at a
  have g := S.balance
  have m := T.balance
  have b : weight S.W f.ker+2*degree r≤0 := by omega
  have l := h.rational.ker S.full T.full
  obtain ⟨j,u⟩ := MonodromyDegree.verified.limit Z z.relative h.kernel l r (factor_ends f _ _ S.reverse T.reverse e)
    b (by rw [z.hodge];exact fun k => (t k).1)
  rw [z.hodge] at u
  have q := Inherits.equal z j l
  have k : degree r=weight (reverse S.F) f.ker := congrArg degree u
  have d := a.2 (by omega)
  refine ⟨j,funext (fun i => (v i).2 (congrFun d i).ge),?_⟩
  rw [z.hodge]
  funext i
  simpa only [reverse,push,neg_neg] using (t (-i)).2 (congrFun u (-i)).ge

theorem project (e : Surjective f) (z : Limit S Z) :
    ∃ Y,Limit T Y ∧ Z.Maps Y f ∧ Y.W=push f Z.W := by
  obtain ⟨j,p,q⟩ := image h e z
  let X := factor f T.full Z h.rational e j.2.1
  have y : Z.Maps X f := ⟨h.rational,fun _ _ t => ⟨_,t,rfl⟩,fun _ _ t => ⟨_,t,rfl⟩⟩
  refine ⟨X,⟨q,?_,fun k => ?_⟩,y,rfl⟩
  · rw [←p];exact MonodromyDegree.verified.factor f z.relative e h.log j.1
  rw [←p]
  exact (MixedSubobjects.mixed y).map (z.steps k)


end SharpPeriods.SaitoExact
