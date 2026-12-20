module

public import PeriodSaitoExact.Data
public import PeriodSaitoExact.Pull

@[expose] public section

/-!
# Existence and strict inheritance for a rational subvariation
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


theorem sub (e : Injective f) (y : Limit T Y) :
    Inherits T.N T.W Y f.range ∧ pull f T.W=S.W ∧ pull f Y.F=S.F := by
  have v := subrank f S.W T.W h.weight e
  have t := subrank f (reverse S.F) (reverse T.F) (fun k => h.hodge (-k)) e
  have a := FiltrationDegree.compare (sub_ends f _ S.bounded e) (bounded T.bounded f.range) (fun k => (v k).1)
  change weight T.W f.range≤weight S.W ⊤ ∧ (weight S.W ⊤≤weight T.W f.range → _) at a
  have g := S.balance
  have b : weight T.W f.range+2*weight (reverse S.F) ⊤≤0 := by omega
  obtain ⟨j,u⟩ := MonodromyDegree.verified.limit Y y.relative h.range h.defined _ (sub_ends f _ S.reverse e)
    b (by rw [y.hodge];exact fun k => (t k).1)
  rw [y.hodge] at u
  have q := Inherits.equal y j h.defined
  have k : weight (reverse S.F) ⊤=weight (reverse T.F) f.range := congrArg degree u
  have m := a.2 (by omega)
  refine ⟨j,funext (fun i => (v i).2 (congrFun m i).ge),?_⟩
  rw [y.hodge]
  funext i
  simpa only [reverse,pull,neg_neg] using (t (-i)).2 (congrFun u (-i)).ge

theorem embed (e : Injective f) (y : Limit T Y) :
    ∃ Z,Limit S Z ∧ Z.Maps Y f ∧ Z.W=pull f Y.W := by
  obtain ⟨j,p,q⟩ := sub h e y
  let X := substructure f S.full Y h.rational e j.2.1
  have z : X.Maps Y f := ⟨h.rational,fun _ => le_rfl,fun _ => le_rfl⟩
  refine ⟨X,⟨q,?_,fun k => ?_⟩,z,rfl⟩
  · rw [←p];exact MonodromyDegree.verified.sub f y.relative e h.log j.1
  rw [←p]
  exact (MixedSubobjects.mixed z).comap (y.steps k)


end SharpPeriods.SaitoExact
