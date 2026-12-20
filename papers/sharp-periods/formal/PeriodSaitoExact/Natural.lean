module

public import PeriodSaitoExact.Data

@[expose] public section

/-!
# Naturality for arbitrary integer weight indices and uniqueness of the limit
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


def interval (W : Flag ℂ V) (a : ℤ) (l : ℕ) (i : Fin (l+1)) := W (a+i.val)
def center (a : ℤ) (l : ℕ) (i : Fin l) := a+i.val+1

variable {W M : Flag ℂ V} {N : End ℂ V}
theorem truncate (g : Relative N W M) (a : ℤ) (l : ℕ) :
    RelativeMonodromy.Relative N (interval W a l) (center a l) M := by
  refine ⟨g.relative.mono,g.relative.first,g.relative.last,fun _ => g.stable _,g.move,?_,?_⟩
  · intro i r
    simpa only [RelativeMonodromy.upper,RelativeMonodromy.lower,interval,center,Fin.val_succ,
      Fin.val_castSucc,Nat.cast_add,Nat.cast_one,←add_assoc,add_sub_cancel_right] using g.injective (a+i.val+1) r
  intro i r
  simpa only [RelativeMonodromy.upper,RelativeMonodromy.lower,interval,center,Fin.val_succ,
    Fin.val_castSucc,Nat.cast_add,Nat.cast_one,←add_assoc,add_sub_cancel_right] using g.surjective (a+i.val+1) r

variable {f} {S : Data L} {T : Data K} {Y : Mixed K} {Z : Mixed L}
theorem natural (h : Maps f S T) (x : Limit S Z) (y : Limit T Y) : Z.Maps Y f := by
  refine ⟨h.rational,?_,by rw [x.hodge,y.hodge];exact h.hodge⟩
  obtain ⟨b,p⟩ := S.bounded.first
  obtain ⟨d,q⟩ := T.bounded.first
  obtain ⟨c,t⟩ := S.bounded.last
  let a := min b d
  let l := (c-a).toNat
  apply RelativeMonodromy.functorial (truncate x.relative a l) (truncate y.relative a l)
    f.toAddMonoidHom (fun i => (h.log i).symm) (fun _ => h.weight _)
  · exact bot_unique ((S.bounded.mono (by dsimp [interval,a];omega)).trans p.le)
  · exact top_unique (t.ge.trans (S.bounded.mono (by dsimp [interval,l];omega)))
  · exact bot_unique ((T.bounded.mono (by dsimp [interval,a];omega)).trans q.le)
  intro i j w
  dsimp [center]
  omega

theorem unique {B : Mixed L} (x : Limit S Z) (y : Limit S B) : Z=B := by
  have h : Maps LinearMap.id S S := ⟨fun _ p => RationalHodge.integral _ p,fun _ => rfl,fun _ _ p => p,fun _ _ p => p⟩
  have g := natural h x y
  exact Mixed.independent g.weight g.hodge


end SharpPeriods.SaitoExact
