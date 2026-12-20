module

public import PeriodPureSubcover.Horizontal

@[expose] public section

/-! # Descent of horizontal acyclicity from principal subcharts -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSubcover
open Cech AlgebraicPairs Embeddings Leray Hartshorne
variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering l K}
  {U W : Set (Index l)}
open AffineDescent Subcover
variable {ι : Type} (P : Patches A ι)

/-- The original horizontal differential on every principal
intersection of the second affine cover. -/
def H : P.Total →+ P.Total where
  toFun u S := (P.localize S).cochains.H (u S)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem eval (u S) : H P u S = (P.localize S).cochains.H (u S) := rfl

theorem square (u) : H P (H P u) = 0 :=
  funext fun S => (P.localize S).cochains.H_squared (P.localize S).cancel (u S)

theorem degree {u} (h : u ∈ P.degree U k) (g : Upper U) : H P u ∈ P.degree U (k+1) :=
  fun S => ⟨g.horizontal (h S).1,grade_H (h S).2⟩

def Local (U : Set (Index l)) := ∀ S ≠ ∅,Horizontal (P.localize S) U

theorem primitive {u} (h : Local P U) (hu : u ∈ P.degree U k) (hc : H P u = 0) (he : u ∅ = 0) :
    ∃ x ∈ P.degree U k.pred, (k = 0 → x = 0) ∧ H P x = u := by
  have hf (S : Finset ι) : ∃ x ∈ supported (P.localize S) U,
      Before (P.localize S) k x ∧ (P.localize S).cochains.H x = u S := by
    by_cases hs : S = ∅
    · subst S
      exact ⟨0,Submodule.zero_mem _,fun _ _ _ => rfl,(map_zero _).trans he.symm⟩
    exact h S hs k (u S) (hu S).1 (hu S).2 (congrFun hc S)
  choose x hx hg he' using hf
  exact ⟨x,fun S => ⟨hx S,(hg S).grade⟩,fun hk => funext fun S => (hg S).zero hk,funext he'⟩

variable [LinearOrder ι]

theorem commute (u) : P.delta (H P u) = H P (P.delta u) := by
  funext S
  simp only [eval,Patches.delta_apply,map_sum,map_zsmul,Hom.total_H]

variable [Fintype ι] (h : Local P U) (hp : P.Covers) (e : Upper U)

include h hp e in
theorem decompose {u} (hu : u ∈ P.degree U k) (hc : P.delta (H P u) = 0) :
    ∃ x ∈ P.degree U k.pred, (k = 0 → x = 0) ∧ ∃ y ∈ P.degree U k, u = H P x + P.delta y := by
  induction k generalizing u with
  | zero =>
    obtain ⟨v,_,hv,hz⟩ := primitive P h (Patches.delta_degree hu) ((commute P u).symm.trans hc) (P.delta_zero u)
    rw [hv rfl,map_zero] at hz
    obtain ⟨y,hy,he⟩ := Patches.solve hu hp hz.symm
    exact ⟨0,Submodule.zero_mem _,fun _ => rfl,y,hy,by rw [map_zero,zero_add,he]⟩
  | succ k ih =>
    obtain ⟨v,hv,_,hz⟩ := primitive P h (Patches.delta_degree hu) ((commute P u).symm.trans hc) (P.delta_zero u)
    have hq : P.delta (H P v) = 0 := by rw [hz,P.delta_square]
    obtain ⟨a,_,_,x,hx,ha⟩ := ih hv hq
    have ht : P.delta (u-H P x) = 0 := by rw [map_sub,commute,←hz,ha,map_add,square,zero_add,sub_self]
    obtain ⟨y,hy,he⟩ := Patches.solve (Submodule.sub_mem _ hu (degree P hx e)) hp ht
    exact ⟨x,hx,fun h' => (Nat.succ_ne_zero _ h').elim,y,hy,by rw [he,add_sub_cancel]⟩

include h hp e in
theorem augment : Horizontal (P.localize ∅) U := by
  intro k u hu ha hc
  let v : P.Total := Pi.single ∅ u
  have hv : v ∈ P.degree U k := by
    intro S
    by_cases hs : S = ∅
    · subst S
      rw [show v ∅ = u from Pi.single_eq_same ..]
      exact ⟨hu,ha⟩
    rw [show v S = 0 from Pi.single_eq_of_ne hs _]
    exact Submodule.zero_mem _
  have he : H P v = 0 := by
    funext S
    rw [eval]
    by_cases hs : S = ∅
    · subst S
      rw [show v ∅ = u from Pi.single_eq_same ..]
      exact hc
    rw [show v S = 0 from Pi.single_eq_of_ne hs _,map_zero];rfl
  obtain ⟨x,hx,h₀,y,_,hd⟩ := decompose P h hp e hv (by rw [he,map_zero])
  refine ⟨x ∅,(hx ∅).1,before_iff.mpr ⟨(hx ∅).2,fun hk => congrFun (h₀ hk) ∅⟩,?_⟩
  simpa only [v,Pi.single_eq_same,Pi.add_apply,eval,Patches.delta_zero,add_zero] using (congrFun hd ∅).symm

include h hp e in
theorem descent (a : PlainOrEmpty A) : Horizontal A U :=
  reflect (P.into ∅) a P.closed_empty (augment P h hp e)

end SharpPeriods.PureSubcover
