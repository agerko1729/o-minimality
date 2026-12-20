module

public import PeriodPureCoordinates.Model

@[expose] public section

/-! # Homogeneous vanishing outside the degree of a cohomology generator. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCoordinates
open Cech AlgebraicPairs FormalComparison.Pair
variable {m : ℕ}

open AlgebraicBundleDiagram AlgebraicBundleCech PureGraded
variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering m K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

variable {V : Face m → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  (P : PureBott.Diagram (Koszul.index (Fin m)) V)

theorem cut (y : PureBott.Space V) (k : ℕ) : ∃u,∀i,
    P.d u i = if n + ((Koszul.index (Fin m)).degree i).val = k then P.d y i else 0 := by
  let B := Koszul.index (Fin m)
  let u : PureBott.Space V := fun i => if n + (B.degree i).val+1=k then y i else 0
  refine ⟨u,fun i => ?_⟩
  change (∑j,B.sign i j • P.cartan.send i j (u j)) =
    if n+(B.degree i).val=k then (∑j,B.sign i j • P.cartan.send i j (y j)) else 0
  split
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : B.sign i j = 0
    · rw [e,zero_smul,zero_smul]
    have t := (B.lower _ _ e).2
    unfold u
    rw [ite_eq_left (by omega)]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases e : B.sign i j = 0
  · rw [e,zero_smul]
  have t := (B.lower _ _ e).2
  unfold u
  rw [ite_eq_right (by omega),map_zero,smul_zero]

namespace Model
variable {A n P} (X : Model A n P) (k : ℕ) {q : ℕ} {z : PureBott.Space V}
  (h : P.Generator q z)

theorem exact_iff (v : Row (system A) n) :
    v∈(drow (system A) n).range ↔ X.map v∈P.d.range := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,(X.horizontal w).symm⟩
  rintro ⟨w,e⟩
  obtain ⟨u,rfl⟩ := X.onto w
  exact ⟨u,X.injective ((X.horizontal u).trans e)⟩

theorem closed_iff (v : Row (system A) n) : drow (system A) n v=0 ↔ P.d (X.map v)=0 := by
  rw [←X.horizontal,←map_zero X.map,X.injective.eq_iff]

include X h in
theorem off (e : n+q≠k) : PureDegeneration.RowExact (system A) k n := by
  intro x hx hc
  let v := PureDegeneration.row (system A) n x
  have lev : v∈PureGraded.level (system A) k n := by
    intro i g
    change x i n = 0
    rw [←hx,Rings.part,ite_eq_right g]
  have b : drow (system A) n v = 0 := (drow_eq _ _ _).trans hc
  obtain ⟨c,y,f⟩ := h.spans (X.map v) ((X.closed_iff _).mp b)
  obtain ⟨u,hu⟩ := cut n P y k
  have eq : P.d u = X.map v := by
    funext i
    rw [hu]
    split
    · rw [f,Pi.add_apply,Pi.smul_apply,h.level i (by omega),smul_zero,zero_add]
    exact ((X.level v k).mp lev i ‹_›).symm
  obtain ⟨a,ha⟩ := (X.exact_iff _).mpr ⟨u,eq⟩
  exact ⟨place (system A) n a,ha⟩

include X in
theorem vanishes (g : ∀j,Subsingleton (V j)) : PureDegeneration.RowExact (system A) k n := by
  intro x _ _
  exact ⟨0,X.injective (funext fun j => (g j).elim _ _)⟩
end Model
end SharpPeriods.PureCoordinates
