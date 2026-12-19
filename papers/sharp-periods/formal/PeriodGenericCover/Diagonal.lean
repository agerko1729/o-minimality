module

public import PeriodGenericCover.Independence
public import PeriodReducible.Separate
public import PeriodFormalPair.Intrinsic

@[expose] public section

/-!
# Intrinsic vanishing on diagonal pairs of arbitrary singular schemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair

variable {X Y : Scheme.{0}} {K : Type} [Field K] {f : X ⟶ Spec (.of K)} {m : ℕ}
  (j : Y ⟶ X) [IsClosedImmersion j] {U : Opens X m} {B : Covering m K}

open FormalPair (upper repeatPart)

theorem same_open (i : Index m) : on U (upper i) = on U i := by
  have h : names (upper i) = names i := by
    ext z
    simp [← chart,FormalPair.slots_upper]
  rw [on,h];rfl

variable (D : Realizes f (diagonal j) U B)

/-- Repeating the rows still gives exactly the same affine diagrams
on both levels of a diagonal pair. -/
def repeated : Realizes f (diagonal j) U (repeatPart B) where
  chart i := {
    inc := (D.chart (upper i)).inc
    openImmersion := (D.chart (upper i)).openImmersion
    support := by
      have h := (D.chart (upper i)).support
      exact h.trans (congrArg (fun W : X.Opens => j ⁻¹' (W : Set X)) (same_open i))
    overBase := (D.chart (upper i)).overBase }
  zero i := D.zero (upper i)
  maps e := D.maps (FormalPair.mono e)

variable [Algebra ℂ K] [∀ i, Algebra.FiniteType K (B.ring i)] (k : ℕ)

theorem repeat_vanishes (x : Homotopy.Cohomology (repeatPart B) k) : x = 0 := by
  let E := Embeddings.generators B
  let a := FormalSmooth.identify (FormalPair.repeatMap E.π) (FormalPair.repeat_closed E.π E.closed) k
  obtain ⟨y,rfl⟩ := a.surjective x
  rw [FormalPair.vanishes E.ambient k y,map_zero]

include D in
theorem vanishes (hc : Covers (diagonal j) U) (x : Homotopy.Cohomology B k) : x = 0 := by
  obtain ⟨e,_⟩ := subcover D (repeated j D) id Function.injective_id rfl hc k
  apply e.injective
  rw [repeat_vanishes k (e x),map_zero]

include D in
theorem diagonal_origin {n : ℕ} (hc : Covers (diagonal j) U) (Q : Coframe.Coordinates ℂ K (Fin n)) :
    Mixed.Origin (Thickening.system Q B k) := by
  let v : Homotopy.Cohomology B k →ₗ[K] (Fin 0 → K) := 0
  have h : Function.Bijective v :=
    ⟨fun x y _ => (vanishes j D k hc x).trans (vanishes j D k hc y).symm,
      fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  exact .constant ⟨0,LinearEquiv.ofBijective v h,fun _ t => Fin.elim0 t⟩

end SharpPeriods.GenericCover
