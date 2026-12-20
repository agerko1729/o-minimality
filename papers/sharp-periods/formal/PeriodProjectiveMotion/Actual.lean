module

public import PeriodProjectiveMotion.Mark

@[expose] public section

/-!
# Transporting the intrinsic fixed-space structures to the actual scheme pairs
-/

noncomputable section

namespace SharpPeriods.ProjectiveMotion

open Set Function Filter CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneTerms (Pure)
open DeligneCech (points)
open PureAtlas (structureMap)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {S X A Z : Space} {n : ℕ}


open DeligneMarked (mixed)
open DeligneStrata (Structure Variation)
variable [Smooth S.hom] [LocallyOfFiniteType A.hom] [CompactSpace A.left]
  (p : A ⟶ S) (i : Z ⟶ A) [IsClosedImmersion i.left]
  (D : GraphProduct.Product (Y:=Point X) (along p) (range (along i)) n)
  [T2Space (Point X)]

abbrev pair (k : ℕ) := GraphProduct.pair p i D k
abbrev labels : CompactMotion.Marking (pair p i D 1).space (points X) n := GraphProduct.marking p i D
abbrev iso (x : Point S) := GraphProduct.iso p i D x
abbrev equiv (k : ℕ) (x : Point S) := (DeligneStrata.induced (iso p i D x) k).dualMap
theorem first : CompactHodge.Isomorphism (P:=pair p i D 1) (labels p i D) :=
  fun x => GraphProduct.isomorphism p i D x 1

variable [Pure X] (k : ℕ) (x : Point S)
abbrev original := mixed ((labels p i D).finite x) k
def M : Structure (pair p i D k) := fun x => DeligneTransport.identify (equiv p i D k x).symm (original p i D k x)
  (DeligneTransport.back _ (DeligneStrata.agrees (iso p i D x) k))

def Intrinsic (N : Structure (pair p i D k)) :=
  ∀ x,(original p i D k x).Maps (N x) (RelativeBetti.pull k (labels p i D |>.fiber x))

theorem matches_iso : (original p i D k x).Maps (M p i D k x) (equiv p i D k x).toLinearMap := by
  let e := (equiv p i D k x).symm
  let a := DeligneTransport.back _ (DeligneStrata.agrees (iso p i D x) k)
  exact DeligneTransport.inverse e (M p i D k x).full (RationalHodge.agrees_fractions e a) (original p i D k x)

omit [Pure X] in
theorem arrow : RelativeBetti.pull k ((labels p i D).fiber x)=(equiv p i D k x).toLinearMap := by
  rw [show (labels p i D).fiber x=_ from GraphProduct.compare p i D x];rfl

theorem intrinsic : Intrinsic p i D k (M p i D k) := fun x => (arrow p i D k x).symm ▸ matches_iso p i D k x

theorem unique : ∃! N,Intrinsic p i D k N := by
  refine ⟨M p i D k,intrinsic p i D k,fun N z => funext fun x => ?_⟩
  have j := z x
  rw [arrow] at j
  have g := (equiv p i D k x).surjective
  have t := matches_iso p i D k x
  exact DeligneGeometry.Mixed.independent (fun r => ((j.identifies g r).2.symm.trans (t.identifies g r).2).le)
    (fun r => ((j.identifies g r).1.symm.trans (t.identifies g r).1).le)

theorem one : M p i D 1=CompactHodge.family (P:=pair p i D 1) (labels p i D) (first p i D) :=
  CompactHodge.independent (P:=pair p i D 1) (labels p i D) (first p i D) (M p i D 1) (intrinsic p i D 1)


end SharpPeriods.ProjectiveMotion
