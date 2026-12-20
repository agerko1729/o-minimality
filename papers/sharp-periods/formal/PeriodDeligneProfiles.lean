module

public import PeriodDeligneCupLine
public import PeriodPurePlane
public import PeriodPureMonicProj

@[expose] public section

/-! # Absolute geometry and its primitive cup line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProfiles
open CategoryTheory AlgebraicGeometry Schemes
open DeligneTerms DelignePureAbsolute DeligneCupLine
open PureAtlas (mark structureMap)
open scoped Schemes
attribute [local instance] PureAtlas.smooth
variable (X:Space)

abbrev Top := TopCat.of (Point X)
abbrev Betti (k:ℕ) := PureCup.V (Top X) k
structure Profile : Prop where
  [pure : Pure X]
  polar : Polarizable X
  cup : Absolute (absolute X 1)
  rank : ∀ k,k≠1 → Module.finrank ℂ (Betti X k)≤1

theorem betti (k:ℕ) :
    Module.finrank ℂ (Betti X k)=Module.finrank ℂ (PureCech.Dual (b:=mark X) (structureMap X) k PureCech.idPoint) :=
  (DeligneCech.backward (structureMap X) (DeligneCech.empty (mark X)) k).finrank_eq
variable [Pure X]
theorem cup (p:PurePolar.Realized (structureMap X) (DeligneCech.empty (mark X))) :
    Absolute (absolute X 1) := by
  obtain ⟨_,_,z,B,_,b,_⟩ := p
  let e := DeligneCech.empty (mark X)
  let g := DeligneCech.backward (structureMap X) e 1
  have a : ∀x,x∈PureAtlas.integral (structureMap X) (mark X) 1 ↔
      g.symm x∈RelativeBetti.lattice (PureCup.P (Top X)) 1 := by
    intro x
    rw [←DeligneCech.integral (structureMap X) e,LinearEquiv.apply_symm_apply]
  unfold Absolute
  rw [show (absolute X 1).F=DeligneCech.F (structureMap X) e 1 from DelignePureAbsolute.step X ∅ e _ 1]
  refine ⟨PureTransfer.push _ _ g.symm a B,PureRiemann.eval z,fun x y => ?_⟩
  change B.H.B (g x) (g y)=_
  rw [b]
  change PureRiemann.pair z (g.symm (g x)) (g.symm (g y))=_
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem empty (a:Polarizable X) (b:Module.finrank ℂ (Betti X 1)=0) : Absolute (absolute X 1) := by
  have : FiniteDimensional ℂ (Betti X 1) := RationalHodge.finite (absolute X 1).full
  have : Subsingleton (Betti X 1) := Module.finrank_zero_iff.mp b
  obtain ⟨D⟩ := ordinary X a 1
  exact ⟨D,0,fun x y => by rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]⟩

end SharpPeriods.DeligneProfiles


end

/-! ## Smooth projective spaces and three classes of smooth proper curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProfiles
open CategoryTheory AlgebraicGeometry Schemes
open DeligneTerms DelignePureAbsolute DeligneCupLine
open PureAtlas (mark structureMap)
open scoped Schemes
attribute [local instance] PureAtlas.smooth
variable (X:Space)

theorem projective {d:ℕ} (e:PureProjective.scheme d≅X) : Profile X := by
  obtain ⟨b,a⟩ := DeligneClassical.projective X e
  have := b
  have c := PureProjective.compute (structureMap X) (mark X) (PureProjective.isomorphic e)
  have p (k) : Module.finrank ℂ (Betti X k)=PureProjective.number d k :=
    (betti X k).trans (c.betti k)
  exact ⟨a,empty X a (by rw [p];simp [PureProjective.number]),fun k _ => by
    rw [p];unfold PureProjective.number;split <;> omega⟩

theorem curve {g:ℕ} [Smooth (structureMap X).left] [IsSeparated (structureMap X).left] [CompactSpace X.left]
    (A:PurePolar.Realized (structureMap X) (DeligneCech.empty (mark X)) ∧
      PureHyperHodge.Curve (structureMap X) (mark X) g) : Profile X := by
  have : Pure X := {strict:=A.2.strict,opposed:=fun k => (A.2.purity k).2}
  refine ⟨fun k => (A.2.purity k).1,cup X A.1,fun k h => ?_⟩
  rw [betti,A.2.numbers.rank,PureTwoRows.bettiNumber,ite_eq_right h]
  split <;> omega

theorem hyperelliptic {g:ℕ} (H:PureHyperelliptic.Data g) (e:PureHyperScheme.scheme H≅X) : Profile X := by
  obtain ⟨_,_⟩ := DeligneClassical.proper X e
  have := QuasiCompact.compactSpace_of_compactSpace (structureMap X).left
  exact curve X (PurePolar.isomorphic (b:=mark X) (structureMap X) H e)

theorem plane {m:ℕ} (H:PurePlane.Equation m) [Smooth H.morphism.left] (e:H.scheme≅X) : Profile X := by
  obtain ⟨_,_⟩ := DeligneClassical.proper X e
  have := QuasiCompact.compactSpace_of_compactSpace (structureMap X).left
  exact curve X (PurePlane.isomorphic H (structureMap X) (mark X) e)

theorem monic {m d:ℕ} (H:PureMonic.Data m d) [Smooth (PureMonicProj.morphism H).left]
    (e:PureMonicProj.scheme H≅X) : Profile X := by
  obtain ⟨_,_⟩ := DeligneClassical.proper X e
  have := QuasiCompact.compactSpace_of_compactSpace (structureMap X).left
  exact curve X (PureMonicProj.isomorphic H (structureMap X) (mark X) e)

end SharpPeriods.DeligneProfiles


end

/-! ## The cup condition and rank bounds persist under any finite marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProfiles
open CategoryTheory AlgebraicGeometry Schemes
open DeligneTerms DelignePureAbsolute DeligneCupLine
open PureAtlas (mark structureMap)
open scoped Schemes
attribute [local instance] PureAtlas.smooth
variable (X:Space)

open DeligneRelativeCup (strip V)
variable [Pure X] {U:DeligneMarked.Mark X} (t:U.Finite)
theorem maps (k:ℕ) : (DeligneMarked.mixed t k).Maps (absolute X k) (strip (X:=Top X) U k) := by
  have a : MapsTo (along (𝟙 X)) ∅ U := fun _ h => h.elim
  have b := DeligneMarked.natural t finite_empty (𝟙 X) a k
  have q : DeligneMarked.arrow (𝟙 X) a=DelignePairWeights.forget (X:=Top X) U := by
    apply Cycles.Transport.pair_ext
    ext y
    exact Category.comp_id y
  rwa [q] at b

theorem kernel (k:ℕ) : (DeligneMarked.mixed t k).prev k=(strip (X:=Top X) U k).ker := by
  change (DeligneMarked.mixed t k).W ((k:ℤ)-1)=_
  rw [(DeligneMarked.present t).weights,DelignePairWeights.W,ite_eq_right (show ¬(k:ℤ)≤k-1 by omega),
    ite_eq_left rfl]

include t in
theorem injective (k:ℕ) (u:k≠1) : Injective (strip (X:=Top X) U k) := by
  rcases k with _ | _ | k
  · apply LinearMap.ker_eq_bot.mp
    rw [←kernel X t]
    exact (DeligneExceptional.marked_effective t 0).negative
  · exact (u rfl).elim
  have : IsSeparated X.hom := Pure.separated (X:=X)
  have := DeligneModification.hausdorff X
  have := t.to_subtype
  exact (RelativeBetti.Local.bijective_pull _ _ (DeligneFiniteMarks.iso (empty_subset U) k)).1

include t in
theorem rank (a:Profile X) (k:ℕ) (e:k≠1) : Module.finrank ℂ (V (X:=Top X) U k)≤1 := by
  have : FiniteDimensional ℂ (Betti X k) := RationalHodge.finite (absolute X k).full
  exact (LinearMap.finrank_le_finrank_of_injective (injective X t k e)).trans (a.rank k e)

theorem marked (a:Profile X) : Polar (X:=Top X) (U:=U) (DeligneMarked.mixed t 1) :=
  inherits _ _ (DeligneExceptional.marked_effective t 1) (maps X t 1) (kernel X t 1) a.cup

structure Claims : Prop where
  space : ∀(X:Space) {d},(PureProjective.scheme d≅X) → Profile X
  hyperelliptic : ∀(X:Space) {g} (H:PureHyperelliptic.Data g),(PureHyperScheme.scheme H≅X) → Profile X
  plane : ∀(X:Space) {m} (H:PurePlane.Equation m) [Smooth H.morphism.left],(H.scheme≅X) → Profile X
  monic : ∀(X:Space) {m d} (H:PureMonic.Data m d) [Smooth (PureMonicProj.morphism H).left],
    (PureMonicProj.scheme H≅X) → Profile X
  marked : ∀(X:Space) [Pure X] {U:DeligneMarked.Mark X} (t:U.Finite),Profile X →
    Polar (X:=Top X) (U:=U) (DeligneMarked.mixed t 1) ∧ ∀k≠1,Module.finrank ℂ (V (X:=Top X) U k)≤1
theorem verified : Claims := ⟨@projective,@hyperelliptic,@plane,@monic,fun X _ _ t a =>
  ⟨marked X t a,rank X t a⟩⟩

end SharpPeriods.DeligneProfiles
