module

public import PeriodPureCompactPair.Lifts

@[expose] public section

/-! # Agreement of logarithmic and Čech mixed Hodge structures on compact pairs -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureCompactPair
open PureCharts (Algebraic SpaceOf cm)
open PureDisk (Atlas)
open AlgebraicBundleSheet Schemes PureTangent
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R][Fintype J]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]
    {f:PureCup.Raw (SpaceOf X) 1}


attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
open DeligneMarked (Mark mixed)
variable [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    {N:Mark X}(m:N.Finite)
local notation "P" => PurePunctured.proper X

attribute [local instance] pure
local notation "R" => mixed m
local notation "T" => PurePunctured.Compactification.degreeOne P m
local notation "E" => DeligneCech.empty (PureIntrinsic.mark X)

theorem weight (j:ℤ):(R 1).W j≤(T).W j:=by
  rcases lt_trichotomy j 0 with h|rfl|h
  · rw [(DeligneExceptional.marked_effective m 1).low _ h];exact bot_le
  · rw [(P).W m,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    exact le_of_eq (CompactHodge.weights X m).1
  exact le_top.trans ((one m).ge.trans ((T).up (show 1≤j by omega)))

open DelignePureAbsolute (absolute)

theorem bottom (k:ℕ)(t:k≤2):(absolute X k).F 2=⊥:=by
  rw [show (absolute X k).F=DeligneCech.F (PureIntrinsic.map X) E k
    from DelignePureAbsolute.step X ∅ E _ k,DeligneCech.F]
  have v:PureFibers.canonical (PureIntrinsic.map X) (PureIntrinsic.mark X) k 2=⊥:=by
    by_cases e:k=2
    · subst k;obtain ⟨_,_,p⟩:=PureIntrinsic.curve X;exact p.numbers.bottom
    exact (PureFibers.bounded _ _ k).2.2 2 (by omega)
  rw [v,Submodule.map_bot]

theorem upper (k:ℕ)(t:k≤2):(R k).F 2=⊥:=by
  have r:=(DeligneProfiles.maps X m k).hodge 2
  rw [bottom k t,Submodule.comap_bot] at r
  by_cases j:k=1
  · subst k
    have p:=(DeligneExceptional.marked_effective m 1).neutral _ false (show 0<(2:ℤ) by omega)
    exact bot_unique ((le_inf le_rfl (r.trans (CompactHodge.weights X m).1.ge)).trans p.le)
  rw [LinearMap.ker_eq_bot.mpr (DeligneProfiles.injective X m k j)] at r
  exact bot_unique r

theorem first:R 1=T:=by
  refine DeligneGeometry.Mixed.independent (weight m) fun j=>?_
  rcases lt_trichotomy j 1 with h|rfl|h
  · exact le_top.trans (((P).ready m).zero.ge.trans ((T).down (show j≤0 by omega)))
  · exact lifted m
  exact (((R 1).down (show 2≤j by omega)).trans (upper m 1 (by omega)).le).trans bot_le

end SharpPeriods.PureCompactPair
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureCompactPair
open PureCharts (Algebraic SpaceOf cm)
open PureDisk (Atlas)
open AlgebraicBundleSheet Schemes PureTangent
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R][Fintype J]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]
    {f:PureCup.Raw (SpaceOf X) 1}


attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
open DeligneMarked (Mark mixed)
variable [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    {N:Mark X}(m:N.Finite)
local notation "P" => PurePunctured.proper X

attribute [local instance] pure
local notation "R" => mixed m
local notation "T" => PurePunctured.Compactification.degreeOne P m
local notation "E" => DeligneCech.empty (PureIntrinsic.mark X)

theorem second:R 2=(P).mixed m 2:=by
  refine DeligneGeometry.Mixed.independent (fun j=>?_) fun j=>?_
  · rw [((P).even m 2 (by decide) j).1]
    split
    next h=>
      have k:=(DeligneProfiles.kernel X m 2).trans (LinearMap.ker_eq_bot.mpr (DeligneProfiles.injective X m 2 (by decide)))
      exact ((R 2).up (show j≤(2:ℤ)-1 by omega)).trans k.le
    exact le_top
  rw [((P).even m 2 (by decide) j).2]
  split
  · exact le_top
  exact ((R 2).down (show 2≤j by omega)).trans (upper m 2 le_rfl).le

theorem proper (k:ℕ):R k=(P).mixed m k:=by
  rcases k with _ | _ | _ | k
  · exact DeligneExceptional.marked_zero m
  · exact first m
  · exact second m
  have:= (P).above m k
  exact DeligneGeometry.Mixed.independent (fun _=>(Subsingleton.elim _ _).le) (fun _=>(Subsingleton.elim _ _).le)

theorem agrees (D:PurePunctured.Compactification X)(k:ℕ):D.mixed m k=R k:=
  ((P).agrees_mixed m D k).trans (proper m k).symm

end SharpPeriods.PureCompactPair
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureCompactPair
open PureCharts (Algebraic SpaceOf cm)
open PureDisk (Atlas)
open AlgebraicBundleSheet Schemes PureTangent
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R][Fintype J]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]
    {f:PureCup.Raw (SpaceOf X) 1}


attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
open DeligneMarked (Mark mixed)
variable [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    {N:Mark X}(m:N.Finite)
local notation "P" => PurePunctured.proper X

attribute [local instance] pure
local notation "R" => mixed m
local notation "T" => PurePunctured.Compactification.degreeOne P m
local notation "E" => DeligneCech.empty (PureIntrinsic.mark X)

variable {Y:Schemes.Space} (i:Y⟶X) [DeligneTerms.Pure Y] [IsClosedImmersion i.left]
  (D:PurePunctured.Compactification X)(n:(DelignePairs.mark i).Finite)

theorem scheme (k:ℕ):D.mixed n k=DelignePairs.mixed i k:=
  (agrees n D k).trans (DelignePureAbsolute.identifies i n k)

theorem original (k:ℕ):(D.mixed n k).F=DeligneIntrinsic.original i k:=by
  rw [scheme,(DeligneIntrinsic.identifies i).2 k]

structure Claims :Prop where
  analytic :∀{X:Schemes.Space}[Smooth X.hom](A:Atlas (SpaceOf X)),Algebraic A→
    ∀f:PureCup.Raw (SpaceOf X) 1,RelativePotential.Analytic f →PureDisk.Has A f
  marked :∀{X:Schemes.Space}[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom]{N:Mark X}(m:N.Finite)
    (D:PurePunctured.Compactification X)(k:ℕ),D.mixed m k=DeligneMarked.mixed m k
  scheme :∀{X Y:Schemes.Space}[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom](i:Y⟶X)[DeligneTerms.Pure Y][IsClosedImmersion i.left]
    (D:PurePunctured.Compactification X)(n:(DelignePairs.mark i).Finite)(k:ℕ),
    D.mixed n k=DelignePairs.mixed i k ∧(D.mixed n k).F=DeligneIntrinsic.original i k

theorem verified :Claims where
  analytic A h _ k:=analytic A h k
  marked m D k:=agrees m D k
  scheme i _ _ D n k:=⟨scheme i D n k,original i D n k⟩

end SharpPeriods.PureCompactPair
