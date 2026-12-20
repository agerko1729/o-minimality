module

public import PeriodPureDiamond.Curves

@[expose] public section

/-! # From coherent Hodge numbers to degeneration, opposition and curve polarization -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDiamond
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration PureGraded

open PureForms
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

open PureRank

open AlgebraicBundleCech CategoryTheory AlgebraicGeometry Schemes PureCech
variable {X Y : Space} {m : ℕ} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b) (p : X ⟶ affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)]

theorem shape {G:Diagram.Shape} (S:Rings ℂ G) (h:Off S) {k:ℕ} (hk:k≠1) (p:ℤ) :
    F S k p=if 2*p≤k then ⊤ else ⊥:=by
  obtain ⟨⟨a,ha⟩,⟨b,he⟩⟩:=bounded S k
  split
  · by_cases hp:p≤a
    · exact top_unique (ha ▸ (filtration S).mono k hp)
    exact (constant _ (by omega:a≤p) (fun q _ hq=>exact_off S h _ _ hk (by omega))).symm.trans ha
  by_cases hp:b≤p
  · exact bot_unique (he ▸ (filtration S).mono k hp)
  exact (constant _ (by omega:p≤b) (fun q hq _=>exact_off S h _ _ hk (by omega))).trans he

omit [CompactSpace (Point X)] in
theorem other (h:Off (diagram T p)) {k:ℕ} (hk:k≠1) : PureHyperHodge.Ready p b k := by
  let S:=diagram T p
  let E:=PureFibers.layout p b T
  let a:=integration T p E k
  have sh (j:ℤ):PureFibers.canonical p b k j=if 2*j≤(k:ℤ) then ⊤ else ⊥:=by
    rw [PureFibers.computes p b T E]
    change (F S k j).map a.toLinearMap=_
    rw [shape S h hk]
    split
    · exact (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr a.surjective)
    exact Submodule.map_bot _
  obtain ⟨l,rfl|rfl⟩:∃l,k=2*l ∨ k=2*l+1:=⟨k/2,by omega⟩
  · apply diagonal_polarized
    intro j
    rw [sh]
    simp only [show 2*j ≤ (↑(2*l):ℤ) ↔ j ≤ l by omega]
  have e:=equal_steps (filtration S) (exact_off S h (2*l+1) l hk (by omega))
  change F S _ _=F S _ _ at e
  rw [shape S h hk,shape S h hk,ite_eq_left (by omega),ite_eq_right (by omega)] at e
  have v (x:S.H (2*l+1)) : x=0:=by
    have t:x∈(⊤:Submodule ℂ (S.H (2*l+1))):=trivial
    rw [e] at t
    exact t
  have : Subsingleton (Dual (b:=b) p (2*l+1) idPoint):=⟨fun x y=>a.symm.injective ((v _).trans (v _).symm)⟩
  exact ⟨PureDegeneration.empty ..⟩

theorem opposed (h:Off (diagram T p))
    (v:∀n,FiniteDimensional ℂ (Horizontal (diagram T p) 1 n))
    (a:horizontal (diagram T p) 1 0 ≤ horizontal (diagram T p) 1 1) :
    PureFibers.strict p b ∧ (∀k,PureOne.opposed p b k) ∧ ∀k,k≠1 → PureHyperHodge.Ready p b k := by
  obtain ⟨s,t⟩:=degeneration T p h v a
  refine ⟨s,fun k=>?_,fun _ hk=>other T p h hk⟩
  by_cases e:k=1
  · subst k;exact (PureOne.criterion p b).mpr t
  exact (other T p h e).some.opposed

structure Claims : Prop where
  general : ∀ {X Y : Space} {m : ℕ} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b) (p : X ⟶ affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)], Off (diagram T p) →
    (∀ n,FiniteDimensional ℂ (Horizontal (diagram T p) 1 n)) →
    horizontal (diagram T p) 1 0 ≤ horizontal (diagram T p) 1 1 →
    PureFibers.strict p b ∧ (∀ k,PureOne.opposed p b k) ∧ ∀ k,k≠1 → PureHyperHodge.Ready p b k
  curve : ∀ {X Y : Space} {m : ℕ} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b) (p : X ⟶ affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)]
    [SmoothOfRelativeDimension 1 X.hom] (e : range (along b) = ∅) {g : ℕ},
    PureTwoRows.Table (diagram T p) g → PurePolar.Realized p e ∧ PureHyperHodge.Curve p b g

theorem verified : Claims := ⟨@opposed,@polarized⟩

end SharpPeriods.PureDiamond
