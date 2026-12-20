module

public import PeriodDeligneMarkedArrows

@[expose] public section

/-! # Acceptance on the original finite-mark family, with no étale assumption -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneReducedSystems
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneMarkedReduction (Data)
open DeligneMarkedArrows (model new old fibers)
open DeligneProjectiveVariation (Systems)
open DeligneSubquotient (Has Both)
open DeligneSystems (Admissible)

variable (A:Family K) [Eligible A]
variable {N:Type} [CommRing N] [Algebra ℂ N] [Algebra.Smooth ℂ N] [Smooth (affine N).hom]
 (t:affine N⟶affine K) (u:A.supports (range t.left))
open DeligneProjectiveCurves (Simple)
structure Conclusion (k:ℕ) : Prop where
  first : 1≤k → Has (structureOn A t u 1) 0 2
  other : ∀n≤k,n≠1 → Both (structureOn A t u n) n 1

theorem simple (s:Simple A.p A.i) (r:Has (structureOn A t u 1) 0 2) :
    Both (structureOn A t u 1) 0 2 := by
  refine ⟨r.1,DeligneSystems.single r.2 ?_⟩
  intro x j
  fin_cases j
  · exact Or.inl ((r.1.effective x).negative)
  · let z := DeligneRealizations.original t x
    have a : (mixed A 1 z).W 0=(DeligneRelativeCup.strip (X:=DeligneProfiles.Top (A.top z)) (A.mark z) 1).ker :=
      DeligneProfiles.kernel _ _ 1
    have b := ((A.forwards t u 1 (mixed A 1) x).strict 0).2
    erw [LinearEquiv.range,inf_top_eq,a] at b
    rcases DeligneProjectiveCurves.either (A:=DeligneProfiles.Top (A.top z)) (s z) with v|v
    · left
      erw [v,Submodule.map_bot] at b
      exact b.symm
    right
    erw [v,Submodule.map_top,LinearEquiv.range] at b
    exact b.symm
  exact Or.inr (r.1.top x)

variable {A} {g:affine L⟶affine K} (D:Data g A)
 (h:affine N⟶affine L) (p:A.supports (range (h≫g).left)) (v:(model D).supports (range h.left)) (k:ℕ)
theorem apply (x:Systems (model D).p (model D).i k h v) :
    Conclusion A (h≫g) p k ∧
    (1≤k → Admissible (new D h v 1) 0 2 → Both (structureOn A (h≫g) p 1) 0 2) := by
  exact ⟨⟨fun e => (DeligneMarkedArrows.transfer D h p v 1).1 ⟨x.variation 1 e,x.first e⟩,
    fun n a b => (DeligneMarkedArrows.transfer D h p v n).2 ⟨x.variation n a,x.other n a b⟩⟩,
    fun a b => (DeligneMarkedArrows.transfer D h p v 1).2 ⟨x.variation 1 a,b⟩⟩

end SharpPeriods.DeligneReducedSystems


end

/-! ## A dense domain of simultaneous frames in the finite étale case -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneReducedSystems
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneMarkedReduction (Data)
open DeligneMarkedArrows (model new old fibers)
open DeligneProjectiveVariation (Systems)
open DeligneSubquotient (Has Both)
open DeligneSystems (Admissible)

variable [IsDomain K] (B:Family K) [Smooth B.p.left] [IsSeparated B.p.left]
 [IsFinite (B.i≫B.p).left] [Etale (B.i≫B.p).left] [DeligneFamilies.PureAt B.p B.i]
 (c:DeligneProjectiveVariation.Fibers B.p) (k:ℕ)
def Good (b:K) := ∃(_ : Algebra.IsStandardSmooth ℂ (Away b)) (_:Smooth (affine (Away b)).hom),
    ∀h:B.supports (range (principal b).left),Systems B.p B.i k (principal b) h
include c in
theorem dense : ∃r:K,r≠0 ∧ ∀b:K,b≠0 → r∣b → Good B k b := by
  have : IsLocallyNoetherian B.X.left := LocallyOfFiniteType.isLocallyNoetherian B.X.hom
  have : AlgebraicGeometry.IsNoetherian B.X.left := ⟨⟩
  obtain ⟨m,C,R,⟨E⟩⟩ := Schemes.finite_type B.p B.i
  obtain ⟨r,hr,h⟩ := DeligneFamilies.simultaneous B.p B.i R k (AlgHom.id ℂ K)
  refine ⟨r,hr,fun b d e => ?_⟩
  obtain ⟨a,s⟩ := h b d e
  have : IsDomain (Away b) := IsLocalization.Away.isDomain _ d
  have t : Smooth (affine (Away b)).hom := GeometricDirect.affine_smooth
  have w : algebraMapOf (principal b)=(localize b).comp (AlgHom.id ℂ K) := by
    rw [AlgHom.comp_id]
    exact spec_inj (spec_recover _)
  rw [←w] at s
  refine ⟨a,t,fun v => DeligneProjectiveVariation.systems B.p B.i k (principal b) v c ?_⟩
  intro n a
  obtain ⟨P⟩ := DeligneBasis.get _ _ (s n a)
  exact DeligneStrata.variation B.p B.i R E n (principal b) v P

end SharpPeriods.DeligneReducedSystems


end

/-! ## Descending the new system onto the original marked family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneReducedSystems
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneMarkedReduction (Data)
open DeligneMarkedArrows (model new old fibers)
open DeligneProjectiveVariation (Systems)
open DeligneSubquotient (Has Both)
open DeligneSystems (Admissible)

variable (A:Family K) [Eligible A] (k:ℕ)
abbrev OverSite (V:Site (affine K)) (D:Data V.enter A) (b:V.R) (d:b≠0)
  [Algebra.IsStandardSmooth ℂ (Away b)] [Smooth (affine (Away b)).hom]
  (u:A.supports (V.shrink b d).support) (v:(model D).supports (range (principal b).left)) :=
  Systems (model D).p (model D).i k (principal b) v ∧
  Conclusion A (principal b≫V.enter) u k ∧
  (1≤k → Admissible (new D (principal b) v 1) 0 2 → Both (structureOn A (principal b≫V.enter) u 1) 0 2)
def Piecewise (P:Piece (affine K)) :=
  ∃(V:Site (affine K)) (D:Data V.enter A) (b:V.R) (d:b≠0)
    (_:Algebra.IsStandardSmooth ℂ (Away b)) (hs:Smooth (affine (Away b)).hom)
    (u:A.supports (V.shrink b d).support) (v:(model D).supports (range (principal b).left)),
      @Site.piece _ (V.shrink b d) hs=P ∧ OverSite A k V D b d u v

variable [Smooth A.p.left] [IsSeparated A.p.left]
theorem fromModel (V:Site (affine K)) (u:A.supports V.support) (D:Data V.enter A) :
    ∃(b:V.R) (d:b≠0) (s:Smooth (V.shrink b d).space.hom),Piecewise A k (@Site.piece _ (V.shrink b d) s) := by
  let B := DeligneMarkedArrows.model D
  have : IsSeparated B.p.left := inferInstanceAs (IsSeparated (Limits.pullback.snd A.p.left V.enter.left))
  have : Smooth B.p.left := inferInstanceAs (Smooth (Limits.pullback.snd A.p.left V.enter.left))
  have : IsFinite (B.i≫B.p).left := D.finite
  have : Etale (B.i≫B.p).left := D.etale
  obtain ⟨b,d,h⟩ := dense B (fibers D) k
  obtain ⟨hs,ht,e⟩ := h b d dvd_rfl
  have a : A.supports (V.shrink b d).support := u.mono (preimage_mono (V.shrink_inside b d))
  have v : B.supports univ := by
    change Productive _ (range (along D.j)) _
    rw [D.real]
    exact u.restricted _ _ _ Subset.rfl
  have r : B.supports (range (principal b).left) := v.mono (preimage_mono (subset_univ _))
  exact ⟨b,d,ht,V,D,b,d,hs,ht,a,r,rfl,e r,apply D (principal b) a r k (e r)⟩
theorem generic : Generic (Piecewise A k) A.supports := by
  intro Q h
  obtain ⟨r,s,⟨D⟩⟩ := DeligneMarkedReduction.generic A Q
  let V := Q.shrink r s
  obtain ⟨b,d,t,m⟩ := fromModel A k V (h.mono (preimage_mono (Q.shrink_inside r s))) D
  obtain ⟨J,hJ,eJ⟩ := Q.shrink_open r s
  obtain ⟨U,hU,eU⟩ := V.shrink_open b d
  exact ⟨_,m,U∩J,hU.inter hJ,eU.trans ((congrArg (U ∩ ·) eJ).trans (inter_assoc _ _ _).symm)⟩

end SharpPeriods.DeligneReducedSystems


end

/-! ## All smooth projective curve families with a fiberwise finite marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneReducedSystems
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap (Family)
open DeligneArrows (marks)
open DeligneProjectiveCurves (Standard ClassicalFibers)
open DeligneMarkedSites (FiniteFibers)
open DeligneTerms (Pure)
open DeligneGeometry (Mixed)

open DeligneMarkedModel
open DeligneMarkedSum (Reduction)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]

open DeligneMarkedReduction (Data)
open DeligneMarkedArrows (model new old fibers)
open DeligneProjectiveVariation (Systems)
open DeligneSubquotient (Has Both)
open DeligneSystems (Admissible)

open DeligneProjectiveCurves (Curves Simple)
variable (A:Family K) (k:ℕ)
def Stratified [Eligible A] := ∃D:Partition (affine K) univ,∀V∈D.pieces,Piecewise A k V
def Solved := ∃c:Eligible A,@Stratified _ _ _ _ A k c
variable [IsSeparated A.p.left]
theorem stratify [Smooth A.p.left] [Eligible A] : Stratified A k := by
  obtain ⟨D,r⟩ := (generic A k).all (selectable A.p A.i)
  exact ⟨D,fun x hx => (r x hx).1⟩
theorem curves [SmoothOfRelativeDimension 1 A.p.left] (s:Curves A.p)
    (f:∀x,(A.mark x).Finite) : Solved A k := by
  have := SmoothOfRelativeDimension.smooth 1 A.p.left
  have : Eligible A := ⟨DeligneProjectiveCurves.family A.p s,f⟩
  exact ⟨this,stratify A k⟩
structure Claims : Prop where
  all : ∀ {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (A:Family K) (k:ℕ)
    [IsSeparated A.p.left] [Smooth A.p.left] [Eligible A],Stratified A k
  curves : ∀ {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (A:Family K) (k:ℕ)
    [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left],
    Curves A.p → (∀x,(A.mark x).Finite) → Solved A k
  simple : ∀ {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (A:Family K)
    [Eligible A] {N:Type} [CommRing N] [Algebra ℂ N] [Algebra.Smooth ℂ N] [Smooth (affine N).hom]
    (t:affine N⟶affine K) (u:A.supports (range t.left)),Simple A.p A.i →
    Has (structureOn A t u 1) 0 2 → Both (structureOn A t u 1) 0 2
theorem verified : Claims := ⟨@stratify,@curves,@simple⟩

end SharpPeriods.DeligneReducedSystems
