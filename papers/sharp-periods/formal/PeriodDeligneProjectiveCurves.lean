module

public import PeriodDeligneProjectiveVariation
public import PeriodPureIntrinsic

@[expose] public section

/-! # All smooth integral projective curves and projective spaces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProjectiveCurves
open CategoryTheory AlgebraicGeometry Schemes DeligneProfiles
open DeligneFamilies (PureAt)
open DeligneFiberModels (XAt YAt)
open DeligneStrata DeligneMarkedFiber
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left]

open DeligneProjectiveVariation

attribute [local instance] PureAtlas.smooth PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular
theorem curve (Z:Space) [PureIntrinsic.Projective Z] [AlgebraicGeometry.IsIntegral Z.left]
    [SmoothOfRelativeDimension 1 Z.hom] : Profile Z := by
  obtain ⟨_,c⟩ := PureIntrinsic.curve Z
  exact DeligneProfiles.curve Z c

inductive Standard (Z:Space) : Prop
| curve (a:PureIntrinsic.Projective Z) (b:AlgebraicGeometry.IsIntegral Z.left) (c:SmoothOfRelativeDimension 1 Z.hom)
| linear {n:ℕ} (f:PureProjective.scheme n≅Z)

theorem profile {Z:Space} (a:Standard Z) : Profile Z := by
  cases a with
  | curve _ _ _ => exact curve Z
  | linear f => exact projective Z f

def ClassicalFibers := ∀x:K→ₐ[ℂ]ℂ,Standard (XAt p x)
def Curves := ∀x:K→ₐ[ℂ]ℂ,PureIntrinsic.Projective (XAt p x) ∧ AlgebraicGeometry.IsIntegral (XAt p x).left
omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [Algebra.FiniteType ℂ K] in
theorem family [SmoothOfRelativeDimension 1 p.left] (u:Curves p) : ClassicalFibers p :=
  fun x => .curve (u x).1 (u x).2 (inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd p.left (specMap x).left)))
variable [IsFinite (i≫p).left] [Etale (i≫p).left] [IsSeparated p.left]
theorem all [Smooth p.left] (u:ClassicalFibers p) (k:ℕ) : Conclusion p i k :=
  result p i (fun x => profile (u x)) k
theorem curves [SmoothOfRelativeDimension 1 p.left] (u:Curves p) (k:ℕ) : Conclusion p i k := by
  have := SmoothOfRelativeDimension.smooth 1 p.left
  exact all p i (family p u) k

end SharpPeriods.DeligneProjectiveCurves


end

/-! ## Automatic admissibility for pure marked and unmarked degrees -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProjectiveCurves
open CategoryTheory AlgebraicGeometry Schemes DeligneProfiles
open DeligneFamilies (PureAt)
open DeligneFiberModels (XAt YAt)
open DeligneStrata DeligneMarkedFiber
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left]

open DeligneProjectiveVariation

open DeligneRelativeCup (marks strip)
open DeligneEndpoints (K)
theorem either {A:TopCat.{0}} {U:Set A} (r:U.Subsingleton ∨ Subsingleton (PureCup.V A 1)) :
    (strip U 1).ker=⊥ ∨ (strip U 1).ker=⊤ := by
  rcases r with t|t
  · left
    apply bot_unique
    intro z hz
    obtain ⟨g,e,h⟩ := DeligneEndpoints.representative U ⟨z,hz⟩
    change z=0
    rw [show z=DeligneEndpoints.class_ U g e from h.symm]
    rcases U.eq_empty_or_nonempty with a|⟨x,hx⟩
    · exact DeligneEndpoints.killed U g e 0 fun _ hy => (a.subset hy).elim
    exact DeligneEndpoints.killed U g e (g x) fun y hy => congrArg g (t hy hx)
  exact Or.inr (top_unique fun _ _ => Subsingleton.elim _ _)
def Simple := ∀ x:K→ₐ[ℂ]ℂ,(marking p i x).Subsingleton ∨ Subsingleton (Betti (XAt p x) 1)
variable [PureAt p i] (k:ℕ)
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  (g:affine L⟶affine K) (h:Supports p i (range g.left))

variable [IsFinite (i≫p).left]
theorem endpoints (z:Simple p i) (x:Point (affine L)) :
    (M p i 1 g h x).W 0=⊥ ∨ (M p i 1 g h x).W 0=⊤ := by
  let t := DeligneRealizations.original g x
  have a : (oldM p i 1 g x).W 0=(strip (X:=DeligneProfiles.Top (XAt p t)) (marking p i t) 1).ker := by
    change (intrinsic p i t 1).W 0=_
    rw [intrinsic,←DelignePureAbsolute.identifies _ (finite p i t)]
    exact DeligneProfiles.kernel _ _ 1
  have w := (flags p i 1 g h x 0).1
  erw [a] at w
  rcases either (A:=DeligneProfiles.Top (XAt p t)) (z t) with b|b
  · left
    erw [b,Submodule.map_bot] at w
    exact w.symm
  right
  erw [b,Submodule.map_top,LinearEquiv.range] at w
  exact w.symm

theorem admissible (z:Simple p i) (a:Systems p i k g h) (e:1≤k) :
    DeligneSystems.Admissible (M p i 1 g h) 0 2 := by
  apply DeligneSystems.single (a.first e)
  intro x j
  fin_cases j
  · exact Or.inl ((a.variation 1 e).effective x).negative
  · exact endpoints p i g h z x
  exact Or.inr ((a.variation 1 e).top x)

end SharpPeriods.DeligneProjectiveCurves


end

/-! ## Geometric degree-one examples and the closed family theorem -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProjectiveCurves
open CategoryTheory AlgebraicGeometry Schemes DeligneProfiles
open DeligneFamilies (PureAt)
open DeligneFiberModels (XAt YAt)
open DeligneStrata DeligneMarkedFiber
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left]

open DeligneProjectiveVariation

def Full (k:ℕ) [PureAt p i] := ∃D:Partition (affine K) univ,∀ T∈D.pieces,
  ∃(A:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ A.R)
    (hs:Smooth A.space.hom) (u:Supports p i A.support),
    @Site.piece _ A hs=T ∧ Systems p i k A.enter u ∧ DeligneSystems.Admissible (M p i 1 A.enter u) 0 2
def AllPure (k:ℕ) := ∃a:PureAt p i,@Full _ _ _ _ _ _ _ _ p i _ k a

variable [IsFinite (i≫p).left] [Etale (i≫p).left] [Smooth p.left] [IsSeparated p.left]
theorem simple (r:ClassicalFibers p) (s:Simple p i) (k:ℕ) : AllPure p i (k+1) := by
  obtain ⟨v,D,t⟩ := all p i r (k+1)
  refine ⟨v,D,fun T hT => ?_⟩
  obtain ⟨A,a,b,c,e,w⟩ := t T hT
  have : Smooth (affine A.R).hom := b
  have : Algebra.IsStandardSmooth ℂ A.R := a
  exact ⟨A,a,b,c,e,w,admissible p i _ A.enter c s w (by omega)⟩

theorem spaces (r:∀x:K→ₐ[ℂ]ℂ,∃n,Nonempty (PureProjective.scheme n≅XAt p x)) (k:ℕ) : AllPure p i (k+1) := by
  choose n e using r
  apply simple p i (fun x => .linear (e x).some)
  intro x
  right
  let Z := XAt p x
  let f := (e x).some
  have : DeligneTerms.Pure Z := (projective Z f).pure
  have : FiniteDimensional ℂ (Betti Z 1) := RationalHodge.finite (DelignePureAbsolute.absolute Z 1).full
  have := PureAtlas.smooth (X:=Z)
  have t := PureProjective.compute (PureAtlas.structureMap Z) (PureAtlas.mark Z) (PureProjective.isomorphic f)
  suffices s:Module.finrank ℂ (Betti Z 1)=0 from Module.finrank_zero_iff.mp s
  rw [betti Z 1,t.betti]
  simp [PureProjective.number]

structure Claims : Prop where
  curves : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [IsFinite (i≫p).left] [Etale (i≫p).left]
    [IsSeparated p.left] [SmoothOfRelativeDimension 1 p.left],Curves p → ∀k,Conclusion p i k
  simple : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [IsFinite (i≫p).left] [Etale (i≫p).left]
    [Smooth p.left] [IsSeparated p.left],ClassicalFibers p → Simple p i → ∀k,AllPure p i (k+1)
  linear : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [IsFinite (i≫p).left] [Etale (i≫p).left]
    [Smooth p.left] [IsSeparated p.left],(∀x:K→ₐ[ℂ]ℂ,∃n,Nonempty (PureProjective.scheme n≅XAt p x)) → ∀k,AllPure p i (k+1)
theorem verified : Claims := ⟨@curves,@simple,@spaces⟩
end SharpPeriods.DeligneProjectiveCurves
