module

public import PeriodDelignePairWeights
public import PeriodPureHyperHodge
public import PeriodPureProjective

@[expose] public section

/-! # Pure projective schemes in arbitrary dimension and positive genus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExamples
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms
open scoped Schemes
attribute [local instance] PureAtlas.smooth

theorem tate (X:Space) [Smooth (structureMap X).left] [IsSeparated (structureMap X).left] [CompactSpace X.left]
    (s:TateType (structureMap X) (mark X)) : Pure X where
  strict := s.1
  opposed k := (s.2 k).2.2

abbrev P (d:ℕ) := PureProjective.scheme (d+1)
abbrev C {g:ℕ} (a:PureHyperelliptic.Data g) := PureHyperScheme.scheme a

instance (d:ℕ) : Pure (P d) := tate _ (PureProjective.projective d).hodge
attribute [local instance] MvPolynomial.gradedAlgebra

theorem projective (d:ℕ) : Pure (P d) ∧ AF (P d) :=
  ⟨inferInstance,DeligneLayouts.proj _ _ (PureProjective.homogeneous (d+1)) (PureProjective.generate (d+1))⟩

theorem hyperelliptic {g:ℕ} (a:PureHyperelliptic.Data g) (v:PureHyperHodge.SchemeHodge a) :
    Pure (C a) ∧ AF (C a) :=
  ⟨{strict:=v.strict,opposed:=fun k => (v.purity k).2},
    DeligneLayouts.proj _ _ (PureHyperScheme.deg a) (PureCone.onto (PureHyperScheme.q a))⟩

abbrev even (g:ℕ) := C (PureHyperelliptic.exampleCurve g)
abbrev odd (g:ℕ) (h:0<g) := C (PureHyperHodge.Odd.model g h)
theorem first (g:ℕ) : Pure (even g) ∧ AF (even g) :=
  hyperelliptic _ (PureHyperHodge.verified.even g).1
theorem second (g:ℕ) (h:0<g) : Pure (odd g h) ∧ AF (odd g h) :=
  hyperelliptic _ (PureHyperHodge.verified.odd g h).1
instance (g:ℕ) : Pure (even g) := (first g).1
instance (g:ℕ) (h:0<g) : Pure (odd g h) := (second g h).1

end SharpPeriods.DeligneExamples


end

/-! ## Zero dimensional algebraic terms have only constant forms in the affine cover -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExamples
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms
open scoped Schemes
attribute [local instance] PureAtlas.smooth

open AlgebraicBundleDiagram AlgebraicBundleCech
variable {G:Diagram.Shape} (S:Rings ℂ G)

theorem zero_forms (i:G.Node) (e:Algebra.FormallyUnramified ℂ (S.R i)) (k:ℕ)
    (v:S.block.E) : v i (k+1)=0 := by
  have t : S.base i=S.complex i := (Algebra.algebra_ext (S.complex i) (S.base i)
    (@IsScalarTower.algebraMap_apply ℂ ℂ _ _ _ _ _ (S.base i) (S.complex i) (S.tower i))).symm
  change @Algebra.FormallyUnramified ℂ _ _ _ (S.complex i) at e
  rw [←t] at e
  exact @DeligneLine.etale ℂ _ _ _ (S.base i) e k _

theorem diagonal (e:∀i,G.level i=0 → Algebra.FormallyUnramified ℂ (S.R i))
    (a:∀i,G.level i≠0 → Subsingleton (S.R i)) : PureDegeneration.Tate S := by
  apply PureDegeneration.diagonal
  intro k p r x hx
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [map_zero]
  refine (show x-0=x from sub_zero x).symm ▸ ?_
  intro i n hn
  by_cases h:G.level i=0
  · cases n with
    | succ n => exact zero_forms S i (e i h) n x
    | zero =>
      by_cases t:p=0
      · rw [←hx.degree,S.part,ite_eq_right (by omega)]
      exact hx.step i 0 (by omega)
  have := a i h
  exact Subsingleton.elim _ _

end SharpPeriods.DeligneExamples


end

/-! ## Finite étale schemes and finite marked points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExamples
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms
open scoped Schemes
attribute [local instance] PureAtlas.smooth

variable (A:Type) [CommRing A] [Algebra ℂ A]
abbrev base := structureMap (Schemes.affine A)
local instance [Algebra.Smooth ℂ A] : Smooth (base A).left :=
  (HasRingHomProperty.Spec_iff (P:=@Smooth) (φ:=CommRingCat.ofHom (algebraMap ℂ A))).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

def whole : Cover (Schemes.affine A) 1 where
  chart _ := {ring:=.of A,enter:=𝟙 _}
  covers x := ⟨0,x,rfl⟩

theorem section_eq (s:Finset (Fin 1)) :
    range (Over.Hom.left (𝟙 (Schemes.affine A)))= ((whole A).sectionAt s:Set (Schemes.affine A).left) :=
  Set.Subset.antisymm (fun x _ => ((whole A).mem_section s x).mpr fun _ _ => ⟨x,rfl⟩) (fun x _ => ⟨x,rfl⟩)

theorem relative (i:Cech.Index 1) : Schemes.relative i ↔ Cech.level i≠0 := by
  obtain ⟨a,ha,hb⟩ := Cech.active i
  have b : a=1 := by fin_cases a <;> simp_all
  change 0∈Cech.setAt i ↔ _
  rw [b] at ha
  unfold Cech.level
  by_cases h:0∈Cech.setAt i
  · have q : Cech.setAt i=Finset.univ := Finset.eq_univ_iff_forall.mpr (by intro j;fin_cases j <;> assumption)
    rw [q];simp
  have q : Cech.setAt i={1} := by ext j;fin_cases j <;> simp [ha,h]
  rw [q];simp

theorem affine_etale [Algebra.Etale ℂ A] : Pure (Schemes.affine A) := by
  let p := base A
  let b := mark (Schemes.affine A)
  have : IsSeparated p.left := inferInstanceAs (IsSeparated (Schemes.affine A).hom)
  have := locallyFinite p
  have := separated p
  let T := (whole A).regions b
  apply tate
  apply PureAtlas.tate p b T (PureFibers.layout p b T)
  apply diagonal
  · intro i hi
    have e : ¬Schemes.relative (show Cech.Index 1 from i) := (relative i).not.mpr (not_not.mpr hi)
    let c := PureAtlas.coordinates (T i) (𝟙 (Schemes.affine A)) e (section_eq A _)
    exact Algebra.FormallyUnramified.of_equiv c.symm
  intro i hi
  change Subsingleton (T i).ring
  obtain ⟨v,_⟩ := (T i).factors ((relative i).mpr hi)
  by_contra! e
  have := e
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (T i).ring) := PrimeSpectrum.nonempty_iff_nontrivial.mpr e
  exact isEmptyElim (v.left x)

abbrev points (m:ℕ) := Schemes.affine (Fin m→ℂ)
instance (m:ℕ) : Pure (points m) := affine_etale _

end SharpPeriods.DeligneExamples


end

/-! ## Closed statements for unconditional pure inputs and relative pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExamples
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms
open scoped Schemes
attribute [local instance] PureAtlas.smooth

structure Claims : Prop where
  projective : ∀d,Pure (P d) ∧ AF (P d)
  even : ∀g,Pure (DeligneExamples.even g) ∧ AF (DeligneExamples.even g)
  odd : ∀g (h:0<g),Pure (DeligneExamples.odd g h) ∧ AF (DeligneExamples.odd g h)
  finite : ∀(A:Type) [CommRing A] [Algebra ℂ A] [Algebra.Etale ℂ A],Pure (Schemes.affine A)
  marked : ∀d g (i:DeligneExamples.even g ⟶ P d) [IsClosedImmersion i.left] (k:ℕ),
    (DelignePairs.mixed i k).W=DelignePairWeights.W (DelignePairs.mark i) k
  points : ∀g n (i:DeligneExamples.points n ⟶ DeligneExamples.even g) [IsClosedImmersion i.left] (k:ℕ),
    (DelignePairs.mixed i k).W=DelignePairWeights.W (DelignePairs.mark i) k

theorem verified : Claims :=
  ⟨projective,first,second,affine_etale,fun _ _ i _ k => DelignePairWeights.computes i k,
    fun _ _ i _ k => DelignePairWeights.computes i k⟩

end SharpPeriods.DeligneExamples
