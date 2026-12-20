module

public import PeriodDeligneExceptionalMaps

@[expose] public section

/-! # The smooth empty marking and finite closed markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePureAbsolute
open CategoryTheory AlgebraicGeometry Topology Schemes DeligneTerms
open PureAtlas DeligneMarked DeligneExamples PureDegeneration
open scoped Schemes
attribute [local instance] DelignePairs.smooth
variable (X:Space)

theorem empty [IsEmpty X.left] [Smooth (structureMap X).left] [IsSeparated (structureMap X).left]
    [CompactSpace X.left] : Pure X := by
  have := locallyFinite (structureMap X)
  have := separated (structureMap X)
  let C : Cover X 0 := ⟨fun j => j.elim0,fun x => isEmptyElim x⟩
  let T := C.regions (mark X)
  apply DeligneExamples.tate
  apply PureAtlas.tate (structureMap X) (mark X) T (PureFibers.layout _ _ T)
  have t (i:Cech.Index 0) : False := by
    obtain ⟨a,ha,hb⟩ := Cech.active i
    exact hb (Fin.eq_zero a)
  exact diagonal _ (fun i _ => (t i).elim) (fun i _ => (t i).elim)

variable [Pure X]
instance : Pure (void X) := by
  have : CompactSpace (void X).left := inferInstance
  have : Smooth (structureMap (void X)).left := inferInstanceAs (Smooth (mark X ≫ structureMap X).left)
  have : IsSeparated (structureMap (void X)).left :=
    inferInstanceAs (IsSeparated ((mark X).left ≫ (structureMap X).left))
  exact empty _

variable {X} {Y:Space} (i:Y⟶X) [Pure Y] [IsClosedImmersion i.left]
theorem compatible (P:Presentation (DelignePairs.mark i)) (k:ℕ) :
    DelignePairs.mixed i k=P.mixed k := by
  have b (j:Fin P.n) : ∃x:Point Y,x ≫ i=entry j ≫ P.i := P.real.subset (mem_range_self _)
  choose x hx using b
  have u : scheme x ≫ i=P.i ≫ 𝟙 X := DeligneMarked.ext fun j => by
    rw [Category.comp_id,←Category.assoc,atPoint,hx]
  have h := DelignePairs.natural i P.i (𝟙 X) _ u k
  change (DelignePairs.mixed i k).Maps (DelignePairs.mixed P.i k)
    (RelativeBetti.pull k (arrow (𝟙 X) (DelignePairs.carries i P.i (𝟙 X) _ u))) at h
  have t {A B:Mark X} (e:B=A) (f:MapsTo (along (𝟙 X)) B A)
      {S:DeligneCanonical.Mixed A k} {T:DeligneCanonical.Mixed B k}
      (v:S.Maps T (RelativeBetti.pull k (arrow (𝟙 X) f))) : S=e ▸ T := by
    subst B
    exact DeligneExceptionalMaps.equal v
  exact t P.real _ h

theorem identifies (e:(DelignePairs.mark i).Finite) (k:ℕ) :
    DeligneMarked.mixed e k=DelignePairs.mixed i k := (compatible i (present e) k).symm

end SharpPeriods.DelignePureAbsolute


end

/-! ## Integral polarization of the unmarked Betti group -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePureAbsolute
open CategoryTheory AlgebraicGeometry Topology Schemes DeligneTerms
open PureAtlas DeligneMarked DeligneExamples PureDegeneration
open scoped Schemes
attribute [local instance] DelignePairs.smooth
variable (X:Space)

variable [Pure X]
def Polarizable : Prop := ∀ k,Nonempty (Polarized (PureAtlas.full (structureMap X) (mark X) k) k
  (PureFibers.canonical (structureMap X) (mark X) k))

abbrev absolute (k:ℕ) := DeligneMarked.mixed (X:=X) finite_empty k
theorem step (M:Mark X) (e:range (along (mark X))=M) (h:M.Finite) (k:ℕ) :
    (DeligneMarked.mixed h k).F=DeligneCech.F (structureMap X) e k := by
  subst M
  rw [identifies (mark X)]
  exact (DeligneIntrinsic.identifies (mark X)).2 k

theorem ordinary (p:Polarizable X) (k:ℕ) :
    Nonempty (Polarized (absolute X k).full k (absolute X k).F) := by
  let e := DeligneCech.empty (mark X)
  rw [show (absolute X k).F=DeligneCech.F (structureMap X) e k from step X ∅ e _ k]
  let g := DeligneCech.backward (structureMap X) e k
  refine ⟨PureTransfer.push _ _ g.symm ?_ (p k).some⟩
  intro x
  rw [←DeligneCech.integral (structureMap X) e,LinearEquiv.apply_symm_apply]

theorem projective (d:ℕ) : Polarizable (P d) := fun k => ((PureProjective.projective d).hodge.2 k).2.1
theorem first (g:ℕ) : Polarizable (even g) := fun k => ((PureHyperHodge.verified.even g).1.purity k).1
theorem second (g:ℕ) (h:0<g) : Polarizable (odd g h) := fun k => ((PureHyperHodge.verified.odd g h).1.purity k).1

structure Claims : Prop where
  finite : ∀{X Y:Space} [Pure X] [Pure Y] (i:Y⟶X) [IsClosedImmersion i.left]
    (e:(DelignePairs.mark i).Finite) (k:ℕ), DeligneMarked.mixed e k=DelignePairs.mixed i k
  transport : ∀(X:Space) [Pure X],Polarizable X → ∀k,Nonempty (Polarized (absolute X k).full k (absolute X k).F)
  projective : ∀ d,Polarizable (P d)
  even : ∀ g,Polarizable (DeligneExamples.even g)
  odd : ∀g (h:0<g),Polarizable (DeligneExamples.odd g h)
theorem verified : Claims := ⟨fun i _ => identifies i,@ordinary,projective,first,second⟩

end SharpPeriods.DelignePureAbsolute
