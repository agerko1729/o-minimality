module

public import PeriodRelativeBettiRational.Derived
public import PeriodRelativeBettiRational.Basis
public import PeriodRelativeBettiRational.Complexify
public import PeriodRelativeBettiRational.Quasi

@[expose] public section

/-!
# The derived image of a closed scheme pair commutes with complexification
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite AlgebraicGeometry
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S X Y : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X) [LocallyOfFiniteType S.hom]

abbrev neighborhoods := (directN (Image.map p)).obj (pre (range (Image.map i)))
abbrev neighborhoodsC := (Image.directN (Image.map p)).obj (Image.pre (range (Image.map i)))

def preCompare : (preExcN (Image.space S)).obj (neighborhoods p i) ⟶ neighborhoodsC p i where
  f k := {
    app W := coeffMap (overPair p i W.unop) k
    naturality _ _ f := coef_comm _ k ((Image.pairs _).map ((Opens.map (Image.map p)).map f.unop)) }
  comm' j k _ := NatTrans.ext (funext fun W => (coef (overPair p i W.unop)).comm j k)

abbrev modelC := Image.cochainImage (Image.map p) (Image.map i)

def compare : (complexN (Image.space S)).obj (model p i) ⟶ modelC p i :=
  (commuteExcN _ (neighborhoods p i)).hom ≫ (Image.sheafN _).map (preCompare p i)

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]

theorem compare_quasi : QuasiIso (compare p i) := by
  have h : QuasiIso ((Image.sheafN _).map (preCompare p i)) := by
    refine Image.local_quasi _ fun x W hx => ?_
    obtain ⟨V,hx,hW,hv⟩ := basis p i x W hx
    let _ := hv
    exact ⟨V,hx,hW,coef_quasi (overPair p i V)⟩
  exact quasiIso_comp _ _ (hφ := Image.iso_quasi (commuteExcN _ (neighborhoods p i))) (hφ' := h)

def schemeC : Image.image p i ≅ (DerivedImage.Q (Image.space S)).obj (DerivedImage.positive (modelC p i)) :=
  Image.derived _ _ (Schemes.closed_embedding i) (Image.covered_scheme _) (Image.basis_scheme i)

/-- Extension of scalars in the bounded below derived category.
The comparison on singular cochains acts on each simplex by scalar extension. -/
def comparison : (scalarExtension (Image.space S)).obj (image p i) ≅ Image.image p i :=
  (scalarExtension _).mapIso (scheme p i) ≪≫ scalarPositive _ (model p i) ≪≫
    DerivedImage.positiveQuasi (compare p i) (ha := compare_quasi p i) ≪≫ (schemeC p i).symm

def higherC (k : ℕ) : Image.cohomology p i k ≅ (modelC p i).homology k :=
  (DerivedImage.cohomology _ k).mapIso (schemeC p i) ≪≫ DerivedImage.positiveCohomology _ k

def mapIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (F : A ⥤ B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : CochainComplex A ℕ) (n : ℕ) :
    ((F.mapHomologicalComplex sh).obj K).homology n ≅ F.obj (K.homology n) :=
  (K.sc n).mapHomologyIso F

def quasiIsoHomology {A : Type*} [Category* A] [Abelian A] {K L : CochainComplex A ℕ}
    (f : K ⟶ L) (h : QuasiIso f) (n : ℕ) : K.homology n ≅ L.homology n :=
  letI := h;asIso (homologyMap f n)

def complexHomology (T : TopCat.{0}) (L : CochainComplex (Sh T) ℕ) (k : ℕ) :
    ((complexN T).obj L).homology k ≅ (complexify T).obj (L.homology k) :=
  mapIso (complexify T) L k

def compareHigher (k : ℕ) : (complexify _).obj (higher p i k) ≅ Image.cohomology p i k := by
  let w := quasiIsoHomology (compare p i) (compare_quasi p i) k
  let x := complexHomology (Image.space S) (model p i) k
  exact (complexify _).mapIso (schemeCohomology p i k) ≪≫ x.symm ≪≫ w ≪≫ (higherC p i k).symm

end SharpPeriods.RelativeBetti.Rational
