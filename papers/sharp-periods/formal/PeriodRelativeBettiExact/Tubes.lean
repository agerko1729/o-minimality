module

public import PeriodRelativeBettiExact.Trio
public import PeriodRelativeBettiExact.Sheaf

@[expose] public section

/-!
# The short exact sequence of resolutions of the rational derived direct images
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry TopologicalSpace Opposite
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [LocallyOfFiniteType S.hom]
abbrev OpensOp (S : Schemes.Space) := (Opens (Image.space S))ᵒᵖ
abbrev PshQ (S : Schemes.Space) := OpensOp S ⥤ Rational.ModQ

def transposed {F G : OpensOp S ⥤ Cochains ℚ} (f : F ⟶ G) : Rational.transpose F ⟶ Rational.transpose G where
  f k := Functor.whiskerRight f (HomologicalComplex.eval _ _ k)
  comm' i j _ := NatTrans.ext (funext fun U => (f.app U).comm i j)

omit [LocallyOfFiniteType S.hom] in
theorem exact_opens (A : ShortComplex (PshQ S))
    (h : ∀ U, (A.map ((CategoryTheory.evaluation _ Rational.ModQ).obj U)).ShortExact) :
    A.ShortExact := by
  let _ (U) : Mono (A.f.app U) := (h U).mono_f
  let _ (U) : Epi (A.g.app U) := (h U).epi_g
  refine { mono_f := NatTrans.mono_of_mono_app _, epi_g := NatTrans.epi_of_epi_app _, exact := ?_ }
  rw [ShortComplex.exact_iff_isZero_homology,Functor.isZero_iff]
  intro U
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (h U).exact).of_iso
    (A.mapHomologyIso ((CategoryTheory.evaluation _ Rational.ModQ).obj U)).symm

namespace Triple

variable (A : Triple S)

abbrev localRow (t : Tag) : OpensOp S ⥤ Cochains ℚ := (A.space t).tubes.op ⋙ cochainFunctor ℚ
abbrev complex (t : Tag) := Rational.transpose (A.localRow t)

def localFirst : A.localRow .rel ⟶ A.localRow .whole where
  app U := ((A.tube U.unop).cochain ℚ).f
  naturality _ _ a := ((A.enlarge _ (leOfHom a.unop)).cochains ℚ).comm₁₂

def localSecond : A.localRow .whole ⟶ A.localRow .part where
  app U := ((A.tube U.unop).cochain ℚ).g
  naturality _ _ a := ((A.enlarge _ (leOfHom a.unop)).cochains ℚ).comm₂₃

theorem local_zero : transposed A.localFirst ≫ transposed A.localSecond = 0 :=
  HomologicalComplex.Hom.ext (funext fun k => NatTrans.ext (funext fun U =>
    HomologicalComplex.congr_hom (((A.tube U.unop).cochain ℚ).zero) k))

def rows : Trio (PshQ S) where
  obj := A.complex
  f := transposed A.localFirst
  g := transposed A.localSecond
  zero := A.local_zero
  exact := shortExact_of_degreewise_shortExact _ (fun k => exact_opens _ fun U =>
    (shortExact_iff_degreewise_shortExact _).mp ((A.tube U.unop).shortExact ℚ) k)

abbrev resolved := A.rows.push (Rational.sheaf (Image.space S))
abbrev opening (j : Degree) : (A.position j).pre ≅ A.rows.term j :=
  Rational.pointwise (A.localRow j.tag) j.k

theorem presheaf (j : Degree) :
    (A.operation j).map ≫ (A.opening j.next).hom = (A.opening j).hom ≫ A.rows.arrow j := by
  refine NatTrans.ext (funext fun U => ?_)
  let F := (CategoryTheory.evaluation (OpensOp S) Rational.ModQ).obj U
  have h := A.rows.commutes F j
  obtain ⟨i,k⟩ := j
  cases i <;> exact h

abbrev identified (j : Degree) : A.resolved.term j ≅ (A.position j).near :=
  LocalSystem.neighborhood (A.space j.tag) j.k

theorem sheafified (j : Degree) :
    A.resolved.arrow j ≫ (A.identified j.next).hom =
      (A.identified j).hom ≫ (Rational.sheaf (Image.space S)).map (A.operation j).map := by
  let F := Rational.sheaf (Image.space S)
  have he : A.rows.arrow j ≫ (A.opening j.next).inv = (A.opening j).inv ≫ (A.operation j).map := by
    rw [Iso.comp_inv_eq,Category.assoc,A.presheaf,Iso.inv_hom_id_assoc]
  change (A.rows.push F).arrow j ≫ (A.rows.via F j.next).hom ≫ F.map (A.opening j.next).inv =
    ((A.rows.via F j).hom ≫ F.map (A.opening j).inv) ≫ F.map (A.operation j).map
  rw [← Category.assoc,A.rows.commutes,Category.assoc,← F.map_comp,he,F.map_comp,Category.assoc]

end Triple

end SharpPeriods.RelativeBetti.LongExact
