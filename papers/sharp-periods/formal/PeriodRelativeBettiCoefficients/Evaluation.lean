module

public import PeriodRelativeBettiCoefficients.Functors
public import PeriodRelativeBettiLocalSystem.Scheme

@[expose] public section

/-!
# Extension of coefficients on cohomology acts on neighborhood representatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open Rational (ModC ModQ exc preExc preExcN sh mapIso)

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)

instance : PreservesFiniteLimits (preExc (TopCat.of S)) := ⟨fun _ _ _ => inferInstance⟩

abbrev evalQ (W : (Opens S)ᵒᵖ) := (CategoryTheory.evaluation (Opens S)ᵒᵖ ModQ).obj W
abbrev evalC (W : (Opens S)ᵒᵖ) := (CategoryTheory.evaluation (Opens S)ᵒᵖ ModC).obj W

def coefficients : (preExcN (TopCat.of S)).obj (LocalSystem.presheaves F) ⟶ F.cochainPresheaves where
  f j := {
    app W := Rational.coeffMap (F.tube W.unop) j
    naturality _ _ f := Rational.coef_comm _ j (F.tubes.map f.unop) }
  comm' i j _ := NatTrans.ext (funext fun W => (Rational.coef (F.tube W.unop)).comm i j)

abbrev beforeQ := Rational.pointwise (F.tubes.op ⋙ cochainFunctor ℚ) k
abbrev beforeC := Families.pointwise F.cochainFamily k

def onCohomology : (preExc (TopCat.of S)).obj (LocalSystem.localCohomology k F) ⟶ F.localCohomology k :=
  (preExc (TopCat.of S)).map (beforeQ F k).hom ≫ (mapIso (preExc (TopCat.of S)) (LocalSystem.presheaves F) k).inv ≫
    homologyMap (coefficients F) k ≫ (beforeC F k).inv

theorem evaluated (W : (Opens S)ᵒᵖ) :
    (onCohomology F k).app W = Rational.coefHomology (F.tube W.unop) k := by
  let B := TopCat.of S
  have : PreservesFiniteLimits (preExc B) := ⟨fun _ _ _ => inferInstance⟩
  let D := LocalSystem.presheaves F
  let E := (preExcN B).obj D
  let V := evalQ W
  let U := evalC W
  have h : (mapIso exc ((onNat V).obj D) k).inv ≫ (mapIso U E k).hom =
      exc.map (mapIso V D k).hom ≫ U.map (mapIso (preExc B) D k).inv := by
    have h' := swap V exc (preExc B) U (𝟙 _) D (𝟙 _) k rfl
    change (mapIso exc ((onNat V).obj D) k).inv ≫ homologyMap (𝟙 _) k ≫ (mapIso U E k).hom =
      exc.map (mapIso V D k).hom ≫ 𝟙 (U.obj ((preExc B).obj (D.homology k))) ≫
        U.map (mapIso (preExc B) D k).inv at h'
    erw [homologyMap_id,Category.id_comp,Category.id_comp] at h'
    exact h'
  let a := coefficients F
  change exc.map (mapIso V D k).hom ≫ U.map (mapIso (preExc B) D k).inv ≫
      U.map (homologyMap a k) ≫ (mapIso U F.cochainPresheaves k).inv =
    (mapIso exc ((onNat V).obj D) k).inv ≫ homologyMap ((onNat U).map a) k
  rw [← reassoc_of% h,commute_inv U a k,Iso.hom_inv_id_assoc]

end SharpPeriods.RelativeBetti.Coefficients
