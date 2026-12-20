module

public import PeriodRelativeBettiImage.Lift
public import PeriodRelativeBettiImage.Algebraic

@[expose] public section

/-!
# Neighborhood cochains on the scheme pair as a direct image of presheaves
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Cycles.Transport HomologicalComplex
open scoped Schemes

variable {X Y S : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)

abbrev region (U : Opens (space S)) := (Opens.map (map p)).obj U

def tubeHomeo (U : Opens (space S)) : ↥(region p U) ≃ₜ (Schemes.points p f).total U where
  toFun x := ⟨(Schemes.along p x.val,x.val),x.2,rfl⟩
  invFun x := ⟨x.val.2,show Schemes.along p x.val.2 ∈ U from x.2.2.symm ▸ x.2.1⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext z.2.2 rfl)
  continuous_toFun := (((Schemes.continuous_along p).comp continuous_subtype_val).prodMk
    continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _

/-- The homeomorphism forgets the redundant base coordinate and
in the inverse direction inserts the image under p. -/
def overTubes : Opens.map (map p) ⋙ pairs (range (map f)) ≅ (family p f).tubes :=
  NatIso.ofComponents (fun U => ofHomeomorph (tubeHomeo p f U) (fun _ => Iff.rfl))
    (by intros;apply pair_ext;ext;rfl)

def tubeCochains : (family p f).cochainFamily ≅
    (Opens.map (map p)).op ⋙ localComplex (range (map f)) :=
  Functor.isoWhiskerRight (NatIso.op (overTubes p f)) (cochainFunctor ℂ)

def tubeComplex : (family p f).cochainPresheaves ≅ (directN (map p)).obj (pre (range (map f))) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => Functor.isoWhiskerRight (tubeCochains p f) (HomologicalComplex.eval Mod sh n))
    (fun i j _ => NatTrans.ext (funext fun U => ((tubeCochains p f).hom.app U).comm i j))

def tubeSheaves : (family p f).cochainSheaves ≅ (sheafN (space S)).obj
    ((directN (map p)).obj (pre (range (map f)))) :=
  (sheafN (space S)).mapIso (tubeComplex p f)

end SharpPeriods.RelativeBetti.Image
