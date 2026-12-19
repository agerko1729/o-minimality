module

public import PeriodSchemePeriods.CoverMap
public import PeriodSchemes.Atlas
public import PeriodBaseChange.Characters

@[expose] public section

/-!
# Automatic maps of the affine intersection diagrams
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

namespace CoverMap

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space}
  {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z m} {u : K →ₐ[ℂ] L}
  (h : CoverMap p f C q g D u) (A : Regions C f) (B : Regions D g)
  (i j : Cech.Index m)

def ring : (A i).ring →ₐ[ℂ] (B i).ring := algebraMapOf (h.lift A B i)

theorem ring_base :
    (h.ring A B i).comp (A.base p i) = (B.base q i).comp u := by
  apply spec_inj
  simp only [spec_comp,ring,Regions.base,spec_recover]
  exact h.lift_base A B i

theorem ring_comm (hle : AlgebraicPairs.Le i j) :
    (h.ring A B j).comp (A.restriction i j hle) = (B.restriction i j hle).comp (h.ring A B i) := by
  apply spec_inj
  simp only [spec_comp,ring,Regions.restriction,spec_recover]
  exact h.lift_arrow A B i j hle

/-- The entire map of intersection rings comes from the
universal affine charts, including the base square. -/
def algebraic : RelativeBase.Arrow u (A.covering p) (B.covering q) where
  atNode i := ⟨(h.ring A B i).toRingHom,fun r => DFunLike.congr_fun (h.ring_base A B i) r⟩
  along _ := by exact bot_le
  comm i j e := congrArg AlgHom.toRingHom (h.ring_comm A B i j e)

theorem points (x : (B.covering q).points i) :
    (A.chart p i ((h.algebraic A B).point i x)) = along h.proj (B.chart q i x) := by
  let y : Character (B i).ring := x.val
  change specMap (y.comp (h.ring A B i)) ≫ (A i).into = (specMap y ≫ (B i).into) ≫ h.proj
  rw [spec_comp,ring,spec_recover,Category.assoc,Category.assoc,lift_fac]

end CoverMap
end SharpPeriods.Schemes
