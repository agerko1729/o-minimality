module

public import PeriodSchemes.Restrictions
public import PeriodAlgebraicPairs.Charts

@[expose] public section

/-!
# The contravariant diagram of coordinate rings over an arbitrary affine base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cech (Index setAt)

namespace Regions

variable {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
  (T : Regions C f) {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K)

def base (i : Index m) : K →ₐ[ℂ] (T i).ring := algebraMapOf ((T i).into ≫ p)

def restriction (i j : Index m) (h : setAt i ⊆ setAt j) : (T i).ring →ₐ[ℂ] (T j).ring :=
  algebraMapOf (T.arrow i j h)

theorem over_base (i j : Index m) (h : setAt i ⊆ setAt j) :
    (T.restriction i j h).comp (T.base p i) = T.base p j := by
  apply spec_inj
  rw [spec_comp,restriction,base,base,spec_recover,spec_recover,spec_recover,← Category.assoc,T.arrow_fac]

theorem restrict_id (i : Index m) : T.restriction i i le_rfl = AlgHom.id ℂ _ := by
  apply spec_inj
  rw [restriction,spec_recover,T.arrow_id,spec_id]

theorem restrict_comp (i j l : Index m) (h : setAt i ⊆ setAt j) (k : setAt j ⊆ setAt l) :
    (T.restriction j l k).comp (T.restriction i j h) = T.restriction i l (le_trans h k) := by
  apply spec_inj
  simpa only [spec_comp,restriction,spec_recover] using T.arrow_comp i j l h k

/-- Rings of the intersections themselves. A polynomial
ambient presentation can be taken after constructing these
restrictions. -/
def covering : AlgebraicPairs.Covering m K :=
  letI alg (i : Index m) : Algebra K (T i).ring := (T.base p i).toRingHom.toAlgebra
  { ring i := (T i).ring
    alg := alg
    ideal _ := ⊥
    restrict i j h := {
      toRingHom := (T.restriction i j h).toRingHom
      commutes' := fun b => DFunLike.congr_fun (T.over_base p i j h) b }
    id i := AlgHom.ext (fun a => DFunLike.congr_fun (T.restrict_id i) a)
    comp i j l h k := AlgHom.ext (fun a => DFunLike.congr_fun (T.restrict_comp i j l h k) a)
    along _ _ _ := bot_le }

instance complex (i : Index m) : Algebra ℂ ((T.covering p).ring i) := (T i).algebra

instance tower (i : Index m) : IsScalarTower ℂ K ((T.covering p).ring i) :=
  IsScalarTower.of_algebraMap_eq (fun b => ((T.base p i).commutes b).symm)

instance finite (i : Index m) : Algebra.FiniteType ℂ ((T.covering p).ring i) := (T i).finiteType

instance relativeFinite (i : Index m) : Algebra.FiniteType K ((T.covering p).ring i) :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℂ K _

end Regions
end SharpPeriods.Schemes
