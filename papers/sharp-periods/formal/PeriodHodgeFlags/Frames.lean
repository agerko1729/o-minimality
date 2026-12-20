module

public import PeriodHodgeFlags.Graphs
public import PeriodHodgeFlags.Specialization

@[expose] public section

/-!
# Fiber frames of an algebraic subbundle
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle HodgeBundles HodgeComparison MixedInverseImage
open scoped AffineRings
variable {S : Schemes.Space} {M : S.left.Modules} (H : Fibers M) (C : Chart M)
variable (A : Part M) (E : AlgebraicBundle.Frame.Basis A.N C.U.val)

abbrev field (A : Part M) : Fibers M := fun x => (Map.fiber A.i x).range

abbrev sections (i : Fin E.r) := Map.app A.i C.U.val (E.frame le_rfl i)

theorem values (x : Schemes.Point S) (h : x ∈ Op.locus C.U) :
    (fun i => sectionValue (sections C A E i) x) =
    Map.fiber A.i x ∘ Map.Frame.basis x E h := by
  funext i
  rw [comp_apply,Map.Frame.basis_eq,Map.section_fiber]

def algebraicFrame : Frame (field A) C E.r where
  b x _ i := sectionValue (sections C A E i) x
  independent x h := by
    rw [values C A E x h]
    exact (Map.Frame.basis x E h).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (A.split.injective A.i x))
  spans x h := by
    rw [values C A E x h,span,range_comp,← Submodule.map_span,Module.Basis.span_eq,Submodule.map_top]

def entries (f : Fin E.r → Fin C.r) : Matrix (Fin E.r) (Fin E.r) C.ring :=
  fun i j => C.frame.equivFun (sections C A E i) (f j)

theorem algebraic_eq (y : RationalEtale.Pt C.ring) (f : Fin E.r → Fin C.r) :
    (algebraicFrame C A E).coordinates y f = y (entries C A E f).det := by
  let x := Op.point C.U y
  have hx : x ∈ Op.locus C.U := Op.mem ..
  have he (a : C.ring) : MixedStalks.scalar x hx a = y a :=
    (Stalk.char_germ x C.U hx a).trans (RationalMorphism.value C.U y a)
  change (matrix (Map.Frame.basis x C.basis hx) (fun i => sectionValue (sections C A E i) x) f).det =
    y.toRingHom (entries C A E f).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [matrix_eq]
  exact (coefficients C le_rfl hx _ _).trans (he _)

end SharpPeriods.HodgeFlags
