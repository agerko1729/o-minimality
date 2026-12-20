module

public import PeriodGeometricGlue.Differentiation

@[expose] public section

/-!
# Flatness of the algebraic connection
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## Detecting operations by restriction to free frames
-/

section gObs

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {U : Op S} (h : Local P) (D E G : Derv U) (r : Op.ring U) (a b : Sec P U)
namespace Tile
variable (T : Tile P) (V : Region S) (i : V.U.val ≤ T.O) (k : V.U ≤ U)

def observe : Sec P U →+ T.Vec V.U.val := (T.coeff i).toLinearMap.toAddMonoidHom.comp (chop k)

theorem observe_smul : T.observe V i k (r • a) = Op.res U V.U k r • T.observe V i k a := by
  have e : chop k (r • a) = Op.res U V.U k r • chop k a :=
    (res P (show V.U.val ≤ U.val from k)).map_smulₛₗ r a
  change T.coeff i (chop k (r • a)) = _
  rw [e,map_smul]
  rfl

theorem observe_derive : T.observe V i k (derive h D a) =
    (T.system V i).apply (Op.prolong U V.U k D) (T.observe V i k a) := by
  change T.coeff i (chop k (derive h D a)) = _
  rw [derives h D a k (Op.related _ _ _ D),derived h T V i,T.coeff_diff]
  rfl
end Tile

include h in
theorem local_ext {a b : Sec P U}
    (he : ∀ (T : Tile P) (V : Region S) (i : V.U.val ≤ T.O) (k : V.U ≤ U),
      T.observe V i k a = T.observe V i k b) : a = b := by
  refine field_ext fun y hy => ?_
  obtain ⟨T,V,hv,i,k⟩ := h.at hy
  have eqn : chop k a = chop k b := (T.coeff i).injective (he T V i k)
  rw [← field_cut (show V.U.val ≤ U.val from k) a hv,eqn,field_cut _ _ hv]

end gObs

/-!
## Restriction respects the Lie algebra of vector fields
-/

section gExtend

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {U V : Op S} (k : V ≤ U) (D E G : Derv U) (r : Op.ring U)

theorem restrictions :
    Op.prolong U V k (D+E) = Op.prolong U V k D + Op.prolong U V k E ∧
    Op.prolong U V k (r • D) = Op.res U V k r • Op.prolong U V k D ∧
    ((∀ x, G x = D (E x) - E (D x)) →
      ∀ x, Op.prolong U V k G x = Op.prolong U V k D (Op.prolong U V k E x) - Op.prolong U V k E (Op.prolong U V k D x)) := by
  let A := Op.ring U
  let B := Op.ring V
  let _ := (Op.res U V k).toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun z => ((Op.res U V k).commutes z).symm
  let _ : Algebra.Etale A B := RingHom.etale_algebraMap.mp (Op.etale U V k)
  exact ⟨map_add (ApparentLattice.prolong A B) D E,map_smul (ApparentLattice.prolong A B) r D,
    ApparentLattice.prolong_bracket A B D E G⟩

end gExtend

/-!
## Flatness of the algebraic connection
-/

section gFlat

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {U : Op S} (h : Local P) (D E G : Derv U) (r : Op.ring U) (a b : Sec P U)
def partials : Sec P U →+ Sec P U where
  toFun := derive h D
  map_zero' := local_ext h fun _ _ _ _ => by simp only [Tile.observe_derive,map_zero]
  map_add' _ _ := local_ext h fun _ _ _ _ => by simp only [Tile.observe_derive,map_add]

def covariant (U : Op S) : Derv U →ₗ[Op.ring U] Sec P U →+ Sec P U where
  toFun := partials h
  map_add' D E := by
    refine AddMonoidHom.ext fun a => ?_
    change derive h (D+E) a = derive h D a + derive h E a
    refine local_ext h fun T V i k => ?_
    simp only [Tile.observe_derive,map_add,(restrictions k D E D 0).1,AddMonoidHom.add_apply]
  map_smul' r D := by
    refine AddMonoidHom.ext fun a => ?_
    change derive h (r • D) a = r • derive h D a
    refine local_ext h fun T V i k => ?_
    simp only [Tile.observe_smul,Tile.observe_derive,(restrictions k D D D r).2.1,map_smul,AddMonoidHom.smul_apply]

def connection : Connection (sheaf P) where
  affine U := {
    apply := covariant h U
    leibniz D r a := by
      change derive h D (r • a) = D r • a + r • derive h D a
      refine local_ext h fun T V i k => ?_
      simp only [map_add,Tile.observe_smul,Tile.observe_derive,(T.system V i).leibniz,Op.related U V.U k D r]
    bracket D E G he a := by
      change derive h G a = derive h D (derive h E a) - derive h E (derive h D a)
      refine local_ext h fun T V i k => ?_
      simp only [map_sub,Tile.observe_derive]
      exact (T.system V i).bracket _ _ _ ((restrictions k D E G 0).2.2 he) _ }
  res k _ _ he a := derives h _ a k he

end gFlat

end
end SharpPeriods.GeometricGlue
