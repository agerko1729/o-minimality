module

public import PeriodBoundaryCyclic.Descent
public import PeriodBoundaryMixed.Theorem

@[expose] public section

/-!
# Logarithmic Griffiths transversality extends across the puncture
-/

namespace SharpPeriods.BoundaryConnection

open Set Function Filter Topology Matrix

set_option autoImplicit false

noncomputable section

/-!
## Differentiation of an algebraic connection along a meromorphic germ
-/

section d14delta

open SharpPeriods.Lattice BoundaryLattice CurveTest CurveTest.DiscGerm HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r n:ℕ}
def delta : Derivation ℂ K K where
  toFun := euler.op
  map_add' := map_add _
  map_smul' a x := by
    rw [Algebra.smul_def,Algebra.smul_def,euler.product,DiscGerm.scalar,euler_const,zero_mul,zero_add]
    rfl
  map_one_eq_zero' := by
    change euler.op 1=0
    simpa only [map_one] using euler_const 1
  leibniz' x y := by
    change euler.op (x*y)=x*euler.op y+y*euler.op x
    rw [euler.product,mul_comm (euler.op x),add_comm]

variable {R M:Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  (F:FormalConnection.Flat R M) (w:Module.Basis (Fin r) R M)
  {u:Fin n→R} {d:Fin n→Derivation ℂ R R} (hc:Variation.Coordinates u d)
  (a:R →ₐ[ℂ] K)

def liftRow (x:M) := BoundaryFlag.rows a.toRingHom r (w.equivFun x)

theorem row (i:Fin n) (x:M) : w.equivFun (F.apply (d i) x)=
    fun j => d i (w.equivFun x j) + ∑k,w.equivFun x k * Variation.matrix F d w i k j := by
  apply w.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  conv_lhs=>rw [←w.equivFun.symm_apply_apply x]
  simp only [Module.Basis.equivFun_symm_apply,map_sum,F.leibniz,Variation.basis_system F d w i,
    Finset.smul_sum,smul_smul,Finset.sum_add_distrib,add_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

include hc in
theorem compute (x:M) :
    operator (BoundaryLattice.pull u (Variation.matrix F d w) a) (liftRow w a x)=
      ∑i,delta (a (u i)) • liftRow w a (F.apply (d i) x) := by
  have hd := AlgebraicBundle.Fields.decompose d delta a hc
  ext j
  rw [Finset.sum_apply]
  change delta (a (w.equivFun x j)) + ∑k,a (w.equivFun x k)*
    (∑i,delta (a (u i)) * a (Variation.matrix F d w i k j)) =
      ∑i,delta (a (u i))*a (w.equivFun (F.apply (d i) x) j)
  rw [hd]
  simp only [row,map_add,map_sum,map_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>mul_left_comm _ _ _

end d14delta

/-!
## The logarithmic operator on a filtered subbundle and its residue on the limit
-/

section d14low

open SharpPeriods.Lattice BoundaryLattice CurveTest CurveTest.DiscGerm HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r n:ℕ}
open BoundaryFlag (act rows)
open BoundarySpaces (Sub)
variable {A C:Sq K r} {F G:Sub K r}
def Lowers (A:Sq K r) (F G:Sub K r) := F≤G ∧ MapsTo (operator A) F G

theorem lowers {V:Set (Row K r)} (he:Submodule.span K V=F) (h:F≤G) (ht:MapsTo (operator A) V G) : Lowers A F G := by
  refine ⟨h,?_⟩
  intro x hx
  change x∈F at hx
  rw [←he] at hx
  induction hx using Submodule.span_induction with
  | mem x hx=>exact ht hx
  | zero=>rw [map_zero];exact G.zero_mem
  | add _ _ _ _ a b=>rw [map_add];exact G.add_mem a b
  | smul a x hx hv=>rw [BoundaryLattice.product];exact G.add_mem (G.smul_mem _ (h (he ▸ hx))) (G.smul_mem _ hv)

namespace Lowers
variable (h:Lowers A F G)
include h
theorem change (p:BoundaryPull.Change) : Lowers (p.apply A) (p.space F) (p.space G) := by
  refine lowers rfl (BoundaryFlag.extends_le _ _ _ h.1) ?_
  rintro _ ⟨x,hx,rfl⟩
  change operator (p.apply A) (BoundaryCyclic.move p x)∈p.space G
  rw [BoundaryCyclic.move_op]
  exact (p.space G).smul_mem _ (BoundaryFlag.maps_row _ _ (h.2 hx))

theorem gauge {U:Sq K r} (hu:IsUnit U) (he:Horizontal A C U) :
    Lowers C (act (right U hu) F) (act (right U hu) G) := by
  refine ⟨Submodule.map_mono h.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨operator A x,h.2 hx,he.commutes x⟩

theorem inside {P:Submodule O (Row K r)} (hp:(connection A).Stable P) :
    MapsTo (operator A) (P ⊓ F.restrictScalars O) (P ⊓ G.restrictScalars O) :=
  fun _ hx=>⟨hp hx.1,h.2 hx.2⟩
end Lowers

variable {H:Sq O r}
theorem Lowers.holomorphic (h:Lowers (H.map inc) F G) :
    MapsTo (BoundaryLattice.action H) (BoundaryFlag.lattice O F) (BoundaryFlag.lattice O G) := by
  intro x hx
  change embed r (BoundaryLattice.action H x)∈G
  rw [←acts]
  exact h.2 hx

theorem Lowers.residue (h:Lowers (H.map inc) F G) :
    MapsTo (H.map origin).vecMulLinear (place.limit F) (place.limit G) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h.holomorphic hx,reduces H x⟩

end d14low

/-!
## The two filtrations pulled from the regular realization
-/

section d14sec

open GeometricPeriods AlgebraicBundle AlgebraicGeometry
open HodgeWeights (Flag)
open BoundaryMixed (generic sections flagF flagW matrix Solution formal limit)
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K O)
variable {X:Schemes.Space} [Smooth X.hom] {P:Pair X} {l:ℕ} {k:ℕ→ℤ} {d:ℤ} {c:ℝ}
  (T:MixedFlags.System P l k) (D:PerversePeriods.Realization P d) (h:MixedFlags.Accepted T D)
  (J:Chart D.image.M) (a:J.ring→ₐ[ℂ] K) {B H:Flag P}
theorem algebraic (hb:B≤H) (hl:∀s∈MixedFlags.sections D.image B J.U.val,∀i,
    (D.image.F.affine J.U).apply (J.d i) s∈MixedFlags.sections D.image H J.U.val) :
    Lowers (matrix D J a) (generic D.image J a B) (generic D.image J a H) := by
  apply lowers rfl (BoundaryDensity.mono _ (Submodule.map_mono (MixedFlags.shift _ _ _ hb)))
  rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
  have hc := compute (D.image.F.affine J.U) J.frame J.coordinates a s
  change BoundaryLattice.operator _ (liftRow J.frame a s)∈generic D.image J a H
  rw [show BoundaryLattice.operator (matrix D J a) (liftRow J.frame a s)=_ from hc]
  apply Submodule.sum_mem
  intro i _
  exact (generic D.image J a H).smul_mem _ (BoundaryDensity.row_mem _ ⟨_,hl s hs i,rfl⟩)

include h
theorem hodge (p:ℤ) : Lowers (matrix D J a) (flagF T D J a (p+1)) (flagF T D J a p) :=
  algebraic D J a (BoundaryMixed.decreases T h (by omega))
    fun _ hs i=>HodgeFlags.axis D.image _ _ (h.filtered.transverse p) J hs i

theorem weight (i:Fin (l+1)) : Lowers (matrix D J a) (flagW T D J a i) (flagW T D J a i) :=
  algebraic D J a le_rfl fun _ hs j=>
    HodgeWeights.axis D.image (T.W i) ⟨fun x=>(RationalHodge.rational_iff _ _).mpr (T.rational.rational x i),h.parallel i⟩ J hs j

end d14sec

/-!
## Logarithmic Griffiths transversality extends across the puncture
-/

section d14q

open GeometricPeriods AlgebraicBundle AlgebraicGeometry
open HodgeWeights (Flag)
open BoundaryMixed (generic sections flagF flagW matrix Solution formal limit)
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K O)
variable {X:Schemes.Space} [Smooth X.hom] {P:Pair X} {l:ℕ} {k:ℕ→ℤ} {d:ℤ} {c:ℝ}
  (T:MixedFlags.System P l k) (D:PerversePeriods.Realization P d) (h:MixedFlags.Accepted T D)
  (J:Chart D.image.M) (a:J.ring→ₐ[ℂ] K) {B H:Flag P}
variable (G:RelativeBetti.DiscMonodromy.Germ J.ring) {Y:Solution D J G c}
  {e:ℕ} {he:0<e} {I:Set ℚ} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I)

/-- Sections of the saturated extension in the logarithmic frame. -/
abbrev step (B:Flag P) := BoundaryFlag.lattice O (formal D J G Q B)
def Extends (B H:Flag P) :=
  MapsTo (BoundaryLattice.action (BoundaryLattice.regular Q.B)) (step D J G Q B) (step D J G Q H) ∧
  MapsTo Q.B.vecMulLinear (limit D J G Q B) (limit D J G Q H)

theorem transfer (hb:Lowers (matrix D J G.germ) (generic D.image J G.germ B) (generic D.image J G.germ H)) :
    Extends D J G Q B H := by
  have he' := Q.equation (BoundaryPull.matches_power he (BoundaryRegular.represents G J.t (J.matrix D.image.F)))
  have ha := (hb.change (BoundaryPull.power e he)).gauge Q.unit he'
  change Lowers ((BoundaryLattice.regular Q.B).map CurveTest.DiscGerm.inc) _ _ at ha
  exact ⟨ha.holomorphic,ha.residue⟩

def Logarithmic :=
  (∀p,Extends D J G Q (T.G (p+1)) (T.G p)) ∧ (∀i,Extends D J G Q (T.W i) (T.W i))

include h in
theorem extends_flags : Logarithmic T D J G Q :=
  ⟨fun p=>transfer D J G Q (hodge T D h J _ p),fun i=>transfer D J G Q (weight T D h J _ i)⟩

end d14q

end
end SharpPeriods.BoundaryConnection
