module

public import PeriodBoundaryCrossings.Theorem

@[expose] public section

/-!
# Algebraic comparison on a Zariski overlap of the base and boundary frames
-/

namespace SharpPeriods.BoundaryOverlap

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryCrossings

set_option autoImplicit false

noncomputable section

/-!
## Pulling an algebraic change of differential frame along a meromorphic point
-/

section d26der

open SharpPeriods.Lattice
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryConnection (delta)
open BoundaryFlag (rows)
open BoundaryDensity (Modules)
variable {R L:Type}[CommRing R][CommRing L][Algebra ℂ R][Algebra ℂ L]{n r s m t:ℕ}

variable (z:Fin t→L) (d:Fin t→Derivation ℂ L L) (a:L→ₐ[ℂ]K)
def along (u:Fin n→L) (Y:Fin n→Sq L r) (v:Derivation ℂ L L) :=
  ∑i,v (u i) • Y i

theorem combine (h:Variation.Coordinates z d) (u:Fin n→L) (Y:Fin n→Sq L r) :
    BoundaryLattice.pull u Y a=∑j,delta (a (z j)) • (along u Y (d j)).map a := by
  have ht := AlgebraicBundle.Fields.decompose d delta a h
  ext b c
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,along,smul_eq_mul,map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change delta (a (u i)) * a (Y i b c)=_
  rw [ht,Finset.sum_mul]
  simp only [mul_assoc]

theorem chain (h:Variation.Coordinates z d) (U:Rect L r s) :
    (U.map a).map euler.op = ∑j,delta (a (z j)) • ((U.map (d j)).map a) := by
  ext b c
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
  exact AlgebraicBundle.Fields.decompose d delta a h _

theorem equation (hc:Variation.Coordinates z d) (u:Fin n→L) (Y:Fin n→Sq L r) (v:Fin m→L)
    (Z:Fin m→Sq L s) (U:Rect L r s)
    (h:∀j,U.map (d j)+U*along v Z (d j)=along u Y (d j)*U) :
    Horizontal (BoundaryLattice.pull u Y a) (BoundaryLattice.pull v Z a) (U.map a) := by
  rw [Horizontal,chain z d a hc,combine z d a hc,combine z d a hc,Matrix.mul_sum,Matrix.sum_mul,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul,Matrix.smul_mul,←smul_add,←Matrix.map_mul,←Matrix.map_add _ (map_add _),h,Matrix.map_mul]

variable (f:R→ₐ[ℂ]L)
theorem compose (u:Fin n→R) (Y:Fin n→Sq R r) :
    BoundaryLattice.pull (f ∘ u) (fun i=>(Y i).map f) a=BoundaryLattice.pull u Y (a.comp f) := rfl

theorem expand (S:System R n r) (b:Fin n→L) (hb:∀i,b i*f (S.den i)=1) :
    BoundaryLattice.pull (f ∘ S.u) (fun i=>b i • (S.C i).map f) a=S.matrix (a.comp f) := by
  ext u v
  rw [System.matrix,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have ht : a (b i)*a (f (S.den i))=1 := by rw [←map_mul,hb,map_one]
  simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,map_mul,Function.comp_apply,System.rate,
    AlgHom.comp_apply,div_eq_mul_inv,mul_assoc,eq_inv_of_mul_eq_one_left ht]

end d26der

/-!
## Algebraic generators and their meromorphic fibers
-/

section d26map

open SharpPeriods.Lattice
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryConnection (delta)
open BoundaryFlag (rows)
open BoundaryDensity (Modules)
variable {R L:Type}[CommRing R][CommRing L][Algebra ℂ R][Algebra ℂ L]{n r s m t:ℕ}

abbrev base (f:R→+*L) (P:Modules R r) := Submodule.span L (rows f r '' (P:Set _))

omit [Algebra ℂ R] [Algebra ℂ L] in
theorem base_comp (f:R→+*L) (P:Modules R r) {H:Type} [CommRing H] (g:L→+*H) :
    base g (base f P)=base (g.comp f) P := by
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x,hx,rfl⟩
    have h : base f P≤(base (g.comp f) P).comap (rows g r) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      exact Submodule.subset_span ⟨u,hu,rfl⟩
    exact h hx
  rintro _ ⟨u,hu,rfl⟩
  exact Submodule.subset_span ⟨_,Submodule.subset_span ⟨u,hu,rfl⟩,rfl⟩

omit [Algebra ℂ R] [Algebra ℂ L] in
theorem map_along (f:R→+*L) (P:Modules R r) (U:Rect R r s) :
    base f (P.map U.vecMulLinear)=(base f P).map (U.map f).vecMulLinear := by
  rw [base,base,Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,(rows_vec f y U).symm⟩
  rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨_,⟨y,hy,rfl⟩,rows_vec f y U⟩

def iso {U:Rect L s r}{V:Rect L r s} (hU:U*V=1) (hV:V*U=1) (a:L→ₐ[ℂ]K) :
    Row K s≃ₗ[K]Row K r where
  __ := (U.map a).vecMulLinear
  invFun := (V.map a).vecMulLinear
  left_inv x := by
    change (x ᵥ* U.map a) ᵥ* V.map a=x
    rw [vecMul_vecMul,←Matrix.map_mul,hU,Matrix.map_one _ (map_zero _) (map_one _),vecMul_one]
  right_inv x := by
    change (x ᵥ* V.map a) ᵥ* U.map a=x
    rw [vecMul_vecMul,←Matrix.map_mul,hV,Matrix.map_one _ (map_zero _) (map_one _),vecMul_one]

end d26map

/-!
## Algebraic comparison on a Zariski overlap of the base and boundary frames
-/

section d26gauge

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)


open BoundaryV (Specializable N Gr induced index)

open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)


variable {R:Type}[CommRing R][Algebra ℂ R][IsDomain R]{n r e:ℕ}[NeZero e]
  (M:Model R n r l)

variable {L:Type}[CommRing L][Algebra ℂ L](f:R→ₐ[ℂ]L)(g:J.ring→ₐ[ℂ]L)

structure Algebraic where
  t : ℕ
  z : Fin t→L
  d : Fin t→Derivation ℂ L L
  coords : Variation.Coordinates z d
  inv : Fin n→L
  unit : ∀i,inv i*f (M.den i)=1
  U : Rect L J.r r
  V : Rect L r J.r
  left : U*V=1
  right : V*U=1
  flat : ∀i,U.map (d i) + U*along (f ∘ M.u) (fun j=>inv j • (M.C j).map f) (d i) =
    along (g ∘ J.t) (fun j=>(J.matrix D.image.F j).map g) (d i)*U
  F : ∀j,(base g.toRingHom (BoundaryMixed.F T D J j)).map U.vecMulLinear=base f.toRingHom (M.F j)
  W : ∀i,(base g.toRingHom (BoundaryMixed.W T D J i)).map U.vecMulLinear=base f.toRingHom (M.W i)

namespace Algebraic
variable {T D J M f g} (H:Algebraic T D J M f g) (b:L→ₐ[ℂ] K)

theorem subspaces (I:BoundaryDensity.Modules J.ring J.r) (B:BoundaryDensity.Modules R r)
    (ht:(base g.toRingHom I).map H.U.vecMulLinear=base f.toRingHom B) :
    (fiber (b.comp g).toRingHom I).map (iso H.left H.right b).toLinearMap=fiber (b.comp f).toRingHom B := by
  change (base (b.toRingHom.comp g.toRingHom) I).map (H.U.map b.toRingHom).vecMulLinear=base (b.toRingHom.comp f.toRingHom) B
  rw [←base_comp,←map_along,ht,base_comp]

theorem connection : Horizontal (matrix D J (b.comp g)) (M.matrix (b.comp f)) (H.U.map b) := by
  have ht := equation _ _ b H.coords _ _ _ _ H.U H.flat
  rw [compose,expand _ _ _ _ H.unit] at ht
  exact ht
def gauge : M.Gauge (b.comp f) (matrix D J (b.comp g)) (flagF T D J (b.comp g)) (flagW T D J (b.comp g)) :=
  ⟨iso H.left H.right b,(H.connection b).commutes,fun j=>H.subspaces b _ _ (H.F j),fun i=>H.subspaces b _ _ (H.W i)⟩
include H in
theorem compare : Nonempty (BoundaryCrossings.Matches T D J (b.comp g) M (b.comp f) 1) :=
  M.single _ _ _ _ (H.gauge b)
end Algebraic

end d26gauge

end
end SharpPeriods.BoundaryOverlap
