module

public import PeriodAlgebraicBundleHorizontal
public import PeriodAlgebraicBundleInverse

@[expose] public section

/-! # The linear comparison for completed relative de Rham classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCovariant
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram AlgebraicBundleClasses
open AlgebraicBundleSmooth (data coordinates computes)
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
attribute [local instance] AlgebraicBundleSmooth.modules

abbrev model := AlgebraicBundleSmooth.model D C (terms A) (layout A) (patch A) hD (paths A (stable P))
abbrev gauss := FormalConnection.gauss (data D C A) P.degree
abbrev reduction : A.Classes P.degree →ₗ[C.ring] (terms A).H P.degree :=
  (AlgebraicBundleOrdinary.equiv (data D C A) (plain _ _) P.degree).toLinearMap.comp
    ((Embeddings.generators (data D C A)).π.induced P.degree)

def evaluation : (terms A).H P.degree →ₗ[C.ring] (Fin C.r → C.ring) where
  toFun := (model D C A hD).map (coordinates D C)
  map_add' := ((model D C A hD).map (coordinates D C)).map_add
  map_smul' := (model D C A hD).scale_apply (coordinates D C)

def sections : A.Classes P.degree →ₗ[C.ring] C.sections :=
  C.frame.equivFun.symm.toLinearMap.comp ((evaluation D C A hD).comp (reduction D C A))

theorem period (w : A.Classes P.degree) : Computes D C A w (sections D C A hD w) := by
  intro x b
  obtain ⟨v,rfl⟩ := ((source D C A).homology x).surjective b
  let V := model D C A hD
  let a := V.map (coordinates D C) (class_ A w)
  let c := D.dual (base D C x) ((source D C A).homology x v)
  rw [← D.eval]
  change c.eval (C.frame.equivFun.symm a)=_
  rw [Module.Basis.equivFun_symm_apply,c.linear C.U (AlgebraicBundleOrigin.enters _ _ x)]
  exact (Finset.sum_congr rfl fun i _ => congrArg (· * c.eval (C.frame i))
    (AlgebraicBundleClasses.read D C x (a i))).trans
    ((V.represents (coordinates D C) (class_ A w) x v).trans (AlgebraicBundleCech.value A w x v).symm)

theorem component (w : A.Classes P.degree) (i : Fin C.n) :
    (D.F.affine C.U).apply ((coordinates D C).component i) (sections D C A hD w) =
      sections D C A hD ((gauss D C A).apply ((coordinates D C).component i) w) := by
  let B := coordinates D C
  let V := model D C A hD
  apply C.frame.equivFun.injective
  change C.frame.equivFun ((D.F.affine C.U).apply (B.component i) (C.frame.equivFun.symm _)) =
    C.frame.equivFun (C.frame.equivFun.symm _)
  rw [LinearEquiv.apply_symm_apply]
  apply (computes D C i (V.map B (class_ A w))).symm.trans
  exact AlgebraicBundleHorizontal.derivative V B
    (AlgebraicBundleWitness.intrinsic B (data D C A) (plain _ _) (Embeddings.generators _) w) i

end SharpPeriods.AlgebraicBundleCovariant


end

/-! ## Compatibility with the whole algebra of differential operators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCovariant
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram AlgebraicBundleClasses
open AlgebraicBundleSmooth (data coordinates computes)
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
attribute [local instance] AlgebraicBundleSmooth.modules

theorem expand {K Y : Type} [CommRing K] [Algebra ℂ K] {n : ℕ} (B : Coframe.Coordinates ℂ K (Fin n))
    [AddCommGroup Y] [Module K Y] (F : FormalConnection.Flat K Y) (d : Derivation ℂ K K) (v : Y) :
    F.apply d v = ∑i,d (B.x i) • F.apply (B.component i) v := by
  let t : Derivation ℂ K K →ₗ[K] Y :=
    { toFun := fun u => F.apply u v
      map_add' u w := by rw [map_add, AddMonoidHom.add_apply]
      map_smul' a u := by rw [map_smul,AddMonoidHom.smul_apply,RingHom.id_apply] }
  have e := congrArg t (AlgebraicBundleInverse.Parameter.decompose B d)
  simp only [map_sum,map_smul] at e
  exact e
theorem covariant (d : Derivation ℂ C.ring C.ring) (w : A.Classes P.degree) :
    (D.F.affine C.U).apply d (sections D C A hD w) = sections D C A hD ((gauss D C A).apply d w) := by
  let B := coordinates D C
  rw [expand B _ d,expand B _ d,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (d (B.x i) • ·) (component D C A hD w i)

open AlgebraicBundleAction
def Linear (e : A.Classes P.degree →ₗ[C.ring] C.sections) :=
  ∀ p w, (Affine.lift (D.F.affine C.U)).act p (e w) = e ((Affine.lift (gauss D C A)).act p w)

theorem differential : Linear D C A (sections D C A hD) := by
  apply affine_map
  intro d a
  exact (Affine.field_eq (D.F.affine C.U) d _).trans
    ((covariant D C A hD d a).trans (congrArg (sections D C A hD) (Affine.field_eq (gauss D C A) d a).symm))

theorem smooth [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] :
    sections D C A hD = (AlgebraicBundleSmooth.sections D C A hD).toLinearMap :=
  LinearMap.ext fun w => AlgebraicBundleSmooth.separates D C A w
    (period D C A hD w) (AlgebraicBundleSmooth.period D C A hD w)

end SharpPeriods.AlgebraicBundleCovariant
