module

public import PeriodHodgeWeights.Determinant
public import PeriodPerverseMorphisms.Dual

@[expose] public section

/-!
# Frames dual to integral quotient coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}

abbrev Flag (P : Pair S) := ∀ x,Submodule ℂ (V P x)

structure RationalFlat (W : Flag P) : Prop where
  rational : ∀ x,RationalHodge.Rational (P.lattice.carrier x) (W x)
  parallel : Hodge.Parallel P.germs (fun x v => v ∈ W x)

variable (W : Flag P)

def read (b : Fin r → Dual D.M x) : V P x →ₗ[ℂ] Vec r :=
  LinearMap.pi (fun i => (PerverseMorphisms.bidual D.F x (b i)).comp (D.identify.toDR x).toLinearMap)

abbrev Fits (b : Fin r → Dual D.M x) := Coordinates (P.lattice.carrier x) (W x) (read D b)

theorem exists_frame (hw : RationalFlat W) (x : Schemes.Point S) :
    ∃ (r : ℕ) (b : Fin r → Dual D.M x), Fits D W b := by
  obtain ⟨r,a,ha⟩ := coordinates (P.lattice.full x) (hw.rational x)
  let b (i : Fin r) := (PerverseMorphisms.bidual D.F x).symm
    ((LinearMap.proj i).comp (a.comp (D.identify.toDR x).symm.toLinearMap))
  refine ⟨r,b,?_⟩
  have he : read D b = a := by
    ext v i
    change PerverseMorphisms.bidual D.F x (b i) (D.identify.toDR x v) = a v i
    rw [show PerverseMorphisms.bidual D.F x (b i) = _ from LinearEquiv.apply_symm_apply _ _]
    exact congrArg (fun w => a w i) ((D.identify.toDR x).symm_apply_apply v)
  rwa [Fits,he]

theorem section_eq (b : Fin r → Dual D.M x) {U : S.left.Opens} (s : Γ(D.M,U)) (i : Fin r) :
    read D b (D.identify.sectionClass s x) i = (b i).eval s := by
  change D.identify.toDR x ((D.identify.toDR x).symm _) (b i) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem reads (b : Fin r → Dual D.M x) (v : V P x) (i : Fin r) :
    read D b v i = v ((D.dual x).symm (b i)) := by
  let c := (D.dual x).symm (b i)
  let f := (LinearMap.proj i).comp (read D b)
  let g : V P x →ₗ[ℂ] ℂ := LinearMap.applyₗ c
  obtain ⟨C,hx⟩ := neighborhood D.M x
  let a := (HodgeBundles.Map.Frame.basis x C.basis hx).map (D.identify.toDR x).symm
  have e : f = g := by
    refine a.ext fun j => ?_
    rw [show a j = D.identify.sectionClass (C.basis.frame le_rfl j) x by
      rw [show a j = _ from Module.Basis.map_apply ..,HodgeBundles.Map.Frame.basis_eq]; rfl]
    change read D b _ i = D.period _ x c
    rw [section_eq,← D.eval,show D.dual x c = b i from LinearEquiv.apply_symm_apply ..]
  exact LinearMap.congr_fun e v

end SharpPeriods.HodgeWeights
