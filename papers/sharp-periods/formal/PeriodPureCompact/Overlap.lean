module

public import PeriodPureCompact.Box
public import PeriodProj.Geometric
public import PeriodPureProj.Atlas

@[expose] public section

/-! # Lifting characters and changing a nonvanishing homogeneous coordinate. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry Topology
open scoped Classical
namespace SharpPeriods.PureCompact
open Schemes Koszul SmoothProj
open scoped AffineRings
variable {m : ℕ}

variable {R : Type} [CommRing R] [Algebra ℂ R] (p : Fin m → R) (i j : Fin m)

theorem lift {L : Type} [CommRing L] [Algebra ℂ L] (f : R →ₐ[ℂ] L)
    (a : R) (e : Localization.Localizes f (Submonoid.powers a))
    (x : Character R) (h : x a ≠ 0) : ∃y : Character L,y.comp f = x := by
  let _ := Localization.action f
  have : IsScalarTower ℂ R L := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  have : IsLocalization.Away a L := e
  have u := isUnit_iff_ne_zero.mpr h
  exact ⟨IsLocalization.Away.liftAlgHom a u,AlgHom.ext (IsLocalization.Away.lift_eq a u)⟩

abbrev Chart := PureProj.patch p (basic i)
abbrev coord := Proj.frac ℂ p (basic i) j i (at_basic i)
theorem pivot : Sheaves.pivot (basic i)=i := Finset.mem_singleton.mp (Sheaves.pivot_mem (basic i))

theorem generated : Surjective (MvPolynomial.aeval (coord p i) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Chart p i) := by
  let f : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Chart p i := MvPolynomial.aeval (coord p i)
  intro x
  have e : x∈f.range := by
    refine Proj.induction ℂ p (basic i) (P:=fun x => x∈f.range) (fun a b hb => ?_)
      (fun _ => f.range.algebraMap_mem _) (fun _ _ => f.range.add_mem) (fun _ _ => f.range.mul_mem) x
    have t : b=i := Finset.mem_singleton.mp hb
    subst b
    exact ⟨MvPolynomial.X a,MvPolynomial.aeval_X (R:=ℂ) (coord p i) a⟩
  exact e

theorem factor : (Proj.atlas ℂ p).factor (basic i) (basic j) = coord p i j := by
  change ∏k∈({j}:Finset (Fin m)),Proj.affine ℂ p (basic i) k = _
  rw [Finset.prod_singleton,Proj.affine]
  simp only [pivot]

abbrev west := Proj.res ℂ p (PureProj.left i j)
abbrev east := Proj.res ℂ p (PureProj.right i j)
theorem extension (x : Character (Chart p i)) (h : x (coord p i j)≠0) :
    ∃z : Character (PureProj.patch p (PureProj.join i j)),z.comp (west p i j) = x := by
  have e := SharpPeriods.Proj.overlap (Proj.atlas ℂ p) (Proj.localized ℂ p) (basic i) (basic j)
  rw [factor] at e
  exact lift (west p i j) _ e x h

theorem ratio (k : Fin m) : east p i j (coord p j k) * west p i j (coord p i j) =
    west p i j (coord p i k) := by
  simp only [east,west,coord,Proj.res_frac,Proj.frac_mul]
end SharpPeriods.PureCompact
