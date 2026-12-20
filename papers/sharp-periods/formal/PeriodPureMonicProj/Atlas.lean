module

public import PeriodPureMonicProj.Images
public import PeriodPureMonicProj.Cover

@[expose] public section

/-! # The two-open affine atlas of the projective scheme -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProj
open Koszul SmoothProj Schemes
variable {ι R : Type} [LinearOrder ι] [CommRing R] [Algebra ℂ R]
  (𝒜 : ℕ → Submodule ℂ R) [GradedRing 𝒜] (p : ι → R)
  (h : SharpPeriods.Proj.Standard ℂ p 𝒜) (S : Face ι)

variable {B L : Type} [CommRing B] [Algebra ℂ B] [CommRing L] [Algebra ℂ L]
  (e : patch p S ≃ₐ[ℂ] B)

variable {C:Type} [CommRing C] [Algebra ℂ C]

structure Both (i j : ι) (f : B →ₐ[ℂ] L) (g : C →ₐ[ℂ] L) where
  w : patch p (basic i) ≃ₐ[ℂ] B
  e : patch p (basic j) ≃ₐ[ℂ] C
  o : patch p (join i j) ≃ₐ[ℂ] L
  l : o.toAlgHom.comp (Proj.res ℂ p (left i j)) = f.comp w.toAlgHom
  r : o.toAlgHom.comp (Proj.res ℂ p (right i j)) = g.comp e.toAlgHom

def asymmetric {i j} (d : i ≠ j) (c : Covered 𝒜 p i j) {f : B →ₐ[ℂ] L} {g : C →ₐ[ℂ] L}
    (A : Both p i j f g) : PureDuo.Two (space 𝒜) f g where
  l := arrow 𝒜 p h _ A.w
  r := arrow 𝒜 p h _ A.e
  o := arrow 𝒜 p h _ A.o
  covered x := by
    rw [onto,onto,prod_basic,prod_basic]
    exact c x
  joint := by
    have he : prodAt p (join i j).val = p i * p j := by
      change (∏ t ∈ ({i} ∪ {j} : Finset ι),p t) = _
      rw [Finset.singleton_union,Finset.prod_pair d]
    rw [onto,onto,onto,prod_basic,prod_basic,he,AlgebraicGeometry.Proj.basicOpen_mul]
    rfl
  wl := arrow_eq _ _ _ _ _ _ _ _ A.l
  wr := arrow_eq _ _ _ _ _ _ _ _ A.r

end SharpPeriods.PureProj

namespace SharpPeriods.PureMonicProj
open Koszul Schemes PureCurve PureAdjunction PureMonic LaurentPolynomial
variable {m d : ℕ} (H : Data m d)
open SmoothProj

def wChart : PureProj.patch (p H) (basic (W d)) ≃ₐ[ℂ] H.W :=
  PureCone.identify (test H (wunit H)) H.u (PureCone.injective _ _ _) (u_inj H) (imageW H)
def eChart : PureProj.patch (p H) (basic (E d)) ≃ₐ[ℂ] H.E :=
  PureCone.identify (test H (eunit H)) H.v (PureCone.injective _ _ _) (v_inj H) (imageE H)
def jChart : PureProj.patch (p H) (J d) ≃ₐ[ℂ] H.O :=
  AlgEquiv.ofBijective _ ⟨PureCone.injective _ _ _,imageJ H⟩

theorem w_eq (z) : H.u (wChart H z) = test H (wunit H) z := by
  rw [wChart,PureCone.identify_eq]

theorem e_eq (z) : H.v (eChart H z) = test H (eunit H) z := by
  rw [eChart,PureCone.identify_eq]

theorem j_eq : (jChart H).toAlgHom = test H (units H) := AlgHom.ext fun _ => rfl

def charts : PureProj.Both (p H) (W d) (E d) H.u H.v where
  w := wChart H
  e := eChart H
  o := jChart H
  l := by
    rw [j_eq,PureCone.restrict (q H) _ (wunit H) (l d) (units H)]
    exact AlgHom.ext fun t => (w_eq H t).symm
  r := by
    rw [j_eq,PureCone.restrict (q H) _ (eunit H) (r d) (units H)]
    exact AlgHom.ext fun t => (e_eq H t).symm

def atlas : PureDuo.Two (scheme H) H.u H.v :=
  PureProj.asymmetric (grading H) (p H) (standard H) (distinct H.positive) (covered H) (charts H)

end SharpPeriods.PureMonicProj
