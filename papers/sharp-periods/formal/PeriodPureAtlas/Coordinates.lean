module

public import PeriodPureAtlas.Cover

@[expose] public section

/-! # The restriction squares for the two actual affine coordinates -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureAtlas
open Schemes

open PureSpan
variable {X Y : Space} {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]

variable {C : Cover X 2} {b : Y ⟶ X} (T : Regions C b) (p : X ⟶ affine ℂ)

abbrev Isom {K : Type} [CommRing K] (B : AlgebraicPairs.Covering 2 K) (i : I)
    (R : Type) [CommRing R] [Algebra K R] := B.ring i ≃ₐ[K] R

/-- Over the point the algebra structure given by the family
map coincides with the region's complex algebra structure. -/
def fromPoint (i) (e : (T i).ring ≃ₐ[ℂ] R) : Isom (T.covering p) i R :=
  letI := (T.covering p).alg i
  { e.toRingEquiv with
    commutes' a := by
      change e (T.base p i a) = _
      have h := (T.base p i).commutes a
      change T.base p i a = _ at h
      rw [h,e.commutes] }

theorem square {i j} (e : (T i).ring ≃ₐ[ℂ] R) (z : (T j).ring ≃ₐ[ℂ] L)
    (h : AlgebraicPairs.Le i j) (f : R →ₐ[ℂ] L)
    (a : specMap f ≫ specMap e.toAlgHom ≫ (T i).into = specMap z.toAlgHom ≫ (T j).into) :
    z.toAlgHom.comp (T.restriction i j h) = f.comp e.toAlgHom := by
  apply spec_inj
  apply T.inject i
  rw [spec_comp,spec_comp,Regions.restriction,spec_recover,Category.assoc,Category.assoc,T.arrow_fac,a]

namespace Two
variable {f g : R →ₐ[ℂ] L} (A : Two X f g) [IsEmpty Y.left] (U : Regions A.cover b)

def charts : PureSpan.Charts (U.covering p) f g := by
  let w := coordinates (U west) A.l (by simp [Schemes.relative]) A.w_range
  let e := coordinates (U east) A.r (by simp [Schemes.relative]) A.e_range
  let j := coordinates (U PureSpan.joint) A.o (by simp [Schemes.relative]) A.j_range
  have hw : specMap w.toAlgHom ≫ (U west).into = A.l := coordinates_eq ..
  have he : specMap e.toAlgHom ≫ (U east).into = A.r := coordinates_eq ..
  have hj : specMap j.toAlgHom ≫ (U PureSpan.joint).into = A.o := coordinates_eq ..
  refine ⟨fromPoint U p _ w,fromPoint U p _ e,fromPoint U p _ j,?_,?_,absolute U p⟩
  · have eq := DFunLike.congr_fun (square U w j wj_le f (by rw [hw,hj,A.wl]))
    let _ := (U.covering p).alg west
    exact AlgHom.ext fun a => eq a
  have eq := DFunLike.congr_fun (square U e j ej_le g (by rw [he,hj,A.wr]))
  let _ := (U.covering p).alg east
  exact AlgHom.ext fun a => eq a

end Two
end SharpPeriods.PureAtlas
