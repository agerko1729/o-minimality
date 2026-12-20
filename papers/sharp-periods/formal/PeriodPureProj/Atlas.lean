module

public import PeriodPureProj.Scheme
public import PeriodPureAtlas

@[expose] public section

/-! # A geometric two-open presentation from isomorphic projective charts -/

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

def arrow := specMap e.toAlgHom ≫ enter 𝒜 p h S

instance isIso : IsIso (specMap e.toAlgHom).left := by
  have := isIso_of_equiv e.toRingEquiv
  exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)))

instance arrow_open : IsOpenImmersion (arrow 𝒜 p h S e).left :=
  inferInstanceAs (IsOpenImmersion ((specMap e.toAlgHom).left ≫ (enter 𝒜 p h S).left))

theorem onto : range (arrow 𝒜 p h S e).left = (↑(AlgebraicGeometry.Proj.basicOpen 𝒜 (prodAt p S.val)) : Set (AlgebraicGeometry.Proj 𝒜)) := by
  change (↑(((specMap e.toAlgHom).left ≫ (enter 𝒜 p h S).left).opensRange) : Set (space 𝒜).left) = _
  rw [Scheme.Hom.opensRange_comp_of_isIso,image]

theorem arrow_eq {T : Face ι} (v : S ≤ T) (z : patch p T ≃ₐ[ℂ] L) (f : B →ₐ[ℂ] L)
    (he : z.toAlgHom.comp (Proj.res ℂ p v) = f.comp e.toAlgHom) :
    specMap f ≫ arrow 𝒜 p h S e = arrow 𝒜 p h T z := by
  unfold arrow
  rw [←Category.assoc,←spec_comp,←he,spec_comp,Category.assoc,restriction]

abbrev join (i j : ι) := Sheaves.join (basic i) (basic j)
abbrev left (i j : ι) : basic i ≤ join i j := Sheaves.left ..
abbrev right (i j : ι) : basic j ≤ join i j := Sheaves.right ..

structure Charts (i j : ι) (f g : B →ₐ[ℂ] L) where
  w : patch p (basic i) ≃ₐ[ℂ] B
  e : patch p (basic j) ≃ₐ[ℂ] B
  o : patch p (join i j) ≃ₐ[ℂ] L
  l : o.toAlgHom.comp (Proj.res ℂ p (left i j)) = f.comp w.toAlgHom
  r : o.toAlgHom.comp (Proj.res ℂ p (right i j)) = g.comp e.toAlgHom

def Covered (i j : ι) := ∀ x : (space 𝒜).left,
  x ∈ AlgebraicGeometry.Proj.basicOpen 𝒜 (p i) ∨ x ∈ AlgebraicGeometry.Proj.basicOpen 𝒜 (p j)

def atlas {i j} (d : i ≠ j) (c : Covered 𝒜 p i j) {f g : B →ₐ[ℂ] L}
    (A : Charts p i j f g) : PureAtlas.Two (space 𝒜) f g where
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
