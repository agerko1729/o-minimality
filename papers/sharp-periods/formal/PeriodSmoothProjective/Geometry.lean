module

public import PeriodSmoothProjective.Graded
public import PeriodSmoothProjective.Connection

@[expose] public section

/-!
# A Gauss–Manin diagram from a smooth projective scheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj

open scoped BigOperators

open MvPolynomial

/-!
## The constructed affine cover of Mathlib's projective scheme
-/

section Immersion

open Koszul AlgebraicGeometry CategoryTheory

namespace Cover

variable {ι K R : Type} [LinearOrder ι] [Fintype ι] [Field K] [CommRing R] [Algebra K R]
  {p : ι → R} (C : Cover K p) (𝒜 : ℕ → Submodule K R) [GradedRing 𝒜]
  (h : Proj.Standard K p 𝒜) (S : Face C.Dim)

theorem pos : 0 < (C.d+1) * S.val.card :=
  Nat.mul_pos (Nat.succ_pos _) (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr S.prop))

def spec : Spec (.of ↥(Proj.chart K C.new S)) ⟶ AlgebraicGeometry.Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (C.equiv 𝒜 h S).toRingHom) ≫
    AlgebraicGeometry.Proj.awayι 𝒜 _ (C.product_degree 𝒜 h S.val) (C.pos S)

instance : IsOpenImmersion (C.spec 𝒜 h S) := by
  have := isIso_of_equiv (C.equiv 𝒜 h S)
  unfold spec
  infer_instance

theorem opensRange : (C.spec 𝒜 h S).opensRange = AlgebraicGeometry.Proj.basicOpen 𝒜 (prodAt C.new S.val) := by
  have := isIso_of_equiv (C.equiv 𝒜 h S)
  unfold spec
  rw [Scheme.Hom.opensRange_comp_of_isIso,AlgebraicGeometry.Proj.opensRange_awayι]

theorem spec_base : C.spec 𝒜 h S ≫ structureMap 𝒜 = Spec.map (CommRingCat.ofHom (algebraMap K (Proj.chart K C.new S))) := by
  simp only [spec,structureMap,Category.assoc,AlgebraicGeometry.Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
  congr 1

theorem spec_res {T : Face C.Dim} (g : S ≤ T) :
    Spec.map (CommRingCat.ofHom (Proj.res K C.new g).toRingHom) ≫ C.spec 𝒜 h S = C.spec 𝒜 h T := by
  have hh : CommRingCat.ofHom (C.equiv 𝒜 h S).toRingHom ≫ CommRingCat.ofHom (Proj.res K C.new g).toRingHom =
      CommRingCat.ofHom (C.restriction 𝒜 h g) ≫ CommRingCat.ofHom (C.equiv 𝒜 h T).toRingHom := by
    apply CommRingCat.hom_ext
    ext x : 1
    exact (C.natural 𝒜 h g x).symm
  rw [spec,spec,← Category.assoc,← Spec.map_comp,hh,Spec.map_comp,Category.assoc,restriction,
    AlgebraicGeometry.Proj.SpecMap_awayMap_awayι]
  rfl

theorem intersections : (C.spec 𝒜 h S).opensRange =
    S.val.inf (fun i => AlgebraicGeometry.Proj.basicOpen 𝒜 (C.new i)) := by
  rw [opensRange]
  have he (V : Finset C.Dim) : AlgebraicGeometry.Proj.basicOpen 𝒜 (prodAt C.new V) =
      V.inf (fun i => AlgebraicGeometry.Proj.basicOpen 𝒜 (C.new i)) := by
    unfold prodAt
    induction V using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi,Finset.inf_insert,AlgebraicGeometry.Proj.basicOpen_mul,ih]
  exact he S.val

def affineOpenCover (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R)) :
    (AlgebraicGeometry.Proj 𝒜).AffineOpenCover where
  I₀ := C.Dim
  X i := .of (Ring K C.new i)
  f i := C.spec 𝒜 h (basic i)
  idx x := (TopologicalSpace.Opens.mem_iSup.mp ((C.covers_proj 𝒜 u g).ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (C.spec 𝒜 h (basic _)).opensRange
    rw [opensRange,prod_basic]
    exact (TopologicalSpace.Opens.mem_iSup.mp ((C.covers_proj 𝒜 u g).ge (Set.mem_univ x))).choose_spec

end Cover

end Immersion

/-!
## The smooth projective structure morphism suffices for arithmeticity
-/

section Bundle

open CategoryTheory AlgebraicGeometry SharpPeriods.Lattice Koszul

variable {ι K R : Type} [LinearOrder ι] [Fintype ι] [Field K] [CommRing R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedRing 𝒜] (p : ι → R)
    (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))
    [AlgebraicGeometry.Smooth (structureMap 𝒜)]

include u g in
omit [Fintype ι] in
theorem from_scheme : SmoothProj.Smooth K p :=
  scheme_smooth 𝒜 p (Proj.standard K p 𝒜 u g)

/-- Choose compatible coordinate charts using just the degree-one
generators and smoothness of the structural morphism. -/
def projective := chooseCover (from_scheme 𝒜 p u g)

def affineCover : (AlgebraicGeometry.Proj 𝒜).AffineOpenCover :=
  (projective 𝒜 p u g).affineOpenCover 𝒜 (Proj.standard K p 𝒜 u g) u g

def diagram := cech (from_scheme 𝒜 p u g)

theorem geometric {n : ℕ} {D : Calculus K (Fin n)} (hd : Spread.Commuting D) :
    Proper.Origin ((diagram 𝒜 p u g).connection hd) :=
  origin (from_scheme 𝒜 p u g) hd

theorem geometric_cut {n : ℕ} {D : Calculus K (Fin n)} (hd : Spread.Commuting D)
    {M : Type} [AddCommGroup M] [Module K M] {B : Descent.Connection D M}
    (s : Gauss.Subquotient ((diagram 𝒜 p u g).connection hd) B) : Proper.Origin B :=
  subquotient (from_scheme 𝒜 p u g) hd s

end Bundle

end SharpPeriods.SmoothProj
