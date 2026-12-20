module

public import PeriodDeligneLineBetti.Resolution

@[expose] public section

/-! # The absolute comparison over a point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBetti

open AlgebraicBundleDiagram AlgebraicBundleBase
variable {G : Diagram.Shape} (S : Rings ℂ G)

def absolute : Morphism (AlgHom.id ℂ ℂ) S S.abs where
  map _ := AlgHom.id ℂ _
  base i b := (@IsScalarTower.algebraMap_apply ℂ ℂ (S.R i) _ _ _ _ (S.base i) (S.complex i) (S.tower i) b).symm
  square _ _ _ _ := rfl

theorem absolute_bijective (k) : Bijective ((absolute S).coho k) := by
  cases S
  rename_i R r a b h f e
  have u : a=b := funext fun i => Algebra.algebra_ext _ _
    (@IsScalarTower.algebraMap_apply ℂ ℂ (R i) _ _ _ _ (b i) (a i) (h i))
  subst b
  let S' : Rings ℂ G := @Rings.mk ℂ _ _ G R r a a h f e
  have he : (absolute S').coho k = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (absolute S').rel.h v.val=v.val
    obtain ⟨z,hz⟩ := S'.rel.onto v.val
    rw [← hz]
    refine congrArg S'.rel.cls (Subtype.ext ?_)
    funext i n
    exact @DeRham.pull_id ℂ _ _ _ (a i) _ _
  change Bijective ((absolute S').coho k)
  rw [he];exact bijective_id

def abs (k) : S.H k ≃ₗ[ℂ] S.abs.H k := LinearEquiv.ofBijective _ (absolute_bijective S k)

end SharpPeriods.DeligneLineBetti


end

/-! ## The perfect integral pairing on the geometric relative line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBetti
open Topology DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {n m : ℕ} (P : Poles ℂ n)
open AlgebraicBundleDiagram
variable {P} (M : Marks P m)

abbrev pair := MarkedLine.pair P.a M.b
abbrev H (k : ℕ) := RelativeBetti.Cohomology (pair M) k
abbrev L (k : ℕ) := RelativeBetti.lattice (pair M) k

local instance ordinary (i) : @Algebra.Smooth ℂ _ ((D M).R i) _ ((D M).complex i) := by
  fin_cases i
  · exact P.smooth
  exact (inferInstance : Algebra.Smooth ℂ (Marks.Ring ℂ m))

def E : (D M).Presentation := fun i => by
  letI := (D M).complex i
  have := ordinary M i
  exact AffineRings.affine ((D M).R i)

def perfect (A : (D M).Presentation) (k : ℕ) : (D M).H k ≃ₗ[ℂ] H M k :=
  ((abs (D M) k).trans (LinearEquiv.ofBijective ((D M).pair A k) (@Rings.perfect _ _ _ _ (D M) A k (ordinary M)))).trans
    (resolution M k).linear.symm.dualMap

theorem evaluates (A : (D M).Presentation) (k : ℕ) (x : (D M).H k) (z : (D M).space.Betti k) :
    perfect M A k x ((resolution M k).linear z) = (D M).pair A k (abs (D M) k x) z := by
  change (D M).pair A k (abs (D M) k x) ((resolution M k).linear.symm ((resolution M k).linear z)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem classOf_bijective :
    Bijective (fun v : V ℂ m n => classOf M (Marks.normal v)) := bijective M

def linear : V ℂ m n ≃ₗ[ℂ] (D M).H 1 :=
  LinearEquiv.ofBijective ((classOf M).comp Marks.normal) (classOf_bijective M)

def comparison (A : (D M).Presentation) := (linear M).trans (perfect M A 1)

theorem other {k} (h : k≠1) (x : H M k) : x=0 := by
  obtain ⟨v,rfl⟩ := (perfect M (E M) k).surjective x
  have e : v=0 := by
    apply Subtype.ext
    exact (DeligneLine.other M h).le v.prop
  rw [e,LinearEquiv.map_zero]

end SharpPeriods.DeligneLineBetti


end

/-! ## The integral lattice of the marked pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBetti
open Topology DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {n m : ℕ} (P : Poles ℂ n)
open AlgebraicBundleDiagram
variable {P} (M : Marks P m)

open RelativeBetti RelativeBetti.IntegralChains

theorem finite_points {R : Type} [CommRing R] [Algebra ℂ R] (e : Emb R) : FiniteType (Pt R) := by
  let g := (AlgebraicBundleSheet.frame e)
  have h := AlgebraicBundleSheet.full e
  unfold Cochains.Describes at h
  rw [image_univ] at h
  exact FiniteType.homeo (semialgebraic h) g.embedding.toHomeomorph.symm

instance finite (k : ℕ) : Module.Finite ℤ (HZ (pair M) k) := by
  have u : FiniteType (Pt P.Ring) := finite_points (E M 0)
  have v : FiniteType (Pt (Marks.Ring ℂ m)) := finite_points (E M 1)
  let f := (embedding M).toHomeomorph.trans ((homeo P).subtype (corresponds M))
  exact finite_pair (pair M) (u.homeo (homeo P)) (v.homeo f) k

theorem full (k : ℕ) : Hodge.Full (L M k) := RelativeBetti.full _ _

structure Claims : Prop where
  geometric : ∀{n m} {P : Poles ℂ n} (M : Marks P m) (k : ℕ),
    Hyperdescent.Pair.Resolves (X:=TopCat.of (MarkedLine.Line P.a))
      (D M).space (MarkedLine.marks P.a M.b) (target M) k
  betti : ∀{n m} {P : Poles ℂ n} (M : Marks P m) (A : (D M).Presentation) (k : ℕ)
    (x : (D M).H k) (z : (D M).space.Betti k),
    perfect M A k x ((resolution M k).linear z) = (D M).pair A k (abs (D M) k x) z
  lattice : ∀{n m} {P : Poles ℂ n} (M : Marks P m) (k : ℕ),Hodge.Full (L M k)
  basis : ∀{n m} {P : Poles ℂ n} (M : Marks P m) (A : (D M).Presentation),
    Bijective (comparison M A)
  vanished : ∀{n m} {P : Poles ℂ n} (M : Marks P m) {k},k≠1 → ∀x:H M k,x=0

theorem verified : Claims where
  geometric := resolution
  betti := evaluates
  lattice := full
  basis := fun M A => (comparison M A).bijective
  vanished := other

end SharpPeriods.DeligneLineBetti
