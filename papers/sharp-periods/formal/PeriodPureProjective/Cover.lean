module

public import PeriodPureCoordinates
public import PeriodPureProj.Scheme

@[expose] public section

/-! # Affine intersections on a standard projective scheme with ordered coordinates. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProjective
open Schemes Koszul SmoothProj
variable {m : ℕ}

variable {R : Type} [CommRing R] [Algebra ℂ R] (p : Fin m → R)
  (𝒜 : ℕ → Submodule ℂ R) [GradedRing 𝒜]
  (h : SharpPeriods.Proj.Standard ℂ p 𝒜)
  (u : ∀i,p i∈𝒜 1) (g : Surjective (MvPolynomial.aeval p : MvPolynomial (Fin m) ℂ →ₐ[ℂ] R))

abbrev chart (s : Face (Fin m)) := PureProj.patch p s
abbrev ring (s : Face (Fin m)) : CommRing (chart p s) := inferInstance
abbrev alg (s : Face (Fin m)) : Algebra ℂ (chart p s) := inferInstance
abbrev tower (s : Face (Fin m)) : IsScalarTower ℂ ℂ (chart p s) := inferInstance
attribute [local instance] ring alg tower
abbrev restrict : PureCoordinates.Restrict ℂ (chart p) := fun {s t} b => Proj.res ℂ p (S:=s) (T:=t) b
abbrev openSet (i : Fin m) := AlgebraicGeometry.Proj.basicOpen 𝒜 (p i)

theorem opens (s : Finset (Fin m)) (x : (PureProj.space 𝒜).left) :
    x∈AlgebraicGeometry.Proj.basicOpen 𝒜 (prodAt p s) ↔ ∀i∈s,x∈openSet p 𝒜 i := by
  induction s using Finset.induction_on with
  | empty => simp [prodAt,AlgebraicGeometry.Proj.basicOpen_one]
  | @insert a s ha ih =>
    rw [show prodAt p (insert a s) = p a * prodAt p s from Finset.prod_insert ha,
      AlgebraicGeometry.Proj.basicOpen_mul,Finset.forall_mem_insert]
    exact and_congr_right fun _ => ih

def coordinate (i : Fin m) : Schemes.Chart (PureProj.space 𝒜) :=
  ⟨.of (chart p (basic i)),PureProj.enter 𝒜 p h (basic i)⟩

theorem support (i : Fin m) : (coordinate p 𝒜 h i).support =
    (↑(openSet p 𝒜 i) : Set (AlgebraicGeometry.Proj 𝒜)) := by
  change (↑((PureProj.enter 𝒜 p h (basic i)).left.opensRange) : Set (PureProj.space 𝒜).left) = _
  rw [PureProj.image,prod_basic]

def cover : Schemes.Cover (PureProj.space 𝒜) m where
  chart := coordinate p 𝒜 h
  covers x := by
    have e := SmoothProj.original_cover p 𝒜 u g
    have v : x∈⨆i,AlgebraicGeometry.Proj.basicOpen 𝒜 (p i) := by rw [e];trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp v
    exact ⟨i,by rw [support];exact hi⟩

def atlas : PureCoordinates.Atlas (chart p) (restrict p) (cover p 𝒜 h u g) where
  enter := PureProj.enter 𝒜 p h
  range_eq s := by
    change (↑((PureProj.enter 𝒜 p h s).left.opensRange) : Set (PureProj.space 𝒜).left) = _
    rw [PureProj.image,PureCoordinates.names]
    ext x
    change x∈AlgebraicGeometry.Proj.basicOpen 𝒜 (prodAt p s.val) ↔
      x∈(cover p 𝒜 h u g).sectionAt s.val
    rw [opens,Schemes.Cover.mem_section]
    simp only [cover,support]
    rfl
  compatible k := PureProj.restriction _ _ _ _ k
end SharpPeriods.PureProjective
