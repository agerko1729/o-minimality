module

public import PeriodPureActions.Glue

@[expose] public section

/-! # Pullback of filtered cycles in affine coordinates -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded


variable {m : ℕ} {K R S : Type} [CommRing K] [CommRing R] [CommRing S] [Algebra ℂ K]
    [Algebra K R] [Algebra K S] {A B : AlgebraicPairs.Covering m K}
    (f : RelativeBase.Arrow (AlgHom.id ℂ K) A B) (i : Cech.Index m)

def atNode : A.ring i →ₐ[K] B.ring i :=
  { (f.atNode i).map with commutes' := (f.atNode i).base }

theorem pull_at (n : ℕ) (z) : (f.atNode i).pull n z = DeRham.pull (atNode f i) n z :=
  ((f.atNode i).pull_congr (RelativeBase.Lift.fixed (atNode f i)) rfl z).trans
    (RelativeBase.Lift.fixed_pull _ z)

abbrev coord (A : AlgebraicPairs.Covering m K) (i : Cech.Index m) (R : Type) [CommRing R] [Algebra K R] :=
  A.ring i ≃ₐ[K] R

abbrev form (x : coord A i R) := PureSpan.pullIso x

theorem pull_coord (x : coord A i R) (y : coord B i S) (t : R →ₐ[K] S)
    (h : ∀ z,y ((f.atNode i).map z) = t (x z)) (n : ℕ) (z) :
    form i y n ((f.atNode i).pull n z) = DeRham.pull t n (form i x n z) := by
  have a : y.toAlgHom.comp (atNode f i) = t.comp x.toAlgHom := AlgHom.ext h
  rw [pull_at]
  change DeRham.pull _ _ _ = DeRham.pull _ _ (DeRham.pull _ _ _)
  rw [←DeRham.pull_comp,a,DeRham.pull_comp]

def Square (x : coord A i R) (y : coord B i S) (t : R →ₐ[K] S) := ∀z,y ((f.atNode i).map z) = t (x z)

end SharpPeriods.PureActions
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded

open Schemes PureAtlas PureHyperScheme
variable {X Y : Space} {R A : Type} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {u v : R →ₐ[ℂ] A} (F : Two X u v)
variable {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    {w e : B →ₐ[ℂ] C} (G : Two Y w e)
variable {X' Y' : Space} {p : X ⟶ affine ℂ} {q : Y ⟶ affine ℂ}
  {a : X' ⟶ X} {b : Y' ⟶ Y} (s : CoverMap q b G.cover p a F.cover (AlgHom.id ℂ ℂ))
  (T : Regions G.cover b) (U : Regions F.cover a)

theorem square {L K : Type} [CommRing L] [CommRing K] [Algebra ℂ L] [Algebra ℂ K]
    (i : Cech.Index 2) (x : (T i).ring ≃ₐ[ℂ] L) (y : (U i).ring ≃ₐ[ℂ] K)
    (r : L →ₐ[ℂ] K) (l : (specMap y.toAlgHom ≫ (U i).into) ≫ s.proj =
      specMap r ≫ specMap x.toAlgHom ≫ (T i).into) :
    y.toAlgHom.comp (s.ring T U i) = r.comp x.toAlgHom := by
  apply spec_inj
  apply T.inject i
  rw [spec_comp,spec_comp,CoverMap.ring,spec_recover,Category.assoc,Category.assoc,s.lift_fac,
    ←Category.assoc,l]

section West
variable [IsEmpty X'.left] [IsEmpty Y'.left] (r : B →ₐ[ℂ] R)
    (l : F.l ≫ s.proj = specMap r ≫ G.l)
open PureSpan (west)
include l

theorem west_ring : Square (s.algebraic T U) west (G.charts q T).w (F.charts p U).w r := by
  intro t
  let x := coordinates (T west) G.l (by simp [Schemes.relative]) G.w_range
  let y := coordinates (U west) F.l (by simp [Schemes.relative]) F.w_range
  exact DFunLike.congr_fun (square F G s T U west x y r (by rw [coordinates_eq,coordinates_eq,l])) t

theorem west_cell {k j} (z : cycles (filtration (diagram T q)) k j) (n : ℕ) :
    form west (F.charts p U).w n ((liftCycle s T U z).val.val west n) =
      DeRham.pull r n (form west (G.charts q T).w n (z.val.val west n)) := by
  rw [cover_cell]
  exact pull_coord (s.algebraic T U) west _ _ r (west_ring F G s T U r l) n _

end West

section East
variable [IsEmpty X'.left] [IsEmpty Y'.left] (r : B →ₐ[ℂ] R)
    (l : F.r ≫ s.proj = specMap r ≫ G.r)
open PureSpan (east)
include l

theorem east_ring : Square (s.algebraic T U) east (G.charts q T).e (F.charts p U).e r := by
  intro t
  let x := coordinates (T east) G.r (by simp [Schemes.relative]) G.e_range
  let y := coordinates (U east) F.r (by simp [Schemes.relative]) F.e_range
  exact DFunLike.congr_fun (square F G s T U east x y r (by rw [coordinates_eq,coordinates_eq,l])) t

theorem east_cell {k j} (z : cycles (filtration (diagram T q)) k j) (n : ℕ) :
    form east (F.charts p U).e n ((liftCycle s T U z).val.val east n) =
      DeRham.pull r n (form east (G.charts q T).e n (z.val.val east n)) := by
  rw [cover_cell]
  exact pull_coord (s.algebraic T U) east _ _ r (east_ring F G s T U r l) n _

end East

variable [IsEmpty X'.left] [IsEmpty Y'.left] (r : C →ₐ[ℂ] A)
    (l : F.o ≫ s.proj = specMap r ≫ G.o)
include l

theorem joint_ring : Square (s.algebraic T U) PureSpan.joint (G.charts q T).j (F.charts p U).j r := by
  intro t
  let x := coordinates (T PureSpan.joint) G.o (by simp [Schemes.relative]) G.j_range
  let y := coordinates (U PureSpan.joint) F.o (by simp [Schemes.relative]) F.j_range
  exact DFunLike.congr_fun (square F G s T U PureSpan.joint x y r (by rw [coordinates_eq,coordinates_eq,l])) t

theorem joint_cell {k j} (z : cycles (filtration (diagram T q)) k j) (n : ℕ) :
    form PureSpan.joint (F.charts p U).j n ((liftCycle s T U z).val.val PureSpan.joint n) =
      DeRham.pull r n (form PureSpan.joint (G.charts q T).j n (z.val.val PureSpan.joint n)) := by
  rw [cover_cell]
  exact pull_coord (s.algebraic T U) PureSpan.joint _ _ r (joint_ring F G s T U r l) n _

end SharpPeriods.PureActions
