module

public import PeriodPureActions.Cycles
public import PeriodPureHyperelliptic

@[expose] public section

/-! # Lattice-preserving pullback and perfect integration on filtered steps -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded


open Schemes
variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space} {p : X ⟶ affine K} {b : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {f : W ⟶ Z} {D : Cover Z m} {u : K →ₐ[ℂ] L}
  (a : CoverMap p b C q f D u) (T : Regions C b) (U : Regions D f)
  {k : ℕ} {j : ℤ}


variable [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L] [Nontrivial K] [Nontrivial L]
  (E : AffineRings.Layout (T.covering p).cochains) (F : AffineRings.Layout (U.covering q).cochains)
  (s : Point (affine L)) (t : Point (affine K)) (e : CoverMap.target (u:=u) s = t)

def mapPair : Schemes.actual q f s ⟶ Schemes.actual p b t := e ▸ a.onPair s
abbrev onBetti (k : ℕ) := RelativeBetti.pull k (mapPair a s t e)

theorem periods (z : T.Cohomology p k) : onBetti a s t e k (T.period p E z t) =
    U.period q F (a.change T U z) s := by
  subst t
  exact LinearMap.ext (a.periods T U E F z s)

variable (v : AlgebraicBundleSheet.Pt L) (w : AlgebraicBundleSheet.Pt K)
  (h : CoverMap.target (u:=u) (specMap v) = specMap w)

theorem pairing [Mono b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    (x : cycles (filtration (diagram T p)) k j) :
    onBetti a (specMap v) (specMap w) h k
      (PureCech.pairing T p E k w (PureGraded.cls _ k j x).val) =
    PureCech.pairing U q F k v (PureGraded.cls _ k j (liftCycle a T U x)).val := by
  obtain ⟨z,hz,he⟩ := action a T U x
  rw [←he,←hz,PureCech.actual,PureCech.actual]
  exact periods a T U E F _ _ _ z

end SharpPeriods.PureActions
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureActions
open AlgebraicBundleCech PureCech PureForms PureGraded

open Schemes
variable {m : ℕ} {X Y Z W : Space}
    {p : X ⟶ affine ℂ} {b : Y ⟶ X} {C : Cover X m}
    {q : Z ⟶ affine ℂ} {f : W ⟶ Z} {D : Cover Z m}
    (a : CoverMap p b C q f D (AlgHom.id ℂ ℂ))

abbrev origin := specMap idPoint
theorem target : CoverMap.target (u:=AlgHom.id ℂ ℂ) origin = origin := by
  unfold CoverMap.target along;rw [spec_id,Category.comp_id]

abbrev betti (k : ℕ) : Dual (b:=b) p k idPoint →ₗ[ℂ] Dual (b:=f) q k idPoint :=
  onBetti a _ _ target k

theorem integral (k : ℕ) : MapsTo (betti a k) (PureAtlas.integral p b k) (PureAtlas.integral q f k) :=
  fun _ h => RelativeBetti.integral_pull k (mapPair a origin origin target) h

variable [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
  [IsSeparated p.left] [CompactSpace X.left]
  [IsClosedImmersion f.left] [Smooth q.left] [Smooth (f ≫ q).left]
  [IsSeparated q.left] [CompactSpace Z.left]
  (T : Regions C b) (U : Regions D f)
  (E : AffineRings.Layout (T.covering p).cochains) (F : AffineRings.Layout (U.covering q).cochains)

abbrev classOf (k : ℕ) (j : ℤ) (x : cycles (filtration (diagram T p)) k j) :=
  PureHyperelliptic.step p b T E k j (PureGraded.cls _ k j x)

theorem onto (k : ℕ) (j : ℤ) : Surjective (classOf T E k j) :=
  (PureHyperelliptic.step p b T E k j).surjective.comp (PureGraded.onto (filtration (diagram T p)) k j)

theorem natural (k : ℕ) (j : ℤ) (x : cycles (filtration (diagram T p)) k j) :
    betti a k (classOf T E k j x).val = (classOf U F k j (liftCycle a T U x)).val :=
  pairing a T U E F idPoint idPoint target x

theorem filtered_map (k : ℕ) (j : ℤ) :
    PureFibers.canonical p b k j ≤ (PureFibers.canonical q f k j).comap (betti a k) := by
  have := locallyFinite p
  have := separated p
  have := locallyFinite q
  have := separated q
  let T := C.regions b
  let U := D.regions f
  let E := PureFibers.layout p b T
  let F := PureFibers.layout q f U
  intro x hx
  obtain ⟨z,hz⟩ := onto T E k j ⟨x,hx⟩
  change betti a k x ∈ PureFibers.canonical q f k j
  rw [←show (classOf T E k j z).val = x from congrArg Subtype.val hz,natural a T U E F]
  exact Subtype.prop _

end SharpPeriods.PureActions
