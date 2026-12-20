module

public import PeriodPureCoordinates.Presentation
public import PeriodPureAtlas.Region

@[expose] public section

/-! # Reading affine coordinates on every realization of a scheme cover. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCoordinates
open Cech AlgebraicPairs FormalComparison.Pair
variable {m : ℕ}
open CategoryTheory AlgebraicGeometry Schemes
variable {X Y : Space} {C : Cover X m} {b : Y ⟶ X} (T : Regions C b) (p : X ⟶ affine ℂ)

theorem absolute [IsEmpty Y.left] : Absolute (T.covering p) := by
  intro i hi
  change Subsingleton (T i).ring
  obtain ⟨v,_⟩ := (T i).factors hi
  by_contra! h
  have := h
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (T i).ring) := PrimeSpectrum.nonempty_iff_nontrivial.mpr h
  exact isEmptyElim (v.left x)

variable {L D : Type} [CommRing L] [Algebra ℂ L] [CommRing D] [Algebra ℂ D]

def fromPoint (i : Cech.Index m) (e : (T i).ring ≃ₐ[ℂ] L) : Coordinate (T.covering p) i L :=
  letI := (T.covering p).alg i
  { e.toRingEquiv with
    commutes' a := by
      change e (T.base p i a) = _
      have h := (T.base p i).commutes a
      change T.base p i a = _ at h
      rw [h,e.commutes] }

theorem square {i j} (e : (T i).ring ≃ₐ[ℂ] L) (z : (T j).ring ≃ₐ[ℂ] D)
    (h : Le i j) (f : L →ₐ[ℂ] D)
    (a : specMap f ≫ specMap e.toAlgHom ≫ (T i).into = specMap z.toAlgHom ≫ (T j).into) :
    z.toAlgHom.comp (T.restriction i j h) = f.comp e.toAlgHom := by
  apply spec_inj
  apply T.inject i
  rw [spec_comp,spec_comp,Regions.restriction,spec_recover,Category.assoc,Category.assoc,T.arrow_fac,a]

variable (R : Face m → Type) [∀s,CommRing (R s)] [∀s,Algebra ℂ (R s)] (f : Restrict ℂ R)

structure Atlas (C : Cover X m) where
  enter : ∀s,affine (R s) ⟶ X
  [opened : ∀s,IsOpenImmersion (enter s).left]
  range_eq : ∀s,range (enter s).left = C.sectionAt (Schemes.names (chart s))
  compatible : ∀{s t} (h : s ≤ t),specMap (f h) ≫ enter s = enter t

attribute [instance] Atlas.opened
namespace Atlas
variable {R f} (G : Atlas R f C)

def coord (s : Face m) : (T (chart s)).ring ≃ₐ[ℂ] R s :=
  PureAtlas.coordinates (T (chart s)) (G.enter s) (unmarked s) (G.range_eq s)

theorem coord_at (s : Face m) :
    specMap (G.coord T s).toAlgHom ≫ (T (chart s)).into = G.enter s := PureAtlas.coordinates_eq ..

def presentation [IsEmpty Y.left] : Presentation (T.covering p) R f where
  absolute := absolute T p
  e s := fromPoint T p (chart s) (G.coord T s)
  pass {s t} h := by
    have eq := DFunLike.congr_fun (square T (G.coord T s) (G.coord T t) ((order s t).mpr h) (f h)
      (by rw [G.coord_at,G.coord_at,G.compatible]))
    let _ := (T.covering p).alg (chart s)
    exact AlgHom.ext fun a => eq a

end Atlas
end SharpPeriods.PureCoordinates
