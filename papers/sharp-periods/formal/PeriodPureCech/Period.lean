module

public import PeriodAlgebraicBundleSmooth
public import PeriodPureCech.Covers

@[expose] public section

/-! # Intrinsic form filtration and integration on actual fiber classes -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureCech
open AlgebraicBundleCech PureForms Schemes CoverIndependence
variable {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m} {b : Y ⟶ X}
  (T : Regions C b) (V : Regions D b) {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K)

open scoped AffineRings
variable [Algebra.FiniteType ℂ K] [Nontrivial K]

theorem period_eq (Z : Regions (both C D) b) (U : AffineRings.Affine K)
    (P : Embeddings.Frames (T.covering p)) (Q : Embeddings.Frames (V.covering p))
    {k} (x : Point (affine K)) (z : T.Cohomology p k) :
    V.period p (Embeddings.layout _ U Q) (compareVia T V Z p k z) x =
      T.period p (Embeddings.layout _ U P) z x := by
  have he : V.pairing p (Embeddings.layout _ U Q) (compareVia T V Z p k z) =
      T.pairing p (Embeddings.layout _ U P) z := via_same T V Z p k U P Q univ z
  have e := eq_of_heq (agree he (atSlot x U))
  apply LinearMap.ext
  intro v
  rw [Regions.period_eq,Regions.period_eq]
  exact DFunLike.congr_fun e (bettiEquiv p x b U k v)

variable (E : AffineRings.Layout (T.covering p).cochains)
  (k : ℕ) (s : AlgebraicBundleSheet.Pt K)
abbrev Dual := Module.Dual ℂ (Schemes.betti p b (specMap s) k)

/-- Integration on ordinary Kähler classes of an algebraic
family, with values on the actual relative fiber homology. -/
def pairing : (diagram T p).H k →ₗ[ℂ] Dual (b:=b) p k s :=
  (linear T p E k s).symm.toLinearMap.dualMap.comp
    (AlgebraicBundlePeriod.period (diagram T p) (presentation _ E) s k)

theorem actual (z : T.Cohomology p k) :
    pairing T p E k s (underlying T p z) = T.period p E z (specMap s) := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (linear T p E k s).surjective v
  change AlgebraicBundlePeriod.period _ _ _ _ _ ((linear T p E k s).symm _) = _
  rw [LinearEquiv.symm_apply_apply]
  exact (AlgebraicBundleCech.period T p E z s w).symm

def betti (j : ℤ) : Submodule ℂ (Dual (b:=b) p k s) :=
  (F (diagram T p) k j).map (pairing T p E k s)

omit [Nontrivial K] in
theorem antitone : Antitone (betti T p E k s) :=
  fun _ _ h => Submodule.map_mono ((filtration _).mono k h)

omit [Nontrivial K] in
theorem vanishes {j : ℤ} (h : (k:ℤ) < j) : betti T p E k s j = ⊥ := by
  rw [betti,separated _ _ h,Submodule.map_bot]

variable [Mono b.left] [Smooth p.left] [Smooth (b ≫ p).left]

omit [Algebra.FiniteType ℂ K] [Nontrivial K] in
theorem all_classes : Bijective (underlying T p (k:=k)) := by
  have : ∀i,Algebra.FormallySmooth K ((T.covering p).ring i) :=
    fun i => (AlgebraicBundleSmooth.region p b T i).1
  exact (AlgebraicBundleOrdinary.comparison (T.covering p) (plain T p) (Embeddings.generators _) k).bijective

theorem membership (j) (v : Dual (b:=b) p k s) :
    v ∈ betti T p E k s j ↔ ∃ z ∈ intrinsic T p k j,T.period p E z (specMap s) = v := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,rfl⟩ := (all_classes T p k).2 y
    exact ⟨z,(reads T p z).mp hy,(actual T p E k s z).symm⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,(reads T p z).mpr hz,actual T p E k s z⟩

theorem betti_eq (U : AffineRings.Affine K) (P : Embeddings.Frames (T.covering p))
    (Q : Embeddings.Frames (V.covering p)) (Z : Regions (both C D) b) :
    betti T p (Embeddings.layout _ U P) k s = betti V p (Embeddings.layout _ U Q) k s := by
  funext j
  ext v
  rw [membership,membership]
  constructor
  · rintro ⟨z,hz,e⟩
    exact ⟨_,(preserves T V p Z j z).mpr hz,(period_eq T V p Z U P Q _ z).trans e⟩
  rintro ⟨w,hw,e⟩
  obtain ⟨z,rfl⟩ := (compareVia T V Z p k).surjective w
  exact ⟨_,(preserves T V p Z j z).mp hw,(period_eq T V p Z U P Q _ z).symm.trans e⟩

end SharpPeriods.PureCech
