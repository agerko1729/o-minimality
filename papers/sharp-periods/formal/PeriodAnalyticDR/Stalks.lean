module

public import PeriodAnalyticDR.Primitive
public import PeriodAnalyticDR.Sequence
public import PeriodHodgeSheaf.Stalks

@[expose] public section

/-!
# Exactness of the analytic de Rham sequence on stalks
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable {k : ℕ} {x : Points X} {s t : Forms F k}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

variable (F k x)

def stalkD : (omega F k).stalk x →ₗ[ℂ] (omega F (k+1)).stalk x :=
  ((TopCat.Presheaf.stalkFunctor _ x).map (d F k).hom).hom

theorem stalkD_germ {U : Opens (Points X)} (hx : x ∈ U) (s : (omega F k).sections U) :
    stalkD F k x ((omega F k).germ hx s) = (omega F (k+1)).germ hx (dLocal F k U s) :=
  ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ U x hx (d F k).hom) s

theorem closed_near {U : Opens (Points X)} (hx : x ∈ U) (s : (omega F k).sections U)
    (h : stalkD F k x ((omega F k).germ hx s) = 0) : ∀ᶠ y in 𝓝 x, exterior s.val y = 0 := by
  have e : (omega F (k+1)).germ hx (dLocal F k U s) = (omega F (k+1)).germ hx 0 := by
    rw [map_zero, ← stalkD_germ, h]
  filter_upwards [U.2.mem_nhds hx, ((omega F (k+1)).equal_germs hx hx _ _).mp e] with y hy ey
  rw [← dLocal_eq F k U s hy]
  exact ey

/-- Positive degree cohomology vanishes on every stalk. -/
theorem stalk_exact (v : (omega F (k+1)).stalk x) (h : stalkD F (k+1) x v = 0) :
    ∃ u, stalkD F k x u = v := by
  obtain ⟨U, hx, s, rfl⟩ := (omega F (k+1)).repr v
  obtain ⟨z, hz, e⟩ := LocalForm.primitive (s.property.1 _ hx) (closed_near _ _ _ hx s h)
  obtain ⟨w, hw, ho, hm⟩ := mem_nhds_iff.mp hz.near
  let W : Opens (Points X) := ⟨w, ho⟩
  let a : (omega F k).sections W := ⟨Rule.cut W z, (omega F k).cut_mem W hw⟩
  have ht : x ∈ W := hm
  refine ⟨(omega F k).germ ht a, ?_⟩
  rw [stalkD_germ, (omega F (k+1)).equal_germs ht hx]
  filter_upwards [W.2.mem_nhds ht, e] with y hy ey
  rw [dLocal_eq _ _ _ _ hy, ← ey]
  exact exterior_congr (Rule.cut_near W hy z)

def sequence : ShortComplex (Sheaves X) := ShortComplex.mk (d F k) (d F (k+1)) (square F k)

theorem exact_sequence : (sequence F k).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro y
  exact (ShortComplex.moduleCat_exact_iff _).mpr (stalk_exact F k y)

end SharpPeriods.AnalyticDR
