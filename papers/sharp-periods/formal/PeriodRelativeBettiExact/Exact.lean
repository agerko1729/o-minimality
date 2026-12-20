module

public import PeriodRelativeBettiExact.System
public import PeriodMixedStalks.Affine

@[expose] public section

/-!
# Algebraic exactness of the long exact sequence on stalks and sections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComparison HodgeBundles
open scoped Schemes AlgebraicGeometry

variable {S : Schemes.Space} [Smooth S.hom]
  {M N : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

theorem mono_stalk (f : M ⟶ N) (h : ∀ x : Schemes.Point S, Function.Injective (Map.fiber f x))
    (s : S.left) : Function.Injective (Map.stalk f s) := by
  have he (x : Schemes.Point S) : Function.Exact (Map.fiber (0 : M ⟶ M) x) (Map.fiber f x) := by
    rw [zero_map]
    intro y
    constructor
    · intro hy
      exact ⟨0,(h x) ((map_zero _).trans hy.symm)⟩
    · rintro ⟨z,rfl⟩
      exact map_zero _
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  obtain ⟨u,rfl⟩ := (MixedStalks.exact_stalks (0 : M ⟶ M) f zero_comp he s v).mp hv
  exact MixedStalks.zero_stalk _ _

namespace Triple.System

variable {A : Triple S} {h : A.Stable} {d : ℤ} (D : A.System h d) (j : Degree)

theorem zero : D.map j ≫ D.map j.next = 0 := by
  refine detected fun x => LinearMap.ext fun v => ?_
  rw [MixedComparison.fiber_comp,zero_map,LinearMap.zero_apply]
  exact (D.exact_fiber j x _).mpr ⟨v,rfl⟩

theorem exact_stalks (s : S.left) : Function.Exact (Map.stalk (D.map j) s) (Map.stalk (D.map j.next) s) :=
  MixedStalks.exact_stalks _ _ (D.zero j) (D.exact_fiber j) s

theorem exact_sections {U : S.left.Opens} (b : Γ((D j.next).M,U)) (hb : Map.app (D.map j.next) U b = 0)
    (s : S.left) (hs : s ∈ U) :
    ∃ (V : S.left.Opens) (k : V ≤ U) (_ : s ∈ V) (a : Γ((D j).M,V)),
      Map.app (D.map j) V a = AlgebraicBundle.Stalk.cut (D j.next).M k b :=
  MixedStalks.local_exact _ _ (D.zero j) (D.exact_fiber j) b hb s hs

theorem exact_affine {U : S.left.Opens} (hU : IsAffineOpen U) :
    Function.Exact (Map.app (D.map j) U) (Map.app (D.map j.next) U) :=
  MixedStalks.exact_affine _ _ (D.zero j) (D.exact_fiber j) hU

theorem injective_stalk (s : S.left) : Function.Injective (Map.stalk (D.map initial) s) :=
  mono_stalk _ D.injective_fiber s

end Triple.System

end SharpPeriods.RelativeBetti.LongExact
