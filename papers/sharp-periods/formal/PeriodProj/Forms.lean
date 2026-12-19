module

public import PeriodProj.Geometric
public import PeriodSheaves.Theorem

@[expose] public section

/-!
# Finite cohomology of the sheaves of relative Kähler forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι A : Type} [LinearOrder ι] [CommRing A] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] (T : Space A R)
  (n : ℕ)

abbrev Form (i : Face ι) := DeRham.Omega A (R i) n

def pull {i j : Face ι} (h : i ≤ j) : Form (A := A) (R := R) n i →ₗ[A] Form (A := A) (R := R) n j where
  toFun := DeRham.pull (T.res h) n
  map_add' := map_add _
  map_smul' a x := by
    rw [RingHom.id_apply,← IsScalarTower.algebraMap_smul (R i) a x,DeRham.pull_smul,
      AlgHom.commutes,IsScalarTower.algebraMap_smul]

def formModules (h : T.Localized) : T.Modules (Form (A := A) (R := R) n) where
  res := pull T n
  id i x := by
    have he : T.res (le_refl i) = AlgHom.id A (R i) := AlgHom.ext (T.id i)
    change DeRham.pull _ n x = x
    rw [he,DeRham.pull_id]
  comp h g x := by
    have he : (T.res g).comp (T.res h) = T.res (h.trans g) := AlgHom.ext (T.comp h g)
    change DeRham.pull (T.res g) n (DeRham.pull (T.res h) n x) = DeRham.pull _ n x
    rw [← DeRham.pull_comp,he]
  scale g a x := DeRham.pull_smul (T.res g) n a x
  lift i j := (forms_local _ _ _ (overlap T h i j)).1
  vanish i j := (forms_local _ _ _ (overlap T h i j)).2

variable [Fintype ι]

abbrev FiniteCech (V : Face ι → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module A (V i)] [∀ i, Module (R i) (V i)] (M : T.Modules V) :=
  Gauss.finiteCohomology M.cech

variable [IsNoetherianRing A]

theorem forms_cohomology (h : T.Localized) (hq : T.Quotient) [∀ i, Algebra.FiniteType A (R i)] :
    FiniteCech T _ (formModules T n h) := by
  have : ∀ i, Module.Finite (R i) (Form (A := A) (R := R) n i) := fun i => forms_finite n
  exact (formModules T n h).finite hq

end SharpPeriods.Proj
