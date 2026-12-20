module

public import PeriodAlgebraicBundle.Local
public import PeriodHodgeSystem.Germs

@[expose] public section

/-!
# The algebraic fiber and its complex horizontal coordinates
-/

noncomputable section

open Set Filter Matrix SharpPeriods.Exponential AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.HodgeComparison

open AlgebraicBundle
open scoped Schemes
open Hodge (Vec Germs)

variable {X : Schemes.Space} {M : X.left.Modules}

/-- The complex fiber of the locally free sheaf, represented by the
double dual of its stalk along the closed-point character. -/
abbrev Fibre (M : X.left.Modules) (x : Schemes.Point X) := Module.Dual ℂ (Dual M x)

abbrev Field (M : X.left.Modules) := ∀ x, Fibre M x

/-- An algebraic section evaluated in the complex fiber. -/
def sectionValue {O : X.left.Opens} (s : Γ(M,O)) (x : Schemes.Point X) : Fibre M x where
  toFun w := w.eval s
  map_add' u v := by
    by_cases h : Schemes.origin x ∈ O
    · simp only [Dual.eq_germ _ _ h, LinearMap.add_apply]
    · simp [Dual.eval, h]
  map_smul' t v := by
    by_cases h : Schemes.origin x ∈ O
    · simp only [Dual.eq_germ _ _ h, LinearMap.smul_apply, RingHom.id_apply]
    · simp [Dual.eval, h]

/-- In the flat dual frame, the covariant derivative of the contraction
with each horizontal functional is the ordinary scalar derivative. -/
def kernel (F : Connection M) : Germs (Fibre M) := fun x => {
  carrier := {s | ∀ O ∈ 𝓝 x, ∀ g, Horizontal F O g → ∀ᶠ y in 𝓝 x, s y (g y) = s x (g x)}
  zero_mem' := fun _ _ _ _ => Filter.Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro a b ha hb O ho g hg
    filter_upwards [ha O ho g hg, hb O ho g hg] with y h₁ h₂ using congrArg₂ (· + ·) h₁ h₂
  smul_mem' := by
    intro t a ha O ho g hg
    filter_upwards [ha O ho g hg] with y h using congrArg (fun w : ℂ => t • w) h }

variable {F : Connection M} (D : Local F)

def constantSection (a : Module.Dual ℂ (Vec D.r)) : Field M :=
  fun x => if h : x ∈ D.O then a.comp (D.basis x h).symm.toLinearMap else 0

theorem constant_eval (a : Module.Dual ℂ (Vec D.r)) {x} (hx : x ∈ D.O) (c : Vec D.r) :
    constantSection D a x (D.family c x) = a c := by
  rw [constantSection, dite_eq_left hx, ← D.eqn x hx c]
  exact congrArg a ((D.basis x hx).symm_apply_apply c)

theorem const_of_kernel {x : Schemes.Point X} (hx : x ∈ D.O) {s : Field M} (hs : s ∈ kernel F x) :
    ∀ᶠ y in 𝓝 x, s y = constantSection D ((s x).comp (D.basis x hx).toLinearMap) y := by
  let e := Pi.basisFun ℂ (Fin D.r)
  have h (i) := hs _ (D.opened.mem_nhds hx) _ (D.flat (e i))
  filter_upwards [D.opened.mem_nhds hx, eventually_all.mpr h] with y hy he
  apply (D.basis y hy).dualMap.injective
  apply e.ext
  intro i
  change s y (D.basis y hy (e i)) = constantSection D _ y (D.basis y hy (e i))
  rw [D.eqn, constant_eval D _ hy, he i]
  exact congrArg (s x) (D.eqn _ hx _).symm

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem constant_mem {x} (hx : x ∈ D.O) (a : Module.Dual ℂ (Vec D.r)) :
    constantSection D a ∈ kernel F x := by
  intro O ho g hg
  obtain ⟨v, hv⟩ := (D.basis x hx).surjective (g x)
  rw [D.eqn] at hv
  have h := AlgebraicBundle.unique F x (D.opened.mem_nhds hx) ho (D.flat v) hg hv
  filter_upwards [h, D.opened.mem_nhds hx] with y hy hy'
  rw [← hv, ← hy, constant_eval D _ hx, constant_eval D _ hy']

theorem kernel_onto (F : Connection M) (x : Schemes.Point X) (a : Fibre M x) :
    ∃ s ∈ kernel F x, s x = a := by
  obtain ⟨D, hx, _⟩ := solutions F x Filter.univ_mem
  let b := (D.basis x hx).dualMap a
  refine ⟨constantSection D b, constant_mem D hx b, ?_⟩
  rw [constantSection, dite_eq_left hx]
  exact (D.basis x hx).dualMap.symm_apply_apply a

end SharpPeriods.HodgeComparison
