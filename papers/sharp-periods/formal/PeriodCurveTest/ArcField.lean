module

public import PeriodCurveTest.Readback
public import PeriodCurveTest.Algebraicity
public import PeriodCurveTest.Fields

@[expose] public section

/-!
# Finite extensions cut out by the coordinate functions of any algebraic arc
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology Classical DiscGerm
open Filter DiscGerm Polynomial IntermediateField

abbrev DiscGerm.ground := adjoin ℂ {inc DiscGerm.X}

theorem DiscGerm.algebraic {x : K} {f : ℂ → ℂ} (hx : Rep x f)
    (p : Polynomial (Polynomial ℂ)) (hp : p ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), p.eval₂ (evalRingHom z) (f z) = 0) :
    IsAlgebraic ground x := by
  let y := inc DiscGerm.X
  let A := Polynomial ℂ
  let F := ground
  let : Algebra A F := simpleAlgebra y
  let : Algebra A K := (aeval y).toRingHom.toAlgebra
  let : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq (aeval_algHom_apply F.val (variableOf y))
  let : IsFractionRing A F := simple_fraction (transcendental prime.ne_zero prime.not_isUnit)
  have hc (a : ℂ) : Rep (algebraMap ℂ K a) (fun _ => a) := by rw [scalar];exact Rep.const a
  have hu (a : A) : Rep (algebraMap A K a) (fun z => evalRingHom z a) :=
    Rep.polynomial _ (fun _ => RingHom.id ℂ) hc Rep.parameter a
  have hd := Rep.polynomial (algebraMap A K) evalRingHom hu hx p
  exact (IsFractionRing.isAlgebraic_iff A F K).mp ⟨p,hp,(hd.congr he).unique Rep.zero⟩

namespace Arc

variable {A : Type} [CommRing A] [Algebra ℂ A] {c : ℝ} (γ : Arc A c)

theorem integral (a : A) : IsIntegral ground (γ.germ a) := by
  obtain ⟨p,hp,he⟩ := γ.algebraic a
  exact (DiscGerm.algebraic (γ.germ_rep a) p hp he).isIntegral

theorem field [Algebra.FiniteType ℂ A] :
    ∃ L : IntermediateField ground K, Module.Finite ground L ∧ ∀ a, γ.germ a ∈ L := by
  obtain ⟨n,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℂ A)
  let g (i : Fin n) := γ.germ (π (MvPolynomial.X i))
  let L := adjoin ground (Set.range g)
  have h : Module.Finite ground L := finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩;exact γ.integral _)
  refine ⟨L,h,fun a => ?_⟩
  obtain ⟨p,rfl⟩ := hπ a
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [← MvPolynomial.algebraMap_eq,π.commutes,γ.germ.commutes]
    exact L.algebraMap_mem (algebraMap ℂ ground z)
  | add p q hp hq => rw [map_add,map_add];exact L.add_mem hp hq
  | mul_X p i hp => rw [map_mul,map_mul];exact L.mul_mem hp (subset_adjoin _ _ (Set.mem_range_self i))

end Arc

end SharpPeriods.CurveTest
