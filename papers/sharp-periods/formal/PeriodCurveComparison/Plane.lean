module

public import PeriodCurveComparison.Horizontal
public import PeriodStokes.Description

@[expose] public section

/-!
# Coordinates and sign tests on the punctured plane
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open SharpLN.LN MvPolynomial
open Stokes.Description (Described Poly)
variable {s : Finset ℂ} {r : ℕ}
variable {U : Set ℂ} {A : ℂ → Mat r} {z : ℂ} {y : ℂ → Vector r}

abbrev plane (z : ℂ) : RealSpace 2 := Grid.split (point z)
def number (u : RealSpace 2) : ℂ := ⟨u 0,u 1⟩

@[simp] theorem number_plane (z : ℂ) : number (plane z) = z := rfl

@[simp] theorem plane_number (x : RealSpace 2) : plane (number x) = x := by
  funext i
  fin_cases i <;> rfl

theorem plane_inj : Injective plane := LeftInverse.injective number_plane

theorem continuous_number : Continuous number := by
  have e : number = fun x => (x 0 : ℂ) + x 1 * Complex.I :=
    funext fun x => (Complex.re_add_im (number x)).symm
  rw [e]
  fun_prop

theorem puncture_test (s : Finset ℂ) : Described (fun x => number x ∈ line s) := by
  have h : ∀ c : s, Described (fun x : RealSpace 2 => x ≠ plane c.val) := fun c =>
    (Stokes.Description.Tuple.eqv (fun i => Poly.var i) (fun i => Poly.const (plane c.val i))).neg
  refine (Described.all h).of_iff fun x => ?_
  constructor
  · exact fun ht hx => ht ⟨number x,hx⟩ (plane_number _).symm
  · rintro hn c rfl
    exact hn (by rw [number_plane]; exact c.property)

def coordinate : AlgebraicChart.Fraction 2 := ⟨X 0 + X 1 * C Complex.I,1⟩
def domain (s : Finset ℂ) : Set (RealSpace 2) := number ⁻¹' line s

def input (s : Finset ℂ) : AlgebraicChart.Input 2 1 (puncture_test s).choose coordinate.num.totalDegree where
  source := domain s
  map _ := coordinate
  regular _ _ _ := by simp [AlgebraicChart.Fraction.regular,coordinate]
  degrees _ := ⟨le_rfl,by simp [coordinate]⟩
  signs := Cycles.Tests.budget (puncture_test s).choose_spec

theorem coord (s : Finset ℂ) (x : RealSpace 2) : AlgebraicChart.baseMap (input s).map x 0 = number x := by
  change eval (liftReal x) (X 0 + X 1 * C Complex.I) / eval (liftReal x) 1 = _
  simp only [map_add,map_mul,eval_X,eval_C,map_one,div_one]
  exact Complex.re_add_im (number x)

def pick (i : Fin r) : Horizontal.Pairing 2 r 1 0 where
  numerator _ j := C (if i=j then 1 else 0)
  denominator _ := 1
  deg_num _ _ := by rw [totalDegree_C]
  deg_den _ := by simp

theorem pick_eq (i : Fin r) (x : RealSpace 2) (v : Vector r) :
    (pick i).pair x v = point (v i) := by
  funext a
  simp [Horizontal.Pairing.pair,Horizontal.Pairing.row,Horizontal.Pairing.den,pick,ite_mul]

end SharpPeriods.CurveComparison
