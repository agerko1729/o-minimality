module

public import PeriodEtale.Window
public import PeriodDescent.Embedding

@[expose] public section

/-!
# The real incidence of an étale stratum and a principal open
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description MvPolynomial

open scoped Topology
variable {n a k : ℕ}

theorem split_join (x : RealSpace (k+(n+n))) : Grid.split (Grid.join x) = suffix x := by
  refine funext (Fin.addCases (fun i => ?_) (fun i => ?_))
  · simp only [Grid.split,Fin.append_left,suffix_apply]; rfl
  · simp only [Grid.split,Fin.append_right,suffix_apply]; rfl

theorem split_cont : Continuous (Grid.split (n := n)) := by
  apply continuous_pi
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · simp only [Grid.split,Fin.append_left]
    exact Complex.continuous_re.comp (continuous_apply i)
  · simp only [Grid.split,Fin.append_right]
    exact Complex.continuous_im.comp (continuous_apply i)

variable (A : Affine n a) (P : CPoly n)

def base (k : ℕ) : Set (RealSpace (Descent.size k n a)) := Grid.join ⁻¹' A.part
def good (k : ℕ) := {x ∈ base A k | eval (A.u (Grid.join x)) P ≠ 0}

theorem base_test (h : Described (· ∈ base A 0)) : Described (· ∈ base A k) := by
  have h' := Bundle.Semi.pull h (x := fun _ : RealSpace (Descent.size k n a) => 0)
    (y := Grid.join) (fun i => i.elim0)
    (fun i => Bundle.Semi.of_poly (Bundle.join_poly (Tuple.copy (Copy.refl _)) i))
  simpa only [base,mem_preimage,Grid.join_split] using h'

theorem good_test (h : Described (· ∈ base A k)) : Described (· ∈ good A P k) := by
  have hc (i : Fin n) : Cyclic.CP (fun z : RealSpace (Descent.size k n a) => A.u (Grid.join z) i) :=
    Bundle.complex_poly (Bundle.join_poly (Tuple.copy (Copy.refl _))) _
  have hp := Bundle.complex_poly hc P
  have hh := ((hp.1.eqv (Poly.const 0)).both (hp.2.eqv (Poly.const 0))).neg
  exact h.both (hh.of_iff (fun x => not_congr ⟨fun he => Complex.ext he.1 he.2,
    fun he => ⟨congrArg Complex.re he,congrArg Complex.im he⟩⟩))

def proj {B : Set (RealSpace (Descent.size k n a))} (h : B ⊆ base A k) (x : B) : A.part :=
  ⟨Grid.join x.val,h x.prop⟩

theorem proj_cont {B : Set (RealSpace (Descent.size k n a))} (h : B ⊆ base A k) :
    Continuous (proj A h) :=
  (Grid.join_continuous.comp continuous_subtype_val).subtype_mk _

end SharpPeriods.Etale
