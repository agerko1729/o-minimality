module

public import PeriodContinuation.Constants
public import PeriodGeometry.Projection

@[expose] public section

/-!
# Projecting horizontal germs with only a single-valued readout
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Matrix Exponential MvPolynomial

variable {n s l r m d B v h a b D : ℕ} {S : Horizontal.System n s r 16}
  (P : Horizontal.Presentation S l) (Q : SectorTests v n m l h a b) (H : ComplexSystem n m s d B 16)
  {W : Set (RealSpace (a+(n+n)))} {R : RealSpace (a+(n+n)) → Horizontal.Vector r → Prop}

def Equations (y : RealSpace v) (z : Space n) (u : Horizontal.Vector r) : Prop :=
  ∀ i, eval (SectorTests.arguments H y z) (Q.left i) =
    ∑ k, eval (SectorTests.arguments H y z) (Q.row i k) * (P.rows z *ᵥ u) k

/-- The selected vectors may have nontrivial monodromy. Sector
images agree on the readout wherever the endpoint relation determines
it. At least one vector at each chart point enters the image,
and all vectors entering the image obey the endpoint relation. -/
theorem project (hc : LeftCoefficients H P.left) (he : ∀ i, CircleSpectrum (S.monodromy i))
    (hw : FiberDescent.SignBudget id W D) (hv : Continues S (locus s W) Grid.join R) :
    ∃ E : Set (RealSpace v),
      Psi v E (Presentation.format n m s l r d B a v) (Presentation.degree n s l r B b a D) ∧
      (∀ y ∈ E, ∃ z ∈ regularDisc n s 1, Q.cartesian H y z ∈ W ∧
        ∃ u, R (Q.cartesian H y z) u ∧ Equations P Q H y z u) ∧
      (∀ z ∈ regularDisc n s 1, ∀ x ∈ W, Grid.join x = z →
        ∃ u, R x u ∧ ∀ y, Q.cartesian H y z = x → Equations P Q H y z u → y ∈ E) := by
  choose V hV hconst using hv.sector hw
  let f := fun (i : Grid.Index s) (x : RealSpace (a+(n+n))) => Grid.lift i (Grid.join x)
  let part := fun i => P.graph Q.withChart (Grid.angle S.axes i) H (V i) (Grid.restrict S.axes i W)
  let F := Presentation.format n m s l r d B a v
  let e := SectorTests.branchDegree s l r B (b+1) (a+(n+n)) (D+n+s*2+2)
  have hpart (i) : Psi v (part i) F e := by
    unfold part
    rw [P.graph_eq _ _ _ _ _ (f i) (by
      intro y x hx _
      unfold f
      rw [SectorTests.join_tests,Grid.lift_point _ _ hx])]
    exact Q.withChart.varying_cost _ _ _ hc S.commute he (Grid.restrict_budget S.axes i hw) (hconst i)
  refine ⟨⋃ i ∈ (Finset.univ : Finset (Grid.Index s)), part i,?_,?_,?_⟩
  · have hh := union_cost Finset.univ part _ (psi_arity (hpart (fun _ => 0))) (fun i _ => hpart i)
    simpa only [Finset.sum_const,Finset.card_univ,Grid.Index,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,F,e,Presentation.degree] using hh
  · intro y hy
    obtain ⟨i,_,x,hx,hm,hi⟩ := mem_iUnion₂.mp hy
    have hh := hV i _ hm
    rw [SectorTests.withChart_tests,Grid.restrict,mem_ofPred_eq,SectorTests.cartesian_join] at hm
    rw [SectorTests.withChart_tests] at hi hh
    exact ⟨_,⟨hm.2.1,Grid.regular _ _ hm.2.2⟩,hm.1,_,hh,hi⟩
  · rintro z ⟨hz,hreg⟩ w hw' heq
    obtain ⟨i,hi⟩ := Grid.cover S.axes hreg
    have hmem : w ∈ Grid.restrict S.axes i W := ⟨hw',heq.symm ▸ hz,heq.symm ▸ hi⟩
    refine ⟨V i w,hV i _ hmem,?_⟩
    obtain ⟨x,hx,rfl⟩ := Grid.represents S.axes i hz hi
    intro y hy hu
    refine mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,x,hx,?_,?_⟩
    · rwa [SectorTests.withChart_tests,hy]
    · rw [SectorTests.withChart_tests,hy]
      exact hu


end SharpPeriods.Continuation
