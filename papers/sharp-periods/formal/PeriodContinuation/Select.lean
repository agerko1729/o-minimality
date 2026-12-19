module

public import PeriodContinuation.Sectors
public import PeriodGeometry.Pairing

@[expose] public section

/-!
# A definable selection relation for all admissible germs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Matrix Exponential

variable {n s l r m d B k v b D : ℕ} {S : Horizontal.System n s r 16}
  (P : Horizontal.Presentation S l) (Q : Horizontal.Pairing k l v b) (H : ComplexSystem n m s d B 16)
  {W : Set (RealSpace (k+(n+n)))} {R : RealSpace (k+(n+n)) → Horizontal.Vector r → Prop}

def source (s : ℕ) (W : Set (RealSpace (k+(n+n)))) : Set (RealSpace k) :=
  {x | ∃ z ∈ regularDisc n s 1, Fin.append x (Grid.split z) ∈ W}

theorem equations {x : RealSpace k} {w : RealSpace (v+v)} {z : Space n} {u : Horizontal.Vector r}
    (hx : ∀ i, Q.den x i ≠ 0) :
    Equations P (Q.system (1 : Mat l) n m) H (Fin.append w x) z u ↔
      w = Grid.split (Q.pair x (P.rows z *ᵥ u)) := by
  have h := Q.equations_iff (1 : Mat l) H w x z (1 : Mat l) (P.rows z *ᵥ u) (one_mul _) hx
  simpa only [Equations,one_mulVec] using h

/-- Every parameter having a regular lift occurs in the selected
relation. All its outputs come from admissible endpoint vectors.
There is no assumption of a globally single-valued vector. -/
theorem select (hc : LeftCoefficients H P.left) (he : ∀ i, CircleSpectrum (S.monodromy i))
    (hw : FiberDescent.SignBudget id W D) (hv : Continues S (locus s W) Grid.join R)
    (hq : Q.regular (source s W)) :
    ∃ E : Set (RealSpace ((v+v)+k)),
      Psi _ E (Presentation.format n m s l r d B k ((v+v)+k)) (Presentation.degree n s l r B (b+1) k D) ∧
      (∀ x ∈ source s W, ∃ w, Fin.append w x ∈ E) ∧
      (∀ w x, Fin.append w x ∈ E → ∃ z ∈ regularDisc n s 1, Fin.append x (Grid.split z) ∈ W ∧
        ∃ u, R (Fin.append x (Grid.split z)) u ∧ w = Grid.split (Q.pair x (P.rows z *ᵥ u))) := by
  obtain ⟨E,hE,h₁,h₂⟩ := project P (Q.system (1 : Mat l) n m) H hc he hw hv
  refine ⟨E,hE,?_,?_⟩
  · rintro x ⟨z,hz,hx⟩
    obtain ⟨u,_,hu⟩ := h₂ z hz _ hx (Grid.join_split x z)
    refine ⟨Grid.split (Q.pair x (P.rows z *ᵥ u)),hu _ (Q.system_cartesian _ _ _ _ _) ?_⟩
    exact (equations P Q H (hq _ ⟨z,hz,hx⟩)).mpr rfl
  · intro w x hx
    obtain ⟨z,hz,hW,u,hu,heq⟩ := h₁ _ hx
    rw [Pairing.system_cartesian] at hW hu
    exact ⟨z,hz,hW,u,hu,(equations P Q H (hq _ ⟨z,hz,hW⟩)).mp heq⟩

theorem rational_graph (hc : LeftCoefficients H P.left) (he : ∀ i, CircleSpectrum (S.monodromy i))
    (hw : FiberDescent.SignBudget id W D) (f : RealSpace k → RealSpace (v+v))
    (hv : Continues S (locus s W) Grid.join (fun y u =>
      f (initial y) = Grid.split (Q.pair (initial y) (P.rows (Grid.join y) *ᵥ u))))
    (hq : Q.regular (source s W)) :
    Psi _ (valueGraph (source s W) f) (Presentation.format n m s l r d B k ((v+v)+k))
      (Presentation.degree n s l r B (b+1) k D) := by
  obtain ⟨E,hE,ht,hr⟩ := select P Q H hc he hw hv hq
  have hm (w x) (hx : Fin.append w x ∈ E) : x ∈ source s W ∧ w = f x := by
    obtain ⟨z,hz,hW,u,hu,heq⟩ := hr _ _ hx
    simp only [initial_append,Grid.join_split] at hu
    exact ⟨⟨z,hz,hW⟩,heq.trans hu.symm⟩
  have h : E = valueGraph (source s W) f := by
    ext y
    rw [← append_split y,mem_valueGraph]
    refine ⟨hm _ _,?_⟩
    rintro ⟨hx,heq⟩
    obtain ⟨w,hval⟩ := ht _ hx
    rwa [heq,← (hm _ _ hval).2]
  rwa [h] at hE


end SharpPeriods.Continuation
