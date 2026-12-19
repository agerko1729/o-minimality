module

public import PeriodContinuation.Paths
public import PeriodContinuation.Components
public import PeriodDomains.Syntax

@[expose] public section

/-!
# Choosing one vector per component of a sector
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Matrix Filter

open scoped Topology Classical

variable {a n s r d : ℕ} {W : Set (RealSpace a)}

theorem joined_budget (h : FiberDescent.SignBudget id W d)
    {x y : RealSpace a} (hx : x ∈ W) (hy : y ∈ connectedComponentIn W x) : JoinedIn W x y := by
  obtain ⟨q,h₁,h₂,hq⟩ := h
  obtain ⟨F,hF,hsub,_⟩ := (show Invariant q W from hq).formula
  have hf := Volumes.Signs.of_formula F le_rfl
    (show Delineation.ListBound F.tests d from ⟨(Finset.card_le_card hsub).trans h₁,fun p hp => h₂ p (hsub hp)⟩)
  rw [hF] at hf
  exact joined_signs hf hx hy

variable {A : ℝ} {S : Horizontal.System n s r A}
    {z w : RealSpace a → Space n} {R : RealSpace a → Horizontal.Vector r → Prop}

theorem Continues.constants (h : Continues S W z R)
    (hs : FiberDescent.SignBudget id W d) (hw : ContinuousOn w W)
    (hz : ∀ x ∈ W, z x ∈ regularDisc n s 1)
    (hl : ∀ x ∈ W, Cover.proj s (w x) = z x) :
    ∃ c : RealSpace a → Horizontal.Vector r,
      (∀ x ∈ W, R x (S.normalized (w x) *ᵥ c x)) ∧
      (∀ x ∈ W, ∀ y ∈ connectedComponentIn W x, c y = c x) := by
  let Fits := fun (V : Set (RealSpace a)) u => ∀ y ∈ V, R y (S.normalized (w y) *ᵥ u)
  let c := fun V => if hc : ∃ u, Fits V u then hc.choose else 0
  refine ⟨fun x => c (connectedComponentIn W x),fun x hx => ?_,fun x _ y hy => ?_⟩
  · obtain ⟨u,hu⟩ := h.lift hw hz hl hx
    have hv : ∃ u, Fits (connectedComponentIn W x) u :=
      ⟨u,fun y hy => hu _ (joined_budget hs hx hy)⟩
    change R x (S.normalized (w x) *ᵥ c (connectedComponentIn W x))
    simp only [c,dite_eq_left hv]
    exact hv.choose_spec _ (mem_connectedComponentIn hx)
  · exact congrArg c (connectedComponentIn_eq hy).symm

variable {U : Set (RealSpace (a+(n+n)))} {J : RealSpace (a+(n+n)) → Horizontal.Vector r → Prop}

/-- The incidence relation restricted to regular points of the inner disc. -/
def locus (s : ℕ) (U : Set (RealSpace (a+(n+n)))) :=
  U ∩ Grid.join ⁻¹' regularDisc n s 1

theorem Continues.sector (h : Continues S (locus s U) Grid.join J) (hs : FiberDescent.SignBudget id U d)
    (i : Grid.Index s) :
    let T := Grid.restrict S.axes i U
    let f := fun x => Grid.lift i (Grid.join x)
    ∃ v : RealSpace (a+(n+n)) → Horizontal.Vector r, (∀ x ∈ T, J x (v x)) ∧
      (∀ x ∈ T, ∀ y ∈ connectedComponentIn T x, S.coefficient f v y = S.coefficient f v x) := by
  intro T f
  have hf : ContinuousOn f T := fun _ hx =>
    ((Grid.lift_analytic S.axes i _ hx.2.2).continuousAt.comp Grid.join_continuous.continuousAt).continuousWithinAt
  have hz : ∀ x ∈ T, Grid.join x ∈ regularDisc n s 1 :=
    fun _ hx => ⟨hx.2.1,Grid.regular _ _ hx.2.2⟩
  have he : ∀ x ∈ T, Cover.proj s (f x) = Grid.join x :=
    fun _ hx => Grid.proj_lift S.axes i hx.2.1 hx.2.2
  have hm : T ⊆ locus s U := fun x hx => ⟨hx.1,hz x hx⟩
  obtain ⟨c,hc,hh⟩ := (h.mono hm).constants (Grid.restrict_budget _ _ hs) hf hz he
  let v := fun x => S.normalized (f x) *ᵥ c x
  have hv (x) (hx : x ∈ T) : S.coefficient f v x = c x := by
    have hdom : f x ∈ Cover.domain n s A := by
      change Cover.proj s (f x) ∈ polydisc n A
      rw [he _ hx]
      exact fun j => ((hz _ hx).1 j).trans S.radius
    change S.inverse (f x) *ᵥ (S.normalized (f x) *ᵥ c x) = c x
    rw [mulVec_mulVec,(S.inverse_spec.2 _ hdom).1,one_mulVec]
  exact ⟨v,hc,fun x hx y hy => (hv _ (connectedComponentIn_subset _ _ hy)).trans ((hh x hx y hy).trans (hv x hx).symm)⟩


end SharpPeriods.Continuation
