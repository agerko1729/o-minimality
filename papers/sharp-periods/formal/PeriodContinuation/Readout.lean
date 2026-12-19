module

public import PeriodContinuation.Select
public import PeriodConverse.Logic

@[expose] public section

/-!
# Definable readouts of a transported germ in any algebraic frame
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Matrix Exponential Volumes Converse

variable {n s l r m d B k v D : ℕ} {S : Horizontal.System n s r 16}
  (P : Horizontal.Presentation S l) (H : ComplexSystem n m s d B 16)
  {W : Set (RealSpace (k+(n+n)))}

/-- The coefficients and frame change may be recorded among the
parameter coordinates. The resulting output relation can even have
multiple values, provided that it is independent of continuation. -/
def agrees (T : Set (RealSpace ((k+v)+(l+l)))) (V : RealSpace k → RealSpace v → Prop)
    (x : RealSpace (k+(n+n))) (u : Horizontal.Vector r) :=
  ∀ y, Fin.append (Fin.append (initial x) y) (Grid.split (P.rows (Grid.join x) *ᵥ u)) ∈ T ↔ V (initial x) y

def outputs (U : Set (RealSpace k)) (V : RealSpace k → RealSpace v → Prop) : Set (RealSpace (k+v)) :=
  {w | initial w ∈ U ∧ V (initial w) (suffix w)}

theorem readout (hc : LeftCoefficients H P.left) (he : ∀ i, CircleSpectrum (S.monodromy i))
    (hw : FiberDescent.SignBudget id W D) {T : Set (RealSpace ((k+v)+(l+l)))}
    (hT : Def Leaves T) {V : RealSpace k → RealSpace v → Prop}
    (hv : Continues S (locus s W) Grid.join (agrees P T V)) : Def Leaves (outputs (source s W) V) := by
  obtain ⟨E,hE,h₁,h₂⟩ := select P (Pairing.identity k l) H hc he hw hv (Pairing.identity_regular _)
  have hmem (u : RealSpace (l+l)) (x : RealSpace k) (hx : Fin.append u x ∈ E) :
      x ∈ source s W ∧ ∀ y, Fin.append (Fin.append x y) u ∈ T ↔ V x y := by
    obtain ⟨z,hz,hw',a,ha,hu⟩ := h₂ _ _ hx
    have hid := congrFun (Pairing.identity_value (fun _ : RealSpace k => P.rows z *ᵥ a)) x
    change Grid.split ((Pairing.identity k l).pair x (P.rows z *ᵥ a)) = _ at hid
    refine ⟨⟨z,hz,hw'⟩,?_⟩
    rw [hu,hid]
    simpa only [agrees,initial_append,Grid.join_split] using ha
  let f := fun y : RealSpace ((k+v)+(l+l)) => Fin.append (suffix y) (initial (initial y) : RealSpace k)
  have hf : Copy f := (Copy.right (k+v) (l+l)).append ((Copy.left k v).comp (Copy.left (k+v) (l+l)))
  have hh : Def Leaves (f ⁻¹' E ∩ T) := (Def.copy (Language.definable_of_cost hE) hf).inter hT
  have heq : outputs (source s W) V = {y | ∃ u, Fin.append y u ∈ f ⁻¹' E ∩ T} := by
    ext y
    simp only [outputs,mem_ofPred_eq,mem_inter_iff,mem_preimage,f,suffix_append,initial_append]
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨u,hu⟩ := h₁ _ hx
      have ha := ((hmem _ _ hu).2 (suffix y)).mpr hy
      rw [append_split] at ha
      exact ⟨u,hu,ha⟩
    · rintro ⟨u,hu,hy⟩
      obtain ⟨hx,hp⟩ := hmem _ _ hu
      exact ⟨hx,(hp _).mp (by rwa [append_split])⟩
  rw [heq]
  exact hh.exists_append


end SharpPeriods.Continuation
