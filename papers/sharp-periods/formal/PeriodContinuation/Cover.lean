module

public import PeriodContinuation.Readout

@[expose] public section

/-!
# Assembling the readouts of charts with auxiliary coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Volumes Converse SharpLN.Filtration

variable {b v : ℕ} {L : Assignment} {U : Set (RealSpace b)}
  {V : RealSpace b → RealSpace v → Prop}

theorem image_copy {k m : ℕ} {T : Set (RealSpace k)} {p : RealSpace k → RealSpace m}
    (h : Def L T) (hp : Copy p) : Def L (p '' T) := by
  obtain ⟨σ,hσ⟩ := hp
  rw [show p = (fun x => x ∘ σ) from funext fun x => funext (hσ x)]
  exact h.image_comp _

theorem outputs_image {k : ℕ} (p : RealSpace k → RealSpace b) (X : Set (RealSpace k))
    (hp : Copy p) (hx : Def L (outputs X (fun t => V (p t)))) :
    Def L (outputs (p '' X) V) := by
  let q := fun x : RealSpace (k+v) => Fin.append (p (initial x)) (suffix x)
  have hq : Copy q := (hp.comp (Copy.left k v)).append (Copy.right k v)
  have he : outputs (p '' X) V = q '' outputs X (fun t => V (p t)) := by
    ext y
    constructor
    · rintro ⟨⟨t,ht,he⟩,hv⟩
      refine ⟨Fin.append t (suffix y),?_,?_⟩
      · simpa only [outputs,mem_ofPred_eq,initial_append,suffix_append,he] using And.intro ht hv
      · simp only [q,initial_append,suffix_append,he,append_split]
    · rintro ⟨t,⟨ht,hv⟩,rfl⟩
      simp only [outputs,mem_ofPred_eq,q,initial_append,suffix_append]
      exact ⟨⟨initial t,ht,rfl⟩,hv⟩
  rw [he]
  exact image_copy hx hq

/-- Charts can use different ambient dimensions. Only the indicated
coordinates are retained in the base. Overlaps are allowed. -/
theorem cover {ι : Type*} [Finite ι] {k : ι → ℕ} (X : (i : ι) → Set (RealSpace (k i)))
    (p : (i : ι) → RealSpace (k i) → RealSpace b) (hp : ∀ i, Copy (p i))
    (he : U = ⋃ i, p i '' X i)
    (hx : ∀ i, Def L (outputs (X i) (fun t => V (p i t)))) : Def L (outputs U V) := by
  have hh (i : ι) := outputs_image (p i) (X i) (hp i) (hx i)
  rw [show outputs U V = ⋃ i, outputs (p i '' X i) V by
    ext z
    simp only [outputs,mem_ofPred_eq,he,mem_iUnion,exists_and_right]]
  exact definable_iUnion_of_finite hh


end SharpPeriods.Continuation
