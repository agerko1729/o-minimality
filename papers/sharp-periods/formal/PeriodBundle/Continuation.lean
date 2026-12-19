module

public import PeriodBundle.Incidence
public import PeriodContinuation.Cover

@[expose] public section

/-!
# Qualitative inclusion of all frame-wise transported scalar germs
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Pulling path-independent scalar continuation through a logarithmic chart
-/

section Continue

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Horizontal Volumes
open Stokes.Description
open Converse (Def)
open scoped Matrix

variable {j v k d : ℕ} (U : Set (RealSpace (k+(j+j))))
  (E : Set (RealSpace ((k+d)+(v+v)))) (V : RealSpace k → RealSpace d → Prop)

def read (E : Set (RealSpace ((k+d)+(v+v)))) (x : RealSpace k) (q : Space v) (y : RealSpace d) :=
  Fin.append (Fin.append x y) (Grid.split q) ∈ E

namespace Sheet

variable (P : Sheet j v)

/-- Pathwise condition in the original meromorphic frame.
Neither a disc nor an auxiliary differential system appears here. -/
def Continues : Prop :=
  ∀ x ∈ P.source U, ∃ c : Horizontal.Vector P.r, ∀ y (γ : Path x y), (∀ t, γ t ∈ P.source U) →
    ∃ w : unitInterval → Horizontal.Vector P.r,
      P.connection.Branch univ (fun t => Grid.join (γ t)) w ∧ w 0 = c ∧
      ∀ z, read E (initial y) (P.result (Grid.join y) (w 1)) z ↔ V (initial y) z

end Sheet

namespace Patch

variable (T : Patch j v)

theorem continued (h : T.P.Continues U E V) :
    Continuation.Continues T.system (Continuation.locus T.D.s (T.incidence U)) Grid.join
      (Continuation.agrees T.presentation (T.P.outputMap ⁻¹' E) (fun w => V (initial w))) := by
  let W := Continuation.locus T.D.s (T.incidence U)
  have H (x : RealSpace (T.width k)) (hx : x ∈ W) := (T.incidence_iff U hx.2).mp hx.1
  intro x hx
  obtain ⟨c,hc⟩ := h (initial x) (H x hx).1
  refine ⟨c,fun y γ hγ => ?_⟩
  have hd : Continuous (initial : RealSpace (T.width k) → RealSpace (T.P.aux k)) :=
    continuous_pi fun i => continuous_apply (i.castAdd _)
  let p := γ.map hd
  obtain ⟨w,hw,h₀,h₁⟩ := hc (initial y) p (fun i => (H _ (hγ i)).1)
  have hy : y ∈ W := γ.target ▸ hγ 1
  refine ⟨w,T.P.connection.branch_pull T.D hw (fun i _ => (H _ (hγ i)).2),h₀,fun z => ?_⟩
  rw [mem_preimage,Sheet.output_at,← (H _ hy).2,T.recover hy.2,(H _ hy).2]
  exact h₁ z

theorem definable (hU : Described (· ∈ U)) (hE : Def Leaves E) (h : T.P.Continues U E V) :
    Def Leaves (Continuation.outputs (Continuation.source T.D.s (T.incidence U)) (fun t => V (initial t))) := by
  obtain ⟨m,p,b,H,⟨hc⟩⟩ := T.coefficients
  obtain ⟨D,hw⟩ := T.budget U hU
  exact Continuation.readout T.presentation H hc T.circles hw (T.P.output_def hE) (T.continued U E V h)

theorem source_image : initial '' Continuation.source T.D.s (T.incidence U) =
    {x : RealSpace k | ∃ y, related U x y ∧ T.covers y} := by
  ext x
  constructor
  · rintro ⟨w,⟨z,hz,hw⟩,rfl⟩
    have hi := (T.incidence_iff U (w := Fin.append w (Grid.split z)) (by rwa [Grid.join_split])).mp hw
    simp only [initial_append,Grid.join_split] at hi
    exact ⟨_,hi.1.2,z,hz,congrArg T.P.base hi.2⟩
  · rintro ⟨y,hy,z,hz,hb⟩
    let w := Fin.append x (Grid.split (T.D.lift z))
    refine ⟨w,⟨z,hz,?_⟩,initial_append ..⟩
    rw [T.incidence_iff U (by rwa [Grid.join_split])]
    simp only [initial_append,Grid.join_split,w,Sheet.source,mem_ofPred_eq,hb,and_true]
    exact ⟨T.D.into_good (Affine.Model.to_large _ (by norm_num) hz),hy⟩

end Patch

end Continue

/-!
## Qualitative inclusion of all frame-wise transported scalar germs
-/

section Global

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Horizontal Volumes
open Stokes.Description
open Converse (Def)

variable {j v k d : ℕ} {B : Set (Space j)} {Q : Sheet j v → Prop} {U : Set (RealSpace (k+(j+j)))}
  {E : Set (RealSpace ((k+d)+(v+v)))} {V : RealSpace k → RealSpace d → Prop}

theorem Covered.definable (h : Covered B Q) (hU : Described (· ∈ U))
    (hB : ∀ x y, related U x y → y ∈ B) (hE : Def Leaves E)
    (hp : ∀ P, Q P → P.Continues U E V) : Def Leaves (Continuation.outputs (domain U) V) := by
  obtain ⟨s,hs,hq⟩ := h
  let X (i : s) := Continuation.source i.val.D.s (i.val.incidence U)
  let p (i : s) : RealSpace (i.val.P.aux k) → RealSpace k := initial
  have he : domain U = ⋃ i, p i '' X i := by
    ext x
    simp only [mem_iUnion,X,p,Patch.source_image,domain,mem_ofPred_eq]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨i,hi,hj⟩ := hq y (hB _ _ hy)
      exact ⟨⟨i,hi⟩,y,hy,hj⟩
    · rintro ⟨_,y,hy,_⟩; exact ⟨y,hy⟩
  exact Continuation.cover X p (fun _ => Copy.left ..) he
    (fun i => i.val.definable U E V hU hE (hp _ (hs _ i.property)))

theorem Compactification.definable (Y : Compactification B Q) (hU : Described (· ∈ U))
    (hB : ∀ x y, related U x y → y ∈ B) (hE : Def Leaves E)
    (hp : ∀ P, Q P → P.Continues U E V) : Def Leaves (Continuation.outputs (domain U) V) :=
  Y.cover.definable hU hB hE hp

theorem etale_definable {m : ℕ} (Y : Projective m) (ι : B → Cyclic.Ambient m) (hi : ∀ y, ι y ∈ Y.space)
    (hU : Described (· ∈ U)) (hB : ∀ x y, related U x y → y ∈ B) (hE : Def Leaves E)
    (hf : ∀ x ∈ Y.space, ∃ P : Sheet j v, P.Continues U E V ∧ Nonempty (EtaleAt ι P x)) :
    Def Leaves (Continuation.outputs (domain U) V) :=
  (etale_cover ι Y hi hf).definable hU hB hE (fun _ h => h)

end Global

end
end SharpPeriods.Bundle
