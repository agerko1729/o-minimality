module

public import Speissegger.Frechet.Read
public import Speissegger.Frechet.Named
public import Speissegger.Frechet.Flow

@[expose] public section

/-! # Joint definability of the normalized arc -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Hilbert16.Assembly
set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {O : Set Plane} {T : Set Atom}

theorem def_axis {f : A → Plane} (h : DefMap T univ f) (i : Bool) :
    DefMap T univ (fun p => Geometry.axis i (f p)) := by
  cases i
  · exact h.snd
  exact h.fst

theorem def_linear {s t r : A → ℝ} (hs : DefMap T univ s) (ht : DefMap T univ t)
    (hr : DefMap T univ r) : DefMap T univ (fun p => linear (s p) (t p) (r p)) :=
  hs.add (hr.smul (ht.sub hs))

abbrev arc (V : A × Plane → Plane) (O : Set Plane) (i : Bool) (w : A × Ends) :=
  shape (field V w.1) O i w.2.1 w.2.2

theorem Rules.arc (h : Rules V B O) {H : Set (A × Plane)} (hh : Definable sourceAtoms H)
    (hs : ∀ a ∈ B, sliceAt H a ⊆ O) (i : Bool) :
    DefMap sourceAtoms (rays V B O H i ×ˢ I) (fun z => Frechet.arc V O i z.1 z.2) := by
  let K := {w : A × Plane | w.2 ∈ O}
  have hk : Definable sourceAtoms K := DefMap.var.snd.test h.phase
  let G := rays V B O H i ×ˢ I
  let Z := ((A × Ends) × ℝ) × Plane
  have hG : Definable sourceAtoms G := def_prod (h.named_rays hh hs i) (def_interval DefMap.var)
  let p := DefMap.var (T := sourceAtoms) (X := Z)
  let x := p.fst.fst.snd.fst
  let y := p.fst.fst.snd.snd
  have hcoord := def_eq (def_axis p.snd i) (def_linear (def_axis x i) (def_axis y i) p.fst.snd)
  have hr := (p.fst.fst.fst.pair (x.pair p.snd)).test (h.named_rays hk (fun _ _ => Subset.rfl) i)
  have he : graphOn G (fun w => Frechet.arc V O i w.1 w.2) =
      {w : Z | w.1 ∈ G ∧ w.2 ∈ O ∧
        (w.2 = w.1.1.2.1 ∨ (w.1.1.1,w.1.1.2.1,w.2) ∈ rays V B O K i) ∧
        Geometry.axis i w.2 = linear (Geometry.axis i w.1.1.2.1) (Geometry.axis i w.1.1.2.2) w.1.2} := by
    apply Set.ext
    rintro ⟨⟨⟨a,x,y⟩,r⟩,z⟩
    refine and_congr_right fun ⟨⟨⟨ha,hx,hy⟩,hp⟩,ht⟩ => ?_
    rw [show Frechet.arc V O i (a,x,y) r = z ↔ _ from
      (hp.shape (h.analytic a ha) hx hy (hs a ha)).2 r ht z]
    refine and_congr_right fun hz => and_congr (or_congr Iff.rfl ?_) Iff.rfl
    exact ⟨fun hh => ⟨⟨ha,hx,hz⟩,hh⟩,And.right⟩
  change DulacOmin.Definable sourceAtoms (DulacOmin.graphOn G _)
  rw [he]
  exact (p.fst.test hG).inter ((p.snd.test h.phase).inter (((def_eq p.snd x).union hr).inter hcoord))

end Speissegger.Frechet
