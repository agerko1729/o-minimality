module

public import PeriodRelativeBettiBaseChange.Deform
public import PeriodRelativeBettiNerve.Tame

@[expose] public section

/-!
# Simultaneous triangulation of a subspace and a closed marking
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open SharpLN.LN Set unitInterval Cycles.Transport Hyperdescent
open scoped Classical
open Triangulating (Frame Low)
open Cycles.Size (Fits)
open Stokes.Description (Described)
open Flags
namespace Marked

theorem faces_model {m : ℕ} {A Z W : Set (RealSpace m)} (ha : Described (· ∈ A)) (hz : Described (· ∈ Z))
    (hw : Described (· ∈ W)) :
    ∃ (v : ℕ) (D E M : Set (Face (Fin v))) (e : ↥(unionFaces D) ≃ₜ ↥A),
      (∀ x, x.val ∈ unionFaces E ↔ (e x).val ∈ Z) ∧ (∀ x, x.val ∈ unionFaces M ↔ (e x).val ∈ W) := by
  let B := Bundle.mk (fun _ : RealSpace 0 => A) (fun _ => Z)
  let F : Frame (RealSpace m) m := ⟨ContinuousMap.id _,Topology.IsEmbedding.id⟩
  let N := m + ha.choose + hz.choose + hw.choose + 1
  have low (U : Set (RealSpace m)) (h : Described (· ∈ U)) (hh : h.choose ≤ N) :
      Low N 0 (· ∈ F.incidence (fun _ : RealSpace 0 => U)) := by
    change Low N 0 (fun z => Boxes.suffix z ∈ id '' U)
    rw [image_id]
    exact (Low.of_signs h.choose_spec (Fits.start hh)).copy (Volumes.Copy.right 0 m)
  obtain ⟨_,_,hg⟩ := Triangulating.hardt (B := B) (P := fun _ : Unit => fun _ => W)
    (Fits.start (show 0+m ≤ N by unfold N; omega)) (Fits.start (by simp [N]))
    (low A ha (by unfold N; omega)) (low Z hz (by unfold N; omega)) (fun _ => low W hw (by unfold N; omega))
  obtain ⟨L⟩ := hg {0} (singleton_nonempty _) (by rintro _ rfl _ rfl; exact fun _ _ => Iff.rfl)
  let Q := L.product
  exact ⟨_,Q.parts B.locus,Q.relative,_,Q.fiber Q.point,Q.preserves L.relative Q.point,fun x => Q.labels _ (L.preserves ()) (Q.point,x)⟩

variable {V : Type} [Fintype V] [PartialOrder V]

theorem deforms_inside (D E M : Set V) (hm : IsClosed {x : Flags.inside D | x.val ∈ Flags.inside M}) :
    Deforms {x : Flags.inside D | x.val ∈ Flags.inside E} {x | x.val ∈ Flags.inside M} := by
  let F := E ∩ D
  let U := {x : Flags.inside D | 0 < mass F x.val}
  have ho : IsOpen U := isOpen_lt continuous_const ((mass_continuous F).comp continuous_subtype_val)
  have h (x : Flags.inside D) (hx : x.val ∈ Flags.inside E) : x.val ∈ Flags.inside F := by
    obtain ⟨i,hi,hi'⟩ := hx.2.2
    obtain ⟨j,hj,hj'⟩ := x.2.2.2
    exact ⟨hx.1,hx.2.1,i,⟨hi,hi'.unique hj' ▸ hj⟩,hi'⟩
  let u (x : U) := x.val.val
  have hc : Continuous u := continuous_subtype_val.comp continuous_subtype_val
  have hr : Continuous fun x => retract F (u x) :=
    (((mass_continuous F).comp hc).inv₀ fun x => x.2.ne').smul ((keep_continuous F).comp hc)
  have ha (x : U) : retract F (u x) ∈ Flags.inside F := core_subset _ (core_retract x.1.2 x.2)
  have hd (t : I) (x : U) : mix t (u x) (retract F (u x)) ∈ Flags.inside D := by
    by_cases e : t = 1
    · rw [e,mix_one];exact inside_mono inter_subset_right (ha x)
    exact keep_face x.1.2 x.2 t e
  let K : C(I × U,Flags.inside D) := ⟨fun z => ⟨_,hd z.1 z.2⟩,
      (continuous_mix continuous_fst (hc.comp continuous_snd) (hr.comp continuous_snd)).subtype_mk _⟩
  refine ⟨U,ho,fun x hx => mass_pos (h x hx),⟨{
    H := K
    start := fun z => Subtype.ext (mix_zero _ _)
    finish := ?_
    within := fun _ _ => mem_univ _
    relative := ?_
    marked := ?_ }⟩⟩
  · intro x
    change mix 1 _ _ ∈ Flags.inside E
    rw [mix_one]
    exact inside_mono inter_subset_left (ha x)
  · exact fun t x hx => deform_mem (h x.1 hx) hx t
  intro t x hx
  change K (t,x) ∈ {v | v.val ∈ Flags.inside M}
  have he : IsClosed {t : I | (K (t,x)).val ∈ Flags.inside M} :=
    hm.preimage (K.continuous.comp (continuous_id.prodMk continuous_const))
  have hg : ({1}ᶜ : Set I) ⊆ {t : I | (K (t,x)).val ∈ Flags.inside M} :=
    fun u hu => keep_face hx x.2 u hu
  exact closure_minimal hg he (dense_compl_singleton (1 : I) t)


theorem deforms_real {m : ℕ} {A Z W : Set (RealSpace m)}
    (ha : Described (· ∈ A)) (hz : Described (· ∈ Z)) (hw : Described (· ∈ W))
    (hc : IsClosed ((Subtype.val : A → _) ⁻¹' W)) :
    Deforms ((Subtype.val : A → _) ⁻¹' Z) ((Subtype.val : A → _) ⁻¹' W) := by
  obtain ⟨_,D,E,M,e,he,hm⟩ := faces_model ha hz hw
  let f := (onFaces D).trans e
  have h (x : Flags.inside D) : x.val ∈ Flags.inside M ↔ (f x).val ∈ W :=
    (blend_mem_faces (inside_full x.2)).symm.trans (hm (onFaces D x))
  have h' : IsClosed {x : Flags.inside D | x.val ∈ Flags.inside M} := by
    rw [show {x : Flags.inside D | x.val ∈ Flags.inside M} = f ⁻¹' (Subtype.val ⁻¹' W) from Set.ext h]
    exact hc.preimage f.continuous
  refine (deforms_inside D E M h').homeo f (fun x => ?_) h
  exact (blend_mem_faces (inside_full x.2)).symm.trans (he (onFaces D x))

end Marked

end SharpPeriods.RelativeBetti.BaseChange
