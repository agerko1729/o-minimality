module

public import PeriodRelativeBettiNerve.Deform
public import PeriodRelativeBetti.Affine

@[expose] public section

/-!
# Semialgebraic pairs admit relative neighborhood deformations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set unitInterval Cycles.Transport
open Flags hiding inside
open scoped Classical

variable {V : Type} [Fintype V] [PartialOrder V] {D E : Set V} {x : Vector V}

theorem core_retract (hx : x ∈ Flags.inside D) (h : 0 < mass E x) : retract E x ∈ core E := by
  have e (i : V) : retract E x i ≠ 0 ↔ i ∈ E ∧ x i ≠ 0 := by
    by_cases hi : i ∈ E <;> simp [retract,keep,hi,h.ne']
  refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr h.le) (keep_nonneg hx.1 E i),?_⟩,
    fun i j hi hj => hx.2.1 i j ((e i).mp hi).2 ((e j).mp hj).2,fun i hi => ((e i).mp hi).1⟩
  simp only [retract,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact inv_mul_cancel₀ h.ne'

theorem keep_face (hx : x ∈ Flags.inside D) (h : 0 < mass E x) (t : I) (ht : t ≠ 1) :
    mix t x (retract E x) ∈ Flags.inside D := by
  have he := core_retract hx h
  have hh : 0 < 1-t.val := sub_pos.mpr (lt_of_le_of_ne t.2.2 (fun e => ht (Subtype.ext e)))
  have hm (i : V) : mix t x (retract E x) i ≠ 0 ↔ x i ≠ 0 := by
    by_cases e : x i = 0
    · by_cases hv : i ∈ E <;> simp [mix,retract,keep,hv,e]
    have hi : 0 < mix t x (retract E x) i :=
      add_pos_of_pos_of_nonneg (mul_pos hh (lt_of_le_of_ne (hx.1.1 i) (Ne.symm e)))
        (mul_nonneg t.2.1 (he.1.1 i))
    exact iff_of_true hi.ne' e
  obtain ⟨i,hi,hx'⟩ := hx.2.2
  exact ⟨mix_mem t hx.1 he.1,fun j k hj hk => hx.2.1 j k ((hm j).mp hj) ((hm k).mp hk),
    i,hi,(hm i).mpr hx'.1,fun j hj => hx'.2 j ((hm j).mp hj)⟩

theorem deforms_inside (D E : Set V) : Deforms {x : Flags.inside D | x.val ∈ Flags.inside E} := by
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
  refine ⟨U,ho,fun x hx => mass_pos (h x hx),⟨{
    H := ⟨fun z => ⟨_,hd z.1 z.2⟩,
      (continuous_mix continuous_fst (hc.comp continuous_snd) (hr.comp continuous_snd)).subtype_mk _⟩
    start := fun z => Subtype.ext (mix_zero _ _)
    finish := ?_
    within := fun _ _ => mem_univ _
    relative := ?_ }⟩⟩
  · intro x
    change mix 1 _ _ ∈ Flags.inside E
    rw [mix_one]
    exact inside_mono inter_subset_left (ha x)
  exact fun t x hx => deform_mem (h x.1 hx) hx t

open SharpLN.LN (RealSpace)
open Stokes.Description (Described)

theorem deforms_real {m : ℕ} {A B : Set (RealSpace m)}
    (ha : Described (· ∈ A)) (hb : Described (· ∈ B)) : Deforms ((Subtype.val : A → _) ⁻¹' B) := by
  obtain ⟨_,D,E,e,h,_⟩ := RelativeBetti.faces_model ha hb
  refine (deforms_inside D E).homeo ((onFaces D).trans e) fun x => ?_
  exact (blend_mem_faces (inside_full x.property)).symm.trans (h (onFaces D x))

end SharpPeriods.Hyperdescent
