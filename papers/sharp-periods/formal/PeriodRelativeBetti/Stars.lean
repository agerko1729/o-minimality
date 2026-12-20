module

public import PeriodRelativeBetti.Union
public import PeriodRelativeBetti.Affine

@[expose] public section

/-!
# Integral singular homology of arbitrary semialgebraic sets is finitely generated
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory unitInterval Cycles.Transport.Flags
open scoped Classical

namespace IntegralChains

variable {V : Type} [Fintype V] [PartialOrder V] (D : Set V)

def star (i : V) : Set (inside D) := {x | x.val i ≠ 0}

theorem open_star (i : V) : IsOpen (star D i) :=
  isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

private theorem mix_ne (x y : inside D) (h : ∀ i, x.val i ≠ 0 → y.val i ≠ 0)
    (t : I) (ht : t ≠ 0) (i : V) : mix t x.val y.val i ≠ 0 ↔ y.val i ≠ 0 := by
  constructor
  · intro he hy
    have hx : x.val i = 0 := not_ne_iff.mp (fun hh => h i hh hy)
    exact he (by simp [mix,hx,hy])
  · intro hy
    have h₀ : 0 < t.val := lt_of_le_of_ne t.2.1 (fun hh => ht (Subtype.ext hh.symm))
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) (x.property.1.1 i))
      (mul_pos h₀ (lt_of_le_of_ne (y.property.1.1 i) hy.symm))).ne'

private theorem mix_inside (x y : inside D) (h : ∀ i, x.val i ≠ 0 → y.val i ≠ 0)
    (t : I) : mix t x.val y.val ∈ inside D := by
  by_cases ht : t = 0
  · simp [ht]
  have he := mix_ne D x y h t ht
  obtain ⟨i,hi,hn,hmax⟩ := y.2.2.2
  exact ⟨mix_mem t x.2.1 y.2.1,fun j k hj hk => y.2.2.1 j k ((he j).mp hj) ((he k).mp hk),
    i,hi,(he i).mpr hn,fun j hj => hmax j ((he j).mp hj)⟩

/-- Each nonempty intersection contracts to the barycenter of
the indices of the stars. The selected indices belong to
the original domain, which need not be closed. -/
theorem star_inter (s : Finset V) (hs : (s : Set V) ⊆ D) (hn : s.Nonempty) :
    HasFinite (⋂ i ∈ s, star D i) := by
  let U := ⋂ i ∈ s, star D i
  change HasFinite U
  rcases U.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · rw [he]; exact empty _
  let F : Face V := ⟨s,hn⟩
  have eq (i : V) : center F i ≠ 0 ↔ i ∈ s := by simp [Cycles.Transport.Flags.center,F,hn.card_ne_zero]
  have hk : center F ∈ core D :=
    ⟨center_std F,fun i j hi hj => z.2.2.1 i j (mem_iInter₂.mp hz i ((eq i).mp hi))
      (mem_iInter₂.mp hz j ((eq j).mp hj)),fun i hi => hs ((eq i).mp hi)⟩
  let x : inside D := ⟨center F,core_subset D hk⟩
  have hx : x ∈ U := mem_iInter₂.mpr (fun i hi => (eq i).mpr hi)
  have h (y : U) : ∀ i, x.val i ≠ 0 → y.val.val i ≠ 0 :=
    fun i hi => mem_iInter₂.mp y.2 i ((eq i).mp hi)
  let g : C(I × ↥U,↥(inside D)) :=
    ⟨fun w => ⟨mix w.1 x.val w.2.val.val,mix_inside D x _ (h _) _⟩,
      (continuous_mix continuous_fst continuous_const (by fun_prop)).subtype_mk _⟩
  have h₀ (y : U) : g (0,y) = x := Subtype.ext (mix_zero _ _)
  have h₁ (y : U) : g (1,y) = y.val := Subtype.ext (mix_one _ _)
  apply contractible hx
  refine ⟨g,h₀,h₁,fun t y => ?_⟩
  by_cases ht : t = 0
  · rwa [ht,h₀]
  exact mem_iInter₂.mpr fun i hi => (mix_ne D _ _ (h y) t ht i).mpr (mem_iInter₂.mp y.2 i hi)

theorem finite_inside : HasFinite (inside D) := by
  let s := Finset.univ.filter (· ∈ D)
  refine finite_cover (star D) s (fun i _ => open_star D i) (fun x => ?_) (fun t ht hn => ?_)
  · obtain ⟨i,hi,hm⟩ := x.2.2.2
    exact ⟨i,by simp [s,hi],hm.1⟩
  · exact star_inter D t (fun _ hi => (Finset.mem_filter.mp (ht hi)).2) hn

theorem finite_faces {W : Type} [Fintype W] (A : Set (Face W)) : HasFinite (unionFaces A) :=
  FiniteType.homeo (finite_inside A) (onFaces A)

theorem semialgebraic {m : ℕ} {A : Set (SharpLN.LN.RealSpace m)} (ha : Stokes.Description.Described (· ∈ A)) :
    HasFinite A := by
  obtain ⟨_,D,_,e,_⟩ := faces_model ha ha
  exact FiniteType.homeo (finite_faces D) e

end IntegralChains

end SharpPeriods.RelativeBetti
