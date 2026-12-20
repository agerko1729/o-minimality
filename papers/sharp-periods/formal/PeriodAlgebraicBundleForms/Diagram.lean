module

public import PeriodAlgebraicBundleForms.Affine
public import PeriodCoframe.Connecting

@[expose] public section

/-! # Finite-dimensional cohomology of a triangular diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms

variable {J K : Type} [Field K] (M : J → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
    (d : ∀ j, M j → M j) (l : J → ℕ) (T : Module.End K (∀ j,M j))

def ZeroBelow (k : ℕ) (w : ∀ j, M j) := ∀ j, l j < k → w j = 0

structure Triangular : Prop where
  square : ∀ w, T (T w) = 0
  lead : ∀ k w, ZeroBelow M l k w → ∀ j, l j ≤ k → T w j = d j (w j)

namespace Triangular
variable {M l T d} (N : ∀ j, Representation K (M j) (d j)) (h : Triangular M d l T)

def closed (k : ℕ) : Submodule K (∀ j, M j) where
  carrier := {w | T w = 0 ∧ ZeroBelow M l k w}
  add_mem' ha hb := ⟨by rw [map_add,ha.1,hb.1,add_zero],fun _ e => by rw [Pi.add_apply,ha.2 _ e,hb.2 _ e,add_zero]⟩
  zero_mem' := ⟨map_zero _,fun _ _ => rfl⟩
  smul_mem' a _ hv := ⟨by rw [map_smul,hv.1,smul_zero],fun _ e => by rw [Pi.smul_apply,hv.2 _ e,smul_zero]⟩

def code (k : ℕ) (j : J) (hj : l j = k) :
    closed (l := l) (T := T) k →ₗ[K] (N j).C.Z :=
  let f := (N j).code.toLinearMap.comp ((LinearMap.proj j).comp (closed k).subtype)
  f.codRestrict _ (by
    intro v
    change (N j).C.d ((N j).code (v.val j)) = 0
    rw [← (N j).rule,← h.lead k v.val v.property.2 j hj.le,v.property.1,Pi.zero_apply,map_zero])

def grade (k : ℕ) :
    closed (l := l) (T := T) k →ₗ[K] (∀ j : {i // l i = k}, (N j).C.H) :=
  LinearMap.pi fun j => (N j.val).C.cls.comp (h.code N k j j.property)

theorem lift (k : ℕ) (v : closed (l := l) (T := T) k) (hv : h.grade N k v = 0) :
    ∃ w, v.val - T w ∈ closed (l := l) (T := T) (k+1) := by
  have e (j : J) : ∃ a : M j, (l j < k → a = 0) ∧ (l j = k → d j a = v.val j) := by
    by_cases hj : l j = k
    · have hh := congrFun hv ⟨j,hj⟩
      obtain ⟨u,hu⟩ := ((N j).C.exact (h.code N k j hj v)).mp hh
      refine ⟨(N j).code.symm u,by omega,fun _ => (N j).code.injective ?_⟩
      rw [(N j).rule,LinearEquiv.apply_symm_apply]
      exact hu
    exact ⟨0,fun _ => rfl,fun t => (hj t).elim⟩
  choose w hw ew using e
  refine ⟨w,?_,fun j hj => ?_⟩
  · rw [map_sub,h.square,v.property.1,sub_self]
  have eh := h.lead k w hw j (Nat.le_of_lt_succ hj)
  rw [Pi.sub_apply,eh]
  by_cases he : l j = k
  · rw [ew j he,sub_self]
  have ek : l j < k := by omega
  have e0 : d j 0 = 0 := (N j).code.injective (by rw [(N j).rule,map_zero,map_zero])
  rw [hw j ek,v.property.2 j ek,e0,sub_self]
end Triangular

end SharpPeriods.AlgebraicBundleForms


end

/-! ## Passing finite-dimensional cohomology through the node filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms.Triangular

open AlgebraicBundlePush
variable {J K A B E : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

theorem finite_range (f : A →ₗ[K] E) (g : A →ₗ[K] B) [Module.Finite K B]
    (W : Submodule K E) (hw : W.FG) (ht : ∀ x, g x = 0 → f x ∈ W) : f.range.FG := by
  have hg : g.range.FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨V,hv,he⟩ := lift_fg g g.range hg le_rfl
  refine ((hv.map f).sup hw).of_le ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,hz,ez⟩ := he (show g x ∈ g.range from ⟨_,rfl⟩)
  rw [← sub_add_cancel x z,map_add,add_comm]
  exact Submodule.add_mem_sup ⟨z,hz,rfl⟩ (ht _ (by rw [map_sub,ez,sub_self]))

variable {M : J → Type} [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
    {d : ∀ j, M j → M j} {l : J → ℕ} {T : Module.End K (∀ j,M j)}
    (N : ∀ j, Representation K (M j) (d j)) (h : Triangular M d l T)
    (f : (∀ j,M j) →ₗ[K] E) (hf : ∀ x, f (T x) = 0)

def atLevel (k : ℕ) := f.comp (closed (l := l) (T := T) k).subtype
variable [Fintype J]
include N h hf in
theorem finite (he : ∀ y, ∃ x, T x = 0 ∧ f x = y) : Module.Finite K E := by
  let g := atLevel (l := l) (T := T) f
  let m := Finset.univ.sup l + 1
  have H₀ : (g m).range.FG := by
    refine Submodule.fg_bot.of_le ?_
    rintro _ ⟨v,rfl⟩
    have e : v.val = 0 := funext fun j => v.property.2 j (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)))
    change f v.val = 0
    rw [e,map_zero]
  have step (k) (ih : (g (k+1)).range.FG) : (g k).range.FG := by
    let _ (j : {i // l i = k}) := (N j.val).finite
    refine finite_range (g k) (h.grade N k) _ ih fun x hx => ?_
    obtain ⟨w,hw⟩ := h.lift N k x hx
    refine ⟨⟨_,hw⟩,?_⟩
    change f (x.val - T w) = f x.val
    rw [map_sub,hf,sub_zero]
  have H : (g 0).range.FG := Nat.decreasingInduction (motive := fun k _ => (g k).range.FG)
    (fun i _ e => step i e) H₀ (Nat.zero_le m)
  have heq : (g 0).range = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨v,hv,ee⟩ := he x
    exact ⟨⟨v,hv,fun _ e => (not_lt_of_ge (Nat.zero_le _) e).elim⟩,ee⟩
  exact ⟨heq ▸ H⟩

end SharpPeriods.AlgebraicBundleForms.Triangular


end

/-! ## Finite-dimensional algebraic de Rham cohomology of a smooth diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms.Diagram

variable {J K : Type} [Field K] [CharZero K] [Fintype J] {B : Cartan.Index J}
    {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    {T : Coframe.Diagram K B R} (h : T.Complex)

attribute [local instance] seriesModule Coframe.termsModule

omit [CharZero K] in
theorem triangular :
    Triangular (fun j => Coframe.Series K (R j)) (fun _ => Coframe.differential) (fun j => (B.degree j).val) h.d where
  square := h.square
  lead k w e j hj := by
    have he : T.cech.boundary w j = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : B.sign j i = 0
      · rw [h]
        exact zero_zsmul _
      have ht := (B.lower j i h).2
      have hi : (B.degree i).val < k := by omega
      rw [e i hi,map_zero]
      exact zsmul_zero (α := Coframe.Series K (R j)) (B.sign j i)
    funext p
    change _ + (-1:ℤ)^p • T.cech.boundary w j p = _
    rw [he,Pi.zero_apply,smul_zero,add_zero]

variable [∀ j, Algebra.FiniteType K (R j)] {I : J → Type} [∀ j, Fintype (I j)]
  (P : ∀ j, Coframe.Coordinates K (R j) (I j))
include P in
theorem finite : Module.Finite K h.groups.Cohomology := by
  let A := fun j => (affine (P j)).some
  refine (triangular h).finite A h.groups.quotient ?_ h.groups.rep_exists
  intro v
  have he : h.d v ∈ h.groups.exact := ⟨_,rfl⟩
  exact (h.groups.class_zero (h.groups.le he)).mpr he

variable {L : Type} [Field L] [Algebra L K] {A : Type} [Fintype A] (c : Coframe.Coordinates L K A)
    {D : Spread.Family K B R} (o : Coframe.Ordinary D)

theorem ordinary : Module.Finite K (o.complex c).groups.Cohomology :=
  finite (o.complex c) (o.model c.commuting).coframe

theorem bases : ∃ n, Nonempty (Module.Basis (Fin n) K (o.complex c).groups.Cohomology) := by
  have _ := ordinary c o
  exact ⟨_,⟨Module.finBasis _ _⟩⟩

end SharpPeriods.AlgebraicBundleForms.Diagram
