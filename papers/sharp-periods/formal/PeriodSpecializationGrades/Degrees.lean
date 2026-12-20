module

public import PeriodSpecializationGrades.Restriction

@[expose] public section

/-!
# A homogeneous vector vanishing at one is normal torsion
-/

namespace SharpPeriods.SpecializationGrades

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode SpecializationCanonical SpecializationRoots SpecializationGraded

set_option autoImplicit false

noncomputable section

/-!
## The homogeneous tangential module in one integer grade
-/

section gGrade

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (T : Filtration P 0)

def grade (j : ℤ) := (T.V j).map (T.mark j)

theorem tail (j : ℤ) (i : Symbol n) {v : M} (hv : v ∈ T.V j) :
    P.tail.action i v ∈ T.V j ∧ T.gr.tail.action i (T.mark j v) = T.mark j (P.tail.action i v) := by
  let s := SpecializationPush.move i
  have hs : degree 0 s = 0 := SpecializationInitial.move_zero i
  have hv' := T.action s j hv
  have he := T.act_mark s hv
  rw [hs,add_zero] at hv' he
  cases i <;> exact ⟨hv',he⟩

theorem grade_stable (j : ℤ) : T.gr.tail.Stable (grade T j) := by
  rintro i _ ⟨v,hv,rfl⟩
  exact ⟨_,(tail T j i hv).1,(tail T j i hv).2.symm⟩

theorem step (j : ℤ) : MapsTo (T.gr.x 0) (grade T j) (grade T (j-1)) := by
  rintro _ ⟨v,hv,rfl⟩
  have he := T.act_mark (.inl 0) hv
  have hm := T.action (.inl 0) j hv
  rw [show degree 0 (.inl 0 : Symbol (n+1)) = -1 by simp [degree,SpecializationEuler.grade],← sub_eq_add_neg] at he hm
  exact ⟨P.x 0 v,hm,he.symm⟩

theorem steps (j : ℤ) (k : ℕ) : MapsTo ((T.gr.x 0)^k) (grade T j) (grade T (j-k)) := by
  induction k with
  | zero => simp only [Nat.cast_zero,sub_zero]; exact fun _ h => h
  | succ k ih => rw [pow_succ',Nat.cast_succ,sub_add_eq_sub_sub]; exact fun _ h => step _ _ (ih h)

theorem component {j : ℤ} {v : T.Gr} (hv : v ∈ grade T j) (k : ℤ) :
    T.atIndex k v = if k=j then v else 0 := by
  obtain ⟨w,hw,rfl⟩ := hv
  rw [Filtration.atIndex,T.diagonal_eq _ hw]
  by_cases h : k=j <;> simp [h]

theorem lowering (k : ℤ) (w : T.Gr) : T.atIndex k (T.gr.x 0 w) = T.gr.x 0 (T.atIndex (k+1) w) := by
  have he : (T.atIndex k).comp (T.gr.x 0) = (T.gr.x 0).comp (T.atIndex (k+1)) := by
    refine T.ext fun j v hv => ?_
    have h : T.mark j v ∈ grade T j := ⟨v,hv,rfl⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,component T (step _ _ h),component T h]
    by_cases h' : k+1=j
    · rw [ite_eq_left h',ite_eq_left (by omega)]
    rw [ite_eq_right h',ite_eq_right (by omega),map_zero]
  exact DFunLike.congr_fun he w

theorem bounded (w : T.Gr) : ∃ k : ℤ,∀ j, j < -k ∨ k < j → T.atIndex j w = 0 := by
  let S : Submodule K T.Gr :=
    { carrier := {v | ∃ k : ℤ,∀ j, j < -k ∨ k < j → T.atIndex j v = 0}
      zero_mem' := ⟨0,fun _ _ => map_zero _⟩
      smul_mem' := by rintro c _ ⟨k,h⟩; exact ⟨k,fun _ hj => by rw [map_smul,h _ hj,smul_zero]⟩
      add_mem' := by
        rintro _ _ ⟨k,h⟩ ⟨l,g⟩
        exact ⟨max k l,fun j hj => by rw [map_add,h j (by omega),g j (by omega),add_zero]⟩ }
  have hs : S=⊤ := T.span _ fun j v hv =>
    ⟨max j (-j),fun i hi => (component T (show T.mark j v ∈ grade T j from ⟨v,hv,rfl⟩) i).trans
      (ite_eq_right (by omega))⟩
  show w ∈ S
  rw [hs]; trivial

end gGrade

/-!
## A homogeneous vector vanishing at one is normal torsion
-/

section gKilled

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (T : Filtration P 0)

theorem killed {j : ℤ} {v : T.Gr} (hv : v ∈ grade T j) (he : evaluate T.gr v = 0) :
    ∃ k : ℕ,((T.gr.x 0)^k) v = 0 := by
  let X := T.gr.x 0
  obtain ⟨u,hu⟩ := relation T.gr he
  let w := fun k => T.atIndex k u
  have eq (k : ℤ) : (if k=j then v else 0) = X (w (k+1)) - w k := by
    rw [← component T hv,hu,map_sub,lowering]
  obtain ⟨b,hb⟩ := bounded T u
  have above (m : ℕ) (k : ℤ) (hk : j < k) (hh : b < k+m) : w k = 0 := by
    induction m generalizing k with
    | zero => exact hb k (.inr (by omega))
    | succ m ih =>
      have e := eq k
      rw [ite_eq_right hk.ne',ih (k+1) (by omega) (by omega),map_zero,zero_sub] at e
      exact neg_eq_zero.mp e.symm
  have all (k : ℕ) : (X^k) v = -w (j-k) := by
    induction k with
    | zero =>
      have e := eq j
      rw [ite_eq_left rfl,above (b-j).toNat (j+1) (by omega) (by omega),map_zero,zero_sub] at e
      simpa using e
    | succ k ih =>
      have e := eq (j-(k+1:ℕ))
      rw [ite_eq_right (by omega),show j-(k+1:ℕ)+1=j-k by omega] at e
      rw [pow_succ',Module.End.mul_apply,ih,map_neg,sub_eq_zero.mp e.symm]
  let k := (b+j).toNat+1
  refine ⟨k,?_⟩
  rw [all k,show w (j-k) = 0 from hb _ (.inl (by dsimp [k]; omega)),neg_zero]

end gKilled

end
end SharpPeriods.SpecializationGrades
