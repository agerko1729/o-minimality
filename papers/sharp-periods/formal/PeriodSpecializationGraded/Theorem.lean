module

public import PeriodSpecializationGraded.Euler

@[expose] public section

/-!
# Specialization of holonomic Weyl modules
-/

namespace SharpPeriods.SpecializationGraded

open Set Function AlgebraicBundleGrowth SpecializationEuler SpecializationDixmier

set_option autoImplicit false

noncomputable section

/-!
## One Bernstein polynomial works on the whole filtration
-/

section gLift

open scoped Classical
namespace Filtration
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {P : Weyl K n M} {i : Fin n} (T : Filtration P i)
theorem lift_list (j : ℤ) (l : List K) {v : M} (hv : v ∈ T.V j) :
    let w := factors (euler P i) (l.map (· - (j : K))) v
    w ∈ T.V j ∧ T.mark j w = factors T.E l (T.mark j v) := by
  induction l with
  | nil => exact ⟨hv,rfl⟩
  | cons c l ih =>
    let w := factors (euler P i) (l.map (· - (j : K))) v
    obtain ⟨hw,he⟩ := ih
    simp only [List.map_cons,cons,Module.End.mul_apply,value]
    refine ⟨(T.V j).sub_mem (T.euler_stable j hw) ((T.V j).smul_mem _ hw),?_⟩
    rw [← he,map_sub,map_smul,E,LinearMap.add_apply,T.euler_mark hw,number,T.diagonal_eq _ hw]
    rw [sub_smul c (j : K) (T.mark j w)]
    abel

def Bernstein (l : List K) :=
  ∀ (j : ℤ) {v : M}, v ∈ T.V j → factors (euler P i) (l.map (· - (j : K))) v ∈ T.V (j-1)

theorem bernstein_iff (l : List K) : T.Bernstein l ↔ factors T.E l = 0 := by
  constructor
  · intro h
    refine T.ext fun j v hv => ?_
    obtain ⟨hw,he⟩ := T.lift_list j l hv
    exact he.symm.trans ((T.zero_iff hw).mpr (h j hv))
  intro h j v hv
  obtain ⟨hw,he⟩ := T.lift_list j l hv
  apply (T.zero_iff hw).mp
  rw [he,h,LinearMap.zero_apply]

variable [CharZero K] [Uncountable K] [IsAlgClosed K]

theorem bernstein (hp : P.Holonomic) : ∃ l, T.Bernstein l := by
  obtain ⟨l,_,h⟩ := annihilator _ _ T.invariant (T.holonomic hp)
  exact ⟨l,(T.bernstein_iff l).mpr h⟩
end Filtration

end gLift

/-!
## Detecting rational roots on the associated graded module
-/

section gRational

open scoped Classical
namespace Filtration
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {P : Weyl K n M} {i : Fin n} (T : Filtration P i)
theorem eigen {b : K} (h : T.E.HasEigenvalue b) : ∃ j : ℤ, (euler T.gr i).HasEigenvalue (b-j) := by
  obtain ⟨u,hu,hn⟩ := h.exists_hasEigenvector
  obtain ⟨j,hj⟩ := T.nonzero hn
  have he := congrArg (T.atIndex j) (Module.End.mem_eigenspace_iff.mp hu)
  have hc : T.atIndex j (euler T.gr i u) = euler T.gr i (T.atIndex j u) :=
    DFunLike.congr_fun (T.diagonal_euler (Pi.single j 1)).eq u
  have hv : T.atIndex j (T.number u) = (j : K) • T.atIndex j u := DFunLike.congr_fun (T.number_at j) u
  rw [E,LinearMap.add_apply,map_add,hc,hv,map_smul] at he
  refine ⟨j,Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,hj⟩⟩
  rw [sub_smul]
  exact eq_sub_of_add_eq he

variable [CharZero K] [Uncountable K] [IsAlgClosed K]

def Rational := ∃ l : List ℚ, T.Bernstein (l.map (fun q : ℚ => (q : K)))

theorem rational (hp : P.Holonomic) (hc : SpecializationCenter.Criterion T.gr) : T.Rational := by
  have hg := T.holonomic hp
  obtain ⟨l,hl,h⟩ := annihilator _ _ T.invariant hg
  have he : ∀ b ∈ l, ∃ q : ℚ, b = q := by
    intro b hb
    obtain ⟨j,hj⟩ := T.eigen (hl b hb)
    obtain ⟨q,hq⟩ := SpecializationEuler.rational T.gr hc (covered hg) i hj
    exact ⟨q+j,by rw [Rat.cast_add,Rat.cast_intCast,← hq,sub_add_cancel]⟩
  let f := fun b => if hb : b ∈ l then (he b hb).choose else 0
  have hv : (l.map f).map (fun q : ℚ => (q : K)) = l := by
    rw [List.map_map]
    refine (List.map_congr_left fun b hb => ?_).trans (List.map_id l)
    simp only [comp_apply,f,dite_eq_left hb,id_eq]
    exact (he b hb).choose_spec.symm
  exact ⟨l.map f,by rw [hv,T.bernstein_iff,h]⟩
end Filtration

end gRational

/-!
## Specialization of holonomic Weyl modules
-/

section gClaim

structure Claims : Prop where
  growth : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    {P : Weyl K n M} {i : Fin n} (T : Filtration P i), P.Holonomic → T.gr.Holonomic
  bernstein : ∀ {K M : Type} [Field K] [CharZero K] [Uncountable K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K n M} {i : Fin n}
    (T : Filtration P i), P.Holonomic → ∃ l, T.Bernstein l
  rational : ∀ {K M : Type} [Field K] [CharZero K] [Uncountable K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K n M} {i : Fin n}
    (T : Filtration P i), P.Holonomic → SpecializationCenter.Criterion T.gr → T.Rational

theorem verified : Claims where
  growth T := T.holonomic
  bernstein T := T.bernstein
  rational T := T.rational

end gClaim

end
end SharpPeriods.SpecializationGraded
