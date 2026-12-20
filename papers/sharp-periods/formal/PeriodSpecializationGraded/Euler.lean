module

public import PeriodSpecializationGraded.Growth

@[expose] public section

/-!
# The corrected Euler endomorphism
-/

namespace SharpPeriods.SpecializationGraded

open Set Function AlgebraicBundleGrowth SpecializationEuler SpecializationDixmier

set_option autoImplicit false

noncomputable section

/-!
## Evaluation and projection at each grade
-/

section gScale

open scoped Classical
namespace Filtration
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {P : Weyl K n M} {i : Fin n} (T : Filtration P i)
variable (c : ℤ → K)

def weight : Module.End K (ℤ → M) where
  toFun v j := c j • v j
  map_add' a b := funext fun j => smul_add (c j) (a j) (b j)
  map_smul' a v := funext fun j => smul_comm (c j) a (v j)

def ambientWeight : Module.End K T.ambient :=
  T.lower.mapQ T.lower (weight c) (fun _ h j => (T.V (j-1)).smul_mem (c j) (h j))

def diagonal : Module.End K T.Gr := T.project.comp ((T.ambientWeight c).comp T.space.subtype)

theorem initial (j : ℤ) (v : M) : T.ambientWeight c (T.symbol j v) = c j • T.symbol j v := by
  have he : weight c (Pi.single j v) = c j • Pi.single j v := by
    funext t
    change c t • (Pi.single j v : ℤ → M) t = c j • (Pi.single j v : ℤ → M) t
    by_cases e : t = j <;> simp [e]
  change T.lower.mkQ (weight c (Pi.single j v)) = c j • T.lower.mkQ (Pi.single j v)
  rw [he,map_smul]

theorem diagonal_eq {j : ℤ} {v : M} (hv : v ∈ T.V j) :
    T.diagonal c (T.mark j v) = c j • T.mark j v := by
  change T.project (T.ambientWeight c (T.mark j v).val) = _
  rw [T.marks hv,T.initial,map_smul]
  rfl

theorem coordinate (u : T.Gr) :
    (T.diagonal c u).val = T.ambientWeight c u.val := by
  have he : T.space.subtype.comp (T.diagonal c) = (T.ambientWeight c).comp T.space.subtype := by
    refine T.ext fun j v hv => ?_
    simp only [LinearMap.comp_apply,Submodule.subtype_apply,T.diagonal_eq c hv,Submodule.coe_smul,T.marks hv,T.initial]
  exact LinearMap.congr_fun he u

def atIndex (j : ℤ) := T.diagonal (Pi.single j 1)

theorem nonzero {u : T.Gr} (h : u ≠ 0) : ∃ j, T.atIndex j u ≠ 0 := by
  by_contra! hn
  obtain ⟨v,hv⟩ := T.lower.mkQ_surjective u.val
  have hl : v ∈ T.lower := by
    intro j
    have he := T.coordinate (Pi.single j 1) u
    rw [← hv,show T.diagonal _ u = 0 from hn j] at he
    have hk : weight (Pi.single j (1 : K)) v ∈ T.lower.mkQ.ker := he.symm
    rw [Submodule.ker_mkQ] at hk
    have ha : ((Pi.single j (1 : K) : ℤ → K) j) • v j ∈ T.V (j-1) := hk j
    simpa using ha
  have he : v ∈ T.lower.mkQ.ker := by rwa [Submodule.ker_mkQ]
  exact h (Subtype.ext (hv.symm.trans he))
end Filtration

end gScale

/-!
## The corrected Euler endomorphism
-/

section gEuler

open scoped Classical
namespace Filtration
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {P : Weyl K n M} {i : Fin n} (T : Filtration P i)
def number := T.diagonal fun j => (j : K)
def E := euler T.gr i + T.number

theorem euler_stable (j : ℤ) : Set.MapsTo (euler P i) (T.V j) (T.V j) := by
  intro v hv
  have hx := T.action (.inl i) _ (T.action (.inr i) j hv)
  rwa [add_assoc,add_comm (degree i (.inr i)),opposite,add_zero] at hx

theorem euler_mark {j : ℤ} {v : M} (hv : v ∈ T.V j) :
    euler T.gr i (T.mark j v) = T.mark j (euler P i v) := by
  change T.gr.action (.inl i) (T.gr.action (.inr i) (T.mark j v)) = _
  rw [T.act_mark _ hv,T.act_mark _ (T.action _ _ hv),add_assoc,add_comm (degree i (.inr i)),opposite,add_zero]
  rfl

theorem invariant : T.gr.Invariant T.E := by
  intro s
  refine T.ext fun j v hv => ?_
  let y := T.mark j v
  change T.E (T.gr.action s y) = T.gr.action s (T.E y)
  have he : T.number (T.gr.action s y) = ((j + degree i s : ℤ) : K) • T.gr.action s y := by
    rw [show T.gr.action s y = _ from T.act_mark _ hv,number,T.diagonal_eq _ (T.action s j hv)]
  have hy : T.number y = (j : K) • y := T.diagonal_eq _ hv
  simp only [E,LinearMap.add_apply,map_add,hy,he,shifts T.gr i s y,map_smul]
  simp only [degree,Int.cast_add,Int.cast_neg,add_smul,neg_smul]
  abel

theorem diagonal_euler (c : ℤ → K) : Commute (T.diagonal c) (euler T.gr i) := by
  refine T.ext fun j v hv => ?_
  simp only [Module.End.mul_apply,T.euler_mark hv,T.diagonal_eq _ (T.euler_stable j hv),T.diagonal_eq _ hv,map_smul]

theorem number_at (j : ℤ) : T.atIndex j * T.number = (j : K) • T.atIndex j := by
  refine T.ext fun k v hv => ?_
  simp only [Module.End.mul_apply,LinearMap.smul_apply,atIndex,number,T.diagonal_eq _ hv,map_smul]
  by_cases h : k = j <;> simp [h]
end Filtration

end gEuler

end
end SharpPeriods.SpecializationGraded
