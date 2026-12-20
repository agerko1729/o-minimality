module

public import PeriodSchmidCoordinates.Symmetry

@[expose] public section

/-!
# The dilation has determinant one in a monodromy frame
-/

noncomputable section

namespace SharpPeriods.SchmidCoordinates

open Set Function Module Matrix
open Exponential (Mat)
open Hodge (Vec)
open SchmidScale (weight)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
  {L U : Submodule ℂ V} {M : ℤ → Submodule ℂ V}


open SchmidScale (space)
theorem count (d : Fin r → ℤ) (k : ℤ) :
    finrank ℂ (space d k)=Fintype.card {i // d i=k} := by
  let f : space d k →ₗ[ℂ] ({i // d i=k} → ℂ) :=
    {toFun := fun v i => v.val i.val,map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
  have a : Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases w : d i=k
    · exact congrFun h ⟨i,w⟩
    rw [(SchmidScale.mem_space d k _).mp x.property i w,(SchmidScale.mem_space d k _).mp y.property i w]
  have b : Surjective f := by
    intro y
    let x := fun i => if h : d i=k then y ⟨i,h⟩ else 0
    have c : x∈space d k := (SchmidScale.mem_space d k x).mpr (fun _ p => by simp [x,p])
    exact ⟨⟨x,c⟩,funext fun i => by simp [f,x,i.property]⟩
  rw [(LinearEquiv.ofBijective f ⟨a,b⟩).finrank_eq,finrank_pi]

variable {N : Mat r} {d : Fin r → ℤ}
theorem Lefschetz.sum (h : Lefschetz N d) : ∑ i,d i=0 := by
  have z (k : ℤ) : Fintype.card {i // d i=k}=Fintype.card {i // -d i=k} := by
    have w := h.symmetry k
    rw [count,count] at w
    rw [w]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by omega))
  let e (k) := Fintype.equivOfCardEq (z k)
  let f := Equiv.ofFiberEquiv (g := fun i => - d i) e
  have u (i) : -d (f i)=d i := Equiv.ofFiberEquiv_map (g := fun i => -d i) e i
  have v := f.sum_comp (fun i => -d i)
  simp only [u,Finset.sum_neg_distrib] at v
  omega

theorem Lefschetz.smul (h : Lefschetz N d) (b : ℂ) (a : b≠0) : Lefschetz (b • N) d := by
  constructor
  · exact fun i j t => by simp [h.drops i j t]
  · intro j v hv t
    rw [smul_pow,smul_mulVec,Submodule.smul_mem_iff _ (pow_ne_zero j a)] at t
    exact h.injective j v hv t
  intro j v hv
  obtain ⟨w,hw,e⟩ := h.surjective j v hv
  refine ⟨(b^j)⁻¹ • w,Submodule.smul_mem _ _ hw,?_⟩
  rwa [smul_pow,smul_mulVec,mulVec_smul,smul_smul,mul_inv_cancel₀ (pow_ne_zero j a),one_smul]


end SharpPeriods.SchmidCoordinates
