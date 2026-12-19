module

public import PeriodDeRham.Completion

@[expose] public section

/-!
# Cofinal ideal powers define the same completed forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Thickening

open scoped BigOperators

open DeRham DeRham.Adic

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
   {I J : Ideal A} {q : ℕ} (h : J ^ q ≤ I)

include h in
theorem cofinal (r : ℕ) : power J M (q*r) ≤ power I M r := by
  have hd : J ^ (q*r) ≤ I ^ r := by
    rw [pow_mul]
    exact pow_le_pow_left' h _
  intro x hx
  refine Submodule.smul_induction_on hx (fun a ha v _ => ?_) (fun u v hu hv => ?_)
  · exact Submodule.smul_mem_smul (hd ha) Submodule.mem_top
  · exact Submodule.add_mem _ hu hv

include h in
theorem same {r : ℕ} {x : AdicCompletion J M} {v w : M}
    (hv : Lifts J (q*r) x v) (hw : Lifts J (q*r) x w) :
    (power I M r).mkQ v = (power I M r).mkQ w :=
  (Submodule.Quotient.eq _).mpr (cofinal h r (hv.dif hw))

/-- The inverse at order `r` reads a representative at order `q*r`. -/
def inverse (x : AdicCompletion J M) : AdicCompletion I M :=
  ⟨fun r => (power I M r).mkQ (approx J (q*r) x),fun {_ _} e =>
    same h ((lifts J _ x).lower (Nat.mul_le_mul_left q e)) (lifts J _ x)⟩

theorem reads {r : ℕ} {x : AdicCompletion J M} {v : M} (hx : Lifts J (q*r) x v) :
    Lifts I r (inverse h x) v := same h hx (lifts J _ x)

variable {K : Type} [CommRing K] [Algebra K A] (g : I ≤ J.comap (AlgHom.id K A)) (n : ℕ)

theorem forward {r : ℕ} {x : Completed K I n} {v : Omega K A n} (hx : Lifts I r x v) :
    Lifts J r (transfer (AlgHom.id K A) g n x) v := by
  have he := pull_lift (AlgHom.id K A) g hx
  rwa [pull_id] at he

theorem left_inverse : Function.LeftInverse (inverse h) (transfer (AlgHom.id K A) g n) := by
  intro x
  refine Adic.ext fun r => ?_
  have hv := lifts I (max (q*r) r) x
  exact ⟨_,reads h (forward g n (hv.lower (le_max_left ..))),hv.lower (le_max_right ..)⟩

theorem right_inverse : Function.RightInverse (inverse h) (transfer (AlgHom.id K A) g n) := by
  intro x
  refine Adic.ext fun r => ?_
  have hv := lifts J (max (q*r) r) x
  exact ⟨_,forward g n (reads h (hv.lower (le_max_left ..))),hv.lower (le_max_right ..)⟩

include h in
theorem completed : Function.Bijective (transfer (AlgHom.id K A) g n) :=
  ⟨(left_inverse h g n).injective,(right_inverse h g n).surjective⟩

end SharpPeriods.Thickening
