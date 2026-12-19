module

public import PeriodFormalConnection.Lie

@[expose] public section

/-! # Linear combinations and brackets of lifted vector fields -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.FormalConnection.Lift

variable {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A]
    {τ σ ρ : Derivation ℂ K K} (F : Lift τ A) (G : Lift σ A) (H : Lift ρ A) {n : ℕ}

theorem lie_add (h : ∀ a, H.rate a = F.rate a + G.rate a) (x : Omega K A n) :
    H.lie n x = F.lie n x + G.lie n x := by
  refine H.characterize (fun n => F.lie n + G.lie n) ?_ ?_ ?_ x
  · intro v
    simp only [AddMonoidHom.add_apply,lie_nil,add_zero]
  · intro n a u
    simp only [AddMonoidHom.add_apply,lie_scale,h,add_smul,smul_add]
    abel
  intro n a u
  simp only [AddMonoidHom.add_apply,lie_wedge,h,wedge_add,LinearMap.add_apply,map_add]
  abel

theorem lie_smul (c : K) (h : ∀ a, H.rate a = algebraMap K A c * F.rate a) (x : Omega K A n) :
    H.lie n x = c • F.lie n x := by
  rw [← IsScalarTower.algebraMap_smul A c]
  refine H.characterize (fun n => algebraMap K A c • F.lie n) ?_ ?_ ?_ x
  · intro v
    simp only [AddMonoidHom.smul_apply,lie_nil,smul_zero]
  · intro n a u
    simp only [AddMonoidHom.smul_apply,lie_scale,h,mul_smul,smul_add]
    rw [smul_comm a]
  intro n a u
  simp only [AddMonoidHom.smul_apply,lie_wedge,h,wedge_mul,wedge_base,smul_zero,add_zero,
    LinearMap.smul_apply,smul_add,map_smul]

omit [Algebra ℂ K] in
theorem wedge_sub (a b : A) (n : ℕ) : wedge K (a-b) n = wedge K a n - wedge K b n :=
  map_sub (insertion K A n) a b

theorem lie_bracket (h : ∀ a, H.rate a = F.rate (G.rate a) - G.rate (F.rate a)) (x : Omega K A n) :
    H.lie n x = F.lie n (G.lie n x) - G.lie n (F.lie n x) := by
  refine H.characterize (fun n => (F.lie n).comp (G.lie n) - (G.lie n).comp (F.lie n)) ?_ ?_ ?_ x
  · intro v
    simp only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,lie_nil,map_zero,sub_zero]
  · intro n a u
    simp only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,lie_scale,h,map_add,sub_smul,smul_sub]
    abel
  intro n a u
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,lie_wedge,h,map_add,map_sub,wedge_sub,LinearMap.sub_apply]
  abel

end SharpPeriods.FormalConnection.Lift


end

/-! # A lift loses at most one ideal order -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham SharpPeriods.DeRham.Adic
open scoped Classical
namespace SharpPeriods.FormalConnection.Lift

variable {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A]
    {τ σ ρ : Derivation ℂ K K} (F : Lift τ A) (G : Lift σ A) (H : Lift ρ A)
    (I : Ideal A) (n : ℕ)

theorem respects : Respects I I 1 (F.lie n) := by
  intro r
  induction r with
  | zero => simp [power]
  | succ r ih =>
    intro z hz
    rw [power_mul] at hz
    refine Submodule.smul_induction_on hz (fun a ha w hw => ?_) (fun u v hu hv => ?_)
    · rw [lie_scale]
      refine (power I _ (r+1)).add_mem ((power I _ (r+1)).smul_mem _ hw) ?_
      rw [power_mul]
      exact Submodule.smul_mem_smul ha (ih hw)
    · rw [map_add]
      exact (power I _ (r+1)).add_mem hu hv

def complete : Completed K I n →+ Completed K I n := (F.respects I n).extend

variable {I n}

theorem read {x : Completed K I n} {v : Omega K A n} {r : ℕ}
    (h : Lifts I (r+1) x v) : Lifts I r (F.complete I n x) (F.lie n v) :=
  (F.respects I n).lifting h

theorem complete_scale (a : A) (x : Completed K I n) :
    F.complete I n (a • x) = F.rate a • x + a • F.complete I n x := by
  refine Adic.ext (fun r => ?_)
  have h := lifts I (r+1) x
  refine ⟨_,F.read (h.smul a),?_⟩
  rw [lie_scale]
  exact ((h.lower (Nat.le_succ _)).smul _).add ((F.read h).smul a)

theorem leibniz (c : K) (x : Completed K I n) :
    F.complete I n (c • x) = τ c • x + c • F.complete I n x := by
  simpa only [F.base,IsScalarTower.algebraMap_smul] using F.complete_scale (algebraMap K A c) x

theorem commute (x : Completed K I n) :
    F.complete I (n+1) (differentiate K I n x) = differentiate K I n (F.complete I n x) := by
  refine Adic.ext (fun r => ?_)
  have h := lifts I (r+1+1) x
  exact ⟨_,F.read (d_lift h),by rw [lie_d];exact d_lift (F.read h)⟩

theorem complete_add (h : ∀ a, H.rate a = F.rate a + G.rate a) (x : Completed K I n) :
    H.complete I n x = F.complete I n x + G.complete I n x := by
  refine Adic.ext (fun r => ?_)
  have he := lifts I (r+1) x
  exact ⟨_,H.read he,by rw [lie_add F G H h];exact (F.read he).add (G.read he)⟩

theorem complete_smul (c : K) (h : ∀ a, H.rate a = algebraMap K A c * F.rate a) (x : Completed K I n) :
    H.complete I n x = c • F.complete I n x := by
  refine Adic.ext (fun r => ?_)
  have he := lifts I (r+1) x
  refine ⟨_,H.read he,?_⟩
  rw [lie_smul F H c h]
  simpa only [IsScalarTower.algebraMap_smul] using (F.read he).smul (algebraMap K A c)

theorem complete_bracket (h : ∀ a, H.rate a = F.rate (G.rate a) - G.rate (F.rate a)) (x : Completed K I n) :
    H.complete I n x = F.complete I n (G.complete I n x) - G.complete I n (F.complete I n x) := by
  refine Adic.ext (fun r => ?_)
  have he := lifts I (r+1+1) x
  refine ⟨_,H.read (he.lower (Nat.le_succ _)),?_⟩
  rw [lie_bracket F G H h]
  exact (F.read (G.read he)).sub (G.read (F.read he))

end SharpPeriods.FormalConnection.Lift
