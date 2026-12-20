module

public import PeriodSpecializationSmooth.Ordinary

@[expose] public section

/-!
# Recovering every nearby section from an ordinary section
-/

namespace SharpPeriods.SpecializationSmooth

open SharpPeriods.Lattice Nearby Specialization Submodule Function

set_option autoImplicit false

noncomputable section

/-!
## The nearby module as the kernel of the source equation on the graph grade
-/

section Grade

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N} (G : Graph E)

def finiteJets (R N : Type) [CommRing R] [AddCommGroup N] [Module R N] : Submodule R (Jets N) where
  carrier := {x | ∃ k, Jets.degree x k}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨max k l,fun i hi => by rw [Pi.add_apply,hk _ (by omega),hl _ (by omega),add_zero]⟩
  smul_mem' c := by
    rintro x ⟨k,hk⟩
    exact ⟨k,fun i hi => by rw [Pi.smul_apply,hk i hi,smul_zero]⟩

/-- Elements strictly above the unipotent grade. -/
def above : Submodule R (Jets N) where
  carrier := {x | ∃ b : ℚ, 1 < b ∧ x ∈ G.V b}
  zero_mem' := ⟨_,lt_add_one _,Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    exact ⟨min a b,lt_min ha hb,Submodule.add_mem _ (G.decreasing (min_le_left _ _) hx)
      (G.decreasing (min_le_right _ _) hy)⟩
  smul_mem' c := by
    rintro x ⟨a,ha,hx⟩
    exact ⟨a,ha,Submodule.smul_mem _ c hx⟩

/-- The unipotent graph grade in the quotient of the ambient module. -/
def grade : Submodule R (Jets N ⧸ above G) := (G.V 1 ⊓ finiteJets R N).map (above G).mkQ

/-- For support on the smooth hypersurface, take the kernel of
multiplication by the source equation in the graph grade. -/
def nearby : Submodule R (Jets N ⧸ above G) :=
  grade G ⊓ LinearMap.ker (E.t • (LinearMap.id : (Jets N ⧸ above G) →ₗ[R] (Jets N ⧸ above G)))

def assign : N →ₗ[R] (Jets N ⧸ above G) := (above G).mkQ.comp (Jets.base R N)

theorem kernel (h : G.Admissible) (ht : G.source 1 = ⊤) :
    (assign G).ker = lower ⊤ E.t := by
  rw [assign,LinearMap.ker_comp,Submodule.ker_mkQ]
  ext x
  exact above_one (G.filtered h) ht x

theorem base_image (ht : G.source 1 = ⊤) : (assign G).range ≤ nearby G := by
  rintro _ ⟨x,rfl⟩
  have hx : Jets.base R N x ∈ G.V 1 := show x ∈ G.source 1 from ht.symm ▸ mem_top
  refine ⟨⟨_,⟨hx,⟨0,fun i hi => ite_eq_right (Nat.ne_of_gt hi)⟩⟩,rfl⟩,?_⟩
  change E.t • (above G).mkQ (Jets.base R N x) = 0
  rw [← map_smul,← map_smul,← Jets.target_base]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨1+1,lt_add_one _,G.shift 1 hx⟩

end Grade

/-!
## Recovering every nearby section from an ordinary section
-/

section Image

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N} (G : Graph E)

theorem trim_eq {x : Jets N} (hx : x ∈ G.V 1) (he : E.t • (above G).mkQ x = 0) (k : ℕ) :
    (above G).mkQ (Jets.trim G.D k x) = (above G).mkQ x := by
  have hg : E.t • x ∈ above G := (Submodule.Quotient.mk_eq_zero _).mp (by
    change (above G).mkQ (E.t • x) = 0
    rw [map_smul,he])
  have ht : Jets.target E.t x ∈ above G := ⟨_,lt_add_one _,G.shift 1 hx⟩
  have hm := (above G).sub_mem hg ht
  rw [Jets.target_apply,sub_sub_cancel] at hm
  obtain ⟨b,hb,hw⟩ := hm
  have ha : (above G).mkQ (Jets.along G.D (Jets.down R N x)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,hb,G.tangential b hw⟩
  rw [Jets.trim,map_add,map_smul,ha,smul_zero,add_zero]

theorem constant {x : Jets N} (hx : x ∈ G.V 1) (he : E.t • (above G).mkQ x = 0)
    {k : ℕ} (hk : Jets.degree x k) : (above G).mkQ x ∈ (assign G).range := by
  induction k generalizing x with
  | zero => rw [Jets.degree_zero (R := R) hk]; exact ⟨_,rfl⟩
  | succ k ih =>
    have hu := trim_eq G hx he k
    rw [← hu]
    exact ih (G.trim_stable 1 k hx) (by rwa [hu]) (Jets.trim_degree G.D hk)

/-- Every section killed by g in the unipotent graph grade is represented
by an ordinary section on the source. -/
theorem image (ht : G.source 1 = ⊤) : (assign G).range = nearby G := by
  refine le_antisymm (base_image G ht) ?_
  rintro _ ⟨⟨x,⟨hx,k,hk⟩,rfl⟩,he⟩
  exact constant G hx he hk

/-- Kashiwara's kernel on the unipotent grade, in the nonsingular case. -/
def restriction (h : G.Admissible) (ht : G.source 1 = ⊤) :
    (N ⧸ lower (⊤ : Submodule R N) E.t) ≃ₗ[R] nearby G :=
  (Submodule.quotEquivOfEq _ _ (kernel G h ht).symm).trans
    ((assign G).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (image G ht)))

theorem restriction_apply (h : G.Admissible) (ht : G.source 1 = ⊤) (x : N) :
    (restriction G h ht ((lower (⊤ : Submodule R N) E.t).mkQ x)).val = assign G x := rfl

end Image

end
end SharpPeriods.SpecializationSmooth
