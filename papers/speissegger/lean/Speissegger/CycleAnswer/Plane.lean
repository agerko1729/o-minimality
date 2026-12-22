module

public import Speissegger.CycleAnswer.Fields

@[expose] public section

/-! # The scalar first-return graph in the plane -/

noncomputable section
open Set DulacOmin
namespace Speissegger.CycleQuestion
open Question
open FamilyQuestion (fibre names expanded)

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {U : Set (ℝ → ℝ)} {V : A × Plane → Plane}

theorem plane_transition (K : Cycles.Sections V univ univ) (i : Fin K.count) :
    transition V univ univ id (K.W i) = K.scalar i := by
  ext ⟨a,u,v⟩
  rw [K.scalar_iff]
  simp only [transition,mem_ofPred_eq,sectionImage,id_eq,image_id']
  constructor
  · rintro ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,hd,hr,hi,_⟩,h₀,h₁⟩
    exact ⟨x,y,⟨hx,hy,T,η,⟨hT,hd,hr,hi⟩,h₀,h₁⟩,hu,hv⟩
  rintro ⟨x,y,⟨hx,hy,T,η,h,h₀,h₁⟩,hu,hv⟩
  exact ⟨x,y,hx,hy,hu,hv,T,η,⟨h.lt,h.deriv,h.regular,h.inside,fun _ _ => mem_univ _⟩,h₀,h₁⟩

theorem planar (k : ℕ) : Planar (expanded U) k := by
  have hp := polynomial_family k
  have hm := polynomial_map k
  obtain ⟨K,hK,hi⟩ := Cycles.polynomial_scalar hp hm
  have h := Cycles.polynomial_access hp hm
  have hr : ∀ a ∈ (univ : Set (Data k)), Cycles.Represents (Frechet.field (plane k) a) univ :=
    fun a _ => Cycles.represents_global (polynomial_regular k a)
  refine ⟨K.count,K.W,fun i => ?_,fun a C hC => K.hits _ (mem_univ _) _ hC.1 hC.2⟩
  simp only [Detects,plane_transition,sectionImage,id_eq,image_id']
  refine ⟨names (K.named i),names (K.named_scalar i h),fun a => K.transverse i a (mem_univ _),
    (hi i).2.1,fun a C hC _ => K.once _ (mem_univ _) _ hC.1 hC.2 i,?_,?_⟩
  · intro a u
    rw [K.scalar_fixed i hr]
    constructor
    · rintro ⟨x,hw,he,C,hC,hs,hx,_⟩
      exact ⟨x,hw,he,C,⟨hC,hs⟩,hs,hx⟩
    rintro ⟨x,hw,he,C,hC,hs,hx⟩
    exact ⟨x,hw,he,C,hC.1,hs,hx,hx⟩
  intro a u
  change Cycles.IsolatedFixed (K.scalar i) a u ↔ _
  rw [(hi i).2.2.2]
  constructor
  · rintro ⟨x,⟨hw,_,C,hC,hs,hx,_⟩,he⟩
    exact ⟨x,hw,he,C,limit_iff.mpr hC,hs,hx⟩
  rintro ⟨x,hw,he,C,hC,hs,hx⟩
  exact ⟨x,⟨hw,mem_univ _,C,limit_iff.mp hC,hs,hx,hx⟩,he⟩

end Speissegger.CycleQuestion
