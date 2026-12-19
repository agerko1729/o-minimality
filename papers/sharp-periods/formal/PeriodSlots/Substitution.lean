module

public import PeriodSlots.Estimate
public import PeriodCycles.Maps

@[expose] public section

/-!
# Identifying the charged projection with evaluation at the rational map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

variable {a b v : ℕ}

namespace Map

variable (M : Map b a) (U : Set (RealSpace b))

def base := {x | x ∈ U ∧ M.regular x}

def substitute (x : RealSpace b) := Fin.append x (M.value x)

theorem incidence_eq : M.incidence U = Cycles.mapGraph (M.base U) M.value := by
  ext x
  simp only [incidence,Cycles.mapGraph,base,mem_ofPred_eq,and_assoc]

theorem compatible (x : RealSpace b) (c : RealSpace a) :
    Fin.append x c ∈ M.incidence U ↔ x ∈ M.base U ∧ c = M.value x := by
  simp only [incidence_eq,Cycles.mapGraph,mem_ofPred_eq,initial_append,suffix_append]

variable (H : Set (RealSpace (b+a))) (g : RealSpace (b+a) → RealSpace v)

def domain := M.base U ∩ M.substitute ⁻¹' H

theorem domain_eq : initial '' (M.incidence U ∩ H) = M.domain U H := by
  ext x
  constructor
  · rintro ⟨z,⟨h,h'⟩,rfl⟩
    have he : M.substitute (initial z) = z := by rw [substitute,← h.2.2,append_split]
    exact ⟨⟨h.1,h.2.1⟩,show M.substitute (initial z) ∈ H by rwa [he]⟩
  · rintro ⟨hx,hh⟩
    exact ⟨M.substitute x,⟨(M.compatible U ..).mpr ⟨hx,rfl⟩,hh⟩,initial_append ..⟩

theorem graph_eq :
    branchGraph (M.incidence U ∩ H) (fun z w => w = g z) =
      Cycles.mapGraph (M.domain U H) (g ∘ M.substitute) := by
  ext z
  simp only [branchGraph,Cycles.mapGraph,domain,mem_inter_iff,mem_preimage,mem_ofPred_eq,compatible,
    Function.comp_apply,substitute]
  constructor
  · rintro ⟨c,⟨⟨hx,rfl⟩,hh⟩,he⟩
    exact ⟨⟨hx,hh⟩,he⟩
  · rintro ⟨⟨hx,hh⟩,he⟩
    exact ⟨_,⟨⟨hx,rfl⟩,hh⟩,he⟩

theorem zeros_eq (p : RPoly (b+v)) :
    polynomialZeros (M.incidence U ∩ H) g p =
      {x | x ∈ M.domain U H ∧ eval (Fin.append x (g (M.substitute x))) p = 0} := by
  ext x
  simp only [polynomialZeros,domain,mem_inter_iff,mem_preimage,mem_ofPred_eq,compatible,substitute]
  constructor
  · rintro ⟨c,⟨⟨hx,rfl⟩,hh⟩,he⟩
    exact ⟨⟨hx,hh⟩,he⟩
  · rintro ⟨⟨hx,hh⟩,he⟩
    exact ⟨_,⟨⟨hx,rfl⟩,hh⟩,he⟩

end Map

end SharpPeriods.Slots
