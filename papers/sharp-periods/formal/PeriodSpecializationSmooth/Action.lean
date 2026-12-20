module

public import PeriodSpecializationSmooth.Restriction

@[expose] public section

/-!
# Tangential action and horizontal identification of nearby sections
-/

namespace SharpPeriods.SpecializationSmooth

open SharpPeriods.Lattice Nearby Specialization Submodule Function

set_option autoImplicit false

noncomputable section

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N} (G : Graph E)

def onJets (u : N →+ N) : Jets N →+ Jets N where
  toFun x i := u (x i)
  map_add' _ _ := by ext; exact map_add _ _ _
  map_zero' := by ext; exact map_zero _

theorem onJets_base (u : N →+ N) (x : N) :
    onJets u (Jets.base R N x) = Jets.base R N (u x) := by
  ext i
  cases i with
  | zero => rfl
  | succ j => exact map_zero u

/-- An ambient derivative along a field annihilating g acts
coefficientwise on the graph. -/
def Tangential (u : N →+ N) := ∀ a, Set.MapsTo (onJets u) (G.V a) (G.V a)

variable (u : N →+ N) (hu : Tangential G u) (ht : G.source 1 = ⊤)

include hu in
theorem preserves_above : Set.MapsTo (onJets u) (above G) (above G) := by
  rintro x ⟨b,hb,hx⟩
  exact ⟨b,hb,hu b hx⟩

def induce (P : Submodule R N) (d : N →+ N) (h : Set.MapsTo d P P) : (N ⧸ P) →+ (N ⧸ P) :=
  QuotientAddGroup.map P.toAddSubgroup P.toAddSubgroup d h

theorem induce_apply (P : Submodule R N) (d : N →+ N) (h : Set.MapsTo d P P) (x : N) :
    induce P d h (P.mkQ x) = P.mkQ (d x) := rfl

def ambient : (Jets N ⧸ above G) →+ (Jets N ⧸ above G) :=
  induce (above G) (onJets u) (preserves_above G u hu)

theorem ambient_assign (x : N) : ambient G u hu (assign G x) = assign G (u x) := by
  rw [ambient,assign,LinearMap.comp_apply,induce_apply,onJets_base]
  rfl

include ht in
theorem preserves_nearby : Set.MapsTo (ambient G u hu) (nearby G) (nearby G) := by
  rw [← image G ht]
  rintro _ ⟨x,rfl⟩
  exact ⟨_,(ambient_assign G u hu x).symm⟩

def action : nearby G →+ nearby G :=
  ((ambient G u hu).comp (nearby G).subtype.toAddMonoidHom).codRestrict _
    (fun x => preserves_nearby G u hu ht x.prop)

def sectionMap : N →ₗ[R] nearby G :=
  (assign G).codRestrict _ (fun x => base_image G ht ⟨x,rfl⟩)

theorem action_section (x : N) :
    action G u hu ht (sectionMap G ht x) = sectionMap G ht (u x) :=
  Subtype.ext (ambient_assign G u hu x)

theorem section_surj : Surjective (sectionMap G ht) := by
  rintro ⟨x,hx⟩
  obtain ⟨z,hz⟩ := (image G ht).symm ▸ hx
  exact ⟨z,Subtype.ext hz⟩

theorem section_ker (h : G.Admissible) : (sectionMap G ht).ker = lower ⊤ E.t := by
  rw [← kernel G h ht]
  ext x
  exact Subtype.ext_iff

end
end SharpPeriods.SpecializationSmooth
