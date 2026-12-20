module

public import PeriodPureProjective.Cover

@[expose] public section

/-! # Affine presentations under an isomorphism of schemes. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProjective
open Schemes Koszul SmoothProj
variable {m : ℕ}

variable {X Y : Schemes.Space} (e : X ≅ Y)
def changeChart (a : Schemes.Chart X) : Schemes.Chart Y :=
  { ring := a.ring,enter := a.enter ≫ e.hom,opened := inferInstanceAs (IsOpenImmersion (a.enter.left ≫ e.hom.left)) }

theorem changed (a : Schemes.Chart X) (x : X.left) :
    e.hom.left x ∈ (changeChart e a).support ↔ x∈a.support := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,e.hom.left.isEmbedding.injective hw⟩
  rintro ⟨w,rfl⟩
  exact ⟨w,rfl⟩

def changeCover (C : Cover X m) : Cover Y m where
  chart i := changeChart e (C.chart i)
  covers x := by
    obtain ⟨y,rfl⟩ := e.hom.left.surjective x
    obtain ⟨i,hi⟩ := C.covers y
    exact ⟨i,(changed e _ _).mpr hi⟩

theorem sectionChange (C : Cover X m) (s : Finset (Fin m)) (x : X.left) :
    e.hom.left x∈(changeCover e C).sectionAt s ↔ x∈C.sectionAt s := by
  rw [Cover.mem_section,Cover.mem_section]
  exact forall₂_congr fun i _ => changed e (C.chart i) x

variable {R : Face (Fin m) → Type} [∀s,CommRing (R s)] [∀s,Algebra ℂ (R s)]
    {f : PureCoordinates.Restrict ℂ R} {C : Cover X m}

def ofIso (A : PureCoordinates.Atlas R f C) : PureCoordinates.Atlas R f (changeCover e C) where
  enter s := A.enter s ≫ e.hom
  opened s := inferInstanceAs (IsOpenImmersion ((A.enter s).left ≫ e.hom.left))
  compatible h := by rw [←Category.assoc,A.compatible]
  range_eq s := by
    ext z
    obtain ⟨y,rfl⟩ := e.hom.left.surjective z
    change e.hom.left y∈(changeChart e ⟨.of (R s),A.enter s⟩).support ↔
      e.hom.left y∈(changeCover e C).sectionAt (Schemes.names (PureCoordinates.chart s))
    rw [changed,sectionChange]
    exact Set.ext_iff.mp (A.range_eq s) y
end SharpPeriods.PureProjective
