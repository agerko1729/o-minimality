module

public import PeriodGeometricGlue.Sections

@[expose] public section

/-!
# Unique gluing over the Zariski site
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## The presheaf of locally algebraic dual fields
-/

section gPre

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

open Opposite

def pre : PresheafOfModules S.left.ringCatSheaf.obj where
  obj O := ModuleCat.of Γ(S.left,O.unop) (sections P O.unop)
  map {X Y} f := by
    let h := leOfHom f.unop
    letI : Module Γ(S.left,X.unop) (sections P Y.unop) :=
      Module.compHom (sections P Y.unop) (Stalk.cutRing h)
    let l : sections P X.unop →ₗ[Γ(S.left,X.unop)] sections P Y.unop :=
      { toFun := restrict h
        map_add' := (res P h).map_add
        map_smul' := (res P h).map_smulₛₗ }
    exact ModuleCat.ofHom l
  map_id O := by
    refine ConcreteCategory.hom_ext _ _ ?_
    intro s
    exact ext fun _ hx => restrict_eq le_rfl s hx
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ ?_
    intro s
    have a := leOfHom f.unop
    have b := leOfHom g.unop
    change restrict (b.trans a) s = restrict b (restrict a s)
    exact ext fun _ hx => (restrict_eq _ s hx).trans
      ((restrict_eq b _ hx).trans (restrict_eq a s (b hx))).symm

end gPre

/-!
## Unique gluing over the Zariski site
-/

section gSheaf

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

open TopologicalSpace
variable {P}
theorem patch {ι : Type} (U : ι → S.left.Opens) (s : ∀ i, sections P (U i))
    (h : ∀ i j x, Schemes.origin x ∈ U i → Schemes.origin x ∈ U j → (s i).val x = (s j).val x) :
    ∃ a : sections P (iSup U), ∀ i x, Schemes.origin x ∈ U i → a.val x = (s i).val x := by
  let g : Section P := fun x => if e : ∃ i, Schemes.origin x ∈ U i then (s e.choose).val x else 0
  have he (i x) (hx : Schemes.origin x ∈ U i) : g x = (s i).val x := by
    have k : ∃ j, Schemes.origin x ∈ U j := ⟨i,hx⟩
    dsimp only [g]
    rw [dite_eq_left k]
    exact h _ _ _ k.choose_spec hx
  have hg : g ∈ sections P (iSup U) := by
    constructor
    · intro T V hv ht
      apply T.patch ht
      intro z hz
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hv hz)
      obtain ⟨a,ha⟩ := (s i).prop.1 T (V ⊓ U i) inf_le_right (inf_le_left.trans ht)
      exact ⟨V ⊓ U i,⟨hz,hi⟩,inf_le_left,a,ha.congr fun x hx => he i x hx.2⟩
    · intro x hx
      exact dite_eq_right (fun k => hx (Opens.mem_iSup.mpr k))
  exact ⟨⟨g,hg⟩,he⟩

variable (P)
theorem isSheaf : TopCat.Presheaf.IsSheaf (pre P).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U s h
  let t : ∀ i, sections P (U i) := s
  have he (i j x) (hi : Schemes.origin x ∈ U i) (hj : Schemes.origin x ∈ U j) :
      (t i).val x = (t j).val x := by
    have hx : Schemes.origin x ∈ U i ⊓ U j := ⟨hi,hj⟩
    have e : restrict (inf_le_left : U i ⊓ U j ≤ U i) (t i) = restrict inf_le_right (t j) := h i j
    rw [← restrict_eq inf_le_left (t i) hx,e,restrict_eq _ _ hx]
  obtain ⟨a,ha⟩ := patch U t he
  refine ⟨a,?_,?_⟩
  · intro i
    change restrict (le_iSup U i) a = t i
    exact ext (fun x hx => (restrict_eq (le_iSup U i) a hx).trans (ha i x hx))
  · intro b hb
    apply ext
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    have e : restrict (le_iSup U i) b = t i := hb i
    rw [← restrict_eq (le_iSup U i) b hi,e,ha i x hi]

def sheaf : S.left.Modules := ⟨pre P,isSheaf P⟩

end gSheaf

end
end SharpPeriods.GeometricGlue
