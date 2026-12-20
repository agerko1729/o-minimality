module

public import PeriodDelignePunctures
public import PeriodDeligneUniqueModification

@[expose] public section

/-! # Recovering the unique complete smooth model -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCompactification
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {X Y U V:Space} [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension 1 Y.hom]
variable [IsProper X.hom] [IsProper Y.hom] (i:U⟶X) (j:V⟶Y)
    [IsOpenImmersion i.left] [IsOpenImmersion j.left] [Nonempty U.left]
theorem extend (e:U≅V) : ∃!f:X≅Y,i≫f.hom=e.hom≫j := by
  have : Nonempty V.left := ⟨e.hom.left (Classical.arbitrary _)⟩
  obtain ⟨a,ha,u⟩ := DeligneProperExtension.extend i (e.hom≫j)
  obtain ⟨b,hb,_⟩ := DeligneProperExtension.extend j (e.inv≫i)
  have c : a≫b=𝟙 _ := DeligneProperExtension.equal i (by
    rw [←Category.assoc,ha,Category.assoc,hb,Iso.hom_inv_id_assoc,Category.comp_id])
  have d : b≫a=𝟙 _ := DeligneProperExtension.equal j (by
    rw [←Category.assoc,hb,Category.assoc,ha,Iso.inv_hom_id_assoc,Category.comp_id])
  exact ⟨⟨a,b,c,d⟩,ha,fun _ h => Iso.ext (u _ h)⟩
end SharpPeriods.DeligneCompactification


end

/-! ## Isomorphisms of punctured curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCompactification
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {X Y U V:Space} [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension 1 Y.hom]
open PureComplement
variable [IsProper X.hom] [IsProper Y.hom] (A:Finset (Point X)) (B:Finset (Point Y))

omit [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension 1 Y.hom] in
theorem exact_marks (g:scheme A≅scheme B) (f:X≅Y) (h:inclusion A≫f.hom=g.hom≫inclusion B) :
    along f.hom ⁻¹' (↑B:Set (Point Y))=↑A := by
  have t (x:Point (scheme A)) : along f.hom (along (inclusion A) x) =
      along (inclusion B) (along g.hom x) := by unfold along;rw [Category.assoc,h,Category.assoc]
  have w (y:Point Y) : y∉B ↔ y∈range (along (inclusion B)) := by rw [image B];rfl
  have v (x:Point X) : x∉A ↔ x∈range (along (inclusion A)) := by rw [image A];rfl
  ext x
  apply not_iff_not.mp
  change along f.hom x∉B ↔ x∉A
  rw [w,v]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨along g.inv y,?_⟩
    apply (cancel_mono f.hom).mp
    change along f.hom (along (inclusion A) (along g.inv y))=along f.hom x
    rw [t,show along g.hom (along g.inv y)=y by simp [along],hy]
  rintro ⟨y,rfl⟩
  exact ⟨_,(t y).symm⟩

theorem punctures (e:scheme A≅scheme B) :
    ∃!f:X≅Y,inclusion A≫f.hom=e.hom≫inclusion B ∧ along f.hom ⁻¹' (↑B:Set (Point Y))=↑A := by
  have := DelignePunctures.inhabited A
  obtain ⟨z,h,u⟩ := extend (inclusion A) (inclusion B) e
  exact ⟨z,⟨h,exact_marks _ _ _ _ h⟩,fun _ t => u _ t.1⟩
end SharpPeriods.DeligneCompactification


end

/-! ## Intrinsic comparison of compactifications -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCompactification
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {X Y U V:Space} [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension 1 Y.hom]
structure Claims : Prop where
  extension : ∀(X Y U V:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension 1 Y.hom]
    [IsProper X.hom] [IsProper Y.hom] (i:U⟶X) (j:V⟶Y) [IsOpenImmersion i.left]
    [IsOpenImmersion j.left] [Nonempty U.left] (e:U≅V),∃!f:X≅Y,i≫f.hom=e.hom≫j
  marked : ∀(X Y:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension 1 Y.hom] [IsProper X.hom] [IsProper Y.hom]
    (A:Finset (Point X)) (B:Finset (Point Y)) (e:PureComplement.scheme A≅PureComplement.scheme B),
    ∃!f:X≅Y,PureComplement.inclusion A≫f.hom=e.hom≫PureComplement.inclusion B ∧
      along f.hom ⁻¹' (↑B:Set (Point Y))=↑A
theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ i j _ _ _ => extend i j,fun _ _ _ _ _ _ _ _ => punctures⟩
end SharpPeriods.DeligneCompactification
