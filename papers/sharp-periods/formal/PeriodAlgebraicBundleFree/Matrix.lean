module

public import PeriodAlgebraicBundleFree.Generators

@[expose] public section

/-! # Operations on finite free modules over the open site -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree.Site

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} {U V : X.Opens} {I K A : Type} {P Q R : Obj U} {M : X.Modules}

theorem section_injective : Injective (sectionAt (Q := Q) le_rfl) := by
  intro f g h
  let e := Q.unitHomEquiv
  apply e.injective
  apply Subtype.ext
  funext W
  let ι : W.unop ⟶ Frame.terminal U := Over.homMk W.unop.hom
  have he : (e f).val (.op (Frame.terminal U)) = (e g).val (.op (Frame.terminal U)) := h
  rw [← (e f).property ι.op,← (e g).property ι.op,he]

def entries (f : Frame.Free U A ⟶ Frame.Free U I) (j : A) (i : I) : Γ(X,U) := Frame.scalar (row f j ≫ coordinate i)

theorem entries_injective [Fintype I] {f g : Frame.Free U A ⟶ Frame.Free U I} (h : ∀ j i, entries f j i = entries g j i) :
    f = g := by
  apply ext
  intro j
  have he (i) : row f j ≫ coordinate i = row g j ≫ coordinate i := Frame.scalar_bijective.1 (h j i)
  rw [← Category.comp_id (row f j),← Category.comp_id (row g j),← total (𝟙 (Frame.Free U I))]
  simp only [Preadditive.comp_sum,← Category.assoc,he]

theorem apply_comp [Fintype I] (f : Frame.Free U A ⟶ Frame.Free U I) (g : Frame.Free U I ⟶ Q) (j : A) :
    sectionAt le_rfl (row (f ≫ g) j) = ∑ i, entries f j i • sectionAt le_rfl (row g i) :=
  combination _ g (sectionAt le_rfl (row f j))

theorem entries_comp [Fintype I] (f : Frame.Free U A ⟶ Frame.Free U I) (g : Frame.Free U I ⟶ Frame.Free U K) (j : A) (k : K) :
    entries (f ≫ g) j k = ∑ i, entries f j i * entries g i k :=
  apply_comp f (g ≫ coordinate k) j

theorem entries_id (i j : I) : entries (𝟙 (Frame.Free U I)) i j = if i = j then 1 else 0 := by
  rw [entries,row,Category.comp_id,single]
  split <;> rfl

theorem entries_zero (j : A) (i : I) : entries (0 : Frame.Free U A ⟶ Frame.Free U I) j i = 0 := by
  simp only [entries,row,comp_zero,zero_comp,map_zero]

theorem gen_comp [Fintype I] (f : Frame.Free U A ⟶ Frame.Free U I) (g : Frame.Free U I ⟶ Frame.Local M U) (j : A) :
    generator (f ≫ g) j = ∑ i, entries f j i • generator g i :=
  apply_comp f g j

theorem gen_zero (i : I) : generator (0 : Frame.Free U I ⟶ Frame.Local M U) i = 0 := by
  rw [generator,row,comp_zero,map_zero]
  rfl

theorem gen_injective {f g : Frame.Free U I ⟶ Frame.Local M U} (h : ∀ i, generator f i = generator g i) : f = g :=
  ext fun i => section_injective (h i)

theorem matrix [Fintype I] (c : A → I → Γ(X,U)) :
    ∃ f : Frame.Free U A ⟶ Frame.Free U I, ∀ j i, entries f j i = c j i := by
  choose b hb using fun j i => Frame.scalar_bijective.2 (c j i)
  let v := fun j => ∑ i, b j i ≫ SheafOfModules.ιFree i
  let f : Frame.Free U A ⟶ Frame.Free U I := Sigma.desc v
  refine ⟨f,fun j i => ?_⟩
  have he : row f j = v j := Sigma.ι_comp_desc v j
  rw [entries,he,show v j = _ from rfl,Preadditive.sum_comp,Finset.sum_eq_single i]
  · rw [Category.assoc,single,ite_eq_left rfl,Category.comp_id,hb]
  · intro k _ hn
    rw [Category.assoc,single,ite_eq_right hn,comp_zero]
  simp

end SharpPeriods.AlgebraicBundleFree.Site


end

/-! ## Restricting a presentation to a smaller open -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree.Site

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) {I A : Type} {M : X.Modules}

abbrev shrink := SheafOfModules.overMap X.ringCatSheaf (homOfLE h)
abbrev unit := (SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) (homOfLE h)).symm
abbrev freeIso (I : Type) : Frame.Free V I ≅ (shrink h).obj (Frame.Free U I) :=
  SheafOfModules.mapFreeIso (shrink h) I (unit h)
abbrev localIso (M : X.Modules) : (shrink h).obj (Frame.Local M U) ≅ Frame.Local M V :=
  (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app M

def shrinkGen (g : Frame.Free U I ⟶ Frame.Local M U) : Frame.Free V I ⟶ Frame.Local M V :=
  (freeIso h I).hom ≫ (shrink h).map g ≫ (localIso h M).hom

def shrinkRel (f : Frame.Free U A ⟶ Frame.Free U I) : Frame.Free V A ⟶ Frame.Free V I :=
  (freeIso h A).hom ≫ (shrink h).map f ≫ (freeIso h I).inv

theorem coord_shrink (i : I) : (freeIso h I).inv ≫ coordinate i =
    (shrink h).map (coordinate i) ≫ (unit h).inv := by
  apply (cancel_epi (freeIso h I).hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply ext
  intro j
  simp only [row,freeIso,SheafOfModules.ιFree_mapFreeIso_hom_assoc,← Functor.map_comp_assoc,single]
  split <;> simp

theorem generator_shrink (g : Frame.Free U I ⟶ Frame.Local M U) (i : I) :
    generator (shrinkGen h g) i = Stalk.cut M h (generator g i) := by
  rw [gen_res]
  simp only [generator,shrinkGen,row,freeIso,SheafOfModules.ιFree_mapFreeIso_hom_assoc,← Functor.map_comp_assoc]
  rfl

theorem entries_shrink (f : Frame.Free U A ⟶ Frame.Free U I) (j : A) (i : I) :
    entries (shrinkRel h f) j i = Stalk.cutRing h (entries f j i) := by
  have he : Stalk.cutRing h (entries f j i) = sectionAt h (row f j ≫ coordinate i) :=
    res le_rfl h (row f j ≫ coordinate i)
  rw [he]
  simp only [entries,shrinkRel,row,Category.assoc,coord_shrink,freeIso,
    SheafOfModules.ιFree_mapFreeIso_hom_assoc,← Functor.map_comp_assoc]
  rfl

variable (P : (Frame.Local M U).Presentation)
abbrev gen := P.generators.π
abbrev rel := P.relations.π ≫ kernel.ι (gen P)

theorem rel_gen : rel P ≫ gen P = 0 := by simp only [rel,Category.assoc,kernel.condition,comp_zero]

instance : Epi (shrinkGen h (gen P)) := by
  have _ := (shrink h).map_epi (gen P)
  unfold shrinkGen
  infer_instance

set_option maxHeartbeats 800000 in
theorem descend {Q : Obj V} (g : Frame.Free V P.generators.I ⟶ Q) (e : shrinkRel h (rel P) ≫ g = 0) :
    ∃ f : Frame.Local M V ⟶ Q, shrinkGen h (gen P) ≫ f = g := by
  let F := shrink h
  let p := gen P
  let q := rel P
  have he : q ≫ p = 0 ≫ p := (rel_gen P).trans zero_comp.symm
  let T := isColimitCoforkMapOfIsColimit F he P.isColimit
  let j := (freeIso h P.generators.I).inv ≫ g
  have hh : F.map q ≫ j = 0 := by
    apply (cancel_epi (freeIso h P.relations.I).hom).mp
    simpa only [comp_zero,shrinkRel,Category.assoc] using e
  let w := Cofork.ofπ j (show F.map q ≫ j = F.map (0 : Frame.Free U P.relations.I ⟶ Frame.Free U P.generators.I) ≫ j by rw [hh,F.map_zero,zero_comp])
  have ht : F.map p ≫ T.desc w = j := T.fac w .one
  refine ⟨(localIso h M).inv ≫ T.desc w,?_⟩
  simp only [shrinkGen,Category.assoc,Iso.hom_inv_id_assoc]
  rw [ht]
  exact (freeIso h P.generators.I).hom_inv_id_assoc _

end SharpPeriods.AlgebraicBundleFree.Site
