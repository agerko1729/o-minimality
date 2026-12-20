module

public import PeriodAlgebraicBundleCech.Class

@[expose] public section

/-! # The intrinsic and Euclidean Čech fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable (ha : Plain A) {k : ℕ}
open Cech
variable (E : AffineRings.Layout A.cochains) (s : Pt K)
namespace Display

def slot : C(Pt K,E.base.Ambient) :=
  ⟨fun x => Schemes.atSlot (Schemes.specMap x) E.base,
    (Schemes.continuous_coordinates E.base).comp (GeometricDiagram.spec K).continuous⟩
omit [∀i,IsScalarTower ℂ K (A.ring i)] in
theorem at_point : slot A E s=E.base.store s := congrArg E.base.store (Schemes.affineEquiv.left_inv s)

variable (i : Index m)
include ha in
theorem inside {x : Pt (A.ring i)} (h : x∈(rings A).locus i s) :
    (E.space i).store x∈E.fiber i (slot A E s) := by
  refine (E.base.fiber_iff _ _ _ _ _).mpr ⟨x,?_,?_,rfl⟩
  · change A.ideal i ≤ _
    rw [ha i]
    exact bot_le
  · exact (congrArg E.base.store h).trans (at_point A E s).symm

def fiber : ((rings A).bundle.fiber s).Morphism (E.bundle.fiber (slot A E s)) where
  map i := ⟨fun z => ⟨(E.space i).store z.val,inside A ha E s i z.prop⟩,
    ((E.space i).continuous_store.comp continuous_subtype_val).subtype_mk _⟩
  comm i j e := ContinuousMap.ext fun z => Subtype.ext
    ((E.space i).pre_store (E.space j) ((rings A).abs.map i j e) z.val).symm

theorem onto : Surjective ((fiber A ha E s).map i) := by
  intro y
  obtain ⟨x,_,hx,hy⟩ := (E.base.fiber_iff _ _ _ _ _).mp y.prop
  have e : x∈(rings A).locus i s := E.base.injective (hx.trans (at_point A E s))
  exact ⟨⟨x,e⟩,Subtype.ext hy⟩

theorem of_embedding {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (h : Topology.IsEmbedding f) (g : Surjective f) :
    ∃ q : C(Y,X),LeftInverse q f ∧ RightInverse q f := by
  let e := h.toHomeomorphOfSurjective g
  exact ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_apply,e.apply_symm_apply⟩

theorem invertible : AlgebraicBundleBase.Invertible (fiber A ha E s) := by
  intro j
  refine of_embedding _ ?_ (onto A ha E s j)
  exact Topology.IsEmbedding.of_comp ((fiber A ha E s).map j).continuous continuous_subtype_val
    ((frame (E.space j)).embedding.comp Topology.IsEmbedding.subtypeVal)

def linear (k : ℕ) := LinearEquiv.ofBijective ((fiber A ha E s).betti k) ((invertible A ha E s).betti k)
end Display
end SharpPeriods.AlgebraicBundleCech


end

/-! ## Chart independence of diagram homology over paths -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet DeRham
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : AlgebraicPairs.Covering m K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
variable (ha : Plain A) {k : ℕ}
open Cech
variable (E : AffineRings.Layout A.cochains) (s : Pt K)
namespace Display
variable {J : Type} [TopologicalSpace J] (p : J → Pt K)
abbrev base := (slot A E) ∘ p
def family : ((rings A).bundle.pull p ((rings A).joint _)).Morphism
    (E.bundle.pull (base A E p) (E.joint _)) where
  map i := ⟨fun x => ⟨(x.val.1,(E.space i).store x.val.2),inside A ha E _ i x.prop⟩,
    (continuous_subtype_val.fst.prodMk ((E.space i).continuous_store.comp
      continuous_subtype_val.snd)).subtype_mk _⟩
  comm i j e := ContinuousMap.ext fun x => Subtype.ext (Prod.ext rfl
    ((E.space i).pre_store (E.space j) ((rings A).abs.map i j e) x.val.2).symm)

theorem families : AlgebraicBundleBase.Invertible (family A ha E p) := by
  intro j
  let f := (family A ha E p).map j
  apply of_embedding f
  · exact Topology.IsEmbedding.of_comp f.continuous continuous_subtype_val
      ((Topology.IsEmbedding.id.prodMap (frame (E.space j)).embedding).comp Topology.IsEmbedding.subtypeVal)
  intro y
  obtain ⟨x,hx⟩ := onto A ha E (p y.val.1) j ⟨y.val.2,y.prop⟩
  exact ⟨⟨(y.val.1,x.val),x.prop⟩,Subtype.ext (Prod.ext rfl (congrArg Subtype.val hx))⟩

theorem commutes (t : J) {u : Pt K} (ht : p t=u) (v : ((rings A).bundle.fiber u).H k) :
    (family A ha E p).classes k (((rings A).bundle.includeAt p ((rings A).joint _) t ht).classes k v) =
    (E.bundle.includeAt (base A E p) (E.joint _) t (congrArg (slot A E) ht)).classes k
      ((fiber A ha E u).classes k v) := by
  rw [← Diagram.System.Morphism.classes_comp,← Diagram.System.Morphism.classes_comp]
  rfl

theorem travels {x y : Pt K} (γ : Path x y)
    (a : ((rings A).bundle.fiber x).H k) (b : ((rings A).bundle.fiber y).H k) :
    (rings A).bundle.Travels γ k a b ↔ E.bundle.Travels (γ.map (slot A E).continuous) k
      ((fiber A ha E x).classes k a) ((fiber A ha E y).classes k b) := by
  have h₀ := commutes A ha E γ 0 γ.source a
  have h₁ := commutes A ha E γ 1 γ.target b
  constructor
  · rintro ⟨_,h⟩
    exact ⟨E.joint _,h₀.symm.trans ((congrArg _ h).trans h₁)⟩
  rintro ⟨_,h⟩
  exact ⟨(rings A).joint _,((families A ha E γ).classes k).1 (h₀.trans (h.trans h₁.symm))⟩
end Display
end SharpPeriods.AlgebraicBundleCech


end

/-! ## The linear comparison with actual relative singular homology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {X Y : Schemes.Space} {C : Schemes.Cover X m} {f : Y ⟶ X}
    (B : Schemes.Regions C f) (p : X ⟶ Schemes.affine K)
    (E : AffineRings.Layout (B.covering p).cochains)

theorem class_onto {G : Diagram.Shape} (D : Diagram.System G) (k : ℕ) :
    Surjective (D.classOf k) := (D.identify k).surjective.comp (D.project_surjective k)
def augmentation {Z : Type} [TopologicalSpace Z] {U : Cech.Cover Z m} {V : Set Z}
    {D : Diagram.System (Cech.shape m)} (T : U.Atlas V D) (k : ℕ) :
    D.Betti k ≃ₗ[ℂ] Cycles.Chains.H V k := by
  let e := (D.identify k).symm.trans (T.equiv k)
  have h (v : D.cycles k) : e (D.classOf k v)=T.compareCycle k v := by
    rw [← D.identify_project]
    exact congrArg (T.equiv k) ((D.identify k).symm_apply_apply _)
  apply e.toLinearEquiv
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := class_onto D k x
    obtain ⟨y,rfl⟩ := class_onto D k y
    rw [← map_add,h,h,h,map_add]
  · intro a x
    obtain ⟨x,rfl⟩ := class_onto D k x
    rw [← map_smul,h,h,map_smul]

abbrev diagram := rings (B.covering p)
theorem plain : Plain (B.covering p) := fun _ => rfl

variable (k : ℕ) (s : Pt K)
abbrev coordinates := Display.fiber (B.covering p) (plain B p) E s
def linear : ((diagram B p).bundle.fiber s).Betti k ≃ₗ[ℂ] Schemes.betti p f (Schemes.specMap s) k :=
  (Display.linear (B.covering p) (plain B p) E s k).trans
    ((augmentation ((B.realization p E univ).fiber (mem_univ _)) k).trans
      (Schemes.bettiIso p (Schemes.specMap s) f E.base k).toLinearEquiv.symm)

theorem applied (b : ((diagram B p).bundle.fiber s).H k) :
    linear B p E k s (((diagram B p).bundle.fiber s).identify k b) =
    B.comparison p E k (Schemes.specMap s) ((coordinates B p E s).classes k b) := by
  let D := E.bundle.fiber (Display.slot (B.covering p) E s)
  change B.comparison p E k _ ((D.identify k).symm ((coordinates B p E s).betti k _)) = _
  rw [Diagram.System.Morphism.betti_apply,Equiv.symm_apply_apply]

def link [LocallyOfFiniteType (Schemes.affine K).hom] :
    GeometricDiagram.Link (diagram B p) k p f (GeometricDiagram.spec K) univ where
  homology := linear B p E k
  travels {x y} γ _ a b := by
    obtain ⟨a,rfl⟩ := (((diagram B p).bundle.fiber x).identify k).surjective a
    obtain ⟨b,rfl⟩ := (((diagram B p).bundle.fiber y).identify k).surjective b
    unfold GeometricDiagram.Travel
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    erw [applied B p E k x a,applied B p E k y b]
    let δ : Path (Schemes.specMap x) (Schemes.specMap y) := γ.map (GeometricDiagram.spec K).continuous
    have e := B.travels p E k δ
      (B.comparison p E k (Schemes.specMap x) ((coordinates B p E x).classes k a))
      (B.comparison p E k (Schemes.specMap y) ((coordinates B p E y).classes k b))
    erw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at e
    exact (Display.travels (B.covering p) (plain B p) E γ a b).trans e
end SharpPeriods.AlgebraicBundleCech
