module

public import PeriodRelativeBettiExact.Geometry
public import PeriodRelativeBettiMonodromy.Endpoint

@[expose] public section

/-!
# Naturality of the singular connecting map along the actual pullback pair on a path
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes Set Topology unitInterval
open scoped Schemes

variable {X Y S : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (i : Y ⟶ X) [IsEmpty Y.left]
  {s t : Point S} (γ : Path s t)

theorem emptyPath : IsEmpty ((family p i).bundle.pull γ).left := ⟨by
  rintro ⟨_,w,_⟩
  exact isEmptyElim (origin w)⟩

namespace Triple

variable (A : Triple S)

abbrev PathPart := (family (A.i ≫ A.p) A.b).bundle.along γ
abbrev PathMark := {y : (family A.p A.i).bundle.along γ | y.val.2 ∈ range (along A.i)}

def pathEmbed (y : A.PathPart γ) : A.PathMark γ :=
  ⟨⟨(y.val.1,along A.i y.val.2),(Category.assoc y.val.2 A.i A.p).trans y.property⟩,y.val.2,rfl⟩

theorem path_onto : Function.Surjective (A.pathEmbed γ) := by
  rintro ⟨⟨⟨j,a⟩,ha⟩,y,hy⟩
  change along A.i y = a at hy
  subst a
  exact ⟨⟨(j,y),(Category.assoc y A.i A.p).symm.trans ha⟩,rfl⟩

theorem path_embedding : IsEmbedding (A.pathEmbed γ) := by
  let f : A.PathMark γ → I × Point A.X := fun z => z.val.val
  have he : IsEmbedding (f ∘ A.pathEmbed γ) :=
    (IsEmbedding.id.prodMap (closed_embedding A.i).isEmbedding).comp IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp ((he.continuous.subtype_mk _).subtype_mk _) (continuous_subtype_val.comp continuous_subtype_val) he

def path : Row := Row.build (fun j => (A.space j).bundle.pull γ) (Iso.refl _)
  (TopCat.isoOfHomeo ((A.path_embedding γ).toHomeomorphOfSurjective (A.path_onto γ)))
  (emptyPath A.p A.a γ) (emptyPath (A.i ≫ A.p) A.b γ)

def entry (j : I) {x : Point S} (h : γ j = x) : (A.fiber x).Map (A.path γ) := by
  refine Row.Map.ofPoints (fun u => Monodromy.entry (A.space u) γ j h) (fun _ => rfl) (fun y => ?_)
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change Point (Schemes.fiber (A.i ≫ A.p) x) at y
  change along (inclusion A.p x) (along (fiberMap A.p x A.i) y) = along A.i (along (inclusion (A.i ≫ A.p) x) y)
  unfold along
  rw [Category.assoc,fiberMap_fac,Category.assoc]

variable (K : Type) [CommRing K] (j : Degree)

def Travels (v : (A.fiber s).term K j) (w : (A.fiber t).term K j) :=
  ∃ z : (A.path γ).term K j, (A.entry γ 0 γ.source).arrow K j z = v ∧ (A.entry γ 1 γ.target).arrow K j z = w

theorem travels {v : (A.fiber s).term K j} {w : (A.fiber t).term K j} (h : A.Travels γ K j v w) :
    A.Travels γ K j.next ((A.fiber s).arrow K j v) ((A.fiber t).arrow K j w) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨(A.path γ).arrow K j z, ConcreteCategory.congr_hom ((A.entry γ 0 γ.source).natural K j).symm z,
    ConcreteCategory.congr_hom ((A.entry γ 1 γ.target).natural K j).symm z⟩

end Triple

end SharpPeriods.RelativeBetti.LongExact
