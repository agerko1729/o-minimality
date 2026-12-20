module

public import PeriodRelativeBettiExact.Presentation
public import PeriodRelativeBettiExact.Family

@[expose] public section

/-!
# The pair sequence over each open set and on the scheme-theoretic fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes Set Topology
open scoped Schemes

variable {X Y S : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (i : Y ⟶ X) [IsEmpty Y.left]

theorem emptyFiber (x : Point S) : IsEmpty ((family p i).pair x).left := ⟨by
  rintro ⟨z,hz⟩
  obtain ⟨w,_⟩ := (fiber_mem p x i z).mp hz
  exact isEmptyElim (origin w)⟩

theorem emptyTube (U : Set (Point S)) : IsEmpty ((family p i).tube U).left := ⟨by
  rintro ⟨_,w,_⟩
  exact isEmptyElim (origin w)⟩

namespace Triple

variable (A : Triple S) (x : Point S) (U : Set (Point S))

def fiber : Row := Row.build (fun t => (A.space t).pair x) (Iso.refl _)
  (TopCat.isoOfHomeo (closed_embedding (fiberMap A.p x A.i)).isEmbedding.toHomeomorph)
  (emptyFiber A.p A.a x) (emptyFiber (A.i ≫ A.p) A.b x)

abbrev OverWhole := (family A.p A.i).bundle.total U
abbrev OverPart := (family (A.i ≫ A.p) A.b).bundle.total U
abbrev Marked := (family A.p A.i).part U

def embed (y : A.OverPart U) : A.Marked U :=
  ⟨⟨(y.val.1,along A.i y.val.2),y.property.1,(Category.assoc y.val.2 A.i A.p).trans y.property.2⟩,y.val.2,rfl⟩

theorem onto : Function.Surjective (A.embed U) := by
  rintro ⟨⟨⟨s,a⟩,hs,ha⟩,y,hy⟩
  change along A.i y = a at hy
  subst a
  exact ⟨⟨(s,y),hs,(Category.assoc y A.i A.p).symm.trans ha⟩,rfl⟩

theorem embedding : IsEmbedding (A.embed U) := by
  let f : A.Marked U → Point S × Point A.X := fun z => z.val.val
  have he : IsEmbedding (f ∘ A.embed U) :=
    (IsEmbedding.id.prodMap (closed_embedding A.i).isEmbedding).comp IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp ((he.continuous.subtype_mk _).subtype_mk _) (continuous_subtype_val.comp continuous_subtype_val) he

def marked := (A.embedding U).toHomeomorphOfSurjective (A.onto U)

def tube : Row := Row.build (fun t => (A.space t).tube U) (Iso.refl _)
  (TopCat.isoOfHomeo (A.marked U)) (emptyTube A.p A.a U) (emptyTube (A.i ≫ A.p) A.b U)

def enlarge {W : Set (Point S)} (h : U ⊆ W) : (A.tube U).Map (A.tube W) :=
  Row.Map.ofPoints (fun i => (A.space i).enlarge h) (fun _ => rfl) (fun _ => rfl)

def insert (hx : x ∈ U) : (A.fiber x).Map (A.tube U) := by
  refine Row.Map.ofPoints (fun i => (A.space i).insert hx) (fun _ => rfl) (fun y => ?_)
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change Point (Schemes.fiber (A.i ≫ A.p) x) at y
  change along (inclusion A.p x) (along (fiberMap A.p x A.i) y) = along A.i (along (inclusion (A.i ≫ A.p) x) y)
  unfold along
  rw [Category.assoc,fiberMap_fac,Category.assoc]

end Triple

end SharpPeriods.RelativeBetti.LongExact
