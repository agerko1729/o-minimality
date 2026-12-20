module

public import PeriodRelativeBettiExact.Operations
public import PeriodSchemes.Constant

@[expose] public section

/-!
# Morphisms of scheme pairs act on the whole cohomology sequence
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes Set HomologicalComplex
open scoped Schemes
variable {S : Space} [LocallyOfFiniteType S.hom]

structure Link (A B : Node S) where
  u : A.X ⟶ B.X
  base : u ≫ B.p = A.p
  marked : MapsTo (along u) (range (along A.i)) (range (along B.i))

namespace Link
variable {A B : Node S} (f : Link A B) (x : Point S) (U : Set (Point S))

def scheme := toFiber B.p x (inclusion A.p x ≫ f.u) (by rw [Category.assoc,f.base,fiber_constant])

omit [LocallyOfFiniteType S.hom] in
theorem factor : f.scheme x ≫ inclusion B.p x = inclusion A.p x ≫ f.u := toFiber_fac _ _ _ _

omit [LocallyOfFiniteType S.hom] in
theorem projects (y : Point (Schemes.fiber A.p x)) :
    along (inclusion B.p x) (along (f.scheme x) y) = along f.u (along (inclusion A.p x) y) := by
  unfold along
  rw [Category.assoc,scheme,toFiber_fac,Category.assoc]

def fiber : A.space.pair x ⟶ B.space.pair x :=
  Cycles.Transport.ofMap ⟨along (f.scheme x),continuous_along _⟩ fun y hy =>
    (fiber_mem B.p x B.i _).mpr ((f.projects x y).symm ▸ f.marked ((fiber_mem A.p x A.i y).mp hy))

def tube : A.space.tube U ⟶ B.space.tube U := by
  let g : A.space.bundle.total U → B.space.bundle.total U := fun z =>
    ⟨(z.val.1,along f.u z.val.2),z.2.1,(Category.assoc z.val.2 f.u B.p).trans ((congrArg (z.val.2 ≫ ·) f.base).trans z.2.2)⟩
  have hg : Continuous g := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_along _).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  exact Cycles.Transport.ofMap ⟨g,hg⟩ fun _ h => f.marked h

theorem compatible (hx : x ∈ U) : f.fiber x ≫ B.space.insert hx = A.space.insert hx ≫ f.tube U := by
  apply Cycles.Transport.pair_ext
  refine ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
  exact Prod.ext rfl (f.projects x y)

theorem enlarge {V : Set (Point S)} (h : U ⊆ V) :
    f.tube U ≫ B.space.enlarge h = A.space.enlarge h ≫ f.tube V :=
  Cycles.Transport.pair_ext (ConcreteCategory.hom_ext _ _ fun _ => rfl)

end Link

namespace Triple

structure Hom (A B : Triple S) where
  u : A.X ⟶ B.X
  v : A.Y ⟶ B.Y
  base : u ≫ B.p = A.p
  marked : A.i ≫ u = v ≫ B.i

namespace Hom

variable {A B : Triple S} (f : A.Hom B)

def link : ∀ t : Tag, Link (A.node t) (B.node t)
  | .rel => ⟨f.u,f.base,by
      rintro _ ⟨y,rfl⟩
      exact ⟨along f.v y, (Category.assoc y f.v B.i).trans
        ((congrArg (y ≫ ·) f.marked.symm).trans (Category.assoc y A.i f.u).symm)⟩⟩
  | .whole => ⟨f.u,f.base,by rintro _ ⟨y,_⟩;exact isEmptyElim (show A.E.left from origin y)⟩
  | .part => ⟨f.v,by change f.v ≫ B.i ≫ B.p = _;rw [← Category.assoc,← f.marked,Category.assoc,f.base];rfl,
      by rintro _ ⟨y,_⟩;exact isEmptyElim (show A.F.left from origin y)⟩

def tube (U : Set (Point S)) : (A.tube U).Map (B.tube U) := by
  refine Row.Map.ofPoints (fun i => (f.link i).tube U) (fun _ => rfl) (fun y => ?_)
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change A.OverPart U at y
  change (y.val.2 ≫ A.i) ≫ f.u = (y.val.2 ≫ f.v) ≫ B.i
  rw [Category.assoc,f.marked,Category.assoc]

def fiber (x : Point S) : (A.fiber x).Map (B.fiber x) := by
  refine Row.Map.ofPoints (fun i => (f.link i).fiber x) (fun _ => rfl) (fun y => ?_)
  change Point (Schemes.fiber (A.i ≫ A.p) x) at y
  let u : Schemes.fiber A.p x ⟶ Schemes.fiber B.p x := (f.link .whole).scheme x
  let v : Schemes.fiber (A.i ≫ A.p) x ⟶ Schemes.fiber (B.i ≫ B.p) x := (f.link .part).scheme x
  have hu : u ≫ inclusion B.p x = inclusion A.p x ≫ f.u := (f.link .whole).factor x
  have hv : v ≫ inclusion (B.i ≫ B.p) x = inclusion (A.i ≫ A.p) x ≫ f.v := (f.link .part).factor x
  have he : fiberMap A.p x A.i ≫ u = v ≫ fiberMap B.p x B.i := by
    apply fiber_ext B.p x
    rw [Category.assoc,hu,← Category.assoc,fiberMap_fac,Category.assoc,f.marked,
      Category.assoc v,fiberMap_fac,← Category.assoc v,hv,Category.assoc]
  exact (Category.assoc y _ u).trans ((congrArg (y ≫ ·) he).trans (Category.assoc _ _ _).symm)

end Hom
end Triple

end SharpPeriods.RelativeBetti.LongExact
