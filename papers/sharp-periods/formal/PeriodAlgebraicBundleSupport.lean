module

public import PeriodAlgebraicBundleEnvelope

@[expose] public section

/-! # Integration on a completed pair of complex affine diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupport
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleUnion AlgebraicBundleCompleted
open AlgebraicBundleEnvelope
open AlgebraicBundleCech (rings Plain ordinary)
open AlgebraicPairs Cech Embeddings
variable {m : ℕ} {A : Covering m ℂ} (P : Generators A) (h : Plain A)
attribute [local instance] AlgebraicBundleCompleted.scalar
abbrev S := rings A
include h in
theorem killed (i) : P.ambient.ideal i=Formal.killed (P.projection i) := by
  change (A.ideal i).comap (P.projection i)=_
  rw [h]
abbrev part (i : Index m) : Map (node P.ambient i).C ((rings A).abs.block.X i) :=
  Formal.read (P.projection i) (killed P h i).le

def map : (whole P.ambient).C.E →ₗ[ℂ] (rings A).absolute.E :=
  LinearMap.pi fun i => (part P h i).f.comp ((parts P.ambient).at' i)
theorem realize (x : (whole P.ambient).C.E) : map P h x=ordinary A (P.π.total x) := by
  funext i n
  change (Formal.read _ _).f ((swap P.ambient) x i) n=_
  rw [Formal.read_eq]
  exact AlgebraicBundleCech.unique_lift (h i)
    (DeRham.pull_lift (P.projection i) (P.π.along i) (DeRham.Adic.lifts _ 1 (x n i)))
    (AlgebraicBundleCech.first A (P.π.total x) n i)
def descend : Map (whole P.ambient).C (rings A).absolute where
  f := map P h
  chain x := by
    rw [realize,realize]
    change (rings A).rel.d (ordinary A _) = ordinary A (P.π.total (P.ambient.cochains.D x))
    rw [← AlgebraicBundleCech.chain A h,← A.cochains.D_eq,P.π.total_D]
theorem class_ (k) (v : P.H k) :
    (descend P h).h (send P.ambient k v)=(read P h k v).val := by
  obtain ⟨w,rfl⟩ := P.ambient.cochains.surj k v
  rw [send_eq,Map.cls,AlgebraicBundleEnvelope.read,AlgebraicBundleWitness.restrict,Embeddings.Hom.induced_class,AlgebraicBundleCech.class_eq]
  exact congrArg _ (Subtype.ext (realize P h w.val))

end SharpPeriods.AlgebraicBundleSupport


end

/-! ## Mayer–Vietoris and integration give a cohomology isomorphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupport
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleUnion AlgebraicBundleCompleted
open AlgebraicBundleEnvelope
open AlgebraicBundleCech (rings Plain ordinary)
open AlgebraicPairs Cech Embeddings
variable {m : ℕ} {A : Covering m ℂ} (P : Generators A) (h : Plain A)
attribute [local instance] AlgebraicBundleCompleted.scalar
variable (E : (rings A).Presentation) (s : Piecewise P)
abbrev term (i : Index m) := ((rings A).integrate E).map i |>.comp (part P h i)
include s in
theorem perfect_term (i : Index m) : Bijective (term P h E i).h := by
  let D := AffineRings.affine (P.Ring i)
  let I := P.ambient.ideal i
  let q := P.projection i
  let b := (killed P h i).le
  have e : ⇑(term P h E i).h = ⇑(Absolute.take D (E i) I q b).h ∘ ⇑(Absolute.integrate D I).h := by
    funext x
    obtain ⟨w,rfl⟩ := (node P.ambient i).C.onto x
    exact congrArg _ (Subtype.ext (Absolute.compare D (E i) I q b w.val).symm)
  rw [e]
  exact (Absolute.bijective _ _ _ _ _ (P.surjective i) (killed P h i)).comp (AlgebraicBundleMotion.result D I (s i))
def comparison := ((rings A).comparison E).comp (descend P h).h
include s in
theorem perfect : Bijective (comparison P h E) := by
  let T := rings A
  let b := (T.tame E).block T.square
  let f := (T.integrate E).total.comp (descend P h)
  have ht : Bijective f.h := AlgebraicBundleGrid.comparison (parts P.ambient) b.layers f (term P h E)
    (fun _ _ => rfl) (perfect_term P h E s)
  let z := (LinearEquiv.ofBijective (T.restrict E).total.h (T.captures E)).symm
  have e : ⇑(comparison P h E)=z ∘ f.h := funext fun x => by
    obtain ⟨w,rfl⟩ := (whole P.ambient).C.onto x
    rfl
  rw [e]
  exact z.bijective.comp ht

end SharpPeriods.AlgebraicBundleSupport


end

/-! ## The pairing with singular homology in each degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupport
open AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleUnion AlgebraicBundleCompleted
open AlgebraicBundleEnvelope
open AlgebraicBundleCech (rings Plain ordinary)
open AlgebraicPairs Cech Embeddings
variable {m : ℕ} {A : Covering m ℂ} (P : Generators A) (h : Plain A)
attribute [local instance] AlgebraicBundleCompleted.scalar
variable (k : ℕ)
theorem grade (x : (whole P.ambient).C.E) :
    map P h (trim P.ambient k x)=(rings A).abs.grade.part k (map P h x) := by
  funext i n
  rw [Rings.part]
  have t (v w : (whole P.ambient).C.E) (hx : v n i=w n i) : map P h v i n=map P h w i n := by
    change (Formal.read _ _).f (swap P.ambient v i) n=(Formal.read _ _).f (swap P.ambient w i) n
    rw [Formal.read_eq,Formal.read_eq]
    exact congrArg (fun u => DeRham.pull (P.projection i) n (DeRham.Adic.approx (P.ambient.ideal i) 1 u)) hx
  split
  · exact t _ x (ite_eq_left ‹_›)
  exact (t _ 0 (ite_eq_right ‹_›)).trans (congrFun (congrFun (map_zero (map P h)) i) n)
theorem fix (x : (whole P.ambient).C.H) :
    (descend P h).h (send P.ambient k (project P.ambient k x)) =
      (rings A).abs.grade.mark k ((descend P h).h x) := by
  obtain ⟨w,rfl⟩ := (whole P.ambient).C.onto x
  rw [project_eq,send_eq,Map.cls,Map.cls,Grade.cls]
  exact congrArg _ (Subtype.ext (grade P h k w.val))

variable (E : (rings A).Presentation) (s : Piecewise P)
def graded (v : P.H k) := (rings A).graded E k (read P h k v)
set_option maxHeartbeats 900000 in
theorem value (v : P.H k) : (graded P h k E v).val=comparison P h E (send P.ambient k v) :=
  by
    unfold comparison
    rw [LinearMap.comp_apply,class_]
    rfl
include s in
theorem bijective : Bijective (graded P h k E) := by
  refine ⟨fun u v he => (left P.ambient k).injective ((perfect P h E s).1 ?_),?_⟩
  · rw [← value,← value,he]
  rintro ⟨y,z,hz⟩
  obtain ⟨x,hx⟩ := (perfect P h E s).2 z
  refine ⟨project P.ambient k x,Subtype.ext ?_⟩
  rw [value,comparison,LinearMap.comp_apply,fix,← Rings.marks]
  exact (congrArg _ hx).trans hz
include s in
theorem pairing : Bijective (fun v:P.H k => (rings A).pair E k (read P h k v)) :=
  (Evaluation.perfect (rings A).square k).bijective.comp (bijective P h k E s)

end SharpPeriods.AlgebraicBundleSupport


end

/-! ## Perfect integration for singular Čech pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupport

open AlgebraicPairs Embeddings AlgebraicBundleCech AlgebraicBundleEnvelope
def Claims : Prop := ∀ (m : ℕ) (A : Covering m ℂ) (P : Generators A) (h : Plain A)
    (k : ℕ) (E : (rings A).Presentation),Piecewise P →
    Bijective (fun v:P.H k => (rings A).pair E k (read P h k v))
theorem verified : Claims := fun _ _ P h k E s => pairing P h k E s

end SharpPeriods.AlgebraicBundleSupport
