module

public import PeriodBoundaryPinching.Products

@[expose] public section

/-!
# Simultaneous normalization and enlargement of the relative locus
-/

namespace SharpPeriods.BoundaryPinching

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## Labeled identifications of moving sections
-/

section d32moving

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

variable {m n:ℕ}{F:MarkedMotion.Family S n m}{B:Family S X}

structure Labeled (F:MarkedMotion.Family S n m)(B:Family S X) extends Cover F.bundle B.bundle where
  collision : S→Fin (m+1)→Fin (m+1)→Prop
  marked : S→Fin (m+1)→Prop
  constant x : ∀ᶠy in 𝓝 x,collision y=collision x ∧ marked y=marked x
  same : ∀x z w,f x z=f x w ↔ z=w ∨ ∃i j,z.val=F.b x i ∧ w.val=F.b x j ∧ collision x i j
  picks : ∀x z,(f x z).val∈B.bundle.boundary x ↔ ∃i,z.val=F.b x i ∧ marked x i

namespace Labeled
variable (q:Labeled F B)
theorem frames (x:S) : ∃U∈𝓝 x,Nonempty (q.toCover.Frame x U) := by
  obtain ⟨A,h⟩:=F.action x
  let U:= {y | y∈F.region x A ∧ q.collision y=q.collision x ∧ q.marked y=q.marked x}
  have hb (y:S)(hy:y∈U)(z:F.bundle.space x)(i:Fin (m+1)) :
      (F.homeo A hy.1 z).val=F.b y i ↔ z.val=F.b x i := by
    change A.e y z.val=F.b y i ↔ _
    rw [←show A.e y (F.b x i)=F.b y i from hy.1 (.inl i),(A.e y).injective.eq_iff]
  refine ⟨U,Filter.Eventually.and h (q.constant x),⟨fun y hy=>F.homeo A hy.1,?_,?_,?_,?_⟩⟩
  · exact A.apply (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
  · exact (A.reverse.comp continuous_subtype_val).subtype_mk _
  · intro y hy v w
    rw [q.same,q.same]
    simp only [hy.2.1,hb y hy,(F.homeo A hy.1).injective.eq_iff]
  intro y hy z
  rw [q.picks,q.picks]
  simp only [hy.2.2,hb y hy]

include q in
theorem trivializes : B.Trivializes := products B q.toCover q.frames
include q in
theorem stable : Local.Stable B := Local.of_product q.trivializes
abbrev tag (x:S)(i:Fin (m+1)) := q.f x ((F.distinct x).mark i)
abbrev big (x:S) := range (q.tag x)
abbrev small (x:S) := {z:B.bundle.space x|z.val∈B.bundle.boundary x}
theorem hits (x:S)(z:F.bundle.space x) : q.f x z∈q.big x ↔ z.val∈F.bundle.boundary x := by
  constructor
  · rintro ⟨i,hi⟩
    rcases (q.same _ _ _).mp hi.symm with rfl|⟨j,_,h,_,_⟩
    · exact ⟨i,rfl⟩
    exact ⟨j,h⟩
  rintro ⟨i,hi⟩
  exact ⟨i,congrArg (q.f x) (Subtype.ext hi.symm)⟩
theorem inside (x:S) : small (B:=B) x⊆q.big x:=by
  intro z hz
  obtain ⟨v,rfl⟩:=q.onto x z
  obtain ⟨i,hi,_⟩:=(q.picks _ _).mp hz
  exact (q.hits _ _).mpr ⟨i,hi⟩
end Labeled

end d32moving

/-!
## Simultaneous normalization and enlargement of the relative locus
-/

section d32extra

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

variable {m n:ℕ}{F:MarkedMotion.Family S n m}{B:Family S X}
namespace Labeled
variable (q:Labeled F B)

def enlarged : Bundle S X where
  locus := B.bundle.locus
  boundary x := Subtype.val '' q.big x
theorem extra (x:S)(z:B.bundle.space x) : z.val∈q.enlarged.boundary x ↔ z∈q.big x :=
  ⟨fun ⟨_,ha,h⟩=>Subtype.ext h ▸ ha,fun h=>⟨z,h,rfl⟩⟩
def markedPair : Family S X where
  bundle := q.enlarged
  pair x := Cycles.Transport.pair (q.big x)
  iso x := ofHomeomorph (Homeomorph.refl _) (fun z=>(q.extra x z).symm)
def augment : Labeled F q.markedPair where
  f := q.f
  proper := q.proper
  onto := q.onto
  collision := q.collision
  marked _ _ := True
  constant x := (q.constant x).mono fun _ h=>⟨h.1,rfl⟩
  same := q.same
  picks x z := by
    change (q.f x z).val∈q.enlarged.boundary x ↔ _
    rw [q.extra,q.hits]
    simp only [and_true]
    rfl

def normalize : Arrow F.space q.markedPair where
  f := q.f
  continuous_total := q.proper.continuous
  maps x z h := (q.extra x _).mpr ((q.hits x z).mpr h)
def addMarks : Arrow B q.markedPair where
  f _ z := z
  continuous_total := continuous_id
  maps x z h := (q.extra x z).mpr (q.inside x h)
def normal (x:S) : C(F.bundle.space x,B.bundle.space x) := ⟨q.f x,(q.toCover.fiber x).continuous⟩

theorem normal_eq (x:S) : q.normalize.pair x=ofMap (q.normal x) (fun z h=>(q.hits x z).mpr h) := by
  ext <;> rfl
theorem add_eq (x:S) : q.addMarks.pair x=(B.iso x).hom ≫ ofMap (ContinuousMap.id _) (q.inside x) := by
  ext <;> rfl
theorem outside (x:S)(y:B.bundle.space x)(hy:y∉q.big x) : ∃!z,q.normal x z=y := by
  obtain ⟨v,rfl⟩:=q.onto x y
  refine ⟨v,rfl,fun z h=>((q.same x z v).mp h).resolve_right ?_⟩
  rintro ⟨i,j,_,hj,_⟩
  exact hy ((q.hits _ _).mpr ⟨j,hj⟩)
end Labeled

end d32extra

end
end SharpPeriods.BoundaryPinching
