module

public import PeriodDeligneFiniteExtras
public import PeriodDeligneExceptional
public import PeriodBoundaryDisjoint.Theorem

@[expose] public section

/-! # A closed cover by pointed pieces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneClosedCover
open CategoryTheory RelativeBetti DeligneExcision
open Hyperdescent (Deforms)
open BoundaryDisjoint (Pieces)
variable {X ι:Type} [TopologicalSpace X] {Y:ι→Type} [∀i,TopologicalSpace (Y i)]
   (f:∀i,C(Y i,X)) (B:Set X)
abbrev pre (i:ι) := f i ⁻¹' B
def combine : C(Sigma Y,X) := ⟨fun z => f z.fst z.snd,continuous_sigma (fun i => (f i).continuous)⟩
abbrev all := combine f ⁻¹' B
abbrev arrow (i:ι) : pair (pre f B i) ⟶ pair B := move (f i) (fun _ h => h)
abbrev whole : pair (all f B) ⟶ pair B := move (combine f) (fun _ h => h)

structure Ready : Prop where
  closed : ∀i,IsClosedMap (f i)
  outside : UniqueAway (combine f) B
  marking : IsClosed B
  deforms : Deforms B
  marked : ∀i,(pre f B i).Nonempty
  pieces : ∀i,Deforms (pre f B i)

variable {f B} (q:Ready f B)
include q in
theorem closed [Finite ι] : IsClosedMap (combine f) := by
  intro A s
  have e : combine f '' A=⋃i,f i '' (Sigma.mk i ⁻¹' A) := by
    ext x;constructor
    · rintro ⟨⟨i,y⟩,t,rfl⟩
      exact mem_iUnion.mpr ⟨i,y,t,rfl⟩
    intro h
    obtain ⟨i,y,t,rfl⟩ := mem_iUnion.mp h
    exact ⟨⟨i,y⟩,t,rfl⟩
  rw [e]
  exact isClosed_iUnion_of_finite (fun i => q.closed i _ (isClosed_sigma_iff.mp s i))

def take (i:ι) (x:Sigma Y) : Y i :=
  if h:x.fst=i then h ▸ x.snd else (q.marked i).choose
theorem left (i:ι) (y:Y i) : take q i ⟨i,y⟩=y := by simp [take]
theorem continuous (i:ι) : Continuous (take q i) := by
  refine continuous_sigma (fun j => ?_)
  by_cases e:j=i
  · subst j;simp_rw [left];exact continuous_id
  simp only [take,dite_eq_right e];exact continuous_const

local instance : TopologicalSpace ι := ⊥
local instance : DiscreteTopology ι := ⟨rfl⟩
def parts : Pieces (all f B) (pre f B) where
  tag := ⟨Sigma.fst,continuous_sigma (fun _ => continuous_const)⟩
  incl i := ⟨Sigma.mk i,continuous_sigmaMk⟩
  proj i := ⟨take q i,continuous q i⟩
  label _ _ := rfl
  right x := by
    obtain ⟨i,y⟩ := x
    exact congrArg (Sigma.mk i) (left q i y)
  left := left q
  marks _ _ := Iff.rfl
  off i x t := by
    change take q i x∈pre f B i
    rw [take,dite_eq_right (show x.fst≠i from t)]
    exact (q.marked i).choose_spec

end SharpPeriods.DeligneClosedCover


end

/-! ## Integral decomposition by pullback to the components -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneClosedCover
open CategoryTheory RelativeBetti DeligneExcision
open Hyperdescent (Deforms)
open BoundaryDisjoint (Pieces)
variable {X ι:Type} [TopologicalSpace X] {Y:ι→Type} [∀i,TopologicalSpace (Y i)]
   (f:∀i,C(Y i,X)) (B:Set X)
variable [Finite ι] {f B} (q:Ready f B)
local instance : TopologicalSpace ι := ⊥
local instance : DiscreteTopology ι := ⟨rfl⟩
include q in
theorem iso (k:ℕ) : IsIso ((integral k).map (whole f B)) :=
  DeligneExcision.closed (combine f) (closed q) q.outside q.marking q.deforms
    ((parts q).deforms q.pieces) rfl _ k
def split (k:ℕ) : Cohomology (pair B) k ≃ₗ[ℂ] (∀i,Cohomology (pair (pre f B i)) k) :=
  letI:=Fintype.ofFinite ι
  (dual _ _ (iso q k)).trans ((parts q).equiv k)
theorem apply (k:ℕ) (x:Cohomology (pair B) k) (i:ι) :
    split q k x i=RelativeBetti.pull k (arrow f B i) x := by
  have e:(parts q).j i ≫ whole f B=arrow f B i := by
    apply Cycles.Transport.pair_ext
    rfl
  change RelativeBetti.pull k ((parts q).j i) (RelativeBetti.pull k (whole f B) x)=_
  rw [←LinearMap.comp_apply,←DeligneExceptional.pull_comp,e]
theorem integralSteps (k:ℕ) (x:Cohomology (pair B) k) :
    x∈lattice (pair B) k ↔ ∀i,split q k x i∈lattice (pair (pre f B i)) k := by
  let _ := Fintype.ofFinite ι
  exact (exact_lattice _ k (iso q k) x).symm.trans ((parts q).integral k _)

structure Claims : Prop where
  decomposition : ∀(X ι:Type) [TopologicalSpace X] [Finite ι] (Y:ι→Type) [∀i,TopologicalSpace (Y i)]
    (f:∀i,C(Y i,X)) (B:Set X) (q:Ready f B) (k:ℕ) (x:Cohomology (pair B) k),
      (∀i,split q k x i=RelativeBetti.pull k (arrow f B i) x) ∧
      (x∈lattice (pair B) k ↔ ∀i,split q k x i∈lattice (pair (pre f B i)) k)
theorem verified : Claims := ⟨fun _ _ _ _ _ _ _ _ q k x => ⟨apply q k x,integralSteps q k x⟩⟩
end SharpPeriods.DeligneClosedCover
