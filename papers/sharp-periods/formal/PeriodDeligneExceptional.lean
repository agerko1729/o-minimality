module

public import PeriodDeligneMarked
public import PeriodDeligneIntrinsic
public import PeriodDeligneEffective
public import PeriodDeligneCurveDegrees
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

/-! # Enlarging a finite marking and comparing relative cohomology under finite maps -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptional
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

abbrev pair (M:Mark X) := Cycles.Transport.pair M
abbrev Group (M:Mark X) (k:ℕ) := Cohomology (pair M) k
abbrev mixed (M:Mark X) (k:ℕ) := DeligneCanonical.Mixed M k
abbrev pre (f:Y⟶X) (M:Mark X) : Mark Y := along f ⁻¹' M
abbrev projection (f:Y⟶X) (M:Mark X) : pair (pre f M) ⟶ pair M := arrow f (fun _ h => h)

theorem preimage [LocallyOfFiniteType Y.hom] (f:Y⟶X) [IsFinite f.left] (e:M.Finite) :
    (pre f M).Finite := by
  have t := f.left.finite_preimage (e.image origin)
  exact (t.preimage origin_injective.injOn).subset (fun y hy => ⟨along f y,hy,rfl⟩)

theorem finite [LocallyOfFiniteType X.hom] [CompactSpace X.left] (e:M.Finite) (k:ℕ) :
    Module.Finite ℤ (HZ (pair M) k) := by
  obtain ⟨P⟩ := presents e
  rw [←P.real]
  exact IntegralChains.finite_closed P.i k

open RelativeBetti.BaseChange in
theorem retract [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (e:M.Finite) : Hyperdescent.Deforms M := by
  obtain ⟨P⟩ := presents e
  have := DeligneModification.hausdorff X
  have := IntegralChains.of_closed P.i
  have := IntegralChains.compact P.i
  rw [←P.real]
  exact DeligneModification.retract (Marked.deforms (fun C => Padding.image_valid C P.i)
    (fun C => Padding.image_valid C P.i) (closed_embedding P.i).isClosed_range)

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    (f:Y⟶X) [IsFinite f.left] (e:M.Finite)

abbrev Unique (f:Y⟶X) (M:Mark X) := DeligneExcision.UniqueAway (continuousMap f) M

include e in
theorem integral_iso (h:Unique f M) (k:ℕ) : IsIso ((integral k).map (projection f M)) := by
  have := DeligneModification.hausdorff X
  have := DeligneModification.hausdorff Y
  exact DeligneExcision.closed _ (BaseChange.Ultra.proper f).isClosedMap h e.isClosed
    (retract e) (retract (preimage f e)) rfl _ k

variable {A:Mark X}
omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] in
include e in
theorem onto (t:A⊆M) {k:ℕ} (hk:0<k) : Surjective (pull k (DeligneFiniteMarks.arrow t)) := by
  have := DeligneModification.hausdorff X
  have := e.to_subtype
  have := (e.subset t).to_subtype
  rcases k with _ | _ | k
  · omega
  · exact DeligneFiniteMarks.surjective t
  exact (Local.bijective_pull _ _ (DeligneFiniteMarks.iso t k)).2

end SharpPeriods.DeligneExceptional


end

/-! ## Effective Hodge filtrations for pairs of pure schemes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptional
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

attribute [local instance] DelignePairs.smooth
theorem pair_effective (i:Y⟶X) [Pure X] [Pure Y] [IsClosedImmersion i.left] (k:ℕ) :
    Effective (DelignePairs.mixed i k) where
  negative := by
    rw [DelignePairWeights.computes]
    have e := DelignePairWeights.weights (DelignePairs.space i) (DelignePairs.cancel i).system
      (Schemes.closed_embedding i).isEmbedding k (-1)
    exact e.symm.trans (DeligneOrthogonal.negative _ _ (by omega))
  zero := by
    rw [(DeligneIntrinsic.identifies i).2]
    unfold DeligneIntrinsic.original DeligneCech.F
    rw [(PureFibers.bounded (DeligneIntrinsic.map X) i k).2.1 _ le_rfl,Submodule.map_top,LinearEquiv.range]

theorem marked_effective [Pure X] (e:M.Finite) (k:ℕ) : Effective (DeligneMarked.mixed e k) := by
  unfold DeligneMarked.mixed
  generalize present e=P
  rcases P with ⟨n,i,h,rfl⟩
  exact pair_effective i k

theorem automatic {A B:Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {K:Set A} {L:Set B} {U:Mixed K} {V:Mixed L} {g:A→ₗ[ℂ]B} (s:U.Maps V g) (t:Injective g)
    (r:Effective V) : Effective U := by
  constructor
  · rw [←(DeligneTransport.reflects g t s _).1,r.negative,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr t]
  rw [←(DeligneTransport.reflects g t s _).2,r.zero,Submodule.comap_top]

theorem pull_comp {P Q R:TopPair.{0}} (k:ℕ) (a:P⟶Q) (b:Q⟶R) :
    pull k (a ≫ b)=(pull k a).comp (pull k b) := by
  unfold RelativeBetti.pull
  rw [CategoryTheory.Functor.map_comp];rfl

abbrev enlarge {A M:Mark X} (t:A⊆M) : pair A⟶pair M := DeligneFiniteMarks.arrow t
theorem square {A:Mark X} (f:Y⟶X) (t:A⊆M) :
    enlarge (preimage_mono t) ≫ projection f M=projection f A ≫ enlarge t := by
  apply Cycles.Transport.pair_ext;rfl
theorem bottom {A:Mark X} (t:A⊆M) :
    DelignePairWeights.forget A ≫ enlarge t=DelignePairWeights.forget M := by
  apply Cycles.Transport.pair_ext;rfl

end SharpPeriods.DeligneExceptional


end

/-! ## Transport from the smooth scheme for a marking containing the exceptional set -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptional
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

structure Model (X:Space) where
  Y : Space
  f : Y⟶X
  [pure : Pure Y]
  [small : IsFinite f.left]
  E : Mark X
  fin : E.Finite
  outside : Unique f E
attribute [instance] Model.pure Model.small

namespace Model
variable (T:Model X)
local instance : IsSeparated T.Y.hom := T.pure.separated
local instance : LocallyOfFiniteType T.Y.hom := locallyFinite (PureAtlas.structureMap T.Y)

structure Large (A:Mark X) where
  B : Mark X
  total : B.Finite
  larger : A⊆B
  enough : T.E⊆B

def union (t:M.Finite) : T.Large M := ⟨M∪T.E,t.union T.fin,subset_union_left,subset_union_right⟩

namespace Large
variable {T} (L:T.Large M)
abbrev op (k:ℕ) := RelativeBetti.pull k (projection T.f L.B)
abbrev push (k:ℕ) := RelativeBetti.pull k (enlarge L.larger)
abbrev source (k:ℕ) := DeligneMarked.mixed (preimage T.f L.total) k
include L in
theorem fin : M.Finite := L.total.subset L.larger

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
theorem iso (k:ℕ) : IsIso ((integral k).map (projection T.f L.B)) :=
  integral_iso T.f L.total (fun x hx => T.outside x (fun v => hx (L.enough v))) k
theorem bijective (k:ℕ) : Bijective (L.op k) := Local.bijective_pull k _ (L.iso k)
def totalSpace (k:ℕ) : mixed L.B k :=
  DeligneTransport.onPair (projection T.f L.B) k (L.iso k) (L.source k)
theorem maps (k:ℕ) : (L.totalSpace k).Maps (L.source k) (L.op k) := DeligneTransport.onPair_maps ..
theorem effective (k:ℕ) : Effective (L.totalSpace k) :=
  automatic (L.maps k) (L.bijective k).1 (marked_effective _ k)

theorem kernel : (L.push 1).ker≤(L.totalSpace 1).W 0 := by
  rw [←(DeligneTransport.reflects _ (L.bijective 1).1 (L.maps 1) 0).1,show
    (L.source 1).W=DelignePairWeights.W (pre T.f L.B) 1 from (present _).weights 1]
  intro x hx
  change RelativeBetti.pull 1 (DelignePairWeights.forget (pre T.f L.B)) (L.op 1 x)=0
  have z := square T.f L.larger
  let v : pre T.f M⊆pre T.f L.B := preimage_mono L.larger
  have b : RelativeBetti.pull 1 (enlarge v) (L.op 1 x)=0 := by
    change ((RelativeBetti.pull 1 (enlarge v)).comp (RelativeBetti.pull 1 (projection T.f L.B))) x=0
    rw [←pull_comp,z,pull_comp,LinearMap.comp_apply,show RelativeBetti.pull 1 (enlarge L.larger) x=0 from hx,map_zero]
  rw [←bottom v,pull_comp,LinearMap.comp_apply,b,map_zero]
end Large
end Model

end SharpPeriods.DeligneExceptional


end

/-! ## Removing the auxiliary points in every degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptional
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

theorem zero_type {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} (S:Mixed L)
    (e:Effective S) (w:S.W 0=⊤) : S=DeligneCurveDegrees.trivialStructure S.full := by
  apply Mixed.independent
  · intro p
    rw [(DeligneCurveDegrees.step _ _).2]
    split
    · exact (e.low S ‹_›).le
    exact le_top
  intro p
  rw [(DeligneCurveDegrees.step _ _).1]
  split
  · exact le_top
  have u := e.neutral S false (show 0<p by omega)
  rw [w,inf_top_eq] at u
  exact u.le

theorem marked_zero [Pure X] (a:M.Finite) :
    DeligneMarked.mixed a 0=DeligneCurveDegrees.trivialStructure (DeligneMarked.mixed a 0).full := by
  apply zero_type _ (marked_effective a 0)
  rw [show (DeligneMarked.mixed a 0).W=DelignePairWeights.W M 0 from (present _).weights 0,DelignePairWeights.W]
  exact ite_eq_left le_rfl

namespace Model.Large
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    {T:Model X} (L:T.Large M)
omit [IsSeparated X.hom] in
include L in
theorem full (k:ℕ) : Hodge.Full (lattice (pair M) k) :=
  letI := finite L.fin k
  RelativeBetti.full _ _

theorem z : L.totalSpace 0=DeligneCurveDegrees.trivialStructure (L.totalSpace 0).full := by
  apply zero_type _ (L.effective 0)
  rw [←(DeligneTransport.reflects _ (L.bijective 0).1 (L.maps 0) 0).1,
    show (L.source 0).W=DelignePairWeights.W _ 0 from (present _).weights 0,
    DelignePairWeights.W,ite_eq_left (by decide),Submodule.comap_top]

theorem bound (k:ℕ) : (L.push (k+1)).ker≤(L.totalSpace (k+1)).W 0 := by
  cases k with
  | zero => exact L.kernel
  | succ k =>
    have := DeligneModification.hausdorff X
    have := L.total.to_subtype
    have := L.fin.to_subtype
    have b := Local.bijective_pull _ _ (DeligneFiniteMarks.iso L.larger k)
    exact (LinearMap.ker_eq_bot.mpr b.1).le.trans bot_le

def result : (k:ℕ) → mixed M k
  | 0 => DeligneCurveDegrees.trivialStructure (L.full 0)
  | k+1 => descend (L.totalSpace (k+1)) (L.push (k+1)) (L.full (k+1)) (fun _ h => integral_pull _ _ h)
      (onto L.total L.larger (Nat.succ_pos k)) (L.bound k) (L.effective (k+1))

theorem projects (k:ℕ) : (L.totalSpace k).Maps (L.result k) (L.push k) := by
  cases k with
  | zero => rw [L.z];exact DeligneCurveDegrees.simple _ _ _ (fun _ h => integral_pull _ _ h)
  | succ k =>
    exact DeligneEffective.maps (L.totalSpace (k+1)) (L.push (k+1)) (L.full (k+1))
      (fun _ h => integral_pull _ _ h) (onto L.total L.larger (Nat.succ_pos k)) (L.bound k) (L.effective (k+1))

theorem ready (k:ℕ) : Effective (L.result k) := by
  cases k with
  | zero => exact ⟨(DeligneCurveDegrees.step _ _).2.trans (ite_eq_left (by decide)),
      (DeligneCurveDegrees.step _ _).1.trans (ite_eq_left le_rfl)⟩
  | succ k =>
    exact DeligneEffective.effective (L.totalSpace (k+1)) (L.push (k+1)) (L.full (k+1))
      (fun _ h => integral_pull _ _ h) (onto L.total L.larger (Nat.succ_pos k)) (L.bound k) (L.effective (k+1))
end Model.Large

end SharpPeriods.DeligneExceptional


end

/-! ## Finite exceptional modifications of pure varieties -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptional
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

structure Claims : Prop where
  construct : ∀ {X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    {T:Model X} {M:Mark X} (L:T.Large M) (k:ℕ),
    IsIso ((integral k).map (projection T.f L.B)) ∧ Effective (L.result k) ∧
      (L.totalSpace k).Maps (L.result k) (L.push k) ∧ (L.totalSpace k).Maps (L.source k) (L.op k)

theorem verified : Claims :=
  ⟨fun L k => ⟨L.iso k,L.ready k,L.projects k,L.maps k⟩⟩

end SharpPeriods.DeligneExceptional
