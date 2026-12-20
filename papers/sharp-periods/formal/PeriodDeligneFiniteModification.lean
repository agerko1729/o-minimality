module

public import PeriodDeligneCurveConductor

@[expose] public section

/-! # Integral polarizability for mixed subspaces and quotients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteModification
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open DeligneExceptional (pair enlarge projection finite pre preimage integral_iso Unique automatic square bottom pull_comp zero_type onto)
open DeligneGradedPolarization (All)
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}
section
open DeligneGradedMap
variable {A B:Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {L:Set A} {K:Set B} {U:Mixed L} {V:Mixed K} {f:A→ₗ[ℂ]B} (s:U.Maps V f)
include s
theorem inject (g:Injective f) (h:All V) : All U := by
  intro n
  obtain ⟨D⟩ := h n
  let q := map s (↑n-1) n
  have t : DelignePolarizedSub.Embeds D q (U.gr_full n) (U.grF n) :=
    ⟨(U.pure n).opposed false,into s _ _ g,rational s _ _,hodge s _ _⟩
  exact ⟨t.polarized.choose⟩
theorem surject (g:Function.Surjective f) (h:All U) : All V := by
  intro n
  obtain ⟨C⟩ := h n
  let q := map s (↑n-1) n
  have t : DeligneOrthocomplement.Map q C (V.gr_full n) (V.grF n) :=
    ⟨(V.pure n).opposed false,rational s _ _,hodge s _ _⟩
  have x := DeligneGradedMap.onto s (↑n-1) n g
  obtain ⟨D,k,_,_⟩ := t.polarized x
  exact ⟨D⟩
end

abbrev mixed (M:Mark X) (k:ℕ) := DeligneCanonical.Mixed M k
structure Theory (Y:Space) where
  [finite : LocallyOfFiniteType Y.hom]
  [compact : CompactSpace Y.left]
  [separated : IsSeparated Y.hom]
  structureOn : ∀{N:Mark Y},N.Finite → (k:ℕ) → DeligneCanonical.Mixed N k
  effective : ∀{N:Mark Y} (u:N.Finite) k,Effective (structureOn u k)
  graded : ∀{N:Mark Y} (u:N.Finite) k,All (structureOn u k)
  zero : ∀{N:Mark Y} (u:N.Finite),(structureOn u 0).W 0=⊤
  weight : ∀{N:Mark Y} (u:N.Finite),(structureOn u 1).W 0=(DelignePairWeights.pull N 1).ker
  enlarges : ∀{B C:Mark Y} (b:B.Finite) (c:C.Finite) (p:B⊆C) k,
    (structureOn c k).Maps (structureOn b k) (pull k (enlarge p))
end SharpPeriods.DeligneFiniteModification


end

/-! ## A marked finite modification with geometric structures on its source -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteModification
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open DeligneExceptional (pair enlarge projection finite pre preimage integral_iso Unique automatic square bottom pull_comp zero_type onto)
open DeligneGradedPolarization (All)
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}
structure Model (X:Space) where
  Y : Space
  f : Y⟶X
  theory : Theory Y
  [small : IsFinite f.left]
  E : Mark X
  fin : E.Finite
  outside : Unique f E
attribute [instance] Model.small

namespace Model
variable (T:Model X)
instance : IsSeparated T.Y.hom := T.theory.separated
instance : LocallyOfFiniteType T.Y.hom := T.theory.finite
instance : CompactSpace T.Y.left := T.theory.compact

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
abbrev source (k:ℕ) := T.theory.structureOn (preimage T.f L.total) k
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
  automatic (L.maps k) (L.bijective k).1 (T.theory.effective _ k)

theorem kernel : (L.push 1).ker≤(L.totalSpace 1).W 0 := by
  rw [←(DeligneTransport.reflects _ (L.bijective 1).1 (L.maps 1) 0).1,show
    (L.source 1).W 0=(DelignePairWeights.pull (pre T.f L.B) 1).ker from T.theory.weight _]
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


end SharpPeriods.DeligneFiniteModification


end

/-! ## Forgetting the auxiliary marks preserves integral graded polarizability -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteModification
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open DeligneExceptional (pair enlarge projection finite pre preimage integral_iso Unique automatic square bottom pull_comp zero_type onto)
open DeligneGradedPolarization (All)
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}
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
    show (L.source 0).W 0=⊤ from T.theory.zero _,Submodule.comap_top]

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

theorem graded (k:ℕ) : All (L.result k) := by
  cases k with
  | zero =>
    apply DeligneGradedPolarization.immediate _ (L.ready 0)
    rfl
  | succ k =>
    exact surject (L.projects _) (onto L.total L.larger (Nat.succ_pos k))
      (inject (L.maps _) (L.bijective _).1 (T.theory.graded _ _))
end Model.Large
end SharpPeriods.DeligneFiniteModification


end

/-! ## Graded-polarized mixed descent through a finite modification -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteModification
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open DeligneExceptional (pair enlarge projection finite pre preimage integral_iso Unique automatic square bottom pull_comp zero_type onto)
open DeligneGradedPolarization (All)
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}
structure Claims : Prop where
  structureOn : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (T:Model X) (M:Mark X) (L:T.Large M) (k:ℕ),
    Effective (L.result k) ∧ All (L.result k) ∧ IsIso ((integral k).map (projection T.f L.B)) ∧
    Bijective (L.op k) ∧ (L.totalSpace k).Maps (L.source k) (L.op k) ∧
    (L.totalSpace k).Maps (L.result k) (L.push k)
  inherited : ∀(A B:Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (L:Set A) (K:Set B) (U:Mixed L) (V:Mixed K) (f:A→ₗ[ℂ]B),U.Maps V f →
    (Injective f → All V → All U) ∧ (Function.Surjective f → All U → All V)
theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ L k => ⟨L.ready k,L.graded k,L.iso k,L.bijective k,L.maps k,L.projects k⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ s => ⟨inject s,surject s⟩⟩
end SharpPeriods.DeligneFiniteModification
