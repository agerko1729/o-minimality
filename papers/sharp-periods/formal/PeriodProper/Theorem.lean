module

public import PeriodGeneral.Theorem
public import PeriodProper.Atlas
public import PeriodSheaves.Theorem

@[expose] public section

/-!
# Unrestricted graphs and arithmetic finiteness from projective charts
-/

namespace SharpPeriods.Proper

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Coherent integral models for smooth projective diagrams
-/

section Coh

open Koszul SharpPeriods.Lattice
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Fintype ι] [Field K] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  {T : Spread.Family K (index ι) R} (B : Atlas T) {n : ℕ} {D : Calculus K (Fin n)} (h : Spread.Commuting D)

include B in
theorem Atlas.coherent : T.Coherent h := by
  filter_upwards [(B.projective h).noetherian T.atlas (T.absolute h).relative] with S hS hs
  let : IsNoetherianRing S := hs.generated.noetherian
  exact hS inferInstance (Sheaves.gradedFinite ι S)

end Coh

/-!
## Finite dimension of the entire connecting module
-/

section Top

open Koszul SharpPeriods.Lattice
open scoped Classical

variable {K : Type} [Field K]

theorem at_top {P : Subring K → Prop} (h : ∀ᶠ S in Spread.large K, P S) : P ⊤ := by
  obtain ⟨s,_,hs⟩ := h
  exact hs _ fun _ _ => Subring.mem_top _

variable {M : Type} [AddCommGroup M] [Module K M] {C : Gauss.Groups K M}
  {S : Subring K} [IsNoetherianRing S] {Λ : Submodule S M} {k : ℕ} {V : Fin k → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module S (V i)]

theorem finite_columns (T : Gauss.Columns C Λ V) (hc : T.Coherent) (hl : ∀ x ∈ C.closed, x ∈ Λ) :
    Module.Finite K C.Cohomology := by
  let f := (C.quotient.restrictScalars S).comp T.map
  have hz (x) : f (T.differential x) = 0 := (C.class_zero (C.le (T.exact x))).mpr (T.exact x)
  have he : T.differential.ker.map f = ⊤ := by
    refine top_unique fun y _ => ?_
    obtain ⟨x,hx,rfl⟩ := C.rep_exists y
    obtain ⟨u,hu,rfl⟩ := T.closed x (hl x hx) hx
    exact ⟨u,hu,rfl⟩
  have ht := Gauss.finite_total_image T.diagonal T.square hc f hz
  rw [he] at ht
  let : Module.Finite S C.Cohomology := Module.finite_def.mpr ht
  exact Module.Finite.of_restrictScalars_finite S K C.Cohomology

variable {ι : Type} [LinearOrder ι] [Fintype ι] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] [CharZero K]
  {T : Spread.Family K (index ι) R} (B : Atlas T) {n : ℕ} {D : Calculus K (Fin n)} (h : Spread.Commuting D)

include B in
theorem Atlas.finite : Module.Finite K (T.absolute h).groups.Cohomology := by
  let S : Subring K := ⊤
  let : IsNoetherianRing S := isNoetherianRing_of_surjective K S
    (Subring.topEquiv (R := K)).symm.toRingHom (Subring.topEquiv (R := K)).symm.surjective
  let U := T.atlas.ring S
  have hu (j) (x : R j) : x ∈ U.entry j := at_top ((T.atlas j).element x)
  let g : Cartan.Data.Stable U (T.absolute h).adapted.rel :=
    ⟨fun _ _ _ _ => hu _ _,fun _ _ _ _ _ => hu _ _,fun _ _ _ _ _ => hu _ _⟩
  have hg := at_top ((B.projective h).noetherian T.atlas (T.absolute h).relative)
  have hf := hg (inferInstanceAs (IsNoetherianRing S)) (Sheaves.gradedFinite ι S) g
  let : IsNoetherianRing U.scalar := inferInstanceAs (IsNoetherianRing S)
  exact finite_columns (g.columns (T.absolute h).relative) (fun i => Cartan.finite_sign _ _ (hf i.val i.isLt))
    (fun _ _ j t => hu j _)

end Top

/-!
## Projective Gauss–Manin subquotients
-/

section Origin

open SharpPeriods.Lattice Descent Horizontal.Principal AlgebraicChart
open scoped Classical

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n a r d : ℕ}
  {D : Calculus K (Fin n)} (B : Descent.Connection D M)

/-- A differential subquotient of a smooth or logarithmic
projective Čech–de Rham connection over the function field. -/
def Origin : Prop :=
  ∃ (ι : Type) (_ : LinearOrder ι) (_ : Fintype ι) (R : Koszul.Face ι → Type)
    (_ : ∀ j, CommRing (R j)) (_ : ∀ j, Algebra K (R j))
    (T : Spread.Family K (Koszul.index ι) R) (h : Spread.Commuting D),
    Nonempty (Atlas T) ∧ Nonempty (Gauss.Subquotient (T.connection h) B)

variable {B}

theorem Origin.spread (h : Origin B) : Spread.Origin B := by
  obtain ⟨ι,_,_,R,_,_,T,p,⟨a⟩,q⟩ := h
  exact ⟨Koszul.Face ι,inferInstance,R,inferInstance,inferInstance,Koszul.index ι,T,p,a.coherent p,q⟩

theorem Origin.arithmetic [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d)
    (hD : Extends D Horizontal.Principal.ordinary) (F : Descent.Basis K M r) (h : Origin B) :
    B.Arithmetic F := h.spread.arithmetic E hD F

def Geometric (A : Affine n a) (Y : LocalCoeffs n a r) : Prop :=
  ∃ (d : ℕ) (K M : Type) (_ : Field K) (_ : Algebra (FunctionField n) K)
    (_ : AddCommGroup M) (_ : Module K M) (_ : Module (FunctionField n) M)
    (_ : IsScalarTower (FunctionField n) K M) (D : Calculus K (Fin n)) (G : Generic D A)
    (_ : Descent.Basis (FunctionField n) K d) (B : Descent.Connection D M)
    (F : Descent.Basis K M r) (T : ∀ i, Entries G (B.matrix F i)), G.Generates ∧ Origin B ∧ actual T = Y

variable {A : Affine n a} {Y : LocalCoeffs n a r}

theorem Geometric.spread (h : Geometric A Y) : Spread.Geometric A Y := by
  obtain ⟨d,K,M,_,_,_,_,_,_,D,G,E,B,F,T,g,ha,rfl⟩ := h
  exact ⟨d,K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,D,G,E,B,F,T,
    g,ha.spread,rfl⟩

theorem Geometric.admissible (h : Geometric A Y) (hs : General.Semialgebraic A) :
    General.Admissible A Y := General.of_smooth hs h.spread

end Origin

/-!
## Arithmetic of the entire projective connecting module
-/

section Hyper

open SharpPeriods.Lattice Descent Horizontal.Principal Koszul
open scoped Classical

namespace Atlas

variable {ι K : Type} [LinearOrder ι] [Fintype ι] [Field K] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  {T : Spread.Family K (index ι) R} (A : Atlas T) {n : ℕ} {D : Calculus K (Fin n)} (h : Spread.Commuting D)
  {M : Type} [AddCommGroup M] [Module K M] {B : Descent.Connection D M}

include A in
theorem origin (s : Gauss.Subquotient (T.connection h) B) : Origin B :=
  ⟨ι,inferInstance,inferInstance,R,inferInstance,inferInstance,T,h,⟨A⟩,⟨s⟩⟩

include A in
theorem full : Origin (T.connection h) :=
  A.origin h ⟨⊤,LinearMap.id,fun x => ⟨x,Submodule.mem_top,rfl⟩,fun _ _ _ => Submodule.mem_top,fun _ _ _ => rfl⟩

end Atlas

namespace Origin

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n d : ℕ}
  {D : Calculus K (Fin n)} {B : Descent.Connection D M} (h : Origin B)

include h in
theorem finite [CharZero K] : Module.Finite K M := by
  obtain ⟨ι,_,_,R,_,_,T,p,⟨a⟩,⟨q⟩⟩ := h
  let : Module.Finite K (T.absolute p).groups.Cohomology := a.finite p
  exact Module.Finite.of_surjective q.map (fun y => by obtain ⟨x,_,hx⟩ := q.onto y; exact ⟨x,hx⟩)

variable [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d)
  (hD : Extends D Horizontal.Principal.ordinary)

include h E hD in
theorem frame : ∃ (r : ℕ) (F : Descent.Basis K M r), B.Arithmetic F := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap (FunctionField n) K).injective
  let : Module.Finite K M := h.finite
  let F := (Module.finBasis K M).equivFun
  exact ⟨_,F,h.arithmetic E hD F⟩

end Origin

end Hyper

/-!
## Unrestricted graphs and arithmetic finiteness from projective charts
-/

section Claims

open SharpPeriods.Lattice Descent Horizontal.Principal Koszul AlgebraicChart
open scoped Classical

structure Claims : Prop where
  coherent : ∀ (ι K : Type) [LinearOrder ι] [Fintype ι] [Field K] [CharZero K]
    (R : Face ι → Type) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    (T : Spread.Family K (index ι) R) (n : ℕ) (D : Calculus K (Fin n)) (h : Spread.Commuting D),
    Nonempty (Atlas T) → T.Coherent h ∧ Module.Finite K (T.absolute h).groups.Cohomology ∧ Origin (T.connection h)
  arithmetic : ∀ (n d : ℕ) (K M : Type) [Field K] [Algebra (FunctionField n) K]
    [AddCommGroup M] [Module K M] (D : Calculus K (Fin n)) (_ : Descent.Basis (FunctionField n) K d)
    (B : Descent.Connection D M), Extends D Horizontal.Principal.ordinary → Origin B →
      ∃ (r : ℕ) (F : Descent.Basis K M r), B.Arithmetic F
  graph : ∀ n a r (A : Affine n a) (Y : LocalCoeffs n a r),
    General.Semialgebraic A → Geometric A Y → Regular A Y ∧ GraphsOn A Y 1

theorem verified : Claims where
  coherent _ _ _ _ _ _ _ _ _ _ _ _ h a := ⟨a.some.coherent h,a.some.finite h,a.some.full h⟩
  arithmetic _ _ _ _ _ _ _ _ _ E _ h ha := ha.frame E h
  graph _ _ _ _ _ hs h := ⟨h.spread.intrinsic.open_graph.1,(h.admissible hs).unrestricted⟩

end Claims

end
end SharpPeriods.Proper
