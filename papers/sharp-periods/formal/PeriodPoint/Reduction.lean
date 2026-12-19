module

public import PeriodPoint.Matrix
public import PeriodProper.Theorem

@[expose] public section

/-!
# Every horizontal basis has cocycle reductions
-/

namespace SharpPeriods.Point

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Intrinsic admissibility for rational equations on a component
-/

section Criterion

open Descent AlgebraicChart Boxes Horizontal.Principal SharpPeriods.Lattice SharpLN.LN Matrix

namespace Equation

variable {n a r : ℕ} {A : Affine n a} (P : Equation A r) (T : Component A)
  {M : Type} [AddCommGroup M] [Module T.K M] (B : Connection T.D M)
  (F : Descent.Basis T.K M r) (hF : B.matrix F = P.atPoint T)

def presentation (i : Fin n) : Entries T.generic (B.matrix F i) where
  map := P.map i
  regular x hx := P.regular x hx i
  represents j k := by rw [hF]; exact (P.entries T i).represents j k

include hF in
theorem intrinsic (hB : B.Arithmetic F) : Intrinsic A P.localMatrix := by
  let : Module (FunctionField n) M := Module.compHom M (algebraMap (FunctionField n) T.K)
  let : IsScalarTower (FunctionField n) T.K M := ⟨fun a b c => by
    change (a • b) • c = algebraMap (FunctionField n) T.K a • b • c
    rw [Algebra.smul_def,mul_smul]⟩
  exact ⟨_,T.K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    T.D,T.generic,T.frame,B,F,P.presentation T B F hF,T.generates,hB,rfl⟩

include hF in
theorem projective (hB : Proper.Origin B) : Proper.Geometric A P.localMatrix := by
  let : Module (FunctionField n) M := Module.compHom M (algebraMap (FunctionField n) T.K)
  let : IsScalarTower (FunctionField n) T.K M := ⟨fun a b c => by
    change (a • b) • c = algebraMap (FunctionField n) T.K a • b • c
    rw [Algebra.smul_def,mul_smul]⟩
  exact ⟨_,T.K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    T.D,T.generic,T.frame,B,F,P.presentation T B F hF,T.generates,hB,rfl⟩

/-- Only arithmetic on the standard frame of the input system
has to be checked. The extension and lift have been constructed. -/
def Arithmetic := ∃ h : Regular A P.localMatrix, (P.connection T h).Arithmetic (LinearEquiv.refl T.K _)

theorem of_arithmetic (hs : General.Semialgebraic A) (hg : P.Arithmetic T) :
    General.Admissible A P.localMatrix := by
  obtain ⟨h,hg⟩ := hg
  exact ⟨hs,P.intrinsic T _ _ (funext (P.matrix T h)) hg⟩

def Projective := ∃ h : Regular A P.localMatrix, Proper.Origin (P.connection T h)

theorem of_projective (hs : General.Semialgebraic A) (hg : P.Projective T) :
    General.Admissible A P.localMatrix := by
  obtain ⟨h,hg⟩ := hg
  exact (P.projective T _ _ (funext (P.matrix T h)) hg).admissible hs

end Equation

end Criterion

/-!
## A connection on a horizontal family of independent classes
-/

section Basis

open Descent SharpPeriods.Lattice Matrix

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n r : ℕ} {D : Calculus K (Fin n)}
  (B : Connection D M) (Y : Fin n → Matrix (Fin r) (Fin r) K)

/-- A basis of a horizontal subspace. -/
structure Sections where
  z : Fin r → M
  independent : LinearIndependent K z
  rule : ∀ i j, B.op i (z j) = ∑ k, Y i j k • z k

namespace Sections

variable {B Y} (P : Sections B Y)

def map : Row K r →ₗ[K] M := Fintype.linearCombination K P.z

theorem injective : Function.Injective P.map := linearIndependent_iff_injective_fintypeLinearCombination.mp P.independent

theorem standard (j : Fin r) : P.map (Pi.single j 1) = P.z j := by
  change (∑ k, (Pi.single j (1:K) : Row K r) k • P.z k) = _
  simp [Pi.single_apply]

theorem intertwines (i : Fin n) (x : Row K r) : B.op i (P.map x) = P.map (D.row Y i x) := by
  have hx : x ∈ Submodule.span K (standards K r) := by
    rw [span_standards]
    exact fun b => ⟨_,rfl⟩
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [P.standard,D.acts_standard]
    exact P.rule i j
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,B.product,D.field_smul,map_add,map_smul,map_smul,hx]

def connection : Connection D (Row K r) where
  op := D.row Y
  product := D.field_smul Y
  commute i j x := by
    apply P.injective
    rw [← P.intertwines,← P.intertwines,← P.intertwines,← P.intertwines,B.commute]

theorem matrix : P.connection.matrix (LinearEquiv.refl K _) = Y :=
  funext fun i => funext fun j => D.acts_standard _ i j

theorem subquotient : Nonempty (Gauss.Subquotient B P.connection) := by
  obtain ⟨f,hf⟩ := P.map.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr P.injective)
  have he (x) : f (P.map x) = x := DFunLike.congr_fun hf x
  refine ⟨P.map.range,f,fun x => ⟨_,⟨x,rfl⟩,he x⟩,?_,?_⟩
  · rintro i _ ⟨x,rfl⟩
    exact ⟨_,(P.intertwines i x).symm⟩
  · rintro i _ ⟨x,rfl⟩
    rw [P.intertwines,he,he]; rfl

end Sections

end Basis

/-!
## Reading a period system directly from cocycle reductions
-/

section Cocycle

open Descent SharpPeriods.Lattice Matrix AlgebraicChart Koszul
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Fintype ι] [Field K] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] {n r : ℕ}
  {D : Calculus K (Fin n)} (T : Spread.Family K (index ι) R) (h : Spread.Commuting D)
  (Y : Fin n → Matrix (Fin r) (Fin r) K)

/-- Absolute lifts of independent relative classes and their
differential reductions modulo relative coboundaries. -/
structure Reduction where
  w : Fin r → Cartan.Cochains (Cartan.total (Fin n) T.I) R
  alternating : ∀ j, Cartan.Alternates (w j)
  closed : ∀ j, Cartan.base (w j) ∈ (T.absolute h).groups.closed
  independent : LinearIndependent K (fun j => (T.absolute h).groups.quotient (Cartan.base (w j)))
  exact : ∀ i j, Cartan.one i ((T.data h).differential (w j)) - (∑ k, Y i j k • Cartan.base (w k)) ∈
    (T.absolute h).groups.exact

namespace Reduction

variable {T h Y} (P : Reduction T h Y)

def sections : Sections (T.connection h) Y where
  z j := (T.absolute h).groups.quotient (Cartan.base (P.w j))
  independent := P.independent
  rule i j := by
    let C := (T.absolute h).groups
    have he := (C.class_zero (C.le (P.exact i j))).mpr (P.exact i j)
    rw [map_sub,sub_eq_zero,map_sum] at he
    simp only [map_smul] at he
    rw [T.connecting h (P.alternating j) (P.closed j) i]
    exact he

theorem origin (A : Proper.Atlas T) : Proper.Origin P.sections.connection :=
  A.origin h P.sections.subquotient.some

end Reduction

namespace Equation

variable {a : ℕ} {A : Affine n a} (P : Equation A r) (S : Component A)

def Reduces :=
  ∃ (J : Type) (_ : LinearOrder J) (_ : Fintype J) (R : Face J → Type)
    (_ : ∀ i, CommRing (R i)) (_ : ∀ i, Algebra S.K (R i)) (T : Spread.Family S.K (index J) R),
    Nonempty (Proper.Atlas T) ∧ Nonempty (Reduction T S.commutes (P.atPoint S))

theorem geometric (h : P.Reduces S) : Proper.Geometric A P.localMatrix := by
  obtain ⟨_,_,_,_,_,_,_,⟨a⟩,⟨s⟩⟩ := h
  exact P.projective S s.sections.connection _ s.sections.matrix (s.origin a)

theorem admissible (hA : General.Semialgebraic A) (h : P.Reduces S) : General.Admissible A P.localMatrix :=
  (P.geometric S h).admissible hA

end Equation

end Cocycle

/-!
## Every horizontal basis has cocycle reductions
-/

section Realization

open Descent SharpPeriods.Lattice Matrix AlgebraicChart Koszul
open scoped Classical

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n r : ℕ} {D : Calculus K (Fin n)}

def frame (B : Connection D M) (F : Descent.Basis K M r) : Sections B (B.matrix F) where
  z := vec F
  independent := Fintype.linearIndependent_iff.mpr fun g h j => by
    have he := expand F (F.symm g)
    rw [F.apply_symm_apply,h] at he
    have hg := F.symm.injective (he.trans (map_zero F.symm).symm)
    exact congrFun hg j
  rule i j := expand F _

variable {ι : Type} [LinearOrder ι] [Fintype ι] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] {T : Spread.Family K (index ι) R} {h : Spread.Commuting D}
  {Y : Fin n → Matrix (Fin r) (Fin r) K}

def Sections.reduction (S : Sections (T.connection h) Y) : Reduction T h Y := by
  let C := (T.absolute h).groups
  let w := fun j => Cartan.up (H := Fin n) (C.rep (S.z j))
  have hb (j) : Cartan.base (w j) = C.rep (S.z j) := Cartan.base_up _
  have hw (j) : Cartan.Alternates (w j) := Cartan.Alternates.up (C.rep_mem (S.z j)).1
  have hc (j) : Cartan.base (w j) ∈ C.closed := by rw [hb]; exact C.rep_mem _
  have he (j) : C.quotient (Cartan.base (w j)) = S.z j := by rw [hb,C.quotient_rep]
  refine ⟨w,hw,hc,?_,fun i j => ?_⟩
  · change LinearIndependent K (fun j => C.quotient (Cartan.base (w j)))
    simp only [he]; exact S.independent
  · have ha : Cartan.one i ((T.data h).differential (w j)) ∈ C.closed :=
      (T.absolute h).lifts.closed i (C.rep_mem (S.z j))
    apply (C.class_eq ha (C.closed.sum_mem fun k _ => C.closed.smul_mem _ (hc k))).mp
    rw [← T.connecting h (hw j) (hc j) i,map_sum]
    simp only [map_smul,he]
    change ((T.connection h).op i) (C.quotient (Cartan.base (w j))) = _
    rw [he]
    exact S.rule i j

theorem reduction_iff : Nonempty (Reduction T h Y) ↔ Nonempty (Sections (T.connection h) Y) :=
  ⟨fun p => ⟨p.some.sections⟩,fun s => ⟨s.some.reduction⟩⟩

theorem basis_reduction (F : Descent.Basis K (T.absolute h).groups.Cohomology r) :
    Nonempty (Reduction T h ((T.connection h).matrix F)) :=
  ⟨(frame (T.connection h) F).reduction⟩

theorem finite_frame [CharZero K] (A : Proper.Atlas T) (g : Spread.Commuting D) :
    ∃ (r : ℕ) (F : Descent.Basis K (T.absolute g).groups.Cohomology r),
      Nonempty (Reduction T g ((T.connection g).matrix F)) := by
  let : Module.Finite K (T.absolute g).groups.Cohomology := A.finite g
  let F := (Module.finBasis K (T.absolute g).groups.Cohomology).equivFun
  exact ⟨_,F,basis_reduction F⟩

end Realization

end
end SharpPeriods.Point
