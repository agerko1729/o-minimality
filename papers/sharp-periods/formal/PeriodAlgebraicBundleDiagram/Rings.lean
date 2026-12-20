module

public import PeriodAlgebraicBundleDescent
public import PeriodAlgebraicBundleCompare
public import PeriodDiagram.Composition

@[expose] public section

/-! # Algebraic diagrams and their complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleGrid Diagram.Shape Cycles.Chains
variable (K : Type) [CommRing K] [Algebra ℂ K] (G : Diagram.Shape)

structure Rings where
  R : G.Node → Type
  [ring : ∀ i,CommRing (R i)]
  [complex : ∀ i,Algebra ℂ (R i)]
  [base : ∀ i,Algebra K (R i)]
  [tower : ∀ i,IsScalarTower ℂ K (R i)]
  map : ∀ i j,G.Edge i j → R i →ₐ[K] R j
  cancel : ∀ i j, ∑ t, ∑ e : G.Edge i t, ∑ f : G.Edge t j,
    (G.weight i t e * G.weight t j f) • atom ((map t j f).comp (map i t e)) = 0
attribute [instance] Rings.ring Rings.complex Rings.base Rings.tower

def flag : AlgebraicBundleGrid.Flag G.Node where
  order i := G.level i * G.count + i.val
  inj i j h := by
    apply Fin.ext
    have e := congrArg (fun k => k % G.count) h
    simpa [Nat.add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using e
  weight := G.sign
  nz i := by simp [Diagram.Shape.sign]
theorem forward {i j} (e : G.Edge i j) : (flag G).order i < (flag G).order j := by
  change G.level i * G.count + i.val < G.level j * G.count + j.val
  rw [G.order _ _ e,Nat.add_mul,one_mul];omega

structure Block where
  X : G.Node → System
  map : ∀ i j,G.Edge i j → Map (X i) (X j)
  cancel : ∀ i j v, ∑ t, ∑ e : G.Edge i t, ∑ f : G.Edge t j,
    (G.weight i t e * G.weight t j f) • (map t j f).f ((map i t e).f v) = 0

variable {K G}
namespace Block
variable (C : Block G)
abbrev E := Rows C.X
def h : Module.End ℂ C.E where
  toFun v j := ∑ i, ∑ e : G.Edge i j, G.weight i j e • (C.map i j e).f (v i)
  map_add' u v := by funext j;simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' b v := by
    funext j
    simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply,smul_smul,mul_comm b]

def d : Module.End ℂ C.E where
  toFun v j := G.sign j • (C.X j).d (v j)
  map_add' u v := by funext j;simp only [Pi.add_apply,map_add,smul_add]
  map_smul' b v := by funext j;simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_smul,mul_comm b]

theorem horiz (v j) : C.h v j = ∑ i, ∑ e : G.Edge i j, G.weight i j e • (C.map i j e).f (v i) := rfl
theorem vert (v j) : C.d v j = G.sign j • (C.X j).d (v j) := rfl

theorem horizontal (v) : C.h (C.h v) = 0 := by
  funext j
  simp only [horiz,Pi.zero_apply,map_sum,map_smul,Finset.smul_sum,smul_smul]
  have e (t) : (∑ f : G.Edge t j, ∑ i, ∑ e : G.Edge i t,
      (G.weight t j f * G.weight i t e) • (C.map t j f).f ((C.map i t e).f (v i))) =
      ∑ i, ∑ e : G.Edge i t,∑ f : G.Edge t j,
      (G.weight i t e * G.weight t j f) • (C.map t j f).f ((C.map i t e).f (v i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm];simp only [mul_comm]
  simp only [e];rw [Finset.sum_comm];exact Finset.sum_eq_zero fun i _ => C.cancel i j _

theorem vertical (v) : C.d (C.d v) = 0 := by
  funext j;simp only [vert,map_smul,(C.X _).square,smul_zero,Pi.zero_apply]

theorem anti (v) : C.d (C.h v) = -C.h (C.d v) := by
  funext j
  simp only [vert,horiz,map_smul,map_sum,Pi.neg_apply,Finset.smul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  rw [sign_step G e,neg_smul,smul_comm,(C.map i j e).chain]

theorem square (v) : (C.d+C.h) ((C.d+C.h) v)=0 := by
  simp only [LinearMap.add_apply,map_add,vertical,horizontal,anti,zero_add,add_zero,add_neg_cancel]

abbrev total : System where
  E := C.E
  add := inferInstance
  scalar := inferInstance
  d := C.d+C.h
  square := C.square
  ops := (unmarked (C.d+C.h) C.square).ops
  linear i := by cases i <;> rename_i i <;> exact Fin.elim0 i
def layers : Layers C.X (flag G) C.total where
  code := LinearEquiv.refl _ _
  step i v e := by
    change G.sign i • (C.X i).d (v i) + C.h v i = _
    have ee : C.h v i = 0 := by
      rw [horiz]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun f _ => ?_
      have hj : v j = 0 := e j (forward G f)
      rw [hj,map_zero,smul_zero]
    rw [ee,add_zero];rfl
end Block

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Maps of diagrams and assembly -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleGrid
variable {G : Diagram.Shape}
namespace Block
variable (C D : Block G)
structure Morphism where
  map : ∀ j,Map (C.X j) (D.X j)
  commutes : ∀ i j e,Map.Commutes (C.map i j e) (D.map i j e) (map i) (map j)

variable {C D} (p : C.Morphism D)
namespace Morphism
def lin : C.E →ₗ[ℂ] D.E := LinearMap.pi fun j => (p.map j).f.comp (LinearMap.proj j)
theorem eqn (v j) : p.lin v j = (p.map j).f (v j) := rfl
theorem rise (v) : p.lin (C.h v) = D.h (p.lin v) := by
  funext j
  simp only [horiz,eqn,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  rw [p.commutes i j e]
theorem step (v) : p.lin (C.d v) = D.d (p.lin v) := by
  funext j
  rw [eqn,vert,vert,eqn,map_smul,(p.map j).chain]
def total : Map C.total D.total where
  f := p.lin
  chain v := by
    change D.d (p.lin v) + D.h (p.lin v) = p.lin (C.d v + C.h v)
    rw [map_add,p.step,p.rise]
theorem quasi (h : ∀ j,Bijective (p.map j).h) : Bijective p.total.h :=
  comparison C.layers D.layers p.total p.map (fun _ _ => rfl) h
end Morphism

variable {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ} {T : Coframe.Coordinates ℂ K (Fin n)}
    (F : ∀ i,Family T (C.X i) (D.X i))
variable (C D)
def Aligned := ∀ i j e,(F i).Compatible (F j) (C.map i j e) (D.map i j e)
variable {C D} (a : C.Aligned D F)
abbrev Edge (G : Diagram.Shape) (i : G.Node) := Σ j,G.Edge j i
def edge (i : G.Node) (e : Edge G i) : AlgebraicBundleGrid.Edge F (flag G) i where
  j := e.1
  weight := G.weight _ _ e.2
  sign := by change G.sign e.1 = -G.sign i; rw [G.sign_step e.2,neg_neg]
  p := C.map _ _ e.2
  q := D.map _ _ e.2
  commutes := a _ _ e.2
include a in
theorem compatible : AlgebraicBundleGrid.Compatible F C.layers D.layers := by
  apply arrows C.layers D.layers (edge F a)
  · intro i v; rw [rise_eq,Fintype.sum_sigma];rfl
  intro i v; rw [relative_eq,Fintype.sum_sigma];rfl
abbrev family := combine F C.layers D.layers (compatible F a)
theorem regular (h : ∀ i,(F i).Regular) : (family F a).Regular :=
  AlgebraicBundleGrid.regular _ _ _ _ h
end Block

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Relative and absolute Kähler diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative Cycles.Chains
attribute [local instance] AlgebraicBundleRelative.scalar
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
namespace Rings
variable (S : Rings K G)

theorem through (i j : G.Node) {V : Type} [AddCommGroup V] [Module ℂ V] (p : (S.R i →ₐ[K] S.R j) → V) :
    ∑ t, ∑ e : G.Edge i t, ∑ f : G.Edge t j,
    (G.weight i t e * G.weight t j f) • p ((S.map t j f).comp (S.map i t e)) = 0 := by
  simpa only [map_sum,map_smul,extend_atom,map_zero] using congrArg (Cycles.Chains.extend p) (S.cancel i j)

abbrev abs : Rings ℂ G where
  R := S.R
  map i j e := (S.map i j e).restrictScalars ℂ
  cancel i j := S.through i j (fun f => atom (f.restrictScalars ℂ))

theorem cancels (i j) (v : (total K (S.R i)).E) :
    ∑ t, ∑ e : G.Edge i t, ∑ f : G.Edge t j,
    (G.weight i t e * G.weight t j f) • (morph (S.map t j f)).f ((morph (S.map i t e)).f v) = 0 := by
  have q := S.through i j (V := (total K (S.R j)).E) (fun f => (morph f).f v)
  refine Eq.trans ?_ q
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  exact congrArg ((G.weight i t e * G.weight t j f) • ·) (AlgebraicBundleDescent.comp (S.map i t e) (S.map t j f) v).symm

abbrev block : Block G where
  X i := total K (S.R i)
  map i j e := morph (S.map i j e)
  cancel := S.cancels

abbrev rel := S.block.total
abbrev absolute := S.abs.rel
variable {n : ℕ} (T : Coframe.Coordinates ℂ K (Fin n))
def Sub := ∀ i,Submersive (S.R i) T
variable (h : S.Sub T)
abbrev localFamily (i) := AlgebraicBundleRelative.family (S.R i) T (h i)
theorem aligned : S.abs.block.Aligned S.block (S.localFamily T h) :=
  fun i j e => compatible T (S.map i j e) (h i) (h j)
abbrev family : Family T S.absolute S.rel := Block.family (C := S.abs.block) (D := S.block) (S.localFamily T h) (S.aligned T h)
theorem smooth [∀ i,Algebra.Smooth K (S.R i)] : S.Sub T :=
  fun _ => smooth_submersive _ _ _
theorem regular [Algebra.Smooth ℂ K] [∀ i,Algebra.Smooth K (S.R i)] : (S.family T h).Regular :=
  Block.regular (C := S.abs.block) (D := S.block) (S.localFamily T h) (S.aligned T h) fun i => AlgebraicBundleDescent.regular T (h i)
end Rings

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Fibers over algebra characters -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSheet Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
namespace Rings
variable (S : Rings K G)
abbrev projection (i) : C(Pt (S.R i),Pt K) := pre (IsScalarTower.toAlgHom ℂ K (S.R i))
abbrev pointMap (i j) (e : G.Edge i j) := pre (S.abs.map i j e)
abbrev space : Diagram.System G where
  X i := TopCat.of (Pt (S.R i))
  map := S.pointMap
theorem square : S.space.Cancel := fun i j => S.abs.through i j (fun f => atom (pre f))
theorem preserves (i j e y) : S.projection i (S.pointMap i j e y) = S.projection j y := by
  ext z
  exact congrArg y ((S.map i j e).commutes z)
abbrev locus (i) (x : Pt K) := {y | S.projection i y=x}
abbrev bundle : Diagram.Bundle G (Pt K) where
  X := S.space.X
  locus := S.locus
  map i j e _ := ⟨fun y => ⟨S.pointMap i j e y.val,(S.preserves i j e y.val).trans y.prop⟩,
    ((S.pointMap i j e).continuous.comp continuous_subtype_val).subtype_mk _⟩
theorem joint {P : Type} [TopologicalSpace P] (f : P → Pt K) : S.bundle.Joint f := by
  intro i j e
  exact ((continuous_fst.comp continuous_subtype_val).prodMk
    ((S.pointMap i j e).continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
end Rings

end SharpPeriods.AlgebraicBundleDiagram
