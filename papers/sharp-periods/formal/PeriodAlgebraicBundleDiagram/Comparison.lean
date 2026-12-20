module

public import PeriodAlgebraicBundleDiagram.Rings

@[expose] public section

/-! # Complex singular cochains of a finite diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSheet Cycles.Chains
open scoped AffineRings
variable {G : Diagram.Shape} (D : Diagram.System G)

structure Site where
  sets : ∀ i,Cochains.Kind (D.X i)
  closed : ∀ i j e,Cochains.Preserves (sets j) (sets i) (D.map i j e)

abbrev full : Site D where
  sets _ := Cochains.all _
  closed _ _ _ _ _ _ _ := mem_univ _

namespace Site
variable {D} (F : Site D)
abbrev row (i) := (F.sets i).total
abbrev arrow (i j) (e : G.Edge i j) := Cochains.pull (D.map i j e) (F.closed i j e)
theorem compose (i t j e f v n) (σ : ↥((F.sets j).pick n)) :
    (F.arrow t j f).f ((F.arrow i t e).f v) n σ =
      (F.sets i).value v n (((D.map i t e).comp (D.map t j f)).comp σ.val) := by
  have hy := F.closed t j f n _ σ.prop
  have hx := F.closed i t e n _ hy
  rw [Cochains.Kind.value,dite_eq_left (show ((D.map i t e).comp (D.map t j f)).comp σ.val ∈ (F.sets i).pick n from hx)];rfl

theorem cancels (h : D.Cancel) (i j) (v : (F.row i).E) :
    ∑ t, ∑ e : G.Edge i t, ∑ f : G.Edge t j,
    (G.weight i t e * G.weight t j f) • (F.arrow t j f).f ((F.arrow i t e).f v) = 0 := by
  funext n σ
  let p := Cycles.Chains.extend (fun q : C(D.X j,D.X i) => (F.sets i).value v n (q.comp σ.val))
  have he := congrArg p (h i j)
  simp only [map_sum,map_smul,map_zero,p,extend_atom] at he
  simp only [Finset.sum_apply,Pi.smul_apply]
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  exact congrArg ((G.weight i t e * G.weight t j f) • ·) (F.compose i t j e f v n σ)

abbrev block (h : D.Cancel) : Block G where
  X := F.row
  map := F.arrow
  cancel := F.cancels h
abbrev total (h : D.Cancel) := (F.block h).total

variable {D' : Diagram.System G} (F' : Site D') (p : D.Morphism D')
def Preserves := ∀ i,Cochains.Preserves (F.sets i) (F'.sets i) (p.map i)
def pull (h : D.Cancel) (h' : D'.Cancel) (e : F.Preserves F' p) : (F'.block h').Morphism (F.block h) where
  map i := Cochains.pull (p.map i) (e i)
  commutes i j f v := by
    funext n σ;apply congrArg (v n);apply Subtype.ext
    exact congrArg (fun a : C(D.X j,D'.X i) => a.comp σ.val) (p.comm i j f).symm
def restrict (h : D.Cancel) : ((full D).block h).Morphism (F.block h) where
  map _ := Cochains.restrict (fun _ _ _ _ => mem_univ _)
  commutes _ _ _ _ := rfl
end Site

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## De Rham comparison on a smooth affine diagram -/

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
theorem fiber_cancel (x) : (S.bundle.fiber x).Cancel := by
  apply S.square.transfer
  intro i j a b hab
  apply ContinuousMap.ext;intro y
  exact Subtype.ext (DFunLike.congr_fun hab y.val)
theorem pull_cancel {P : Type} [TopologicalSpace P] (f : P → Pt K) : (S.bundle.pull f (S.joint f)).Cancel := by
  apply S.square.transfer
  intro i j a b hab
  apply ContinuousMap.ext;intro y
  exact Subtype.ext (Prod.ext rfl (DFunLike.congr_fun hab y.val.2))

abbrev Presentation := ∀ i, Emb (S.R i)
variable (E : S.Presentation)
abbrev tame : Site S.space where
  sets i := kind (E i) univ
  closed i j e _ _ h := ⟨fun _ => mem_univ _,SmoothDescent.tame_forward (E i) (E j) (S.abs.map i j e) h.2⟩
abbrev integrate : S.abs.block.Morphism ((S.tame E).block S.square) where
  map i := AlgebraicBundleCompare.integrate (E i) univ
  commutes i j e := AlgebraicBundleCompare.square (E i) (E j) (S.abs.map i j e)
abbrev restrict := (S.tame E).restrict S.square
abbrev singular := (AlgebraicBundleDiagram.full S.space).total S.square
theorem captures : Bijective (S.restrict E).total.h :=
  (S.restrict E).quasi fun i => (AlgebraicBundleSheet.full (E i)).captures.bijective
def comparison : S.absolute.H →ₗ[ℂ] S.singular.H :=
  (LinearEquiv.ofBijective (S.restrict E).total.h (S.captures E)).symm.toLinearMap.comp (S.integrate E).total.h
theorem determines (x) : (S.restrict E).total.h (S.comparison E x) = (S.integrate E).total.h x :=
  (LinearEquiv.ofBijective (S.restrict E).total.h (S.captures E)).apply_symm_apply _
theorem compares [∀i,Algebra.Smooth ℂ (S.R i)] : Bijective (S.comparison E) :=
  (LinearEquiv.ofBijective (S.restrict E).total.h (S.captures E)).symm.bijective.comp
    ((S.integrate E).quasi fun i => AlgebraicBundleCompare.smooth (E i))
end Rings

end SharpPeriods.AlgebraicBundleDiagram
