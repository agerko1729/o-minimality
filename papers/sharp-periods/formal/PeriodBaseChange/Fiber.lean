module

public import PeriodBaseChange.Density
public import PeriodBaseChange.Characters

@[expose] public section

/-!
# The semialgebraic diagram map on each fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open scoped AffineRings
open AlgebraicPairs AffineRings Cech

namespace Arrow

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering m K} {B : Covering m L}
  [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ L (B.ring i)]
  (f : Arrow u A B)
  (E : Layout A.cochains) (F : Layout B.cochains) (s : Point L) (i : Index m)

def pre := (E.space i).pre (F.space i) (f.complex i)

theorem eval_pre (x : (F.bundle.fiber (F.base.store s)).X i) :
    f.pre E F i x.val = (E.space i).store (f.point i (B.readPoint F i _ x)).val := by
  exact ((congrArg (f.pre E F i) (B.read_eq F i _ x)).symm.trans ((E.space i).pre_store _ _ _))

theorem pre_mem (x : (F.bundle.fiber (F.base.store s)).X i) :
    f.pre E F i x.val ∈ E.fiber i (E.base.store (s.comp u)) := by
  let y := B.readPoint F i (F.base.store s) x
  have h : B.basePoint i y = s := F.base.injective (B.read_base F i _ x)
  rw [eval_pre]
  refine ⟨(E.space i).store_mem (f.point i y).2,?_⟩
  refine (E.base.pre_store _ _ _).trans (congrArg E.base.store ?_)
  exact (f.base i y).trans (congrArg (fun c : Point L => c.comp u) h)

def fiberMap : C((F.bundle.fiber (F.base.store s)).X i,(E.bundle.fiber (E.base.store (s.comp u))).X i) :=
  ⟨fun x => ⟨f.pre E F i x.val,f.pre_mem E F s i x⟩,
    (((E.space i).pre_smooth (F.space i) _).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem read_fiber (x : (F.bundle.fiber (F.base.store s)).X i) :
    A.readPoint E i _ (f.fiberMap E F s i x) = f.point i (B.readPoint F i _ x) :=
  Subtype.ext ((E.space i).injective ((A.read_eq _ _ _ _).trans (f.eval_pre _ _ _ _ _)))

def mapFiber : (F.bundle.fiber (F.base.store s)).Morphism (E.bundle.fiber (E.base.store (s.comp u))) where
  map := f.fiberMap E F s
  comm i j e := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    let h := (adj e).subset
    have he : ((B.restrict i j h).restrictScalars ℂ).comp (f.complex i) =
        (f.complex j).comp ((A.restrict i j h).restrictScalars ℂ) :=
      AlgHom.ext (fun a => DFunLike.congr_fun (f.comm i j h).symm a)
    refine ((E.space i).pre_comp (F.space i) (F.space j) _ _ x.2.1).trans ?_
    exact (congrArg (fun g => (E.space i).pre (F.space j) g x.val) he).trans
      ((E.space i).pre_comp (E.space j) (F.space j) _ _ x.2.1).symm

theorem compatible : Compatible f (E.realize A.constant) (F.realize B.constant) (f.mapFiber E F s) where
  scalar i b x := by
    change Hartshorne.slice (E.value i) _ _ _ = Hartshorne.slice (F.value i) _ _ _
    rw [Layout.value_at,Layout.value_at]
    exact (E.space i).pre_value (F.space i) (f.complex i) b x.2.1
  carries n i _ h := Embeddings.compose_poly h ((E.space i).pre_poly (F.space i) (f.complex i))

end Arrow
end SharpPeriods.RelativeBase
