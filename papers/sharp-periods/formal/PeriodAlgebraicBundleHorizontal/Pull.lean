module

public import PeriodAlgebraicBundleWitness
public import PeriodAlgebraicBundleIntrinsic
public import PeriodDiagramStack

@[expose] public section

/-! # Pullback of absolute witnesses through compatible diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHorizontal
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleRelative
open AlgebraicBundleTruncation.Diagram (reduction)
variable {G : Diagram.Shape} (S : Rings K G) {k : ℕ}
open AlgebraicBundleWitness AlgebraicBundleCoherent AlgebraicBundleOrigin
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
variable {L : Type} [CommRing L] [Algebra ℂ L] {J : Diagram.Shape}
  (B : Coframe.Coordinates ℂ L (Fin n)) (T : Rings L J)
structure Compatible (f : Map S.absolute T.absolute) (g : Map S.rel T.rel) : Prop where
  degree : S.grade.Preserves T.grade g
  project : ∀v,(reduction T).f (f.f v)=g.f ((reduction S).f v)
  wedge : ∀i v,f.f (exterior D S i v)=exterior B T i (f.f v)
namespace Compatible
variable {D S B T} {f : Map S.absolute T.absolute} {g : Map S.rel T.rel} (h : Compatible D S B T f g)
theorem reads {y} {x : S.H k} (e : Reads S y x) : Reads T (f.f y) (h.degree.map k x) := by
  obtain ⟨v,hv,hc⟩ := e
  exact ⟨g.z v,by rw [h.project,hv];rfl,(g.cls v).symm.trans (congrArg _ hc)⟩
theorem witness {x : S.H k} {z} (e : Witness D S x z) :
    Witness B T (h.degree.map k x) (fun i => h.degree.map k (z i)) := by
  obtain ⟨y,w,hy,hx,hz⟩ := e
  refine ⟨f.f y,fun i => f.f (w i),?_,h.reads hx,fun i => h.reads (hz i)⟩
  rw [f.chain,hy,map_sum]
  exact Finset.sum_congr rfl fun i _ => h.wedge _ _
end Compatible
variable {S} {T' : Rings L G} {a : K →ₐ[ℂ] L} (f : AlgebraicBundleBase.Morphism a S T')
theorem compatible (hx : ∀i,B.x i=a (D.x i)) : Compatible D S B T' f.abs.total f.rel where
  degree := f.grade
  project v := funext fun i => funext fun j => f.project i j (v i j)
  wedge i v := by
    funext j
    change (morph (f.map j)).f (G.sign j • _) = G.sign j • _
    rw [map_smul]
    apply congrArg (G.sign j • ·)
    funext l
    cases l with
    | zero => exact map_zero (DeRham.pull (f.map j) 0)
    | succ l =>
      change DeRham.pull (f.map j) (l+1) (DeRham.wedge ℂ (algebraMap K (S.R j) (D.x i)) l (v j l)) =
        DeRham.wedge ℂ (algebraMap L (T'.R j) (B.x i)) l (DeRham.pull (f.map j) l (v j l))
      rw [wedge_natural,hx,f.base]
variable {a : K} {T'' : Rings (Away a) G} (f : AlgebraicBundleBase.Morphism (localize a) S T'')
theorem localized {x : S.H k} {z} (h : Witness D S x z) :
    Witness (old D a) T'' (f.coho k x) (fun i => f.coho k (z i)) :=
  (compatible D (old D a) f (fun _ => rfl)).witness h
end SharpPeriods.AlgebraicBundleHorizontal


end

/-! ## Augmentation of absolute forms to a smooth resolution -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHorizontal
open Schemes
open scoped Schemes
variable {G : Diagram.Shape}
open AlgebraicBundleDiagram DiagramCover Hyperdescent Hyperdescent.Stack
variable {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
  [∀ i, Algebra.FiniteType ℂ (S.R i)]
variable {N : ℕ} (M : Resolution S N)

open DiagramStack
namespace Stack
variable {S M} (A : Layout S M)

open AlgebraicBundleRelative
variable (v : S.absolute.E) (j : (shape G N).Node)

def lift : S.absolute.E →ₗ[ℂ] A.rings.absolute.E := LinearMap.pi fun j =>
  if index j = 0 then (morph ((A.origin j).restrictScalars ℂ)).f.comp (LinearMap.proj (base j)) else 0

theorem lift_apply : lift A v j =
    if index j = 0 then (morph ((A.origin j).restrictScalars ℂ)).f (v (base j)) else 0 := by
  unfold lift
  rw [LinearMap.pi_apply]
  split <;> rfl

theorem vertical : A.rings.abs.block.d (lift A v) j = lift A (S.abs.block.d v) j := by
  rw [Block.vert,lift_apply,lift_apply]
  by_cases h : index j = 0
  · rw [ite_eq_left h,ite_eq_left h,Block.vert,map_smul,Layout.same_sign j h]
    exact congrArg (_ • ·) ((morph ((A.origin j).restrictScalars ℂ)).chain _)
  rw [ite_eq_right h,ite_eq_right h,map_zero,smul_zero]

def entry (i : G.Node) (u : S.R i →ₐ[K] A.R j) := (morph (u.restrictScalars ℂ)).f (v i)

theorem stack_entry (t : (shape G N).Node) (e : (shape G N).Edge t j) :
    (shape G N).weight t j e • (A.rings.abs.block.map t j e).f (lift A v t) =
      if index t = 0 then (shape G N).weight t j e • entry A v j (base t) ((A.edge t j e).comp (A.origin t)) else 0 := by
  rw [lift_apply]
  split
  · exact congrArg (_ • ·) (funext fun n => (DeRham.pull_comp ((A.origin t).restrictScalars ℂ) n ((A.edge t j e).restrictScalars ℂ) _).symm)
  rw [map_zero]
  change (shape G N).weight t j e • (0 : AlgebraicBundleRelative.Forms ℂ (A.R j)) = 0
  exact @smul_zero ℂ (AlgebraicBundleRelative.Forms ℂ (A.R j)) _ _ ((shape G N).weight t j e)

theorem horizontal : A.rings.abs.block.h (lift A v) j = lift A (S.abs.block.h v) j := by
  rw [Block.horiz,lift_apply]
  refine Eq.trans ?_ ((@Layout.augmented G K _ _ S _ N M A _ (total ℂ (A.R j)).add j (entry A v j) (total ℂ (A.R j)).scalar).trans ?_)
  · exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => stack_entry A v j t e
  split
  · rw [Block.horiz]
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    exact congrArg (_ • ·) (funext fun n => DeRham.pull_comp (S.abs.map i (base j) e) n ((A.origin j).restrictScalars ℂ) _)
  rfl

def chain : AlgebraicBundleLine.Map S.absolute A.rings.absolute where
  f := lift A
  chain v := by
    change A.rings.abs.block.d (lift A v) + A.rings.abs.block.h (lift A v) = lift A (S.abs.block.d v + S.abs.block.h v)
    rw [map_add]
    exact congrArg₂ (· + ·) (funext (vertical A v)) (funext (horizontal A v))

open AlgebraicBundleWitness
open AlgebraicBundleTruncation.Diagram (reduction)
variable {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))

theorem compatible : Compatible D S D A.rings (chain A) A.chain where
  degree := A.degree
  project v := by
    change (reduction A.rings).f (lift A v) = A.lift ((reduction S).f v)
    funext j m
    change forget K (A.R j) m (lift A v j m) = _
    rw [lift_apply,Layout.lift_apply]
    split
    · exact project_natural (A.origin j) m (v (base j) m)
    · exact map_zero (forget K (A.R j) m)
  wedge i v := by
    funext j
    change lift A (exterior D S i v) j = (shape G N).sign j • ω (A.R j) D i (lift A v j)
    rw [lift_apply,lift_apply]
    split
    next h =>
      change (morph ((A.origin j).restrictScalars ℂ)).f (G.sign (base j) • _) = _
      rw [map_smul,Layout.same_sign j h]
      apply congrArg (G.sign (base j) • ·)
      funext m
      cases m with
      | zero => exact map_zero (DeRham.pull ((A.origin j).restrictScalars ℂ) 0)
      | succ m =>
        let a := (A.origin j).restrictScalars ℂ
        change DeRham.pull a (m+1) (DeRham.wedge ℂ (algebraMap K (S.R (base j)) (D.x i)) m (v (base j) m)) =
          DeRham.wedge ℂ (algebraMap K (A.R j) (D.x i)) m (DeRham.pull a m (v (base j) m))
        rw [wedge_natural,show a (algebraMap K (S.R (base j)) (D.x i)) =
          algebraMap K (A.R j) (D.x i) from (A.origin j).commutes _]
    rw [map_zero]
    exact (@smul_zero ℂ (AlgebraicBundleRelative.Forms ℂ (A.R j)) _ _ ((shape G N).sign j)).symm

theorem witness {k : ℕ} {x : S.H k} {z} (h : Witness D S x z) :
    Witness D A.rings (A.cohomology k x) (fun i => A.cohomology k (z i)) :=
  (compatible A D).witness h
end Stack
end SharpPeriods.AlgebraicBundleHorizontal
