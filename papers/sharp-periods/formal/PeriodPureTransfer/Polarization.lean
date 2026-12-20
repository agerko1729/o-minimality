module

public import PeriodPureAtlas

@[expose] public section

/-! # Transport of polarizations and of the integral cohomology lattice -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureTransfer
open RationalHodge FiniteHodge PureDegeneration Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : Set W} (g : Hodge.Full M)
  (e : V ≃ₗ[ℂ] W) (p : ∀x,x∈L ↔ e x∈M)

include p in
theorem compatible (x) : conjugate g (e x) = e (conjugate h x) :=
  RationalHodge.natural h g e.toLinearMap
    (fun x v => ⟨1,by omega,by rw [one_smul];exact (p x).mp v⟩) x

variable {k : ℕ} {F : ℤ → Submodule ℂ V} (B : Polarized h k F)

def form := LinearMap.BilinForm.comp B.H.B e.symm.toLinearMap e.symm.toLinearMap

theorem form_eval (x y) : form h e B (e x) (e y) = B.H.B x y := by
  change B.H.B (e.symm (e x)) (e.symm (e y)) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

def piece (i : Fin (B.depth+1)) := (B.H.H i).map e.toLinearMap

theorem member (i x) : e x ∈ piece h e B i ↔ x ∈ B.H.H i := by
  rw [piece,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]

def source : HodgeStructure W B.depth where
  conjugate := conjugate g
  invol := involution g
  B := form h e B
  real x y := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [compatible h g e p,compatible h g e p,form_eval,form_eval,←B.real,B.H.real]
  symmetric x y := B.H.symmetric (e.symm x) (e.symm y)
  H := piece h e B
  spans := by
    unfold piece
    rw [←Submodule.map_iSup,B.H.spans,Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]
  conjugation i x hx := by
    obtain ⟨z,hz,rfl⟩ := hx
    change conjugate g (e z) ∈ _
    rw [compatible h g e p,member,←B.real]
    exact B.H.conjugation i z hz
  pairs i j t x a y b := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [form_eval]
    exact B.H.pairs i j t x ((member ..).mp a) y ((member ..).mp b)
  positive i x a n := by
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [compatible h g e p,form_eval,←B.real]
    exact B.H.positive i x ((member ..).mp a) (fun z => n (by rw [z,map_zero]))

def push : Polarized g k (fun j => (F j).map e.toLinearMap) where
  depth := B.depth
  shift := B.shift
  weight := B.weight
  H := source h g e p B
  real := rfl
  integral x a y b := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    change form h e B (e x) (e y) ∈ _
    rw [form_eval]
    exact B.integral x ((p x).mpr a) y ((p y).mpr b)
  steps j := by
    rw [B.steps]
    unfold Hodge.Decomposition.Pure.tail
    rw [Submodule.map_iSup]
    apply iSup_congr
    intro i
    rw [Submodule.map_iSup]
    rfl

end SharpPeriods.PureTransfer
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureTransfer
open AlgebraicBundleCech PureForms PureCech Schemes CoverIndependence LocalPeriods
open PureFibers
variable {S X Y : Space} (p : X ⟶ S) (b : Y ⟶ X) (k : ℕ)

theorem shift {s t : Point S} (h : s=t) (v : classes p b s k) :
    move p b h k v ∈ lattice p b t k ↔ v ∈ lattice p b s k := by
  subst t
  rfl

variable [LocallyOfFiniteType S.hom] (U : Patch S) (t : U.parameter)

theorem compare : LocalPeriods.compare p b U t k = RelativeBetti.forward k (Canonical.comparison p b U.enter t) :=
  LinearEquiv.ext fun _ => rfl

theorem rebased (v : classes (U.projection p) (U.mark p b) t k) :
    (LocalPeriods.compare p b U t k).symm.dualMap v ∈ lattice p b (U.base t) k ↔
      v ∈ lattice (U.projection p) (U.mark p b) t k := by
  rw [compare]
  exact RelativeBetti.lattice_iff k (Canonical.comparison p b U.enter t).symm v

private def Preserves {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (L : Set V) (M : Set W) := ∀ v, v ∈ L ↔ e v ∈ M

private theorem preserving (x : Point S) (w : U.base t = x) :
    Preserves ((LocalPeriods.compare p b U t k).symm.dualMap.trans (move p b w k))
      (lattice (U.projection p) (U.mark p b) t k) (lattice p b x k) := by
  intro v
  rw [LinearEquiv.trans_apply, shift, rebased]

private theorem fiberPreserves (x : Point S) :
    Preserves (moveFiber p b x k) (PureAtlas.integral (pr₂ p x) (pullMap p x b) k)
      (lattice p b x k) :=
  preserving p b k (PureFibers.fiber x) (scalar x) x (parameter x)

theorem integral (x : Point S) (v : Dual (b:=pullMap p x b) (pr₂ p x) k idPoint) :
    v∈PureAtlas.integral (pr₂ p x) (pullMap p x b) k ↔ moveFiber p b x k v ∈ lattice p b x k := by
  exact fiberPreserves p b k x v

end SharpPeriods.PureTransfer
