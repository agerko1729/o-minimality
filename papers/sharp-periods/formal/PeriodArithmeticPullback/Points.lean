module

public import PeriodArithmeticPullback.BaseChange
public import PeriodFreeConnection.Horizontal

@[expose] public section

/-!
# Probe maps along an algebraic chart morphism
-/

namespace SharpPeriods.ArithmeticPullback

open Set Function Filter AlgebraicBundle AffineArithmetic

set_option autoImplicit false

noncomputable section

/-!
## Identifying the solution sheaf after pullback
-/

section pbRelation

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
  {F : Connection M} {G : Connection N}

structure Pull (F : Connection M) (G : Connection N) (p : Schemes.Point Y → Schemes.Point X) where
  continuous : Continuous p
  equiv : ∀ y, Dual M (p y) ≃ₗ[ℂ] Dual N y
  solutions : ∀ {O} {g : DualSection M}, AlgebraicBundle.Horizontal F O g →
    AlgebraicBundle.Horizontal G (p ⁻¹' O) (fun y => equiv y (g (p y)))

namespace Pull
variable {p : Schemes.Point Y → Schemes.Point X} (a : Pull F G p)
    {S : Type} [TopologicalSpace S] {q : S → Schemes.Point Y}
    (w : ∀ z, Dual M (p (q z)))

theorem forward (h : Along F (p ∘ q) w) :
    Along G q (fun z => a.equiv (q z) (w z)) := by
  intro x
  obtain ⟨O,ho,hx,g,hg,he⟩ := h x
  exact ⟨p ⁻¹' O,ho.preimage a.continuous,hx,_,a.solutions hg,
    he.mono fun y hy => congrArg (a.equiv (q y)) hy⟩

variable [Smooth X.hom] [Smooth Y.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
theorem backward (hc : Continuous q) (h : Along G q (fun z => a.equiv (q z) (w z))) :
    Along F (p ∘ q) w := by
  intro x
  obtain ⟨O,ho,hx,g,hg,he⟩ := h x
  obtain ⟨A,hA,_⟩ := AlgebraicBundle.solutions F (p (q x)) univ_mem
  let c := (A.basis _ hA).symm (w x)
  have hv : A.family c (p (q x)) = w x := (A.eqn ..).symm.trans ((A.basis _ hA).apply_symm_apply _)
  have hu := a.solutions (A.flat c)
  have hr := unique G (q x) (ho.mem_nhds hx) ((A.opened.preimage a.continuous).mem_nhds hA) hg hu
    (he.self_of_nhds.symm.trans (congrArg (a.equiv (q x)) hv.symm))
  refine ⟨A.O,A.opened,hA,A.family c,A.flat c,?_⟩
  filter_upwards [he,hc.continuousAt.eventually hr] with y hy hz
  exact (a.equiv _).injective (hy.trans hz)

theorem along (hc : Continuous q) :
    Along F (p ∘ q) w ↔ Along G q (fun z => a.equiv (q z) (w z)) :=
  ⟨a.forward w,a.backward w hc⟩
end Pull

end pbRelation

/-!
## Probe maps along an algebraic chart morphism
-/

section pbPoints

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
  {F : Connection M} {G : Connection N}
open CategoryTheory SharpLN.LN
open FreeConnection (space read model standard)
variable (C : Chart M) {A : Type} [CommRing A] [Algebra ℂ A] (f : C.ring →ₐ[ℂ] A)

def base (y : Schemes.Point (space A)) := Op.point C.U ((read y).comp f)

theorem mem (y : Schemes.Point (space A)) : base C f y ∈ Op.locus C.U := Op.mem ..

theorem value (y : Schemes.Point (space A)) (a : C.ring) : Op.value C.U a (base C f y) = read y (f a) :=
  RationalMorphism.value _ _ _

theorem base_eq (y : Schemes.Point (space A)) :
    base C f y = Schemes.along (Schemes.specMap f ≫ (Op.chart C.U).enter) y := by
  change Schemes.specMap ((Schemes.algebraMapOf y).comp f) ≫ _ = y ≫ _
  rw [Schemes.spec_comp,Schemes.spec_recover]
  exact Category.assoc ..

theorem continuous : Continuous (base C f) := by
  rw [funext (base_eq C f)]
  exact Schemes.continuous_along _

variable {l : ℕ} {p : Space l → Schemes.Point (space A)} {x : Space l}

theorem evaluate (a : C.ring) : Op.value C.U a ∘ (base C f ∘ p) = FreeConnection.evaluateAt p (f a) :=
  funext fun y => value C f (p y) a

theorem probe (h : Probe p x) : Probe (base C f ∘ p) x := by
  refine check_probe C.U _ _ (mem ..) ((continuous C f).continuousAt.comp h.continuous) fun a => ?_
  rw [evaluate]
  exact FreeConnection.analytic _ _ h _

end pbPoints

end
end SharpPeriods.ArithmeticPullback
