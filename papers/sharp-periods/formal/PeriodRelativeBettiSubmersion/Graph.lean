module

public import PeriodRelativeBettiSubmersion.Power

@[expose] public section

/-!
# Neighborhood deformation of the mixed Čech fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open SharpLN.LN Set Topology
open scoped Classical

namespace Patch

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
  {n : ℕ} {A : Patch X} {E : Patch Z}

/-- Polynomial coordinates on one patch. -/
def Param (A : Patch X) (q : X → RealSpace n) :=
  ∃ f, Stokes.Description.Tuple f ∧ ∀ z, q (A.f z) = f z.val

/-- On the source patch, the relation is equality of the
specified base coordinates with some polynomial tuple. -/
def Graph (A : Patch X) (q : Y → RealSpace n) (R : Y → X → Prop) :=
  ∃ f, Stokes.Description.Tuple f ∧ ∀ y z, R y (A.f z) ↔ q y = f z.val

theorem Param.pull {q : X → RealSpace n} {g : Z → X} (h : A.Param q) (he : E.Pull A g) :
    E.Param (q ∘ g) := by
  obtain ⟨f,hf,hh⟩ := h
  obtain ⟨u,hu,hv⟩ := he
  refine ⟨_,hf.pre hu,fun z => ?_⟩
  obtain ⟨w,hw,ht⟩ := hv z
  exact (congrArg q hw.symm).trans ((hh w).trans (congrArg f ht))

theorem Graph.test {R : Y → X → Prop} {q : Y → RealSpace n} {u : Z → Y} {v : Z → X}
    (h : A.Graph q R) (he : E.Param (q ∘ u)) (hh : E.Pull A v) :
    E.Valid (fun z => R (u z) (v z)) := by
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨p,hp,hq⟩ := he
  obtain ⟨s,hs,hu⟩ := hh
  refine ⟨_,hp.eqv (hf.pre hs),fun z => ?_⟩
  obtain ⟨w,hw,ht⟩ := hu z
  change R (u (E.f z)) (v (E.f z)) ↔ p z.val = f (s z.val)
  rw [← hw,hg,← hq,ht]
  rfl

end Patch

variable {X Y K : TopCat.{0}} (R : Y → X → Prop) (S : Y → K → Prop)
  {b : ℕ} (q : Y → RealSpace b) (P : Patch Y) (H : Patch K)

theorem mixedDeforms (hp : P.Param q) (hk : H.Graph q S) (hu : Function.Surjective H.f)
    (hr : ∀ y x, R y x → ∃ A : Patch X, x ∈ range A.f ∧ A.Graph q R)
    (n m : ℕ) (z : Tuple R n) (hz : z.1.1 ∈ range P.f) :
    Deforms (Tuple.base (iter S R n) m ⁻¹' {z}) := by
  choose A ha hg using fun i => hr _ _ (z.2 i)
  let V := P.product (Patch.power A)
  have hv : V.Valid (fun t => ∀ i, R t.1 (t.2 i)) := Patch.Valid.all fun i =>
    (hg i).test (hp.pull (P.left _)) ((Patch.slot A i).comp (P.right _))
  let B : Patch (Tuple R n) := V.sub hv
  have hb : z ∈ range B.f := V.mem_sub hv (P.mem_product _ hz (Patch.mem_power A ha))
  let J : Fin m → Patch K := fun _ => H
  let W := B.product (Patch.power J)
  have hw : W.Valid (fun t => ∀ i, S t.1.1.1 (t.2 i)) := Patch.Valid.all fun i =>
    hk.test (((hp.pull (P.left _)).pull (V.val hv)).pull (B.left _)) ((Patch.slot J i).comp (B.right _))
  let C : Patch (Tuple (iter S R n) m) := W.sub hw
  have hc : C.Valid (fun t => t.1.1 = z) := ((B.equal z).pull (B.left _)).pull (W.val hw)
  refine Patch.deform hc fun t ht => W.mem_sub hw (B.mem_product _ ?_ (Patch.mem_power J fun i => hu _))
  change t.1.1 = z at ht
  rw [ht]
  exact hb

end SharpPeriods.Hyperdescent
