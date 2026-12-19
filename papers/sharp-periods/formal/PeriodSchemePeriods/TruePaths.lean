module

public import PeriodSchemePeriods.Continuation
public import PeriodSchemePeriods.Parameterized

@[expose] public section

/-!
# Equivalence with transport on the categorical fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles Cycles.Transport SharpLN.LN Boxes

namespace Regions

variable {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X} (A : Regions C f)
  {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (p : X ⟶ affine K)
  (E : AffineRings.Layout (A.covering p).cochains) {k : ℕ} (z : A.Cohomology p k)

omit [Algebra.FiniteType ℂ K] [Nontrivial K] in
theorem send_bijective {s : Point (affine K)} {t : E.base.Ambient} (he : atSlot s E.base = t) :
    Function.Bijective (sendClass E.base p f k s he) := by
  subst t
  exact (bettiEquiv p s f E.base k).bijective

variable {b : ℕ} {U : Set (RealSpace (b+E.base.dim))} (h : Used E.base U)
  {I : Type} (l : RealSpace (b+E.base.dim) → I) (v : RealSpace (b+E.base.dim) → ℂ)

theorem continued_iff : A.Continued p E z h l v ↔ (A.pairing p E z).Continuation U l v := by
  refine ⟨A.continuation p E z h l v,fun H x => ?_⟩
  obtain ⟨c,hc⟩ := H x.val x.2
  obtain ⟨e,rfl⟩ := (A.send_bijective p E (k := k) (h.slot x)).2 c
  refine ⟨e,fun y γ hγ => ?_⟩
  let δ := γ.map continuous_subtype_val
  obtain ⟨d,hd,he⟩ := hc y.val δ (fun i => ⟨(γ i).2,hγ i⟩)
  obtain ⟨w,rfl⟩ := (A.send_bijective p E (k := k) (h.slot y)).2 d
  refine ⟨w,?_,(A.send_value p E z (h.slot y) w).symm.trans he⟩
  exact (send_travels E.base p f k (h.slot x) (h.slot y) (γ.map h.continuous) (δ.map continuous_suffix)
    (fun i => h.slot (γ i)) e w).mpr hd

/-- Piecewise continuation on the true fibers. -/
inductive Reached (x : U) (c : betti p f (h.point x) k) :
    (y : U) → betti p f (h.point y) k → Prop
  | start : Reached x c x c
  | step {y w : U} {d e} (H : Reached x c y d) (γ : Path y w)
    (ok : ∀ i, l (γ i).val = l y.val) (travel : Travels p f k (γ.map h.continuous) d e) :
      Reached x c w e

def Lifts := ∀ (x y : U) (γ : Path x y), (∀ i, l (γ i).val = l x.val) →
  ∀ c : betti p f (h.point x) k, ∃ d, Travels p f k (γ.map h.continuous) c d

/-- An initial class on each component. Only the scalar
is required to be independent of the choice of path. -/
def Initial :=
  ∀ y : U, ∃ x : U, (∃ γ : Path x y, ∀ i, l (γ i).val = l x.val) ∧
    ∃ c : betti p f (h.point x) k, ∀ w d, A.Reached p E h l x c w d → A.period p E z (h.point w) d = v w.val

theorem initial (H : A.Initial p E z h l v) (hl : A.Lifts p E (k := k) h l) :
    A.Continued p E z h l v := by
  intro x
  obtain ⟨w,⟨γ,hγ⟩,e,he⟩ := H x
  obtain ⟨c,hc⟩ := hl w x γ hγ e
  refine ⟨c,fun y δ hδ => ?_⟩
  obtain ⟨d,hd⟩ := hl x y δ hδ c
  exact ⟨d,hd,he y d ((Reached.start.step γ hγ hc).step δ hδ hd)⟩

end Regions

theorem Parameterized.intrinsic {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X} {A : Regions C f}
    {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {p : X ⟶ affine K} {E : AffineRings.Layout (A.covering p).cochains}
    {k b l r : ℕ} {z : A.Cohomology p k} (P : Parameterized p A E z b l r) :
    A.Continued p E z (show Used E.base P.domain from P.used) P.label P.scalar :=
  (A.continued_iff p E z _ _ _).mpr P.continued
end SharpPeriods.Schemes
