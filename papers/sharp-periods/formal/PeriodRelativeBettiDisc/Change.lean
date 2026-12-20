module

public import PeriodRelativeBettiDisc.Actual

@[expose] public section

/-!
# Comparing all endpoint transports under a change of the pair along a loop
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Function CategoryTheory AlgebraicGeometry Monodromy Module
open scoped Schemes

namespace Diagram

variable (D E : Diagram)

structure Change where
  source : D.fiber ≅ E.fiber
  target : D.total ≅ E.total
  start : D.start ≫ target.hom = source.hom ≫ E.start
  finish : D.finish ≫ target.hom = source.hom ≫ E.finish

namespace Change

variable {D E} (w : D.Change E) {K : Type} [CommRing K] (A : TopPair.{0} ⥤ ModuleCat.{0} K)

def image := (A.mapIso w.source).toLinearEquiv

theorem same (a b : A.obj D.fiber) : D.Same A a b ↔ E.Same A (w.image A a) (w.image A b) := by
  rw [Same,← (A.mapIso w.target).toLinearEquiv.injective.eq_iff]
  change (A.map D.start ≫ A.map w.target.hom) a = (A.map D.finish ≫ A.map w.target.hom) b ↔ _
  rw [← Functor.map_comp,← Functor.map_comp,w.start,w.finish,Functor.map_comp,Functor.map_comp]
  rfl

variable (k : ℕ)

abbrev z : D.Z k ≃ₗ[ℤ] E.Z k := w.image (RelativeBetti.integral k)
abbrev c : D.C k ≃ₗ[ℂ] E.C k := w.image (Cycles.Transport.singular k)
abbrev q : E.Q k ≃ₗ[ℚ] D.Q k := ((qFunctor k).mapIso w.source.op).toLinearEquiv

theorem restricts (a b : E.Q k) : D.Restricts k (w.q k a) (w.q k b) ↔ E.Restricts k a b := by
  let M := qFunctor k
  let f := (M.mapIso w.target.op).toLinearEquiv
  have h (x : D.fiber ⟶ D.total) (y : E.fiber ⟶ E.total)
      (he : x ≫ w.target.hom = w.source.hom ≫ y) (v : cohom ℚ E.total k) :
      M.map x.op (f v) = w.q k (M.map y.op v) := by
    change (M.map w.target.hom.op ≫ M.map x.op) v = (M.map y.op ≫ M.map w.source.hom.op) v
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,he]
  constructor
  · rintro ⟨v,h₀,h₁⟩
    obtain ⟨u,rfl⟩ := f.surjective v
    exact ⟨u,(w.q k).injective ((h _ _ w.start _).symm.trans h₀),
      (w.q k).injective ((h _ _ w.finish _).symm.trans h₁)⟩
  rintro ⟨v,rfl,rfl⟩
  exact ⟨f v,h _ _ w.start _,h _ _ w.finish _⟩

theorem scalar (v : D.Z k) : inc E.fiber k (w.z k v) = w.c k (inc D.fiber k v) :=
  inc_natural w.source.hom k v

theorem value (a : E.Q k) (v : D.C k) :
    Scalar.includeQ E.fiber k a (w.c k v) = Scalar.includeQ D.fiber k (w.q k a) v :=
  LinearMap.congr_fun (Scalar.include_natural _ _ w.source.hom a).symm v

def conjugate {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V ≃ₗ[K] V) (e : V ≃ₗ[K] W) : W ≃ₗ[K] W := (e.symm.trans f).trans e

theorem apply_conjugate {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V ≃ₗ[K] V) (e : V ≃ₗ[K] W) (v : V) : conjugate f e (e v) = e (f v) := by
  simp [conjugate]

def carry (a : D.Action k) : E.Action k where
  complex := conjugate a.complex (w.c k)
  integral := conjugate a.integral (w.z k)
  rational := conjugate a.rational (w.q k).symm
  travels x y := by
    obtain ⟨x,rfl⟩ := (w.c k).surjective x
    obtain ⟨y,rfl⟩ := (w.c k).surjective y
    rw [apply_conjugate,(w.c k).injective.eq_iff,a.travels]
    exact w.same _ _ _
  moves x y := by
    obtain ⟨x,rfl⟩ := (w.z k).surjective x
    obtain ⟨y,rfl⟩ := (w.z k).surjective y
    rw [apply_conjugate,(w.z k).injective.eq_iff,a.moves]
    exact w.same _ _ _
  restricts x y := by
    change (w.q k).symm (a.rational (w.q k x)) = y ↔ _
    rw [LinearEquiv.symm_apply_eq,a.restricts,w.restricts]
  comparison x := by
    obtain ⟨v,rfl⟩ := (w.z k).surjective x
    rw [apply_conjugate,w.scalar,w.scalar,a.comparison,apply_conjugate]
  duality x y := by
    obtain ⟨v,rfl⟩ := (w.c k).surjective y
    rw [apply_conjugate,w.value,w.value]
    change Scalar.includeQ _ _ (w.q k ((w.q k).symm (a.rational (w.q k x)))) _ = _
    rw [LinearEquiv.apply_symm_apply,a.duality]

include w in
theorem transfer [Module.Finite ℤ (D.Z k)] (h : D.Good k) : E.Good k := by
  let _ := Module.Finite.equiv (w.z k)
  obtain ⟨a,ha,_⟩ := h
  refine E.good k (w.carry k a) ?_
  have hr : D.r k = E.r k := (w.c k).finrank_eq
  rw [e,← hr]
  exact quotient a.complex _ (w.c k).toLinearMap.toAddMonoidHom
    (fun x => (apply_conjugate a.complex (w.c k) x).symm) (w.c k).surjective ha.1

end Change
end Diagram

end SharpPeriods.RelativeBetti.DiscMonodromy
