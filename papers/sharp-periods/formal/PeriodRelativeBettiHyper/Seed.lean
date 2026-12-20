module

public import PeriodRelativeBettiHyper.Match
public import PeriodRelativeBettiHyper.Finite

@[expose] public section

/-!
# Filling all degenerate faces from the injective coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open CategoryTheory hiding Injective
open Schemes Hypercover Function
open scoped Schemes

namespace Coskeleton

variable {N k n : ℕ} {D : Truncated N} {hk : k ≤ N}

structure Seed (D : Truncated N) (hk : k ≤ N) (n : ℕ) where
  atFace : ∀ {j}, j ≤ k → (f : Arrow j n) → Injective f → Point (D.X j)
  law : ∀ {i j} (hi : i ≤ k) (hj : j ≤ k) (f : Arrow i j) (g : Arrow j n)
    (hf : Injective f) (hg : Injective g),
    atFace hi (g.comp f) (hg.comp hf) = atFace hj g hg ≫ D.map (hi.trans hk) (hj.trans hk) f

namespace Seed

variable (s : Seed D hk n) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)

def value (f : Arrow i n) : Point (D.X i) :=
  let F := Factor.make f
  s.atFace (F.le.trans hi) F.b F.one ≫ D.map (hi.trans hk) ((F.le.trans hi).trans hk) F.a

theorem compute (f : Arrow i j) (g : Arrow j n) (hg : Injective g) :
    s.value hi (g.comp f) = s.atFace hj g hg ≫ D.map (hi.trans hk) (hj.trans hk) f := by
  let F := Factor.make (g.comp f)
  obtain ⟨e,he,hf⟩ := F.through f g hg rfl
  have h : Injective e := by
    intro p q h
    apply F.one
    rw [← he]
    exact congrArg g h
  have huv := s.law (F.le.trans hi) hj e g h hg
  simp only [he] at huv
  change s.atFace (F.le.trans hi) F.b F.one ≫ D.map _ _ F.a = _
  rw [huv,Category.assoc,← D.comp',hf]

theorem read (f : Arrow i n) (hf : Injective f) : s.value hi f = s.atFace hi f hf := by
  have h := s.compute hi hi OrderHom.id f hf
  rw [D.id',Category.comp_id] at h
  exact h

theorem coherent (f : Arrow i j) (g : Arrow j n) :
    s.value hi (g.comp f) = s.value hj g ≫ D.map (hi.trans hk) (hj.trans hk) f := by
  let F := Factor.make g
  change s.value hi (g.comp f) = (s.atFace (F.le.trans hj) F.b F.one ≫ D.map _ _ F.a) ≫ _
  rw [Category.assoc,← D.comp']
  have h := s.compute hi (F.le.trans hj) (F.a.comp f) F.b F.one
  have he : F.b.comp (F.a.comp f) = g.comp f := congrArg (·.comp f) F.eq'
  rwa [he] at h

def complete : D.Match hk n :=
  ⟨fun i f => s.value (Nat.le_of_lt_succ i.2) f,fun a b f g => s.coherent a b f g⟩

theorem continuous_complete {T : Type} [TopologicalSpace T] (v : T → Seed D hk n)
    (hv : ∀ {i} (hi : i ≤ k) (f : Arrow i n) (hf : Injective f), Continuous (fun t => (v t).atFace hi f hf)) :
    Continuous (fun t => (v t).complete) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun f => ?_
  let F := Factor.make f
  have hi := Nat.le_of_lt_succ i.isLt
  exact (continuous_along (D.map (hi.trans hk) ((F.le.trans hi).trans hk) F.a)).comp
    (hv (F.le.trans hi) F.b F.one)

end Seed

theorem ext {x y : D.Match hk n}
    (h : ∀ {i} (hi : i ≤ k) (f : Arrow i n), Injective f → D.entry x.1 hi f = D.entry y.1 hi f) : x = y := by
  apply Subtype.ext
  funext i f
  have hi := Nat.le_of_lt_succ i.isLt
  let F := Factor.make f
  change D.entry x.1 hi f = D.entry y.1 hi f
  rw [← F.eq',x.2 hi (F.le.trans hi),y.2 hi (F.le.trans hi),h _ _ F.one]

end Coskeleton

end SharpPeriods.Hyperdescent
