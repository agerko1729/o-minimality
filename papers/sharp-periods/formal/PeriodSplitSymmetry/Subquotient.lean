module

public import PeriodSplitSymmetry.Morphisms

@[expose] public section

/-!
# A rationally split weight cut descends through a surjection and restricts through an injection
-/

noncomputable section

namespace SharpPeriods.SplitSymmetry

open Function Set CategoryTheory AlgebraicGeometry
open WeightRetractions (Retracts Good Keeps Split)
open DeligneGeometry (Mixed)
open RationalHodge (Agrees fractions)
open SaitoExact (RationalMap)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} {M : Mixed L} {R : Mixed K}

open MixedSubobjects (ofMixed mixed)
variable {g : V →ₗ[ℂ] U} {k : ℤ} {p : Module.End ℂ V} {q : Module.End ℂ U}
  (a : Good M (M.W k) p) (b : Good R (R.W k) q) (h : M.Maps R g)
include h
theorem descend (e : Function.Surjective g) (v : Split M (M.W k)) : Split R (R.W k) := by
  obtain ⟨p,a⟩ := v
  obtain ⟨u,s⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr e)
  let q := g.comp (p.comp u)
  have t (x) : q (g x)=g (p x) := by
    have r : u (g x)-x∈g.ker := by
      change g (u (g x)-x)=0
      rw [map_sub,show g (u (g x))=g x from LinearMap.congr_fun s _,sub_self]
    have j := stable a (mixed h).kernel r
    change g (p (u (g x)-x))=0 at j
    rw [map_sub,map_sub,sub_eq_zero] at j
    exact j
  refine ⟨q,⟨fun y => h.weight k (a.1.hits _),?_⟩,?_,?_⟩
  · intro y u
    rw [←(h.identifies e k).2] at u
    obtain ⟨x,w,rfl⟩ := u
    rw [t,a.1.fixes _ w]
  · intro y v
    obtain ⟨x,rfl⟩ := e y
    obtain ⟨z,u,w⟩ := rational_lift h x (RationalHodge.integral _ v)
    rw [←w,t]
    exact extend h.rational (extend a.2.1 u)
  intro j y v
  rw [←(h.identifies e j).1] at v
  obtain ⟨x,w,rfl⟩ := v
  rw [t];exact h.hodge j (a.2.2 j w)

theorem inherit (e : Injective g) (v : Split R (R.W k)) : Split M (M.W k) := by
  obtain ⟨q,b⟩ := v
  obtain ⟨u,s⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr e)
  let p := u.comp (q.comp g)
  have t (x) : g (p x)=q (g x) := by
    obtain ⟨y,w⟩ := stable b (mixed h).range (show g x∈g.range from ⟨x,rfl⟩)
    change g (u (q (g x)))=_
    rw [←w,show u (g y)=y from LinearMap.congr_fun s _]
  have r {A : Submodule ℂ V} {B : Submodule ℂ U} (f : A.map g=B⊓g.range) (x : V) (d : q (g x)∈B) : p x∈A := by
    have w : g (p x)∈B⊓g.range := ⟨(t x).symm ▸ d,_,rfl⟩
    rw [←f] at w
    obtain ⟨y,h',a⟩ := w
    exact e a ▸ h'
  refine ⟨p,⟨fun x => r (h.strict k).2 x (b.1.hits _),fun x a => e ((t x).trans (b.1.fixes _ (h.weight _ a)))⟩,?_,
    fun j x a => r (h.strict j).1 x (b.2.2 j (h.hodge j a))⟩
  intro x a
  obtain ⟨y,w,c⟩ := rational_lift h (p x) ((t x).symm ▸ extend b.2.1 (h.rational a))
  exact e c ▸ w


end SharpPeriods.SplitSymmetry
