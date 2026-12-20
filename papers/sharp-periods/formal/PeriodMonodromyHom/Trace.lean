module

public import PeriodMonodromyHom.Inverse

@[expose] public section

/-!
# An equivariantly split difference of conjugate maps is zero
-/

noncomputable section

namespace SharpPeriods.MonodromyHom

open Set Function Module
open scoped Classical
set_option autoImplicit false
variable {V U E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

variable (g : V ≃ₗ[ℂ] V) (h : U ≃ₗ[ℂ] U)
variable [FiniteDimensional ℂ V]

theorem rank (f : V →ₗ[ℂ] U) (r : U →ₗ[ℂ] V) (a : ∀x,f (r (f x))=f x) :
    LinearMap.trace ℂ V (r.comp f)=finrank ℂ f.range := by
  let e := f.rangeRestrict
  let b := r.comp f.range.subtype
  have t : e.comp b=LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    exact Subtype.ext (a x)
  rw [show r.comp f=b.comp e from rfl,LinearMap.trace_comp_comm',t,LinearMap.trace_id]

theorem vanishes (f : V →ₗ[ℂ] U) (p : Inverse g h (diff g h f)) : diff g h f=0 := by
  obtain ⟨r,s,t⟩ := p
  have u : r.comp (diff g h f)=g.conj (r.comp f)-r.comp f := by
    ext x
    change r (h (f (g.symm x))-f x)=g (r (f (g.symm x)))-r (f x)
    rw [map_sub,s]
  have w := rank _ r t
  rw [u,map_sub,LinearMap.trace_conj',sub_self] at w
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp w.symm))

omit [FiniteDimensional ℂ V]
theorem first (v : IsNilpotent (diff g h)) {A : (V →ₗ[ℂ] U) → Prop}
    (c : ∀f,A f → A (diff g h f)) (r : ∀f,A f → Fixed g h (diff g h f) → Fixed g h f)
    {f : V →ₗ[ℂ] U} (a : A f) : Fixed g h f := by
  obtain ⟨n,s⟩ := v
  have q (j:ℕ) : ∀x,A x → (diff g h ^ j) x=0 → Fixed g h x := by
    induction j with
    | zero =>
      intro x _ z
      have : x=0 := z
      rw [this,←fixed,map_zero]
    | succ j t =>
      intro x m z
      apply r x m (t _ (c x m) ?_)
      rw [pow_succ] at z;exact z
  exact q n f a (by rw [s];rfl)


end SharpPeriods.MonodromyHom
