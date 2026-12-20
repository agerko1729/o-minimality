module

public import PeriodFiniteHodge.Lattice

@[expose] public section

/-!
# Finiteness of the lattice isometries of a positive integral form
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open Hodge RationalHodge
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {L : Set V} {M : Set T}

variable {h : Full L} {B : Bil V} (p : Positive h B)
include p

theorem fixed_nonneg {u : V} (hu : conjugate h u = u) : 0 ≤ (B u u).re := by
  rcases eq_or_ne u 0 with rfl | e
  · simp
  have g := (p.positive u e).le
  rw [hu] at g
  exact (Complex.nonneg_iff.mp g).1

theorem bound {v w : V} (hv : v ∈ L) (hw : w ∈ L) :
    |(B v w).re| ≤ (B v v).re + (B w w).re := by
  have e := conjugate_mem h v hv
  have d := conjugate_mem h w hw
  have h₁ := fixed_nonneg p (u := v+w) (by rw [map_add,e,d])
  have h₂ := fixed_nonneg p (u := v-w) (by rw [map_sub,e,d])
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,p.symmetric w v,
    Complex.add_re,Complex.sub_re] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

theorem nondegenerate : Injective B := by
  apply LinearMap.ker_eq_bot.mp
  refine bot_unique fun x hx => ?_
  by_contra e
  have ht := p.positive x e
  rw [LinearMap.mem_ker.mp hx,LinearMap.zero_apply] at ht
  exact lt_irrefl _ ht

def group (L : Set V) (B : Bil V) := {f : V ≃ₗ[ℂ] V | MapsTo f L L ∧ ∀ x y, B (f x) (f y) = B x y}

theorem pair_values (v w : V) (hv : v ∈ L) (hw : w ∈ L) :
    ((fun f : V ≃ₗ[ℂ] V => B (f v) w) '' group L B).Finite := by
  obtain ⟨m,hm⟩ := exists_int_gt ((B v v).re + (B w w).re)
  refine ((finite_Icc (-m) m).image (fun k : ℤ => (k : ℂ))).subset ?_
  rintro _ ⟨f,⟨a,b⟩,rfl⟩
  obtain ⟨i,hi⟩ := p.integral _ (a hv) _ hw
  change (i : ℂ) = B (f v) w at hi
  have t := bound p (a hv) hw
  rw [b,← hi,Complex.intCast_re] at t
  refine ⟨i,?_,hi⟩
  have he := abs_le.mp (t.trans hm.le)
  change -m ≤ i ∧ i ≤ m
  exact_mod_cast he

theorem group_finite : (group L B).Finite := by
  obtain ⟨n,E,hE⟩ := h
  let b := (Pi.basisFun ℂ (Fin n)).map E
  have e (i : Fin n) : b i ∈ L := by
    rw [hE]
    exact ⟨Pi.basisFun ℤ (Fin n) i,congrArg E (integers_unit i)⟩
  let code (f : V ≃ₗ[ℂ] V) (i : Fin n × Fin n) := B (f (b i.1)) (b i.2)
  have j : Injective code := by
    intro f g eq
    have he : f.toLinearMap = g.toLinearMap := by
      refine b.ext fun i => nondegenerate p (b.ext fun k => ?_)
      exact congrFun eq (i,k)
    exact LinearEquiv.ext (LinearMap.congr_fun he)
  refine Set.Finite.of_finite_image ?_ j.injOn
  refine (Set.Finite.pi (fun z : Fin n × Fin n => pair_values p _ _ (e z.1) (e z.2))).subset ?_
  rintro _ ⟨f,hf,rfl⟩ i _
  exact ⟨f,hf,rfl⟩

end SharpPeriods.FiniteHodge
