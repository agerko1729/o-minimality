module

public import PeriodRationalSections.Definable

@[expose] public section

/-!
# Differential simplicity of the polynomial ring in characteristic zero
-/

namespace SharpPeriods.RationalSections

open Set Function Filter RationalEtale RationalFunctions

set_option autoImplicit false

noncomputable section

/-!
## Common polynomial denominators on affine charts
-/

section rGeneric

open scoped Classical
variable {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] (t : Fin n → R) (f : Pt R → ℂ)

def ideal : Ideal (Poly n) where
  carrier := {q | ∃ a : R, ∀ x : Pt R, x (read t q) * f x = x a}
  zero_mem' := ⟨0,fun x => by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun x => by rw [map_add,map_add,add_mul,ha,hb,map_add]⟩
  smul_mem' := by
    rintro r _ ⟨a,ha⟩
    exact ⟨read t r * a,fun x => by rw [smul_eq_mul,map_mul,map_mul,mul_assoc,ha,map_mul]⟩

def Generic := ideal t f ≠ ⊥

def Regular := ∃ a : R, ∀ x : Pt R, f x = x a

variable {t f}

theorem regular_iff : Regular f ↔ (1 : Poly n) ∈ ideal t f := by
  change Regular f ↔ ∃ a : R, ∀ x : Pt R, x (read t 1) * f x = x a
  simp only [Regular,map_one,one_mul]

theorem descend (T : Table t) (h : ∀ i, Rational (principal T.H) (fun y => T.coeff f y i)) :
    Generic t f := by
  choose a b hb he using h
  let q := ∏ i, b i
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  have hv (i) : b i ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose c hc using hv
  have hu (i) (y) (hy : y ∈ principal T.H) :
      MvPolynomial.eval y q * T.coeff f y i = MvPolynomial.eval y (c i * a i) := by
    rw [hc i,map_mul,map_mul,← he i y hy]; ring
  refine (Submodule.ne_bot_iff _).mpr ⟨T.H * q,?_,mul_ne_zero T.ne hq⟩
  refine ⟨read t T.H * ∑ i, read t (c i * a i) * T.b i,fun x => ?_⟩
  rw [map_mul,map_mul,map_mul,mul_assoc]
  by_cases hy : coords t x ∈ principal T.H
  · rw [← T.represents f hy x rfl]
    congr 1
    rw [Table.expansion,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,map_mul,value,hu i _ hy,value]
  have hz : x (read t T.H) = 0 := by rw [value]; exact not_ne_iff.mp hy
  rw [hz,zero_mul,zero_mul]

theorem generic {E : AffineRings.Affine R} (h : (read t).toRingHom.Etale)
    (hd : Defined E f) (ha : Holomorphic t f) : Generic t f :=
  let T := (table t h).some
  descend T (fun i => rational (hd.coeff T i) (analytic_coeff T ha i))

theorem common {ι : Type} [Fintype ι] {f : ι → Pt R → ℂ} (h : ∀ i, Generic t (f i)) :
    (⨅ i, ideal t (f i)) ≠ ⊥ := by
  choose a ha hn using fun i => (Submodule.ne_bot_iff _).mp (h i)
  refine (Submodule.ne_bot_iff _).mpr ⟨∏ i, a i,?_,Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)⟩
  rw [Submodule.mem_iInf]
  exact fun i => Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (ha i)

end rGeneric

/-!
## Differential simplicity of the polynomial ring in characteristic zero
-/

section rSimple

open scoped Classical
open MvPolynomial
variable {n : ℕ}

theorem drops (i : Fin n) (p : Poly n) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have he : (pderiv i p).support.Nonempty := by simpa using h
  obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup _ he Finsupp.degree
  change (pderiv i p).totalDegree = Finsupp.degree m at hmax
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hd := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  change Finsupp.degree (m + Finsupp.single i 1) ≤ p.totalDegree at hd
  rw [map_add,Finsupp.degree_single,← hmax] at hd
  exact hd

theorem constant (p : Poly n) (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst m; simp
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! he; exact hm (Finsupp.ext he)
  have ht : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  have he := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  rw [h,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,tsub_add_cancel_of_le ht] at he
  have hn (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hc := (mul_eq_zero.mp he.symm).resolve_right (hn _)
  simp [hc,coeff_C,Ne.symm hm]

theorem simple (I : Ideal (Poly n)) (hn : I ≠ ⊥) (hd : ∀ i p, p ∈ I → pderiv i p ∈ I) : I = ⊤ := by
  have hp : ∃ k, ∃ p ∈ I, p ≠ 0 ∧ p.totalDegree = k := by
    obtain ⟨u,hu,hv⟩ := (Submodule.ne_bot_iff _).mp hn
    exact ⟨_,u,hu,hv,rfl⟩
  obtain ⟨p,hp',h0,hm⟩ := Nat.find_spec hp
  have he : ∀ i, pderiv i p = 0 := by
    intro i
    by_contra! h
    exact Nat.find_min hp (hm ▸ drops i p h) ⟨_,hd i p hp',h,rfl⟩
  have hc := constant p he
  rw [hc] at h0 hp'
  exact I.eq_top_of_isUnit_mem hp' ((isUnit_iff_ne_zero.mpr (fun h => h0 (by rw [h,map_zero]))).map C)

end rSimple

end
end SharpPeriods.RationalSections
