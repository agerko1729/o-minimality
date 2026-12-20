module

public import PeriodSpecializationHolonomic.Characteristic

@[expose] public section

/-!
# Principal symbols of the actual coordinate vector fields
-/

namespace SharpPeriods.SpecializationHolonomic

open Function SpecializationModules SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Repeated coordinate directions in long words
-/

section Repeated

variable {n : ℕ} (w : List (Fin n))

theorem count_sum : ∑ i : Fin n, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons k w ih => simp [List.count_cons,Finset.sum_add_distrib,ih]

theorem extract (i : Fin n) (m : ℕ) (h : m ≤ w.count i) :
    ∃ v, w.Perm (List.replicate m i ++ v) := by
  induction m generalizing w with
  | zero => exact ⟨w,.refl _⟩
  | succ k ih =>
    have hm := List.perm_cons_erase (List.count_pos_iff.mp (by omega : 0 < w.count i))
    obtain ⟨v,hv⟩ := ih (w.erase i) (by rw [List.count_erase_self]; omega)
    exact ⟨v,by rw [List.replicate_succ,List.cons_append]; exact hm.trans (hv.cons i)⟩

theorem repeated (m : Fin n → ℕ) (h : ∑ i, m i < w.length) :
    ∃ i v, w.Perm (List.replicate (m i) i ++ v) := by
  rw [← count_sum w] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt h
  obtain ⟨v,hv⟩ := extract w i (m i) hi.le
  exact ⟨i,v,hv⟩

end Repeated

/-!
## Lowering the order of every sufficiently long word
-/

section Drop

variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {n : ℕ}
  {d : Fin n → N → N}
  (G : Good A d) (m : Fin n → ℕ) (c : Fin n → A)
  (hc : ∀ i p x, x ∈ G.F p → c i • (d i)^[m i] x ∈ G.F (p+m i-1))

include hc in
theorem Good.drop {w : List (Fin n)} (h : ∑ i, m i < w.length) {p : ℤ} {x : N} (hx : x ∈ G.F p) :
    (∏ i, c i) • word d w x ∈ G.F (p+w.length-1) := by
  obtain ⟨i,v,hv⟩ := repeated w m h
  rw [permutes d G.commutes hv,word_append,word_power,hv.length_eq,List.length_append,List.length_replicate,
    show p+↑(m i + v.length)-1 = p+↑v.length+↑(m i)-1 by omega,
    ← Finset.prod_erase_mul _ c (Finset.mem_univ i),mul_smul]
  exact Submodule.smul_mem _ _ (hc i _ _ (G.word_order p v hx))

include hc in
theorem Good.step (p : ℤ) (j : ℕ) (h : ∑ i, m i < j) :
    Lattice.lower (generated A d (G.F p) j) (∏ i, c i) ≤ G.F (p+j-1) := by
  rw [Lattice.lower,Submodule.map_le_iff_le_comap,generated,Submodule.span_le]
  rintro _ ⟨w,hw,x,hx,rfl⟩
  change (∏ i, c i) • word d w x ∈ G.F (p+j-1)
  rcases hw.eq_or_lt with he | he
  · subst j
    exact G.drop m c hc h hx
  · exact Submodule.smul_mem _ _ (G.increasing (by omega : p + w.length ≤ p+j-1) (G.word_order p w hx))

end Drop

/-!
## A holonomic module on an integral affine chart is generically finite
-/

section Finite

variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {n : ℕ}
  {d : Fin n → N → N}
  (G : Good A d)
  [Algebra ℂ A] [Algebra.Smooth ℂ A] [IsDomain A] (F : Frame ℂ A (Fin n))

include F in
theorem Good.finite_on (h : G.Holonomic) : ∃ a : A, a ≠ 0 ∧ Specialization.FiniteOn a N := by
  choose m c hn hc using G.power F h
  obtain ⟨p,hp⟩ := G.generation
  let a := ∏ i, c i
  let b := ∑ i, m i
  let q := p + (b:ℤ)
  have hv (j : ℕ) : ∀ x ∈ G.F (q+j), a^j • x ∈ G.F q := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro x hx
      have hj := G.step m c hc p (b+(j+1)) (Nat.lt_add_of_pos_right (Nat.succ_pos j))
      have he : q+↑(j+1) = p+↑(b+(j+1)) := by simp [q,add_assoc]
      rw [he] at hx
      have hm := hj (Lattice.lower_mem _ _ (hp _ hx))
      rw [← he,show q+↑(j+1)-1=q+↑j by omega] at hm
      rw [pow_succ,mul_smul]
      exact ih _ hm
  refine ⟨a,Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),G.F q,G.finite q,fun x => ?_⟩
  obtain ⟨t,ht⟩ := G.exhaustive x
  refine ⟨(t-q).toNat,hv _ x (G.increasing ?_ ht)⟩
  omega

end Finite

/-!
## Principal symbols of the actual coordinate vector fields
-/

section System

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ} (F : Frame ℂ A (Fin n)) (P : Differential A)

def derivative (i : Fin n) : P.sections → P.sections := P.connection.apply (F.dual i)

theorem flat : Commutes (derivative F P) := by
  have hc : Variation.Coordinates F.u F.dual :=
    ⟨fun i j => by rw [F.acts]; by_cases he : i = j <;> simp [he],F.span⟩
  intro i j x
  have he := P.connection.bracket (F.dual i) (F.dual j) 0 (fun y => by rw [hc.commute i j,sub_self]; rfl) x
  rw [map_zero,AddMonoidHom.zero_apply] at he
  exact sub_eq_zero.mp he.symm

/-- Existence of a good order filtration with characteristic variety
of dimension at most the number of chart coordinates. -/
def Holonomic := ∃ G : Good A (derivative F P), G.Holonomic

theorem finite_on [Algebra.Smooth ℂ A] [IsDomain A] (h : Holonomic F P) :
    ∃ a : A, a ≠ 0 ∧ Specialization.FiniteOn a P.sections := by
  obtain ⟨G,hG⟩ := h
  exact G.finite_on F hG

end System

end
end SharpPeriods.SpecializationHolonomic
