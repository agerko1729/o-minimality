module

public import PeriodDeligneLineHodge

@[expose] public section

/-! # Rational subspaces survive arbitrary coefficient projections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineExtension
open MarkedLine DeligneLineHodge RationalHodge
open PuncturePeriods (turn turn_ne)
variable {n m : ℕ} {a : Fin n → ℂ} {b : Fin (m+1) → ℂ} (h : Distinct a b)

open RelativeBetti
variable {M A : Type} [AddCommGroup M] [AddCommGroup A] [Module ℂ A]
  {f : M →+ A} {W : Submodule ℂ (Module.Dual ℂ A)}

theorem projects (e : Rational (Universal.integralDual f) W) : DeligneRational.Projects f W := by
  intro x hx
  let P (x : W) := ∀ g : ℂ →ₗ[ℚ] ℚ, ∃ y∈W,∀m, y (f m)=(g (x.val (f m)):ℂ)
  suffices ∀x:W,P x from this ⟨x,hx⟩
  intro z
  have hz : z∈Submodule.span ℂ (within (Universal.integralDual f) W) := by rw [e];trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    intro g
    refine ⟨(g 1:ℂ) • z.val, W.smul_mem _ z.prop, fun m => ?_⟩
    obtain ⟨d,hd⟩ := hz m
    change (d:ℂ)=z.val (f m) at hd
    change (g 1:ℂ) * z.val (f m) = _
    rw [← hd,show g (d:ℂ)=d • g 1 by rw [← map_zsmul];simp,zsmul_eq_mul,
      Rat.cast_mul,Rat.cast_intCast,mul_comm]
  | zero =>
    intro g
    exact ⟨0,W.zero_mem,fun _ => by simp⟩
  | add x y _ _ a b =>
    intro g
    obtain ⟨u,hu,eu⟩ := a g
    obtain ⟨v,hv,ev⟩ := b g
    exact ⟨u+v,W.add_mem hu hv,fun m => by simp [eu,ev]⟩
  | smul a x _ ih =>
    intro g
    exact ih (g.comp (LinearMap.mulLeft ℚ a))

def Torsion (x : ℂ) : Prop := ∃ k:ℕ,0<k ∧ x^k=1

theorem exponential (x : ℂ) :
    Torsion (Complex.exp x) ↔ ∃t:ℚ,(t:ℂ)=turn⁻¹*x := by
  constructor
  · rintro ⟨k,hk,ek⟩
    obtain ⟨d,hd⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      ((Complex.exp_nat_mul x k).trans (ek.trans Complex.exp_zero.symm))
    rw [zero_add] at hd
    change (k:ℂ)*x=(d:ℂ)*turn at hd
    refine ⟨(d:ℚ)/k,?_⟩
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast]
    have e : (k:ℂ)≠0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [turn_ne,e]
    linear_combination -hd
  rintro ⟨t,ht⟩
  refine ⟨t.den,t.den_pos,?_⟩
  rw [← Complex.exp_nat_mul,← Complex.exp_zero]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  use t.num
  rw [zero_add]
  change (t.den:ℂ)*x=(t.num:ℂ)*turn
  rw [Rat.cast_def] at ht
  have e : (t.den:ℂ)≠0 := Nat.cast_ne_zero.mpr t.den_pos.ne'
  field_simp [turn_ne,e] at ht
  linear_combination -ht

end SharpPeriods.DeligneLineExtension


end

/-! ## The extension class in the relative period matrix -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineExtension
open MarkedLine DeligneLineHodge RationalHodge
open PuncturePeriods (turn turn_ne)
variable {n m : ℕ} {a : Fin n → ℂ} {b : Fin (m+1) → ℂ} (h : Distinct a b)

def normalized (i : Fin n) : V a b := turn⁻¹ • omega h i
theorem inside (i : Fin n) : normalized h i∈F₁ h :=
  Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

theorem span_normalized : F₁ h=Submodule.span ℂ (range (normalized h)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [show omega h i = turn • normalized h i from (smul_inv_smul₀ turn_ne _).symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact inside h i)

variable {h} (s : Cuts h)

theorem loop (i k : Fin n) :
    normalized h i (s.cycle ℂ (.inr k))=if i=k then 1 else 0 := by
  change turn⁻¹ * omega h i _ = _
  rw [s.omega_loop,mul_ite,inv_mul_cancel₀ turn_ne,mul_zero]

theorem ray (i : Fin n) (j : Fin m) :
    normalized h i (s.cycle ℂ (.inl j))=turn⁻¹*s.logs j i := by
  change turn⁻¹ * omega h i _ = _
  rw [s.omega_ray]

def rationalLogs := ∀ (j : Fin m) (i : Fin n),∃t:ℚ,(t:ℂ)=turn⁻¹*s.logs j i

theorem necessary (e : Rational (L a b) (F₁ h)) : rationalLogs s := by
  intro j i
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α:=ℂ))
  let w := normalized h i
  obtain ⟨v,hv,ev⟩ := projects (f:=RelativeBetti.inc (pair a b) 1) e w (inside h i) g
  have E (k : Index n m) : v (s.cycle ℂ k)=(g (w (s.cycle ℂ k)):ℂ) := by
    rw [← s.integer];exact ev _
  have a : v-w∈W₀ h := by
    apply (circles h s _).mpr
    intro k
    change v _ - normalized h i _=0
    rw [E,show w = normalized h i from rfl,loop]
    split <;> simp [hg]
  have t : v=w := sub_eq_zero.mp (Submodule.disjoint_def.mp
    (splitting h).disjoint _ a ((F₁ h).sub_mem hv (inside h i)))
  subst v
  exact ⟨_,(E (.inl j)).symm.trans (ray s i j)⟩

theorem sufficient (e : rationalLogs s) : Rational (L a b) (F₁ h) := by
  apply (rational_iff _ _).mpr
  rw [span_normalized]
  apply DeligneTate.generated
  rintro _ ⟨i,rfl⟩
  have t : ∀k:Index n m,∃c:ℚ,(c:ℂ)=normalized h i (s.betti k) := by
    intro k
    rw [s.betti_apply]
    rcases k with j|k
    · rw [ray];exact e j i
    rw [loop]
    split
    · exact ⟨1,Rat.cast_one⟩
    exact ⟨0,Rat.cast_zero⟩
  choose c hc using t
  obtain ⟨d,hd,g⟩ := common c
  refine ⟨d,hd,(s.lattice_iff _).mpr (fun k => ?_)⟩
  change ∃a:ℤ,(a:ℂ)=d • normalized h i (s.betti k)
  rw [← hc]; exact g k

variable (h)
theorem criterion : Rational (L a b) (F₁ h) ↔
    ∀(j : Fin m) (i : Fin n),Torsion ((b j.succ-a i)/(b 0-a i)) := by
  let v := cuts h
  rw [show Rational (L a b) (F₁ h) ↔ rationalLogs v from ⟨necessary v,sufficient v⟩]
  simp only [rationalLogs,← v.exp_logs,exponential]

end SharpPeriods.DeligneLineExtension


end

/-! ## Kummer extensions on actual rational pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineExtension
open MarkedLine DeligneLineHodge RationalHodge
open PuncturePeriods (turn turn_ne)
variable {n m : ℕ} {a : Fin n → ℂ} {b : Fin (m+1) → ℂ} (h : Distinct a b)

def Split : Prop := ∃U ≤ F₁ h,IsCompl (W₀ h) U ∧ Rational (L a b) U

theorem split_iff : Split h ↔ Rational (L a b) (F₁ h) := by
  constructor
  · rintro ⟨U,hu,hh,e⟩
    suffices U=F₁ h by rwa [← this]
    rw [← sup_bot_eq U,← (splitting h).inf_eq_bot,← sup_inf_assoc_of_le _ hu,
      hh.symm.sup_eq_top,top_inf_eq]
  exact fun e => ⟨_,le_rfl,splitting h,e⟩

theorem split : Split h ↔
    ∀(j : Fin m) (i : Fin n),Torsion ((b j.succ-a i)/(b 0-a i)) :=
  (split_iff h).trans (criterion h)

theorem kummer (z : ℂ) (hz : z≠0) (hu : z≠1) : Distinct ![0] ![1,z] := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hu,Ne.symm hu]
  intro j i
  fin_cases j <;> fin_cases i <;> simp [hz]

theorem value (z : ℂ) (hz : z≠0) (hu : z≠1) : Split (kummer z hz hu) ↔ Torsion z := by
  rw [split]
  simp

theorem two : ¬Split (kummer 2 (by norm_num) (by norm_num)) := by
  rw [value 2 (by norm_num) (by norm_num)];rintro ⟨k,hk,e⟩
  have q : (2:ℕ)^k=1 := by exact_mod_cast e
  exact (one_lt_pow₀ (by decide : 1<2) hk.ne').ne' q

theorem negative : Split (kummer (-1) (by norm_num) (by norm_num)) := by
  rw [value (-1) (by norm_num) (by norm_num)];exact ⟨2,by decide,by norm_num⟩

def Claims : Prop :=
  (∀ {n m : ℕ} {a : Fin n → ℂ} {b : Fin (m+1) → ℂ} (h : Distinct a b), Split h ↔
    ∀(j : Fin m) (i : Fin n),Torsion ((b j.succ-a i)/(b 0-a i))) ∧
  ¬Split (kummer 2 (by norm_num) (by norm_num)) ∧
    Split (kummer (-1) (by norm_num) (by norm_num))
theorem verified : Claims := ⟨@split,two,negative⟩

end SharpPeriods.DeligneLineExtension
