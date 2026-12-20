module

public import PeriodDeligneLayers

@[expose] public section

/-! # Smallest integral forms on oriented rays -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMinimal
open Hodge Hodge.Decomposition RationalHodge DeligneLayers
variable {V:Type} [AddCommGroup V] [Module ℂ V] (L:Set V) (B:LinearMap.BilinForm ℂ V)

def Integral := ∀x∈L,∀y∈L,B x y∈ZC
def Minimal := B=0 ∨ ∀a:ℝ,0<a → Integral L ((a:ℂ) • B) → 1≤a

theorem detects (h:Full L) (u:B≠0) : ∃x∈L,∃y∈L,B x y≠0 := by
  by_contra! a
  exact u (determines h fun x hx => determines h (fun y hy => a x hx y hy))

theorem natural_size {x:ℂ} (h:x∈ZC) : ∃n:ℕ,‖x‖=n := by
  obtain ⟨z,r⟩ := h
  change (z:ℂ)=x at r
  refine ⟨z.natAbs,?_⟩
  rw [←r,Complex.norm_intCast,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]

theorem minimal (h:Full L) (a:Integral L B) :
    ∃t:ℝ,0<t ∧ Integral L ((t:ℂ) • B) ∧ Minimal L ((t:ℂ) • B) := by
  by_cases b:B=0
  · refine ⟨1,zero_lt_one,?_,Or.inl ?_⟩
    · simpa using a
    simp [b]
  obtain ⟨x,hx,y,hy,u⟩ := detects L B h b
  let P := fun n:ℕ => ∃t:ℝ,0<t ∧ Integral L ((t:ℂ) • B) ∧ t*‖B x y‖=n
  have eq (t:ℝ) (ht:0<t) (hB:Integral L ((t:ℂ) • B)) : ∃n:ℕ,t*‖B x y‖=n := by
    have v : (t:ℂ)*B x y∈ZC := hB x hx y hy
    obtain ⟨n,hn⟩ := natural_size v
    exact ⟨n,by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using hn⟩
  have init : ∃n,P n := by
    have v : Integral L (((1:ℝ):ℂ) • B) := by simpa using a
    obtain ⟨n,hn⟩ := eq 1 zero_lt_one v
    exact ⟨n,1,zero_lt_one,v,hn⟩
  obtain ⟨t,ht,p,v⟩ := Nat.find_spec init
  refine ⟨t,ht,p,Or.inr fun s hs q => ?_⟩
  have m : Integral L (((s*t:ℝ):ℂ) • B) := by simpa only [Complex.ofReal_mul,mul_smul] using q
  obtain ⟨n,hn⟩ := eq _ (mul_pos hs ht) m
  have e : (Nat.find init:ℝ)≤(n:ℝ) := by exact_mod_cast Nat.find_min' init (show P n from ⟨_,mul_pos hs ht,m,hn⟩)
  rw [←v,←hn,mul_assoc] at e
  exact (le_of_mul_le_mul_right (by simpa only [one_mul] using e) (mul_pos ht (norm_pos_iff.mpr u)))

end SharpPeriods.DeligneMinimal


end

/-! ## A transported primitive integral form is determined up to sign -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMinimal
open Hodge Hodge.Decomposition RationalHodge DeligneLayers
variable {V:Type} [AddCommGroup V] [Module ℂ V] (L:Set V) (B:LinearMap.BilinForm ℂ V)

theorem real_of_integral {a:ℂ} (h:a∈ZC) : ∃u:ℝ,(u:ℂ)=a := by
  obtain ⟨z,r⟩ := h
  change (z:ℂ)=a at r
  exact ⟨z,by simpa using r⟩

theorem real (h:Full L) (a:Integral L B) (b:B≠0) {t:ℂ} (q:Integral L (t • B)) :
    (‖t‖:ℂ)=t ∨ (‖t‖:ℂ)= -t := by
  obtain ⟨x,hx,y,hy,v⟩ := detects L B h b
  obtain ⟨u,hu⟩ := real_of_integral (a x hx y hy)
  obtain ⟨s,hs⟩ := real_of_integral (q x hx y hy)
  change (s:ℂ)=t*B x y at hs
  have w : ((s/u:ℝ):ℂ)=t := by rw [Complex.ofReal_div,hu,hs,mul_div_cancel_right₀ _ v]
  rw [←w,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total 0 (s/u) with c|c
  · exact Or.inl (by rw [abs_of_nonneg c])
  exact Or.inr (by rw [abs_of_nonpos c,Complex.ofReal_neg])

theorem bound (h:Full L) (a:Integral L B) (b:B≠0) (m:Minimal L B)
    {t:ℂ} (v:t≠0) (q:Integral L (t • B)) : 1≤‖t‖ := by
  apply m.resolve_left b _ (norm_pos_iff.mpr v)
  rcases real L B h a b q with c|c
  · rwa [c]
  rw [c]
  intro x hx y hy
  change (-t)*B x y∈ZC
  rw [neg_mul]
  exact ZC.neg_mem (q x hx y hy)

variable {W:Type} [AddCommGroup W] [Module ℂ W] (K:Set W) (A:LinearMap.BilinForm ℂ W) (f:V≃ₗ[ℂ]W)
def Proportional := ∃t:ℂ,t≠0 ∧ ∀x y,A (f x) (f y)=t*B x y

theorem criterion (e:Agrees f L K) (h:Full L) (u:Full K)
    (a:Integral L B) (b:Integral K A) (s:Minimal L B) (r:Minimal K A)
    (c:Proportional B A f) :
    (∀x y,A (f x) (f y)=B x y) ∨ (∀x y,A (f x) (f y)= - B x y) := by
  obtain ⟨t,ht,q⟩ := c
  by_cases z:B=0
  · left
    intro x y
    rw [q,z,LinearMap.zero_apply,LinearMap.zero_apply,mul_zero]
  have v:A≠0 := by
    obtain ⟨x,_,y,_,p⟩ := detects L B h z
    intro w
    apply mul_ne_zero ht p
    rw [←q,w,LinearMap.zero_apply,LinearMap.zero_apply]
  have m : Integral L (t • B) := by
    intro x hx y hy
    change t*B x y∈ZC
    rw [←q]
    exact b _ ((e x).mpr hx) _ ((e y).mpr hy)
  have n : Integral K (t⁻¹ • A) := by
    intro x hx y hy
    obtain ⟨x,rfl⟩ := f.surjective x
    obtain ⟨y,rfl⟩ := f.surjective y
    change t⁻¹*A (f x) (f y)∈ZC
    rw [q,inv_mul_cancel_left₀ ht]
    exact a _ ((e x).mp hx) _ ((e y).mp hy)
  have p := bound L B h a z s ht m
  have w := bound K A u b v r (inv_ne_zero ht) n
  rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr ht)] at w
  have t' := real L B h a z m
  rw [le_antisymm w p,Complex.ofReal_one] at t'
  rcases t' with g|g
  · left
    intro x y
    rw [q,←g,one_mul]
  right
  intro x y
  rw [q,show t = -1 from neg_eq_iff_eq_neg.mp g.symm,neg_one_mul]

end SharpPeriods.DeligneMinimal


end

/-! ## Primitive polarizations with the original two filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMinimal
open Hodge Hodge.Decomposition RationalHodge DeligneLayers
variable {V:Type} [AddCommGroup V] [Module ℂ V] (L:Set V) (B:LinearMap.BilinForm ℂ V)

open scoped ComplexOrder
variable {n:ℕ} (C:HodgeStructure V n) (a:ℝ) (ha:0<a)

def scale : HodgeStructure V n where
  conjugate := C.conjugate
  invol := C.invol
  B := (a:ℂ) • C.B
  real x y := by
    change star ((a:ℂ)*C.B x y)=(a:ℂ)*C.B (C.conjugate x) (C.conjugate y)
    rw [star_mul,show star (a:ℂ)=(a:ℂ) from Complex.conj_ofReal a,C.real,mul_comm]
  symmetric x y := by
    change (a:ℂ)*C.B x y=_*((a:ℂ)*C.B y x)
    rw [C.symmetric,mul_left_comm]
  H := C.H
  spans := C.spans
  conjugation := C.conjugation
  pairs i j e x hx y hy := by
    change (a:ℂ)*C.B x y=0
    rw [C.pairs i j e x hx y hy,mul_zero]
  positive i x hx h := by
    change 0<_*((a:ℂ)*C.B x (C.conjugate x))
    rw [mul_left_comm]
    exact mul_pos (Complex.pos_iff.mpr ⟨ha,rfl⟩) (C.positive i x hx h)

variable {L} {U T:Submodule ℂ V} {F:ℤ→Submodule ℂ V} (D:Layer L U T F n)
theorem normalize : ∃(E:Layer L U T F n) (t:ℝ),0<t ∧ E.H.B=(t:ℂ) • D.H.B ∧ Minimal (graded U T L) E.H.B := by
  obtain ⟨t,ht,e,a⟩ := minimal _ _ D.full D.integral
  let E : Layer L U T F n := ⟨D.full,scale D.H t ht,D.real,e,D.steps⟩
  exact ⟨E,t,ht,rfl,a⟩
structure Claims : Prop where
  normalize : ∀ {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} {U T:Submodule ℂ V}
    {F:ℤ→Submodule ℂ V} {n:ℕ} (D:Layer L U T F n),
    ∃(E:Layer L U T F n) (t:ℝ),0<t ∧ E.H.B=(t:ℂ) • D.H.B ∧ Minimal (graded U T L) E.H.B
  agrees : ∀ {V:Type} [AddCommGroup V] [Module ℂ V] (L:Set V) (B:LinearMap.BilinForm ℂ V)
    {W:Type} [AddCommGroup W] [Module ℂ W] (K:Set W) (A:LinearMap.BilinForm ℂ W) (f:V≃ₗ[ℂ]W),
    Agrees f L K → Full L → Full K → Integral L B → Integral K A → Minimal L B → Minimal K A →
    Proportional B A f → (∀x y,A (f x) (f y)=B x y) ∨ (∀x y,A (f x) (f y)= - B x y)
theorem verified : Claims := ⟨fun D => normalize D,@criterion⟩

end SharpPeriods.DeligneMinimal
