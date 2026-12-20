module

public import PeriodAlgebraicBundleAction.Universal
public import PeriodLocalization.Etale
public import PeriodSmoothBase.Smooth

@[expose] public section

/-! # An étale algebra map detects all differential operators on its target -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

variable {B : Type} [CommRing B] [Algebra ℂ B] (f : K →ₐ[ℂ] B)
namespace Restriction

def Detects := ∀ d : Vec B,(∀a,d (f a)=0) → d=0
theorem etale (hf : f.toRingHom.Etale) : Detects f := by
  let _ := f.toRingHom.toAlgebra
  have : Algebra.Etale K B := RingHom.etale_algebraMap.mp hf
  have : IsScalarTower ℂ K B := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  intro d hd
  have e : d.liftKaehlerDifferential = 0 := by
    refine LinearMap.ext_on (Localization.span_d ℂ K B) ?_
    rintro _ ⟨a,rfl⟩
    rw [comp_apply,Derivation.liftKaehlerDifferential_comp_D]
    exact hd a
  exact Derivation.ext fun a => (d.liftKaehlerDifferential_comp_D a).symm.trans (DFunLike.congr_fun e _)

variable {f} (hf : Detects f) {n : ℕ} (P : Op B)
include hf in
theorem constant (h : Order (n+1) P) (e : ∀a,bracket P (f a) = 0) : Order 1 P := by
  induction n generalizing P with
  | zero => exact h
  | succ n ih =>
    have h' : Order 2 P := fun b => ih _ (h b) (fun a => by rw [Symbol.swap,e,bracket_zero])
    have hd : Symbol.field P h' = 0 := hf _ fun a => by
      have he := DFunLike.congr_fun ((Symbol.one P (f a) h').symm.trans (e a)) 1
      change Symbol.field P h' (f a)*1 = 0 at he
      rwa [mul_one] at he
    intro b
    change bracket P b=0
    rw [Symbol.one P b h',hd]
    ext x;exact zero_mul _
include hf in
theorem vanish (h : Order n P) (e : ∀a,P (f a)=0) : P=0 := by
  induction n generalizing P with
  | zero => exact h
  | succ n ih =>
    have hb (a) : bracket P (f a) = 0 := ih _ (h _) (fun b => by rw [acts,← map_mul,e,e,mul_zero,sub_zero])
    have hx := constant hf P h hb
    rw [Symbol.constant _ hx,show P 1=0 from (map_one f) ▸ e 1]
    ext x;exact zero_mul _
def Agrees (f : K →ₐ[ℂ] B) (p : ring K) (q : ring B) := ∀ a,q.val (f a)=f (p.val a)
include hf in
theorem unique {p : ring K} {q r : ring B} (hq : Agrees f p q) (hr : Agrees f p r) : q=r := by
  obtain ⟨n,h⟩ := (q-r).prop
  apply sub_eq_zero.mp;apply Subtype.ext
  exact vanish hf _ h (fun a => sub_eq_zero.mpr ((hq a).trans (hr a).symm))
end Restriction

end SharpPeriods.AlgebraicBundleAction


end

/-! ## Intertwining under an étale change of rings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

variable {B : Type} [CommRing B] [Algebra ℂ B] (f : K →ₐ[ℂ] B)
namespace Restriction

def Extends := ∀ d : Vec K,∃ e : Vec B,FormalConnection.Related f d e
theorem prolong (hf : f.toRingHom.Etale) : Extends f := by
  let _ := f.toRingHom.toAlgebra
  have : Algebra.Etale K B := RingHom.etale_algebraMap.mp hf
  have : IsScalarTower ℂ K B := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  exact fun d => ⟨Variation.Localization.prolong K B d,Variation.Localization.related K B d⟩

variable {Y W : Type} [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module B W]
    (P : Left K Y) (Q : Left B W) (t : Y →+ W)
def Acts (p q) := ∀v,t (P.act p v)=Q.act q (t v)
def Linear := ∀ (a : K) (v : Y),t (a • v) = f a • t v
def Horizontal := ∀ d e,FormalConnection.Related f d e → ∀ v,
    t ((flat P).apply d v) = (flat Q).apply e (t v)
variable (hs : Linear f t) (hd : Horizontal f P Q t)
include hs hd in
theorem lifts [Algebra.Smooth ℂ K] (hf : Extends f) :
    ∀ p,∃ q,Agrees f p q ∧ Acts P Q t p q := by
  apply induction
  · intro a;refine ⟨mult (f a),fun v => (map_mul f a v).symm,fun x => ?_⟩
    rw [P.scalar,Q.scalar,hs]
  · intro d;obtain ⟨e,he⟩ := hf d
    exact ⟨field e,he,hd _ _ he⟩
  · rintro p p' ⟨q,h₁,h₂⟩ ⟨q',h₃,h₄⟩
    refine ⟨q+q',fun a => ?_,fun v => ?_⟩
    · change q.val _ + q'.val _ = f (_ + _)
      rw [map_add,h₁,h₃]
    rw [map_add,map_add]
    change t (_ + _) = _ + _
    rw [map_add];exact congrArg₂ (·+·) (h₂ v) (h₄ v)
  · rintro p p' ⟨q,h₁,h₂⟩ ⟨q',h₃,h₄⟩
    refine ⟨q*q',fun a => ?_,fun v => ?_⟩
    · change q.val (q'.val _) = f (p.val (p'.val _));rw [h₃,h₁]
    rw [map_mul,map_mul]
    change t (P.act p (P.act p' v)) = Q.act q (Q.act q' (t v))
    rw [h₂,h₄]
include hs hd in
theorem natural [Algebra.Smooth ℂ K] (he : Detects f) (hf : Extends f)
    (p : ring K) (q : ring B) (h : Agrees f p q) : Acts P Q t p q := by
  obtain ⟨q',hq,hv⟩ := lifts f P Q t hs hd hf p
  rwa [unique he hq h] at hv
include hs in
theorem all_iff [Algebra.Smooth ℂ K] (hf : f.toRingHom.Etale) :
    (∀ p q,Agrees f p q → Acts P Q t p q) ↔ Horizontal f P Q t :=
  ⟨fun h d e hv => h (field d) (field e) hv,fun h => natural f P Q t hs h (etale f hf) (prolong f hf)⟩
end Restriction

end SharpPeriods.AlgebraicBundleAction
