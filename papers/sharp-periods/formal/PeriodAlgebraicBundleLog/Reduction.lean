module

public import PeriodAlgebraicBundleCurve

@[expose] public section

/-! # Affine localization at a regular coordinate -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLog

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleForms
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (X : Sheet K R (Option I)) (Y : Sheet K S (Option I)) (a : K)
abbrev whole := X.complex.cone
abbrev fiber := Forms.total (X.fiber a).frame

structure Puncture extends Arrow X Y where
  loc : Proper.Localized f.toRingHom (X.param a)

def openAt [Fintype I] : Puncture X (X.away (X.param a)) a :=
  ⟨Arrow.away X _,AlgebraicBundleResidue.Coordinates.away _ _ _⟩

namespace Puncture
variable {X Y a} (P : Puncture X Y a)
abbrev r := Clear.lift P.f I
abbrev u := P.f (X.param a)
def inv : S := ↑(P.loc.unit.unit⁻¹)
theorem uinv : P.u * P.inv = 1 := P.loc.unit.mul_val_inv
theorem invu : P.inv * P.u = 1 := (mul_comm _ _).trans P.uinv
theorem du (i : I) : (Y.frame.frame (some i)).op P.u = 0 := by rw [u,P.d,X.vertical,map_zero]
theorem fu : (Y.frame.frame none).op P.u = 1 := by rw [u,P.d,X.horizontal,map_one]

theorem vertical (x : Alt.Space I R) : Forms.d Y.frame (P.r x) = P.r (Forms.d X.frame x) := P.toArrow.vertical.chain x
theorem flow (x : Alt.Space I R) : Forms.flow Y.frame (P.r x) = P.r (Forms.flow X.frame x) :=
  Subtype.ext <| funext fun _ => P.d none _

def map : Map (whole X) (whole Y) where
  f := P.r.prodMap P.r
  chain w := by
    refine Prod.ext (P.vertical _) ?_
    let b : Alt.Space I R := w.1
    let c : Alt.Space I R := w.2
    change Forms.flow Y.frame (P.r b) - Forms.d Y.frame (P.r c) = P.r (Forms.flow X.frame b - Forms.d X.frame c)
    rw [map_sub,P.flow,P.vertical]

theorem commutes : Map.Commutes P.toArrow.total P.map (Forms.split X.frame) (Forms.split Y.frame) := fun _ => rfl

def pole (n : ℕ) : Alt.Space I R →ₗ[K] Alt.Space I S :=
  (AlgebraicBundleGrowth.Polynomials.mult K (P.inv^n)).comp P.r
theorem pole_eq (n) (v) : P.pole n v = P.inv^n • P.r v := rfl
theorem smooth (v) : P.pole 0 v = P.r v := by rw [pole_eq,pow_zero,one_smul]
theorem lower (m n) (v) : P.pole (m+n) (X.param a ^ n • v) = P.pole m v := by
  rw [pole_eq,pole_eq,Clear.smul,map_pow,← mul_smul,pow_add,mul_assoc,← mul_pow,P.invu,one_pow,mul_one]
theorem step (n) (v) : P.pole (n+1) (X.param a • v) = P.pole n v := by simpa using P.lower n 1 v
theorem regular (n) (v) : P.pole n (X.param a ^ n • v) = P.r v := by
  simpa only [zero_add,smooth] using P.lower 0 n v

variable [CharZero K]
theorem faithful : Injective P.f := by
  intro x y h
  obtain ⟨n,hn⟩ := P.loc.kill (x-y) (by change P.f (x-y) = 0; rw [map_sub,h,sub_self])
  apply sub_eq_zero.mp
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hn
    exact ih (X.param_regular a _ hn)

theorem injective : Injective P.r := Forms.faithful (f := P.f.toLinearMap) P.faithful
theorem mono : Injective P.map.f := fun _ _ e =>
  Prod.ext (P.injective (congrArg Prod.fst e)) (P.injective (congrArg Prod.snd e))
theorem pole_injective (n) : Injective (P.pole n) := by
  intro x y h
  exact P.injective (((IsUnit.of_mul_eq_one _ P.invu).pow n).smul_left_cancel.mp h)

variable [Finite I]
theorem lift (w : Alt.Space I S) : ∃ n v, P.pole n v = w := by
  obtain ⟨n,v,hv⟩ := (Clear.ready P.loc I).1 w
  exact ⟨n,v,by rw [pole_eq,hv,← mul_smul,← mul_pow,P.invu,one_pow,one_smul]⟩

theorem cover (w : (whole Y).E) : ∃ n b c, w = (P.pole n b,P.pole n c) := by
  obtain ⟨m,x,hx⟩ := P.lift w.1
  obtain ⟨n,y,hy⟩ := P.lift w.2
  refine ⟨m+n,X.param a^n • x,X.param a^m • y,?_⟩
  rw [lower,hx,add_comm m,lower,hy]; rfl
end Puncture

end SharpPeriods.AlgebraicBundleLog


end

/-! ## Differentiating polar coefficients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLog

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleForms
namespace Puncture
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {X : Sheet K R (Option I)} {Y : Sheet K S (Option I)} {a : K} (P : Puncture X Y a)
theorem inversion (i) : (Y.frame.frame i).op P.inv = -(Y.frame.frame i).op P.u * P.inv^2 := by
  have h := congrArg (Y.frame.frame i).op P.uinv
  rw [(Y.frame.frame _).product,(Y.frame.frame _).one] at h
  linear_combination P.inv * h - (Y.frame.frame i).op P.inv * P.uinv

theorem pole_succ (n) (v) : P.pole (n+1) v = P.inv • P.pole n v := by
  rw [pole_eq,pole_eq,pow_succ',mul_smul]

theorem d_pole (n : ℕ) (v) : Forms.d Y.frame (P.pole n v) = P.pole n (Forms.d X.frame v) := by
  induction n with
  | zero => rw [smooth,smooth,vertical]
  | succ n ih => rw [pole_succ,pole_succ,Forms.constant _ _ (by simp [P.inversion,P.du]),ih]

theorem flow_pole (n : ℕ) (v : Alt.Space I R) :
    Forms.flow Y.frame (P.pole n v) = P.pole n (Forms.flow X.frame v) - (n:K) • P.pole (n+1) v := by
  induction n with
  | zero => rw [smooth,smooth,flow,Nat.cast_zero,zero_smul,sub_zero]
  | succ n ih =>
    rw [pole_succ,Forms.derivative,inversion,fu,neg_one_mul,ih,smul_sub,smul_comm P.inv (n:K),
      ← pole_succ,← pole_succ,neg_smul (P.inv^2) (P.pole n v),pow_two,mul_smul,← pole_succ,← pole_succ,Nat.cast_succ,add_smul,one_smul]
    abel

def polar (n : ℕ) (v w : Alt.Space I R) : (whole Y).E := (P.pole n v,P.pole n w)
def log : Alt.Space I R →ₗ[K] (whole Y).E := (LinearMap.inr K _ _).comp (P.pole 1)

theorem equation (n : ℕ) (v w) : (whole Y).d (P.polar n v w) =
    (P.pole n (Forms.d X.frame v),P.pole n (Forms.flow X.frame v - Forms.d X.frame w) - (n:K) • P.pole (n+1) v) := by
  refine Prod.ext (P.d_pole _ _) ?_
  change Forms.flow Y.frame (P.pole n v)-Forms.d Y.frame (P.pole n w) = _
  rw [flow_pole,d_pole,map_sub]
  exact sub_right_comm _ _ _

theorem log_eq (c) : P.log c = (0,P.pole 1 c) := rfl
theorem d_log (c) : (whole Y).d (P.log c) = - P.log (Forms.d X.frame c) := by
  change (Forms.d Y.frame 0,Forms.flow Y.frame 0-Forms.d Y.frame (P.pole 1 c)) = (-0,-P.pole 1 (Forms.d X.frame c))
  rw [map_zero,map_zero,zero_sub,d_pole,neg_zero]

theorem cancel_log (v) : P.log (X.param a • v) = P.map.f (0,v) := by
  change (0,P.pole 1 (X.param a • v)) = (P.r 0,P.r v)
  rw [P.step 0,smooth,map_zero]
end Puncture

end SharpPeriods.AlgebraicBundleLog


end

/-! ## Algebraic pole reduction and logarithmic normal forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLog

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleForms
namespace Puncture
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {X : Sheet K R (Option I)} {Y : Sheet K S (Option I)} {a : K} (P : Puncture X Y a)
variable [CharZero K]
def Mild (w : (whole Y).E) := ∃ v, w.2 = P.pole 1 v

theorem leading (n : ℕ) (b c) (h : P.Mild ((whole Y).d (P.polar (n+1) b c))) :
    ∃ f, b = X.param a • f := by
  obtain ⟨g,hg⟩ := h
  rw [equation] at hg
  let t : K := ↑(n+1)
  have ne : t ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let v := Forms.flow X.frame b - Forms.d X.frame c
  have h' : P.pole (n+1) v - t • P.pole (n+1+1) b = P.pole 1 g := hg
  have e : P.pole (n+1) (X.param a^n • g) = P.pole 1 g := by rw [add_comm n,P.lower]
  have he : t • b = X.param a • (v - X.param a^n • g) := by
    apply P.pole_injective (n+1+1)
    rw [map_smul,P.step,map_sub,e,← h',sub_sub_cancel]
  exact ⟨t⁻¹ • (v - X.param a^n • g),by rw [smul_comm,← he,inv_smul_smul₀ ne]⟩

theorem descent (n : ℕ) (hn : n ≠ 0) (b c) (h : P.Mild ((whole Y).d (P.polar (n+1) b c))) :
    ∃ f g v, P.polar (n+1) b c = P.polar n f g + (whole Y).d v := by
  obtain ⟨b',rfl⟩ := P.leading n b c h
  let z := -((n:K)⁻¹ • c)
  have he : (n:K) • z = -c := by unfold z; rw [smul_neg,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]
  refine ⟨b'-Forms.d X.frame z,-Forms.flow X.frame z,P.polar n z 0,?_⟩
  rw [equation]
  refine Prod.ext ?_ ?_
  · change P.pole (n+1) (X.param a • b') = P.pole n (b'-Forms.d X.frame z) + P.pole n (Forms.d X.frame z)
    rw [step,map_sub,sub_add_cancel]
  change P.pole (n+1) c = P.pole n (-Forms.flow X.frame z) +
    (P.pole n (Forms.flow X.frame z - Forms.d X.frame 0) - (n:K) • P.pole (n+1) z)
  rw [map_zero,sub_zero,← map_smul,he,map_neg (P.pole n),map_neg (P.pole (n+1))]
  abel

theorem reduce (n : ℕ) (b c) (h : P.Mild ((whole Y).d (P.polar n b c))) :
    ∃ w t v, P.polar n b c = P.map.f w + P.log t + (whole Y).d v := by
  induction n generalizing b c with
  | zero =>
    refine ⟨(b,c),0,0,?_⟩
    rw [map_zero,map_zero,add_zero,add_zero]
    exact Prod.ext (P.smooth b) (P.smooth c)
  | succ n ih =>
    by_cases e : n=0
    · subst n
      obtain ⟨b',rfl⟩ := P.leading 0 b c h
      refine ⟨(b',0),c,0,?_⟩
      rw [map_zero,add_zero]
      change (P.pole (0+1) (X.param a • b'),P.pole 1 c) = (P.r b' + 0,P.r 0 + P.pole 1 c)
      rw [step,smooth,map_zero,zero_add,add_zero]
    obtain ⟨f,g,u,he⟩ := P.descent n e b c h
    rw [he,map_add,(whole Y).square,add_zero] at h
    obtain ⟨w,t,v,hv⟩ := ih f g h
    exact ⟨w,t,v+u,by rw [he,hv,add_assoc,map_add]⟩

theorem normalize [Finite I] (y : (whole Y).E) (h : P.Mild ((whole Y).d y)) :
    ∃ w t v, y = P.map.f w + P.log t + (whole Y).d v := by
  obtain ⟨n,b,c,rfl⟩ := P.cover y
  exact P.reduce n b c h
end Puncture

end SharpPeriods.AlgebraicBundleLog
