module

public import PeriodBoundaryLattice.Meromorphic
public import PeriodBoundaryLattice.Theorem

@[expose] public section

/-!
# The gauge equation after arbitrary holomorphic substitution
-/

namespace SharpPeriods.BoundaryPull

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Admissible holomorphic substitutions of the disc parameter
-/

section d5map

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}

structure Change where
  p : ℂ→ℂ
  hol : AnalyticAt ℂ p 0
  zero : p 0=0
  puncture : ∀ᶠz in 𝓝[≠] (0:ℂ),p z≠0

def power (n : ℕ) (hn : 0<n) : Change :=
  ⟨fun z=>z^n,analyticAt_id.pow _,zero_pow hn.ne',Filter.mem_of_superset self_mem_nhdsWithin fun _ h=>pow_ne_zero _ h⟩

namespace Change
variable (p : Change)
theorem small : Tendsto p.p (𝓝 0) (𝓝 0) := by simpa only [p.zero] using p.hol.continuousAt.tendsto
theorem tendsto : Tendsto p.p (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨p.small.mono_left nhdsWithin_le_nhds,p.puncture⟩
def after (q : Change) : Change :=
  ⟨p.p ∘ q.p,(q.zero.symm ▸ p.hol).comp q.hol,by rw [Function.comp_apply,q.zero,p.zero],q.tendsto.eventually p.puncture⟩
def value (x : K) := (represent ((p.zero.symm ▸ (fn_rep x).meromorphic).comp_analyticAt p.hol)).choose

theorem value_rep {x : K} {f : ℂ→ℂ} (h : Rep x f) : Rep (p.value x) (f ∘ p.p) :=
  (represent ((p.zero.symm ▸ (fn_rep x).meromorphic).comp_analyticAt p.hol)).choose_spec.congr
    (p.tendsto.eventually ((fn_rep x).eq h rfl))

def field : K →ₐ[ℂ] K where
  toFun := p.value
  map_zero' := (p.value_rep Rep.zero).unique Rep.zero
  map_one' := (p.value_rep Rep.one).unique Rep.one
  map_add' x y := (p.value_rep ((fn_rep x).add (fn_rep y))).unique ((p.value_rep (fn_rep x)).add (p.value_rep (fn_rep y)))
  map_mul' x y := (p.value_rep ((fn_rep x).mul (fn_rep y))).unique ((p.value_rep (fn_rep x)).mul (p.value_rep (fn_rep y)))
  commutes' a := by rw [DiscGerm.scalar];exact (p.value_rep (Rep.const a)).unique (Rep.const a)

theorem rep {x : K} {f : ℂ→ℂ} (h : Rep x f) : Rep (p.field x) (fun z=>f (p.p z)) := p.value_rep h

theorem analytic {f : ℂ→ℂ} (h : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun z=>f (p.p z)) 0 :=
  (p.zero.symm ▸ h).comp p.hol

def holValue (x : O) := ofAnalytic (p.analytic (eval_analytic x))
theorem embeds (x : O) : inc (p.holValue x) = p.field (inc x) :=
  (Rep.analytic _).unique (p.rep (Rep.regular x))

def ring : O →+* O where
  toFun := p.holValue
  map_zero' := IsFractionRing.injective O K (by rw [embeds,map_zero,map_zero])
  map_one' := IsFractionRing.injective O K (by rw [embeds,map_one,map_one])
  map_add' x y := IsFractionRing.injective O K (by rw [embeds,map_add,map_add,map_add,embeds,embeds])
  map_mul' x y := IsFractionRing.injective O K (by rw [embeds,map_mul,map_mul,map_mul,embeds,embeds])

theorem square (x : O) : inc (p.ring x) = p.field (inc x) := p.embeds x
theorem origin (x : O) : place.residue (p.ring x)=place.residue x := by
  change eval x (p.p 0) = _
  rw [p.zero,eval_origin]
  rfl

theorem field_after (q : Change) : (p.after q).field = q.field.comp p.field :=
  AlgHom.ext fun x=>((p.after q).rep (fn_rep x)).unique (q.rep (p.rep (fn_rep x)))

theorem field_eq {q : Change} (h : p.p=ᶠ[𝓝[≠] 0] q.p) : p.field=q.field := by
  refine AlgHom.ext fun x=>((p.rep (fn_rep x)).congr ?_).unique (q.rep (fn_rep x))
  exact h.mono fun _ he=>congrArg (fn x) he

abbrev space := BoundaryFlag.extend (r:=r) p.field.toRingHom

theorem limit (L : Submodule K (Row K r)) : place.limit L = place.limit (p.space L) :=
  BoundaryFlag.limit_base place place p.ring p.field.toRingHom p.origin p.square L

theorem invariant (F : ℤ→Submodule K (Row K r)) (W : Fin (l+1)→Submodule K (Row K r))
    (hf : Antitone F) (hw : Monotone W) (f : ∃k,F k=⊤) (w : W (Fin.last l)=⊤) :
    BoundaryFlag.C1 O F W ↔ BoundaryFlag.C1 O (p.space ∘ F) (p.space ∘ W) :=
  BoundaryFlag.invariant place place p.ring p.field.toRingHom p.origin p.square F W hf hw f w
end Change

end d5map

/-!
## The transformed logarithmic derivative and the residue multiplier
-/

section d5rate

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}

abbrev t := inc X
theorem nz : t≠0 := IsFractionRing.to_map_eq_zero_iff.not.mpr prime.ne_zero
theorem euler_pow (m : ℕ) : euler.op (t^m) = (m:K)*t^m := by
  induction m with
  | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul,map_one] using euler_const 1
  | succ m ih => rw [pow_succ,euler.product,ih,euler_X,Nat.cast_add,Nat.cast_one];ring

namespace Change
variable (p : Change)
def speed := euler.op (p.field t) / p.field t

theorem parameter : Rep (p.field t) p.p := p.rep Rep.parameter
theorem nonzero : p.field t ≠ 0 := (map_ne_zero p.field).mpr nz
theorem speed_rep : Rep p.speed (fun z=>z*deriv p.p z/p.p z) := p.parameter.logarithmic.div p.parameter p.nonzero

theorem chain (a : K) : euler.op (p.field a) = p.speed * p.field (euler.op a) := by
  have h := fn_rep a
  apply ((p.rep h).logarithmic).unique
  apply (p.speed_rep.mul (p.rep h.logarithmic)).congr
  filter_upwards [p.tendsto.eventually h.meromorphic.eventually_analyticAt,
    p.hol.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,p.puncture] with z hz hp hn
  have he := (hz.differentiableAt.hasDerivAt.comp z hp.differentiableAt.hasDerivAt).deriv
  change deriv (fun z=>fn a (p.p z)) z = _ at he
  change (z*deriv p.p z/p.p z)*(p.p z*deriv (fn a) (p.p z)) = z*_
  rw [he]
  field_simp

theorem monomial : ∃ (m : ℕ) (u : Oˣ),0<m ∧ p.ring X=u * X^m := by
  have hn : p.ring X≠0 := fun h=>p.nonzero (by rw [←p.square X,h,map_zero])
  obtain ⟨m,u,he⟩ := factor hn
  refine ⟨m,u,?_,he⟩
  cases m with
  | succ m => exact Nat.succ_pos _
  | zero =>
    rw [pow_zero,mul_one] at he
    have hh := p.origin X
    rw [he] at hh
    exact ((u.isUnit.map place.residue).ne_zero hh).elim

theorem integral {m : ℕ} {u : Oˣ} (h : p.ring X=u * X^m) :
    ∃ v : O,inc v=p.speed ∧ place.residue v=m := by
  have he : p.field t=inc (u:O)*t^m := by rw [←p.square X,h,map_mul,map_pow]
  refine ⟨(m:O)+X*(derivative 0).op u*(↑u⁻¹:O),?_,?_⟩
  · apply (eq_div_iff p.nonzero).mpr
    rw [he,euler.product,euler_pow]
    have hh : euler.op (inc (u:O))=inc (X*(derivative 0).op u) := by rw [map_mul,←differential_inc];rfl
    rw [hh,map_add,map_natCast,map_mul inc (_*_),add_mul,mul_assoc,←mul_assoc (inc (↑u⁻¹:O)),
      ←map_mul,Units.inv_mul,map_one,one_mul]
    ring
  rw [map_add,map_natCast,map_mul,map_mul,show place.residue X=0 from rfl,zero_mul,zero_mul,add_zero]

theorem speed_after (q : Change) : (p.after q).speed = q.speed*q.field p.speed := by
  simp only [speed,field_after,AlgHom.comp_apply,map_div₀]
  rw [q.chain,mul_div_assoc];rfl
end Change

theorem power_parameter (n : ℕ) (hn : 0<n) : (power n hn).field t = t^n :=
  (power n hn).parameter.unique (Rep.parameter.pow n)
theorem power_speed (n : ℕ) (hn : 0<n) : (power n hn).speed = n := by
  rw [Change.speed,power_parameter,euler_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ nz)]

end d5rate

/-!
## The gauge equation after arbitrary holomorphic substitution
-/

section d5pull

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
namespace Change
variable (p : Change)
def apply (A : Sq K r) := p.speed • A.map p.field

theorem compose (q : Change) (A : Sq K r) : (p.after q).apply A = q.apply (p.apply A) := by
  ext i j
  simp only [apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,field_after,AlgHom.comp_apply,speed_after,map_mul,mul_assoc]

theorem map_unit {U : Sq K r} (h : IsUnit U) : IsUnit (U.map p.field) := h.map p.field.toRingHom.mapMatrix
theorem horizontal {A : Sq K r} {C : Sq K l} {U : Rect K r l} (h : Horizontal A C U) :
    Horizontal (p.apply A) (p.apply C) (U.map p.field) := by
  have he : (U.map p.field).map euler.op = p.speed • (U.map euler.op).map p.field :=
    Matrix.ext fun i j=>p.chain _
  rw [Horizontal,he,apply,apply,Matrix.mul_smul,Matrix.smul_mul,←smul_add,←Matrix.map_mul,←Matrix.map_mul,
    ←Matrix.map_add _ (map_add _),h]

theorem regular_apply (C : Sq O r) {v : O} (hv : inc v=p.speed) :
    p.apply (C.map inc) = (v • C.map p.ring).map inc := by
  ext i j
  simp only [apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,map_mul,hv,p.square]
theorem central (C : Sq O r) (v : O) :
    (v • C.map p.ring).map place.residue = place.residue v • C.map place.residue := by
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,map_mul,p.origin]

theorem normalized {m : ℕ} {u : Oˣ} (hm : p.ring X=u*X^m) {A : Sq K r} {C : Sq O r} {U : Sq K r}
    (hu : IsUnit U) (hh : Horizontal A (C.map inc) U) {S : Set ℚ}
    (hs : Labels S ((m:ℂ) • C.map place.residue)) : Normal (connection (p.apply A)) S (domain (U.map p.field)) := by
  obtain ⟨v,hv,he⟩ := p.integral hm
  have hg := p.horizontal hh
  rw [p.regular_apply C hv] at hg
  apply domain_normal (p.map_unit hu) hg
  change Labels S ((v • C.map p.ring).map place.residue)
  rwa [p.central,he]

theorem nilpotent {A : Sq K r} {C : Sq O r} {U : Sq K r} (hu : IsUnit U)
    (hh : Horizontal A (C.map inc) U) (hn : IsNilpotent (C.map place.residue)) :
    Normal (connection (p.apply A)) {0} (domain (U.map p.field)) := by
  obtain ⟨m,u,_,he⟩ := p.monomial
  obtain ⟨k,hk⟩ := hn
  exact p.normalized he hu hh (nil_labels ⟨k,by rw [smul_pow,hk,smul_zero]⟩)

theorem pulls {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (u : Fin n→R) (Y : Fin n→Sq R r) (f : R →ₐ[ℂ] K) :
    BoundaryLattice.pull u Y (p.field.comp f) = p.apply (BoundaryLattice.pull u Y f) := by
  ext i j
  simp only [apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,BoundaryLattice.pull,AlgHom.comp_apply,map_sum,map_mul,Finset.mul_sum,p.chain,mul_assoc]
end Change

variable {A : ℂ→Sq ℂ r} {B : Sq K r} {n : ℕ} (hn : 0<n)
theorem matches_power (h : Matches B A) : Matches ((power n hn).apply B) (BoundaryDisc.pull n A) := by
  intro i j
  rw [Change.apply,power_speed,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
  have he : (n:K)=inc (constant (n:ℂ)) := by rw [map_natCast,map_natCast]
  rw [he]
  exact (Rep.const _).mul ((power n hn).rep (h i j))

variable {c : ℝ} {F : Disc.LogSolution A c} (Q : Chart F {0})
theorem chart_pull (W : Chart (BoundaryDisc.ramify F hn) {0}) :
    W.B = (n:ℂ) • Q.B ∧ W.U=Q.U.map (power n hn).field := by
  have he := W.canonical.1.same (Q.canonical.ramify hn).1
  refine ⟨he,Matrix.ext fun i j=>(W.rep i j).unique ?_⟩
  apply ((power n hn).rep (Q.rep i j)).congr
  filter_upwards [BoundaryDisc.near (c:=c/n)] with z hz
  rw [he,BoundaryDisc.ramified_frame F _ hn Q.deck hz]
  rfl

end d5pull

end
end SharpPeriods.BoundaryPull
