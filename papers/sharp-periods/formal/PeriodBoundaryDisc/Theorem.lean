module

public import PeriodBoundaryDisc.Deck
public import PeriodCurveTest.Equivalence

@[expose] public section

/-!
# The analytic logarithmic frame theorem
-/

namespace SharpPeriods.BoundaryDisc

open Set Function Filter Topology Matrix Exponential

set_option autoImplicit false

noncomputable section

/-!
## Pulling the actual solution and its deck transformation back along a power
-/

section d2ram

open scoped Classical Topology Matrix.Norms.Operator
variable {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (B : Mat r)

theorem deck_nat (n : ℕ) {w : ℂ} (hw : w.re<c) :
    F.Y (w+n*turn) = F.Y w * F.M^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (w+n*turn).re<c := by simpa [turn,Complex.mul_re] using hw
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc,F.deck _ hn,ih,mul_assoc,pow_succ]

def pull (n : ℕ) (D : ℂ → Mat r) (z : ℂ) := (n:ℂ) • D (z^n)
variable {n : ℕ} (hn : 0<n)
include hn
theorem upstairs {w : ℂ} (hw : w.re<c/n) : ((n:ℂ)*w).re<c := by
  simpa [Complex.mul_re,mul_comm] using (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hw

theorem down {z : ℂ} (hz : z∈puncture (c/n)) : z^n∈puncture c := by
  refine ⟨pow_ne_zero _ hz.1,?_⟩
  rw [←Complex.exp_log hz.1,←Complex.exp_nat_mul,Complex.norm_exp,Real.exp_lt_exp]
  exact upstairs hn (real_log hz)

def ramify : Disc.LogSolution (pull n A) (c/n) where
  Y w := F.Y (n*w)
  M := F.M^n
  unit w hw := F.unit _ (upstairs hn hw)
  eqn w hw i j := by
    have h := (F.eqn _ (upstairs hn hw) i j).comp w ((hasDerivAt_id' w).const_mul (n:ℂ))
    simpa only [Function.comp_def,mul_one,pull,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul,
      Complex.exp_nat_mul,mul_comm _ (n:ℂ)] using h
  deck w hw := by rw [mul_add,deck_nat F n (upstairs hn hw)]

theorem tends : Tendsto (fun z : ℂ => z^n) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : ContinuousAt (fun z : ℂ => z^n) 0 := by fun_prop
    simpa [hn.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact pow_ne_zero _ hz

omit hn in
theorem power_scale (a w : ℂ) : power (a • B) w = power B (a*w) := by
  rw [power,power,smul_smul,mul_comm]

omit hn in
theorem power_nat (k : ℕ) (w : ℂ) : power B (k*w) = power B w ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,power_add,ih,pow_succ]

theorem ramified_log (h : Logarithm B F.M) : Logarithm ((n:ℂ) • B) (ramify F hn).M := by
  obtain ⟨⟨k,hk⟩,e⟩ := h
  exact ⟨⟨k,by rw [smul_pow,hk,smul_zero]⟩,by rw [power_scale,power_nat,e];rfl⟩

theorem ramified_frame (e : power B turn = F.M) {z : ℂ} (hz : z∈puncture (c/n)) :
    frame (ramify F hn) ((n:ℂ) • B) z = frame F B (z^n) := by
  change F.Y (n*Complex.log z) * power ((n:ℂ) • B) (-Complex.log z) = _
  rw [power_scale,mul_neg]
  change untwist F B _ = _
  rw [←frame_exp F B e (upstairs hn (real_log hz)),Complex.exp_nat_mul,Complex.exp_log hz.1]

end d2ram

/-!
## A meromorphic change of frame with bounded logarithmic coefficient suffices
-/

section d2ctrl

open scoped Classical Topology Matrix.Norms.Operator
variable {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (B : Mat r)

def Controlled := ∃ a ≤ c, ∃ D T : ℂ → Mat r, ContinuousAt D 0 ∧
  (∀ i j, MeromorphicAt (fun z => T z i j) 0) ∧ ∃ G : Disc.LogSolution D a,
    G.M=F.M ∧ ∀ w, w.re<a → F.Y w=T (Complex.exp w)*G.Y w

variable {F}
theorem Controlled.meromorphic (h : Controlled F) (e : power B turn = F.M) (i j : Fin r) :
    MeromorphicAt (fun z => frame F B z i j) 0 := by
  obtain ⟨a,_,D,T,hD,hT,G,he,hg⟩ := h
  have hm (k) := BoundaryDisc.meromorphic G B (e.trans he.symm) hD k j
  have hh : MeromorphicAt (fun z => (T z*frame G B z) i j) 0 :=
    MeromorphicAt.fun_sum (s:=Finset.univ) fun k _ => (hT i k).mul (hm k)
  apply hh.congr
  filter_upwards [near (c:=a)] with z hz
  simp only [frame,untwist,hg _ (real_log hz),Complex.exp_log hz.1,mul_assoc]

theorem Controlled.ramify (h : Controlled F) {n : ℕ} (hn : 0<n) : Controlled (ramify F hn) := by
  obtain ⟨a,ha,D,T,hD,hT,G,he,hg⟩ := h
  have h0 : (0:ℂ)^n=0 := zero_pow hn.ne'
  refine ⟨a/n,div_le_div_of_nonneg_right ha (by positivity),pull n D,fun z => T (z^n),?_,?_,
    BoundaryDisc.ramify G hn,congrArg (· ^ n) he,?_⟩
  · have hh : ContinuousAt (fun z => D (z^n)) 0 := (h0.symm ▸ hD).comp (f:=fun z:ℂ=>z^n) (x:=0) (continuousAt_id.pow n)
    exact hh.const_smul (n:ℂ)
  · intro i j
    have hh : MeromorphicAt (fun z => T z i j) ((0:ℂ)^n) := h0.symm ▸ hT i j
    exact hh.comp_analyticAt (g:=fun z:ℂ=>z^n) (x:=0) (analyticAt_id.pow n)
  intro w hw
  change F.Y (n*w) = T ((Complex.exp w)^n) * G.Y (n*w)
  rw [hg _ (upstairs hn hw),Complex.exp_nat_mul]

open SharpPeriods.Lattice CurveTest CurveTest.DiscGerm
variable (F)
theorem controlled_gauge {D T S : ℂ → Mat r} (hc : ContinuousAt D 0)
    (hm : ∀ i j, MeromorphicAt (fun z => S z i j) 0)
    (hT : ∀ᶠ z in 𝓝[≠] 0, ∀ i j, DifferentiableAt ℂ (fun u => T u i j) z)
    (hl : ∀ᶠ z in 𝓝[≠] 0, S z*T z=1)
    (he : ∀ᶠ z in 𝓝[≠] 0, z • Matrix.of (fun i j => deriv (fun u => T u i j) z) + T z*A z=D z*T z) :
    Controlled F := by
  obtain ⟨a,ha,hu,hv,hw⟩ := ((eventually_le_atBot c).and ((small hl).and ((small hT).and (small he)))).exists
  have hunit z hz ht := isUnit_of_mul_isUnit_right ((hu z hz ht).symm ▸ isUnit_one)
  let G := (F.restrict ha).gauge T _ hunit (fun z hn ht i j => (hv z hn ht i j).hasDerivAt) hw
  refine ⟨a,ha,D,S,hc,hm,G,rfl,fun w hh => ?_⟩
  change F.Y w = S _ * (T _ * F.Y w)
  rw [←mul_assoc,hu _ (Complex.exp_ne_zero _) (by rwa [Complex.norm_exp,Real.exp_lt_exp]),one_mul]

theorem controlled_of_frame {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
    {T : Trait ℂ R L} (V : Expansion T) {P : Submodule R (Row L r)}
    {C : Matrix (Fin r) (Fin r) L} (H : T.Frame C P) (hd : RepMat V.field C A) : Controlled F := by
  let U := liftMat V.field H.F
  let E (z : ℂ) : Mat r := fun i j => deriv (fun t => U t i j) z
  have hU : RepMat V.field H.F U := lift_rep _ _
  have hS := lift_rep V.field H.F⁻¹
  have hE : RepMat V.field (H.F.map T.diff.op) (fun z => z • E z) := fun i j => V.logarithmic (hU i j)
  have he : H.F.map T.diff.op + H.F * C = H.A.map (algebraMap R L) * H.F := Matrix.ext H.equation
  refine controlled_gauge F (V.continuous H.A) (fun i j => (hS i j).meromorphic)
    (hU.analytic.mono fun z h i j => (h i j).differentiableAt)
    ((hS.mul hU).observe RepMat.one (Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp H.unit))) ?_
  exact (hE.add (hU.mul hd)).observe ((V.hol_rep H.A).mul hU) he

end d2ctrl

/-!
## Existence and uniqueness after making the monodromy unipotent
-/

section d2select

open scoped Classical Topology Matrix.Norms.Operator
variable {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (B : Mat r)

def Canonical := Logarithm B F.M ∧ ∀ i j, MeromorphicAt (fun z => frame F B z i j) 0

theorem Logarithm.unipotent {B T : Mat r} (h : Logarithm B T) : IsNilpotent (T-1) := by
  obtain ⟨⟨n,hn⟩,e⟩ := h
  have hh : (turn • B)^n=0 := by rw [smul_pow,hn,smul_zero]
  rw [←e,power,finite_exp _ hh]
  exact ⟨n,AdmissibleLog.exp_nil hh⟩

theorem Logarithm.same {B H T : Mat r} (h : Logarithm B T) (g : Logarithm H T) : B=H := by
  obtain ⟨_,hn⟩ := h.unipotent
  exact (unique _ hn h).trans (unique _ hn g).symm

theorem Controlled.canonical {F : Disc.LogSolution A c} (h : Controlled F) :
    (∃! B, Canonical F B) ↔ IsNilpotent (F.M-1) := by
  constructor
  · rintro ⟨_,hh,_⟩
    exact hh.1.unipotent
  rintro ⟨n,hn⟩
  have hl := selected hn
  exact ⟨_,⟨hl,h.meromorphic _ hl.2⟩,fun _ hh=>hh.1.same hl⟩

theorem Controlled.exists_canonical {F : Disc.LogSolution A c} (h : Controlled F)
    (hq : QuasiUnipotent F.M) : ∃ (n : ℕ) (hn : 0<n), ∃! B, Canonical (BoundaryDisc.ramify F hn) B := by
  obtain ⟨n,hn,hq⟩ := hq
  exact ⟨n,Nat.pos_of_ne_zero hn,(h.ramify _).canonical.mpr hq⟩

theorem Canonical.ramify {F : Disc.LogSolution A c} {B : Mat r} (h : Canonical F B) {n : ℕ} (hn : 0<n) :
    Canonical (BoundaryDisc.ramify F hn) ((n:ℂ) • B) := by
  refine ⟨ramified_log F B hn h.1,fun i j => ?_⟩
  have he : MeromorphicAt (fun z => frame F B z i j) ((0:ℂ)^n) := by rw [zero_pow hn.ne'];exact h.2 i j
  apply (he.comp_analyticAt (g:=fun z:ℂ=>z^n) (x:=0) (analyticAt_id.pow n)).congr
  filter_upwards [near (c:=c/n)] with z hz
  exact congrArg (fun M : Mat r => M i j) (ramified_frame F B hn h.1.2 hz).symm

open CurveTest DiscGerm
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] {n : ℕ}
  {u : Fin n → R} {Y : Fin n → Matrix (Fin r) (Fin r) R}
  (γ : Arc R c) (G : Disc.LogSolution (γ.matrix u Y) c)

theorem controlled (h : Stable u Y) : Controlled G := by
  obtain ⟨Q⟩ := γ.place
  have he (x : R) : Rep (Q.V.field (Q.f x)) (fun z => γ.point z x) := Q.value x ▸ γ.germ_rep x
  obtain ⟨P,hp,hu,ht⟩ := h Q.R Q.L Q.T Q.f
  obtain ⟨H⟩ := Q.T.frame _ P hp hu (fun {_} hx => ht _ hx)
  exact controlled_of_frame G Q.V H (Q.V.pulls Q.f γ he u Y)

theorem arc (h : Test u Y) : ∃ (k : ℕ) (hk : 0<k), ∃! B, Canonical (ramify G hk) B :=
  (controlled γ G h.stable).exists_canonical (h.monodromy _ γ G)

end d2select

/-!
## The analytic logarithmic frame theorem
-/

section d2cert

open scoped Classical Topology Matrix.Norms.Operator

/-- Equation and positive deck direction are those of the given fundamental solution. -/
structure Claims : Prop where
  residue : ∀ {r n : ℕ} {T : Mat r}, (T-1)^n=0 → ∀ B,
    Logarithm B T ↔ B=BoundaryDisc.residue n T
  gauge : ∀ {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (B : Mat r),
    power B turn=F.M →
    (∀w, w.re<c → frame F B (Complex.exp w) * power B w=F.Y w) ∧
    (∀z∈puncture c, IsUnit (frame F B z) ∧ ∀ i j, AnalyticAt ℂ (fun t=>frame F B t i j) z ∧
      HasDerivAt (fun t=>frame F B t i j) ((A z * frame F B z - frame F B z * B) i j / z) z)
  unipotent : ∀ {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c),
    Controlled F → ((∃! B, Canonical F B) ↔ IsNilpotent (F.M-1))
  ramification : ∀ {r : ℕ} {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (B : Mat r),
    Canonical F B → ∀ (n : ℕ) (hn : 0<n), Canonical (ramify F hn) ((n:ℂ) • B) ∧
      ∀ z∈puncture (c/n), frame (ramify F hn) ((n:ℂ) • B) z = frame F B (z^n)
  algebraic : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    {n r : ℕ} {u : Fin n → R} {Y : Fin n → Matrix (Fin r) (Fin r) R}, CurveTest.Test u Y →
    ∀ {c} (γ : CurveTest.Arc R c) (F : Disc.LogSolution (γ.matrix u Y) c),
      (∀ (k : ℕ) (hk : 0<k), (∃! B, Canonical (ramify F hk) B) ↔ IsNilpotent (F.M^k-1)) ∧
      ∃ (k : ℕ) (hk : 0<k), ∃! B, Canonical (ramify F hk) B

theorem verified : Claims where
  residue h B := ⟨unique B h,fun he=>he.symm ▸ selected h⟩
  gauge F B e := ⟨fun _ hw=>reconstruct F B e hw,fun z hz=>⟨invertible F B hz,fun i j=>
    ⟨analytic F B e i j z hz,frame_deriv F B e hz i j⟩⟩⟩
  unipotent _ h := h.canonical
  ramification F B h _ hn := ⟨h.ramify hn,fun _ hz=>ramified_frame F B hn h.1.2 hz⟩
  algebraic h _ γ F := ⟨fun _ hk=>((controlled γ F h.stable).ramify hk).canonical,arc γ F h⟩

end d2cert

end
end SharpPeriods.BoundaryDisc
