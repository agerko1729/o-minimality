module

public import PeriodBoundaryLattice.Meromorphic

@[expose] public section

/-!
# Uniqueness of the normalized logarithm and of the disc chart
-/

namespace SharpPeriods.BoundaryLattice

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm

set_option autoImplicit false

noncomputable section

/-!
## Precisely the prescribed rational residue spectrum
-/

section d3labels

open SharpPeriods.Lattice Exponential Polynomial
open scoped Classical Matrix.Norms.Operator
variable {r : ℕ} {S : Set ℚ} {B M : Mat r}
def Spectrum (S : Set ℚ) (B : Mat r) := ∀a,(endo B).HasEigenvalue a → ∃q∈S,(q:ℂ)=a

theorem Spectrum.labels (h : Spectrum S B) : Labels S B := by
  let p := B.charpoly
  have hm : p.Monic := B.charpoly_monic
  have hr (x : ℂ) : ∃ a : ℚ, x∈p.roots → a∈S ∧ (a:ℂ)=x := by
    by_cases hx : x∈p.roots
    · obtain ⟨a,ha⟩ := h x ((Disc.eigenvalue_iff_root _ _).mpr ((mem_roots hm.ne_zero).mp hx))
      exact ⟨a,fun _=>ha⟩
    exact ⟨0,fun hh=>(hx hh).elim⟩
  choose f hf using hr
  have he (l : List ℂ) (hl : ∀ x∈l,x∈p.roots) :
      factors (RingHom.id ℂ) B (l.map f) = aeval B ((l.map fun x=>Polynomial.X-C x).prod) := by
    induction l with
    | nil => simp [factors]
    | cons x l ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,factors,ih (fun a ha=>hl a (by simp [ha])),
        map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,RingHom.id_apply,
        (hf x (hl x (by simp))).2]
  refine ⟨p.roots.toList.map f,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact (hf x (by simpa using hx)).1
  rw [he _ (by simp)]
  have e := (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
  rw [←Multiset.coe_toList p.roots,Multiset.map_coe,Multiset.prod_coe] at e
  rw [←e]
  exact B.aeval_self_charpoly

theorem Labels.spectrum (h : Labels S B) : Spectrum S B := by
  obtain ⟨q,hq,h⟩ := h
  intro b hb
  obtain ⟨v,hv,h0⟩ := hb.exists_hasEigenvector
  have he : B *ᵥ v = b • v := Module.End.mem_eigenspace_iff.mp hv
  by_contra! hn
  have h' (s : List ℚ) (hs : ∀x∈s,x∈S) : ∃ c : ℂ, c≠0 ∧ factors (RingHom.id ℂ) B s *ᵥ v = c • v := by
    induction s with
    | nil => exact ⟨1,one_ne_zero,by simp [factors]⟩
    | cons x s ih =>
      obtain ⟨c,hc,hh⟩ := ih fun a ha=>hs a (List.mem_cons_of_mem _ ha)
      refine ⟨c*(b-x),mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm (hn x (hs x (by simp))))),?_⟩
      rw [factors,←mulVec_mulVec,hh,mulVec_smul,sub_mulVec,smul_mulVec,one_mulVec,he,←sub_smul,←mul_smul]
      rfl
  obtain ⟨c,hc,he'⟩ := h' q hq
  rw [h,zero_mulVec] at he'
  exact smul_ne_zero hc h0 he'.symm

theorem Labels.mono (h : Labels S B) {T : Set ℚ} (he : S⊆T) : Labels T B :=
  ⟨h.choose,fun x hx=>he (h.choose_spec.1 x hx),h.choose_spec.2⟩

theorem Labels.nil (h : Labels {0} B) : IsNilpotent B := by
  obtain ⟨q,hq,h⟩ := h
  have he : q = List.replicate q.length 0 := List.eq_replicate_length.mpr hq
  rw [he,factors_zero] at h
  exact ⟨_,h⟩

def Representatives (S : Set ℚ) := ∀ a : ℚ, ∃ k : ℤ, a+k∈S

theorem represents_left (a : ℚ) : Representatives (Ico a (a+1)) := by
  intro x
  refine ⟨⌈a-x⌉,?_,?_⟩
  · linarith [Int.le_ceil (a-x)]
  linarith [Int.ceil_lt_add_one (a-x)]

theorem represents_right (a : ℚ) : Representatives (Ioc a (a+1)) := by
  intro x
  refine ⟨⌊a+1-x⌋,?_,?_⟩
  · linarith [Int.lt_floor_add_one (a+1-x)]
  linarith [Int.floor_le (a+1-x)]

theorem Representatives.phase (hs : Representatives S) (h : QuasiUnipotent M) {a : ℂ}
    (ha : (endo M).HasEigenvalue a) : ∃q∈S, Complex.exp (turn*(q:ℂ))=a := by
  obtain ⟨k,hk,he⟩ := h.eigenvalue ha
  have hn : a≠0 := by rintro rfl;rw [zero_pow hk] at he;exact zero_ne_one he
  let b := Complex.log a/turn
  have hh : Complex.exp (turn*b)=a := by rw [show turn*b=Complex.log a from mul_div_cancel₀ _ turn_ne_zero,Complex.exp_log hn]
  obtain ⟨x,hx⟩ := Disc.rational_of_phase (b:=b) hk (by rw [hh,he])
  obtain ⟨j,hj⟩ := hs x
  refine ⟨x+j,hj,?_⟩
  rw [←hh]
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨j,?_⟩
  change turn * ((x+j:ℚ):ℂ)=turn*b+j*turn
  push_cast
  rw [hx];ring

end d3labels

/-!
## Normalized logarithms selected by spectral interpolation
-/

section d3selection

open SharpPeriods.Lattice Exponential Polynomial
open scoped Classical Matrix.Norms.Operator
variable {r : ℕ} {S : Set ℚ} {B M : Mat r}
open Boxes

/- We use the primary-block argument of `PeriodGeometry.MatrixLog`
with logarithms chosen from the prescribed interval. -/
private theorem primary_log {M : Mat r} {P : Poly} {a b : ℂ}
    (he : Complex.exp b = a) (hp : Exponential.factor a ∣ P-C b)
    (ht : Exponential.factor a^r ∣ truncated r (P-C b) - C (a⁻¹)*Polynomial.X) {v : Fin r → ℂ}
    (hv : v ∈ (endo M).maxGenEigenspace a) :
    NormedSpace.exp (aeval M P) *ᵥ v = M *ᵥ v := by
  let Q := P-C b
  have hvq : (aeval M Q)^r *ᵥ v = 0 := by
    rw [← map_pow]
    exact primary_killed hv (pow_dvd_pow_of_dvd hp _)
  have ht' : aeval M (truncated r Q) *ᵥ v = a⁻¹ • (M *ᵥ v) := by
    have h := primary_killed hv ht
    simpa only [map_sub, map_mul, aeval_scalar, aeval_X, smul_mul_assoc, one_mul, sub_mulVec,
      sub_eq_zero, smul_mulVec] using h
  have hn : a ≠ 0 := he ▸ Complex.exp_ne_zero _
  have hq : aeval M P = b • (1 : Mat r) + aeval M Q := by
    unfold Q
    rw [map_sub, aeval_scalar]
    abel
  rw [hq, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    scalar_exp, he, ← mulVec_mulVec, smul_mulVec, one_mulVec, exp_truncated hvq, ht',
    smul_smul, mul_inv_cancel₀ hn, one_smul]


theorem polynomial_residue (h : ∀ a,(endo M).HasEigenvalue a → ∃q∈S, Complex.exp (turn*(q:ℂ))=a) :
    ∃ P : Poly, BoundaryDisc.power (aeval M P) turn=M ∧ Labels S (aeval M P) := by
  cases r with
  | zero =>
    refine ⟨0,Subsingleton.elim _ _,Spectrum.labels fun a ha=>?_⟩
    obtain ⟨v,_,hv⟩ := ha.exists_hasEigenvector
    exact (hv (Subsingleton.elim _ _)).elim
  | succ r =>
    obtain ⟨E,hE⟩ := eigenvalues M
    have ht (a : ℂ) : ∃ x : ℚ, a∈E → x∈S ∧ Complex.exp (turn*(x:ℂ))=a := by
      by_cases ha : a∈E
      · obtain ⟨q,hq⟩ := h a ((hE a).mp ha)
        exact ⟨q,fun _=>hq⟩
      exact ⟨0,fun hh=>(ha hh).elim⟩
    choose t ht using ht
    have hn a (ha : a∈E) : a≠0 := (ht a ha).2 ▸ Complex.exp_ne_zero _
    obtain ⟨Q,hQ⟩ := fit_log E hn (fun a=>turn*(t a:ℂ)) r
    let P := C turn⁻¹ * Q
    refine ⟨P,?_,Spectrum.labels fun a ha=>?_⟩
    · have he : turn • aeval M P = aeval M Q := by
        unfold P
        rw [map_mul,aeval_scalar,smul_mul_assoc,one_mul,smul_smul,mul_inv_cancel₀ turn_ne_zero,one_smul]
      rw [BoundaryDisc.power,he]
      refine eq_on_primary M _ _ fun a ha v hv => ?_
      obtain ⟨h₁,h₂⟩ := hQ a ((hE a).mpr ha)
      exact primary_log (ht a ((hE a).mpr ha)).2 h₁ h₂ hv
    obtain ⟨b,hb,he⟩ := polynomial_eigenvalue M P ha
    obtain ⟨A,hA⟩ := (hQ b ((hE b).mpr hb)).1
    have hq : Polynomial.eval b Q = turn*(t b:ℂ) := by
      have hh := congrArg (Polynomial.eval b) hA
      simpa [Exponential.factor,sub_eq_zero] using hh
    refine ⟨t b,(ht b ((hE b).mpr hb)).1,?_⟩
    rw [←he]
    simp [P,hq,turn_ne_zero]

variable {A : ℂ → Mat r} {c : ℝ} {F : Disc.LogSolution A c}
theorem unramified (hs : Representatives S) (h : BoundaryDisc.Controlled F) (hq : QuasiUnipotent F.M) :
    ∃ Q : Chart F S, ∃ P : Poly, Q.B = aeval F.M P := by
  obtain ⟨P,hp,hl⟩ := polynomial_residue fun _ ha=>hs.phase hq ha
  obtain ⟨U,hU⟩ := Matches.exists_of (h.meromorphic _ hp)
  exact ⟨⟨_,hl,hp,U,hU⟩,P,rfl⟩

theorem zero_chart (h : BoundaryDisc.Controlled F) (hm : IsNilpotent (F.M-1)) : Nonempty (Chart F {0}) := by
  obtain ⟨_,hb,_⟩ := h.canonical.mpr hm
  exact ⟨(chart hb).choose⟩

end d3selection

/-!
## Uniqueness of the normalized logarithm and of the disc chart
-/

section d3log

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
open Exponential
variable {A : ℂ → Sq ℂ r} {c : ℝ} {F : Disc.LogSolution A c}
  {B : Sq ℂ r} {U T : Sq K r} {S : Set ℚ}
open scoped Matrix.Norms.Operator

private def constantSolution (B : Mat r) : Disc.LogSolution (fun _=>B) 0 where
  Y w := BoundaryDisc.power B w
  M := BoundaryDisc.power B turn
  unit w _ := BoundaryDisc.unit B w
  deck w _ := BoundaryDisc.power_add B w turn
  eqn w _ i j := by
    rw [(BoundaryDisc.commutes B w).eq]
    exact BoundaryDisc.derivative B w i j

theorem unique_residue {C : Mat r} (hs : Separate S) (hb : Labels S B) (hc : Labels S C)
    (he : BoundaryDisc.power B turn = BoundaryDisc.power C turn) : B=C := by
  let E := constantSolution B
  obtain ⟨T,hT⟩ := Matches.exists_of (BoundaryDisc.meromorphic E C he.symm continuousAt_const)
  let Q : Chart E S := ⟨C,hc,he.symm,T,hT⟩
  obtain ⟨Z,hZ,hc'⟩ := constant_maps hs hb hc (Q.equation (Matches.const B))
  have hz : (fun _=>Z)=ᶠ[𝓝[≠] 0] BoundaryDisc.frame E C := (Matches.const Z).observe hT hc'
  obtain ⟨u,hu,e⟩ := (Filter.Eventually.and (BoundaryDisc.near (c:=0)) hz).exists
  let w := Complex.log u
  have hw := BoundaryDisc.reconstruct E C he.symm (BoundaryDisc.real_log hu)
  rw [Complex.exp_log hu.1,←e] at hw
  have hcomm : Z*BoundaryDisc.power C w=BoundaryDisc.power B w*Z :=
    ((show SemiconjBy Z C B from hZ).smul_right w).exp_right
  have hh : BoundaryDisc.power B w*Z=BoundaryDisc.power B w*1 := hcomm.symm.trans (hw.trans (mul_one _).symm)
  have hi : Z=1 := (BoundaryDisc.unit B w).mul_left_cancel hh
  rw [hi,one_mul,mul_one] at hZ
  exact hZ.symm

theorem Chart.same (hs : Separate S) (Q W : Chart F S) : Q=W := by
  have he := unique_residue hs Q.labels W.labels (Q.deck.trans W.deck.symm)
  rcases Q with ⟨B,hB,e,U,hU⟩
  rcases W with ⟨C,hC,f,V,hV⟩
  change B=C at he
  subst C
  cases Matches.agrees hU hV EventuallyEq.rfl
  rfl

def Chart.widen (Q : Chart F S) {S' : Set ℚ} (hs : S⊆S') : Chart F S' :=
  ⟨Q.B,Q.labels.mono hs,Q.deck,Q.U,Q.rep⟩

theorem Chart.canonical (Q : Chart F {0}) : BoundaryDisc.Canonical F Q.B :=
  ⟨⟨Q.labels.nil,Q.deck⟩,fun i j=>(Q.rep i j).meromorphic⟩

theorem Chart.polynomial (Q : Chart F S) (hs : Separate S) : ∃ P : Poly, Q.B=Polynomial.aeval F.M P := by
  have he (a) (ha : (endo F.M).HasEigenvalue a) : ∃ q∈S,Complex.exp (turn*(q:ℂ))=a := by
    rw [←Q.deck] at ha
    obtain ⟨b,hb,h⟩ := CurveTest.logarithm_eigenvalue ha
    obtain ⟨q,hq,rfl⟩ := Q.labels.spectrum b hb
    exact ⟨q,hq,h⟩
  obtain ⟨P,hp,hl⟩ := polynomial_residue he
  exact ⟨P,unique_residue hs Q.labels hl (Q.deck.trans hp.symm)⟩

theorem Chart.quasi (Q : Chart F S) : QuasiUnipotent F.M := by
  apply quasi_of_roots
  intro a ha
  rw [←Q.deck] at ha
  obtain ⟨b,hb,rfl⟩ := CurveTest.logarithm_eigenvalue ha
  obtain ⟨q,_,rfl⟩ := Q.labels.spectrum b hb
  exact rational_phase q

theorem Chart.unipotent (Q : Chart F S) (hs : Separate S) (h0 : (0:ℚ)∈S) {n : ℕ} (hn : (F.M-1)^n=0) :
    Q.B=BoundaryDisc.residue n F.M :=
  unique_residue hs Q.labels ((nil_labels ⟨n,BoundaryDisc.nil hn⟩).mono (singleton_subset_iff.mpr h0))
    (Q.deck.trans (BoundaryDisc.selected hn).2.symm)

end d3log

end
end SharpPeriods.BoundaryLattice
