module

public import PeriodBoundaryConnection.Theorem
public import PeriodBoundaryEigen.Fiber

@[expose] public section

/-!
# Reversing the phase in the cohomology representation
-/

namespace SharpPeriods.BoundaryCycles

open Set Function Filter Topology Matrix

set_option autoImplicit false

noncomputable section

/-!
## Character of a grade and its phase under one turn
-/

section d18phase

open SharpPeriods.Lattice BoundaryLattice CurveTest CurveTest.DiscGerm HolomorphicGerm
open BoundaryConnection (rotation part arc)
open BoundaryPull (t nz)
open BoundaryCyclic (move cover)
open BoundaryV (complex index)
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r:ℕ} (e:ℕ) [NeZero e] (j:ℤ)
abbrev ζ (e:ℕ) := Complex.exp (arc e)
abbrev phase (a:ℚ) : ℂ := Complex.exp (Exponential.turn*((a-1:ℚ):ℂ))
theorem prim : IsPrimitiveRoot (ζ e) e := Complex.isPrimitiveRoot_exp e (NeZero.ne e)
omit [NeZero e] in
theorem phase_eq : phase (index e j)=ζ e^j := by
  rw [phase,index,add_sub_cancel_left,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
    ζ,←Complex.exp_int_mul]
  congr 1
  unfold BoundaryConnection.arc
  ring
theorem phase_ne (a:ℚ) : phase a ≠ 0 := Complex.exp_ne_zero _
theorem phase_inv (a:ℚ) : (phase a)⁻¹=Complex.exp (-Exponential.turn*(a:ℂ)) := by
  rw [phase,Rat.cast_sub,Rat.cast_one,mul_sub,mul_one,Complex.exp_sub,show Complex.exp Exponential.turn=1 by simp [Exponential.turn],
    div_one,neg_mul,Complex.exp_neg]

omit [NeZero e] in
theorem parameter : (rotation e).field t=algebraMap ℂ K (ζ e)*t := by
  apply (rotation e).parameter.unique
  rw [DiscGerm.scalar]
  exact (Rep.const _).mul Rep.parameter

theorem fixed (x:K) : (rotation e).field ((cover e).field x)=(cover e).field x := by
  have he : ((cover e).after (rotation e)).field=(cover e).field :=
    BoundaryPull.Change.field_eq _ (.of_forall (BoundaryConnection.same_parameter (NeZero.pos e)))
  rw [BoundaryPull.Change.field_after] at he
  exact DFunLike.congr_fun he x

theorem lift (x:Row K r) :
    move (rotation e) (BoundaryEigen.lift e j x) = (phase (index e j))⁻¹ • BoundaryEigen.lift e j x := by
  ext i
  change (rotation e).field (t^(-j)*(cover e).field (x i)) = (phase (index e j))⁻¹ • (t^(-j)*(cover e).field (x i))
  rw [map_mul,map_zpow₀,parameter,mul_zpow,fixed,phase_eq,Algebra.smul_def,map_inv₀,map_zpow₀,_root_.zpow_neg,mul_assoc]

end d18phase

/-!
## Boundary reduction of a character section in the logarithmic gauge
-/

section d18rot

open SharpPeriods.Lattice BoundaryLattice CurveTest CurveTest.DiscGerm HolomorphicGerm
open BoundaryConnection (rotation part arc)
open BoundaryPull (t nz)
open BoundaryCyclic (move cover)
open BoundaryV (complex index)
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r:ℕ} (e:ℕ) [NeZero e] (j:ℤ)
variable {B:ℂ→Sq ℂ r} {c:ℝ} (Y:Disc.LogSolution B c) {he:0<e} (Q:Chart (BoundaryDisc.ramify Y he) {0})
omit [NeZero e] in
theorem frame : Q.U.map (rotation e).field = Q.U * BoundaryLattice.fixed (part he Y Q) := by
  have ht : Matches (Q.U.map (rotation e).field)
      (fun z=>BoundaryDisc.frame (BoundaryDisc.ramify Y he) Q.B ((rotation e).p z)) :=
    fun i j=>(rotation e).rep (Q.rep i j)
  apply ht.agrees (Q.rep.mul (Matches.const _))
  filter_upwards [BoundaryDisc.near (c:=c/e)] with z hz
  exact BoundaryConnection.deck_frame he Y zero_separate Q hz

theorem rotation_value {v:Row K r} {w:Row O r} (hw:embed r w=BoundaryEigen.lift e j v ᵥ* Q.U) :
    red r w ᵥ* part he Y Q=phase (index e j) • red r w := by
  let p := rotation e
  let y:Row O r := fun i=>p.ring (w i)
  let S := part he Y Q
  let b : O := constant (phase (index e j))⁻¹
  have h0 : red r y=red r w := funext fun i=>p.origin _
  have hv : y=b • (w ᵥ* regular S) := by
    apply BoundaryLattice.injective r
    rw [map_smul,embed_vec,←IsScalarTower.algebraMap_smul K b,
      show inc b = algebraMap ℂ K (phase (index e j))⁻¹ from (DiscGerm.scalar _).symm,
      show embed r y=move p (embed r w) from funext fun i=>p.square _,hw]
    change move p (BoundaryEigen.lift e j v ᵥ* Q.U) = _ • ((_ ᵥ* Q.U) ᵥ* BoundaryLattice.fixed S)
    rw [rows_vec,show Q.U.map p.field.toRingHom=Q.U*BoundaryLattice.fixed S from frame e Y Q,
      show move p (BoundaryEigen.lift e j v)=_ from lift e j v,←IsScalarTower.algebraMap_smul K ((phase (index e j))⁻¹),
      smul_vecMul,vecMul_vecMul]
  rw [hv,(red r).map_smulₛₗ,red_vec] at h0
  change (phase (index e j))⁻¹ • (red r w ᵥ* S)=red r w at h0
  exact (inv_smul_eq_iff₀ (phase_ne _)).mp h0

end d18rot

/-!
## Jordan factors and generalized eigenspaces of the geometric monodromy
-/

section d18geom

open SharpPeriods.Lattice BoundaryLattice CurveTest CurveTest.DiscGerm HolomorphicGerm
open BoundaryConnection (rotation part arc)
open BoundaryPull (t nz)
open BoundaryCyclic (move cover)
open BoundaryV (complex index)
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r:ℕ} (e:ℕ) [NeZero e] (j:ℤ)
variable {B:ℂ→Sq ℂ r} {c:ℝ} (Y:Disc.LogSolution B c) {he:0<e} (Q:Chart (BoundaryDisc.ramify Y he) {0})

abbrev tail := BoundaryDisc.power Q.B (BoundaryConnection.arc e)
omit [NeZero e] in
theorem factors : part he Y Q * tail e Y Q=Y.M ∧ Commute (part he Y Q) (tail e Y Q) ∧
    IsNilpotent (tail e Y Q-1) := by
  refine ⟨?_,((BoundaryConnection.commutes he Y zero_separate Q).smul_right _).exp_right,?_⟩
  · rw [part,tail,mul_assoc,BoundaryDisc.power_neg,mul_one]
  obtain ⟨n,hn⟩ := Q.labels.nil
  have hv : (BoundaryConnection.arc e • Q.B)^n=0 := by rw [smul_pow,hn,smul_zero]
  rw [tail,BoundaryDisc.power,BoundaryDisc.finite_exp _ hv]
  exact ⟨n,AdmissibleLog.exp_nil hv⟩

theorem follows {M S T:Sq ℂ r} (h:S*T=M) (hc:Commute S T) (hn:IsNilpotent (T-1)) {a:ℂ} :
    Module.End.eigenspace S.vecMulLinear a ≤ Module.End.maxGenEigenspace M.vecMulLinear a := by
  intro v hv
  have ha : v ᵥ* S=a • v := Module.End.mem_eigenspace_iff.mp hv
  have hz (n:ℕ) : ((M.vecMulLinear-a • 1)^n) v= a^n • (v ᵥ* (T-1)^n) := by
    induction n with
    | zero=>simp
    | succ n ih=>
      let y := v ᵥ* (T-1)^n
      have he : y ᵥ* S=a • y := by
        rw [show y=v ᵥ* (T-1)^n from rfl,vecMul_vecMul,
          ←((hc.sub_right (Commute.one_right _)).pow_right n).eq,←vecMul_vecMul,ha,smul_vecMul]
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
        pow_succ,pow_succ,←vecMul_vecMul]
      change a^n • (y ᵥ* M - a • y)=(a^n*a) • (y ᵥ* (T-1))
      rw [←h,←vecMul_vecMul,he,smul_vecMul,vecMul_sub,vecMul_one,←smul_sub,mul_smul]
  obtain ⟨n,hn⟩ := hn
  exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨n,by rw [hz,hn,vecMul_zero,smul_zero]⟩

omit [NeZero e] in
theorem isolate {Z:Type} [AddCommGroup Z] [Module ℂ Z] (f:Module.End ℂ Z)
    (a:ℂ) (R:Submodule ℂ Z) (hR:R≤f.maxGenEigenspace a)
    (h:∀x:Z,∃v:ℕ→Z,(∑i∈Finset.range e,v i)=x ∧
      ∀i<e,v i∈R ∨ ∃b:ℂ,b≠a ∧ v i∈f.maxGenEigenspace b) :
    R=f.maxGenEigenspace a := by
  let Q := ⨆b∈({a}ᶜ:Set ℂ), f.maxGenEigenspace b
  have hd : Disjoint (f.maxGenEigenspace a) Q := f.independent_maxGenEigenspace.disjoint_biSup (by simp)
  refine le_antisymm hR fun x hx=>?_
  obtain ⟨v,hv,hp⟩ := h x
  have hu : x∈R⊔Q := by
    rw [←hv]
    refine Submodule.sum_mem _ fun i hi=>?_
    rcases hp _ (Finset.mem_range.mp hi) with hh|⟨b,hb,hh⟩
    · exact (show R≤_ from le_sup_left) hh
    exact (show Q≤_ from le_sup_right) ((show f.maxGenEigenspace b≤Q from le_iSup₂_of_le b hb le_rfl) hh)
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
  have he := Submodule.disjoint_def.mp hd z ((f.maxGenEigenspace a).add_mem_iff_right (hR hy) |>.mp hx) hz
  rwa [he,add_zero]

end d18geom

/-!
## Separating residue representatives by a monodromy phase
-/

section d18inj

open SharpPeriods.Lattice BoundaryLattice CurveTest CurveTest.DiscGerm HolomorphicGerm
open BoundaryConnection (rotation part arc)
open BoundaryPull (t nz)
open BoundaryCyclic (move cover)
open BoundaryV (complex index)
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r:ℕ} (e:ℕ) [NeZero e] (j:ℤ)
theorem separate : InjOn phase (Ioc 0 1) := by
  intro a ha b hb h
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have he : (((a-1:ℚ):ℂ))=(((b-1:ℚ):ℂ))+(n:ℂ) := by
    apply mul_left_cancel₀ Exponential.turn_ne_zero
    rw [mul_add,mul_comm Exponential.turn (n:ℂ)]
    exact hn
  have hp : a-1=b-1+(n:ℚ) := by exact_mod_cast he
  have hl : -(1:ℤ)<n := by exact_mod_cast (show -(1:ℚ)<n by linarith [ha.1,hb.2])
  have hu : n<(1:ℤ) := by exact_mod_cast (show (n:ℚ)<1 by linarith [ha.2,hb.1])
  rw [show n=0 by omega,Int.cast_zero,add_zero] at hp
  exact sub_left_injective hp

theorem different (i:ℕ) (hi:0 < i) (hb:i<e) : phase (index e (j+i)) ≠ phase (index e j) := by
  intro hh
  rw [phase_eq,phase_eq,zpow_add₀ (Complex.exp_ne_zero _),zpow_natCast] at hh
  have he : ζ e^i=1 := mul_left_cancel₀ (zpow_ne_zero _ (Complex.exp_ne_zero _)) (hh.trans (mul_one _).symm)
  exact (Nat.not_le.mpr hb) (Nat.le_of_dvd hi ((prim e).pow_eq_one_iff_dvd i |>.mp he))

end d18inj

/-!
## Reversing the phase in the cohomology representation
-/

section d18inverse

open scoped Classical
variable {V Z:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {N:Module.End ℂ V} {L:Module.End ℂ Z} {u:V≃ₗ[ℂ]Z}
  (h:∀x,L (u (N x))=u x) {a:ℂ}(ha:a≠0)
include h ha

theorem inverse : MapsTo u (N.maxGenEigenspace a) (L.maxGenEigenspace a⁻¹) := by
  let A := N-a • 1
  let B := L-a⁻¹ • 1
  have h1 (x:V) : B (u x) = (-a⁻¹) • L (u (A x)) := by
    simp only [A,B,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,h,
      neg_smul,smul_sub,inv_smul_smul₀ ha]
    abel
  have hc : Commute B L := (Commute.refl L).sub_left ((Commute.one_left L).smul_left _)
  have eqn (n:ℕ) (x:V) : (B^n) (u x)=(-a⁻¹)^n • (L^n) (u ((A^n) x)) := by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,←Module.End.mul_apply,(hc.pow_right n).eq,Module.End.mul_apply,
        h1,map_smul,smul_smul,←pow_succ,←Module.End.mul_apply,←pow_succ,←Module.End.mul_apply,←pow_succ']
  intro x hx
  obtain ⟨n,hn⟩ := (N.mem_maxGenEigenspace _ _).mp hx
  apply (L.mem_maxGenEigenspace _ _).mpr
  change (A^n) x=0 at hn
  exact ⟨n,by change (B^n) (u x)=0;rw [eqn,hn,map_zero,map_zero,smul_zero]⟩

theorem duality (hl:Injective L) :
    (N.maxGenEigenspace a).map u.toLinearMap = L.maxGenEigenspace a⁻¹ := by
  have ht (x:Z) : N (u.symm (L x))=u.symm x := by
    apply u.injective
    apply hl
    rw [h,u.apply_symm_apply,u.apply_symm_apply]
  have hi := inverse ht (inv_ne_zero ha)
  rw [inv_inv] at hi
  refine le_antisymm ?_ fun v hv=>⟨_,hi hv,u.apply_symm_apply _⟩
  rintro _ ⟨x,hx,rfl⟩
  exact inverse h ha hx

end d18inverse

end
end SharpPeriods.BoundaryCycles
