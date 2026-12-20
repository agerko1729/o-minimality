module

public import PeriodAdmissibleBetti.Generator
public import PeriodBoundaryTransport.Weights

@[expose] public section

/-!
# Logarithmic comparison with the rational relative image
-/

namespace SharpPeriods.BoundaryTransport

open Set Function Filter Topology Matrix AlgebraicGeometry AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Comparing the logarithm on rows with the residue of the power cover
-/

section d9log

open Exponential
open AdmissibleOperator (monodromy)
open scoped Classical
variable {r : ℕ} (M : Mat r)
theorem vec_pow (n : ℕ) : M.vecMulLinear ^ n = (M^n).vecMulLinear := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro v
    exact (vecMul_one v).symm
  | succ n ih =>
    rw [pow_succ',ih,pow_succ]
    exact LinearMap.ext fun v=>vecMul_vecMul v (M^n) M

theorem vec_diff (e : ℕ) : M.vecMulLinear^e-1=(M^e-1).vecMulLinear := by
  rw [vec_pow]
  refine LinearMap.ext fun v=>?_
  change v ᵥ* M^e - v = v ᵥ* (M^e-1)
  rw [vecMul_sub,vecMul_one]

theorem vec_nil {e n : ℕ} (h : (M^e-1)^n=0) : (M.vecMulLinear^e-1)^n=0 := by
  rw [vec_diff,vec_pow,h]
  exact LinearMap.ext fun v=>vecMul_zero v

theorem vec_log (n : ℕ) (v : Fin r→ℂ) :
    AdmissibleOperator.log n M.vecMulLinear v = v ᵥ* AdmissibleLog.log n M := by
  rw [AdmissibleOperator.log,AdmissibleLog.log,vecMul_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [LinearMap.smul_apply,vec_pow,←IsScalarTower.algebraMap_smul ℂ ((-1:ℚ)^j/(j+1)),
    map_div₀,map_pow,map_add,map_neg,map_one,map_natCast,vecMul_smul]
  rfl

theorem vec_residue (n e : ℕ) :
    monodromy n e M.vecMulLinear = (turn/(e:ℂ)) • (BoundaryDisc.residue n (M^e)).vecMulLinear := by
  rw [AdmissibleOperator.monodromy,vec_diff,BoundaryDisc.residue]
  apply LinearMap.ext
  intro v
  rw [LinearMap.smul_apply,LinearMap.smul_apply,vec_log]
  change _= (turn/(e:ℂ)) • v ᵥ* (turn⁻¹ • _)
  rw [vecMul_smul,smul_smul,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ turn_ne_zero,one_mul]

end d9log

/-!
## The sign and ramification factor for logarithms on relative cohomology
-/

section d9betti

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy GeometricPeriods
open MixedComparison (V)
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} (D : Image P)
open AdmissibleOperator (monodromy)
variable {r : ℕ} {N : Exponential.Mat r} (B : DiscTransport D.F N)
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)

theorem logarithm (h : (N^exponent r-1)^r=0) {n e : ℕ} (he : 0<e) (hn : (N^e-1)^n=0)
    (v : Fin r→ℂ) :
    AdmissibleBetti.NC P (project D B a ha) (horizontal D B z v) =
      horizontal D B z ((-(Exponential.turn/(e:ℂ))) • v ᵥ* BoundaryDisc.residue n (N^e)) := by
  let γ := project D B a ha
  let u := horizontal D B z
  let f := forms P γ
  have hv (x) : f.symm.toLinearMap (u x) = u (N.vecMulLinear x) :=
    (f.symm_apply_eq).mpr (cohomology D B a ha x).symm
  have hi : f.symm.toLinearMap * f.toLinearMap = 1 := LinearMap.ext f.symm_apply_apply
  have hp := (controlled D B a ha h).cohomology
  rw [rank_eq D B] at hp
  have hi' := (AdmissibleOperator.inverse hp hi).2
  have hg := AdmissibleOperator.maps u.toLinearMap.toAddMonoidHom hv r (exponent r) v
  rw [AdmissibleOperator.independent (positive r).ne' he.ne' (vec_nil N h) (vec_nil N hn),vec_residue] at hg
  rw [AdmissibleBetti.NC,rank_eq D B]
  change monodromy r (exponent r) f.toLinearMap (u v)=u _
  change monodromy r (exponent r) f.symm.toLinearMap (u v)=u _ at hg
  rw [hi',LinearMap.neg_apply,LinearMap.smul_apply] at hg
  rw [neg_smul,map_neg]
  exact neg_eq_iff_eq_neg.mp hg

end d9betti

/-!
## Pulling the relative monodromy filtration back through a linear isomorphism
-/

section d9relative

open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
variable {V Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {N:Module.End ℂ V} {L:Module.End ℂ Z} (u : V ≃ₗ[ℂ] Z) {l : ℕ}
  {H:Fin (l+1)→Submodule ℂ V} {W:Fin (l+1)→Submodule ℂ Z} {a:Fin l→ℤ}
theorem transfer (g : Chain L W a) {r : ℕ} (h : L^r=0) {q : ℂ} (hq : q≠0)
    (t : ∀v,L (u v)=u (q • N v)) (w : ∀i v,u v∈W i ↔ v∈H i) (M : ℤ→Submodule ℂ V) :
    Relative N H a M ↔ Relative L W a (fun i=>(M i).map u.toLinearMap) := by
  let D := q • N
  have e (v) : L (u v)=u (D v) := t v
  have p : D^r=0 := by
    apply LinearMap.ext
    intro v
    apply u.injective
    have he := RelativeMonodromy.commute D L u.toLinearMap.toAddMonoidHom e r v
    rw [h,LinearMap.zero_apply] at he
    exact he.symm.trans (map_zero u).symm
  have z : Chain D H a := by
    refine ⟨?_,?_,fun i j hij v hv=>(w j v).mp (g.weights hij ((w i v).mpr hv)),g.centers,?_⟩
    · apply bot_unique
      intro v hv
      have hm := (w 0 v).mpr hv
      rw [g.first] at hm
      exact u.injective (hm.trans (map_zero u).symm)
    · apply top_unique
      intro v _
      rw [←w,g.last]
      exact Submodule.mem_top
    intro i v hv
    exact (w i _).mp ((e v) ▸ g.stable i ((w i v).mpr hv))
  rw [← AdmissibleOperator.scaled hq,AdmissibleWeights.exact_formula z p,
    AdmissibleWeights.exact_formula g h,(AdmissibleScalars.iso u e w).passes]
  apply and_congr_right'
  have he (i) : (candidate D H a i).map u.toLinearMap=candidate L W a i :=
    AdmissibleScalars.equivariant u e w a _ _
  refine ⟨fun j=>by subst M;exact funext he,fun j=>funext fun i=>?_⟩
  exact Submodule.map_injective_of_injective u.injective ((congrFun j i).trans (he i).symm)

end d9relative

/-!
## The central weight filtration and rational local monodromy
-/

section d9res

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy GeometricPeriods
open MixedComparison (V)
open HodgeWeights (Flag)
open BoundarySpaces (Sub)
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} (D : PerversePeriods.Realization P d)
variable (C : Chart D.image.M) {c : ℝ} (A : Tube C.ring c)
  (Y : BoundaryMixed.Solution D C A.toGerm c)
variable {l:ℕ} {k:ℕ→ℤ} (T : MixedFlags.System P l k) (h : MixedFlags.Accepted T D)
  {e:ℕ} {he:0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
open RelativeMonodromy (Relative)
open BoundaryMixed (weights C2)
abbrev W := BoundaryMixed.limit D C A.toGerm Q ∘ T.W
abbrev R (M : ℤ→Sub ℂ C.r) := Relative Q.B.vecMulLinear (W D C A Y T Q) (fun i:Fin l=>k i.val) M

theorem uniform_bound : (Y.M ^ exponent C.r-1)^C.r=0 :=
  uniform D.image C A Y (IntegralTraits.rational _ D.arithmetic)
include Q in
theorem ramified : (Y.M^e-1)^C.r=0 :=
  BoundaryPull.unipotent (BoundaryDisc.ramify Y he)
    (BoundaryPull.matches_power he (BoundaryRegular.represents _ _ _)) (BoundaryMixed.normal D C _ Q)

variable {z : ℂ}
abbrev H := horizontal D.image (pull D C A Y)
include h in
theorem fibers (hz : 0<z.im) (i : Fin (l+1)) (v : Fin C.r→ℂ) :
    H D C A Y z v ∈ weights T ((pull D C A Y).p z) i ↔ v∈W D C A Y T Q i := by
  have hm := limit D C A Y Q (h.parallel i) BoundaryLattice.zero_separate (BoundaryMixed.weight T h i)
  have ha := constant D.image (pull D C A Y) (h.parallel i) Hodge.i_upper hz
  change v∈flatSpace _ _ _ _ ↔ v∈BoundaryMixed.limit D C A.toGerm Q (T.W i)
  rw [hm,carried,ha]

variable (a : Path z (z+1)) (ha : upper a)
abbrev loop := project D.image (pull D C A Y) a ha

theorem log (v : Fin C.r→ℂ) :
    AdmissibleBetti.NC P (loop D C A Y a ha) (H D C A Y z v) =
      H D C A Y z ((-(Exponential.turn/(e:ℂ))) • Q.B.vecMulLinear v) := by
  have ht : Q.B = BoundaryDisc.residue C.r (Y.M^e) :=
    Q.unipotent BoundaryLattice.zero_separate (mem_singleton _) (ramified D C A Y Q)
  rw [ht]
  exact logarithm D.image (pull D C A Y) a ha (uniform_bound D C A Y) he (ramified D C A Y Q) v

include h in
theorem relative_iff (M : ℤ→Sub ℂ C.r) :
    R D C A Y T Q M ↔ AdmissibleBetti.C2 (loop D C A Y a ha) (weights T) (fun i:Fin l=>k i.val) ∧
      (fun b=>(M b).map (H D C A Y z).toLinearMap)=AdmissibleBetti.MC (loop D C A Y a ha) (weights T) (fun i:Fin l=>k i.val) := by
  let u := H D C A Y z
  let γ := loop D C A Y a ha
  have w := BoundaryMixed.admissibleWeights T h
  have hb := controlled D.image (pull D C A Y) a ha (uniform_bound D C A Y)
  have hg := AdmissibleOperator.chain (w.complex γ) (rank P ((pull D C A Y).p z)) (AdmissibleBetti.e P ((pull D C A Y).p z))
  have hq : -(Exponential.turn/(e:ℂ))≠0 :=
    neg_ne_zero.mpr (div_ne_zero Exponential.turn_ne_zero (Nat.cast_ne_zero.mpr he.ne'))
  have hn := AdmissibleOperator.nil hb.cohomology
  exact (transfer u hg hn hq (log D C A Y Q a ha) (fibers D C A Y T h Q (a.source ▸ ha 0)) M).trans
    ((AdmissibleBetti.result w hb.conclusion).solution _)

end d9res

/-!
## Existence and uniqueness of relative monodromy on the boundary fiber
-/

section d9disc

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy GeometricPeriods
open MixedComparison (V)
open HodgeWeights (Flag)
open BoundarySpaces (Sub)
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} (D : PerversePeriods.Realization P d)
variable (C : Chart D.image.M) {c : ℝ} (A : Tube C.ring c)
  (Y : BoundaryMixed.Solution D C A.toGerm c)
variable {l:ℕ} {k:ℕ→ℤ} (T : MixedFlags.System P l k) (h : MixedFlags.Accepted T D)
  {e:ℕ} {he:0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
open RelativeMonodromy (Relative)
open BoundaryMixed (weights C2)
variable {r : ℝ} (f : C(punctured r,Schemes.Point X))
include h
theorem all (hv : RelativeBetti.DiscMonodromy.Near f C.U A.toGerm) :
    (C2 T f ↔ ∃M,R D C A Y T Q M) ∧
    (C2 T f ↔ ∃!M,R D C A Y T Q M) := by
  obtain ⟨z,hz,u,hγ⟩ := generator D.image C A Y f hv
  let a := straight z
  let ha := straight_upper hz
  let γ := loop D C A Y a ha
  let b := H D C A Y z
  have he : C2 T f ↔ AdmissibleBetti.C2 γ (weights T) (fun i:Fin l=>k i.val) :=
    AdmissibleBetti.nonzero f (BoundaryMixed.admissibleWeights T h) ⟨_,_,hv⟩ hγ (one_ne_zero : (1:ℕ)≠0) (Or.inl rfl)
  let L := AdmissibleBetti.MC γ (weights T) (fun i:Fin l=>k i.val)
  let M := fun i=>(L i).comap b.toLinearMap
  have ht : (fun i=>(M i).map b.toLinearMap)=L :=
    funext fun i=>by ext x;rw [Submodule.mem_map_equiv];change b (b.symm x)∈L i ↔ _;rw [b.apply_symm_apply]
  have hl (g : C2 T f) : R D C A Y T Q M := (relative_iff D C A Y T h Q a ha M).mpr ⟨he.mp g,ht⟩
  have hr {L'} (g : R D C A Y T Q L') : C2 T f ∧ L'=M := by
    obtain ⟨hk,hq⟩ := (relative_iff D C A Y T h Q a ha _).mp g
    exact ⟨he.mpr hk,funext fun i=>Submodule.map_injective_of_injective b.injective (congrFun (hq.trans ht.symm) i)⟩
  exact ⟨⟨fun g=>⟨M,hl g⟩,fun ⟨_,g⟩=>(hr g).1⟩,⟨fun g=>⟨M,hl g,fun _ t=>(hr t).2⟩,fun ⟨_,g,_⟩=>(hr g).1⟩⟩

end d9disc

/-!
## Logarithmic comparison with the rational relative image
-/

section d9claims

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy GeometricPeriods
open MixedComparison (V)
open HodgeWeights (Flag)
open BoundarySpaces (Sub)
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} (D : PerversePeriods.Realization P d)
variable (C : Chart D.image.M) {c : ℝ} (A : Tube C.ring c)
  (Y : BoundaryMixed.Solution D C A.toGerm c)
variable {l:ℕ} {k:ℕ→ℤ} (T : MixedFlags.System P l k) (h : MixedFlags.Accepted T D)
  {e:ℕ} {he:0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
open RelativeMonodromy (Relative)
open BoundaryMixed (weights C2)
open RelativeBetti.DiscMonodromy (Near)
def Result : Prop :=
  (Y.M ^ exponent C.r-1)^C.r=0 ∧
  (∀(b:ℕ) (hb:0<b) (I:Set ℚ) (J : BoundaryLattice.Chart (BoundaryDisc.ramify Y hb) I),BoundaryLattice.Separate I →
    ∀i,BoundaryMixed.limit D C A.toGerm J (T.W i)=carried D C A Y (T.W i) ∧
    Preserves (carried D C A Y (T.W i)) J.B ∧
    (∀z∈BoundaryDisc.puncture (c/b),BoundaryMixed.actual D C A.toGerm J (T.W i) z=carried D C A Y (T.W i))) ∧
  ∀(e:ℕ) (he:0<e) (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0}),
    (∀(z:ℂ) (a : Path z (z+1)) (ha : upper a),
      (∀v,AdmissibleBetti.NC P (loop D C A Y a ha) (H D C A Y z v) =
        H D C A Y z ((-(Exponential.turn/(e:ℂ))) • Q.B.vecMulLinear v)) ∧
      ∀M,R D C A Y T Q M ↔ AdmissibleBetti.C2 (loop D C A Y a ha) (weights T) (fun i:Fin l=>k i.val) ∧
        (fun b=>(M b).map (H D C A Y z).toLinearMap)=
          AdmissibleBetti.MC (loop D C A Y a ha) (weights T) (fun i:Fin l=>k i.val)) ∧
    ∀(r:ℝ) (f : C(punctured r,Schemes.Point X)),Near f C.U A.toGerm →
      (C2 T f ↔ ∃M,R D C A Y T Q M) ∧ (C2 T f ↔ ∃!M,R D C A Y T Q M)

include h in
theorem result : Result D C A Y T :=
  ⟨uniform_bound D C A Y,fun _ _ _ J hs i=>⟨limit D C A Y J (h.parallel i) hs (BoundaryMixed.weight T h i),
    residue D C A Y J (h.parallel i) hs,fun _ hz=>untwisted D C A Y J (h.parallel i) hs hz⟩,
    fun _ _ Q=>⟨fun _ a ha=>⟨log D C A Y Q a ha,relative_iff D C A Y T h Q a ha⟩,
    fun _ f=>all D C A Y T h Q f⟩⟩

def Claims : Prop :=
  (∀(X : Schemes.Space) [Smooth X.hom] (P : Pair X) (D : Image P) (r:ℕ) (M:Exponential.Mat r) (B : DiscTransport D.F M)
      (z:ℂ) (a:Path z (z+1)) (ha:upper a) (v:Fin r→ℂ),
    forms P (project D B a ha) (horizontal D B z (v ᵥ* M)) = horizontal D B z v) ∧
  ∀(X : Schemes.Space) [Smooth X.hom] (P : Pair X) (d : ℤ) (D : PerversePeriods.Realization P d)
      (l:ℕ) (k:ℕ→ℤ) (T : MixedFlags.System P l k),MixedFlags.Accepted T D →
    ∀ (C : Chart D.image.M) (G : RelativeBetti.DiscMonodromy.Germ C.ring),
      (∀ᶠ c in atBot,Wide G c ∧ Nonempty (BoundaryMixed.Solution D C G c)) ∧
      (∀(c:ℝ) (b:Wide G c) (Y : BoundaryMixed.Solution D C G c),
        Nonempty (BoundaryLattice.Chart (BoundaryDisc.ramify Y (positive C.r)) {0}) ∧
        Result D C ⟨G,b⟩ Y T)
theorem verified : Claims := by
  refine ⟨fun _ _ _ D _ _ B _ a ha=>cohomology D B a ha,?_⟩
  intro X _ P d D l k T h C G
  refine ⟨(CurveTest.small G.analytic).and (BoundaryRegular.solutions _ _ _),fun c b Y=>?_⟩
  exact ⟨BoundaryRegular.unipotent G (BoundaryMixed.rational D C) Y _ ⟨C.r,uniform_bound D C ⟨G,b⟩ Y⟩,
    result D C ⟨G,b⟩ Y T h⟩

end d9claims

end
end SharpPeriods.BoundaryTransport
