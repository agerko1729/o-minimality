module

public import PeriodBoundaryConnection.Theorem
public import PeriodBoundaryExtension.Theorem
public import PeriodBoundaryNearby.Pieces

@[expose] public section

/-!
# Embedding each specialization grade in actual nearby cohomology
-/

namespace SharpPeriods.BoundaryNearby

open Set Function Filter Topology

set_option autoImplicit false

noncomputable section

/-!
## The nearby grades of the specified geometric filtrations
-/

section d17normalf

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

theorem regular : Specializable (matrix D J a) :=
  BoundaryV.exists_iff.mpr (BoundaryRegular.affine a (BoundaryMixed.rational D J))
abbrev centers (_ : MixedFlags.System P l k) := fun i:Fin l=>k i.val
abbrev IV (α:ℚ) := induced (matrix D J a) α
abbrev monodromy (α:ℚ) := N (regular D J a) α
def GoodF := BoundaryEigen.C1 (matrix D J a) (flagF T D J a) (flagW T D J a)
def GoodN := C2 (regular D J a) (flagW T D J a) (centers T)
def Passes := GoodF T D J a ∧ GoodN T D J a
include h
theorem freeness : BoundaryMixed.covered T D J a ↔ GoodF T D J a :=
  BoundaryEigen.c1 (regular D J a) (BoundaryMixed.all_flags T D J h a)
theorem hodge (α:ℚ) (p:ℤ) : MapsTo (monodromy D J a α)
    (IV D J a α (flagF T D J a (p+1))) (IV D J a α (flagF T D J a p)) := by
  have ht := BoundaryConnection.hodge T D h J a p
  exact BoundaryV.lowers _ _ ht.1 ht.2
theorem weight (α:ℚ) (i:Fin (l+1)) : MapsTo (monodromy D J a α)
    (IV D J a α (flagW T D J a i)) (IV D J a α (flagW T D J a i)) := by
  have ht := BoundaryConnection.weight T D h J a i
  exact BoundaryV.lowers _ _ ht.1 ht.2

end d17normalf

/-!
## The covered central fiber, its actual weights and its scaled residue
-/

section d17read

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

variable (G:BoundaryTransport.Tube J.ring c) (Y:Solution D J G.toGerm c)
  {e:ℕ}[NeZero e] {he:0<e} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
local notation "A" => matrix D J (Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "W" => flagW T D J (Germ.germ (BoundaryTransport.Tube.toGerm G))

abbrev nil : BoundaryPull.Nil ((BoundaryCyclic.cover e).apply A) Q.lattice := BoundaryMixed.normal D J G.toGerm Q
abbrev Z := L e (nil D J G Y Q)
abbrev ZW := WC (P:=Q.lattice) e W
abbrev ZR := Has (Z D J G Y Q) (ZW T D J G Y Q) (centers T)

theorem reads (x:BoundaryEigen.Central Q.lattice) :
    read Q.unit (Z D J G Y Q x)=(e:ℂ)⁻¹ • Q.B.vecMulLinear (read Q.unit x) := by
  have ht := Q.equation (BoundaryPull.matches_power he (BoundaryRegular.represents G.toGerm J.t (J.matrix D.image.F)))
  exact BoundaryEigen.read_L e Q.unit (nil D J G Y Q) ht x
theorem weights (i:Fin (l+1)) (x:BoundaryEigen.Central Q.lattice) :
    read Q.unit x∈BoundaryTransport.W D J G Y T Q i ↔ x∈ZW T D J G Y Q i :=
  BoundaryEigen.read_mem Q.unit _ x

omit [NeZero e] in
theorem residue_nil : IsNilpotent Q.B.vecMulLinear := by
  obtain ⟨b,hb⟩ := Q.labels.nil
  exact ⟨b,by rw [BoundaryTransport.vec_pow,hb];exact LinearMap.ext fun x=>Matrix.vecMul_zero x⟩

include h
theorem comparison : Chain (Z D J G Y Q) (ZW T D J G Y Q) (centers T) ∧
    IsNilpotent (Z D J G Y Q) ∧ (ZR T D J G Y Q ↔ ∃M,BoundaryTransport.R D J G Y T Q M) ∧
    ∀M,Relative (Z D J G Y Q) (ZW T D J G Y Q) (centers T) M ↔
      BoundaryTransport.R D J G Y T Q (fun i=>(M i).map (read Q.unit).toLinearMap) :=
  transport (read Q.unit) (BoundaryConnection.chain T D h J G.toGerm Q) (residue_nil D J G Y Q)
    (inv_ne_zero (Nat.cast_ne_zero.mpr he.ne')) (reads D J G Y Q) (weights T D J G Y Q)

include Q in
theorem covered (f:C(punctured b,Schemes.Point X)) (hg:Near f J.U G.toGerm) :
    BoundaryMixed.C2 T f ↔ GoodN T D J G.toGerm.germ := by
  obtain ⟨hc,hn,ht,_⟩ := comparison T D h J G Y Q
  exact ((BoundaryTransport.all D J G Y T h Q f hg).1.trans ht.symm).trans
    (pieces e (nil D J G Y Q) W (centers T) hc hn)

end d17read

/-!
## Intrinsic tests for a meromorphic disc in the base
-/

section d17intrinsic

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

variable (G:Germ J.ring) (f:C(punctured b,Schemes.Point X)) (hg:Near f J.U G)
include h
theorem disc (hg:Near f J.U G) :
    (BoundaryMixed.C1 T D f ↔ GoodF T D J G.germ) ∧
    (BoundaryMixed.C2 T f ↔ GoodN T D J G.germ) := by
  refine ⟨(BoundaryInvariance.local_test T h h J G f hg).trans (freeness T D h J _),?_⟩
  obtain ⟨c,hw,⟨Y⟩⟩ := ((CurveTest.small G.analytic).and (BoundaryRegular.solutions G J.t (J.matrix D.image.F))).exists
  let A:BoundaryTransport.Tube J.ring c := ⟨G,hw⟩
  obtain ⟨e,he,hM⟩ := (BoundaryRegular.logarithmic G (BoundaryMixed.rational D J) Y).2
  let _ : NeZero e := ⟨he⟩
  obtain ⟨Q⟩ := BoundaryRegular.unipotent G (BoundaryMixed.rational D J) Y (NeZero.pos e) hM
  exact covered T D h J A Y Q f hg

theorem local_test (hg:Near f J.U G) :
    BoundaryMixed.Passes T D f ↔ Passes T D J G.germ :=
  and_congr (disc T D h J G f hg).1 (disc T D h J G f hg).2

theorem universal : BoundaryMixed.Both T D ↔ ∀(J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K),Passes T D J a := by
  constructor
  · intro hs J a
    obtain ⟨G,rfl⟩ := models a
    obtain ⟨b,f,hf⟩ := (BoundaryMixed.represent J.U G).exists
    have hn : Near f J.U G := .of_forall fun z hz=>hf ⟨z,hz⟩
    exact (local_test T D h J G f hn).mp (hs b f ⟨_,_,hn⟩)
  intro hs b f hf
  obtain ⟨J,G,hg⟩ := BoundaryMixed.chart D.image hf
  exact (local_test T D h J G f hg).mpr (hs J G.germ)

theorem test : BoundaryMixed.Both T D ↔
    ∀(J:Chart D.image.M)(b:ℝ)(γ:CurveTest.Arc J.ring b),Passes T D J γ.germ := by
  rw [BoundaryTesting.detection T D h]
  refine forall_congr' fun J=>forall_congr' fun b=>forall_congr' fun γ=>?_
  rw [local_test T D h J (BoundaryTesting.germ γ) _ (BoundaryTesting.near J.U γ),BoundaryTesting.same]

end d17intrinsic

/-!
## Embedding each specialization grade in actual nearby cohomology
-/

section d17iota

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

variable (G:BoundaryTransport.Tube J.ring c) (Y:Solution D J G.toGerm c)
  {e:ℕ}[NeZero e] {he:0<e} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
local notation "A" => matrix D J (Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "W" => flagW T D J (Germ.germ (BoundaryTransport.Tube.toGerm G))

open BoundaryTransport (H loop)
variable (j:ℤ) {z:ℂ} (a':Path z (z+1)) (ha:upper a')
local notation "α" => index e j

abbrev atZero : Gr A α →ₗ[ℂ] (Fin J.r→ℂ) := (read Q.unit).toLinearMap.comp (into e j (nil D J G Y Q))
abbrev atBetti := (H D J G Y z).toLinearMap.comp (atZero D J G Y Q j)

theorem injective : Injective (atZero D J G Y Q j) :=
  (read Q.unit).injective.comp (BoundaryEigen.retract e j (nil D J G Y Q)).injective

theorem step (B:HodgeWeights.Flag P) (v:Gr A α) :
    atZero D J G Y Q j v∈limit D J G.toGerm Q B ↔
      v∈induced A α (BoundaryMixed.generic D.image J G.toGerm.germ B) :=
  (BoundaryEigen.read_mem Q.unit _ _).trans (BoundaryEigen.into_space _ _ (nil D J G Y Q) _ v)

theorem scaled (v:Gr A α) :
    (e:ℂ)⁻¹ • Q.B.vecMulLinear (atZero D J G Y Q j v) =
      atZero D J G Y Q j (monodromy D J G.toGerm.germ α v) := by
  have hv := BoundaryEigen.into_N e j (nil D J G Y Q) v
  exact (reads D J G Y Q _).symm.trans (congrArg (read Q.unit) hv)

theorem log (v:Gr A α) :
    AdmissibleBetti.NC P (loop D J G Y a' ha) (atBetti D J G Y Q j v)=
      (-Exponential.turn) • atBetti (z:=z) D J G Y Q j (monodromy D J G.toGerm.germ α v) := by
  change AdmissibleBetti.NC P (loop D J G Y a' ha) (H D J G Y z (atZero D J G Y Q j v))=_ • H D J G Y z (atZero D J G Y Q j _)
  rw [BoundaryTransport.log D J G Y Q,←(H D J G Y z).map_smul,←scaled,smul_smul,div_eq_mul_inv,neg_mul]

include h in
theorem weight_betti (hz:0<z.im) (i:Fin (l+1)) (v:Gr A α) :
    atBetti (z:=z) D J G Y Q j v∈BoundaryMixed.weights T ((BoundaryTransport.pull D J G Y).p z) i ↔
      v∈WG W α i :=
  (BoundaryTransport.fibers D J G Y T h Q hz i _).trans (step D J G Y Q j (T.W i) v)

include h in
theorem relative_betti (hM:AdmissibleBetti.C2 (loop D J G Y a' ha) (BoundaryMixed.weights T) (centers T))
    (p:ℤ) (v:Gr A α) :
    atBetti (z:=z) D J G Y Q j v ∈ AdmissibleBetti.MC (loop D J G Y a' ha) (BoundaryMixed.weights T) (centers T) p ↔
      v∈candidate (monodromy D J G.toGerm.germ α) (WG W α) (centers T) p := by
  obtain ⟨hc,hn,_,hg⟩ := comparison T D h J G Y Q
  let u := (read Q.unit).trans (H D J G Y z)
  let K := AdmissibleBetti.MC (loop D J G Y a' ha) (BoundaryMixed.weights T) (centers T)
  let M := fun b=>(K b).comap u.toLinearMap
  have ht : (fun p=>((M p).map (read Q.unit).toLinearMap).map (H D J G Y z).toLinearMap)=K := by
    funext b
    rw [←Submodule.map_comp]
    change (M b).map u.toLinearMap=K b
    ext x
    rw [Submodule.mem_map_equiv]
    change u (u.symm x)∈K b ↔ _
    rw [u.apply_symm_apply]
  have hR := (BoundaryTransport.relative_iff D J G Y T h Q a' ha _).mpr ⟨hM,ht⟩
  obtain ⟨m,hm⟩ := hn
  have he := ((AdmissibleWeights.exact_formula hc hm M).mp ((hg M).mpr hR)).2
  change into e j (nil D J G Y Q) v∈M p ↔ _
  rw [he]
  exact exact_candidate (arrow _ _ _ _) (reverse _ _ _ _) (BoundaryEigen.retract _ _ _) p v

end d17iota

end
end SharpPeriods.BoundaryNearby
