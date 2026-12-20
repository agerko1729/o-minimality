module

public import PeriodBoundaryConnection.Griffiths
public import PeriodBoundaryInvariance.Frames
public import PeriodBoundaryTransport.Theorem

@[expose] public section

/-!
# Limiting Hodge, weight and relative monodromy filtrations
-/

namespace SharpPeriods.BoundaryConnection

open Set Function Filter Topology Matrix

set_option autoImplicit false

noncomputable section

/-!
## Finite monodromy on the lifted Deligne frame
-/

section d14rot

open Exponential BoundaryDisc BoundaryLattice
open scoped Classical
variable {r e:ℕ} (he:0<e) {c:ℝ} {A:ℂ→Mat r} (Y:Disc.LogSolution A c)
  {I:Set ℚ} (hi:Separate I) (Q:Chart (ramify Y he) I)

def arc (e:ℕ) : ℂ := turn/e
include he in
theorem turn_eq : (e:ℂ)*arc e=turn := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne')
theorem turn_real (e:ℕ) : (arc e).re=0 := by simp [arc,turn,Complex.div_re]
def rotation (e:ℕ) : BoundaryPull.Change where
  p z := Complex.exp (arc e)*z
  hol := analyticAt_const.fun_mul analyticAt_id
  zero := mul_zero _
  puncture := Filter.Eventually.mono self_mem_nhdsWithin (fun _ hz=>mul_ne_zero (Complex.exp_ne_zero _) hz)

include he in
theorem same_parameter (z:ℂ) : (rotation e).p z ^ e=z^e := by
  change (Complex.exp (arc e)*z)^e=z^e
  rw [mul_pow,←Complex.exp_nat_mul,turn_eq he,show Complex.exp turn=1 by simp [turn],one_mul]

def part := Y.M*power Q.B (-arc e)
theorem invertible : IsUnit Y.M := by
  have hw : ((c-1:ℝ):ℂ).re<c := by simp
  have hv : (((c-1:ℝ):ℂ)+turn).re<c := by simp [turn]
  exact isUnit_of_mul_isUnit_right (Y.deck _ hw ▸ Y.unit _ hv)
theorem units : IsUnit (part he Y Q) := (invertible Y).mul (BoundaryDisc.unit _ _)
include hi
theorem intertwines : Commute Y.M Q.B :=
  BoundaryInvariance.conjugated hi Q.labels Q.labels (invertible Y) (by rw [Q.deck];exact (Commute.refl _).pow_right e)
theorem commute_power (w:ℂ) : Commute Y.M (power Q.B w) := ((intertwines he Y hi Q).smul_right w).exp_right
theorem commutes : Commute (part he Y Q) Q.B :=
  (intertwines he Y hi Q).mul_left (BoundaryDisc.commutes _ _).symm
theorem order : part he Y Q ^ e = 1 := by
  rw [part,(commute_power he Y hi Q _).mul_pow,←power_nat,mul_neg,turn_eq he,
    ←show power Q.B turn=Y.M^e from Q.deck]
  exact neg_power _ _
theorem deck_frame {z:ℂ} (hz:z∈puncture (c/e)) :
    BoundaryDisc.frame (ramify Y he) Q.B ((rotation e).p z) =
      BoundaryDisc.frame (ramify Y he) Q.B z * part he Y Q := by
  let w := Complex.log z
  have hw : w.re<c/e := real_log hz
  have hs : (w+arc e).re<c/e := by rwa [Complex.add_re,turn_real,add_zero]
  have hh : (rotation e).p z=Complex.exp (w+arc e) := by
    rw [Complex.exp_add,Complex.exp_log hz.1,mul_comm]; rfl
  rw [hh,frame_exp _ _ Q.deck hs]
  change Y.Y (e*(w+arc e)) * power Q.B (-(w+arc e)) =
    Y.Y (e*w)*power Q.B (-w)*(Y.M*power Q.B (-arc e))
  rw [mul_add,turn_eq he,Y.deck _ (upstairs he hw),neg_add,power_add,mul_assoc,←mul_assoc Y.M,
    (commute_power he Y hi Q _).eq,mul_assoc,mul_assoc]

end d14rot

/-!
## Action of the finite part of the deck transformation on the actual limit flags
-/

section d14finite

open GeometricPeriods AlgebraicBundle AlgebraicGeometry
open HodgeWeights (Flag)
open BoundaryMixed (generic sections flagF flagW matrix Solution formal limit)
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K O)
variable {X:Schemes.Space} [Smooth X.hom] {P:Pair X} {l:ℕ} {k:ℕ→ℤ} {d:ℤ} {c:ℝ}
  (T:MixedFlags.System P l k) (D:PerversePeriods.Realization P d) (h:MixedFlags.Accepted T D)
  (J:Chart D.image.M) (a:J.ring→ₐ[ℂ] K) {B H:Flag P}
variable (G:RelativeBetti.DiscMonodromy.Germ J.ring) {Y:Solution D J G c}
  {e:ℕ} {he:0<e} {I:Set ℚ} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I)

open BoundaryMixed (actual)
abbrev symmetry := BoundaryLattice.right (part he Y Q) (units he Y Q)
variable (hi:BoundaryLattice.Separate I)
include hi
theorem rotated (B:Flag P) {z:ℂ} (hz:z∈BoundaryDisc.puncture (c/e)) :
    actual D J G Q B ((rotation e).p z) =
      BoundaryFlag.act (symmetry D J G Q) (actual D J G Q B z) := by
  rw [actual,same_parameter he,deck_frame he Y hi Q hz,BoundaryTransport.vec_product]
  rfl

theorem finite (hB:HodgeFlags.Step D.image B) :
    BoundaryFlag.act (symmetry D J G Q) (limit D J G Q B)=limit D J G Q B := by
  let A := actual D J G Q B
  let V := limit D J G Q B
  let p := rotation e
  let u := symmetry D J G Q
  have hv := BoundaryMixed.realizes_frame D J G Q hB
  have hx : BoundarySpaces.Extends A V := (hv.extends_iff V).mpr rfl
  have hm : BoundaryFlag.act u ∘ A=ᶠ[𝓝[≠] 0] A ∘ p.p :=
    Filter.Eventually.mono BoundaryDisc.near fun _ hz=>(rotated D J G Q hi B hz).symm
  have hd := BoundaryInvariance.extensions u hx hm
  exact ((p.limit _).trans (((hv.change p).extends_iff _).mp hd)).symm

def Stable :=
  (∀p,BoundaryFlag.act (symmetry D J G Q) (limit D J G Q (T.G p))=limit D J G Q (T.G p)) ∧
  (∀i,BoundaryFlag.act (symmetry D J G Q) (limit D J G Q (T.W i))=limit D J G Q (T.W i))

include h in
theorem preserved : Stable T D J G Q :=
  ⟨fun p=>finite D J G Q hi (h.filtered.step p),fun i=>finite D J G Q hi (BoundaryMixed.weight T h i)⟩

end d14finite

/-!
## The relative and limiting filtrations are stable under the finite monodromy
-/

section d14M

open GeometricPeriods AlgebraicBundle AlgebraicGeometry
open HodgeWeights (Flag)
open BoundaryMixed (generic sections flagF flagW matrix Solution formal limit)
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K O)
variable {X:Schemes.Space} [Smooth X.hom] {P:Pair X} {l:ℕ} {k:ℕ→ℤ} {d:ℤ} {c:ℝ}
  (T:MixedFlags.System P l k) (D:PerversePeriods.Realization P d) (h:MixedFlags.Accepted T D)
  (J:Chart D.image.M) (a:J.ring→ₐ[ℂ] K) {B H:Flag P}
variable (G:RelativeBetti.DiscMonodromy.Germ J.ring) {Y:Solution D J G c}
  {e:ℕ} {he:0<e} {I:Set ℚ} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I)

open BoundaryLattice (place)
theorem limit_flags {r:ℕ} {F:ℤ→BoundarySpaces.Sub K r} {W:Fin (l+1)→BoundarySpaces.Sub K r}
    (hf:BoundaryFlag.Flags F W) : BoundaryFlag.Flags (place.limit ∘ F) (place.limit ∘ W) := by
  refine BoundaryPull.preserves place.limit (fun _ _ hh=>Submodule.map_mono (Submodule.comap_mono hh)) ?_ ?_ hf
  · symm
    apply Submodule.eq_of_le_of_finrank_eq bot_le
    rw [place.rank,finrank_bot,finrank_bot]
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [place.rank,finrank_top,finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card]

include h
theorem graded : BoundaryFlag.Flags (limit D J G Q ∘ T.G) (limit D J G Q ∘ T.W) :=
  limit_flags (BoundaryMixed.flags T D J G Q h)
theorem chain : AdmissibleWeights.Chain Q.B.vecMulLinear (limit D J G Q ∘ T.W) (fun i:Fin l=>k i.val) := by
  obtain ⟨_,hw,_,_,h0,h1⟩ := graded T D h J G Q
  exact ⟨h0,h1,hw,BoundaryMixed.centers_mono T,fun i x hx=>((extends_flags T D h J G Q).2 i).2 hx⟩

theorem relative (hi:BoundaryLattice.Separate I) (hn:IsNilpotent Q.B)
    (M:ℤ→BoundarySpaces.Sub ℂ J.r)
    (hm:RelativeMonodromy.Relative Q.B.vecMulLinear (limit D J G Q ∘ T.W) (fun i:Fin l=>k i.val) M) :
    ∀p,BoundaryFlag.act (symmetry D J G Q) (M p)=M p := by
  let u := symmetry D J G Q
  let W := limit D J G Q ∘ T.W
  obtain ⟨b,hb⟩ := hn
  have ht : Q.B.vecMulLinear^b=0 := by
    rw [BoundaryTransport.vec_pow,hb]
    exact LinearMap.ext fun v=>vecMul_zero v
  have hx (x) : Q.B.vecMulLinear (u x)=u (Q.B.vecMulLinear x) := by
    change (x ᵥ* part he Y Q) ᵥ* Q.B = (x ᵥ* Q.B) ᵥ* part he Y Q
    rw [vecMul_vecMul,vecMul_vecMul,(commutes he Y hi Q).eq]
  have hw (i) (v) : u v∈W i ↔ v∈W i := by
    have hh : (W i).map u.toLinearMap=W i := (preserved T D h J G Q hi).2 i
    conv_lhs=>rw [←hh]
    rw [Submodule.mem_map_equiv,u.symm_apply_apply]
  have hm' := (AdmissibleWeights.exact_formula (chain T D h J G Q) ht M).mp hm
  rw [hm'.2]
  exact AdmissibleScalars.equivariant u hx hw _ _

end d14M

/-!
## Limiting Hodge, weight and relative monodromy filtrations
-/

section d14cert

open GeometricPeriods AlgebraicBundle AlgebraicGeometry
open HodgeWeights (Flag)
open BoundaryMixed (generic sections flagF flagW matrix Solution formal limit)
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K O)
variable {X:Schemes.Space} [Smooth X.hom] {P:Pair X} {l:ℕ} {k:ℕ→ℤ} {d:ℤ} {c:ℝ}
  (T:MixedFlags.System P l k) (D:PerversePeriods.Realization P d) (h:MixedFlags.Accepted T D)
  (J:Chart D.image.M) (a:J.ring→ₐ[ℂ] K) {B H:Flag P}
variable (G:RelativeBetti.DiscMonodromy.Germ J.ring) {Y:Solution D J G c}
  {e:ℕ} {he:0<e} {I:Set ℚ} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I)

structure Result : Prop where
  flags : BoundaryFlag.Flags (limit D J G Q ∘ T.G) (limit D J G Q ∘ T.W)
  derivative : Logarithmic T D J G Q
  weights : AdmissibleWeights.Chain Q.B.vecMulLinear (limit D J G Q ∘ T.W) (fun i:Fin l=>k i.val)
  action : BoundaryLattice.Separate I → (part he Y Q)^e=1 ∧ Commute (part he Y Q) Q.B ∧
    Stable T D J G Q ∧
    (IsNilpotent Q.B → ∀M,RelativeMonodromy.Relative Q.B.vecMulLinear (limit D J G Q ∘ T.W) (fun i:Fin l=>k i.val) M →
       ∀p,BoundaryFlag.act (symmetry D J G Q) (M p)=M p)

include h in
theorem result : Result T D J G Q :=
  ⟨graded T D h J G Q,extends_flags T D h J G Q,chain T D h J G Q,fun hi=>
    ⟨order he Y hi Q,commutes he Y hi Q,preserved T D h J G Q hi,relative T D h J G Q hi⟩⟩

def Claims : Prop := ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(l:ℕ)(k:ℕ→ℤ)
    (D:PerversePeriods.Realization P d)(T:MixedFlags.System P l k),MixedFlags.Accepted T D →
    ∀(J:Chart D.image.M),
    (∀a:J.ring→ₐ[ℂ] K,(∀p,Lowers (matrix D J a) (flagF T D J a (p+1)) (flagF T D J a p)) ∧
      (∀i,Lowers (matrix D J a) (flagW T D J a i) (flagW T D J a i))) ∧
    ∀(G:RelativeBetti.DiscMonodromy.Germ J.ring)(c:ℝ)(Y:Solution D J G c)(e:ℕ)(he:0<e)(I:Set ℚ)
      (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I),Result T D J G Q

theorem verified : Claims := fun _ _ _ _ _ _ D T h J=>
  ⟨fun a=>⟨hodge T D h J a,weight T D h J a⟩,fun G _ _ _ _ _ Q=>result T D h J G Q⟩

end d14cert

end
end SharpPeriods.BoundaryConnection
