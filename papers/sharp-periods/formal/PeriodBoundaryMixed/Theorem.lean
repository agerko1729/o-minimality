module

public import PeriodAdmissibleBetti.Pure
public import PeriodBoundaryMixed.Filtrations

@[expose] public section

/-!
# Comparing admissibility tests with actual filtrations
-/

namespace SharpPeriods.BoundaryMixed

open Set Function Filter Topology CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Testing all meromorphic points on a chart of the regular realization
-/

section d8detect

open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open HodgeWeights (Flag)
open CurveTest.DiscGerm (O K)
open BoundaryLattice (Sq place connection)
open BoundaryDensity (Modules fiber values)
open BoundarySpaces (Sub Family Realizes)
open RelativeBetti.DiscMonodromy (Germ)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
variable (T : MixedFlags.System P l k) (A : PerversePeriods.Realization P d)
variable (C : Chart A.image.M) (G : Germ C.ring)
def test := BoundaryDensity.Test (F T A C) (W T A C) C.t (C.matrix A.image.F)
abbrev covered (a : C.ring →ₐ[ℂ] K) := BoundaryDensity.Covered (F T A C) (W T A C) C.t (C.matrix A.image.F) a

theorem rational : CurveTest.Test C.t (C.matrix A.image.F) :=
  (rational_iff _).mp (IntegralTraits.rational _ A.arithmetic) C

variable (h : MixedFlags.Accepted T A)
include h
theorem criterion : test T A C ↔ ∀a,covered T A C a :=
  BoundaryDensity.detection _ _ _ _ (rational A C) (all_flags T A C h)

theorem changed (a : C.ring →ₐ[ℂ] K) (p : BoundaryPull.Change) :
    covered T A C a ↔ covered T A C (p.field.comp a) :=
  BoundaryDensity.changed _ _ _ _ (rational A C) (all_flags T A C h) a p

theorem one (a : C.ring →ₐ[ℂ] K) (v : AdmissibleBetti.Single (weights T)) :
    ∀i,flagW T A C a i=⊥ ∨ flagW T A C a i=⊤ := by
  obtain ⟨B,rfl⟩ := RelativeBetti.DiscMonodromy.models a
  intro i
  have hr := (realizes _ C B (weight T h i)).rank
  obtain ⟨z,hz⟩ := hr.exists
  change Module.finrank ℂ (atFiber _ C (B.point z) (T.W i)) = Module.finrank K (flagW T A C B.germ i) at hz
  rcases v (atPoint A.image C (B.point z)) i with hi|hi
  · left
    apply Submodule.finrank_eq_zero.mp
    rw [←hz,atFiber,show T.W i _=⊥ from hi,Submodule.map_bot,finrank_bot]
  right
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [←hz,atFiber,show T.W i _=⊤ from hi,Submodule.map_top,LinearMap.range_eq_top.mpr (read _ C _).surjective,
     finrank_top,finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card]

theorem pure (v : AdmissibleBetti.Single (weights T)) : test T A C :=
  (criterion T A C h).mpr fun a=>BoundaryPull.positive (BoundaryPull.accessible (BoundaryRegular.affine a (rational A C)))
    (all_flags T A C h a).2.1 (.inr (.inr (one T A C h a v)))

end d8detect

/-!
## Extending the given filtrations in the logarithmic frame
-/

section d8extend

open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open HodgeWeights (Flag)
open CurveTest.DiscGerm (O K)
open BoundaryLattice (Sq place connection)
open BoundaryDensity (Modules fiber values)
open BoundarySpaces (Sub Family Realizes)
open RelativeBetti.DiscMonodromy (Germ)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
open BoundaryFlag (act)
open BoundarySpaces (Extends Joint StableDimension)
variable (T : MixedFlags.System P l k) (A : PerversePeriods.Realization P d)
variable (C : Chart A.image.M) (G : Germ C.ring)
abbrev Solution (c : ℝ) := Disc.LogSolution (BoundaryRegular.equation G C.t (C.matrix A.image.F)) c
variable {c : ℝ} {Y : Solution A C G c} {e : ℕ} {he : 0<e} {I : Set ℚ}
variable (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I)

/-- Coordinates of the generic and actual subspaces in the Deligne extension. -/
def formal (B : Flag P) : Sub K C.r :=
  act Q.gauge ((BoundaryPull.power e he).space (generic A.image C G.germ B))
def actual (B : Flag P) (z : ℂ) : Sub ℂ C.r :=
  (atFiber A.image C (G.point (z^e)) B).map (BoundaryDisc.frame (BoundaryDisc.ramify Y he) Q.B z).vecMulLinear
def limit (B : Flag P) := place.limit (formal A C G Q B)

theorem realizes_frame {B : Flag P} (h : HodgeFlags.Step A.image B) :
    Realizes (formal A C G Q B) (actual A C G Q B) :=
  ((realizes _ _ _ h).change (BoundaryPull.power e he)).vec Q.rep

theorem extends_frame {B : Flag P} (h : HodgeFlags.Step A.image B) (X : Sub ℂ C.r) :
    Extends (actual A C G Q B) X ↔ X=limit A C G Q B :=
  ((realizes_frame A C G Q h).extends_iff X).trans eq_comm

def Free := BoundaryPull.Strict Q.lattice
  ((BoundaryPull.power e he).space ∘ flagF T A C G.germ)
  ((BoundaryPull.power e he).space ∘ flagW T A C G.germ)
def NoJump := ∀i p,StableDimension (actual A C G Q (T.G p)) (actual A C G Q (T.W i))
  (limit A C G Q (T.G p)) (limit A C G Q (T.W i))

theorem normal : BoundaryLattice.Normal (connection ((BoundaryPull.power e he).apply (matrix A C G.germ))) I Q.lattice :=
  Q.normal (BoundaryPull.matches_power he (BoundaryRegular.represents _ _ _))

variable (h : MixedFlags.Accepted T A)
include h
theorem flags : BoundaryFlag.Flags (formal A C G Q ∘ T.G) (formal A C G Q ∘ T.W) :=
  BoundaryPull.flags Q.gauge ((BoundaryPull.power e he).flags (all_flags T A C h G.germ))

theorem free_iff : Free T A C G Q ↔ BoundaryFlag.C1 O (formal A C G Q ∘ T.G) (formal A C G Q ∘ T.W) :=
  BoundaryPull.strict_iff Q.unit ((BoundaryPull.power e he).flags (all_flags T A C h G.germ))

theorem basis_iff : Free T A C G Q ↔ Joint (actual A C G Q ∘ T.G) (actual A C G Q ∘ T.W) :=
  (free_iff _ _ _ _ _ h).trans (BoundarySpaces.joint_iff (flags _ _ _ _ _ h)
    (fun p=>realizes_frame _ _ _ _ (h.filtered.step p)) (fun i=>realizes_frame _ _ _ _ (weight _ h i)))

theorem rank_iff : Free T A C G Q ↔ NoJump T A C G Q :=
  (free_iff _ _ _ _ _ h).trans (BoundarySpaces.no_jump (flags _ _ _ _ _ h)
    (fun p=>realizes_frame _ _ _ _ (h.filtered.step p)) (fun i=>realizes_frame _ _ _ _ (weight _ h i)))

theorem unipotent (Z : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0}) :
    covered T A C G.germ ↔ Free T A C G Z :=
  (BoundaryPull.covers (all_flags T A C h G.germ) he ⟨_,normal A C G Z⟩).trans
    (BoundaryPull.check_iff (normal A C G Z))

end d8extend

/-!
## The admissibility tests of a specified smooth mixed realization
-/

section d8test

open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open HodgeWeights (Flag)
open CurveTest.DiscGerm (O K)
open BoundaryLattice (Sq place connection)
open BoundaryDensity (Modules fiber values)
open BoundarySpaces (Sub Family Realizes)
open RelativeBetti.DiscMonodromy (Germ)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
open RelativeBetti.DiscMonodromy (Near Meromorphic)
open RelativeBetti.Monodromy (punctured)
variable (T : MixedFlags.System P l k) (A : PerversePeriods.Realization P d)
variable {c : ℝ} (f : C(punctured c,Schemes.Point S))

def C1 := ∀(J : Chart A.image.M) (G : Germ J.ring),Near f J.U G → covered T A J G.germ
abbrev C2 := AdmissibleBetti.All f (weights T) (fun i:Fin l=>k i.val)
def Passes := C1 T A f ∧ C2 T f

def Algebraic := ∀C,test T A C
def MeromorphicTest := ∀(c:ℝ)(f:C(punctured c,Schemes.Point S)),Meromorphic f → C1 T A f
def Both := ∀(c:ℝ)(f:C(punctured c,Schemes.Point S)),Meromorphic f → Passes T A f

theorem represent (U : Op S) (G : Germ (Op.ring U)) :
    ∀ᶠ b in atBot,∃f:C(punctured b,Schemes.Point S),∀z,f z=Op.point U (G.point z.val) := by
  open scoped AffineRings in
  filter_upwards [CurveTest.small G.analytic] with b hb
  have hh := (AffineRings.continuous_iff (fun z : punctured b=>G.point z)).mpr fun a=>
    continuous_iff_continuousAt.mpr fun z=>(hb z.val z.property.1 z.property.2 a).continuousAt.comp
      continuous_subtype_val.continuousAt
  exact ⟨⟨_,(Op.embedding U).continuous.comp hh⟩,fun _=>rfl⟩

variable (h : MixedFlags.Accepted T A)
include h
theorem detect : Algebraic T A ↔ MeromorphicTest T A := by
  constructor
  · exact fun ha _ _ _ C G _=>(criterion T A C h).mp (ha C) G.germ
  intro ht C
  apply (criterion T A C h).mpr
  intro a
  obtain ⟨G,rfl⟩ := RelativeBetti.DiscMonodromy.models a
  obtain ⟨c,f,hf⟩ := (represent C.U G).exists
  have hv : Near f C.U G := .of_forall fun z hz=>hf ⟨z,hz⟩
  exact ht _ _ ⟨_,_,hv⟩ C G hv

theorem combined : Both T A ↔ Algebraic T A ∧ ∀(b:ℝ)(g:C(punctured b,Schemes.Point S)),Meromorphic g → C2 T g := by
  rw [detect T A h]
  exact ⟨fun ht=>⟨fun b g e=>(ht b g e).1,fun b g e=>(ht b g e).2⟩,fun ht b g e=>⟨ht.1 b g e,ht.2 b g e⟩⟩

theorem single (hp : AdmissibleBetti.Single (weights T)) : Both T A :=
  (combined T A h).mpr ⟨fun j=>pure T A j h hp,fun _ g=>AdmissibleBetti.pure (admissibleWeights T h) hp g⟩

omit h in
theorem one_weight (E : MixedFlags.System P 1 k) (ha : MixedFlags.Accepted E A) : Both E A :=
  single E A ha (AdmissibleBetti.one (admissibleWeights E ha))

end d8test

/-!
## Comparing admissibility tests with actual filtrations
-/

section d8claims

open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open HodgeWeights (Flag)
open CurveTest.DiscGerm (O K)
open BoundaryLattice (Sq place connection)
open BoundaryDensity (Modules fiber values)
open BoundarySpaces (Sub Family Realizes)
open RelativeBetti.DiscMonodromy (Germ)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
open RelativeBetti.DiscMonodromy (Near Meromorphic)
open RelativeBetti.Monodromy (punctured)
variable (T : MixedFlags.System P l k) (A : PerversePeriods.Realization P d)

def DiscResult (C : Chart A.image.M) (G : Germ C.ring) : Prop :=
  (∀ᶠ c in atBot,Nonempty (Solution A C G c)) ∧ ∀(c:ℝ) (Y:Solution A C G c),
  (∀I,BoundaryLattice.Representatives I → Nonempty (BoundaryLattice.Chart Y I)) ∧
  (∃(e : ℕ) (he : 0<e),Nonempty (BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})) ∧
  ∀(e:ℕ) (he:0<e) (I:Set ℚ) (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I),
    BoundaryLattice.Normal (connection ((BoundaryPull.power e he).apply (matrix A C G.germ))) I Q.lattice ∧
    (∀ (B:Flag P),HodgeFlags.Step A.image B → ∀X,BoundarySpaces.Extends (actual A C G Q B) X ↔
      X=limit A C G Q B) ∧
    (Free T A C G Q ↔ BoundarySpaces.Joint (actual A C G Q ∘ T.G) (actual A C G Q ∘ T.W)) ∧
    (Free T A C G Q ↔ NoJump T A C G Q) ∧
    (I={0} → (covered T A C G.germ ↔ Free T A C G Q))

theorem disc_result (h : MixedFlags.Accepted T A) (C : Chart A.image.M) (G : Germ C.ring) : DiscResult T A C G := by
  refine ⟨BoundaryRegular.solutions _ _ _,fun c Y=>⟨fun _=>BoundaryRegular.unramified G (rational A C) Y,?_,?_⟩⟩
  · obtain ⟨e,he,hM⟩ := (BoundaryRegular.logarithmic G (rational A C) Y).2
    exact ⟨e,Nat.pos_of_ne_zero he,BoundaryRegular.unipotent G (rational A C) Y _ hM⟩
  intro e he I Q
  refine ⟨normal _ _ _ Q,fun _ hB=>extends_frame _ _ _ Q hB,basis_iff _ _ _ _ Q h,rank_iff _ _ _ _ Q h,?_⟩
  rintro rfl
  exact unipotent _ _ _ _ h Q

structure Result : Prop where
  filtrations : (∀p,HodgeFlags.Step A.image (T.G p)) ∧ (∀i,HodgeFlags.Step A.image (T.W i))
  weights : AdmissibleBetti.Weights (weights T) (fun i:Fin l=>k i.val)
  discs : ∀c (f : C(punctured c,Schemes.Point S)),Meromorphic f → ∃(C:Chart A.image.M) (G:Germ C.ring),Near f C.U G
  fibers : ∀(C:Chart A.image.M) (G:Germ C.ring),DiscResult T A C G
  criterion : Algebraic T A ↔ MeromorphicTest T A
  pure : AdmissibleBetti.Single (BoundaryMixed.weights T) → Both T A

theorem result (h : MixedFlags.Accepted T A) : Result T A :=
  ⟨⟨h.filtered.step,weight T h⟩,admissibleWeights T h,fun _ _ hf=>chart _ hf,
   disc_result T A h,detect T A h,single T A h⟩

def Claims : Prop := ∀ (S : Schemes.Space) [Smooth S.hom] (P : Pair S) (d : ℤ)
    (A : PerversePeriods.Realization P d) (l : ℕ) (k : ℕ→ℤ),
    (∀T:MixedFlags.System P l k,MixedFlags.Accepted T A → Result T A) ∧
    (∀Y:PerverseMorphisms.Flags A l k,Result (MixedLanguage.extract A Y) A) ∧
    ∀Y:PerverseMorphisms.Flags A 1 k,Both (MixedLanguage.extract A Y) A

theorem verified : Claims := fun _ _ _ _ A _ _ =>
  ⟨fun T h=>result T A h,fun Y=>result _ A (MixedLanguage.accept A Y),
    fun Y=>one_weight A _ (MixedLanguage.accept A Y)⟩

end d8claims

end
end SharpPeriods.BoundaryMixed
