module

public import PeriodBoundaryCyclic.Theorem
public import PeriodBoundaryTesting.Theorem

@[expose] public section

/-!
# The boundary criterion for actual mixed filtrations and a fixed Deligne convention
-/

namespace SharpPeriods.BoundaryExtension

open Set Filter Function Topology AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Monodromy frames and the half-open residue intervals
-/

section d13window

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c b:ℝ}
open AlgebraicBundle (Chart)
open BoundaryMixed (Passes C1 C2 Both flagF flagW matrix Solution Free NoJump covered)
open CurveTest.DiscGerm (O K)
variable (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
  (h : MixedFlags.Accepted T D) (J : Chart D.image.M) (G : Germ J.ring) (Y : Solution D J G c)
  {e:ℕ} (he:0<e) {I:Set ℚ}
inductive Window : Set ℚ→Prop
  | left (a:ℚ) : Window (Ico a (a+1))
  | right (a:ℚ) : Window (Ioc a (a+1))

theorem Window.representatives (hi:Window I) : BoundaryLattice.Representatives I := by
  cases hi with
  | left a=>exact BoundaryLattice.represents_left a
  | right a=>exact BoundaryLattice.represents_right a
theorem Window.separate (hi:Window I) : BoundaryLattice.Separate I := by
  cases hi with
  | left a=>exact BoundaryLattice.left_closed a
  | right a=>exact BoundaryLattice.right_closed a
theorem Window.freeness {r:ℕ} (hi:Window I) {A:BoundaryLattice.Sq K r}
    {F:ℤ→BoundarySpaces.Sub K r} {W:Fin (l+1)→BoundarySpaces.Sub K r}
    (g:BoundaryFlag.Flags F W) (hc:BoundaryPull.Covered A F W) : BoundaryCyclic.Interval A F W I := by
  cases hi with
  | left a=>exact (BoundaryCyclic.interval g hc a).1
  | right a=>exact (BoundaryCyclic.interval g hc a).2

abbrev Normalized (I:Set ℚ) := BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I
theorem exists_unique (hi:Window I) : Nonempty (Unique (Normalized D J G Y he I)) := by
  let p := BoundaryPull.power e he
  have hg := BoundaryRegular.affine (p.field.comp G.germ) (BoundaryMixed.rational D J)
  rw [p.pulls] at hg
  obtain ⟨hc,ht⟩ := BoundaryRegular.controlled (BoundaryDisc.ramify Y he)
    (BoundaryPull.matches_power he (BoundaryRegular.represents _ _ _)) hg
  obtain ⟨Q,_⟩ := BoundaryLattice.unramified hi.representatives hc ht
  exact ⟨⟨⟨Q⟩,fun R=>BoundaryLattice.Chart.same hi.separate R Q⟩⟩

abbrev exactInterval (I:Set ℚ) :=
  BoundaryCyclic.Interval ((BoundaryPull.power e he).apply (matrix D J G.germ))
    ((BoundaryPull.power e he).space ∘ flagF T D J G.germ) ((BoundaryPull.power e he).space ∘ flagW T D J G.germ) I

theorem exact_free (hi:Window I) (Q:Normalized D J G Y he I) :
    exactInterval T D J G he I ↔ Free T D J G Q :=
  BoundaryCyclic.interval_iff hi.separate (BoundaryMixed.normal D J G Q)

include h in
theorem free (hi:Window I) (hc:covered T D J G.germ) (Q:Normalized D J G Y he I) : Free T D J G Q := by
  have hg := BoundaryMixed.all_flags T D J h G.germ
  have ha := BoundaryPull.accessible (BoundaryRegular.affine G.germ (BoundaryMixed.rational D J))
  have hn := (BoundaryPull.invariant ha hg (BoundaryPull.power e he)).mp hc
  exact (exact_free T D J G Y he hi Q).mp (hi.freeness ((BoundaryPull.power e he).flags hg) hn)

end d13window

/-!
## No-jump on the unramified Deligne extensions
-/

section d13local

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c b:ℝ}
open AlgebraicBundle (Chart)
open BoundaryMixed (Passes C1 C2 Both flagF flagW matrix Solution Free NoJump covered)
open CurveTest.DiscGerm (O K)
variable (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
  (h : MixedFlags.Accepted T D) (J : Chart D.image.M) (G : Germ J.ring) (Y : Solution D J G c)
  {e:ℕ} (he:0<e) {I:Set ℚ}
def Boundary (I:Set ℚ) := ∀Q:Normalized D J G Y he I,NoJump T D J G Q
include h
theorem boundary (hi:Window I) : Boundary T D J G Y he I ↔ exactInterval T D J G he I := by
  obtain ⟨⟨⟨Q⟩,_⟩⟩ := exists_unique D J G Y he hi
  exact ⟨fun hv=>(exact_free T D J G Y he hi Q).mpr ((BoundaryMixed.rank_iff _ _ _ _ _ h).mpr (hv Q)),
    fun hv R=>(BoundaryMixed.rank_iff _ _ _ _ _ h).mp ((exact_free T D J G Y he hi R).mp hv)⟩

theorem original : covered T D J G.germ ↔ ∀a:ℚ,Boundary T D J G Y he (Ico a (a+1)) := by
  have hg := BoundaryMixed.all_flags T D J h G.germ
  have ha := BoundaryPull.accessible (BoundaryRegular.affine G.germ (BoundaryMixed.rational D J))
  exact (BoundaryPull.invariant ha hg (BoundaryPull.power e he)).trans
    ((BoundaryCyclic.all ((BoundaryPull.power e he).flags hg)).trans
      (forall_congr' fun a=>(boundary T D h J G Y he (.left a)).symm))

theorem centered (hi:Window I) (hz:0∈I) (hn:IsNilpotent (Y.M^e-1)) :
    covered T D J G.germ ↔ Boundary T D J G Y he I := by
  obtain ⟨Q⟩ := BoundaryRegular.unipotent G (BoundaryMixed.rational D J) Y he hn
  have hg := BoundaryMixed.normal D J G Q
  have hh : BoundaryLattice.Normal (BoundaryLattice.connection ((BoundaryPull.power e he).apply (matrix D J G.germ))) I Q.lattice :=
    ⟨hg.finite,hg.full,hg.tame.mono (singleton_subset_iff.mpr hz)⟩
  rw [boundary T D h J G Y he hi,exactInterval,BoundaryCyclic.interval_iff hi.separate hh]
  exact BoundaryMixed.unipotent T D J G h Q

variable (f:C(punctured b,Schemes.Point X)) (hn:Near f J.U G)
include hn
theorem on_disc : C1 T D f ↔ ∀a:ℚ,Boundary T D J G Y (e:=1) one_pos (Ico a (a+1)) :=
  (BoundaryInvariance.local_test T h h J G f hn).trans (original T D h J G Y one_pos)
theorem on_cover (hi:Window I) (hz:0∈I) (hm:IsNilpotent (Y.M^e-1)) :
    C1 T D f ↔ Boundary T D J G Y he I :=
  (BoundaryInvariance.local_test T h h J G f hn).trans (centered T D h J G Y he hi hz hm)

end d13local

/-!
## One fixed residue interval for the universal boundary tests
-/

section d13fixed

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c b:ℝ}
open AlgebraicBundle (Chart)
open BoundaryMixed (Passes C1 C2 Both flagF flagW matrix Solution Free NoJump covered)
open CurveTest.DiscGerm (O K)
variable (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
  (h : MixedFlags.Accepted T D) (J : Chart D.image.M) (G : Germ J.ring) (Y : Solution D J G c)
  {e:ℕ} (he:0<e) {I:Set ℚ}
def Compatible (I:Set ℚ) (f:C(punctured b,Schemes.Point X)) :=
  ∀(J:Chart D.image.M)(G:Germ J.ring),Near f J.U G→
    ∀(c:ℝ)(Y:Solution D J G c),Boundary T D J G Y (e:=1) one_pos I
def All (I:Set ℚ) := ∀(b:ℝ)(f:C(punctured b,Schemes.Point X)),Meromorphic f→Compatible T D I f
def Tests (I:Set ℚ) := ∀(b:ℝ)(f:C(punctured b,Schemes.Point X)),Meromorphic f→Compatible T D I f ∧ C2 T f

variable (hi:Window I) (hz:0∈I) (γ:CurveTest.Arc J.ring b)
include h hi
theorem compatible {f:C(punctured b,Schemes.Point X)} (hc:C1 T D f) : Compatible T D I f := by
  intro J G hn c Y Q
  exact (BoundaryMixed.rank_iff _ _ _ _ _ h).mp (free T D h J G Y one_pos hi (hc J G hn) Q)

include hz
theorem algebraic_arc (hp:BoundaryTesting.Unipotent D J γ)
    (hv:Compatible T D I (algebraic J.U γ)) : C1 T D (algebraic J.U γ) := by
  let G := BoundaryTesting.germ γ
  obtain ⟨c,⟨Y⟩⟩ := (BoundaryRegular.solutions G J.t (J.matrix D.image.F)).exists
  have hn := BoundaryTesting.near J.U γ
  have hg := hv J G hn c Y
  obtain ⟨Q,hQ⟩ := hp
  have hq : BoundaryPull.Nil (matrix D J G.germ) Q := by
    rwa [BoundaryTesting.same]
  have hu : IsNilpotent (Y.M^1-1) := by
    rw [pow_one]
    exact ⟨J.r,BoundaryPull.unipotent Y (BoundaryRegular.represents _ _ _) hq⟩
  exact (on_cover T D h J G Y one_pos _ hn hi hz hu).mpr hg

theorem every : All T D I ↔ BoundaryMixed.MeromorphicTest T D := by
  refine ⟨fun hv=> (BoundaryMixed.detect T D h).mp ?_,fun hc c f hf=>compatible T D h hi (hc c f hf)⟩
  intro J c γ Q hq
  have hk := algebraic_arc T D h J hi hz γ ⟨Q,hq⟩ (hv _ _ (BoundaryTesting.meromorphic J.U γ))
  exact (BoundaryTesting.unipotent T D h J γ hq).mp hk

theorem both : Tests T D I ↔ Both T D := by
  constructor
  · intro v
    have hh := (every T D h hi hz).mp (fun c f hf=>(v c f hf).1)
    exact fun c f hf=>⟨hh c f hf,(v c f hf).2⟩
  exact fun v c f hf=>⟨compatible T D h hi (v c f hf).1,(v c f hf).2⟩

end d13fixed

/-!
## The boundary criterion for actual mixed filtrations and a fixed Deligne convention
-/

section d13claim

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c b:ℝ}
open AlgebraicBundle (Chart)
open BoundaryMixed (Passes C1 C2 Both flagF flagW matrix Solution Free NoJump covered)
open CurveTest.DiscGerm (O K)
variable (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
  (h : MixedFlags.Accepted T D) (J : Chart D.image.M) (G : Germ J.ring) (Y : Solution D J G c)
  {e:ℕ} (he:0<e) {I:Set ℚ}
def DiscResult (f:C(punctured b,Schemes.Point X)) :=
  (C1 T D f ↔ ∀a:ℚ,Boundary T D J G Y (e:=1) one_pos (Ico a (a+1))) ∧
  ∀(I:Set ℚ),Window I→∀(e:ℕ)(he:0<e),Nonempty (Unique (Normalized D J G Y he I)) ∧
    (0∈I → IsNilpotent (Y.M^e-1) → (C1 T D f ↔ Boundary T D J G Y he I)) ∧
    (C1 T D f → ∀Q:Normalized D J G Y he I,Free T D J G Q ∧ NoJump T D J G Q ∧
      BoundarySpaces.Joint (BoundaryMixed.actual D J G Q ∘ T.G) (BoundaryMixed.actual D J G Q ∘ T.W))

structure Result : Prop where
  localTest : ∀(b:ℝ)(f:C(punctured b,Schemes.Point X))(J:Chart D.image.M)(G:Germ J.ring),Near f J.U G →
    ∀(c:ℝ)(Y:Solution D J G c),DiscResult T D J G Y f
  universal : ∀I,Window I→0∈I→(All T D I ↔ BoundaryMixed.MeromorphicTest T D) ∧
    (Tests T D I ↔ Both T D)
  finite : ∀I,Window I→0∈I→∀E:PerversePeriods.Realization P d,
    Tests T E I ↔ BoundaryTesting.FiniteTest T D

include h in
theorem result : Result T D := by
  refine ⟨?_,fun I hi hz=>⟨every T D h hi hz,both T D h hi hz⟩,?_⟩
  · intro b f J G hn c Y
    refine ⟨on_disc T D h J G Y f hn,fun I hi e he=>⟨exists_unique D J G Y he hi,?_,?_⟩⟩
    · exact fun hz hm=>on_cover T D h J G Y he f hn hi hz hm
    intro hc Q
    have hg := free T D h J G Y he hi (hc J G hn) Q
    exact ⟨hg,(BoundaryMixed.rank_iff T D J G Q h).mp hg,(BoundaryMixed.basis_iff T D J G Q h).mp hg⟩
  intro I hi hz E
  have he := (MixedLanguage.equivalent T D E).mp h
  rw [both T E he hi hz,BoundaryInvariance.both T he h,BoundaryTesting.finite_test T D h]

def Claims : Prop := ∀(X:Schemes.Space) [Smooth X.hom] (P:Pair X) (d:ℤ)
    (D:PerversePeriods.Realization P d) (l:ℕ)(k:ℕ→ℤ),
    (∀T:MixedFlags.System P l k,MixedFlags.Accepted T D→Result T D) ∧
    ∀Y:PerverseMorphisms.Flags D l k,Result (MixedLanguage.extract D Y) D

theorem verified : Claims := fun _ _ _ _ D _ _=>
  ⟨fun T h=>result T D h,fun Y=>result _ D (MixedLanguage.accept D Y)⟩

end d13claim

end
end SharpPeriods.BoundaryExtension
