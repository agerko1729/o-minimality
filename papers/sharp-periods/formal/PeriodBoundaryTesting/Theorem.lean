module

public import PeriodBoundaryTesting.Arcs

@[expose] public section

/-!
# An exact simultaneous algebraic-arc criterion for both boundary conditions
-/

namespace SharpPeriods.BoundaryTesting

open Set Filter Function Topology AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Unipotent algebraic arcs suffice for both boundary tests
-/

section d11joint

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c:ℝ}
open AlgebraicBundle (Chart)
open BoundaryMixed (Passes C1 C2 Both flagF flagW matrix)
open CurveTest.DiscGerm (O K)
variable (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
  (h : MixedFlags.Accepted T D) (J : Chart D.image.M) (γ : CurveTest.Arc J.ring c)
abbrev free (P : Submodule O (Fin J.r→K)) := BoundaryPull.Strict P (flagF T D J γ.germ) (flagW T D J γ.germ)
abbrev nil := BoundaryPull.Nil (matrix D J γ.germ)
def Unipotent := ∃P,nil D J γ P
def Arcs := ∀(J : Chart D.image.M) (c:ℝ) (γ:CurveTest.Arc J.ring c),Passes T D (algebraic J.U γ)
def Test := ∀(J : Chart D.image.M) (c:ℝ) (γ:CurveTest.Arc J.ring c),Unipotent D J γ → Passes T D (algebraic J.U γ)

theorem change : ∃(n:ℕ)(hn:0<n),Unipotent D J (ramify γ hn) := by
  obtain ⟨n,hn,P,hp⟩ := BoundaryPull.accessible (BoundaryRegular.affine γ.germ (BoundaryMixed.rational D J))
  refine ⟨n,hn,P,?_⟩
  rw [nil,BoundaryMixed.matrix,ramify_germ,BoundaryPull.Change.pulls]
  exact hp

include h
theorem unipotent {P:Submodule O (Fin J.r→K)} (hp : nil D J γ P) :
    C1 T D (algebraic J.U γ) ↔ free T D J γ P := by
  rw [BoundaryInvariance.local_test T h h J (germ γ) _ (near J.U γ),same]
  exact BoundaryPull.already (BoundaryMixed.all_flags T D J h γ.germ) hp

theorem arcs : Arcs T D ↔ Test T D := by
  refine ⟨fun v J c γ _=>v J c γ,fun v J c γ=>?_⟩
  obtain ⟨n,hn,hu⟩ := change D J γ
  have hm := v J _ _ hu
  rw [power] at hm
  exact (BoundaryInvariance.ramify T D h _ (meromorphic J.U γ) hn).2.mp hm

theorem detection : Both T D ↔ Arcs T D := by
  refine ⟨fun he J c γ=>he c _ (meromorphic J.U γ),fun ha=>?_⟩
  rw [BoundaryMixed.combined T D h]
  refine ⟨?_,(monodromy D.image (BoundaryMixed.admissibleWeights T h)).mp (fun J c γ=>(ha J c γ).2)⟩
  exact fun J c γ P hp=>(unipotent T D h J γ hp).mp (ha J c γ).1

theorem unipotent_detection : Both T D ↔ Test T D :=
  (detection T D h).trans (arcs T D h)

end d11joint

/-!
## An explicit finite interval of Hodge steps
-/

section d11range

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c:ℝ}
open AlgebraicBundle (Chart)
open BoundaryMixed (Passes C1 C2 Both flagF flagW matrix)
open CurveTest.DiscGerm (O K)
variable (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
  (h : MixedFlags.Accepted T D) (J : Chart D.image.M) (γ : CurveTest.Arc J.ring c)
def width : ℤ := (∑i,(|T.a i|+(T.n i:ℤ)))+1
def slots := Finset.Icc (-width T) (width T)

theorem bounds : 0≤width T ∧ ∀i,-width T≤T.a i ∧ T.a i+T.n i+1≤width T := by
  let f := fun i=>|T.a i|+(T.n i:ℤ)
  have ha : ∀i∈Finset.univ,0≤f i := by intros;unfold f;positivity
  change 0≤(∑i,f i)+1 ∧ _
  refine ⟨by have := Finset.sum_nonneg ha;omega,fun i=>?_⟩
  have he := Finset.single_le_sum ha (Finset.mem_univ i)
  change |T.a i|+(T.n i:ℤ) ≤ ∑i,f i at he
  have hi := le_abs_self (T.a i)
  have hj := neg_abs_le (T.a i)
  change -((∑i,f i)+1)≤_ ∧ _≤(∑i,f i)+1
  omega

include h
theorem slot (p:ℤ) : ∃q∈slots T,T.G p=T.G q := by
  obtain ⟨hx,hb⟩ := bounds T
  rcases le_total (-width T) p with h₁|h₁
  · rcases le_total p (width T) with h₂|h₂
    · exact ⟨p,Finset.mem_Icc.mpr ⟨h₁,h₂⟩,rfl⟩
    refine ⟨width T,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,funext fun x=>?_⟩
    rw [BoundaryMixed.bottom T h x (fun i=>(hb i).2.trans h₂),BoundaryMixed.bottom T h x (fun i=>(hb i).2)]
  refine ⟨-width T,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,funext fun x=>?_⟩
  rw [BoundaryMixed.top T h x (fun i=>h₁.trans (hb i).1),BoundaryMixed.top T h x (fun i=>(hb i).1)]

theorem test_slots {ι:Type} (R:ι→BoundarySpaces.Sub K J.r→Prop) :
    (∀i p,R i (flagF T D J γ.germ p)) ↔ (∀i,∀p∈slots T,R i (flagF T D J γ.germ p)) := by
  refine ⟨fun he i p _=>he i p,fun he i p=>?_⟩
  obtain ⟨q,hq,he'⟩ := slot T D h p
  have hu : flagF T D J γ.germ p = flagF T D J γ.germ q := congrArg (BoundaryMixed.generic D.image J γ.germ) he'
  rw [hu];exact he i q hq

end d11range

/-!
## Relative monodromy and the dimension test on algebraic arcs
-/

section d11criterion

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c:ℝ}
open AlgebraicBundle (Chart)
open BoundaryMixed (Passes C1 C2 Both flagF flagW matrix)
open CurveTest.DiscGerm (O K)
variable (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
  (h : MixedFlags.Accepted T D) (J : Chart D.image.M) (γ : CurveTest.Arc J.ring c)
abbrev loop (z : left c) := (AdmissibleBetti.turn z).map (algebraic J.U γ).continuous
def FiniteOn (U : BoundaryLattice.Sq K J.r) (hu:IsUnit U) (z:left c) :=
  let s := fun L=>BoundaryLattice.place.limit (BoundaryFlag.act (BoundaryLattice.right U hu) L)
  let F := flagF T D J γ.germ
  let W := flagW T D J γ.germ
  (∀i,∀p∈slots T,Module.finrank ℂ ↥(s (F p) ⊓ s (W i)) = Module.finrank K ↥(F p ⊓ W i)) ∧
    AdmissibleBetti.Test (loop D J γ z) (BoundaryMixed.weights T) (fun i:Fin l=>k i.val)
def FiniteTest := ∀(J:Chart D.image.M) (c:ℝ) (γ:CurveTest.Arc J.ring c) (U:BoundaryLattice.Sq K J.r) (hu:IsUnit U),
  nil D J γ (BoundaryLattice.domain U) → ∀z,FiniteOn T D J γ U hu z

theorem deck (F : Disc.LogSolution (γ.matrix J.t (J.matrix D.image.F)) c) :
    Unipotent D J γ ↔ (F.M-1)^J.r=0 := by
  refine ⟨fun ⟨_,hp⟩=>BoundaryPull.unipotent F (BoundaryLattice.pulls _ _ γ) hp,fun hM=>?_⟩
  have he := BoundaryDisc.controlled γ F (BoundaryMixed.rational D J).stable
  obtain ⟨Q⟩ := BoundaryLattice.zero_chart he ⟨_,hM⟩
  exact ⟨_,Q.normal (BoundaryLattice.pulls _ _ γ)⟩

include h
theorem finite_iff {U:BoundaryLattice.Sq K J.r} (hu:IsUnit U)
    (hn : nil D J γ (BoundaryLattice.domain U)) (z:left c) :
    Passes T D (algebraic J.U γ) ↔ FiniteOn T D J γ U hu z := by
  let s := fun L=>BoundaryLattice.place.limit (BoundaryFlag.act (BoundaryLattice.right U hu) L)
  let W := flagW T D J γ.germ
  have ht := test_slots T D h J γ (fun i L=>Module.finrank ℂ ↥(s L ⊓ s (W i)) = Module.finrank K ↥(L ⊓ W i))
  exact and_congr ((unipotent T D h J γ hn).trans
    ((BoundaryDensity.strictly _ _ hu (BoundaryMixed.all_flags T D J h γ.germ)).trans ht))
    (AdmissibleBetti.generator _ (BoundaryMixed.admissibleWeights T h) (meromorphic J.U γ) z)

theorem finite_test : Both T D ↔ FiniteTest T D := by
  rw [unipotent_detection T D h]
  refine ⟨fun a J c γ U hu hn z=>(finite_iff T D h J γ hu hn z).mp (a J _ γ ⟨_,hn⟩),?_⟩
  rintro a J c γ ⟨P,hp⟩
  obtain ⟨U,_,hu,_,_,rfl⟩ := BoundaryPull.normal_frame BoundaryLattice.zero_separate hp
  let z : left c := ⟨↑(c-1),show c-1<c by linarith⟩
  exact (finite_iff T D h J γ hu hp z).mpr (a J c γ U hu hp z)

end d11criterion

/-!
## An exact simultaneous algebraic-arc criterion for both boundary conditions
-/

section d11claims

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c:ℝ}
open AlgebraicBundle (Chart)
open BoundaryMixed (Passes C1 C2 Both flagF flagW matrix)
open CurveTest.DiscGerm (O K)
variable (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
  (h : MixedFlags.Accepted T D) (J : Chart D.image.M) (γ : CurveTest.Arc J.ring c)
structure Result : Prop where
  joint : Both T D ↔ Arcs T D
  unipotent : Both T D ↔ Test T D
  finite : Both T D ↔ FiniteTest T D
  deck : ∀(J : Chart D.image.M) (c : ℝ) (γ : CurveTest.Arc J.ring c)
    (Y : Disc.LogSolution (γ.matrix J.t (J.matrix D.image.F)) c),Unipotent D J γ ↔ (Y.M-1)^J.r=0
  instance_test : ∀(J : Chart D.image.M) (c : ℝ) (γ : CurveTest.Arc J.ring c)
    (U:BoundaryLattice.Sq K J.r) (hu:IsUnit U),nil D J γ (BoundaryLattice.domain U) → ∀z,
      Passes T D (algebraic J.U γ) ↔ FiniteOn T D J γ U hu z
  representative : ∀p,∃q∈slots T,T.G p=T.G q

include h in
theorem result : Result T D :=
  ⟨detection T D h,unipotent_detection T D h,finite_test T D h,fun J _ γ=>deck D J γ,
    fun J _ γ _=>finite_iff T D h J γ,slot T D h⟩

def Claims : Prop :=
  ∀(X:Schemes.Space) [Smooth X.hom] (P:Pair X) (d:ℤ) (D E:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ), (∀T:MixedFlags.System P l k,MixedFlags.Accepted T D →
      Result T D ∧ (Both T E ↔ FiniteTest T D)) ∧
      ∀Y:PerverseMorphisms.Flags D l k,Result (MixedLanguage.extract D Y) D ∧
        (Both (MixedLanguage.extract D Y) E ↔ FiniteTest (MixedLanguage.extract D Y) D)

theorem verified : Claims := by
  intro X _ P d D E l k
  have q (T:MixedFlags.System P l k) (h:MixedFlags.Accepted T D) :=
    And.intro (result T D h) ((BoundaryInvariance.both T ((MixedLanguage.equivalent T D E).mp h) h).trans (finite_test T D h))
  exact ⟨q,fun Y=>q _ (MixedLanguage.accept D Y)⟩

end d11claims

end
end SharpPeriods.BoundaryTesting
