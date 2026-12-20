module

public import PeriodAdmissibleBetti.Analytic
public import PeriodBoundaryInvariance.Charts

@[expose] public section

/-!
# The two tests on a single Deligne lattice of any regular realization
-/

namespace SharpPeriods.BoundaryInvariance

open Set Function Filter Topology Matrix

set_option autoImplicit false

noncomputable section

/-!
## Admissibility tests after changing parameter or decreasing the radius
-/

section d10change

open AlgebraicGeometry GeometricPeriods
open BoundaryTransport (Tube Wide)
open RelativeBetti.DiscMonodromy (Near Germ Meromorphic)
open RelativeBetti.Monodromy (punctured)
open scoped Classical AlgebraicGeometry Schemes
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d d' : ℤ} {l : ℕ} {k : ℕ→ℤ} {c:ℝ}
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization P d'}
open scoped CurveTest CurveTest.DiscGerm
open BoundaryMixed (Passes)
open AlgebraicBundle (Op)
variable (p : BoundaryPull.Change)
def change {R:Type} [CommRing R] [Algebra ℂ R] (G:Germ R) : Germ R :=
  ⟨G.point ∘ p.p,fun a=>(p.rep (G.germ_rep a)).meromorphic⟩

theorem changed {R:Type} [CommRing R] [Algebra ℂ R] (G:Germ R) :
    (change p G).germ=p.field.comp G.germ :=
  AlgHom.ext fun a=>((change p G).germ_rep a).unique (p.rep (G.germ_rep a))

variable {b c:ℝ} (f : C(punctured c,Schemes.Point X)) (a : C(punctured b,punctured c))
  (T : MixedFlags.System P l k) (h : MixedFlags.Accepted T D) (v : Meromorphic f)
omit [Smooth X.hom] in
theorem near {U:Op X} {G:Germ (Op.ring U)} (hv : Near f U G) (e : ∀z,(a z).val=p.p z.val) :
    Near (f.comp a) U (change p G) := by
  filter_upwards [p.tendsto.eventually hv] with z hz hd
  have he := e ⟨z,hd⟩
  have hi : p.p z ∈ punctured c := he ▸ (a ⟨z,hd⟩).property
  exact (congrArg f (Subtype.ext he)).trans (hz hi)

include h v
theorem substituted (e : ∀z,(a z).val=p.p z.val) :
    Meromorphic (f.comp a) ∧ (BoundaryMixed.C1 T D (f.comp a) ↔ BoundaryMixed.C1 T D f) := by
  obtain ⟨J,B,hb⟩ := BoundaryMixed.chart D.image v
  have hu := near p f a hb e
  refine ⟨⟨_,_,hu⟩,?_⟩
  rw [local_test T h h _ _ _ hu,local_test T h h _ _ _ hb,changed]
  exact (BoundaryMixed.changed T D J h B.germ p).symm

theorem shrink (hb:b≤c) : Meromorphic (f.comp (RelativeBetti.DiscMonodromy.widen hb)) ∧
    (Passes T D (f.comp (RelativeBetti.DiscMonodromy.widen hb)) ↔ Passes T D f) := by
  obtain ⟨hm,he⟩ := substituted (BoundaryPull.power 1 one_pos) f (RelativeBetti.DiscMonodromy.widen hb)
    T h v (fun _=>(pow_one _).symm)
  exact ⟨hm,and_congr he (AdmissibleBetti.shrink f (BoundaryMixed.admissibleWeights T h) v hb)⟩

theorem analytic {g : ℂ→ℂ} (hg : AnalyticAt ℂ g 0) (hz:g 0=0) (hn:¬∀ᶠz in 𝓝 (0:ℂ),g z=0) :
    ∀ᶠ b in atBot,∃! a:C(punctured b,punctured c),(∀z,(a z).val=g z.val) ∧
      Meromorphic (f.comp a) ∧ (Passes T D (f.comp a) ↔ Passes T D f) := by
  have hh := AdmissibleBetti.analytic f (BoundaryMixed.admissibleWeights T h) v hg hz hn
  filter_upwards [hh] with b hb
  obtain ⟨a,⟨ha,he⟩,_⟩ := hb
  have hv : ∀ᶠz in 𝓝[≠] (0:ℂ),g z≠0 := by
    filter_upwards [BoundaryDisc.near (c:=b)] with z hy
    exact (ha ⟨z,hy⟩).symm.trans_ne (a ⟨z,hy⟩).property.1
  obtain ⟨hm,hd⟩ := substituted ⟨g,hg,hz,hv⟩ f a T h v ha
  exact ⟨a,⟨ha,hm,and_congr hd he⟩,fun _ hb=>ContinuousMap.ext fun z=>Subtype.ext ((hb.1 z).trans (ha z).symm)⟩

end d10change

/-!
## Testing a puncture through any locally closed immersion
-/

section d10germ

open AlgebraicGeometry GeometricPeriods
open BoundaryTransport (Tube Wide)
open RelativeBetti.DiscMonodromy (Near Germ Meromorphic)
open RelativeBetti.Monodromy (punctured)
open scoped Classical AlgebraicGeometry Schemes
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d d' : ℤ} {l : ℕ} {k : ℕ→ℤ} {c:ℝ}
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization P d'}
open CategoryTheory
open BoundaryMixed (Passes)
open RelativeBetti.DiscMonodromy (GoodLift Visits)
variable (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
  {B : Schemes.Space} (i : X ⟶ B) [IsImmersion i.left] (g : ℂ→Schemes.Point B)

def AtGerm := ∀ c (f : C(punctured c,Schemes.Point X)),GoodLift g i c f → Passes T D f

variable (hd : MixedFlags.Accepted T D) {f : C(punctured c,Schemes.Point X)}
include hd

theorem atGerm (v : GoodLift g i c f) : AtGerm T D i g ↔ Passes T D f := by
  refine ⟨fun h=>h _ _ v,fun h b a hv=>?_⟩
  rcases le_total b c with e|e
  · rw [AdmissibleBetti.restriction i g v hv e]
    exact (shrink f T hd v.2.1 e).2.mpr h
  rw [AdmissibleBetti.restriction i g hv v e] at h
  exact (shrink a T hd hv.2.1 e).2.mp h

theorem boundary [LocallyOfFiniteType B.hom] (a : HodgeComparison.Curve g 0) (v : Visits g i) :
    ∀ᶠc in atBot,∃! f,GoodLift g i c f ∧ (AtGerm T D i g ↔ Passes T D f) := by
  filter_upwards [RelativeBetti.DiscMonodromy.boundary g i a v] with c hc
  obtain ⟨f,h,h'⟩ := hc
  exact ⟨f,⟨h,atGerm T D i g hd h⟩,fun _ t=>h' _ t.1⟩

omit [IsImmersion i.left] in
theorem ramify (f : C(punctured c,Schemes.Point X)) (v : Meromorphic f) {m : ℕ} (hm : 0<m) :
    Meromorphic (f.comp (AdmissibleBetti.power c hm)) ∧
      (Passes T D (f.comp (AdmissibleBetti.power c hm)) ↔ Passes T D f) := by
  obtain ⟨hg,he⟩ := substituted (BoundaryPull.power m hm) f (AdmissibleBetti.power c hm) T hd v (fun _=>rfl)
  exact ⟨hg,and_congr he (AdmissibleBetti.ramify f (BoundaryMixed.admissibleWeights T hd) v hm)⟩

end d10germ

/-!
## The two tests on a single Deligne lattice of any regular realization
-/

section d10local

open AlgebraicGeometry GeometricPeriods
open BoundaryTransport (Tube Wide)
open RelativeBetti.DiscMonodromy (Near Germ Meromorphic)
open RelativeBetti.Monodromy (punctured)
open scoped Classical AlgebraicGeometry Schemes
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d d' : ℤ} {l : ℕ} {k : ℕ→ℤ} {c:ℝ}
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization P d'}
open BoundaryMixed (Passes)
open BoundaryTransport (R)
variable (T : MixedFlags.System P l k) (hd : MixedFlags.Accepted T D) (hg : MixedFlags.Accepted T E)
    (f : C(punctured c,Schemes.Point X)) {b:ℝ} (u:Frame D b)
    {e:ℕ} {he:0<e} (Q:u.Chart he {0})

def AtFiber := u.Free T Q ∧ ∃!M,R D u.C u.A u.Y T Q M
include hd hg in
theorem local_iff (hv : Near f u.C.U u.A.toGerm) :
    Passes T E f ↔ AtFiber T u Q :=
  and_congr ((local_test T hd hg _ _ f hv).trans (BoundaryMixed.unipotent _ _ _ _ hd Q))
    (BoundaryTransport.all D u.C u.A u.Y T hd Q f hv).2

theorem exists_chart (h : Meromorphic f) : ∀ᶠ b in atBot,∃v:Frame D b,
    Near f v.C.U v.A.toGerm ∧ Nonempty (v.Chart (RelativeBetti.Monodromy.positive v.r) {0}) := by
  obtain ⟨J,B,hb⟩ := BoundaryMixed.chart D.image h
  filter_upwards [CurveTest.small B.analytic,BoundaryRegular.solutions B J.t (J.matrix D.image.F)] with c hc hs
  let v : Frame D c := ⟨J,⟨B,hc⟩,hs.some⟩
  exact ⟨v,hb,v.uniform⟩

include hd hg in
theorem one_chart (h : Meromorphic f) :
    Passes T E f ↔ ∃(a:ℝ) (v:Frame D a) (J:v.Chart (RelativeBetti.Monodromy.positive v.r) {0}),
      Near f v.C.U v.A.toGerm ∧ AtFiber T v J := by
  constructor
  · intro hh
    obtain ⟨_,v,hv,⟨J⟩⟩ := (exists_chart (D:=D) f h).exists
    exact ⟨_,v,J,hv,(local_iff T hd hg f v J hv).mp hh⟩
  rintro ⟨_,v,J,hv,he'⟩
  exact (local_iff T hd hg f v J hv).mpr he'

open CategoryTheory
structure Result (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d)
    (E : PerversePeriods.Realization P d') : Prop where
  equiv : BoundaryMixed.Both T D ↔ BoundaryMixed.Both T E
  chart : ∀ (c:ℝ) (f:C(punctured c,Schemes.Point X)) (b:ℝ) (v:Frame D b) (e:ℕ) (he:0<e) (Q:v.Chart he {0}),
    Near f v.C.U v.A.toGerm → (Passes T E f ↔ AtFiber T v Q)
  single : ∀ (c:ℝ) (f:C(punctured c,Schemes.Point X)),Meromorphic f →
    (Passes T E f ↔ ∃(a:ℝ) (v:Frame D a) (J:v.Chart (RelativeBetti.Monodromy.positive v.r) {0}),
      Near f v.C.U v.A.toGerm ∧ AtFiber T v J)
  reparametrize : ∀ (c:ℝ) (f:C(punctured c,Schemes.Point X)),Meromorphic f → ∀g:ℂ→ℂ,
    AnalyticAt ℂ g 0 → g 0=0 → (¬∀ᶠz in 𝓝 (0:ℂ),g z=0) →
    ∀ᶠ b in atBot,∃! a:C(punctured b,punctured c),(∀z,(a z).val=g z.val) ∧
      Meromorphic (f.comp a) ∧ (Passes T D (f.comp a) ↔ Passes T D f)
  immersion : ∀(B : Schemes.Space) [LocallyOfFiniteType B.hom] (i : X ⟶ B) [IsImmersion i.left]
    (g : ℂ→Schemes.Point B), HodgeComparison.Curve g 0 → RelativeBetti.DiscMonodromy.Visits g i →
    ∀ᶠb in atBot,∃! f,RelativeBetti.DiscMonodromy.GoodLift g i b f ∧ (AtGerm T D i g ↔ Passes T D f)

include hd hg in
theorem result : Result T D E :=
  ⟨both T hd hg, fun _ f _ v _ _ Q=>local_iff T hd hg f v Q,fun _ f=>one_chart T hd hg f,
    fun _ f hv _=>analytic f T hd hv,fun _ _ i _ g=>boundary T D i g hd⟩

def Claims : Prop :=
  ∀(X:Schemes.Space) [Smooth X.hom] (P:Pair X) (d:ℤ) (D E:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ), (∀T:MixedFlags.System P l k,MixedFlags.Accepted T D → Result T D E) ∧
      ∀Y:PerverseMorphisms.Flags D l k,Result (MixedLanguage.extract D Y) D E

theorem verified : Claims := by
  intro X _ P d D E l k
  have q (T:MixedFlags.System P l k) (h:MixedFlags.Accepted T D) := result T h ((MixedLanguage.equivalent T D E).mp h)
  exact ⟨q,fun Y=>q _ (MixedLanguage.accept D Y)⟩

end d10local

end
end SharpPeriods.BoundaryInvariance
