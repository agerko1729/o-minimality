module

public import PeriodPureLocal
public import PeriodRelativeBettiBaseChange.Diagonal

@[expose] public section

/-! # Conformal transitions between local algebraic coordinates -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureCharts
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open scoped AffineRings Schemes
variable {X:Space} {R S J:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Fintype J]

abbrev Chart (X:Space) := PureSurface.Chart (Point X)

def Models (u:affine R⟶X) (r:R) (c:Chart X) (v:ℂ→Character R) :=
    ∀z∈c.source,applyAt u (v z)=c z ∧ v z r=z ∧ ∀a, AnalyticAt ℂ (fun w=>v w a) z

def Valid (c:Chart X) := ∃(R:Type) (_:CommRing R) (_:Algebra ℂ R)
    (u:affine R⟶X) (_:IsOpenImmersion u.left) (r:R) (v:ℂ→Character R), Models u r c v

theorem rational (u:affine R⟶X) (t:affine S⟶X) [IsOpenImmersion t.left] (s:S)
    (x:Character R) (h:applyAt u x∈range (applyAt t)) :
    ∃d a:R,∃k:ℕ,x d≠0 ∧ ∀(y:Character R)(w:Character S),y d≠0 →
      applyAt u y=applyAt t w → w s=y a/(y d)^k := by
  obtain ⟨w,hw⟩:=h
  obtain ⟨d,hd,hx⟩:=(range_iff u t x).mp ⟨specMap w,hw⟩
  let p:=Schemes.restrict u t d hd
  obtain ⟨k,a,ha⟩ := Schemes.fraction d (algebraMapOf p s)
  refine ⟨d,a,k,hx,fun y v hy hv=>?_⟩
  let z:window d:=⟨y,hy⟩
  have e:(Schemes.extend d z).comp (algebraMapOf p)=v:=by
    apply spec_inj
    rw [←affine_apply]
    exact along_inj t ((restrict_at u t hd z).trans hv)
  rw [←e]
  exact (eq_div_iff (pow_ne_zero _ hy)).mpr (ha z)

theorem transition {c d:Chart X} (hc:Valid c) (hd:Valid d) {z:ℂ} (h:z∈PureSurface.domain c d) :
    AnalyticAt ℂ (PureSurface.trans c d) z := by
  obtain ⟨R,_,_,u,_,r,v,hv⟩:=hc
  obtain ⟨S,_,_,t,_,s,w,hw⟩:=hd
  let f:=PureSurface.trans c d
  have e (x:ℂ) (hx:x∈PureSurface.domain c d) : applyAt u (v x)=applyAt t (w (f x)) :=
    (hv x hx.1).1.trans ((PureSurface.same hx).symm.trans (hw _ (PureSurface.next hx)).1.symm)
  obtain ⟨b,a,k,hn,ek⟩:=rational u t s (v z) ⟨_,(e z h).symm⟩
  have v' := (hv z h.1).2.2
  refine ((v' a).div ((v' b).pow k) (pow_ne_zero k hn)).congr ?_
  filter_upwards [f.open_source.mem_nhds h,(v' b).continuousAt.eventually_ne hn] with y hy hb
  exact (ek (v y) (w (f y)) hb (e _ hy)).symm.trans (hw _ (PureSurface.next hy)).2.1

def Algebraic (D:PureDisk.Atlas (DeligneCech.points X)) := ∀x,Valid (D.chart x)

theorem compare {C D:PureDisk.Atlas (DeligneCech.points X)} (h:Algebraic C) (t:Algebraic D) :
    PureDisk.periods C=PureDisk.periods D := by
  have k (A B:PureDisk.Atlas (DeligneCech.points X)) (p:Algebraic A) (s:Algebraic B) :
      PureDisk.periods A≤PureDisk.periods B := by
    rintro _ ⟨f,hf,u⟩
    refine ⟨f,hf,fun x=>?_⟩
    obtain ⟨a,ha,v⟩:=u x
    refine ⟨a,?_,v⟩
    let z:=(B.chart x).symm x
    have ez:B.chart x z=x:=(B.chart x).right_inv (B.center x)
    have hz:z∈PureSurface.domain (B.chart x) (A.chart x):=
      ⟨(B.chart x).map_target (B.center x),by change B.chart x z∈(A.chart x).target;rw [ez];exact A.center x⟩
    have e:PureSurface.trans (B.chart x) (A.chart x) z=(A.chart x).symm x:=congrArg _ ez
    rw [←e] at ha
    exact (ha.comp (transition (s x) (p x) hz)).congr (PureSurface.near hz a).symm
  exact le_antisymm (k C D h t) (k D C t h)

end SharpPeriods.PureCharts
