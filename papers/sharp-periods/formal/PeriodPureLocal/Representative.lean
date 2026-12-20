module

public import PeriodPureDisk
public import PeriodPureReality

@[expose] public section

/-! # Singular representatives of integrated one-forms on a Čech atlas -/

noncomputable section

open Set Function Filter CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLocal
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open AlgebraicBundleSheet Cycles.Chains PureCup PureDisk
open scoped AffineRings
variable {m : ℕ} (S : Rings ℂ (Cech.shape m)) (E : S.Presentation)
    {Y : TopCat.{0}} {U : Cech.Cover Y m} (T : U.Atlas ∅ S.space)

abbrev compare := DeligneRational.comparison S.square (DeligneCech.resolves T 1)
abbrev period := (compare S T).toLinearMap.comp (S.graded E 1)
abbrev aug := DeligneAugmentation.map S.square T.map (DeligneCech.augments T)
abbrev ordinary (Y:TopCat.{0}) := DeligneAugmentation.singular Y
def coeff (w:(ordinary Y).Z) : Raw Y 1 := fun σ => w.val 1 ⟨σ,fun _=>mem_univ _⟩

theorem lift (x:S.abs.H 1) : ∃w:(ordinary Y).Z,
    w.val 0=0 ∧ S.singular.cls ((aug S T).z w)=S.comparison E x.val ∧ Reads (coeff w) (period S E T x) := by
  let A:=DeligneCech.augments T
  let H:=DeligneCech.resolves T 1
  let G:=DeligneAugmentation.grade Y
  let h:=DeligneAugmentation.preserve S.square T.map A
  obtain ⟨v,hv⟩:=(DeligneAugmentation.bijective S.square T.map A H).2 (S.graded E 1 x)
  obtain ⟨s,hs⟩:=(ordinary Y).onto v.val
  let w:=G.z 1 s
  have e:G.at' 1 ((ordinary Y).cls s)=v:=by rw [hs,G.fixes]
  have u:(ordinary Y).cls w=v.val:=congrArg Subtype.val e
  have t:G.at' 1 ((ordinary Y).cls w)=v:=by rw [u,G.fixes]
  refine ⟨w,rfl,?_,fun c y hc=>?_⟩
  · rw [←(aug S T).cls,u]
    exact congrArg Subtype.val hv
  have p:=DeligneAugmentation.pairing_eq S.square T.map A H w hc
  change compare S T (h.map 1 (G.at' 1 ((ordinary Y).cls w))) y = _ at p
  rw [t,hv] at p
  refine Eq.trans ?_ p.symm
  have d:Cycles.Chains.extend (coeff w) = (Cochains.all Y).eval w.val 1 := by
    refine ext_atoms fun σ => ?_
    rw [extend_atom]
    exact ((Cochains.all Y).at_atom w.val (σ:=σ) (fun _=>mem_univ _)).symm
  exact DFunLike.congr_fun d c

theorem residual (x:S.abs.H 1) (z:S.absolute.Z) (hz:S.absolute.cls z=x.val)
    (d : z.val∈PureForms.forms S.abs 1) :
    ∃(f:Raw Y 1) (v:(PureReality.complex S E).E),Reads f (period S E T x) ∧
      (∀i,((PureReality.complex S E).d v) i 0=0) ∧
      ∀i,Cech.level i=0 → ∀σ,AlgebraicBundleCompare.read (E i) univ 1 (z.val i 1) σ-
        f ((T.map i).comp σ.val)=(PureReality.complex S E).d v i 1 σ := by
  obtain ⟨w,ww,hw,hf⟩:=lift S E T x
  let a:=(S.integrate E).total
  let b:=(S.restrict E).total
  have h:(PureReality.complex S E).cls (a.z z-b.z ((aug S T).z w))=0 := by
    rw [map_sub,←a.cls,←b.cls,hz,hw,S.determines,sub_self]
  obtain ⟨v,hv⟩:=((PureReality.complex S E).exact _).mp h
  refine ⟨_,v,hf,fun i=>?_,fun i hi σ=>?_⟩
  · funext σ
    rw [hv]
    change AlgebraicBundleCompare.read (E i) univ 0 (z.val i 0) σ -
      DeligneAugmentation.cochain S.square T.map w.val i 0 ⟨σ.val,_⟩=0
    rw [d i 0 (by norm_num),AlgebraicBundleCompare.zero]
    by_cases p:(Cech.shape m).level i=0
    · rw [DeligneAugmentation.bottom _ _ _ _ p]
      change 0 - w.val 0 _=0
      rw [ww,Pi.zero_apply,sub_self]
    rw [DeligneAugmentation.above _ _ _ _ p];exact sub_self _
  rw [hv]
  change _ = AlgebraicBundleCompare.read (E i) univ 1 (z.val i 1) σ -
    DeligneAugmentation.cochain S.square T.map w.val i 1 ⟨σ.val,_⟩
  rw [DeligneAugmentation.bottom _ _ _ _ hi]
  rfl

theorem glue (v:(PureReality.complex S E).E) (h:∀i,((PureReality.complex S E).d v) i 0=0) :
    ∃p:Y→ℂ,∀i,Cech.level i=0 → ∀x,p (T.map i x)=PureReality.node S E v i x := by
  have test (r:ℂ) : PureReality.Compatible (PureReality.node S E (r • v)) := by
    intro t x
    rw [←PureReality.point,map_smul]
    change (r*((PureReality.complex S E).d v) t 0 _).im=0
    rw [h,Pi.zero_apply,mul_zero,Complex.zero_im]
  choose i hi a ha using PureReality.lift T
  refine ⟨fun x=>PureReality.node S E v (i x) (a x),fun j hj x=>?_⟩
  have e (r:ℂ) : (r*PureReality.node S E v (i _) (a (T.map j x))).im=(r*PureReality.node S E v j x).im :=
    PureReality.agrees T _ (test r) (hi _) hj _ _ (ha _)
  exact Complex.ext (by simpa using e Complex.I) (by simpa using e 1)

abbrev step := (PureForms.F S.abs 1 1).map (period S E T)

def Agrees (z:S.absolute.Z) (f:Raw Y 1) :=
  ∀i,Cech.level i=0 → ∀σ,AlgebraicBundleCompare.read (E i) univ 1 (z.val i 1) σ=f ((T.map i).comp σ.val)

theorem representative {x:V Y 1} (h:x∈step S E T) :
    ∃(f:Raw Y 1) (z:S.absolute.Z),Reads f x ∧ S.abs.grade.part 1 z.val=z.val ∧
      z.val∈PureForms.forms S.abs 1 ∧ Agrees S E T z f := by
  obtain ⟨a,ha,rfl⟩:=h
  obtain ⟨z,p,d,hz⟩:=((PureForms.filtration S.abs).mem 1 1 a).mp ha
  obtain ⟨f,v,hf,hv,e⟩:=residual S E T a z hz d
  obtain ⟨u,hu⟩:=glue S E T v hv
  have t:=hf.add (coboundary u)
  rw [add_zero] at t
  refine ⟨_,z,t,p,d,fun i hi σ=>?_⟩
  have b:=e i hi σ
  rw [PureReality.edge S E v i hi,←hu i hi,←hu i hi] at b
  exact sub_eq_iff_eq_add'.mp b

end SharpPeriods.PureLocal
