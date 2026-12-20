module

public import PeriodPureLocal.Representative

@[expose] public section

/-! # Holomorphic evaluation on every sufficiently small ordinary simplex -/

noncomputable section

open Set Function Filter CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLocal
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open AlgebraicBundleSheet Cycles.Chains PureCup PureDisk
open scoped AffineRings
variable {X Y : TopCat.{0}} {n : ℕ}

def pull (p:C(Y,X)) (f:Raw X n) : Raw Y n := fun σ=>f (p.comp σ)

theorem closed_pull (p:C(Y,X)) {f:Raw X n} (hf:diff f=0) : diff (pull p f)=0 :=
  funext fun σ=>congrFun hf (p.comp σ)

theorem extension {m:ℕ} {F:Triangulating.Frame Y m} {U:Set Y} (hc:Cochains.Captures F U)
    {f g:Raw Y 1} (hf:diff f=0) (hg:diff g=0)
    (h:∀σ:(Cochains.active F.map U).pick 1,f σ.val=g σ.val) :
    ∀σ∈within U 1,f σ=g σ := by
  let A:=Cochains.active F.map U
  let B:=Cochains.ordinary U
  have e (c:Chain Y 1) (t:c∈A.space 1) : Cycles.Chains.extend f c=Cycles.Chains.extend g c :=
    supported_ext (fun σ hσ=>by rw [extend_atom,extend_atom,h ⟨σ,hσ⟩]) t
  have d (v:Raw Y 1) (k:diff v=0) (c:Chain Y 2) : Cycles.Chains.extend v (boundary Y 1 c)=0 := by
    rw [←LinearMap.comp_apply,←d_eval,k,extend_zero,LinearMap.zero_apply]
  intro σ hσ
  have t:atom σ∈B.space 1 := supported_atom hσ
  have a : boundary Y 0 (atom σ) ∈ A.space 0 :=
    fun _ h => ⟨B.bound t h,PurePeriods.tame_point _ _⟩
  obtain ⟨c,b,k⟩ := hc.same.fills 0 _ a _ t rfl
  have u:atom σ-c∈B.space 1:=(B.space 1).sub_mem t (fun _ hi=>(b hi).1)
  have v:boundary Y 0 (atom σ-c)=0:=by rw [map_sub,k,sub_self]
  obtain ⟨c',b',w,_,hw⟩:=hc.same.onto 1 _ u v
  rw [←extend_atom f,←extend_atom g,sub_eq_iff_eq_add.mp hw]
  simp only [map_add,e c b,e c' b',d f hf,d g hg]

open AlgebraicBundleLine AlgebraicBundleStokes AlgebraicBundleForms
open DeRham (Omega)
variable {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]

abbrev points (R:Type) [CommRing R] [Algebra ℂ R] := TopCat.of (Pt R)

def Integrates (E:Emb R) (f:Raw (points R) 1) (η:Omega ℂ R 1) :=
  ∀σ:(kind E univ).pick 1, f σ.val=AlgebraicBundleCompare.read E univ 1 η σ

theorem Integrates.pull {E:Emb R} {f:Raw (points R) 1} {η:Omega ℂ R 1} (h:Integrates E f η)
    {S:Type} [CommRing S] [Algebra ℂ S] (L:Emb S) (p:R→ₐ[ℂ] S) :
    Integrates L (PureLocal.pull (Y:=points S) (SmoothDescent.pre p) f) (DeRham.pull p 1 η) := by
  intro σ
  let τ : (kind E univ).pick 1 := ⟨(SmoothDescent.pre p).comp σ.val,
    fun _ => mem_univ _,SmoothDescent.tame_forward E L p σ.prop.2⟩
  rw [AlgebraicBundleCompare.natural E univ L univ p η τ σ (fun _ => rfl)]
  exact h τ

def Germ (D:Sheet ℂ R J) (f:Raw (points R) 1) (η:Omega ℂ R 1) (x:Pt R) := ∃ g : Vec J→ℂ, ∃ U∈𝓝 x,
  (∀y∈U, AnalyticAt ℂ g (coords D y) ∧ ∀i,PurePotential.D i g (coords D y)=y (D.frame.encode 1 η [i])) ∧
  Pulls f (g ∘ coords D) U

theorem germ {E:Emb R} {f:Raw (points R) 1} {η:Omega ℂ R 1} (h:Integrates E f η)
    (D:Sheet ℂ R J) (hf:diff f=0) (hd:DeRham.d ℂ R 1 η=0) (x:Pt R) : Germ D f η x := by
  let v : Coframe.Series ℂ R := Pi.single 1 η
  have one : v 1 = η := Pi.single_eq_same _ _
  have z (n : ℕ) (p : n≠1) : v n = 0 := Pi.single_eq_of_ne p _
  have dv : (SmoothDescent.total ℂ R).d v = 0 := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change DeRham.d ℂ R n (v n) = 0
      by_cases h' : n=1
      · subst n; rwa [one]
      · rw [z _ h',map_zero]
  let w := D.frame.mixed v
  have dw : Alt.delta D.frame.frame w=0 := by
    have t := (SmoothDescent.encode D.frame).chain v
    rwa [dv,map_zero] at t
  have hw : w.val∈Cartan.homogeneous J R 1 := by
    intro t ht
    change D.frame.encode t.length (v t.length) t = 0
    rw [z _ ht,map_zero];rfl
  obtain ⟨g,_,hg⟩ := PurePeriods.holomorphic w dw x
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hg
  have eq (σ : (kind E U).pick 1) : f σ.val = delta (X:=points R) (g ∘ coords D) σ.val := by
    let τ:(kind E univ).pick 1:=⟨σ.val,fun _=>mem_univ _,σ.prop.2⟩
    have b:=congrArg (fun k:(kind E univ).Cochain=>k 1 τ) (AlgebraicBundleCompare.framed E D v)
    change (AlgebraicBundleStokes.ordinary E D univ).send w 1 τ=AlgebraicBundleCompare.read E univ 1 (v 1) τ at b
    rw [one] at b
    have c:=congrArg (fun k:(kind E U).Cochain=>k 1 σ) (restriction E D (subset_univ U) w)
    exact ((h τ).trans b.symm).trans (c.trans (PurePeriods.exact_on ho w hw g hU σ))
  refine ⟨g,U,ho.mem_nhds hu,fun y hy => ⟨(hU hy).1,fun i=>?_⟩,
    extension (Y:=points R) ((AlgebraicBundleSheet.full E).open' ho) hf (coboundary _).closed eq⟩
  have a: w.val [i]=D.frame.encode 1 η [i]:=by change D.frame.encode 1 (v 1) [i]=_;rw [one]
  rw [←a];exact (hU hy).2 i

end SharpPeriods.PureLocal
