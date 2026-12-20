module

public import PeriodDeligneLogTrace

@[expose] public section

/-! # Local horizontal values along the lifted disc -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTracedMotion
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open CompactRows (Motion Flat value High atDisc Move line)
open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)


open DeligneLogTrace (Trace)
open DeligneLogBranch (expression)
open PureLogarithm (Log)
variable (B:Motion P X n) (v:Sect P) {f:Raw (points X) 1}
theorem locally {U:Set (Point S)} {z:ℂ} (hz:0<z.im) (b:U∈𝓝 (u.cover.p z)) (h:Flat P U v) :
    ∀ᶠw in 𝓝 z,value u v w=value u v z := by
  let Y:=BoundaryTransport.pull D u.C u.A u.Y
  have ct (w:ℂ) (k:0<w.im) : ContinuousAt u.cover.p w:=HodgeComparison.curve_continuous (Y.analytic w k)
  obtain ⟨r,⟨R,hR,hr⟩,t⟩ := D.image.identify.cover_flat Y z hz (value u v z)
  have k : v (u.cover.p z)=r (u.cover.p z) := ((u.cover.b z).apply_symm_apply _).symm.trans t.self_of_nhds
  let E := {s : ℂ | 0<s.im ∧ u.cover.p s∈U∩R}
  have p : E∈𝓝 z := inter_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz) ((ct z hz).eventually (inter_mem b hR))
  filter_upwards [RelativeBetti.joins ℂ z E p,t] with s hs ts
  obtain ⟨γ,q⟩ := hs
  let δ := γ.map' (f:=u.cover.p) (fun _ ⟨i,e⟩ => (ct _ (e ▸ (q i).1)).continuousWithinAt)
  have h₁ := (BettiModel.flat P.space P.degree P.stable _ _).mp h δ (fun i => (q i).2.1)
  have h₂ := (BettiModel.flat P.space P.degree P.stable _ _).mp hr δ (fun i => (q i).2.2)
  apply (u.cover.b s).injective
  exact ((u.cover.b s).apply_symm_apply _).trans (h₁.symm.trans ((congrArg (Move P δ) k).trans (h₂.trans ts.symm)))

def Follows (f:Raw (points X) 1) := ∀t:Patch (n:=n) f,Flat P (locus B.b t.U) (B.adjust v t.p)
abbrev trace (j:Fin n) := along (B.b j) ∘ u.cover.p
theorem integrates (a:Follows B v f) {r:ℂ→Vec n} {b:ℝ} (t:0≤b)
    (h:∀z,High z b → ∀i,Trace f (trace u B i) (fun w=>r w i) z) :
    ∃ y,∀z,High z b → value u v z=y+line u B (r z) := by
  let m:=fun z=>value u v z-line u B (r z)
  have e (z:ℂ) (hz:High z b):∀ᶠw in 𝓝 z,m w=m z := by
    choose p q k using h z hz
    choose U j j' using q
    let A:Patch (n:=n) f:=⟨p,U,j'⟩
    have l:locus B.b U∈𝓝 (u.cover.p z):=eventually_all.mpr fun i=>(Schemes.continuous_along _).continuousAt.eventually (j i)
    have q' (w:ℂ) (hw:0<w.im) : m w=value u (B.adjust v p) w+line u B (route B.b p (u.cover.p w)-r w) := by
      unfold value Motion.adjust
      rw [map_sub,map_sub,←CompactRows.horizontal u B hw]
      unfold m value
      rw [←CompactRows.horizontal u B hw]
      unfold CompactRows.coefficient
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe];abel
    filter_upwards [locally u _ (t.trans_lt hz) l (a A),eventually_all.mpr k,
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (t.trans_lt hz)] with w l' k' i
    rw [q' w i,q' z (t.trans_lt hz)]
    exact congrArg₂ (·+·) l' (congrArg (line u B) (funext k'))
  obtain ⟨y,hy⟩:=CompactRows.mark b
  exact ⟨m y,fun z hz=>eq_add_of_sub_eq (CompactRows.constant e hz hy)⟩

end SharpPeriods.DeligneTracedMotion


end

/-! ## Logarithmic expansions of relative period columns -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTracedMotion
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open CompactRows (Motion Flat value High atDisc Move line)
open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)


open DeligneLogTrace (Trace)
open DeligneLogBranch (expression)
open PureLogarithm (Log)
variable (B:Motion P X n) (v:Sect P) {f:Raw (points X) 1}
def Expansion (r:ℂ→Vec u.C.r) (k:Vec u.C.r) := AnalyticAt ℂ r 0 ∧ k∈(line u B).range ∧
    ∃d,0≤d ∧ ∀z,High z d → value u v z=r (atDisc (c:=c) z)+logCoord c z • k ∧
      value u v z-r 0∈(line u B).range
variable {Z:Finset (Point X)} {A:PureDisk.Atlas (points X)}
abbrev Avoid := ∀j x,along (B.b j) x∈PureMarks.W (X:=points X) Z
def Clean (A:PureDisk.Atlas (points X)) (Z:Finset (Point X)) (f:Raw (points X) 1) :=
  ∀x,PureLogarithm.Local A Z f x 0
variable [Smooth X.hom] [UniversallyClosed X.hom] (h:PureCharts.Algebraic A)
    (m:Avoid B (Z:=Z)) (l:Log A Z f) (s:Follows B v f)
include h m l in
theorem arc (i:Fin n) :
    ∃(r:ℂ→ℂ) (k:ℂ),AnalyticAt ℂ r 0 ∧ (Clean A Z f → k=0) ∧
      ∃d,0≤d ∧ ∀z,High z d → Trace f (trace u B i) (expression c r k) z := by
  obtain ⟨q,p,w⟩:=ProperPrimitives.extension (B.b i) u.C.U u.A.toGerm
  have a:∃v,(q 0∈PureMarks.W (X:=points X) Z → v=0) ∧ PureLogarithm.Local A Z f (q 0) v ∧ (Clean A Z f → v=0) := by
    by_cases t:Clean A Z f
    · exact ⟨0,fun _ => rfl,t _,fun _ => rfl⟩
    obtain ⟨z,g,b⟩:=l (q 0)
    exact ⟨z,g,b,fun a=>(t a).elim⟩
  obtain ⟨v,b,g,a⟩:=a
  obtain ⟨r,k,t,n,d,j,e⟩:=DeligneLogTrace.arc (c:=c) h p w (.of_forall (fun _ => m i _)) g b
  refine ⟨r,k,t,fun z=>n (a z),d,j,fun z hz=>?_⟩
  exact e z hz
include h m l s in
theorem expand : ∃r k,Expansion u B v r k ∧ (Clean A Z f → k=0) := by
  choose r k a g e using arc u B h m l
  obtain ⟨d,t,b⟩:=CompactLimits.simultaneous e
  let R:=fun w i=>r i w
  let y:=fun z=>R (atDisc (c:=c) z)+logCoord c z • k
  obtain ⟨p,q⟩:=integrates u B v s (r:=y) t b
  let L:=line u B
  have w:AnalyticAt ℂ (fun z=>p+L (R z)) 0 :=
    analyticAt_const.add ((L.toContinuousLinearMap.analyticAt _).comp (analyticAt_pi_iff.mpr a))
  refine ⟨_,L k,⟨w,⟨k,rfl⟩,d,t,fun z hz=>?_⟩,fun c' => ?_⟩
  · rw [q z hz]
    refine ⟨?_,y z-R 0,?_⟩
    · unfold y L;rw [map_add,map_smul,add_assoc]
    rw [map_sub];unfold L;abel
  have h':k=0:=funext fun i=>g i c'
  rw [h',map_zero]

def Claims:=∀{S X:Space} [Smooth S.hom] {P:Pair S} {n:ℕ} {d:ℤ} {D:PerversePeriods.Realization P d}
    {c:ℝ} (u:Frame D c) (B:Motion P X n) (v:Sect P) {f:Raw (points X) 1}
    {Z:Finset (Point X)} {A:PureDisk.Atlas (points X)} [Smooth X.hom] [UniversallyClosed X.hom],
    PureCharts.Algebraic A → Avoid B (Z:=Z) → Log A Z f → Follows B v f →
      ∃r k,Expansion u B v r k ∧ (Clean A Z f → k=0)
theorem verified:Claims:=@expand

end SharpPeriods.DeligneTracedMotion
