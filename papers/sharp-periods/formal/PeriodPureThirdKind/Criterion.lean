module

public import PeriodPureThirdKind.Obstruction

@[expose] public section

/-! # Existence of algebraic differentials of the third kind -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureThirdKind
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PurePrincipal PureResidueLift PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable {B:Type}[CommRing B][Algebra ℂ B] {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B}
    (D:PureDuo.Two X f g) {x:Point X}

variable [T2Space (Point X)][CompactSpace (Point X)]{a:R}{b:S}{n:ℕ}
    (m:Model D a b)(p:PureDuo.Row f g 1 n 1)(M:Finset (Point X))(v:Values X)(t:∀x∉M,v x=0)

include t in
theorem necessary (l:Lifts A h D v 0):∑x∈M,v x=0:=by
  have:T2Space (SpaceOf X):=inferInstanceAs (T2Space (Point X))
  have:CompactSpace (SpaceOf X):=inferInstanceAs (CompactSpace (Point X))
  obtain ⟨b,_,k⟩:=construct A h D l t
  let P:=(PureMarks.select A M).some
  obtain ⟨u,_,_,w⟩:=simple P k
  have j:=PureResidues.total P u
  simp only [w,←Finset.sum_mul,Finset.sum_coe_sort] at j
  exact (mul_eq_zero.mp j).resolve_right PureMeridian.Disk.unitPeriod_ne_zero

omit [T2Space (Point X)][CompactSpace (Point X)] in
theorem origin (y:Point X)(k:y∈M):∑x∈M,point y x=1:=by
  simp [point,k]

include m p t in
theorem criterion :Lifts A h D v 0↔∑x∈M,v x=0:=by
  refine ⟨necessary A h D M v t,fun l=>?_⟩
  rcases M.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [show v=0 from funext fun y=>t y (by simp [e])]
    exact null A h D
  obtain ⟨q,d⟩:=obstruction p
  obtain ⟨β,k⟩:=principal A h m x
  obtain ⟨η,j⟩:=supported A h D m M v t
  have y:∀r∉M,point x r=0:=fun r hr=>ite_eq_right (fun (e:r=x)=>hr (e.symm ▸ hx))
  have i:q β≠0:=by
    intro u
    have z:=necessary A h D M _ y (cancel k ((d _).mp u))
    rw [origin M _ hx] at z
    exact one_ne_zero z
  let c:ℂ:=-(q η/q β)
  have w:q (η+c • β)=0:=by
    rw [map_add,map_smul,smul_eq_mul,show c=-(q η/q β) from rfl,neg_mul,div_mul_cancel₀ _ i,add_neg_cancel]
  have v':=cancel (j.plus (k.scale c)) ((d _).mp w)
  have z:=necessary A h D M _ (fun _ e=>by rw [Pi.add_apply,Pi.smul_apply,y _ e,t _ e,smul_zero,add_zero]) v'
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum,l,origin M _ hx,zero_add,mul_one] at z
  rwa [z,zero_smul,add_zero] at v'

end SharpPeriods.PureThirdKind
