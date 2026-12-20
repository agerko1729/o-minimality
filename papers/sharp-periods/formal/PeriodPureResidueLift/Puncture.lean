module

public import PeriodPureResidueLift.Order

@[expose] public section

/-! # A logarithmic differential with one prescribed residue -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureResidueLift
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

variable {x:Point X} {a b:Values X} {c r:ℂ}

def point (x:Point X):Values X:=fun y=>if y=x then 1 else 0
def Supports (a v:Values X):=∀y∈O u,Has A a y (v y)

theorem one_point [T1Space (Point X)] (k:x∈O u) (q:R)(e:get u q x=0)(w:(zeros u q).Finite):
    ∃p,Supports A u (log A h u p q) (point x):=by
  have m:((applyAt u) ⁻¹' zeros u q).Finite:=w.preimage (chart_embedding u).injective.injOn
  obtain ⟨v,a,b⟩:=isolate (pt u x k) m.toFinset
  obtain ⟨n,t⟩:=finite_order A h u q k w
  have d:0<n:=t.pos (by rw [comp_apply,pivot,e])
  have s:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr d.ne'
  let p:=(n:ℂ)⁻¹ • v
  have l:get u p x*(n:ℂ)=1:=by rw [view _ _ k,show p=(n:ℂ)⁻¹ • v from rfl,map_smul,a,smul_eq_mul,mul_one,inv_mul_cancel₀ s]
  refine ⟨p,fun y j=>?_⟩
  by_cases v':y=x
  · subst y
    rw [point,ite_eq_left rfl,←l];exact pole A h u p q k t
  rw [point,ite_eq_right v']
  by_cases s':get u q y=0
  · have i:(pt u y j) v=0:=by
      apply b
      · rw [Set.Finite.mem_toFinset,mem_preimage,puts];exact ⟨j,s'⟩
      intro i;exact v' ((puts u y j).symm.trans ((congrArg (applyAt u) i).trans (puts u x k)))
    have r:get u p y=0:=by rw [view _ _ j,show p=(n:ℂ)⁻¹ • v from rfl,map_smul,i,smul_zero]
    obtain ⟨n',t'⟩:=finite_order A h u q j w
    simpa only [r,zero_mul] using pole A h u p q j t'
  exact regular _ (smooth A h u p q j s')

end SharpPeriods.PureResidueLift
