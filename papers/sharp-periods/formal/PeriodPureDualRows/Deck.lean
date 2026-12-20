module

public import PeriodPureDualRows.Primitive

@[expose] public section

/-! # The deck transformation of the open companion is trivial -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualRows
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings
variable {S X:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{e:Dual P Q}(h:Pairs M N e)
  {n:ℕ} (B:Motion P X n) {d:ℤ}{D:PerversePeriods.Realization Q d}
  {c:ℝ}(u:Frame D c)

variable {m:ℕ}{b:Fin m→Sect P}

structure Model (M:Structure P)(N:Structure Q)(e:Dual P Q)
    (B:Motion P X n)(b:Fin m→Sect P):Prop where
  pairs:Pairs M N e
  marked:CompactLimits.Model b B M
  follows:∀i,B.Follows (b i)
  independent:∀x,LinearIndependent ℂ (fun i=>b i x)

namespace Model
variable [Smooth X.hom][UniversallyClosed X.hom]{B}(v:Model M N e B b)
include v
theorem continuation (i:Fin m):∃r,Extends B u e (b i) r:=limit v.pairs B u (v.follows i)

theorem deck:u.Y.M=1:=by
  have t (i:Fin m):∃s,0≤s ∧∀z,High z s→u.Y.M *ᵥ value u e (b i) z=value u e (b i) z:=by
    obtain ⟨r,k⟩:=v.continuation u i
    exact fixed B u k
  obtain ⟨s,p,t⟩:=CompactLimits.simultaneous t
  obtain ⟨z,g⟩:=CompactRows.mark s
  let α:Path z (z+1):=
    { toFun:=fun t=>z+(t.val:ℂ)
      continuous_toFun:=continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val)
      source':=by simp
      target':=by simp }
  have k:RelativeBetti.Monodromy.upper α:=by
    intro j
    change 0<(z+(j.val:ℂ)).im
    simpa using p.trans_lt g
  let x:=u.cover.p z
  let γ:Path x x:=BoundaryTransport.loop D u.C u.A u.Y α k
  let F:Vec u.C.r≃ₗ[ℂ]V Q x:=u.cover.b z
  have j (w:Vec u.C.r):travel (P:=Q) γ (F (w ᵥ* u.Y.M))=F w:=
    BoundaryTransport.cohomology _ _ α k w
  have w (i:Fin m):Move P γ (b i x)=b i x:=by
    apply read_inj e F
    funext y
    let a:Vec u.C.r:=Pi.single y 1
    change e x (F a) (travel γ _)=e x (F a) (b i x)
    conv_lhs => rw [←j a,v.pairs.flat]
    rw [←read_dot,←read_dot,←dotProduct_mulVec]
    exact congrArg (a ⬝ᵥ ·) (t z g i)
  apply ext_iff_vecMul.mpr
  intro y
  rw [vecMul_one]
  apply F.injective
  apply (e x).injective
  ext a
  have l:=v.pairs.flat γ (F (y ᵥ* u.Y.M)) a
  have l':travel (P:=P) γ a=a:=v.marked.fixes γ w a
  rw [j,l'] at l
  exact l.symm

theorem residue {a:ℕ}{k:0<a}(J:u.Chart k {0}):J.B=0:=by
  apply ext_iff_vecMul.mpr
  intro y
  rw [vecMul_zero]
  exact (CompactRows.covered J (show y ᵥ* u.Y.M=y by rw [v.deck u,vecMul_one])).1

end Model
end SharpPeriods.PureDualRows
