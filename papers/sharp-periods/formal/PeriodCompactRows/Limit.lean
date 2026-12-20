module

public import PeriodCompactRows.Collar
public import PeriodCompactRows.Interior

@[expose] public section

/-!
# Single-valued holomorphic extension in horizontal coordinates
-/

noncomputable section

namespace SharpPeriods.CompactRows

open Set Function Filter CategoryTheory AlgebraicGeometry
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


open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)

variable (B : Motion P X n)
abbrev coefficient (z : ℂ) := (u.cover.b z).symm.toLinearMap.comp (B.shift (u.cover.p z))
abbrev line := coefficient u B Complex.I

theorem horizontal {z : ℂ} (hz : 0<z.im) : coefficient u B z=line u B :=
  LinearMap.ext fun p => equal u le_rfl (fun _ _ => mem_univ _) (B.flat p) hz Hodge.i_upper

def Extends (v : Sect P) (r : ℂ → Vec u.C.r) :=
  AnalyticAt ℂ r 0 ∧ ∃ a : ℝ,0≤a ∧ ∀ z,High z a → value u v z=r (atDisc (c:=c) z) ∧
    value u v z-r 0∈(line u B).range

theorem column (p : Fin n → ℂ) : Extends u B (B.column p) (fun _ => line u B p) := by
  refine ⟨analyticAt_const,0,le_rfl,fun z hz => ?_⟩
  have h : value u (B.column p) z=line u B p := DFunLike.congr_fun (horizontal u B hz) p
  exact ⟨h,by rw [h,sub_self];exact Submodule.zero_mem _⟩

theorem limit [Smooth X.hom] [UniversallyClosed X.hom] {v : Sect P} (q : B.Follows v) :
    ∃ r,Extends u B v r := by
  obtain ⟨f,h,b⟩ := q
  obtain ⟨A,t,ht,p⟩ := ProperPrimitives.boundary f B.b h u.C.U u.A.toGerm
  obtain ⟨a,g,k⟩ := deep (c:=c) p
  obtain ⟨w,hw⟩ := mark a
  let m := value u (B.adjust v A.p) w
  let L := line u B
  have t' : AnalyticAt ℂ (fun y => m+L (t y)) 0 :=
    analyticAt_const.add ((L.toContinuousLinearMap.analyticAt _).comp ht)
  refine ⟨_,t',a,g,fun z hz => ?_⟩
  have j := equal u g (fun y hy => (k y hy).1) (b A) hz hw
  have u' : value u v z=m+L (t (atDisc (c:=c) z)) := by
    change (u.cover.b z).symm (v _-B.shift _ _)=m at j
    rw [map_sub] at j
    change value u v z-coefficient u B z (route B.b A.p (u.cover.p z))=m at j
    rw [horizontal u B (lt_of_le_of_lt g hz),show route B.b A.p (u.cover.p z)=_ from (k z hz).2] at j
    exact eq_add_of_sub_eq j
  refine ⟨u',t (atDisc (c:=c) z)-t 0,?_⟩
  rw [map_sub,u'];abel

theorem same (z : ℂ) : atDisc (c:=c) (z+1)=atDisc (c:=c) z := by
  simp only [atDisc,logCoord,mul_add,mul_one,←add_assoc,Complex.exp_add,Exponential.turn,Complex.exp_two_pi_mul_I,mul_one]

theorem fixed {v : Sect P} {r : ℂ → Vec u.C.r} (q : Extends u B v r) :
    ∃ a : ℝ,0≤a ∧ ∀ z,High z a → value u v z ᵥ* u.Y.M=value u v z := by
  obtain ⟨_,a,g,k⟩ := q
  refine ⟨a,g,fun z h => ?_⟩
  rw [←periodic u v (lt_of_le_of_lt g h),(k _ (next h)).1,same,(k _ h).1]

end SharpPeriods.CompactRows
