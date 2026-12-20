module

public import PeriodSaitoCollections

@[expose] public section

/-!
# Geometric comparison families with variable shifts and weights
-/

noncomputable section

namespace SharpPeriods.SaitoJoint

open Set Function Filter AlgebraicGeometry GeometricPeriods
open MixedProducts (Generates Separates To From)
open SaitoDetection (domain frame coordinates Morphism Compares)
open SaitoDegree (data)
open BoundaryInvariance (Frame pointOf)
open BoundaryProjection.Map (Relates)
open RelativeBetti.Monodromy (upper punctured)
open RelativeBetti.DiscMonodromy (Near Meromorphic)
open Schemes (Space Point)
open scoped Classical Topology BigOperators Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {ι : Type} [Fintype ι] {r c : ℝ}
  (x : C(punctured r,Point S)) {e : ℕ} {he : 0<e} {z : ℂ}


structure System (S : Space) [Smooth S.hom] where
  P : Pair S
  l : ℕ
  k : ℕ → ℤ
  d : ℤ
  T : MixedFlags.System P l k
  D : PerversePeriods.Realization P d
  accepted : MixedFlags.Accepted T D

namespace System
variable (A : System S)
abbrev V (b : Point S) := MixedComparison.V A.P b
abbrev Pass (x : C(punctured r,Point S)) := BoundaryMixed.Passes A.T A.D x
abbrev Both := BoundaryMixed.Both A.T A.D
abbrev limit (u : Frame A.D c) (U : u.Chart he {0}) (a : Path z (z+1)) (ha : upper a) :=
  data A.T A.D A.accepted u.C u.A u.Y U a ha

theorem criterion (u : Frame A.D c) (U : u.Chart he {0}) (a : Path z (z+1)) (ha : upper a)
    (q : Near x u.C.U u.A.toGerm) : A.Pass x ↔ ∃Z,SaitoExact.Limit (A.limit u U a ha) Z :=
  SaitoDegree.criterion A.T A.D A.accepted u.C u.A u.Y U a ha x q

end System

variable (A : System S) (B : ι → System S)
  (u : Frame A.D c) (v : ∀i,Frame (B i).D c)
  (U : u.Chart he {0}) (Y : ∀i,(v i).Chart he {0})

def Tests (b : Point S) (p : ι → Point S) := ∃ f : From (A.V b) (fun i => (B i).V (p i)),
  Separates f ∧ ∀i,Morphism A.T (B i).T (f i)
def Sources (b : Point S) (p : ι → Point S) := ∃ f : To (fun i => (B i).V (p i)) (A.V b),
  Generates f ∧ ∀i,Morphism (B i).T A.T (f i)

def Compared (b : Point S) := Tests A B b (fun _ => b) ∨ Sources A B b (fun _ => b)
def Pointwise := ∀b,Compared A B b

abbrev On (A : System S) (u : Frame A.D c) := Near x u.C.U u.A.toGerm
theorem frames (n : Meromorphic x) :
    ∃ (c : ℝ) (u : Frame A.D c) (v : ∀i,Frame (B i).D c),On x A u ∧ ∀i,On x (B i) (v i) ∧ Relates u (v i) := by
  obtain ⟨C,G,p⟩ := BoundaryMixed.chart A.D.image n
  have common (i : ι) : ∀ᶠ c:ℝ in atBot,∃v:Frame (B i).D c,On x (B i) v ∧
      ∀z∈punctured c,pointOf C G z=pointOf v.C v.A.toGerm z := by
    obtain ⟨J,L,w⟩ := BoundaryMixed.chart (B i).D.image n
    have y : pointOf C G=ᶠ[𝓝[≠] 0] pointOf J L := by
      filter_upwards [p,w,BoundaryDisc.near (c:=r)] with z h t b
      exact (h b).symm.trans (t b)
    filter_upwards [CurveTest.small L.analytic,BoundaryRegular.solutions L J.t (J.matrix (B i).D.image.F),
      CurveTest.small y] with c d k q
    exact ⟨⟨J,⟨L,d⟩,k.some⟩,w,fun z hz => q z hz.1 hz.2⟩
  have m := (CurveTest.small G.analytic).and (BoundaryRegular.solutions G C.t (C.matrix A.D.image.F))
  obtain ⟨b,⟨t,⟨Z⟩⟩,s⟩ := (m.and (eventually_all.mpr common)).exists
  choose y j using s
  exact ⟨b,⟨C,⟨G,t⟩,Z⟩,y,p,j⟩


end SharpPeriods.SaitoJoint
