module

public import PeriodSaitoJoint.Dense

@[expose] public section

/-!
# Boundary inheritance from comparison of intrinsic mixed fibers on a dense open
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

open DeligneStrata (Structure)
open DeligneSystems (Realized Admissible index Identifies)
open MixedComparison (V)
variable {P : Pair S} {Q : ι → Pair S} (M : Structure P) (N : ∀i,Structure (Q i))
  {d l : ℕ} {m k : ι → ℕ}

def Separating (x : Point S) := ∃q : From (V P x) (fun i => V (Q i) x),
  Separates q ∧ ∀i,(M x).Maps (N i x) (q i)
def Generating (x : Point S) := ∃p : To (fun i => V (Q i) x) (V P x),
  Generates p ∧ ∀i,(N i x).Maps (M x) (p i)

abbrev node {a : ℤ} (T : MixedFlags.System P l (index d)) (D : PerversePeriods.Realization P a)
    (h : MixedFlags.Accepted T D) : System S := ⟨_,_,_,_,T,D,h⟩

theorem arrow {P Q : Pair S} {M : Structure P} {N : Structure Q} {d l m k : ℕ}
    {T : MixedFlags.System P l (index d)} {R : MixedFlags.System Q k (index m)}
    (p : Identifies M d l T) (q : Identifies N m k R) {x : Point S} {f : V P x →ₗ[ℂ] V Q x}
    (a : (M x).Maps (N x) f) : Morphism T R f := by
  refine ⟨a.rational,fun j => ?_,fun j => ?_⟩
  · rw [DeligneSubquotient.original T p,DeligneSubquotient.original R q];exact a.weight j
  rw [p.2.1,q.2.1];exact a.hodge j

theorem intrinsic (W : Set S.left) (o : IsOpen W) (b : Dense W)
    (p : ∀x,Schemes.origin x∈W → Separating M N x ∨ Generating M N x)
    (r : Realized M d l) (g : ∀i,Admissible (N i) (m i) (k i)) : Admissible M d l := by
  obtain ⟨T,t,s⟩ := r
  choose R u v using g
  let E i := PerversePeriods.canonical (Q i) 0
  let B i := node (R i) (E i) (v i _ (E i)).1
  refine ⟨T,t,fun a D => ⟨s a D,?_⟩⟩
  apply dense (node T D (s a D)) B W o b _ (fun i => (v i _ (E i)).2)
  intro x h
  rcases p x h with ⟨f,j,k⟩|⟨f,j,k⟩
  · exact .inl ⟨f,j,fun i => arrow t (u i) (k i)⟩
  exact .inr ⟨f,j,fun i => arrow (u i) t (k i)⟩


end SharpPeriods.SaitoJoint
