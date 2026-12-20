module

public import PeriodSaitoJoint.Ramification

@[expose] public section

/-!
# Outside one countable set all ordinary mixed comparisons respect the limit data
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

variable (A : System S) (B : ι → System S)
  (u : Frame A.D c) (v : ∀i,Frame (B i).D c)
  (U : u.Chart he {0}) (Y : ∀i,(v i).Chart he {0})

variable (E : System S) (w : Frame E.D c) (W : w.Chart he {0})
def Extends (z : ℂ) := ∀ (p : z∈Hodge.upper) (f : A.V (domain u z) →ₗ[ℂ] E.V (domain w z)),
  Morphism A.T E.T f → SaitoExact.Maps f (A.limit u U (path z) (stays p)) (E.limit w W (path z) (stays p))

theorem exceptional : {z | ¬Extends A u U E w W z}.Countable := by
  obtain ⟨Z,m,g⟩ := SaitoDetection.detects A.T E.T A.accepted E.accepted u w U W
  apply m.mono
  intro z t
  by_contra b
  apply t
  intro a f s
  obtain ⟨l,d⟩ := g z a b f s
  have j := SaitoDetection.acts A.T E.T A.accepted E.accepted u w _ U W (path z) (stays a) l d
  rwa [SaitoDetection.recovers] at j

def Good (z : ℂ) := ∀i,Extends A u U (B i) (v i) (Y i) z ∧ Extends (B i) (v i) (Y i) A u U z

theorem good : {z | ¬ Good A B u v U Y z}.Countable := by
  have m (i : ι) := (exceptional A u U (B i) (v i) (Y i)).union (exceptional (B i) (v i) (Y i) A u U)
  apply (Set.countable_iUnion m).mono
  intro z h
  by_contra a
  apply h
  intro i
  exact ⟨by_contra fun s => a (mem_iUnion_of_mem i (.inl s)),by_contra fun s => a (mem_iUnion_of_mem i (.inr s))⟩


end SharpPeriods.SaitoJoint
