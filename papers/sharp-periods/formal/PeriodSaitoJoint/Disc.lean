module

public import PeriodSaitoJoint.Ordinary

@[expose] public section

/-!
# Pointwise joint generation or detection implies both boundary conditions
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

variable (a : On x A u) (b : ∀i,On x (B i) (v i) ∧ Relates u (v i))
include a b in
theorem one (p : z∈Hodge.upper) (h : Good A B u v U Y z) (s : Compared A B (domain u z))
    (t : ∀i,(B i).Pass x) : A.Pass x := by
  let T := A.limit u U (path z) (stays p)
  let R (i) := (B i).limit (v i) (Y i) (path z) (stays p)
  let _ := (frame u z).finiteDimensional
  let _ (i) := (frame (v i) z).finiteDimensional
  choose X d using fun i => (System.criterion x (B i) (v i) (Y i) (path z) (stays p) (b i).1).mp (t i)
  have r := SaitoCollections.verified R T X d
  apply (System.criterion x A u U (path z) (stays p) a).mpr
  unfold Compared at s
  rw [←identifies A B u v (fun i => (b i).2) p] at s
  rcases s with ⟨q,j,f⟩|⟨q,j,f⟩
  · obtain ⟨M,w,_⟩ := r.2.2 q (fun i => (h i).1 p _ (f i)) j
    exact ⟨M,w.1⟩
  obtain ⟨M,w,_⟩ := r.2.1 q (fun i => (h i).2 p _ (f i)) j
  exact ⟨M,w.1⟩

include a b U Y in
theorem many (s : ¬{z∈Hodge.upper | Compared A B (domain u z)}.Countable)
    (t : ∀i,(B i).Pass x) : A.Pass x := by
  by_contra d
  apply s
  exact (good A B u v U Y).mono (fun z w f => d (one x A B u v U Y a b w.1 f w.2 t))

theorem disc (g : Meromorphic x) (p : Pointwise A B) (t : ∀i,(B i).Pass x) : A.Pass x := by
  obtain ⟨c,u,v,r,q⟩ := frames x A B g
  obtain ⟨e,w,⟨U⟩,⟨Y⟩⟩ := common A B u v
  obtain ⟨z,j,k⟩ := HodgeIncidence.outside (good A B u v U Y)
  exact one x A B u v U Y r q j (not_not.mp k) (p _) t

theorem both (p : Pointwise A B) (t : ∀i,(B i).Both) : A.Both := fun _ y g => disc y A B g p (fun i => t i _ y g)


end SharpPeriods.SaitoJoint
