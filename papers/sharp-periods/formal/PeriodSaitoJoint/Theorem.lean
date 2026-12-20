module

public import PeriodSaitoJoint.Intrinsic

@[expose] public section

/-!
# Admissibility by a family of ordinary tests on a dense open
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


structure Claims : Prop where
  uncountable : ∀ {S : Space} [Smooth S.hom] {ι : Type} [Fintype ι] {r c : ℝ}
    (x : C(punctured r,Point S)) (A : System S) (B : ι → System S) (u : Frame A.D c) (v : ∀i,Frame (B i).D c),
    On x A u → (∀i,On x (B i) (v i) ∧ Relates u (v i)) →
      ¬{z∈Hodge.upper | Compared A B (domain u z)}.Countable → (∀i,(B i).Pass x) → A.Pass x
  disc : ∀ {S : Space} [Smooth S.hom] {ι : Type} [Fintype ι] {r : ℝ}
    (x : C(punctured r,Point S)) (A : System S) (B : ι → System S), Meromorphic x →
      Along x A B → (∀i,(B i).Pass x) → A.Pass x
  dense : ∀ {S : Space} [Smooth S.hom] {ι : Type} [Fintype ι]
    (A : System S) (B : ι → System S) (W : Set S.left),IsOpen W → Dense W →
      (∀x,Schemes.origin x∈W → Compared A B x) → (∀i,(B i).Both) → A.Both
  intrinsic : ∀ {S : Space} [Smooth S.hom] {ι : Type} [Fintype ι] {P : Pair S} {Q : ι → Pair S}
    (M : DeligneStrata.Structure P) (N : ∀i,DeligneStrata.Structure (Q i)) {d l : ℕ} {m k : ι → ℕ}
    (W : Set S.left),IsOpen W → Dense W → (∀x,Schemes.origin x∈W → Separating M N x ∨ Generating M N x) →
      DeligneSystems.Realized M d l → (∀i,DeligneSystems.Admissible (N i) (m i) (k i)) → DeligneSystems.Admissible M d l

theorem verified : Claims where
  uncountable x A B u v := by
    obtain ⟨_,_,⟨U⟩,⟨Y⟩⟩ := common A B u v
    exact many x A B u v U Y
  disc := @local_disc
  dense := @dense
  intrinsic := @intrinsic


end SharpPeriods.SaitoJoint
