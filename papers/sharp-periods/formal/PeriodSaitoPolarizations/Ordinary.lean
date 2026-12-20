module

public import PeriodSaitoJoint

@[expose] public section

/-!
# Ordinary variation for effective weights above or below the cohomological degree
-/

noncomputable section

namespace SharpPeriods.SaitoPolarizations

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}


structure Ordinary (M : Structure P) : Prop where
  effective : ∀x,Effective (M x)
  parallel : ∀k,Parallel (W M k)
  hodge : ∀a (D : PerversePeriods.Realization P a),HodgeFlags.Variation D (F M)
  joint : ∀a (D : PerversePeriods.Realization P a) k p,HodgeFlags.Step D.image (joint M k p)

theorem slot_choice (w : Span M d l) (j : ℤ) : ∃i:Fin (l+1),W M j=weights M d l i := by
  let i : Fin (l+1) := ⟨min (j+1-d).toNat l,by omega⟩
  refine ⟨i,funext fun x => ?_⟩
  change (M x).W j=(M x).W (slot d l i)
  by_cases a : j < index d 0-1
  · rw [show slot d l i=index d 0-1 by dsimp [i,slot,index] at *;omega,w.1]
    exact bot_unique (((M x).up a.le).trans_eq (w.1 x))
  by_cases b : index d l-1<j
  · rw [show slot d l i=index d l-1 by dsimp [i,slot,index] at *;omega,w.2]
    exact top_unique ((w.2 x).ge.trans ((M x).up b.le))
  rw [show slot d l i=j by dsimp [i,slot,index] at *;omega]

theorem reads (r : Realized M d l) : Ordinary M ∧ Span M d l := by
  obtain ⟨T,t,e⟩ := r
  let D := PerversePeriods.canonical P 0
  have g := e _ D
  have s := DeligneSubquotient.span T t
  refine ⟨⟨?_,?_,?_,?_⟩,s⟩
  · intro x
    have a := BoundaryMixed.top T g x (p:=0) (by rw [t.2.2.2];exact fun _ => le_rfl)
    rw [t.2.1] at a
    exact ⟨bot_unique (((M x).up (show -1 ≤ index d 0-1 by unfold index;omega)).trans_eq (s.1 x)),a⟩
  · intro j
    obtain ⟨i,h⟩ := slot_choice s j
    rw [h,←t.1]
    exact g.parallel i
  · intro a E;rw [←t.2.1];exact (e a E).filtered
  intro a E j p
  obtain ⟨i,h⟩ := slot_choice s j
  have b : Antitone T.G := by rw [t.2.1];exact fun _ _ a x => (M x).down a
  rw [joint,h,←t.1,←t.2.1]
  exact MixedFlags.joint_step T.graded g.rising b _ (BoundaryMixed.weight T (e _ E)) (e _ E).filtered.step i p

theorem conditions (s : Ordinary M) {a : ℤ} (D : PerversePeriods.Realization P a)
    (w : Fin (l+1) → ℤ) (m : Monotone w) : MixedFlags.Conditions (W M ∘ w) (F M) D :=
  ⟨fun i x => (M x).up (m (by change i.val ≤ i.val+1;omega)),fun i => s.parallel (w i),s.hodge _ D⟩

theorem realizes (s : Ordinary M) (e : Span M d l) (B : Layers M d l) (t : Flat B) : Realized M d l :=
  ⟨DeligneSystems.system B e t,⟨rfl,rfl,rfl,rfl⟩,fun _ D => conditions s D _ (DeligneSystems.monotone d l)⟩


end SharpPeriods.SaitoPolarizations
