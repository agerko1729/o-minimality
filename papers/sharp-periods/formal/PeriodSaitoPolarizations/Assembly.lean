module

public import PeriodSaitoPolarizations.Interval

@[expose] public section

/-!
# Integral polarizations in any interval determine the algebraic system in every shift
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

open DeligneGradedMap (Grade)
open FiniteHodge (Bil)
variable (v : Ordinary M) {a b : ℤ} {n : ℕ}

variable (C : Layers M d l) (j : Fin l)
abbrev turn (γ : Path x y) := act v γ (slot d l j.castSucc) (slot d l j.succ)
def Invariant := ∀j : Fin l,Preserved v (pairing (fun x => C x j))

theorem cls (γ : Path x y) (a : hi M d l x j) :
    (flags M d l).cls y j (travel (P:=P) γ a.val)=turn (d:=d) v j γ ((flags M d l).cls x j a.val) := by
  have e : (travel (P:=P) γ) a.val∈(flags M d l).high y j := (moves v γ _ a.val).mpr a.prop
  have f : a.val∈(flags M d l).high x j := a.prop
  unfold MixedComparison.Flags.cls
  rw [dite_eq_left e,dite_eq_left f]
  rfl

theorem real (γ : Path x y) (t : space M d x j) :
    (C y j).H.conjugate (turn (d:=d) v j γ t)=turn (d:=d) v j γ ((C x j).H.conjugate t) :=
  (C x j).real_eq _ _ _ (RationalHodge.lattice P γ 1 γ.target) (C y j) t

theorem values (p : Invariant v C) (γ : Path x y) (k t : hi M d l x j) :
    DeligneSystems.value C y j (travel (P:=P) γ k.val) (travel (P:=P) γ t.val)=DeligneSystems.value C x j k.val t.val := by
  unfold DeligneSystems.value
  erw [cls v j γ k,cls v j γ t,real v C j γ]
  exact p j x y γ _ _

theorem flat (p : Invariant v C) : Flat C := by
  rintro i s a ⟨U,hU,ha⟩ b ⟨T,hT,hb⟩ va vb
  filter_upwards [(RelativeBetti.contracts_scheme S).joins s (U∩T) (inter_mem hU hT)] with t ht
  obtain ⟨δ,hδ⟩ := ht
  rw [DeligneSystems.constant δ ha (fun t => (hδ t).1),DeligneSystems.constant δ hb (fun t => (hδ t).2)]
  exact values v C i p δ ⟨a s,va⟩ ⟨b s,vb⟩

theorem constructs (s : Span M d l) (h : All v) : Realized M d l := by
  choose A t using (grades_iff v s).mpr h
  let C : Layers M d l := fun x i => A i x
  exact realizes v s C (flat v C t)


end SharpPeriods.SaitoPolarizations
