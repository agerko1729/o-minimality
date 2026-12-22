module

public import Speissegger.Recovery.SphereRescale
public import Speissegger.Recovery.SphereItinerary

@[expose] public section

/-!
# Embedding an unbounded parameter space into a compact analytic family

Each field may be multiplied by a different positive scalar. The
parameter embedding is definable and injective. Unrelated restrictions
on the section or on intermediate points are preserved exactly.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Sphere

set_option autoImplicit false

variable {A Q T : Type} {p : A → Q}

def place (p : A → Q) (w : A × T) := (p w.1,w.2)
def placed (p : A → Q) (D : Set (A × T)) := place p '' D

theorem placed_iff (hi : Function.Injective p) (D : Set (A × T)) (a : A) (x : T) :
    (p a,x) ∈ placed p D ↔ (a,x) ∈ D := by
  constructor
  · rintro ⟨⟨b,y⟩,hy,he⟩
    have h₁ : b = a := hi (congrArg Prod.fst he)
    have h₂ : y = x := congrArg Prod.snd he
    rwa [h₁,h₂] at hy
  exact fun h => ⟨(a,x),h,rfl⟩

theorem placed_slice (hi : Function.Injective p) (D : Set (A × T)) (a : A) :
    sliceAt (placed p D) (p a) = sliceAt D a :=
  Set.ext (placed_iff hi D a)

theorem placed_miss (D : Set (A × T)) {q : Q} (h : q ∉ range p) :
    sliceAt (placed p D) q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨⟨a,z⟩,_,he⟩
  exact h ⟨a,congrArg Prod.fst he⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {V : A × Space → Space} {U : Q × Space → Space} {B : Set Q} {L : Set Atom}

theorem place_definable (hp : DefMap L univ p) : DefMap L univ (place (T := T) p) := by
  let z := DefMap.var (T := L) (X := A × T)
  exact (z.fst.map hp).pair z.snd

theorem placed_definable {D : Set (A × T)} (hp : DefMap L univ p) (hd : Definable L D) :
    Definable L (placed p D) :=
  ((place_definable hp).restrict hd (subset_univ _)).image

structure Embeds (V : A × Space → Space) (p : A → Q) (B : Set Q) (U : Q × Space → Space) : Prop where
  compact : IsCompact B
  known : Definable sourceAtoms B
  analytic : Intrinsic B U
  tangent : ∀ q ∈ B, Tangent (fun z => U (q,z))
  param : DefMap sourceAtoms univ p
  inj : Function.Injective p
  lands : ∀ m, p m ∈ B
  rate : ∀ m, ∃ r > (0:ℝ), speeds (fun z => V (m,z)) (fun z => U (p m,z)) r

theorem Embeds.marked {H W : Set (A × Space)} (h : Embeds V p B U)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hsw : ∀ w ∈ W, w.2 ∈ globe) (hconn : ∀ a, IsPreconnected (sliceAt W a))
    (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (markedReturns V W H) := by
  let W' := placed p W
  let H' := placed p H
  have hw' : W' ⊆ B ×ˢ globe := by
    rintro _ ⟨⟨a,z⟩,hz,rfl⟩
    exact ⟨h.lands a,hsw _ hz⟩
  have hs (q : Q) : IsPreconnected (sliceAt W' q) ∧ Disjoint (sliceAt H' q) (sliceAt W' q) := by
    by_cases hq : q ∈ range p
    · obtain ⟨a,rfl⟩ := hq
      rw [placed_slice h.inj,placed_slice h.inj]
      exact ⟨hconn a,hd a⟩
    rw [placed_miss W hq]
    exact ⟨isPreconnected_empty,disjoint_empty _⟩
  have ht := intrinsic_marks h.compact h.known h.analytic h.tangent
    (placed_definable h.param hw) (placed_definable h.param hh) hw'
    (fun q _ => (hs q).1) (fun q _ => (hs q).2)
  let f := fun w : (A × Pair) × Space => (place p w.1,w.2)
  have he : markedReturns V W H = {w | f w ∈ markedReturns U W' H'} := by
    ext ⟨⟨a,x,y⟩,z⟩
    change (_ ∧ _ ∧ Marked _ (sliceAt H a) x y z) ↔
      (p a,x) ∈ W' ∧ (p a,y) ∈ W' ∧ Marked (fun w => U (p a,w)) (sliceAt H' (p a)) x y z
    rw [placed_iff h.inj W,placed_iff h.inj W,placed_slice h.inj H]
    obtain ⟨r,hr,hs⟩ := h.rate a
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun hm => hm.faster hr hs,fun hm => hm.faster (inv_pos.mpr hr) (hs.symm hr)⟩
  rw [he]
  let q := DefMap.var (T := sourceAtoms) (X := (A × Pair) × Space)
  exact ((q.fst.map (place_definable h.param)).pair q.snd).test ht

theorem Embeds.returns {H W : Set (A × Space)} (h : Embeds V p B U)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hsw : ∀ w ∈ W, w.2 ∈ globe) (hconn : ∀ a, IsPreconnected (sliceAt W a))
    (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (Sphere.returns V W H) :=
  returns_of_marks (h.marked hw hh hsw hconn hd)

end Speissegger.Sphere
