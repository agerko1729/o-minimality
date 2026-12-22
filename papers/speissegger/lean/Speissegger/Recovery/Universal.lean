module

public import Speissegger.Recovery.Crossings
public import Speissegger.Recovery

@[expose] public section

/-!
# From definable monotone arcs to joint definability of first returns

The endpoint and marking arguments follow DulacOmin.ReturnDefinable.
The hypothesis on the monotone arc relation allows auxiliary
definable parameters. The velocity need only be analytic in phase.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {T : Set Atom} {H W : Set (A × Plane)}

def MonotoneFamily (T : Set Atom) (V : A × Plane → Plane) :=
  ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {p : Q → A} {D : Set (Q × Plane)}, DefMap T univ p → Definable T D →
      ∀ i, Definable T (Cone.mono (liftField p V) D (Geometry.axis i))

theorem global_chains (hm : MonotoneFamily T V)
    (hh : Definable T H) (n : ℕ) : Definable T (chains V H n) := by
  induction n with
  | zero =>
    let V' := fun w : (A × Ends) × Plane => V (w.1.1,w.2)
    let H' := {w : (A × Ends) × Plane | (w.1.1,w.2) ∈ H ∨ w.2 = w.1.2.1 ∨ w.2 = w.1.2.2}
    let p := DefMap.var (T := T) (X := (A × Ends) × Plane)
    let q := DefMap.var (T := T) (X := A × Ends)
    have hh' : Definable T H' := ((p.fst.fst.pair p.snd).test hh).union
      ((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd))
    let M := fun i => {w : A × Ends | (w,w.2) ∈ Cone.mono V' H' (Geometry.axis i)}
    have he : chains V H 0 = M true ∪ M false := by
      ext w
      constructor
      · rintro ⟨_ | _, h⟩
        · exact .inr h
        · exact .inl h
      rintro (h | h)
      · exact ⟨true,h⟩
      exact ⟨false,h⟩
    rw [he]
    exact ((q.pair q.snd).test (hm q.fst hh' true)).union
      ((q.pair q.snd).test (hm q.fst hh' false))
  | succ n ih =>
    exact ih.union (joints_definable hh ih).ex

theorem global_marks_of_depth (hm : MonotoneFamily T V)
    (hw : Definable T W) (hh : Definable T H) (n : ℕ)
    (hb : ∀ a γ t, Segment (fun z => V (a,z)) (sliceAt H a) γ 0 t →
      γ 0 ∈ sliceAt W a → γ t ∈ sliceAt W a → Bounded (fun z => V (a,z)) (sliceAt H a) γ t n) :
    Definable T (markedReturns V W H) := by
  have hc := global_chains hm hh n
  let p := DefMap.var (T := T) (X := (A × Ends) × Plane)
  have he : markedReturns V W H = {w | (w.1.1,w.1.2.1) ∈ W ∧ (w.1.1,w.1.2.2) ∈ W ∧
      (((w.2 = w.1.2.1 ∨ w.2 = w.1.2.2) ∧ w.1 ∈ chains V H n) ∨ w ∈ joints V H n)} := by
    refine Set.ext fun ⟨⟨a,x,y⟩,z⟩ => and_congr_right fun hx => and_congr_right fun hy => ?_
    exact marked_iff (fun γ t hs h₀ h₁ => hb a γ t hs (h₀.symm ▸ hx) (h₁.symm ▸ hy))
  rw [he]
  exact ((p.fst.fst.pair p.fst.snd.fst).test hw).inter
    (((p.fst.fst.pair p.fst.snd.snd).test hw).inter
    ((((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd)).inter
    (p.fst.test hc)).union (joints_definable hh hc)))

theorem global_marks (hm : MonotoneFamily T V) (hbound : PlanarBound T)
    (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) (hv : DefMap T univ V) (hw : Definable T W) (hh : Definable T H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable T (markedReturns V W H) := by
  obtain ⟨n,hn⟩ := family_depth hbound ha hv hw hc
  exact global_marks_of_depth hm hw hh n fun a => hn a _ (hd a)

theorem global_returns (hm : MonotoneFamily T V) (hbound : PlanarBound T)
    (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) (hv : DefMap T univ V) (hw : Definable T W) (hh : Definable T H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable T (returns V W H) :=
  returns_definable_of_marks (global_marks hm hbound ha hv hw hh hc hd)

end Speissegger.Recovery

