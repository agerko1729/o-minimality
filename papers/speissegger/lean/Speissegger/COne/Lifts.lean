module

public import Speissegger.COne.Bands
public import DulacOmin.FamiliesMonotone

@[expose] public section

/-!
# A tangentially lifted set has finite transverse intersections

Only one differentiability point of a local selection of the
auxiliary witnesses is needed. This avoids assuming that a
first integral of a C¹ field is itself definable.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

structure Lifts (L : Set Atom) (V : Plane → Plane) (S : Set Plane) where
  Index : Type
  [finite : Finite Index]
  aux : Index → FiniteSpace
  rel : ∀ i, Set (Plane × (aux i).X)
  defined : ∀ i, Definable L (rel i)
  cover : ∀ x ∈ S, ∃ i z, (x,z) ∈ rel i
  tangent : ∀ i, Monotone.CurvesTangent V (rel i)

attribute [instance] Lifts.finite

variable {L : Set Atom} {V : Plane → Plane} {S : Set Plane} {γ v : ℝ → Plane}
  {I : Set ℝ}

theorem Lifts.transverse_finite (D : Lifts L V S) (ht : Tests L) (hγ : DefMap L univ γ)
    (hI : Definable L I) (hmem : ∀ t ∈ I, γ t ∈ S) (hd : ∀ t ∈ I, HasDerivAt γ (v t) t)
    (htr : ∀ t ∈ I, det (V (γ t)) (v t) ≠ 0) : I.Finite := by
  let R (i) := {w : ℝ × (D.aux i).X | w.1 ∈ I ∧ (γ w.1,w.2) ∈ D.rel i}
  have hR (i) : Definable L (R i) := by
    let p := DefMap.var (T := L) (X := ℝ × (D.aux i).X)
    exact (p.fst.test hI).inter (((p.fst.map hγ).pair p.snd).test (D.defined i))
  have hf (i) : (Prod.fst '' R i).Finite := by
    by_contra hi
    obtain ⟨t,f,hd',hg⟩ := differentiable_choice ht (hR i) hi
    have ht' := hg.self_of_nhds.1
    obtain ⟨r,hr⟩ := D.tangent i γ f t (hd _ ht').differentiableAt hd' (hg.mono fun _ h => h.2)
    apply htr t ht'
    rw [(hd t ht').unique hr]
    dsimp [det]
    ring
  apply (Set.finite_iUnion hf).subset
  intro t h
  obtain ⟨i,z,hz⟩ := D.cover _ (hmem t h)
  exact mem_iUnion_of_mem i ⟨(t,z),⟨h,hz⟩,rfl⟩

theorem Lifts.vertical_finite (D : Lifts L V S) (ht : Tests L) (hS : Definable L S)
    (hn : ∀ x ∈ S, (V x).1 ≠ 0) (x : ℝ) : {y : ℝ | (x,y) ∈ S}.Finite := by
  have hγ : DefMap L univ (fun y : ℝ => (x,y)) := (DefMap.const x).pair DefMap.var
  apply D.transverse_finite ht hγ (hγ.test hS) (fun _ h => h)
    (v := fun _ => (0,1)) (fun t _ => (hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  intro y hy
  simpa [det] using hn _ hy

theorem Lifts.transverse_subsingleton (D : Lifts L V S) (ht : Tests L)
    {f : ℝ → ℝ} (hf : DefMap L univ f) (hI : Definable L I)
    (hmem : ∀ t ∈ I, path f t ∈ S) (hsm : Smooth f I)
    (htr : ∀ t ∈ I, testDet V f t ≠ 0) : I.Subsingleton := by
  have hi := D.transverse_finite ht (DefMap.var.pair hf) hI hmem hsm.derivative htr
  exact hi.countable.isTotallyDisconnected _ Subset.rfl hsm.interval.isPreconnected

end Speissegger.COne
