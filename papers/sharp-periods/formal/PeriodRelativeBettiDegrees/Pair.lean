module

public import PeriodRelativeBettiDegrees.Scheme

@[expose] public section

/-!
# Eventual vanishing in relative singular homology at every geometric point
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Degrees

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Cycles.Transport
open scoped Classical Schemes

def Ends (P : TopPair.{0}) : Prop := ∃ n : ℕ, ∀ k ≥ n, Subsingleton (HZ P k)

theorem relative (P : TopPair.{0}) (h : Bounded P.right) (h' : Bounded P.left) : Ends P := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  refine ⟨max n (m+1),fun k hk => ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    let A := singularPair P
    let _ : Subsingleton (A.right.homology (C := ModuleCat.{0} ℤ) Z (k+1)) := hn _ (by omega)
    let _ : Subsingleton (A.left.homology (C := ModuleCat.{0} ℤ) Z k) := hm _ (by omega)
    have hs : Function.Surjective (A.homologyπ Z (k+1)) := by
      intro x
      have hz : (A.homologyδ Z (k+1) k rfl) x = 0 := Subsingleton.elim _ _
      exact ((A.homology_exact₃ Z (k+1) k rfl).moduleCat_range_eq_ker.ge) hz
    exact hs.subsingleton

variable {S X Y : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]

theorem closed : Ends (pair (range (Schemes.along i))) := by
  let _ := IntegralChains.of_closed i
  let _ := IntegralChains.compact i
  exact relative _ (scheme X) ((scheme Y).homeo (Schemes.closed_embedding i).isEmbedding.toHomeomorph)

theorem point (s : Schemes.Point S) [IsClosedImmersion s.left] : Ends (Schemes.actual p i s) := by
  let _ := IntegralChains.of_closed (Schemes.inclusion p s)
  let _ := IntegralChains.compact (Schemes.inclusion p s)
  exact closed (Schemes.fiberMap p s i)

end SharpPeriods.RelativeBetti.Degrees
