module

public import PeriodRelativeBettiResolve.Project
public import PeriodDiagram.Rates

@[expose] public section

/-!
# Finite chains and the quotient by total boundaries
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set CategoryTheory Topology Cycles.Chains

variable {N : ℕ} {D E : Object} {f : E.Hom D} {X Y : TopCat.{0}} {i : C(Y,X)} {k : ℕ}

theorem computes (S : Span f i) (he : E.Exact) (hd : D.Exact) (hi : IsEmbedding i)
    (hk : k+2 ≤ N) (Q : Target (X := X) N f) (hQ : Q (.a 0) (by change 0 < N;omega) = S.first) :
    Computes (range i) k (project _ (read N f Q) k) ((system N f).cycles k) ((system N f).boundaries k) := by
  let H := S.computes k hi he hd
  have hh {x} (hx : x ∈ f.cone.grade k) : project _ (read N f Q) k (pack N f x) = S.project k x := by
    rw [sum_project N f (by omega) Q hx,hQ,S.value]
  refine ⟨fun hx => ?_,fun hx => ?_,fun hx h => ?_,fun c => ?_⟩
  · obtain ⟨x,hu,rfl⟩ := extend_cycle N f (by omega) hx
    rw [hh hu.1]
    exact H.cycle hu
  · obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨x,hx,rfl⟩ := pack_onto N f hz
    have h : f.cone.d x ∈ f.cone.bounds k := ⟨x,hx,rfl⟩
    rw [pack_d N f (by omega) hx,hh (f.cone.closed _ h).1]
    exact H.boundary h
  · obtain ⟨x,hu,rfl⟩ := extend_cycle N f (by omega) hx
    rw [hh hu.1] at h
    exact pack_bound N f (by omega) (H.kernel hu h)
  obtain ⟨x,hx,hv⟩ := H.onto c
  exact ⟨pack N f x,pack_cycle N f (by omega) hx,by rwa [hh hx.1]⟩

variable {G : Diagram.Shape} (L : Diagram.System G) (A : Set X) (p : ∀ j, C(L.X j,X)) (k : ℕ)

abbrev Resolves := Computes A k (project L p k) (L.cycles k) (L.boundaries k)

namespace Resolves

variable {L A p k} (h : Resolves L A p k)

theorem eq (x y : L.cycles k) : h.read x = h.read y ↔ L.same k x.val y.val := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,h.ker]
  rfl

def identify : L.H k → Cycles.Chains.H A k :=
  Quotient.lift h.read fun x y he => (eq h x y).mpr he

theorem bijective : Function.Bijective (identify h) := by
  constructor
  · intro x y he
    obtain ⟨u,rfl⟩ := L.project_surjective k x
    obtain ⟨v,rfl⟩ := L.project_surjective k y
    exact (L.class_eq k).mpr ((eq h _ _).mp he)
  intro z
  obtain ⟨x,hx⟩ := h.surjective z
  exact ⟨L.project k x,hx⟩

/-- The previously used period diagram class, and Mathlib's
relative singular homology of the actual pair. -/
def classes : L.H k ≃ Cycles.Chains.H A k := Equiv.ofBijective (identify h) (bijective h)

theorem represents (z : L.cycles k) : Represents A k (project L p k z.val) (classes h (L.project k z)) :=
  Computes.represents h z

end Resolves

end SharpPeriods.Hyperdescent.Pair
