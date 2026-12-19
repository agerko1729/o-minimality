module

public import PeriodNearby.Ramification

@[expose] public section

/-!
# Pulling back a logarithmic lattice after ramification
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule Function

namespace Ramified

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N]
  {E : EulerOp R M} {D : EulerOp S N} {f : M →ₗ[R] N} {e : ℕ}
  (h : Ramified E D f e)

include h

theorem pull {P : Submodule S N} {q : List ℚ} (hp : D.Tame P q)
    (hm : Surjective (fun x : M => E.t • x)) (hn : Injective (fun y : N => E.t • y)) :
    E.Tame ((P.restrictScalars R).comap f) ((translates q e).map (· / (e:ℚ))) := by
  constructor
  · intro x hx
    change f (E.op x) ∈ P
    rw [h.op]
    exact P.smul_mem _ (hp.stable hx)
  intro x hx
  let v := translates q e
  obtain ⟨z,hz⟩ := hm (E.run (v.map (· / (e:ℚ))) x)
  obtain ⟨y,hy,he⟩ := translated hp e (show f x ∈ P from hx)
  obtain ⟨u,hu⟩ := h.parameter
  let a := D.constants ((e:ℚ)⁻¹ ^ v.length)
  have hw : E.t • f z = D.t^e • a • y := by
    change E.t • z = _ at hz
    change D.t^e • y = D.run v (f x) at he
    rw [← map_smul,hz,h.run,← he,smul_comm]
  have hv : f z = (↑u⁻¹ : S) • a • y := hn (by
    change E.t • f z = E.t • ((↑u⁻¹ : S) • a • y)
    rw [hw,← IsScalarTower.algebraMap_smul S E.t,hu,mul_comm,mul_smul,
      smul_smul (u:S) (↑u⁻¹ : S),Units.mul_inv,one_smul])
  refine ⟨z,?_,hz⟩
  change f z ∈ P
  rw [hv]
  exact P.smul_mem _ (P.smul_mem _ hy)

theorem descend (hm : Surjective (fun x : M => E.t • x)) (hn : Injective (fun y : N => E.t • y))
    (hf : ∀ P : Submodule S N, P.FG → ((P.restrictScalars R).comap f).FG)
    (hd : Regular D) : Regular E := by
  obtain ⟨P,q,hP,hfull,ht⟩ := hd
  exact ⟨_,_,hf P hP,h.full hfull,h.pull ht hm hn⟩

end Ramified

end SharpPeriods.Nearby
