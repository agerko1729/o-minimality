module

public import PeriodNearby.Scale

@[expose] public section

/-!
# Regular singularity with rational exponents is closed under arbitrary differential extensions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule Function

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {E : EulerOp R M} {D : EulerOp R N} {f : M →ₗ[R] N} (h : Morphism E D f)
  [IsNoetherianRing R]

include h in
theorem extend_kernel (he : Leibniz E) (hf : Surjective f)
    (hn : Injective (fun x : N => D.t • x)) (hd : Regular D)
    {P : Submodule R M} {p : List ℚ} (hP : P.FG) (hp : E.Tame P p) (hp₀ : P ≤ f.ker)
    (hc : ∀ x ∈ f.ker, ∃ n : ℕ, E.t^n • x ∈ P) : Regular E := by
  obtain ⟨Q,q,hQ,hfull,ht⟩ := hd
  obtain ⟨L,hL,hm⟩ := finite_lift hf hQ
  obtain ⟨U,hU,hker,herr⟩ := finite_error h he hL (hm.symm ▸ ht.stable)
  let W := U ⊔ (L ⊓ f.ker)
  have hW : W.FG := hU.sup (hL.of_le inf_le_left)
  have hW' : W ≤ f.ker := sup_le hker inf_le_right
  obtain ⟨k,hk⟩ := uniform hW (fun x hx => hc x (hW' hx))
  let V := P ⊔ lower L (E.t^k)
  have hV : E.Stable V := scaled_stable k hp.stable herr ((lower_mono le_sup_left _).trans hk)
  have hm' : V.map f = lower Q (D.t^k) := by unfold V; rw [scaled_image hp₀,hm,h.t]
  have hinj (l : ℕ) : Injective (fun x : N => E.t^l • x) := by
    rw [h.t]
    induction l with
    | zero => simp only [pow_zero,one_smul]; exact injective_id
    | succ l ih =>
      rw [pow_succ']
      simp only [mul_smul]
      exact hn.comp ih
  have hs : V ⊓ f.ker = P := scaled_ker hp₀ _ (hinj k) ((lower_mono le_sup_right _).trans hk)
  refine ⟨V,q.map (· + (k:ℚ)) ++ p,hP.sup (hL.map _),?_,?_⟩
  · refine glue_full h (fun x hx => ?_) (hm'.symm ▸ full_lower hfull k)
    obtain ⟨m,hm⟩ := hc x hx
    exact ⟨m,(show P ≤ V from le_sup_left) hm⟩
  · exact glue_tame h hV (hs.symm ▸ hp) (hm'.symm ▸ tame_shift ht k)

variable {U : Type*} [AddCommGroup U] [Module R U] {C : EulerOp R U} {g : U →ₗ[R] M}

include h in
theorem extension (i : Morphism C E g) (he : Leibniz E) (hgf : g.range = f.ker)
    (hf : Surjective f) (hn : Injective (fun x : N => D.t • x))
    (hc : Regular C) (hd : Regular D) : Regular E := by
  obtain ⟨P,p,hP,hfull,ht⟩ := hc
  refine extend_kernel h he hf hn hd (hP.map g) (i.image ht) ?_ ?_
  · rintro _ ⟨x,_,rfl⟩
    rw [← hgf]
    exact ⟨x,rfl⟩
  · intro x hx
    rw [← hgf] at hx
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨k,hk⟩ := hfull u
    exact ⟨k,_,hk,by rw [map_smul,i.t]⟩

end SharpPeriods.Nearby
