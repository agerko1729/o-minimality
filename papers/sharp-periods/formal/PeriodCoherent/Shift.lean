module

public import PeriodCoherent.Bounds

@[expose] public section

/-!
# Dimension shifting along a homogeneous presentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul Submodule

namespace Pieces

variable {ι A M : Type*} [Fintype ι] [LinearOrder ι] [CommRing A] [IsNoetherianRing A]
  [AddCommGroup M] [Module A M] [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M]
  (W : Pieces ι A M) (c : ℤ) {j : ℕ} (d : Fin j → ℤ) (f : Free ι A j →ₗ[Poly ι A] M)
  (h : ∀ b, ((twist ι A d).piece b).map (f.restrictScalars A) = W.piece b)

include h in
theorem shift {n : ℕ} (hf : (twist ι A d).bounded c 0) (hk : (relations d f).bounded c (n+1)) :
    W.bounded c n := by
  let B := (boundary (Free ι A j) (vars ι A)).restrictScalars A
  let P := (push (vars ι A) f).restrictScalars A
  let X := (twist ι A d).sections c
  have comm (x) : P (B x) = boundary M (vars ι A) (P x) := push_commutes _ _ x
  obtain ⟨L,hL,hf⟩ := hf
  obtain ⟨H,hH,hk⟩ := hk
  obtain ⟨F,hF,hfg,hpre⟩ := finite_preimage B X hH
  refine ⟨(L ⊔ F).map P,(hL.sup hfg).map P,fun x hx hn hz => ?_⟩
  obtain ⟨y,hy,hyn,he⟩ := W.lift_high d f h c hx hn
  change P y = x at he
  have hBy : B y ∈ (relations d f).sections c := by
    refine (sec_relations d f c _).mpr ⟨(twist ι A d).boundary_mem c hy,?_⟩
    change P (B y) = 0
    rw [comm,he,hz]
  obtain ⟨z,hz,herr⟩ := hk _ hBy (high_next hyn) (boundary_square _ y)
  obtain ⟨hz',hz₀⟩ := (sec_relations d f c _).mp hz
  change P z = 0 at hz₀
  have ht : B (y-z) ∈ H := by rw [map_sub]; exact herr
  obtain ⟨t,ht,hte⟩ := hpre _ (X.sub_mem hy hz') ht
  have hclosed : B (y-z-t) = 0 := by rw [map_sub,hte,sub_self]
  obtain ⟨v,hv,hv'⟩ := hf _ (X.sub_mem (X.sub_mem hy hz') (hF ht)) (fun _ hu => by omega) hclosed
  refine ⟨P v,W.sec_map d f h c hv,⟨(y-z-t-B v) + t,add_mem_sup hv' ht,?_⟩⟩
  rw [map_add,map_sub,map_sub,map_sub,comm,he,hz₀,sub_zero]
  abel

end Pieces

end SharpPeriods.Coherent
