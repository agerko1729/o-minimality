module

public import PeriodFreeConnection.Flat
public import PeriodAlgebraicBundle.Connection

@[expose] public section

/-!
# Compatibility with restriction and coordinate vector fields
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
  (f : A →ₐ[ℂ] B) {V : Type} [AddCommGroup V] [Module B V] (e : Module.Basis (Fin r) B V)
  (δ : Derivation ℂ B B)

theorem flat_component {i : Fin n} (h : FormalConnection.Related f (D.component i) δ)
    (w : Fin r → A) :
    (flat D F f e).apply δ (copy f e w) = copy f e (F.apply (D.component i) w) := by
  have d (j) : δ (f (D.x j)) = if i=j then 1 else 0 := by
    rw [h]
    change f ((D.frame i).op (D.x j)) = _
    rw [D.dual]
    split_ifs <;> simp
  rw [flat_copy]
  simp [d]

variable {C W : Type} [CommRing C] [Algebra ℂ C] [AddCommGroup W] [Module C W]
  (g : B →ₐ[ℂ] C) (t : Module.Basis (Fin r) C W) (q : V →+ W)
  (hs : ∀ b w, q (b • w) = g b • q w) (hb : ∀ i, q (e i) = t i)

include hs hb in
theorem natural_copy (w : Fin r → A) : q (copy f e w) = copy (g.comp f) t w := by
  simp only [copy,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,hs,hb,AlgHom.comp_apply]

include hs hb in
theorem natural (ε : Derivation ℂ C C) (h : FormalConnection.Related g δ ε) (w : V) :
    q ((flat D F f e).apply δ w) = (flat D F (g.comp f) t).apply ε (q w) := by
  let f₁ := flat D F f e
  let f₂ := flat D F (g.comp f) t
  have hc (v) : q (f₁.apply δ (copy f e v)) = f₂.apply ε (copy (g.comp f) t v) := by
    simp only [f₁,f₂,flat_copy,map_sum,hs,natural_copy f e g t q hs hb,AlgHom.comp_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [h]
  have he (i) : q (f₁.apply δ (e i)) = f₂.apply ε (t i) := by
    simpa only [copy_standard] using hc (standard A r i)
  change q (f₁.apply δ w) = f₂.apply ε (q w)
  rw [← e.sum_repr w]
  simp only [map_sum,f₁.leibniz,map_add,hs,hb,he,f₂.leibniz]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

end SharpPeriods.FreeConnection
