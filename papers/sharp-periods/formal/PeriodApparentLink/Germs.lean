module

public import PeriodApparentComplement.Theorem
public import PeriodApparentPeriods.Theorem

@[expose] public section

/-!
# Continuing a cycle identification to the missing fibers
-/

namespace SharpPeriods.ApparentLink

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods ApparentComplement

set_option autoImplicit false

noncomputable section

/-!
## Horizontal sections determined along a dense comparison map
-/

section kPartial

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] [Smooth X.hom]
  {M : X.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (P : Pair S) {Y : Type} [TopologicalSpace Y] (i : Y → Schemes.Point X)
  (j : Schemes.Point X → Schemes.Point S) (F : Connection M)

/-- A fiberwise identification preserving local transport on curves in the source. -/
structure Partial where
  cycle : ∀ y, P.cycles (j (i y)) ≃ₗ[ℂ] Dual M (i y)
  flat : ∀ (U) (_ : IsOpen U) s, Flat P U s → ∀ (γ : unitInterval → Y), Continuous γ →
    (∀ t, j (i (γ t)) ∈ U) → Along F (i ∘ γ) (fun t => cycle (γ t) (s (j (i (γ t)))))

variable {P i j F}
theorem unique (hi : ConnectedLift i) {x : Schemes.Point X} {U V : Set (Schemes.Point X)}
    (hU : IsOpen U) (hV : IsOpen V) (hx : x ∈ U) (hy : x ∈ V)
    {u v : DualSection M} (hu : Horizontal F U u) (hv : Horizontal F V v)
    (he : ∀ y, i y ∈ U → i y ∈ V → u (i y) = v (i y)) : u x = v x := by
  have hh := (RelativeBetti.contracts_scheme X).joins x _ ((hU.inter hV).mem_nhds ⟨hx,hy⟩)
  obtain ⟨a,γ,hγ⟩ := hi.at hh
  have ha : i a ∈ U ∩ V := γ.target ▸ hγ 1
  apply (parallel F (.mk γ)).injective
  rw [← horizontal_path F hU hu γ (fun t => (hγ t).1),← horizontal_path F hV hv γ (fun t => (hγ t).2)]
  exact he a ha.1 ha.2

theorem Partial.path (e : Partial P i j F) (hi : Continuous i)
    {U : Set (Schemes.Point S)} (ho : IsOpen U) {s : Cycles P} (hs : Flat P U s)
    {a b} (γ : Path a b) (hγ : ∀ t, j (i (γ t)) ∈ U) :
    e.cycle b (s (j (i b))) = parallel F (.mk (γ.map hi)) (e.cycle a (s (j (i a)))) := by
  let u := fun y => e.cycle y (s (j (i y)))
  have he : Along F (γ.map hi) (fun t => u (γ t)) := e.flat U ho s hs γ γ.continuous hγ
  have h₀ : HEq (u (γ 0)) (u a) := by rw [γ.source]
  have h₁ : HEq (u (γ 1)) (u b) := by rw [γ.target]
  exact eq_of_heq (h₁.symm.trans (along_monodromy F (γ.map hi) _ he h₀))

end kPartial

/-!
## Continuing a cycle identification to the missing fibers
-/

section kLocal

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] [Smooth X.hom]
  {M : X.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (P : Pair S) {Y : Type} [TopologicalSpace Y] (i : Y → Schemes.Point X)
  (j : Schemes.Point X → Schemes.Point S) (F : Connection M)

variable {P i j F}
omit [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem cut {U V : Set (Schemes.Point X)} {u : DualSection M} (h : Horizontal F U u) (hv : V ⊆ U) :
    Horizontal F V u where
  analytic p x hp hx := h.analytic p x hp (hv hx)
  rule p x hp hx := h.rule p x hp (hv hx)

namespace Partial
variable (e : Partial P i j F) (hi : ConnectedLift i) (hj : Continuous j) (x : Schemes.Point X)

def Germ (b : P.cycles (j x) ≃ₗ[ℂ] Dual M x) :=
  ∀ U, IsOpen U → j x ∈ U → ∀ c, Flat P U c → ∃ (W : Set (Schemes.Point X)) (w : DualSection M),
    IsOpen W ∧ x ∈ W ∧ Horizontal F W w ∧ w x = b (c (j x)) ∧
      ∀ a, i a ∈ W → w (i a) = e.cycle a (c (j (i a)))

include hi hj in
theorem exists_germ : ∃ b, e.Germ x b := by
  obtain ⟨D,hD⟩ := betti P (j x)
  obtain ⟨A,hA,_⟩ := solutions F x univ_mem
  let T := A.O ∩ j ⁻¹' D.O
  have ht : T ∈ 𝓝 x := inter_mem (A.opened.mem_nhds hA) (hj.continuousAt (D.opened.mem_nhds hD))
  obtain ⟨V,hV,hv⟩ := hi.join x T ht
  obtain ⟨a,ha,ha'⟩ := hi.at (inter_mem ht hV)
  let k := ((D.basis _ ha.2).trans (e.cycle a)).trans (A.basis _ ha.1).symm
  have he (b : Space D.r) (z : Y) (hz : i z ∈ V) :
      A.family (k b) (i z) = e.cycle z (D.family b (j (i z))) := by
    obtain ⟨γ,hγ⟩ := hv a z ha' hz
    rw [horizontal_path F A.opened (A.flat _) (γ.map hi.continuous) (fun t => (hγ t).1),
      e.path hi.continuous D.opened (D.flat _) γ (fun t => (hγ t).2)]
    congr 1
    rw [← A.eqn _ ha.1,← D.eqn _ ha.2]
    exact (A.basis _ ha.1).apply_symm_apply _
  refine ⟨((D.basis _ hD).symm.trans k).trans (A.basis _ hA),fun U ho hx c hc => ?_⟩
  let b := (D.basis _ hD).symm (c (j x))
  have hb : D.family b (j x) = c (j x) := by rw [← D.eqn _ hD]; exact (D.basis _ hD).apply_symm_apply _
  have hbb := Flat.unique P (D.flat b) hc (D.opened.mem_nhds hD) (ho.mem_nhds hx) hb
  obtain ⟨W,hW,hw,hx'⟩ := mem_nhds_iff.mp (inter_mem ht (inter_mem hV (hj.continuousAt hbb)))
  refine ⟨W,A.family (k b),hw,hx',cut (A.flat _) (fun _ hz => (hW hz).1.1),(A.eqn _ hA _).symm,?_⟩
  intro z hz
  rw [he _ _ (hW hz).2.1]
  exact congrArg (e.cycle z) (hW hz).2.2
end Partial

end kLocal

end
end SharpPeriods.ApparentLink
