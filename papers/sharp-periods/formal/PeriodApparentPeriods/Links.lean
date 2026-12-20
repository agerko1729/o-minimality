module

public import PeriodApparentPeriods.Betti
public import PeriodGeometricComparison.Transport

@[expose] public section

/-!
# Local systems extending the cycle transport supply horizontal frames
-/

namespace SharpPeriods.ApparentPeriods

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## A local comparison between cycle classes and horizontal sections
-/

section gLink

open scoped Classical Topology AlgebraicGeometry Schemes
open GeometricDiagram (FlatCycles)
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable [Smooth X.hom] {M : X.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (i : Schemes.Point X → Schemes.Point S) (F : Connection M)

structure Link where
  cont : Continuous i
  cycle : ∀ x, P.cycles (i x) ≃ₗ[ℂ] Dual M x
  flat : ∀ U, IsOpen U → ∀ s, Flat P U s → Horizontal F (i ⁻¹' U) (fun x => cycle x (s (i x)))

theorem horizontal_path {O : Set (Schemes.Point X)} (hO : IsOpen O) {w : DualSection M}
    (hw : Horizontal F O w) {x y} (γ : Path x y) (hγ : ∀ t, γ t ∈ O) :
    w y = parallel F (.mk γ) (w x) := by
  have ht : Along F γ (fun t => w (γ t)) := fun t => ⟨O,hO,hγ t,w,hw,.of_forall (fun _ => rfl)⟩
  have h₀ : HEq (w (γ 0)) (w x) := by rw [γ.source]
  have h₁ : HEq (w (γ 1)) (w y) := by rw [γ.target]
  exact eq_of_heq (h₁.symm.trans (along_monodromy F γ _ ht h₀))

theorem horizontal_of_paths {O : Set (Schemes.Point X)} (hO : IsOpen O) (w : DualSection M)
    (h : ∀ {x y} (γ : Path x y), (∀ t, γ t ∈ O) → w y = parallel F (.mk γ) (w x)) :
    Horizontal F O w := by
  apply RationalTransport.localized
  intro x hx
  obtain ⟨D,hD,_⟩ := solutions F x univ_mem
  obtain ⟨c,hc⟩ := (D.basis x hD).surjective (w x)
  refine ⟨D.O,hD,D.family c,D.flat _,?_⟩
  rw [D.eqn] at hc
  filter_upwards [(RelativeBetti.contracts_scheme X).joins _ _ (inter_mem (hO.mem_nhds hx) (D.opened.mem_nhds hD))]
    with y hy
  obtain ⟨γ,hγ⟩ := hy
  rw [h γ (fun t => (hγ t).1),horizontal_path F D.opened (D.flat _) γ (fun t => (hγ t).2),hc]

def ofTransport (hi : Continuous i) (e : ∀ x, P.cycles (i x) ≃ₗ[ℂ] Dual M x)
    (h : ∀ {x y} (γ : Path x y) (a b), P.Travels (γ.map hi) a b → e y b = parallel F (.mk γ) (e x a)) :
    Link P i F where
  cont := hi
  cycle := e
  flat _ hO _ hs := horizontal_of_paths F (hO.preimage hi) _ fun γ hγ => h γ _ _ (hs (γ.map hi) hγ)

end gLink

/-!
## Local systems extending the cycle transport supply horizontal frames
-/

section gFrame

open scoped Classical Topology AlgebraicGeometry Schemes
open GeometricDiagram (FlatCycles)
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable [Smooth X.hom] {M : X.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (i : Schemes.Point X → Schemes.Point S) (F : Connection M)

variable {P i F} (e : Link P i F)

def Link.frame (D : Betti P) : Local F where
  O := i ⁻¹' D.O
  opened := D.opened.preimage e.cont
  r := D.r
  basis x hx := (D.basis (i x) hx).trans (e.cycle x)
  family c x := e.cycle x (D.family c (i x))
  eqn x hx c := congrArg (e.cycle x) (D.eqn _ hx c)
  flat c := e.flat _ D.opened _ (D.flat c)

omit [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
include e in
theorem Link.framed : ApparentFrames.Framed F i := by
  intro z
  obtain ⟨D,hD⟩ := betti P z
  exact ⟨D.O,D.opened.mem_nhds hD,e.frame D,Subset.rfl⟩

def compatible {Q : Pair X} (j : X ⟶ S) (C : GeometricComparison.Compatible P Q j)
    (D : Image Q) : Link P (Schemes.along j) D.F := by
  let E := fun x => (C.toCycle x).symm.trans (D.dual x)
  refine ofTransport P _ _ (Schemes.continuous_along _) E ?_
  intro x y γ a b hab
  obtain ⟨a',rfl⟩ := (C.toCycle x).surjective a
  obtain ⟨b',hb,_⟩ := RelativeBetti.Local.travels Q.space Q.degree γ Q.stable a'
  change Q.cycles y at b'
  have hb' := C.along γ hb
  have he : C.toCycle y b' = b := ((travel_iff ..).mp hb').symm.trans ((travel_iff ..).mp hab)
  rw [← he]
  simp only [E,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact D.travel γ hb

end gFrame

end
end SharpPeriods.ApparentPeriods
