module

public import PeriodTateVariation.Grade

@[expose] public section

/-!
# Finite monodromy of a weight quotient
-/

noncomputable section

namespace SharpPeriods.TateVariation

open Set Function Filter AlgebraicGeometry GeometricPeriods
open scoped Classical ComplexOrder Schemes Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}


open RelativeBetti.Monodromy (forms)
open RationalHodge (Agrees)
open AdmissibleBetti (Filtration Weights)
variable {W : Filtration P l} {c : Fin l → ℤ} (w : Weights W c)
  (i : Fin l) {s t u : Schemes.Point S}
open FiniteHodge (pull Bil Positive)
variable (γ : Path s t)

def orbit (s t : Schemes.Point S) := range (fun γ : Path s t => act w i γ)

def Bounded := ∀ i s,(orbit w i s s).Finite

theorem pre_injective : Injective (fun f : V W i t ≃ₗ[ℂ] V W i u => (act w i γ).trans f) := by
  intro f g e
  refine LinearEquiv.ext fun a => ?_
  obtain ⟨v,rfl⟩ := (act w i γ).surjective a
  exact DFunLike.congr_fun e v

theorem preimage :
    (fun f : V W i t ≃ₗ[ℂ] V W i u => (act w i γ).trans f) '' orbit w i t u=orbit w i s u := by
  ext f
  constructor
  · rintro ⟨_,⟨δ,rfl⟩,rfl⟩
    exact ⟨γ.trans δ,join w i γ δ⟩
  rintro ⟨δ,rfl⟩
  refine ⟨_,⟨γ.symm.trans δ,rfl⟩,LinearEquiv.ext fun v => ?_⟩
  change act w i (γ.symm.trans δ) (act w i γ v)=_
  rw [join,LinearEquiv.trans_apply,undo]

theorem bounded (h : Bounded w) (s t : Schemes.Point S) : (orbit w i s t).Finite := by
  by_cases e : Joined s t
  · rw [← preimage w i e.somePath]
    exact (h i t).image _
  exact finite_empty.subset (fun _ ⟨δ,_⟩ => (e ⟨δ⟩).elim)

variable (h : Bounded w)
def maps (s t : Schemes.Point S) := (bounded w i h s t).toFinset

theorem maps_eq : (maps w i h t u).image (fun f => (act w i γ).trans f)=maps w i h s u := by
  apply Finset.coe_injective
  simp only [maps,Finset.coe_image,Set.Finite.coe_toFinset,preimage]


end SharpPeriods.TateVariation
