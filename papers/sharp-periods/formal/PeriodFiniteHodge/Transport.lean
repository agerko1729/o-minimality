module

public import PeriodFiniteHodge.Paths
public import PeriodFiniteHodge.Lattice

@[expose] public section

/-!
# All transports to a base point form a finite orbit under finite monodromy
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

open AlgebraicBundle
variable {s t u : Schemes.Point S} (γ : Path s t) (δ : Path t u)

abbrev V (x : Schemes.Point S) := MixedComparison.V P x
def orbit (s t : Schemes.Point S) := range (fun γ : Path s t => Move P γ)

theorem pre_injective : Injective (fun f : V P t ≃ₗ[ℂ] V P u => (Move P γ).trans f) := by
  intro f g e
  refine LinearEquiv.ext fun a => ?_
  obtain ⟨v,rfl⟩ := (Move P γ).surjective a
  exact DFunLike.congr_fun e v

theorem preimage : (fun f : V P t ≃ₗ[ℂ] V P u => (Move P γ).trans f) '' orbit P t u = orbit P s u := by
  ext f
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨γ.trans w,join P γ w⟩
  rintro ⟨w,rfl⟩
  refine ⟨_,⟨γ.symm.trans w,rfl⟩,LinearEquiv.ext fun v => ?_⟩
  change Move P (γ.symm.trans w) (Move P γ v) = _
  rw [join,LinearEquiv.trans_apply,undo]

theorem bounded (h : FiniteMonodromy P) (s t : Schemes.Point S) : (orbit P s t).Finite := by
  by_cases he : Joined s t
  · rw [← preimage P he.somePath]
    exact (h t).image _
  have e : orbit P s t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨w,_⟩
    exact he ⟨w⟩
  rw [e]
  exact finite_empty

variable (h : FiniteMonodromy P)

def maps (s t : Schemes.Point S) := (bounded P h s t).toFinset

theorem maps_eq : (maps P h t u).image (fun f => (Move P γ).trans f) = maps P h s u := by
  apply Finset.coe_injective
  simp only [maps,Finset.coe_image,Set.Finite.coe_toFinset,preimage]

abbrev seed (x : Schemes.Point S) := (exists_form (P.lattice.full x)).choose

def sum (s t : Schemes.Point S) := ∑ f ∈ maps P h s t, pull (seed P t) f.toLinearMap

theorem positive (e : Joined s t) : Positive (P.lattice.full s) (sum P h s t) := by
  refine sum_positive _ ⟨Move P e.somePath,(bounded P h _ _).mem_toFinset.mpr ⟨_,rfl⟩⟩ _ ?_
  intro f hf
  obtain ⟨w,rfl⟩ := (bounded P h _ _).mem_toFinset.mp hf
  exact pull_positive _ _ (fun v hv => (RationalHodge.lattice P w 1 w.target v).mpr hv)
    (exists_form (P.lattice.full t)).choose_spec

theorem invariant (a b : V P s) : sum P h t u (Move P γ a) (Move P γ b) = sum P h s u a b := by
  unfold sum
  rw [← maps_eq P γ h,Finset.sum_image (pre_injective P γ).injOn]
  simp only [LinearMap.sum_apply,pull_eq]
  rfl

end SharpPeriods.FiniteHodge
