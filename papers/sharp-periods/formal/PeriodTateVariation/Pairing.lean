module

public import PeriodTateVariation.Orbit
public import PeriodFiniteHodge.TypeZero

@[expose] public section

/-!
# A parallel positive integral form on each finite-monodromy grade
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
open FiniteHodge (exists_form pull_positive sum_positive center reaches centers pure)
variable (h : Bounded w)

abbrev seed (x : Schemes.Point S) := (exists_form (full w i x)).choose

def sum (s t : Schemes.Point S) : Bil (V W i s) := ∑ f ∈ maps w i h s t,pull (seed w i t) f.toLinearMap

theorem positive (e : Joined s t) : Positive (full w i s) (sum w i h s t) := by
  refine sum_positive _ ⟨act w i e.somePath,(bounded w i h _ _).mem_toFinset.mpr ⟨_,rfl⟩⟩ _ ?_
  intro f hf
  obtain ⟨δ,rfl⟩ := (bounded w i h _ _).mem_toFinset.mp hf
  exact pull_positive _ _ (fun v hv => (agrees w i δ v).mpr hv) (exists_form (full w i t)).choose_spec

theorem invariant (a b : V W i s) : sum w i h t u (act w i γ a) (act w i γ b)=sum w i h s u a b := by
  unfold sum
  rw [← maps_eq w i γ h,Finset.sum_image (pre_injective w i γ).injOn]
  simp only [LinearMap.sum_apply,FiniteHodge.pull_eq]
  rfl

abbrev form (s : Schemes.Point S) := sum w i h s (center s)
theorem good (s : Schemes.Point S) : Positive (full w i s) (form w i h s) := positive w i h (reaches s)
def hodge (s : Schemes.Point S) := pure (good w i h s)

theorem bilinear (a b : V W i s) :
    form w i h t (act w i γ a) (act w i γ b)=form w i h s a b := by
  unfold form
  rw [← centers γ,invariant]

theorem hermitian (a b : V W i s) :
    (hodge w i h t).B ((hodge w i h t).conjugate (act w i γ a)) (act w i γ b)=
      (hodge w i h s).B ((hodge w i h s).conjugate a) b := by
  change form w i h t (RationalHodge.conjugate (full w i t) (act w i γ a)) (act w i γ b)=_
  have a' := RationalHodge.natural (full w i s) (full w i t) (act w i γ).toLinearMap
    (fun v hv => RationalHodge.integral _ ((agrees w i γ v).mpr hv)) a
  exact (congrArg (fun z => form w i h t z (act w i γ b)) a').trans (bilinear w i γ h _ _)


end SharpPeriods.TateVariation
