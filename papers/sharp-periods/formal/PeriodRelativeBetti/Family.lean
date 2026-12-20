module

public import PeriodRelativeBetti.Dual
public import PeriodCycles.Travel
public import PeriodHodgeSheaf.System

@[expose] public section

/-!
# Local product pairs and intrinsic transport on their relative singular homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport

/-- Each fiber may use its intrinsic presentation, identified
with the subspace model used for pullbacks along paths. -/
structure Family (S X : Type) [TopologicalSpace S] [TopologicalSpace X] where
  bundle : Bundle S X
  pair : S → TopPair.{0}
  iso : ∀ s, pair s ≅ bundle.fiber s

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]

def ofBundle (B : Bundle S X) : Family S X := ⟨B,B.fiber,fun _ => Iso.refl _⟩

variable (F : Family S X) (k : ℕ)

abbrev V (s : S) := Cohomology (F.pair s) k
abbrev hom (s : S) := H (F.pair s) k

def IntegralFinite : Prop := ∀ s, Module.Finite ℤ (HZ (F.pair s) k)

def Trivializes : Prop := ∀ s, ∃ (U : Set S) (P : Product F.bundle U), U ∈ 𝓝 s ∧ P.Joint

def Travels {s t : S} (γ : Path s t) (a : F.hom k s) (b : F.hom k t) :=
  F.bundle.Travels γ (singular k) (forward k (F.iso s) a) (forward k (F.iso t) b)

variable {U : Set S} (P : Product F.bundle U) {x y : S}

def chart (hx : x ∈ U) : P.model ≅ F.pair x := P.pairIso x hx ≪≫ (F.iso x).symm

def transport (hx : x ∈ U) (hy : y ∈ U) : F.hom k x ≃ₗ[ℂ] F.hom k y :=
  (forward k (F.chart P hx)).symm.trans (forward k (F.chart P hy))

theorem proj (hx : x ∈ U) (v : F.hom k x) :
    (forward k (F.chart P hx)).symm v = (singular k).map (P.pairIso x hx).inv (forward k (F.iso x) v) := by
  change (singular k).map ((F.iso x).hom ≫ (P.pairIso x hx).inv) v = _
  rw [Functor.map_comp]
  rfl

theorem travels_iff (hP : P.Joint) (γ : Path x y) (hγ : ∀ i, γ i ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (a : F.hom k x) (b : F.hom k y) : F.Travels k γ a b ↔ F.transport k P hx hy a = b := by
  have h (c : F.hom k y) (hc : F.Travels k γ a c) : F.transport k P hx hy a = c := by
    apply (forward k (F.chart P hy)).symm.injective
    rw [transport,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,F.proj,F.proj]
    exact P.coordinates γ hγ hx hy hc
  refine ⟨h b,fun hb => ?_⟩
  obtain ⟨c,hc,_⟩ := P.unique_transport γ hγ hP k (forward k (F.iso x) a)
  have he : F.Travels k γ a ((forward k (F.iso y)).symm c) := by
    unfold Travels
    rwa [LinearEquiv.apply_symm_apply]
  rw [← hb,h _ he]
  exact he

/-- Pull a cohomology class from a fixed model back to the
fibers, extending it by zero outside the chart. -/
def spread (v : Cohomology P.model k) (s : S) : F.V k s :=
  if h : s ∈ U then (backward k (F.chart P h)).symm v else 0

theorem spread_at (hx : x ∈ U) (v : Cohomology P.model k) :
    F.spread k P v x = (backward k (F.chart P hx)).symm v := dite_eq_left hx

end Family

end SharpPeriods.RelativeBetti
