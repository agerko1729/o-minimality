module

public import PeriodVariation.Integral
public import Mathlib.Algebra.Module.FinitePresentation

@[expose] public section

/-! # Lifting derivations of a localization up to an invertible scalar -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Localization

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (S : Submonoid K) [IsLocalization S L]
    [Module.FinitePresentation K (KaehlerDifferential ℂ K)]

include S in
theorem lifts (σ : Derivation ℂ L L) :
    ∃ (a : Lˣ) (τ : Derivation ℂ K K), Related (IsScalarTower.toAlgHom ℂ K L) τ ((a:L) • σ) := by
  let g := (σ.compAlgebraMap K).liftKaehlerDifferential
  obtain ⟨f,s,h⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S (Algebra.linearMap K L) g
  obtain ⟨a,ha⟩ := IsLocalization.map_units L s
  refine ⟨a,f.compDer (KaehlerDifferential.D ℂ K),fun c => ?_⟩
  have he := DFunLike.congr_fun h (KaehlerDifferential.D ℂ K c)
  change algebraMap K L (f _) = (s:K) • g _ at he
  rw [Algebra.smul_def,← ha] at he
  rw [show g _ = σ (algebraMap K L c) from (σ.compAlgebraMap K).liftKaehlerDifferential_comp_D c] at he
  exact he.symm

end SharpPeriods.Variation.Localization


end

/-! # Finite connection modules pull to finite systems -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Localization

variable {K Y : Type} [CommRing K] [Algebra ℂ K] [AddCommGroup Y] [Module K Y]
    (F : FormalConnection.Flat K Y)

def FiniteOrbit (c : Y) := ∃ N : Submodule K Y, N.FG ∧ c ∈ N ∧
    ∀ τ : Derivation ℂ K K, MapsTo (F.apply τ) N N

theorem finite [Module.Finite K Y] (c : Y) : FiniteOrbit F c :=
  ⟨⊤,Module.Finite.fg_top,Submodule.mem_top,fun _ _ _ => Submodule.mem_top⟩

variable {F} {c : Y}

theorem FiniteOrbit.choose (h : FiniteOrbit F c) {l : ℕ} (d : Fin l → Derivation ℂ K K) :
    FiniteClass F d c := by
  obtain ⟨N,hN,hc,h⟩ := h
  exact ⟨N,hN,hc,fun i => h (d i)⟩

variable {L Z : Type} [CommRing L] [Algebra ℂ L] [AddCommGroup Z] [Module L Z]
    {u : K →ₐ[ℂ] L} (g : Y →ₛₗ[u.toRingHom] Z) (G : FormalConnection.Flat L Z)
    (hp : ∀ τ σ, Related u τ σ → ∀ x, G.apply σ (g x) = g (F.apply τ x))
    (hu : ∀ σ : Derivation ℂ L L, ∃ (a : Lˣ) (τ : Derivation ℂ K K), Related u τ ((a:L) • σ))

include hp hu in
theorem FiniteOrbit.map (hc : FiniteOrbit F c) : FiniteOrbit G (g c) := by
  obtain ⟨N,hN,hc,h⟩ := hc
  obtain ⟨s,hs⟩ := hN
  let Q := Submodule.span L (g '' (s:Set Y))
  have hQ (x : Y) (hx : x ∈ N) : g x ∈ Q := by
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
    | zero => rw [map_zero]; exact Q.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact Q.add_mem hx hy
    | smul a x _ hx => rw [map_smulₛₗ]; exact Q.smul_mem _ hx
  refine ⟨Q,Submodule.fg_span (s.finite_toSet.image g),hQ _ hc,fun σ x hx => ?_⟩
  obtain ⟨a,τ,he⟩ := hu σ
  have hv (y : Y) (hy : y ∈ N) : G.apply σ (g y) ∈ Q := by
    have he' := hp τ _ he y
    rw [map_smul,AddMonoidHom.smul_apply] at he'
    have hy' := Q.smul_mem (↑a⁻¹ : L) (hQ _ (h τ hy))
    rwa [← he',smul_smul,Units.inv_mul,one_smul] at hy'
  change x ∈ Submodule.span L _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    exact hv y (hs ▸ Submodule.subset_span hy)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Q.add_mem hx hy
  | smul a x hx hy => rw [G.leibniz]; exact Q.add_mem (Q.smul_mem _ hx) (Q.smul_mem _ hy)

end SharpPeriods.Variation.Localization


end

/-! # Finite generation on a principal open -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Localization

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (S : Submonoid K) [IsLocalization S L]
    [Module.FinitePresentation K (KaehlerDifferential ℂ K)]
    {m k : ℕ} {A : Covering m K} {B : Covering m L}
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType L (B.ring i)]
    (f : RelativeBase.Arrow (IsScalarTower.toAlgHom ℂ K L) A B)

include S in
theorem pulled {c : Homotopy.Cohomology A k} (hc : FiniteOrbit (gauss A k) c) :
    FiniteOrbit (gauss B k) (f.action (Embeddings.generators A) (Embeddings.generators B) k c) :=
  hc.map _ _ (fun _ _ h => base_change f _ _ h) (lifts S)

end SharpPeriods.Variation.Localization
