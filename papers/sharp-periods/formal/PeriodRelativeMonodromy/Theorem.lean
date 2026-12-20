module

public import PeriodRelativeMonodromy.Unique

@[expose] public section

/-!
# Existence, uniqueness, and the graded isomorphisms
-/

namespace SharpPeriods.RelativeMonodromy

open Set Function

set_option autoImplicit false

noncomputable section

structure Claims : Prop where
  exists_unique : ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ}
    (N : Module.End R M) (W : Fin (l+1) → Submodule R M) (c : Fin l → ℤ),
    IsNilpotent N → Stable N W → W 0=⊥ → W (Fin.last l)=⊤ → Monotone W → Monotone c →
    Split N W → Relative N W c (relative N W c) ∧ ∀ H,Relative N W c H → H = relative N W c
  lefschetz : ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ}
    {N : Module.End R M} {W : Fin (l+1) → Submodule R M} {c : Fin l → ℤ}
    {H : ℤ → Submodule R M} (h : Relative N W c H) (i : Fin l) (n : ℕ), Bijective (h.arrow i n)
  maps : ∀ {R S M L : Type} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S]
    [AddCommGroup L] [Module S L] {l : ℕ} {N : Module.End R M} {T : Module.End S L}
    {W : Fin (l+1) → Submodule R M} {Y : Fin (l+1) → Submodule S L} {c : Fin l → ℤ}
    {H : ℤ → Submodule R M} {G : ℤ → Submodule S L},
    Relative N W c H → Relative T Y c G → ∀ (f : M →+ L), (∀ v,T (f v)=f (N v)) →
    (∀ i,MapsTo f (W i) (Y i)) → W 0=⊥ → W (Fin.last l)=⊤ → Y 0=⊥ → Monotone c →
    ∀ k, MapsTo f (H k) (G k)

theorem verified : Claims where
  exists_unique N W c hn h h₀ h₁ hw hc hs :=
    let e := exists_relative N W c hn h h₀ h₁ hw hc hs
    ⟨e,fun _ he => unique he e h₀ h₁ hc⟩
  lefschetz h := h.bijective
  maps h g := functorial h g

end
end SharpPeriods.RelativeMonodromy
