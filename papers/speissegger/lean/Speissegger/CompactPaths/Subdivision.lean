module

public import Speissegger.CompactPaths.Profile
public import Speissegger.CompactPaths.Tree
public import Speissegger.COne.Enumeration

/-! # A simultaneous subdivision for all three coordinates -/

@[expose] public section
noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.CompactPaths
open Question

set_option autoImplicit false

def X : Space →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
def Y : Space →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
def Z : Space →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Plane ℝ

def Straight (γ : Path) (u v : ℝ) :=
  OneWay (X ∘ γ) u v ∧ OneWay (Y ∘ γ) u v ∧ OneWay (Z ∘ γ) u v

namespace Profiles

variable (Q : Profiles) (e : Space →L[ℝ] ℝ)

def cuts : Set (Q.Par × ℝ) :=
  {w | w.2 ∉ interior (sliceAt (Q.rises e) w.1) ∪ interior ((sliceAt (Q.rises e) w.1)ᶜ)}

theorem cuts_definable : Definable sourceAtoms (Q.cuts e) := by
  have h := Q.rises_definable e
  exact ((COne.interior_definable h).union (COne.interior_definable h.compl)).compl

theorem cuts_finite (a : Q.Par) : (sliceAt (Q.cuts e) a).Finite := by
  have h := Q.rises_definable e
  apply ((COne.finite_rim source_tests h a).union (COne.finite_rim source_tests h.compl a)).subset
  intro t ht
  by_cases hb : t ∈ sliceAt (Q.rises e) a
  · exact .inl ⟨hb,fun hh => ht (.inl hh)⟩
  exact .inr ⟨hb,fun hh => ht (.inr hh)⟩

def breaks := Q.cuts X ∪ Q.cuts Y ∪ Q.cuts Z

theorem breaks_bound : ∃ n : ℕ, ∀ a, (sliceAt Q.breaks a).encard ≤ n := by
  apply COne.finite_bound source_tests
  · exact ((Q.cuts_definable X).union (Q.cuts_definable Y)).union (Q.cuts_definable Z)
  intro a
  exact ((Q.cuts_finite X a).union (Q.cuts_finite Y a)).union (Q.cuts_finite Z a)

theorem subdivide : ∃ n, ∀ γ : Path, Q.Has γ → ContinuousOn γ I → Tree (Straight γ) n 0 1 := by
  classical
  obtain ⟨n,hn⟩ := Q.breaks_bound
  refine ⟨n,?_⟩
  rintro γ ⟨a,ha⟩ hc
  have hd := hn a
  have hb := finite_of_encard_le_coe hd
  rw [hb.encard_eq_coe_toFinset_card] at hd
  have he : hb.toFinset.card ≤ n := by exact_mod_cast hd
  refine tree_bounds n hb.toFinset he zero_lt_one ?_
  intro x y hx _ hy hu
  have hgood (e : Space →L[ℝ] ℝ) (hsub : Q.cuts e ⊆ Q.breaks) : OneWay (e ∘ γ) x y := by
    refine oneWay_of_rise (sliceAt (Q.rises e) a)
      (e.continuous.comp_continuousOn (hc.mono (Icc_subset_Icc hx hy)))
      (fun t ht => ha.rises e ⟨hx.trans_lt ht.1,ht.2.trans_le hy⟩) ?_
    intro t ht
    by_contra h
    exact hu t ht (hb.mem_toFinset.mpr (hsub (show (a,t) ∈ Q.cuts e from h)))
  exact ⟨hgood X (fun _ h => .inl (.inl h)),hgood Y (fun _ h => .inl (.inr h)),
    hgood Z (fun _ h => .inr h)⟩

end Profiles
end Speissegger.CompactPaths
