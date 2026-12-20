module

public import PeriodPurePeriods.Framed

@[expose] public section

/-! # Local harmonicity and detection of closed algebraic one-forms on smooth affine schemes. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PurePeriods
open AlgebraicBundleSheet
open AlgebraicBundleLine Cycles.Chains
open scoped AffineRings
open AlgebraicBundleForms AlgebraicBundleStokes
variable {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
    {E : Emb R} {X : Sheet ℂ R J} {U : Set (Pt R)}

open DeRham (Omega)
variable (E) (η : Omega ℂ R 1) (u : Pt R → ℝ)

open Subcover (put Loc)

theorem affine [Algebra.Smooth ℂ R] (hd : DeRham.d ℂ R 1 η=0)
    (hu : Potential E η u) : (∀x,PurePotential.Regular u x) ∧ (IsLocallyConstant u → η=0) := by
  obtain ⟨s,hs,h⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth ℂ R
  have t (b : R) (hb : b∈s) : (∀y,PurePotential.Regular (u ∘ SmoothDescent.pre (put ℂ b)) y) ∧
      (IsLocallyConstant u → DeRham.pull (put ℂ b) 1 η=0) := by
    have : Algebra.IsStandardSmooth ℂ (Loc b) := h b hb
    obtain ⟨I,_,⟨Z⟩⟩ := SmoothDescent.standard ℂ (Loc b)
    have z : DeRham.d ℂ (Loc b) 1 (DeRham.pull (put ℂ b) 1 η)=0 := by rw [←DeRham.pull_d,hd,map_zero]
    have p := framed (standard Z) _ _ Z z (Potential.pull E η u (standard Z) (put ℂ b) hu)
    exact ⟨p.1,fun e => p.2 (e.comp_continuous (SmoothDescent.pre _).continuous)⟩
  constructor
  · intro x
    obtain ⟨b,hb,p⟩ : ∃b∈s,x b≠0 := by
      by_contra! hn
      have k : Ideal.span s ≤ RingHom.ker x.toRingHom := Ideal.span_le.mpr hn
      rw [hs] at k
      have e : x 1=0 := k Submodule.mem_top
      simp at e
    let a := AffineRings.Away.homeo b (Loc b)
    let y := a.symm ⟨x,p⟩
    have e : SmoothDescent.pre (put ℂ b) y = x := congrArg Subtype.val (a.apply_symm_apply ⟨x,p⟩)
    rw [← e]
    exact ((t b hb).1 y).map (SmoothDescent.pre _).continuous (AffineRings.Away.embedding b (Loc b)).isOpenMap
  · intro h'
    apply (⊥ : Submodule R (Omega ℂ R 1)).mem_of_span_eq_top_of_smul_pow_mem s hs η
    intro i
    have p : SmoothDescent.Away (put ℂ i.val) i.val := by
      unfold SmoothDescent.Away Localization.Localizes
      rw [show Localization.action (put ℂ i.val) = (inferInstance : Algebra R (Loc i.val)) from
        Algebra.algebra_ext _ _ fun _ => rfl]
      infer_instance
    obtain ⟨k,hk⟩ := p.kill 1 (((t _ i.prop).2 h').trans (map_zero (DeRham.pull (put ℂ i.val) 1)).symm)
    exact ⟨k,hk.trans (smul_zero _)⟩

structure Claims : Prop where
  affine : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    (E : Emb R) (η : Omega ℂ R 1) (u : Pt R → ℝ), DeRham.d ℂ R 1 η=0 →
    Potential E η u → (∀x,PurePotential.Regular u x) ∧ (IsLocallyConstant u → η=0)
  detect : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    (E : Emb R) (η : Omega ℂ R 1), DeRham.d ℂ R 1 η=0 →
    (∀σ : (kind E univ).pick 1,(AlgebraicBundleCompare.read E univ 1 η σ).im=0) → η=0

theorem verified : Claims where
  affine E η u := affine E η u
  detect E η h p := (affine E η (fun _ => 0) h (fun σ => by simpa using p σ)).2
    (IsLocallyConstant.const _)

end SharpPeriods.PurePeriods
