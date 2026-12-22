module

public import Speissegger.Subanalytic.Monomial
public import Speissegger.Profiles.Grid

@[expose] public section

/-! # Collecting small monomials of one sign of the exponent -/

noncomputable section
open Filter Set
open scoped Topology
namespace Speissegger.Subanalytic

variable {X I : Type} [Fintype I] {p : Place X} {K : Algebra p}

theorem collect {f : X → I → ℝ} {k : I → ℕ} (hk : ∀ i, 0 < k i)
    (hf : ∀ i, K.mem (fun x => f x i)) (v : X → ℝ) (hv : ∀ᶠ x in p.l, 0 ≤ v x)
    (ht : ∀ i, Tendsto (fun x => f x i * v x ^ k i) p.l (𝓝 0)) :
    ∃ d : X → ℝ, K.mem d ∧ Tendsto (fun x => d x * v x) p.l (𝓝 0) ∧
      ∃ (g : X → I → ℝ) (a : I → ℝ), K.Maps g ∧ Tendsto g p.l (𝓝 a) ∧
        ∀ x i, g x i * d x ^ k i = f x i := by
  classical
  let c : X → I → ℂ := fun x i => ↑(f x i)
  let d := fun x => Profiles.strength k (c x)
  have hd : K.mem d := by
    have h := K.sum Finset.univ (f := fun i x => |f x i|^(k i:ℝ)⁻¹)
      (fun i _ => K.root (hf i) _)
    simpa only [d,Profiles.strength,c,Complex.norm_real,Real.norm_eq_abs] using h
  have hd' : Tendsto (fun x => d x * v x) p.l (𝓝 0) := by
    apply Profiles.strength_limit k hk c v hv
    intro i
    simpa only [c,Function.comp_def,Complex.ofReal_zero,Complex.ofReal_mul] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (ht i)
  let g := fun x i => f x i / d x^k i
  have hg (i) : K.mem (fun x => g x i) := K.div (hf i) (K.pow hd (k i))
  have he (x) (i) : |g x i| ≤ 1 ∧ g x i * d x ^ k i = f x i := by
    have h := Profiles.normalized_spec k (c x) i (hk i)
    change ‖(f x i:ℂ) / ↑(d x ^ k i)‖ ≤ 1 ∧
      (f x i:ℂ) / ↑(d x ^ k i) * ↑(d x ^ k i) = ↑(f x i) at h
    simpa only [g,← Complex.ofReal_div,← Complex.ofReal_mul,Complex.norm_real,
      Real.norm_eq_abs,Complex.ofReal_inj] using h
  choose a ha using fun i => K.finite_limit (hg i) (.of_forall fun x => (he x i).1)
  exact ⟨d,hd,hd',g,a,K.maps_pi hg,tendsto_pi_nhds.mpr ha,fun x i => (he x i).2⟩

theorem Gap.collect {w : X → ℝ} (h : Gap K w)
    {f : I → X → ℝ} {q : I → ℚ} {a : I → ℝ} (hf : ∀ i, K.mem (f i))
    (ht : ∀ i, Tendsto (mon w (f i) (q i)) p.l (𝓝 (a i)))
    {k : I → ℕ} (hk : ∀ i, 0 < k i) {s : ℚ} (hs : s ≠ 0) :
    ∃ d : X → ℝ, K.mem d ∧ Tendsto (mon w d s) p.l (𝓝 0) ∧
      ∃ (g : X → I → ℝ) (l : I → ℝ), K.Maps g ∧ Tendsto g p.l (𝓝 l) ∧
        ∀ i, (q i:ℝ) = (s:ℝ) * k i →
          (fun x => g x i * mon w d s x ^ k i) =ᶠ[p.l] mon w (f i) (q i) := by
  classical
  let v := fun x => w x^(s:ℝ)
  have hv : ∀ᶠ x in p.l, 0 ≤ v x := h.pos.mono fun _ hx => Real.rpow_nonneg hx.le _
  let c := fun x i => if (q i:ℝ) = (s:ℝ) * k i then f i x else 0
  have hc (i) : K.mem (fun x => c x i) := by
    by_cases he : (q i:ℝ) = (s:ℝ) * k i
    · simpa only [c,ite_eq_left he] using hf i
    simpa only [c,ite_eq_right he] using K.const 0
  have he (i) (hi : (q i:ℝ) = (s:ℝ) * k i) :
      (fun x => c x i * v x ^ k i) =ᶠ[p.l] mon w (f i) (q i) := by
    filter_upwards [h.pos] with x hx
    simp only [c,ite_eq_left hi,v,mon]
    rw [hi,Real.rpow_mul hx.le,Real.rpow_natCast]
  have hc' (i) : Tendsto (fun x => c x i * v x ^ k i) p.l (𝓝 0) := by
    by_cases hi : (q i:ℝ) = (s:ℝ) * k i
    · have hh : q i ≠ 0 := by
        have hn : (q i:ℝ) ≠ 0 := hi.symm ▸ mul_ne_zero (by exact_mod_cast hs)
          (by exact_mod_cast (hk i).ne')
        exact_mod_cast hn
      exact (h.finite_weight (hf i) hh ((ht i).mono_left p.le)).1.congr' (he i hi).symm
    simp only [c,ite_eq_right hi,zero_mul]
    exact tendsto_const_nhds
  obtain ⟨d,hd,hd',g,l,hg,hg',hg''⟩ := Subanalytic.collect hk hc v hv hc'
  refine ⟨d,hd,hd',g,l,hg,hg',fun i hi => ?_⟩
  filter_upwards [he i hi] with x hx
  change g x i * (d x * v x) ^ k i = _
  rw [mul_pow,← mul_assoc,hg'',hx]

end Speissegger.Subanalytic
