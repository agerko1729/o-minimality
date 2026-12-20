module

public import PeriodSchmidNorm.Logarithm

@[expose] public section

/-! # Maximum principle for a periodic subharmonic function with bounded vertical slope. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

def rect (T : ℝ) := Complex.reProdIm (Icc 0 1) (Icc 1 T)
def band := Complex.reProdIm (Icc 0 1) (Ici 1)
def shiftOne (f : ℂ → ℝ) := ∀z∈upper,f (z+1)=f z
def regular (f : ℂ → ℝ) := ∀z∈upper,Smooth f z
variable {f : ℂ → ℝ} {z : ℂ}

theorem target (h : z∈band) : z∈upper := lt_of_lt_of_le zero_lt_one h.2
theorem strip {T : ℝ} (h : z∈rect T) : z∈band := ⟨h.1,h.2.1⟩

theorem maximum (h : regular f) {T : ℝ} (ht : 1≤T) : ∃z∈rect T,IsMaxOn f (rect T) z :=
  (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn
    ⟨I,by simp [Complex.reProdIm,ht]⟩ (fun v hv => (h v (target (strip hv))).continuousAt.continuousWithinAt)

theorem fall (h : regular f) {T : ℝ} (ht : 1≤T) (d : ∀z,T≤z.im → D I f z≤0)
    (x : ℝ) : AntitoneOn (fun y : ℝ => f ((x:ℂ)+y • I)) (Ici T) := by
  have g (y : ℝ) (hy : y∈Ici T) : HasDerivAt (fun s : ℝ => f ((x:ℂ)+s • I)) (D I f ((x:ℂ)+y • I)) y := by
    refine line_deriv (x:ℂ) I (h _ ?_).diff
    simpa [upper] using zero_lt_one.trans_le (ht.trans hy)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
    (fun y hy => (g y hy).continuousAt.continuousWithinAt)
    (fun y hy => (g y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => d _ (by simpa using (interior_subset hy)))

theorem peak (h : regular f) {T : ℝ} (ht : 1≤T) (d : ∀z,T≤z.im → D I f z≤0) :
    ∃z∈band,IsMaxOn f band z := by
  obtain ⟨z,hz,e⟩ := maximum h ht
  refine ⟨z,strip hz,fun w hw => ?_⟩
  by_cases b : w.im≤T
  · exact e ⟨hw.1,hw.2,b⟩
  let u := (w.re:ℂ)+T • I
  have g : u∈rect T := by simpa [u,rect,Complex.reProdIm,ht] using hw.1
  refine le_trans ?_ (e g)
  have a := fall h ht d w.re (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_not_ge b)) (le_of_not_ge b)
  simpa only [u,Complex.real_smul,Complex.re_add_im] using a

theorem localize (s : shiftOne f) (hz : z∈band) (b : 1<z.im) (e : IsMaxOn f band z) : IsLocalMax f z := by
  have l : -1 < z.re := lt_of_lt_of_le (by norm_num) hz.1.1
  have u : z.re < 2 := lt_of_le_of_lt hz.1.2 (by norm_num)
  filter_upwards [continuous_re.continuousAt.eventually (Ioo_mem_nhds l u),
    continuous_im.continuousAt.eventually (Ioi_mem_nhds b)] with y hy hi
  rcases hy with ⟨hl,hr⟩
  change 1<y.im at hi
  by_cases a : 0≤y.re
  · by_cases t : y.re≤1
    · exact e ⟨⟨a,t⟩,hi.le⟩
    have h : y-1∈band := by
      change (0≤(y-1).re ∧ (y-1).re≤1) ∧ 1≤(y-1).im
      simp only [sub_re,one_re,sub_im,one_im,sub_zero]
      exact ⟨⟨by linarith,by linarith⟩,hi.le⟩
    have r := s (y-1) (target h)
    rw [sub_add_cancel] at r
    exact r.le.trans (e h)
  have h : y+1∈band := by
    change (0≤(y+1).re ∧ (y+1).re≤1) ∧ 1≤(y+1).im
    simp only [add_re,one_re,add_im,one_im,add_zero]
    exact ⟨⟨by linarith,by linarith⟩,hi.le⟩
  exact (s y (zero_lt_one.trans hi)).ge.trans (e h)


variable {f : ℂ→ℝ} (hf : regular f) (hs : shiftOne f) (C : ℝ)
  (hu : ∀z∈upper,z.im * D I f z ≤ C) (hl : ∀z∈upper,0≤lap f z)
include hf hs hu hl

theorem bottom (δ : ℝ) (hδ : 0<δ) : ∃z∈rect 1,IsMaxOn (trim f δ) band z := by
  have t : regular (trim f δ) := fun z hz => trim_smooth (hf z hz) hz δ
  let T := max 1 (C/δ)
  have ht : 1≤T := le_max_left ..
  have d (z : ℂ) (e : T≤z.im) : D I (trim f δ) z≤0 := by
    have hz : 0 < z.im := zero_lt_one.trans_le (ht.trans e)
    have h : C ≤ z.im * δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans e)
    have k := le_of_mul_le_mul_left ((hu z hz).trans h) hz
    rw [trim_y (hf z hz) hz δ]
    linarith only [k,mul_nonneg hδ.le (inv_nonneg.mpr hz.le)]
  obtain ⟨z,hz,e⟩ := peak t ht d
  refine ⟨z,⟨hz.1,hz.2,?_⟩,e⟩
  by_contra! b
  have s : shiftOne (trim f δ) := by
    intro x hx
    simp only [trim,penalty,hs x hx,add_im,one_im,add_zero]
  have u := target hz
  have v := lap_max (t z u) (localize s hz b e)
  rw [trim_lap (hf z u) u δ] at v
  exact (not_le_of_gt (add_pos_of_nonneg_of_pos (hl z u) (div_pos hδ (sq_pos_of_pos u)))) v

theorem cylinder : ∃x∈rect 1,IsMaxOn f band x := by
  obtain ⟨x,hx,ex⟩ := maximum hf (T:=1) le_rfl
  refine ⟨x,hx,fun z hz => ?_⟩
  change f z ≤ f x
  have p : 0 < penalty z := add_pos_of_pos_of_nonneg (target hz) (Real.log_nonneg hz.2)
  by_contra! e
  let δ := (f z - f x) / penalty z
  have hp : 0<δ := div_pos (sub_pos.mpr e) p
  obtain ⟨y,hy,m⟩ := bottom hf hs C hu hl δ hp
  have a : trim f δ z≤trim f δ y := m hz
  have b : f y≤f x := ex hy
  have c : penalty y = 1 := by rw [penalty,le_antisymm hy.2.2 hy.2.1,Real.log_one,add_zero]
  have t : δ * penalty z = f z - f x := div_mul_cancel₀ _ p.ne'
  rw [trim,trim,c] at a
  linarith only [a,b,t,hp]
end SharpPeriods.SchmidNorm
