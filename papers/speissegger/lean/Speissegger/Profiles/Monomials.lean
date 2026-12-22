module

public import Speissegger.Profiles.Moving

@[expose] public section

/-! # Analytic reconstruction of finitely many rational powers -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Profiles.Powers

variable {α J ι : Type} [Fintype J] [Fintype ι] {U : Generic α} {C : Clock U}
  (S : Powers C J)

theorem negative_rate (i : J) : ((-S.step:ℚ):ℝ) * S.k i < 0 :=
  mul_neg_of_neg_of_pos (by exact_mod_cast neg_lt_zero.mpr S.pos) (by exact_mod_cast S.positive i)

theorem positive_rate (i : J) : (S.step:ℝ) * S.k i > 0 :=
  mul_pos (by exact_mod_cast S.pos) (by exact_mod_cast S.positive i)

theorem sum_eq {t : Line α} (ht : C.τ t = |C.offset t|) (i : J) :
    S.group 0 t.1 i + S.normed S.step t.1 i * ↑(S.scaled S.step t ^ S.k i) +
      S.normed (-S.step) t.1 i * ↑(S.scaled (-S.step) t ^ S.k i) = S.value t i := by
  classical
  rw [S.coeff_power _ i ht,S.coeff_power _ i ht,group]
  rcases lt_trichotomy (S.term i).weight 0 with hn | hz | hp
  · have hneg : ((S.term i).weight:ℝ) < 0 := by exact_mod_cast hn
    have h₀ : ¬ S.chosen 0 i := by simpa [chosen] using hn.ne
    have h₁ : ¬ S.chosen S.step i := (hneg.trans (S.positive_rate i)).ne
    have h₂ : S.chosen (-S.step) i := by
      unfold chosen
      rw [Rat.cast_neg,neg_mul,← S.rate i hn.ne,abs_of_neg hneg,neg_neg]
    simp only [ite_eq_right h₀,ite_eq_right h₁,ite_eq_left h₂,zero_add]
  · have h₀ : S.chosen 0 i := by simp [chosen,hz]
    have h₁ : ¬ S.chosen S.step i := by
      simpa only [chosen,hz,Rat.cast_zero] using (S.positive_rate i).ne
    have h₂ : ¬ S.chosen (-S.step) i := by
      simpa only [chosen,hz,Rat.cast_zero] using (S.negative_rate i).ne'
    simp [h₀,h₁,h₂,value,Clock.value,Base.Term.eval,coeff,hz]
  have hpos : (0:ℝ) < (S.term i).weight := by exact_mod_cast hp
  have h₀ : ¬ S.chosen 0 i := by simpa [chosen] using hp.ne'
  have h₁ : S.chosen S.step i := by
    simpa only [chosen,abs_of_pos hpos] using S.rate i hp.ne'
  have h₂ : ¬ S.chosen (-S.step) i := ((S.negative_rate i).trans hpos).ne'
  simp only [ite_eq_right h₀,ite_eq_left h₁,ite_eq_right h₂,zero_add,add_zero]

abbrev Coefficients (J : Type) := (J → ℂ) × (J → ℂ) × (J → ℂ)

def coefficients (a : α) : Coefficients J :=
  (S.group 0 a, S.normed S.step a, S.normed (-S.step) a)

def restore (w : Coefficients J × (ℝ × ℝ)) (i : J) : ℂ :=
  w.1.1 i + w.1.2.1 i * ↑(w.2.1 ^ S.k i) + w.1.2.2 i * ↑(w.2.2 ^ S.k i)

theorem analytic_restore (w : Coefficients J × (ℝ × ℝ)) : AnalyticAt ℝ S.restore w := by
  apply AnalyticAt.pi
  intro i
  let p := (ContinuousLinearMap.proj i : (J → ℂ) →L[ℝ] ℂ)
  have hh : AnalyticAt ℝ (fun z : Coefficients J × (ℝ × ℝ) => z.1.2) w :=
    analyticAt_snd.comp analyticAt_fst
  have h₀ : AnalyticAt ℝ (fun z : Coefficients J × (ℝ × ℝ) => z.1.1 i) w :=
    (p.analyticAt _).comp (analyticAt_fst.comp analyticAt_fst)
  have h₁ := (p.analyticAt _).comp (analyticAt_fst.comp hh)
  have h₂ := (p.analyticAt _).comp (analyticAt_snd.comp hh)
  have hz : AnalyticAt ℝ (fun z : Coefficients J × (ℝ × ℝ) => (↑(z.2.1 ^ S.k i):ℂ)) w :=
    (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_fst.comp analyticAt_snd).pow _)
  have hw : AnalyticAt ℝ (fun z : Coefficients J × (ℝ × ℝ) => (↑(z.2.2 ^ S.k i):ℂ)) w :=
    (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_snd.comp analyticAt_snd).pow _)
  exact (h₀.add (h₁.mul hz)).add (h₂.mul hw)

theorem present {f : Line α → ι → ℝ} {f₀ : ι → ℝ} {g : (J → ℂ) → ι → ℝ}
    (hg : AnalyticAt ℝ g S.point) (h₀ : g S.point = f₀)
    (he : ∀ᶠ t in U.base, f t = g (S.value t)) :
    Nonempty (Presentation U f f₀) := by
  obtain ⟨a,ha⟩ := S.normed_limit S.step
  obtain ⟨b,hb⟩ := S.normed_limit (-S.step)
  let p : Coefficients J := (S.point,a,b)
  have hp : S.restore (p,(0,0)) = S.point := by
    ext i
    simp [restore,p,zero_pow (S.positive i).ne']
  refine ⟨⟨pack (Coefficients J),S.coefficients,p,S.scaled S.step,S.scaled (-S.step),
    S.expr _,S.expr _,S.constant_limit.prodMk_nhds (ha.prodMk_nhds hb),
    S.scaled_limit S.pos.ne',S.scaled_limit (neg_ne_zero.mpr S.pos.ne'),
    fun a => S.scale S.step a * S.scale (-S.step) a,S.product,g ∘ S.restore,
    hg.comp_of_eq (S.analytic_restore _) hp,(congrArg g hp).trans h₀,?_⟩⟩
  filter_upwards [he,C.abs_eq] with t he ht
  exact he.trans (congrArg g (funext fun i => (S.sum_eq ht i).symm))

end Speissegger.Profiles.Powers
