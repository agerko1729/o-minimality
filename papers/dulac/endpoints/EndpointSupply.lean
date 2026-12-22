import EndpointDomains

/-!
# Common domains for the endpoint symbols

The width can be made arbitrarily small and the lower threshold
arbitrarily large. This retains every indicated clock value on the
remaining domain. No bound depends on a formula using the symbols.
-/

noncomputable section
open Set Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin.EndpointExpansion

set_option autoImplicit false
open EndpointRules

variable {k m n : ℕ}

variable {T : Set Atom}

def Available (T : Set Atom) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (D : ℝ → ℝ → Set (P × ℝ))
    (f : P × Dulac.Plane → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ c l, 0 < c → c < a → b < l → Certified T (D c l) f

private def centre (p : Vec k) {c : ℝ} (hc : 0 < c) : Chart T (Metric.ball p c) := by
  let A := Chart.amplitudes (T := T) (n := k) hc
  refine ⟨fun x => A.map x + p, A.code.add (Code.const p),
    fun x => (A.analytic x).add analyticAt_const, ?_, ?_⟩
  · intro x
    simpa [Metric.mem_ball, dist_eq_norm] using A.into x
  · intro x hx
    obtain ⟨y,hy⟩ := A.onto (x-p) (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    exact ⟨y, by simp [hy]⟩

private theorem small_open (n : ℕ) (c : ℝ) : IsOpen (small n c) :=
  isOpen_lt continuous_norm continuous_const

private theorem state_open (c : ℝ) : IsOpen (state c) :=
  isOpen_lt continuous_abs continuous_const

private def clockChart (b : Bool) {c : ℝ} (hc : 0 < c) (i : Fin 5) :
    Chart T (clocks b c i) := by
  unfold clocks
  split
  · split
    · exact Chart.ray 1
    · exact Chart.interval (by norm_num)
  split
  · exact Chart.ray 0
  exact Chart.symmInterval hc

private theorem clock_open (b : Bool) (c : ℝ) (i : Fin 5) : IsOpen (clocks b c i) := by
  unfold clocks
  split
  · split
    · exact isOpen_Ioi
    · exact isOpen_Ioo
  split
  · exact isOpen_Ioi
  exact state_open c

private theorem slots_open (b : Bool) (c : ℝ) : IsOpen {v : Vec 5 | ∀ i, v i ∈ clocks b c i} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (clock_open b c i).preimage (continuous_apply i)

private theorem ordinary_radius {O : Domain (Vec k)} {p : Vec k} (hp : p ∈ O.U)
    {d : ℝ} (hd : 0 < d) :
    ∃ a > 0, a ≤ d ∧ ∀ c < a, Metric.ball p c ⊆ O.U := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp O.isOpen p hp
  exact ⟨min d r, lt_min hd hr, min_le_left _ _, fun _ hc =>
    (Metric.ball_subset_ball (hc.le.trans (min_le_right _ _))).trans h⟩

private theorem box_eq (B : Box (Vec k) n) (long : Bool) (v : Args (Vec k) n) (t z : ℝ) :
    (B.model long).field (v,t,z) = boxField B long (v,t,z) := by
  have h : B.layers.val v.2.1 (v.2.2 0) t = profiles B.layers v.2.1 (v.2.2 0) t := rfl
  cases long <;> cases hw : B.weighted <;>
    simp [boxField,hw,Box.model,Model.field,Model.tensor,Model.reset,Box.drop,
      exponential,layer,side,mul_assoc,h]

private theorem box_available (s : Supply T) (p : Vec k) (B : Box (Vec k) n)
    (long : Bool) (hr : ordinary B) (ha : AnalyticAt ℝ B.f (p,0,0)) :
    Available T (boxDomain p n long) (boxField B long) := by
  obtain ⟨O,K,ρ,A,hp,_,hcode⟩ := s.box (space (Vec k)) B hr ha
  obtain ⟨a,ha,had,hball⟩ := ordinary_radius hp A.pos
  refine ⟨a,1,ha,zero_lt_one,?_⟩
  intro c l hc hca _
  have H := hca.trans_le had
  have ho : IsOpen (boxDomain p n long c l) :=
    (Metric.isOpen_ball.prod ((small_open n c).prod (slots_open long c))).prod (state_open c)
  let C : Chart ∅ (boxDomain p n long c l) :=
    ((centre p hc).prod ((Chart.amplitudes hc).prod (Chart.pi (clockChart long hc)))).prod
      (Chart.symmInterval hc)
  have sub : boxDomain p n long c l ⊆ (A.domain long).U := by
    rintro w ⟨⟨hw,hq,hv⟩,hz⟩
    let v := w.1.2.2
    have h₀ : 0 < v 0 ∧ 0 < Box.gap long (v 0) := by
      have h := hv 0
      cases long <;> simp [v, clocks, Box.gap] at h ⊢ <;> constructor <;> linarith
    have h₁ : |v 1| < c := hv 1
    have h₂ : |v 2| < c := hv 2
    have h₃ : |v 3| < c := hv 3
    exact (box_mem A long w).mpr ⟨hball c hca hw, lt_trans hq H,
      h₀.1,h₀.2,hv 4,h₁.trans H,h₂.trans H,h₃.trans H,lt_trans hz H⟩
  apply certify ho ⟨C⟩ ?_ (fun w _ t _ z => box_eq B long w.1 t z) ((hcode long).mono sub)
  exact fun _ hw => A.solves long (Model.domain_sub O A.subset A.pos (sub hw).1.1)

private def boxOf (E : Profile n) (f : KernelArg (Vec k) n → ℝ) : Box (Vec k) n :=
  ⟨E, false, true, 1, zero_lt_one, f⟩

private theorem root_available (s : Supply T) (p : Vec k) (E : Profile n)
    (f : KernelArg (Vec k) n → ℝ) (hr : listed E) (ha : AnalyticAt ℝ f (p,0,0)) :
    Available T (rootDomain p n) (rootField E f) := by
  let B : Damped (Vec k) n := ⟨boxOf E f, fun _ => 1⟩
  have hB : ordinary B.toBox := ⟨hr, ⟨1, by simp [B,boxOf]⟩⟩
  obtain ⟨O,K,ρ,A,hp,_,hcode⟩ := s.root (space (Vec k)) B rfl hB ha analyticAt_const zero_lt_one
  obtain ⟨a,ha,had,hball⟩ := ordinary_radius hp A.pos
  refine ⟨a,1,ha,zero_lt_one,?_⟩
  intro c l hc hca _
  have H := hca.trans_le had
  have ho : IsOpen (rootDomain p n c l) :=
    (Metric.isOpen_ball.prod ((small_open n c).prod (isOpen_Ioi.prod isOpen_Ioi))).prod
      (state_open c)
  let C : Chart ∅ (rootDomain p n c l) :=
    ((centre p hc).prod ((Chart.amplitudes hc).prod ((Chart.ray 0).prod (Chart.ray 0)))).prod
      (Chart.symmInterval hc)
  have sub : rootDomain p n c l ⊆ (A.domain Domain.whole).U := by
    rintro w ⟨⟨hw,hq,hv⟩,hz⟩
    exact (root_mem A rfl w).mpr ⟨hball c hca hw, lt_trans hq H, hv.1,hv.2, lt_trans hz H⟩
  apply certify ho ⟨C⟩ ?_ ?_ (hcode.mono sub)
  · intro w hw
    exact B.encoded_valid (A.solves
      (Model.domain_sub O A.subset A.pos ((A.mem_domain Domain.whole w).mp (sub hw)).1))
  · intro w _ t _ z
    exact damped_rule _ _ B w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 t z rfl

private theorem two_available (s : Supply T) (p : Vec k) (D : TwoClock.Cone m n)
    (f : KernelArg (Vec k × Amplitudes m) n → ℝ) (hpure : Bridge.pure D)
    (hl : lattice D) (ha : AnalyticAt ℝ f ((p,0),0,0)) (hn : D.region.U.Nonempty) :
    Available T (twoDomain p D) (twoField D f) := by
  obtain ⟨O,K,d,ρ,G,hp,_,hs,hd,hcode⟩ := s.two (space (Vec k)) D hpure hl ha
  obtain ⟨a,ha,had,hball⟩ := ordinary_radius hp (lt_min hd G.pos)
  refine ⟨a,1,ha,zero_lt_one,?_⟩
  intro c l hc hca _
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hca.trans_le had)
  obtain ⟨A⟩ := cone_chart (T := ∅) D hn
  have ho : IsOpen (twoDomain p D c l) :=
    ((Metric.isOpen_ball.prod (small_open m c)).prod ((small_open n c).prod D.region.isOpen)).prod
      (state_open c)
  let C : Chart ∅ (twoDomain p D c l) :=
    (((centre p hc).prod (Chart.amplitudes hc)).prod ((Chart.amplitudes hc).prod A)).prod
      (Chart.symmInterval hc)
  have sub : twoDomain p D c l ⊆ (D.domain O d G.cap).U := by
    rintro w ⟨⟨⟨hw,hb⟩,hq,hv⟩,hz⟩
    exact (D.mem_domain O hd G.pos w).mpr ⟨hball c hca hw, lt_trans hb h₁,
      lt_trans hq h₂,hv,lt_trans hz h₂⟩
  apply certify ho ⟨C⟩ ?_ ?_ (hcode.mono sub)
  · intro w hw
    obtain ⟨h,hz⟩ := D.admits O G hs hd (sub hw)
    exact (h.solve hz).1
  · intro w _ t _ z
    exact (two_rule _ _ _ D f w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2.1 w.1.2.2.2 t z hpure).2.2

private theorem action_sub {b l c d : ℝ} (hl : b ≤ l) (hc : 0 < c) (hcd : c ≤ d) :
    (Additive.domain l c).U ⊆ (Additive.domain b d).U := by
  intro v hv
  obtain ⟨hq,hp,hw⟩ := (Additive.mem_domain _ _ hc.le).mp hv
  exact (Additive.mem_domain _ _ (hc.le.trans hcd)).mpr ⟨hl.trans_lt hq,hp,hw.trans_le hcd⟩

private theorem large_available (s : Supply T) (p : Vec k) (E : Profile n) (up : Bool)
    (f : KernelArg (Vec k) n → ℝ) (hr : listed E) (ha : AnalyticAt ℝ f (p,0,0)) :
    Available T (largeDomain p n) (largeField E up f) := by
  let B := boxOf (timeBases E up) f
  obtain ⟨O,K,ρ,A,hp,_,hcode⟩ := s.large (space (Vec k)) B up hr ha
  obtain ⟨a,ha,had,hball⟩ := ordinary_radius hp (lt_min A.positive (lt_min A.G.pos A.pos))
  refine ⟨a,A.low+1,ha,by linarith [A.nonneg],?_⟩
  intro c l hc hca hl
  obtain ⟨h₁,h₂,h₃⟩ : c < A.amplitude ∧ c < A.G.cap ∧ c < A.width := by
    simpa only [lt_min_iff] using hca.trans_le had
  have hAl : A.low ≤ l := by linarith
  have ho : IsOpen (largeDomain p n c l) :=
    (Metric.isOpen_ball.prod ((small_open n c).prod (Additive.domain l c).isOpen)).prod
      (state_open c)
  let C : Chart ∅ (largeDomain p n c l) :=
    ((centre p hc).prod ((Chart.amplitudes hc).prod (additiveChart l hc))).prod
      (Chart.symmInterval hc)
  have sub : largeDomain p n c l ⊆ A.domain.U := by
    rintro w ⟨⟨hw,hq,hv⟩,hz⟩
    exact (Additive.mem_inputBox _ A.positive A.G.pos w).mpr
      ⟨hball c hca hw,lt_trans hq h₁,action_sub hAl hc h₃.le hv,lt_trans hz h₂⟩
  apply certify ho ⟨C⟩ ?_ ?_ (hcode.mono sub)
  · intro w hw
    obtain ⟨hp',hq',hv,hz⟩ := (Additive.mem_inputBox _ A.positive A.G.pos _).mp (sub hw)
    exact (Additive.solve _ up A.G (w := w.1) (Additive.corner A.nonneg A.pos.le A.small hv)
      (A.subset hp') hq'.le hz.le).1
  · intro w hw t _ z
    obtain ⟨hq,hp',hw'⟩ := (Additive.mem_domain _ _ hc.le).mp hw.1.2.2
    exact (root_rule _ _ E up f w.1.1 w.1.2.1 w.1.2.2 t z
      ((A.nonneg.trans hAl).trans_lt hq) hp' (hw'.trans_le (h₃.le.trans A.small))).2.2.2.2.2

private theorem ann_available (s : Supply T) (p : Vec k) (S : Profile m) (E : Profile n)
    (β : Amplitudes n) (f : KernelArg (Vec k × Amplitudes m) n → ℝ)
    (hS : listed S) (hE : listed E) (hβ : ∀ i, rational (β i))
    (ha : AnalyticAt ℝ f ((p,0),0,0)) :
    Available T (annDomain p m n) (annField S E β f) := by
  obtain ⟨O,K,d,ρ,A,δ,hp,_,hs,hd,hd',hcode⟩ := s.annulus (space (Vec k)) S E β hS hE hβ ha
  obtain ⟨a,ha,had,hball⟩ := ordinary_radius hp
    (lt_min A.slow_pos (lt_min A.fast_pos (lt_min A.G.pos hd)))
  refine ⟨a,A.low,ha,A.positive,?_⟩
  intro c l hc hca hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ : c < A.slowCap ∧ c < A.fastCap ∧ c < A.G.cap ∧ c < δ := by
    simpa only [lt_min_iff] using hca.trans_le had
  have ho : IsOpen (annDomain p m n c l) :=
    ((Metric.isOpen_ball.prod (small_open m c)).prod
      ((small_open n c).prod (Additive.domain l c).isOpen)).prod (state_open c)
  let C : Chart ∅ (annDomain p m n c l) :=
    (((centre p hc).prod (Chart.amplitudes hc)).prod
      ((Chart.amplitudes hc).prod (additiveChart l hc))).prod (Chart.symmInterval hc)
  have sub : annDomain p m n c l ⊆ (A.dom O δ).U := by
    rintro w ⟨⟨⟨hw,hb⟩,hq,hv⟩,hz⟩
    exact (A.mem_dom O δ w).mpr ⟨hball c hca hw,lt_trans hb h₁,
      lt_trans hq h₂,action_sub hl.le hc h₄.le hv,lt_trans hz h₃⟩
  apply certify ho ⟨C⟩ ?_ ?_ (hcode.mono sub)
  · intro w hw
    obtain ⟨h,hz⟩ := A.admissible O δ hs hd.le hd'.le (sub hw)
    exact (h.solve hz.le).1
  · intro w hw t ht z
    obtain ⟨hq,hp',hw'⟩ := (Additive.mem_domain _ _ hc.le).mp hw.1.2.2
    exact (annulus_rule _ _ _ S E β f w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 t z
      ((A.positive.trans hl).trans hq) hp' ((hw'.trans h₄).trans hd') ht).2.2

theorem offered (s : Supply T) {P : FiniteSpace} {D : ℝ → ℝ → Set (P.X × ℝ)}
    {f : P.X × Dulac.Plane → ℝ} (h : Allowed P D f) : Available T D f := by
  cases h with
  | box p B long hr ha => exact box_available s p B long hr ha
  | root p E F hr ha => exact root_available s p E F hr ha
  | two p C F hp hl ha hn => exact two_available s p C F hp hl ha hn
  | large p E up F hr ha => exact large_available s p E up F hr ha
  | annulus p S E β F hS hE hβ ha => exact ann_available s p S E β F hS hE hβ ha

end DulacOmin.EndpointExpansion
