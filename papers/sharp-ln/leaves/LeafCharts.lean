import LeafStatement
import SharpPfaffian.Geometry.Product

/-!
# Local equations for constraints and their linear pullbacks

Use the incidence predicate globally, normalizing its covector only near
each hit. Reset the omitted coordinate to the graph. The discrepancy
derivative does not change under this translation and the normalized
covector is locally Lipschitz. This gives the error bound required in
the clean intersection theorem.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Rolle

open LN Filtration Presentation Extension Set Filter Function Module
open scoped Topology

variable {m n : ℕ} {W : Set (RealSpace m)}

/-- A single equation with only local defining functions. The row may
jump by a nonzero scalar at any point. -/
structure Condition (W : Set (RealSpace m)) where
  locus : Set (RealSpace m)
  row : RealSpace m → RealSpace m →L[ℝ] ℝ
  closed : ∀ x ∈ W, x ∉ locus → ∀ᶠ y in 𝓝 x, y ∈ W → y ∉ locus
  local_eq : ∀ x ∈ W, x ∈ locus → ∃ (f : RealSpace m → ℝ)
    (r : RealSpace m → RealSpace m →L[ℝ] ℝ),
    ContDiffAt ℝ 1 f x ∧ ContinuousAt r x ∧
    (∀ y ∈ W, (r y).ker = (row y).ker) ∧
    (∀ᶠ y in 𝓝 x, y ∈ W → (y ∈ locus ↔ f y = 0)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y - r y‖ ≤ M*‖f y‖
  rolle : ∀ (a b : ℝ) (u : ℝ → RealSpace m), a < b →
    (∀ s ∈ Icc a b, u s ∈ W ∧ ContDiffAt ℝ 1 u s) → u a ∈ locus → u b ∈ locus →
      ∃ s ∈ Icc a b, row (u s) (deriv u s) = 0

namespace Condition

def free (W : Set (RealSpace m)) : Condition W where
  locus := univ
  row _ := 0
  closed _ _ h := (h (mem_univ _)).elim
  local_eq _ _ _ := ⟨fun _ => 0, fun _ => 0, contDiffAt_const, continuousAt_const,
    fun _ _ => rfl, Eventually.of_forall fun _ _ => by simp, 0, le_rfl,
    Eventually.of_forall fun _ => by simp⟩
  rolle a _ _ h _ _ _ := ⟨a, ⟨le_rfl,h.le⟩,rfl⟩

def restrict (c : Condition W) {V : Set (RealSpace m)} (hv : V ⊆ W) : Condition V where
  locus := c.locus
  row := c.row
  closed x hx hn := (c.closed x (hv hx) hn).mono (fun _ h hy => h (hv hy))
  local_eq x hx hn := by
    obtain ⟨f,r,hf,hr,hk,hl,he⟩ := c.local_eq x (hv hx) hn
    exact ⟨f,r,hf,hr,fun y hy => hk y (hv hy),hl.mono (fun _ h hy => h (hv hy)),he⟩
  rolle a b u h hs := c.rolle a b u h (fun s ht => ⟨hv (hs s ht).1,(hs s ht).2⟩)

def pull (c : Condition W) (p : RealSpace n →L[ℝ] RealSpace m) {V : Set (RealSpace n)}
    (hv : MapsTo p V W) : Condition V where
  locus := p ⁻¹' c.locus
  row x := (c.row (p x)).comp p
  closed x hx hn := ((p.continuous.tendsto x).eventually
    (c.closed _ (hv hx) hn)).mono (fun _ h hy => h (hv hy))
  local_eq x hx hn := by
    obtain ⟨f,r,hf,hr,hk,hl,M,hM,he⟩ := c.local_eq _ (hv hx) hn
    have ht := p.continuous.tendsto x
    refine ⟨f ∘ p,fun y => (r (p y)).comp p,hf.comp x p.contDiff.contDiffAt,
      (hr.comp p.continuous.continuousAt).clm_comp continuousAt_const,?_,
      (ht.eventually hl).mono (fun _ h hy => h (hv hy)),M*‖p‖,by positivity,?_⟩
    · intro y hy
      ext v
      change p v ∈ (r (p y)).ker ↔ p v ∈ (c.row (p y)).ker
      rw [hk _ (hv hy)]
    · filter_upwards [ht.eventually he,ht.eventually (hf.eventually (by simp))] with y hy hfy
      rw [((hfy.differentiableAt one_ne_zero).hasFDerivAt.comp y p.hasFDerivAt).fderiv,
        ← ContinuousLinearMap.sub_comp]
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hy (norm_nonneg _))).trans_eq (by simp only [comp_apply]; ring)
  rolle a b u hab hu ha hb := by
    obtain ⟨s,hs,h⟩ := c.rolle a b (p ∘ u) hab
      (fun s ht => ⟨hv (hu s ht).1,p.contDiff.contDiffAt.comp s (hu s ht).2⟩) ha hb
    have he := (p.hasFDerivAt.comp_hasDerivAt s
      ((hu s hs).2.differentiableAt one_ne_zero).hasDerivAt).deriv
    rw [he] at h
    exact ⟨s,hs,h⟩

end Condition

section

variable (i : Fin m) (g : RealSpace m → ℝ)

private def axis : RealSpace m := Pi.single i 1

private theorem translation (x : RealSpace m) (t : ℝ) :
    discrepancy i g (x + t • axis i) = discrepancy i g x + t := by
  have h : update (x + t • axis i) i 0 = update x i 0 := by
    ext j
    by_cases he : j = i <;> simp [he,axis]
  unfold discrepancy
  rw [h]
  simp [axis]
  ring

private theorem unit_deriv {x : RealSpace m} (hx : DifferentiableAt ℝ (discrepancy i g) x) :
    fderiv ℝ (discrepancy i g) x (axis i) = 1 := by
  let l := fun t : ℝ => x + t • axis i
  have hl : HasDerivAt l (axis i) 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add x
  have he : l 0 = x := by simp [l]
  have hf := (he.symm ▸ hx.hasFDerivAt).comp_hasDerivAt 0 hl
  rw [he, show discrepancy i g ∘ l = fun t => discrepancy i g x + t
    from funext (translation i g x)] at hf
  exact hf.unique ((hasDerivAt_id (0 : ℝ)).const_add _)

private theorem same_deriv (x : RealSpace m) (t : ℝ)
    (hx : DifferentiableAt ℝ (discrepancy i g) x)
    (hy : DifferentiableAt ℝ (discrepancy i g) (x + t • axis i)) :
    fderiv ℝ (discrepancy i g) (x + t • axis i) = fderiv ℝ (discrepancy i g) x := by
  have h := hy.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (t • axis i))
  rw [show discrepancy i g ∘ (fun y => id y + t • axis i) =
    fun y => discrepancy i g y + t from funext (fun y => translation i g y t)] at h
  simpa using h.unique (hx.hasFDerivAt.add_const t)

end

private theorem normal_eq {f r : RealSpace m →L[ℝ] ℝ} (e : RealSpace m)
    (hf : f e = 1) (he : r.ker = f.ker) : r e ≠ 0 ∧ f = (r e)⁻¹ • r := by
  have hn : r e ≠ 0 := by
    intro h
    have hz : e ∈ f.ker := he ▸ (show e ∈ r.ker from h)
    exact one_ne_zero (hf.symm.trans hz)
  refine ⟨hn,ContinuousLinearMap.ext fun v => ?_⟩
  have hk : v - f v • e ∈ f.ker := by change f _ = 0; simp [hf]
  have hh : r (v - f v • e) = 0 := show _ ∈ r.ker from he.symm ▸ hk
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
  change f v = (r e)⁻¹ * r v
  rw [hh,mul_comm (f v),← mul_assoc,inv_mul_cancel₀ hn,one_mul]

variable {d : RealSpace m → Submodule ℝ (RealSpace m)} {L : Set (RealSpace m)}
    (h : IsLeaf W d L)

open scoped Classical

/-- Normal covectors are selected pointwise, without choosing an orientation. -/
def IsLeaf.row (y : RealSpace m) : RealSpace m →L[ℝ] ℝ :=
  if hy : y ∈ W then (h.normal y hy).choose y else 0

theorem IsLeaf.ker {y : RealSpace m} (hy : y ∈ W) : (h.row y).ker = d y := by
  simp only [IsLeaf.row,dite_eq_left hy]
  exact (h.normal y hy).choose_spec.2.2.self_of_nhds

def IsLeaf.condition : Condition W where
  locus := L
  row := h.row
  closed x hx hn := by
    have hs : x ∉ closure L := fun h' => hn (h.closed ⟨h',hx⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hs] with y hy _ hh
    exact hy (subset_closure hh)
  rolle a b u hab hu ha hb := by
    obtain ⟨s,hs,hh⟩ := h.rolle a b u hab hu ha hb
    exact ⟨s,hs,show deriv u s ∈ (h.row (u s)).ker from (h.ker (hu s hs).1).symm ▸ hh⟩
  local_eq x hx hh := by
    classical
    obtain ⟨i,g,hg,hgraph⟩ := h.chart x hh
    let f := discrepancy i g
    obtain ⟨r,hr,_,hk⟩ := h.normal x hx
    let e := axis i
    let s := fun y => (r y e)⁻¹ • r y
    have hn : r x e ≠ 0 := (normal_eq e (unit_deriv i g (hg.differentiableAt one_ne_zero))
      (hk.self_of_nhds.trans (hgraph.self_of_nhds.2 hh).symm)).1
    have hc := hr.clm_apply (contDiffAt_const (c := e))
    have hs : ContDiffAt ℝ 1 s x := (hc.inv hn).smul hr
    let u := fun y => if (s y).ker = (h.row y).ker then s y else h.row y
    have hu : u =ᶠ[𝓝 x] s := by
      filter_upwards [h.domain.mem_nhds hx,hk,hc.continuousAt.eventually_ne hn] with y hy hy' hne
      have he : (s y).ker = (h.row y).ker := by
        rw [h.ker hy,← hy']
        ext v
        change (r y e)⁻¹ * r y v = 0 ↔ r y v = 0
        simp [hne]
      exact ite_eq_left he
    refine ⟨f,u,hg,hs.continuousAt.congr_of_eventuallyEq hu,?_,
      hgraph.mono (fun _ h' _ => h'.1),?_⟩
    · intro y _
      unfold u
      split
      · assumption
      · rfl
    let b := fun y => y + (-f y) • e
    have hb (y) : f (b y) = 0 := by rw [show f (b y) = f y + -f y from translation _ _ _ _]; ring
    have he : b x = x := by simp [b,f,hgraph.self_of_nhds.1.mp hh]
    have ht : Tendsto b (𝓝 x) (𝓝 x) := by
      have h' : ContinuousAt b x := continuousAt_id.add (hg.continuousAt.neg.smul continuousAt_const)
      simpa only [he] using h'.tendsto
    obtain ⟨M,V,hV,hl⟩ := hs.exists_lipschitzOnWith
    have hd := hg.eventually (by simp)
    refine ⟨M*‖e‖,by positivity,?_⟩
    filter_upwards [hu,hV,hd,ht.eventually hV,ht.eventually hd,ht.eventually hk,
      ht.eventually hgraph] with y hy hyV hdy hbV hdb hkb hgb
    have heq : fderiv ℝ f (b y) = s (b y) :=
      (normal_eq e (unit_deriv i g (hdb.differentiableAt one_ne_zero))
        (hkb.trans (hgb.2 (hgb.1.mpr (hb y))).symm)).2
    have hsame : fderiv ℝ f (b y) = fderiv ℝ f y :=
      same_deriv i g y (-f y) (hdy.differentiableAt one_ne_zero) (hdb.differentiableAt one_ne_zero)
    rw [hy,← hsame,heq]
    have h' := hl.dist_le_mul _ hbV _ hyV
    rw [dist_eq_norm,dist_eq_norm,show b y - y = (-f y) • e by simp [b],norm_smul,norm_neg] at h'
    exact h'.trans_eq (by ring)

end SharpLN.Rolle
