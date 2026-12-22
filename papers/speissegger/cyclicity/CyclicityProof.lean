module
public import CyclicityLocal
public import SignedQuestion
public import Dulac.TimeChange.Orbit

/-!
# From coherent directions to periodic vector-field orbits

For a coherent sign vector the sum has exactly the common zero set.
On a regular circuit the ratio of velocities is continuous and nowhere
zero. The periodic clock from Dulac.TimeChange.Orbit handles either
orientation. Equality of periodic image sets transfers isolation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Cyclicity
open Question FamilyQuestion CycleQuestion
set_option autoImplicit false

variable {A : Type} {m : ℕ}
  {G : Fin m → A × Space → Space} {a : A} {s : Fin m → Bool} {p : Space}

private theorem sign_sq (i : Fin m) : sign s i * sign s i = 1 := by
  unfold sign
  split <;> norm_num

private theorem rescale (v : Space) (b : ℝ) {c : ℝ} (h : c ≠ 0) :
    b • v = (b/c) • (c • v) := by rw [← mul_smul, div_mul_cancel₀ _ h]

/-- A coherent sum represents exactly the original nonzero directions. -/
private theorem directions (h : Coherent G a s) (hp : p ∈ sphere) {u : Space} (hu : u ≠ 0) :
    (∃ (i : Fin m) (t : ℝ), u = t • G i (a,p)) ↔ ∃ t : ℝ, u = t • signed G s (a,p) := by
  obtain ⟨v,c,hc,he⟩ := h p hp
  have hs : signed G s (a,p) = (∑ i, c i) • v := by
    unfold signed
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [he, ← mul_smul, ← mul_assoc, sign_sq, one_mul]
  constructor
  · rintro ⟨i,t,ht⟩
    rw [he i, ← mul_smul] at ht
    have hn : c i ≠ 0 := fun hz => hu (by simpa [hz] using ht)
    have hpos : 0 < ∑ j, c j := lt_of_lt_of_le (lt_of_le_of_ne (hc i) hn.symm)
      (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i))
    rw [hs]
    exact ⟨_, ht.trans (rescale _ _ hpos.ne')⟩
  rintro ⟨t,ht⟩
  rw [hs, ← mul_smul] at ht
  have hex : ∃ i, c i ≠ 0 := by
    by_contra! hz
    exact hu (by simpa [hz] using ht)
  obtain ⟨i,hi⟩ := hex
  have hn : sign s i ≠ 0 := by unfold sign; split <;> norm_num
  refine ⟨i, t * (∑ j, c j) / (sign s i * c i), ?_⟩
  rw [he i]
  exact ht.trans (rescale _ _ (mul_ne_zero hn hi))

private theorem dot_ne {v : Space} (hv : v ≠ 0) : dot v v ≠ 0 := by
  rintro h
  apply hv
  rcases v with ⟨⟨x,y⟩,z⟩
  change x*x + y*y + z*z = 0 at h
  have hx : x = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
  have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  rw [hx,hy,hz]
  rfl

private theorem continuous_dot {X Y : Space → Space} {C : Set Space}
    (hx : ContinuousOn X C) (hy : ContinuousOn Y C) :
    ContinuousOn (fun p => dot (X p) (Y p)) C :=
  ((hx.fst.fst.mul hy.fst.fst).add (hx.fst.snd.mul hy.fst.snd)).add (hx.snd.mul hy.snd)

/-- No choice of a generator as a function of the phase point is needed.
The dot product recovers the time change even across patch boundaries. -/
private theorem time_change {X Y : Space → Space} {C : Set Space}
    (hp : Periodic X C) (hx : ContinuousOn X C) (hy : ContinuousOn Y C)
    (he : ∀ p ∈ C, X p ≠ 0 ∧ ∃ t : ℝ, X p = t • Y p) : Periodic Y C := by
  let f := fun p => dot (Y p) (X p) / dot (Y p) (Y p)
  have hn (p) (hc : p ∈ C) : dot (Y p) (Y p) ≠ 0 := by
    apply dot_ne
    obtain ⟨h,_,ht⟩ := he p hc
    intro hz
    exact h (by simpa [hz] using ht)
  have hf (p) (hc : p ∈ C) : X p = f p • Y p := by
    obtain ⟨_,t,ht⟩ := he p hc
    have hd : dot (Y p) (t • Y p) = t * dot (Y p) (Y p) := Sphere.dot_smul _ _ _
    dsimp only [f]
    rw [ht,hd,mul_div_cancel_right₀ _ (hn p hc)]
  apply Dulac.IsPeriodicOrbit.of_smul hp ((continuous_dot hy hx).div (continuous_dot hy hy) hn) _ hf
  intro p hc hz
  change f p = 0 at hz
  exact (he p hc).1 (by rw [hf p hc, hz, zero_smul])

private theorem continuous_sphere {Y : A × Space → Space}
    (h : Spherical (univ ×ˢ sphere) Y) (a : A) : ContinuousOn (fun p => Y (a,p)) sphere := by
  intro p hp
  obtain ⟨n,hn,hv⟩ := Sphere.exists_visible hp
  have hm : Sphere.read n p ∈ fromChart n ⁻¹' fibre (univ ×ˢ sphere) a :=
    ⟨mem_univ _, (Sphere.paint_visible hn _).1⟩
  have hc := ((h.2.1 a n hn).contDiffAt ((h.1 a n hn).mem_nhds hm)).continuousAt
  have he : ContinuousWithinAt (fun q => Y (a,Sphere.paint n (Sphere.read n q))) sphere p :=
    (hc.comp (Sphere.analytic_read hn hv).continuousAt).continuousWithinAt
  apply he.congr_of_eventuallyEq _ (by rw [Sphere.paint_read hn hv])
  have hne : p ≠ Sphere.pole n := hv.2
  filter_upwards [self_mem_nhdsWithin, (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds]
    with q hq hnq
  rw [Sphere.paint_read hn ⟨hq,hnq⟩]

private theorem phase_eq (a : A) : sphere ∩ fibre (univ ×ˢ sphere) a = sphere :=
  inter_eq_left.mpr (fun _ h => ⟨mem_univ _,h⟩)

/-- A regular closed image can be traversed by the coherent signed
sum, and conversely every periodic orbit of the sum is regular. -/
theorem line_orbit_iff (h : Coherent G a s) (hr : Spherical (univ ×ˢ sphere) (signed G s))
    (C : Set Space) : LineOrbit G a C ↔ Orbit sphere (fun p => signed G s (a,p)) C := by
  have hs := continuous_sphere hr a
  constructor
  · rintro ⟨X,hX,hc,ht⟩
    refine ⟨time_change hX.1 hc (hs.mono hX.2) ?_,hX.2⟩
    intro p hp
    obtain ⟨hn,hp'⟩ := ht p hp
    exact ⟨hn,(directions h (hX.2 hp) hn).mp hp'⟩
  intro hc
  refine ⟨_,hc, hs.mono hc.2, fun p hp => ?_⟩
  have hmask := (GlobalSections.sphere_mask hr a C).mp ((phase_eq a).symm ▸ hc)
  have hn := (hmask.2 hp).2
  change (univ ×ˢ sphere).indicator (signed G s) (a,p) ≠ 0 at hn
  rw [indicator_of_mem (show (a,p) ∈ univ ×ˢ sphere from ⟨mem_univ _,hc.2 hp⟩)] at hn
  exact ⟨hn, (directions h (hc.2 hp) hn).mpr ⟨1, (one_smul ℝ _).symm⟩⟩

theorem line_cycle_iff (h : Coherent G a s) (hr : Spherical (univ ×ˢ sphere) (signed G s))
    (C : Set Space) : LineCycle G a C ↔ LimitCycle sphere (fun p => signed G s (a,p)) C := by
  simp only [LineCycle, LimitCycle, line_orbit_iff h hr]

theorem signed_finiteness : SignedFiniteness := by
  intro A _ _ _ K m G hG hs
  have h (s : Fin m → Bool) := (Appendix.bounded A).2 (signed G s) _ (hG s).1 (hG s).2
  choose N hN using h
  refine ⟨Finset.univ.sup N, fun a ha => ?_⟩
  obtain ⟨s,hc⟩ := hs a ha
  have he : {C | LineCycle G a C} = Bounds.isolated (signed G s) (univ ×ˢ sphere) sphere a := by
    ext C
    change LineCycle G a C ↔ LimitCycle (sphere ∩ fibre (univ ×ˢ sphere) a) _ C
    rw [phase_eq]
    exact line_cycle_iff hc (hG s).2 C
  rw [he]
  exact (hN s a).trans (by exact_mod_cast (Finset.le_sup (f := N) (Finset.mem_univ s)))

end Speissegger.Cyclicity
