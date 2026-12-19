module

public import PeriodDescent.Inverse
public import PeriodEtale.Dense

@[expose] public section

/-!
# The prime ideal of a connected complex chart
-/

namespace SharpPeriods.Point

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The holomorphic identity principle on implicit coordinate patches
-/

section Disc

open SharpLN.LN Boxes Descent AlgebraicChart MvPolynomial Metric

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

theorem large_connected : IsPreconnected (polydisc n 32) := by
  have he : polydisc n 32 = ball 0 32 := by
    ext x
    rw [mem_ball,dist_pi_lt_iff (by norm_num : (0:ℝ)<32)]
    simp only [Pi.zero_apply,dist_zero_right]; rfl
  rw [he]
  exact (convex_ball _ _).isPreconnected

def Vanishes (A : Affine n a) (f : Space (n+a) → ℂ) (x : Space (n+a)) :=
  ∀ᶠ y in 𝓝[A.part] x, f y = 0

variable {f : Space (n+a) → ℂ} (hf : AnalyticOnNhd ℂ f A.part)

include hf in
theorem disc_identity {x y : Space (n+a)} (hx : x ∈ A.part) (hy : y ∈ A.part)
    (hu : x ∈ D.inner) (hv : y ∈ D.inner) (he : Vanishes A f x) : f y = 0 := by
  let g := f ∘ D.lift
  have ha : AnalyticOnNhd ℂ g (polydisc n 32) :=
    fun t ht => (hf _ (D.into ht)).comp (D.selector.analytic _ ht)
  have hs {z : Space (n+a)} (hz : z ∈ D.inner) : D.coordinate z ∈ polydisc n 32 :=
    fun i => (hz.2 i).trans (by norm_num)
  have hd := D.lift_coordinate hx hu
  have ht : Tendsto D.lift (𝓝 (D.coordinate x)) (𝓝 x) := by
    have h : ContinuousAt D.lift (D.coordinate x) := (D.selector.analytic _ (hs hu)).continuousAt
    simpa only [ContinuousAt,hd] using h
  have hg : g =ᶠ[𝓝 (D.coordinate x)] 0 := by
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp he),Cover.disc_open.mem_nhds (hs hu)] with t h h'
    exact h (D.into h')
  have hr := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero large_connected (hs hu) hg (hs hv)
  change f (D.lift (D.coordinate y)) = 0 at hr
  rwa [D.lift_coordinate hy hv] at hr

include hf in
theorem disc_zero {x y : Space (n+a)} (hx : x ∈ A.part) (hu : x ∈ D.inner) (hv : y ∈ D.inner)
    (he : Vanishes A f x) : Vanishes A f y := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [D.inner_open.mem_nhds hv] with z hz h
  exact disc_identity D hf hx h hu hz he

include hf in
theorem clopen : IsClopen {x : A.part | Vanishes A f x} := by
  let S : Set A.part := {x | Vanishes A f x}
  have ht (x : A.part) : ∀ᶠ y in 𝓝 x, (x ∈ S ↔ y ∈ S) := by
    obtain ⟨P,hp⟩ := A.disc_exists x.property
    have hi : x.val ∈ P.inner := hp ▸ P.center_inner
    filter_upwards [continuous_subtype_val.continuousAt (P.inner_open.mem_nhds hi)] with y hy
    exact ⟨disc_zero P hf x.property hi hy,disc_zero P hf y.property hy hi⟩
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_),
    isOpen_iff_mem_nhds.mpr fun x hx => ?_⟩
  · exact (ht x).mono fun y hy h => hx (hy.mpr h)
  · exact (ht x).mono fun y hy => hy.mp hx

include hf in
theorem rigidity (hc : IsPreconnected A.part) {x : Space (n+a)} (hx : x ∈ A.part)
    (he : Vanishes A f x) : ∀ y ∈ A.part, f y = 0 := by
  let : PreconnectedSpace A.part := Subtype.preconnectedSpace hc
  have h := (clopen hf).eq_univ ⟨⟨x,hx⟩,he⟩
  intro y hy
  have hh : (⟨y,hy⟩ : A.part) ∈ {x : A.part | Vanishes A f x} := h.symm ▸ mem_univ _
  exact Filter.Eventually.self_of_nhdsWithin (p := fun t => f t = 0) hh hy

end Disc

/-!
## The prime ideal of a connected complex chart
-/

section Ideal

open SharpLN.LN Boxes Descent AlgebraicChart MvPolynomial

variable {n a : ℕ} (A : Affine n a)

def vanishing : Ideal (CPoly (n+a)) := ⨅ x : A.part, RingHom.ker (eval x.val)

theorem mem_iff (p : CPoly (n+a)) : p ∈ vanishing A ↔ ∀ x ∈ A.part, eval x p = 0 := by
  rw [vanishing,Ideal.mem_iInf]
  exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x.val x.property⟩

theorem prime (h : IsConnected A.part) : (vanishing A).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_,fun {p q} hpq => ?_⟩
  · intro e
    obtain ⟨x,hx⟩ := h.nonempty
    have h1 : 1 ∈ vanishing A := by rw [e]; exact Submodule.mem_top
    exact one_ne_zero ((map_one (eval x)).symm.trans ((mem_iff A 1).mp h1 x hx))
  by_cases hp : p ∈ vanishing A
  · exact Or.inl hp
  right
  rw [mem_iff] at hp hpq ⊢
  push Not at hp
  obtain ⟨x,hx,he⟩ := hp
  apply rigidity (fun y _ => eval_analytic q y) h.isPreconnected hx
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [(eval_analytic p x).continuousAt.eventually_ne he] with y hy hm
  exact (mul_eq_zero.mp ((map_mul (eval y) p q).symm.trans (hpq y hm))).resolve_left hy

/-- A prime containing the auxiliary equations and vanishing
on the analytic patch. -/
structure Component where
  ideal : Ideal (CPoly (n+a))
  prime : ideal.IsPrime
  equations : ∀ i : Fin a, A.eqs (i.natAdd n) ∈ ideal
  points : ideal ≤ vanishing A
  nonempty : A.part.Nonempty

def connected (h : IsConnected A.part) : Component A :=
  ⟨vanishing A,prime A h,fun i => (mem_iff A _).mpr (fun _ hx => hx.2 i),le_refl _,h.nonempty⟩

def params : CPoly n →+* CPoly (n+a) := eval₂Hom C (fun i => A.eqs (i.castAdd a))

theorem params_eval (p : CPoly n) (x : Space (n+a)) : eval x (params A p) = eval (A.u x) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [params]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    simp only [params,eval₂Hom_X',eval_X]; rfl

theorem independent (h : A.part.Nonempty) (p : CPoly n) (hp : params A p ∈ vanishing A) : p = 0 := by
  by_contra he
  obtain ⟨x,hx⟩ := h
  obtain ⟨D,_⟩ := A.disc_exists hx
  obtain ⟨z,hz,hn⟩ := mem_closure_iff_nhds.mp (Etale.nonzero_dense he (A.u D.center)) _
    ((neighborhood_open D).mem_nhds (neighborhood_mem D))
  have ht := (mem_iff A _).mp hp _ (unscale_into D hz)
  rw [params_eval,unscale_right D hz] at ht
  exact hn ht

end Ideal

end
end SharpPeriods.Point
