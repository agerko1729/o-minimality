import LeafCharts

/-!
# Products and clean intersections

The indexing matches that of `SharpPfaffian.Geometry.Model`. At each
hit, individual equations assemble into a triangular residual valid
locally, with the same contact kernels on the whole test. The local
clean intersection lemma then applies unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Rolle

open LN Filtration Presentation Extension Set Filter Function Module
open scoped Topology

open Triangular (truncate truncate_zero)

variable {m n : ℕ} {W : Set (RealSpace m)} {V : Set (RealSpace n)}

structure System (W : Set (RealSpace m)) where
  test : Fin m → Condition W

namespace System

def free (m : ℕ) : System (univ : Set (RealSpace m)) := ⟨fun _ => Condition.free univ⟩

variable (P : System W)

def row (i : Fin m) := (P.test i).row

def restrict {S : Set (RealSpace m)} (hs : S ⊆ W) : System S :=
  ⟨fun i => (P.test i).restrict hs⟩

def product (Q : System V) : System (joinSet W V) :=
  ⟨Fin.append (fun i => (P.test i).pull (linearProject (left m n)) (fun _ h => h.1))
    (fun i => (Q.test i).pull (linearProject (right m n)) (fun _ h => h.2))⟩

def locus (j : ℕ) := {x | ∀ i : Fin m, i.val < j → x ∈ (P.test i).locus}

theorem mem_locus (j : ℕ) (x : RealSpace m) :
    x ∈ P.locus j ↔ ∀ i : Fin m, i.val < j → x ∈ (P.test i).locus := Iff.rfl

theorem locus_zero : P.locus 0 = univ := by ext; simp [mem_locus]

theorem free_locus (m : ℕ) : (free m).locus m = univ := by
  ext; simp [free,Condition.free,locus]

theorem locus_succ (i : Fin m) :
    P.locus (i.val+1) = P.locus i.val ∩ (P.test i).locus := by
  ext x
  simp only [mem_inter_iff, mem_locus]
  refine ⟨fun h => ⟨fun k hk => h k (by omega), h i (by omega)⟩, ?_⟩
  rintro ⟨h,he⟩ k hk
  by_cases hh : k.val < i.val
  · exact h k hh
  · have : k = i := Fin.ext (by omega)
    rwa [this]

theorem product_locus (Q : System V) :
    (P.product Q).locus (m+n) = joinSet (P.locus m) (Q.locus n) := by
  ext x
  constructor
  · intro h
    have hh (i : Fin (m+n)) := h i i.isLt
    constructor
    · intro i _
      have he := hh (Fin.castAdd n i)
      simp only [product, Fin.append_left] at he
      exact he
    · intro i _
      have he := hh (Fin.natAdd m i)
      simp only [product, Fin.append_right] at he
      exact he
  · rintro ⟨hl,hr⟩ i _
    refine Fin.addCases (motive := fun i => x ∈ ((P.product Q).test i).locus)
      (fun i => ?_) (fun i => ?_) i
    · simp only [product, Fin.append_left]
      exact hl i i.isLt
    · simp only [product, Fin.append_right]
      exact hr i i.isLt

theorem relative_closed (j : ℕ) : closure (W ∩ P.locus j) ∩ W ⊆ P.locus j := by
  rintro x ⟨hx,hw⟩ i hi
  by_contra hn
  obtain ⟨y,hy,hyW,hyP⟩ := mem_closure_iff_nhds.mp hx _ ((P.test i).closed x hw hn)
  exact hy hyW (hyP i hi)

theorem compact (j : ℕ) {A : Set (RealSpace m)} (hA : IsCompact A) (hW : A ⊆ W) :
    IsCompact (A ∩ P.locus j) := by
  have he : A ∩ P.locus j = A ∩ closure (W ∩ P.locus j) := by
    ext x
    exact ⟨fun hx => ⟨hx.1,subset_closure ⟨hW hx.1,hx.2⟩⟩,
      fun hx => ⟨hx.1,P.relative_closed j ⟨hx.2,hW hx.1⟩⟩⟩
  rw [he]
  exact hA.inter_right isClosed_closure

def field (j : ℕ) (x : RealSpace m) : RealSpace m →L[ℝ] RealSpace m :=
  ContinuousLinearMap.pi (truncate j (fun i => P.row i x))

def plane (L : RealSpace m → CoordinateRanks.Plane m) (j : ℕ) (x : RealSpace m) :=
  L x ⊓ (P.field j x).ker

theorem mem_plane (L : RealSpace m → CoordinateRanks.Plane m) (j : ℕ) (x v : RealSpace m) :
    v ∈ P.plane L j x ↔ v ∈ L x ∧ ∀ i : Fin m, i.val < j → P.row i x v = 0 := by
  change v ∈ L x ∧ P.field j x v = 0 ↔ _
  have he : P.field j x v = truncate j (fun i => P.row i x v) := by
    funext i
    change truncate j (fun k => P.row k x) i v = _
    by_cases hi : i.val < j <;> simp [truncate, hi]
  rw [he, truncate_zero]

theorem plane_zero (L : RealSpace m → CoordinateRanks.Plane m) (x : RealSpace m) :
    P.plane L 0 x = L x := by ext; simp [mem_plane]

theorem plane_succ (L : RealSpace m → CoordinateRanks.Plane m) (i : Fin m) (x : RealSpace m) :
    P.plane L (i.val+1) x = P.plane L i.val x ⊓ (P.row i x).ker := by
  ext v
  change v ∈ P.plane L (i.val+1) x ↔ v ∈ P.plane L i.val x ∧ P.row i x v = 0
  rw [mem_plane,mem_plane]
  refine ⟨fun h => ⟨⟨h.1,fun k hk => h.2 k (by omega)⟩,h.2 i (by omega)⟩, ?_⟩
  rintro ⟨⟨h,h'⟩,he⟩
  refine ⟨h,fun k hk => ?_⟩
  by_cases hh : k.val < i.val
  · exact h' k hh
  · have : k = i := Fin.ext (by omega)
    rwa [this]

/-- At a given hit, materialize just the residuals used in that prefix.
The row kernels are fixed globally even though these residuals work
only near the hit. -/
theorem local_model (j : ℕ) {x : RealSpace m} (hx : x ∈ W) (hz : x ∈ P.locus j) :
    ∃ B : Triangular.Model {x},
      (∀ᶠ y in 𝓝 x, y ∈ W → (y ∈ P.locus j ↔ y ∈ B.locus j)) ∧
      (∀ i : Fin m, i.val < j → ∀ y ∈ W, (B.row i y).ker = (P.row i y).ker) := by
  classical
  have h (i : Fin m) : ∃ (f : RealSpace m → ℝ) (r : RealSpace m → RealSpace m →L[ℝ] ℝ),
      ContDiffAt ℝ 1 f x ∧ ContinuousAt r x ∧
      (i.val < j → ∀ y ∈ W, (r y).ker = (P.row i y).ker) ∧
      (∀ᶠ y in 𝓝 x, i.val < j → y ∈ W → (y ∈ (P.test i).locus ↔ f y = 0)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y - r y‖ ≤ M * ‖f y‖ := by
    by_cases hi : i.val < j
    · obtain ⟨f,r,hf,hr,hk,he,hm⟩ := (P.test i).local_eq x hx (hz i hi)
      exact ⟨f,r,hf,hr,fun _ => hk,he.mono (fun _ he _ => he),hm⟩
    · exact ⟨fun _ => 0, fun _ => 0, contDiffAt_const, continuousAt_const,
        fun h => (hi h).elim, Eventually.of_forall fun _ h => (hi h).elim,
        0, le_rfl, Eventually.of_forall fun _ => by simp⟩
  choose f r hf hr hk he M hp hm using h
  let B : Triangular.Model {x} := {
    f := fun y i => f i y
    row := r
    smooth := fun y hy => by rw [mem_singleton_iff.mp hy]; exact contDiffAt_pi.mpr hf
    continuous := fun i y hy => by rw [mem_singleton_iff.mp hy]; exact hr i
    error := by
      intro i y hy _
      rw [mem_singleton_iff.mp hy]
      refine ⟨M i, hp i, ?_⟩
      filter_upwards [hm i] with z hz
      refine hz.trans (mul_le_mul_of_nonneg_left ?_ (hp i))
      simpa [truncate] using norm_le_pi_norm (truncate (i.val+1) (fun k => f k z)) i }
  refine ⟨B,?_,hk⟩
  filter_upwards [eventually_all.mpr he] with y hy hw
  rw [mem_locus,B.mem_locus]
  exact forall_congr' fun i => forall_congr' fun hi => hy i hi hw

end System

/-- The only labels needed on an ambient test patch are coordinate
mobility labels on the successive contact kernels. -/
structure Stratum {W : Set (RealSpace m)} (P : System W) where
  source : Set (RealSpace m)
  subset : source ⊆ W
  plane : RealSpace m → CoordinateRanks.Plane m
  charts : ∀ x ∈ source, ∃ k, Nonempty (LocalSheet source plane k x)
  labels : ∀ j ≤ m, ∀ x ∈ source, ∀ y ∈ source,
    CoordinateRanks.label (P.plane plane j x) = CoordinateRanks.label (P.plane plane j y)

namespace Stratum

variable {W : Set (RealSpace m)} {P : System W} (T : Stratum P) {j : ℕ}

def carrier (j : ℕ) := T.source ∩ P.locus j

theorem sheets (hj : j ≤ m) {x : RealSpace m} (hx : x ∈ T.carrier j) :
    ∃ k, Nonempty (LocalSheet (T.carrier j) (P.plane T.plane j) k x) := by
  obtain ⟨k,⟨c⟩⟩ := T.charts x hx.1
  have hW := T.subset hx.1
  obtain ⟨B,hB,hker⟩ := P.local_model j hW hx.2
  have hplane (y) (hy : y ∈ T.source) : B.plane T.plane j y = P.plane T.plane j y := by
    ext v
    rw [B.mem_plane,P.mem_plane]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    change v ∈ (B.row i y).ker ↔ v ∈ (P.row i y).ker
    rw [hker i hi y (T.subset hy)]
  have hz : x ∈ B.locus j := (hB.self_of_nhds hW).mp hx.2
  have h₀ : x ∈ ({x} : Set (RealSpace m)) := mem_singleton x
  obtain ⟨M,hM,he⟩ := B.prefix_error j h₀ hz
  obtain ⟨b⟩ := c.clean hx.2 (B.residual_smooth j h₀) (B.field_continuous j h₀)
    (hB.mono fun y h hy => h (T.subset hy)) hM he (by
      intro y hy
      have h₁ := CoordinateRanks.dimension (T.labels j hj y hy x hx.1)
      have h₂ := CoordinateRanks.dimension (T.labels 0 (Nat.zero_le _) y hy x hx.1)
      rw [P.plane_zero,P.plane_zero] at h₂
      rw [← hplane _ hy,← hplane _ hx.1] at h₁
      have ha := rank_inf_kernel (T.plane x) (B.field j x).toLinearMap
      have hb := rank_inf_kernel (T.plane y) (B.field j y).toLinearMap
      unfold Triangular.Model.plane at h₁
      rw [h₁,h₂] at hb
      omega)
  refine ⟨k,⟨b.u,b.z,b.eq,b.back,?_⟩⟩
  filter_upwards [b.model] with y hy
  exact ⟨hy.1,hy.2.1,hy.2.2.trans (hplane _ hy.1.1)⟩

end Stratum

end SharpLN.Rolle
