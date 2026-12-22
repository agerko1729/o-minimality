module

public import Speissegger.Recovery.StretchGraph

@[expose] public section

/-!
# Pulling back a planar field to globally analytic coordinates

The two coordinate factors are independent. The change of variables
preserves physical time and the signs of both velocity components.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {R : ℝ} {A : Type} {K : Set (A × Plane)} {V : A × Plane → Plane}
local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ

def direct (R : ℝ) (z : Plane) : Plane := (squash R z.1,squash R z.2)
def inverse (R : ℝ) (z : Plane) : Plane := (unsquash R z.1,unsquash R z.2)
def divided (R : ℝ) (z v : Plane) : Plane := (v.1/speed R z.1,v.2/speed R z.2)
def transform (R : ℝ) (V : A × Plane → Plane) (w : A × Plane) : Plane :=
  divided R w.2 (V (w.1,direct R w.2))
def domain (R : ℝ) (K : Set (A × Plane)) : Set (A × Plane) :=
  {w | (w.1,direct R w.2) ∈ K}
def directEnds (R : ℝ) (w : A × Ends) : A × Ends :=
  (w.1,direct R w.2.1,direct R w.2.2)

theorem mem_plane_ball (z : Plane) (r : ℝ) :
    z ∈ Metric.ball 0 r ↔ |z.1| < r ∧ |z.2| < r := by
  simp only [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]

theorem direct_bound (hR : 1 < R) (z : Plane) : direct R z ∈ Metric.ball 0 R :=
  (mem_plane_ball _ _).mpr ⟨squash_bound hR _,squash_bound hR _⟩

theorem direct_unit (hR : 1 < R) (z : Plane) :
    direct R z ∈ Metric.ball 0 1 ↔ z ∈ Metric.ball 0 1 := by
  rw [mem_plane_ball,mem_plane_ball]
  exact and_congr (squash_unit_iff hR z.1) (squash_unit_iff hR z.2)

theorem direct_inverse (hR : 1 < R) {z : Plane} (hz : z ∈ Metric.ball 0 1) :
    direct R (inverse R z) = z := by
  obtain ⟨hx,hy⟩ := (mem_plane_ball _ _).mp hz
  exact Prod.ext (squash_inverse hR hx) (squash_inverse hR hy)

theorem direct_analytic (hR : 1 < R) (z : Plane) : AnalyticAt ℝ (direct R) z :=
  ((squash_analytic hR _).comp analyticAt_fst).prod ((squash_analytic hR _).comp analyticAt_snd)

theorem inverse_deriv (hR : 1 < R) {f : ℝ → Plane} {v : Plane} {s : ℝ}
    (h : HasDerivAt f v s) (hs : f s ∈ Metric.ball 0 1) :
    HasDerivAt (fun t => inverse R (f t)) (divided R (inverse R (f s)) v) s := by
  have hx : HasDerivAt (fun t => (f t).1) v.1 s := by simpa using h.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (f t).2) v.2 s := by simpa using h.hasFDerivAt.snd.hasDerivAt
  obtain ⟨hl,hr⟩ := (mem_plane_ball _ _).mp hs
  have h' := ((unsquash_deriv hR hl).comp s hx).prodMk ((unsquash_deriv hR hr).comp s hy)
  simpa only [Function.comp_def,inverse,divided,div_eq_inv_mul] using h'

theorem direct_deriv (hR : 1 < R) {f : ℝ → Plane} {v : Plane} {s : ℝ}
    (h : HasDerivAt f (divided R (f s) v) s) : HasDerivAt (fun t => direct R (f t)) v s := by
  have hx : HasDerivAt (fun t => (f t).1) (v.1/speed R (f s).1) s := by
    simpa [divided] using h.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (f t).2) (v.2/speed R (f s).2) s := by
    simpa [divided] using h.hasFDerivAt.snd.hasDerivAt
  have h' := ((squash_deriv hR _).comp s hx).prodMk ((squash_deriv hR _).comp s hy)
  apply h'.congr_deriv
  apply Prod.ext <;> dsimp <;> field_simp [(speed_pos hR _).ne']

theorem mono_change (hR : 1 < R) (hK : K ⊆ {w | w.2 ∈ Metric.ball 0 1}) :
    Cone.mono V K Lx = directEnds R '' Cone.mono (transform R V) (domain R K) Lx := by
  ext ⟨a,x,y⟩
  constructor
  · rintro ⟨t,u,ht,rfl,rfl,hu⟩
    have hi (s) (hs : s ∈ Icc 0 t) : u s ∈ Metric.ball 0 1 := hK (hu s hs).2.1
    have he (s) (hs : s ∈ Icc 0 t) := direct_inverse hR (hi s hs)
    refine ⟨(a,inverse R (u 0),inverse R (u t)),?_,?_⟩
    · refine ⟨t,fun s => inverse R (u s),ht,rfl,rfl,fun s hs => ?_⟩
      obtain ⟨hd,hm,hn⟩ := hu s hs
      change HasDerivAt _ (divided R (inverse R (u s)) (V (a,direct R (inverse R (u s))))) s ∧
        (a,direct R (inverse R (u s))) ∈ K ∧
        (V (a,direct R (inverse R (u s)))).1/speed R (inverse R (u s)).1 ≠ 0
      rw [he s hs]
      exact ⟨inverse_deriv hR hd (hi s hs),hm,div_ne_zero hn (speed_pos hR _).ne'⟩
    simp only [directEnds,he _ (left_mem_Icc.mpr ht.le),he _ (right_mem_Icc.mpr ht.le)]
  rintro ⟨⟨b,x',y'⟩,⟨t,u,ht,hx,hy,hu⟩,he⟩
  rw [← he]
  refine ⟨t,fun s => direct R (u s),ht,congrArg (direct R) hx,congrArg (direct R) hy,?_⟩
  intro s hs
  obtain ⟨hd,hm,hn⟩ := hu s hs
  change (V (b,direct R (u s))).1/speed R (u s).1 ≠ 0 at hn
  refine ⟨direct_deriv hR hd,hm,fun hz => hn ?_⟩
  change (V (b,direct R (u s))).1 = 0 at hz
  rw [hz,zero_div]

theorem mono_congr {W : A × Plane → Plane} (he : Set.EqOn V W K) :
    Cone.mono V K Lx = Cone.mono W K Lx := by
  have one (V W : A × Plane → Plane) (h : Set.EqOn V W K) : Cone.mono V K Lx ⊆ Cone.mono W K Lx := by
    rintro ⟨a,x,y⟩ ⟨t,u,ht,hx,hy,hu⟩
    refine ⟨t,u,ht,hx,hy,fun s hs => ?_⟩
    obtain ⟨hd,hm,hn⟩ := hu s hs
    change HasDerivAt u (W (a,u s)) s ∧ (a,u s) ∈ K ∧ (W (a,u s)).1 ≠ 0
    rw [← h hm]
    exact ⟨hd,hm,hn⟩
  exact Subset.antisymm (one V W he) (one W V he.symm)

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {L : Set Atom}

theorem direct_definable (hR : 1 < R) : DefMap L univ (direct R) := by
  let p := DefMap.var (T := L) (X := Plane)
  exact (p.fst.map (squash_definable hR)).pair (p.snd.map (squash_definable hR))

theorem directEnds_definable (hR : 1 < R) : DefMap L univ (directEnds (A := A) R) := by
  let p := DefMap.var (T := L) (X := A × Ends)
  exact p.fst.pair ((p.snd.fst.map (direct_definable hR)).pair (p.snd.snd.map (direct_definable hR)))

theorem domain_definable (hR : 1 < R) (hk : Definable L K) : Definable L (domain R K) := by
  let p := DefMap.var (T := L) (X := A × Plane)
  exact (p.fst.pair (p.snd.map (direct_definable hR))).test hk

theorem transform_definable (hR : 1 < R) (hv : DefMap L univ V) :
    DefMap L univ (transform R V) := by
  let p := DefMap.var (T := L) (X := A × Plane)
  have hw := (p.fst.pair (p.snd.map (direct_definable hR))).map hv
  exact (quotient_definable hw.fst (p.snd.fst.map (speed_definable hR))
    (fun _ => (speed_pos hR _).ne')).pair
    (quotient_definable hw.snd (p.snd.snd.map (speed_definable hR)) (fun _ => (speed_pos hR _).ne'))

end Speissegger.Recovery
