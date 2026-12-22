module

public import Speissegger.Subanalytic.Approx.Weights
public import Speissegger.Subanalytic.Approx.Coordinate

/-!
# Include the size of the state in the weighted comparison

Approximability supplies a base scale comparable to the small
state itself. At the largest scale either the rescaled state
has a nonzero limit, or a lower coefficient survives.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior


variable {k : ℕ}

structure Balance (D : Coordinate K v) (c : X → Fin k → ℝ) where
  r : X → ℝ
  hr : K.mem r
  nz : ∀ᶠ x in p.l, r x ≠ 0
  limit : Tendsto r p.l (𝓝 0)
  d : Fin k → ℝ
  normalized : Tendsto (fun x i => c x i / r x ^ (k-i.val)) p.l (𝓝 d)
  C : Coordinate K v
  identity : ∀ᶠ x in p.l, D.z x = r x * C.z x
  active : C.y ≠ 0 ∨ d ≠ 0

theorem Coordinate.balance (D : Coordinate K v) (h : Approximable K v) (hy : D.y = 0)
    {c : X → Fin k → ℝ} (hc : K.Maps c) (ht : Tendsto c p.l (𝓝 0)) : Nonempty (Balance D c) := by
  obtain ⟨u,a,hu,hn,ha,hw⟩ := h D.b D.hb
  let w := fun x => (v x-D.b x)/u x
  let b := fun x => u x / D.r x
  have hb : K.mem b := K.div hu D.hr
  have hb' : ∀ᶠ x in p.l, b x ≠ 0 := (hn.and D.nz).mono fun _ h => div_ne_zero h.1 h.2
  have he : ∀ᶠ x in p.l, D.z x = b x * w x := by
    filter_upwards [D.nz,hn] with x h₀ h₁
    unfold z b w
    field_simp
  have hbl : Tendsto b p.l (𝓝 0) := by
    have hh := D.limit.div hw ha
    rw [hy,zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [he,hw.eventually_ne ha] with x he hn
    change D.z x / w x = b x
    rw [he,mul_div_cancel_right₀ _ hn]
  let e := fun x (i : Option (Fin k)) => i.elim (b x) (c x)
  let n := fun (i : Option (Fin k)) => i.elim 1 (fun j => k - j.val)
  have hem : K.Maps e := by
    apply K.maps_pi
    rintro (_ | i)
    · exact hb
    exact K.component hc i
  have hel : Tendsto e p.l (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    rintro (_ | i)
    · exact hbl
    exact tendsto_pi_nhds.mp ht i
  have hpos : ∀ i, 0 < n i := by
    rintro (_ | i)
    · exact zero_lt_one
    exact Nat.sub_pos_of_lt i.isLt
  rcases K.weighted hem hel n hpos with hz | ⟨r,q,hr,hl,hn,hq,hq'⟩
  · obtain ⟨x,hx,hz⟩ := (hb'.and hz).exists
    exact (hx (congrFun hz none)).elim
  let l := q none
  let d := fun i => q (some i)
  have hq₀ : Tendsto (fun x => b x / r x) p.l (𝓝 l) := by
    simpa only [e,n,Option.elim_none,pow_one] using tendsto_pi_nhds.mp hq none
  have hqd : Tendsto (fun x i => c x i / r x ^ (k-i.val)) p.l (𝓝 d) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hq (some i)
  have hlim : Tendsto (fun x => (v x - D.b x) / (D.r x*r x)) p.l (𝓝 (l*a)) := by
    refine (hq₀.mul hw).congr' ?_
    filter_upwards [he] with x hx
    rw [← div_div,show (v x-D.b x)/D.r x = b x*w x from hx]
    change b x / r x * w x = b x * w x / r x
    ring
  let C : Coordinate K v := ⟨D.b,D.r*r,D.hb,K.mul D.hr hr,
    (D.nz.and hn).mono fun _ h => mul_ne_zero h.1 h.2,l*a,hlim⟩
  have he' : ∀ᶠ x in p.l, D.z x = r x * C.z x := by
    filter_upwards [hn] with x hx
    change _ = r x * ((v x-D.b x)/(D.r x*r x))
    rw [← div_div,mul_div_cancel₀ _ hx]
    rfl
  refine ⟨⟨r,hr,hn,hl,d,hqd,C,he',?_⟩⟩
  by_cases hl : l = 0
  · right
    intro he
    apply hq'
    funext i
    cases i with
    | none => exact hl
    | some i => exact congrFun he i
  exact .inl (mul_ne_zero hl ha)

lemma Balance.zero {D : Coordinate K v} {c : X → Fin k → ℝ} (P : Balance D c) (i : Fin k)
    (hi : ∀ᶠ x in p.l, c x i = 0) : P.d i = 0 := by
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp P.normalized i)
  exact tendsto_const_nhds.congr' (hi.mono fun _ h => by simp [h])

end Approx
end Speissegger.Subanalytic
