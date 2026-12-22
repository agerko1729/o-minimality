module

public import Speissegger.COne.Enumeration

@[expose] public section

/-!
# Vertical intervals on a planar rim

A definable set with empty interior can have vertical
intervals over only finitely many abscissas. An infinite
projection would allow a differentiable choice of two
endpoints at one point and produce an interior rectangle.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Set Atom} {S : Set (A × Plane)}

def towers (S : Set (A × Plane)) := {w : A × ℝ | (interior (sliceAt (heights S) w)).Nonempty}

theorem towers_definable (hS : Definable L S) : Definable L (towers S) :=
  (interior_definable (heights_definable hS)).ex

theorem towers_finite (ht : Tests L) (hS : Definable L S) (a : A) (he : interior (sliceAt S a) = ∅) :
    (sliceAt (towers S) a).Finite := by
  let R := {w : ℝ × Plane | w.2.1 < w.2.2 ∧ ∀ y ∈ Ioo w.2.1 w.2.2, (a,w.1,y) ∈ S}
  have hR : Definable L R := by
    let p := DefMap.var (T := L) (X := (ℝ × Plane) × ℝ)
    have hi : Definable L {w : (ℝ × Plane) × ℝ | w.2 ∈ Ioo w.1.2.1 w.1.2.2} :=
      (p.fst.snd.fst.less p.snd).inter (p.snd.less p.fst.snd.snd)
    have hj := ((DefMap.const a).pair (p.fst.fst.pair p.snd)).test hS
    let q := DefMap.var (T := L) (X := ℝ × Plane)
    exact (q.snd.fst.less q.snd.snd).inter (hi.imp hj).every
  have hsub : sliceAt (towers S) a ⊆ Prod.fst '' R := by
    rintro x ⟨y,hy⟩
    obtain ⟨p,q,hp,hq⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hy)
    exact ⟨(x,p,q),⟨hp.1.trans hp.2,hq⟩,rfl⟩
  by_contra hi
  obtain ⟨t,f,hf,hg⟩ := differentiable_choice ht hR (Set.Infinite.mono hsub hi)
  obtain ⟨y,hy₁,hy₂⟩ := exists_between (show (f t).1 < (f t).2 from hg.self_of_nhds.1)
  let w := (t,y)
  have hc : ContinuousAt (fun z : Plane => f z.1) w := hf.continuousAt.comp continuousAt_fst
  have hmem : w ∈ interior (sliceAt S a) := by
    apply mem_interior_iff_mem_nhds.mpr
    have hp : ∀ᶠ z : Plane in 𝓝 w, (z.1,f z.1) ∈ R :=
      (show Tendsto Prod.fst (𝓝 w) (𝓝 t) from continuousAt_fst).eventually hg
    have hl : ∀ᶠ z : Plane in 𝓝 w, (f z.1).1 < z.2 := hc.fst.eventually_lt continuousAt_snd hy₁
    have hr : ∀ᶠ z : Plane in 𝓝 w, z.2 < (f z.1).2 := continuousAt_snd.eventually_lt hc.snd hy₂
    filter_upwards [hp,hl,hr] with z h hl' hr'
    exact h.2 z.2 ⟨hl',hr'⟩
  rw [he] at hmem
  exact hmem

def ground (S : Set (A × Plane)) := {z ∈ S | (z.1,z.2.1) ∉ towers S}

theorem ground_definable (hS : Definable L S) : Definable L (ground S) := by
  let p := DefMap.var (T := L) (X := A × Plane)
  exact hS.inter ((p.fst.pair p.snd.fst).test (towers_definable hS)).compl

theorem ground_finite (ht : Tests L) (hS : Definable L S) (p : A × ℝ) :
    (sliceAt (heights (ground S)) p).Finite := by
  apply (finite_rim ht (heights_definable hS) p).subset
  exact fun z hz => ⟨hz.1,fun h => hz.2 ⟨z,h⟩⟩

end Speissegger.COne
