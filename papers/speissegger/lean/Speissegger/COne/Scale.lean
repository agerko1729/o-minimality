module

public import Speissegger.COne.Change
public import Speissegger.COne.Square
public import Speissegger.Recovery.Universal

@[expose] public section

/-!
# Joint monotone passages on unbounded phase and parameter sets

Adapted from DulacOmin.FamiliesScale (0BSD). The extra
parameters in the allowed region need only be definable
in the common expansion.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {V : A × Plane → Plane} {H : Set (A × Plane)}
local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Ly" => ContinuousLinearMap.snd ℝ ℝ ℝ

theorem scaled_monoX (ht : Tests T) (h : WrittenPartition T (scaleField V))
    (hr : ∀ a, Regular (fun z => V (a,z)))
    (hv : DefMap T univ V) (hk : Definable T H) : Definable T (Cone.mono V H Lx) := by
  let k := DefMap.var (T := T) (X := (A × ℝ × ℝ) × Plane)
  let p := k.fst.fst.pair (k.fst.snd.fst.smul k.snd)
  have hV : DefMap T univ (scaleField V) := k.fst.snd.snd.smul (p.map hv)
  have hK : Definable T (scaleDomain H) := (p.test hk).inter (k.snd.test unitSquare_definable)
  have hd := written_square ht hV (regular_scale hr) h hK (fun _ hx => hx.2)
  let q := DefMap.var (T := T) (X := (A × Ends) × ℝ × ℝ)
  have hprod := ((q.snd.fst.smul q.snd.snd).sub (DefMap.const (1 : ℝ))).test .origin
  have hm := ((q.fst.fst.pair q.snd).pair
    ((q.snd.snd.smul q.fst.snd.fst).pair (q.snd.snd.smul q.fst.snd.snd))).test hd
  have he : Cone.mono V H Lx = {w : A × Ends | ∃ p : ℝ × ℝ, p.1 * p.2 - 1 = 0 ∧
      ((w.1, p), p.2 • w.2.1, p.2 • w.2.2) ∈ Cone.mono (scaleField V) (scaleDomain H) Lx} := by
    ext ⟨a, x, y⟩
    simpa only [mem_ofPred_eq, sub_eq_zero] using (mono_scale_iff (V := V) (H := H) a x y)
  rw [he]
  exact (hprod.inter hm).ex

theorem scaled_monoY (ht : Tests T) (h : WrittenPartition T (scaleField (swapField V)))
    (hr : ∀ a, Regular (fun z => V (a,z)))
    (hv : DefMap T univ V) (hk : Definable T H) : Definable T (Cone.mono V H Ly) := by
  let L := (Ly).prod Lx
  let k := DefMap.var (T := T) (X := A × Plane)
  let p := k.fst.pair (k.snd.apply L)
  have hV : DefMap T univ (swapField V) := (p.map hv).apply L
  have hK : Definable T (swapDomain H) := p.test hk
  have hd := scaled_monoX ht h (regular_swap hr) hV hK
  let q := DefMap.var (T := T) (X := A × Ends)
  have he : Cone.mono V H Ly = {w : A × Ends |
      (w.1, w.2.1.swap, w.2.2.swap) ∈ Cone.mono (swapField V) (swapDomain H) Lx} :=
    Set.ext fun w => mono_swap_iff w.1 w.2.1 w.2.2
  rw [he]
  exact (q.fst.pair ((q.snd.fst.apply L).pair (q.snd.snd.apply L))).test hd

theorem scaled_monotone (ht : Tests T) (h : WrittenPartition T (scaleField V))
    (h' : WrittenPartition T (scaleField (swapField V)))
    (hr : ∀ a, Regular (fun z => V (a,z))) (hv : DefMap T univ V) :
    Recovery.MonotoneFamily T V := by
  intro Q _ _ _ p D hp hD i
  let q := fun w : Q × ℝ × ℝ => (p w.1,w.2)
  let k := DefMap.var (T := T) (X := Q × Plane)
  let F := Recovery.liftField p V
  have hF : DefMap T univ F := ((k.fst.map hp).pair k.snd).map hv
  have ha (a : Q) : Regular (fun z => F (a,z)) := hr (p a)
  cases i
  · exact scaled_monoY ht (V := F) (h'.pull q) ha hF hD
  exact scaled_monoX ht (V := F) (h.pull q) ha hF hD

theorem SubanalyticCoverage.monotone (h : SubanalyticCoverage)
    (hV : Subanalytic.Respects V) (hr : ∀ a, Regular (fun z => V (a,z)))
    (hv : DefMap sourceAtoms univ V) : Recovery.MonotoneFamily sourceAtoms V :=
  scaled_monotone source_tests (h _ (respects_scale hV) (regular_scale hr))
    (h _ (respects_scale (respects_swap hV)) (regular_scale (regular_swap hr))) hr hv

end Speissegger.COne
