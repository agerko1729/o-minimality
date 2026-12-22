module

public import Speissegger.COne.Written
public import Speissegger.COne.Recovery
public import Speissegger.COne.Cover

@[expose] public section

/-!
# Joint monotone passage on a square

The scalar partition and its roles need only be supplied
on fibres admitting horizontal motion. On each active
interior analyticity of the velocity is required.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {A P : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {I : Type} {X : I → Plane → Plane} {L : Set Atom} {V : A × Plane → Plane} {K : Set (A × Plane)}

local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ

theorem partition_square (ht : Tests L) (hv : DefMap L univ V)
    (ha : ∀ a, Regular (fun z => V (a,z)))
    (H : Partition X P) (hw : ∀ i, WrittenEntry (defAtoms L) (H.chart i).entry)
    (pid : I → A) (heq : ∀ a, (fun y => V (pid a,y)) = X a)
    (hk : Definable L K) (hK : K ⊆ {z | z.2 ∈ Metric.ball 0 1})
    (hi : ∀ a z, (a,z) ∈ K → (V (a,z)).1 ≠ 0 → ∃ b, pid b = a) :
    Definable L (Cone.mono V K Lx) := by
  obtain ⟨D,hD⟩ := partition_covers ht hv ha H hw pid heq hK hi
  exact runs_definable D K hv ha hk ht hD

theorem written_square (ht : Tests L) (hv : DefMap L univ V)
    (ha : ∀ a, Regular (fun z => V (a,z))) (hw : WrittenPartition L V)
    (hk : Definable L K) (hK : K ⊆ {z | z.2 ∈ Metric.ball 0 1}) :
    Definable L (Cone.mono V K Lx) := by
  obtain ⟨P,H,hH⟩ := hw
  exact partition_square ht hv ha H hH id (fun _ => rfl) hk hK (fun a _ _ _ => ⟨a,rfl⟩)

end Speissegger.COne
