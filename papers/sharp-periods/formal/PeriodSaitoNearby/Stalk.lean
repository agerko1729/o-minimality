module

public import PeriodSaitoNearby.Scalar
public import PeriodKashiwaraBetti.Theorem

@[expose] public section

/-!
# The three extensions on the rational cohomology stalk after unipotent reduction
-/

noncomputable section

namespace SharpPeriods.SaitoNearby

open Function Set AlgebraicGeometry GeometricPeriods Deligne DeligneGeometry
open RelativeBetti.Monodromy (scalar)
open AdmissibleBetti (NC MC Q Weights Filtration C2)
open MixedComparison (V)
open scoped Schemes Classical
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
  {s : Schemes.Point S} {γ : Path s s} {W : AdmissibleBetti.Filtration P l} {c : Fin l → ℤ}
open KashiwaraWeights (steps Chain Nearby Extensions)
open AdmissibleBetti (NQ MQ rational)
open MixedSubobjects (ofMixed)


structure Stalk (γ : Path s s) (W : Filtration P l) (c : Fin l → ℤ) (Z : Mixed (P.lattice.carrier s)) : Prop where
  nearby : Nearby Z (steps (W s) c) (NC P γ)
  comparison : Z.W=MC γ W c
  complex : Extensions Z (steps (W s) c) (NC P γ)
  rational : KashiwaraGlue.Open (NQ P γ) (steps (AdmissibleBetti.rational W s) c) (MQ γ W c)
  agrees : Agreement (NQ P γ) (NC P γ) (steps (AdmissibleBetti.rational W s) c) (MQ γ W c)
    (steps (W s) c) Z.W (scalar P s).toAddMonoidHom

theorem stalk (a : Weights W c) (b : StrictMono c) (t : RelativeBetti.Monodromy.Conclusion P γ)
    {F : ℤ → Submodule ℂ (V P s)} (m : KashiwaraLimit.Shift (NC P γ) F 1) {Z : Mixed (P.lattice.carrier s)}
    (r : KashiwaraBetti.Limit F γ W c Z) : Stalk γ W c Z := by
  let w : Chain (W s) c := ⟨a.first s,a.last s,a.increases s,b⟩
  have j := a.stalk γ
  let u : Chain (rational W s) c := ⟨j.first,j.last,fun _ _ v _ hx => a.increases _ v hx,b⟩
  have result := AdmissibleBetti.result a t
  obtain ⟨z,e⟩ := (result.solution _).mp r.2.1
  have q := (result.rational _).mpr ⟨z,rfl⟩
  have n : Nearby Z (steps (W s) c) (NC P γ) := by
    refine ⟨w.forward r.2.1,?_,fun k => ?_⟩
    · simpa using KashiwaraBetti.morphism F m r 1
    obtain ⟨i,o⟩ := w.at_step k
    rw [o]
    exact r.2.2 i
  obtain ⟨_,g,h,d⟩ := AdmissibleBetti.bases P s
  have x := AdmissibleScalars.expansion g h (scalar P s) d (AdmissibleBetti.compare P γ)
    (a.scalar_space (s:=s))
  exact ⟨n,e,n.extensions,KashiwaraGlue.verified.extensions (u.forward q),agrees u w q r.2.1 x n.strict⟩


end SharpPeriods.SaitoNearby
