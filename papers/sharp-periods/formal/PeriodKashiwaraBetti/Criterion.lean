module

public import PeriodKashiwaraBetti.Reality

@[expose] public section

/-!
# A criterion for the unique mixed Hodge limit on the rational stalk
-/

noncomputable section

namespace SharpPeriods.KashiwaraBetti

open Function Set AlgebraicGeometry GeometricPeriods Deligne DeligneGeometry
open RelativeBetti.Monodromy (scalar)
open AdmissibleBetti (NC MC Q Weights Filtration C2)
open MixedComparison (V)
open scoped Schemes Classical
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
  {s : Schemes.Point S} {γ : Path s s} {W : AdmissibleBetti.Filtration P l} {c : Fin l → ℤ}


variable (w : Weights W c) (h : AdmissibleBetti.Result γ W c) (F : ℤ → Submodule ℂ (V P s))
  (t : Antitone F) (e : (∃ i,F i=⊤) ∧ (∃ i,F i=⊥)) (u : KashiwaraLimit.Shift (NC P γ) F 1)

open RelativeMonodromy (Relative)

def Graded (γ : Path s s) (W : AdmissibleBetti.Filtration P l) (c : Fin l → ℤ) :=
  KashiwaraLimit.Graded ((bar P s).flags F t) (W s) (MC γ W c)

/-- The limit has the relative weights. Each original weight step is a
sub-mixed Hodge structure for the induced filtrations. -/
def Limit (γ : Path s s) (W : AdmissibleBetti.Filtration P l) (c : Fin l → ℤ)
    (Z : Mixed (P.lattice.carrier s)) :=
  Z.F=F ∧ Relative (NC P γ) (W s) c Z.W ∧ ∀ j k,Opposed Z.flags (KashiwaraLimit.restrict Z.W (W s j)) k

include w h u
theorem reduce (a : C2 γ W c) :
    Graded F t γ W c ↔ KashiwaraLimit.Result ((bar P s).flags F t) (W s) (MC γ W c) := by
  have m := (h.solution _).mpr ⟨a,rfl⟩
  exact KashiwaraLimit.criterion ⟨w.first _,w.last _,w.increases _,w.centers,m.stable⟩ m (horizontal F t u)

include e
theorem exists_iff : (∃ Z,Limit F γ W c Z) ↔ C2 γ W c ∧ Graded F t γ W c := by
  constructor
  · rintro ⟨Z,v,q,r⟩
    obtain ⟨a,b⟩ := (h.solution _).mp q
    refine ⟨a,?_⟩
    unfold Graded
    rw [← b]
    subst F
    exact (KashiwaraLimit.layers ⟨w.first _,w.last _,w.increases _,w.centers,q.stable⟩ q (horizontal Z.F _ u)).mpr r
  rintro ⟨a,b⟩
  have m := (h.solution _).mpr ⟨a,rfl⟩
  have g := (reduce w h F t u a).mp b
  let Z : Mixed (P.lattice.carrier s) :=
    ⟨P.lattice.full s,MC γ W c,F,m.monotone,t,⟨m.first,m.last⟩,e,rational_limit h,g.1⟩
  exact ⟨Z,rfl,m,g.2.1⟩

omit w u e in
theorem unique {Y Z : Mixed (P.lattice.carrier s)} (b : Limit F γ W c Y) (a : Limit F γ W c Z) : Y=Z := by
  have t := ((h.solution _).mp b.2.1).2.trans ((h.solution _).mp a.2.1).2.symm
  exact Mixed.independent (fun _ => t.le _) (fun _ => (b.1.trans a.1.symm).le _)

theorem criterion : (∃! Z,Limit F γ W c Z) ↔ C2 γ W c ∧ Graded F t γ W c := by
  rw [← exists_iff w h F t e u]
  exact ⟨ExistsUnique.exists,fun ⟨Y,y⟩ => ⟨Y,y,fun _ z => unique h F z y⟩⟩


end SharpPeriods.KashiwaraBetti
