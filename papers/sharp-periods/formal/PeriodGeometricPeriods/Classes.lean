module

public import PeriodGeometricPeriods.Travel
public import PeriodAlgebraicBundle.Loci

@[expose] public section

/-!
# Algebraic sections evaluated on genuine relative cycles
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricPeriods

open AlgebraicBundle
open scoped Schemes

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
open SharpLN.LN
variable {k v : ℕ}

abbrev Reading (k v : ℕ) := RealSpace k → (x : Schemes.Point S) → P.cycles x → Hodge.Vec v

namespace Image
variable {P} (D : Image P)

def sections {O : S.left.Opens} (s : Fin v → Γ(D.M,O)) : Reading P k v :=
  fun _ x b i => D.period (s i) x b

def reading (a : Reading P k v) : Locus.Reading D.M k v :=
  fun t x w => a t x ((D.dual x).symm w)

theorem read (a : Reading P k v) (t x b) : D.reading a t x (D.dual x b) = a t x b := by
  rw [reading,LinearEquiv.symm_apply_apply]

theorem read_sections {O : S.left.Opens} (s : Fin v → Γ(D.M,O)) :
    D.reading (D.sections (k := k) s) = Locus.sections s := by
  funext t x w i
  change D.period _ x _ = w.eval (s i)
  rw [← D.eval,LinearEquiv.apply_symm_apply]

/-- A finite cover of the incidence by semialgebraic tests, with
an algebraic representative of each section on each chart. -/
def Algebraic (U : Locus.Domain S k) (a : Reading P k v) : Prop :=
  ∃ J : Finset (Test S k), U = ⋃ T ∈ J, Locus.incidence T ∧
    ∀ T ∈ J, ∃ s : Fin v → Γ(D.M,T.O), ∀ t x, T.allowed t x → a t x = D.sections s t x

theorem algebraic_iff (U : Locus.Domain S k) (a : Reading P k v) :
    D.Algebraic U a ↔ Locus.Charted U (D.reading a) := by
  constructor
  · rintro ⟨J,hJ,h⟩
    refine ⟨J,hJ.subset,fun T hT => ⟨hJ.symm ▸ subset_iUnion₂_of_subset T hT Subset.rfl,?_⟩⟩
    obtain ⟨s,he⟩ := h T hT
    refine ⟨s,fun t x hx => ?_⟩
    change D.reading a t x = Locus.sections s t x
    rw [← D.read_sections]
    unfold reading
    rw [he t x hx]
  · rintro ⟨J,hJ,h⟩
    refine ⟨J,hJ.antisymm (iUnion₂_subset fun T hT => (h T hT).1),fun T hT => ?_⟩
    obtain ⟨s,he⟩ := (h T hT).2
    refine ⟨s,fun t x hx => funext fun c => ?_⟩
    rw [← D.read a t x c,he t x hx,← D.read (D.sections s),D.read_sections]
    rfl

theorem global {U : Locus.Domain S k} (hU : Locus.Semialgebraic U) (s : Fin v → Γ(D.M,⊤)) :
    D.Algebraic U (D.sections s) := by
  rw [algebraic_iff,read_sections]
  exact Locus.Semialgebraic.sections U hU s

end Image

end SharpPeriods.GeometricPeriods
