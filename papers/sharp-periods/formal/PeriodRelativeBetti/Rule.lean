module

public import PeriodRelativeBetti.Family
public import PeriodBetti.Path

@[expose] public section

/-!
# The intrinsic sheaf of flat relative Betti cohomology classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport

/-- The local path property used to identify sections by their
values. Only the base needs this property. -/
def Joins (S : Type) [TopologicalSpace S] :=
  ∀ (x : S) (U : Set S), U ∈ 𝓝 x → ∀ᶠ y in 𝓝 x, JoinedIn U x y

theorem joins (S : Type) [TopologicalSpace S] [LocallyPathConnectedSpace S] : Joins S := by
  intro x U h
  obtain ⟨A,hA,ho,hx⟩ := mem_nhds_iff.mp h
  exact Filter.mem_of_superset ((ho.pathComponentIn x).mem_nhds (JoinedIn.refl hx))
    fun _ hy => (show JoinedIn A x _ from hy).mono hA

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)

/-- A section is flat on a set when it pairs equally with any
two classes identified in the pullback of a path in that set. -/
def Flat (U : Set S) (s : ∀ x, F.V k x) : Prop :=
  ∀ {x y} (γ : Path x y), (∀ i, γ i ∈ U) →
    ∀ a b, F.Travels k γ a b → s x a = s y b

def germs : Hodge.Germs (F.V k) := fun x =>
  { carrier := {s | ∃ U ∈ 𝓝 x, F.Flat k U s}
    zero_mem' := ⟨univ,univ_mem,fun _ _ _ _ _ => rfl⟩
    add_mem' := by
      rintro s t ⟨A,hA,ha⟩ ⟨B,hB,hb⟩
      refine ⟨_,inter_mem hA hB,fun γ hγ a b he => ?_⟩
      exact congrArg₂ (· + ·) (ha γ (fun i => (hγ i).1) a b he) (hb γ (fun i => (hγ i).2) a b he)
    smul_mem' := by
      rintro c s ⟨A,hA,ha⟩
      exact ⟨A,hA,fun γ hγ a b he => congrArg (c * ·) (ha γ hγ a b he)⟩ }

def rule : HodgeSheaf.Rule (X := TopCat.of S) (F.V k) where
  atPoint := F.germs k
  congr := by
    rintro x s t ⟨A,hA,ha⟩ h
    refine ⟨_,inter_mem hA h,fun {y z} γ hγ a b he => ?_⟩
    have hy : s y = t y := by simpa using (hγ 0).2
    have hz : s z = t z := by simpa using (hγ 1).2
    rw [← hy,← hz]
    exact ha γ (fun i => (hγ i).1) a b he

theorem near {x : S} {s : ∀ x, F.V k x} (hs : s ∈ F.germs k x) : ∀ᶠ y in 𝓝 x, s ∈ F.germs k y := by
  obtain ⟨U,hU,h⟩ := hs
  exact (eventually_eventually_nhds.mpr hU).mono fun _ hy => ⟨U,hy,h⟩

variable {U : Set S} (P : Product F.bundle U) {x : S} (hx : x ∈ U)

theorem spread_flat (v : Cohomology P.model k) : F.Flat k U (F.spread k P v) := by
  intro y z γ hγ a b h
  have hy : y ∈ U := by simpa using hγ 0
  have hz : z ∈ U := by simpa using hγ 1
  rw [F.spread_at k P hy,F.spread_at k P hz]
  change v ((forward k (F.chart P hy)).symm a) = v ((forward k (F.chart P hz)).symm b)
  rw [F.proj,F.proj,P.coordinates γ hγ hy hz h]

theorem spread_germ (hU : U ∈ 𝓝 x) (v : Cohomology P.model k) : F.spread k P v ∈ F.germs k x :=
  ⟨U,hU,F.spread_flat k P v⟩

theorem flat_iff (hS : Joins S) (hU : U ∈ 𝓝 x) (hP : P.Joint) (s : ∀ x, F.V k x) :
    s ∈ F.germs k x ↔ ∀ᶠ y in 𝓝 x, s y = F.spread k P (backward k (F.chart P hx) (s x)) y := by
  constructor
  · rintro ⟨W,hW,hw⟩
    filter_upwards [hS x _ (inter_mem hU hW),hU] with y hy hy'
    obtain ⟨γ,hγ⟩ := hy
    rw [F.spread_at k P hy']
    apply LinearMap.ext
    intro b
    let a := (F.transport k P hx hy').symm b
    have h : F.Travels k γ a b := (F.travels_iff k P hP γ (fun i => (hγ i).1) hx hy' a b).mpr
      ((F.transport k P hx hy').apply_symm_apply b)
    exact (hw γ (fun i => (hγ i).2) a b h).symm
  · intro he
    exact (F.rule k).congr (F.spread_germ k P hU _) (he.mono fun _ h => h.symm)

end Family

end SharpPeriods.RelativeBetti
