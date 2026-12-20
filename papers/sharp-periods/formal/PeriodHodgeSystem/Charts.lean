module

public import PeriodHodgeSystem.Holomorphic
public import PeriodHodgeSystem.Variation

@[expose] public section

/-!
# Constructing the variation from local Hodge and Betti data
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

variable {X : Type*} [TopologicalSpace X] {V : X → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] {l r : ℕ} {M : Mat r}

/-- It is enough to use a single adapted flat basis, chosen locally
and independently for each weight quotient and curve. -/
def Charts (A : Germs V) (L : ∀ x, Filtered (V x) l)
    (test : (ℂ → X) → ℂ → Prop) (n : Fin l → ℕ) : Prop :=
  ∀ p z, test p z → ∀ i, ∃ (d : ℕ) (B : Vec d →ₗ[ℂ] (∀ x, V x)),
    (∀ v, B v ∈ A (p z)) ∧ (L (p z)).BasisMod i ((LinearMap.proj (p z)).comp B) ∧
    ∀ j ≤ n i, HolomorphicStep (fun k w v => B v (p w) ∈ (L _).step i k) j z

variable {A : Germs V} {L : ∀ x, Filtered (V x) l} {test : (ℂ → X) → ℂ → Prop} {n : Fin l → ℕ}

theorem Charts.all (h : Charts A L test n) (hw : ∀ i, Parallel A (fun x v => v ∈ (L x).W i))
    {p : ℂ → X} {z : ℂ} (ht : test p z) (hp : ContinuousAt p z)
    {i : Fin l} {d} (B : Vec d →ₗ[ℂ] (∀ x, V x))
    (hb : ∀ v, B v ∈ A (p z)) (ha : (L (p z)).BasisMod i ((LinearMap.proj (p z)).comp B)) (j) (hj : j ≤ n i) :
    HolomorphicStep (fun k w v => B v (p w) ∈ (L _).step i k) j z := by
  obtain ⟨k, C, hc, hc', hs⟩ := h p z ht i
  have e := hc'.dim ha
  subst k
  obtain ⟨T, hu, he⟩ := hc'.transition ha
  have k := flat_transition (hw i.castSucc) hb hc he
  apply ((hs j hj).change hu).congr
  filter_upwards [hp.eventually k] with w h' a v
  exact ((L _).mem_iff i (h' v) a).symm

/-- No logarithmic extension or monodromy hypothesis occurs in
these local tests on the complex base. -/
structure MixedSystem (A : Germs V) (test : (ℂ → X) → ℂ → Prop) (l : ℕ) where
  depth : Fin l → ℕ
  fibre : ∀ x, Filtered (V x) l
  weight : ∀ i, Parallel A (fun x v => v ∈ (fibre x).W i)
  form : ∀ i x, ∀ a ∈ A x, ∀ b ∈ A x, a x ∈ (fibre x).W i.succ → b x ∈ (fibre x).W i.succ →
    ∀ᶠ y in 𝓝 x, (fibre y).form i (a y) (b y) = (fibre x).form i (a x) (b x)
  point : ∀ x i, ∃ (d : ℕ) (s : Vec d →ₗ[ℂ] V x),
    (fibre x).BasisMod i s ∧ Nonempty ((fibre x).Presentation i (depth i) s)
  localCharts : Charts A fibre test depth

def MixedSystem.variation (F : MixedSystem A test l) (hc : ∀ p z, test p z → ContinuousAt p z) :
    Variation A test l where
  depth := F.depth
  fibre := F.fibre
  polar x := Filtered.polarizable_of_exists (F.point x)
  weight := F.weight
  form := F.form
  griffiths p z hp _ _ B hb ha := F.localCharts.all F.weight hp (hc p z hp) B hb ha

end SharpPeriods.Hodge
