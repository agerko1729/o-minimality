module

public import PeriodSaitoDifferential.Theorem
public import PeriodKashiwaraWeights.Theorem

@[expose] public section

/-!
# The canonical and variation arrows on the original disc
-/

noncomputable section

namespace SharpPeriods.SaitoVanishing

open Set Function Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal
open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryCyclic (meet)
set_option autoImplicit false

open KashiwaraGlue (Flag Bounded Relative Data glue Support)
open SaitoDifferential (Localizes Extends Between moduleStep)
variable {r : ℕ} {A : Sq K r} (h : Specializable A)
  (W : Flag K (Row K r)) (M : Flag ℂ (Gr A (0+1)))
local notation "d" => backward h 0
local notation "q" => forward h 0
local notation "B" => N h (0+1)


theorem nearby_log : (q).comp d=B := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,t_d,Rat.cast_zero,zero_smul,add_zero]

theorem vanishing_log : (d).comp q=N h 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,d_t,Rat.cast_zero,zero_smul,add_zero]

def nearby (k : ℤ) := induced A (0+1) (W k)
def monodromy (k : ℤ) := (M (k-2)).comap q
def weights := glue d q (nearby (A:=A) W) (monodromy h M)
def direct (k : ℤ) := moduleStep h (W (k-1)) (weights h W M k)
def intermediate (k : ℤ) := direct h W M k⊓middle A

structure Input : Prop where
  bounded : Bounded W
  flat : ∀ i,MapsTo (operator A) (W i) (W i)
  relative : Relative B (nearby W) M

namespace Input
variable {h W M} (p : Input h W M)
include p

theorem data : Data d q (nearby W) M (monodromy h M) := by
  obtain ⟨t,⟨a,b⟩,⟨c,e⟩⟩ := p.relative.relative.shift 2
  refine ⟨by rw [nearby_log];exact p.relative,⟨fun _ _ u => Submodule.comap_mono (t u),?_,?_⟩,?_,fun _ _ u => u⟩
  · refine ⟨a,?_⟩
    change ((KashiwaraGlue.shift M 2) a).comap q=⊥
    rw [b,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr (t_iso h 0).1]
  · refine ⟨c,?_⟩
    change ((KashiwaraGlue.shift M 2) c).comap q=⊤
    simp [e]
  intro j x hx
  change ((q).comp d) x∈M (j-2)
  rw [nearby_log]
  exact p.relative.move j hx

theorem between (k : ℤ) : Between h (W (k-1)) (weights h W M k) := by
  refine ⟨le_sup_left,?_⟩
  have z := BoundaryFiltered.coordinate h 0 (W (k-1))
  intro x hx
  have j : q x∈nearby W (k-1) := p.data.support.var k hx
  unfold nearby at j
  rw [← z] at j
  obtain ⟨v,hv,e⟩ := j
  exact ((t_iso h 0).1 e) ▸ hv

end Input

theorem map_weights (k : ℤ) : (weights h W M k).map q=KashiwaraGlue.openStar B (nearby W) M k := by
  rw [weights,glue,Submodule.map_sup,← Submodule.map_comp,nearby_log]
  change _ ⊔ ((M (k-2)).comap q⊓(nearby W (k-1)).comap q).map q=_
  rw [← Submodule.comap_inf,Submodule.map_comap_eq_of_surjective (t_iso h 0).2]
  rfl


end SharpPeriods.SaitoVanishing
