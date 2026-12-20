module

public import PeriodPureDisk.Isotropy

@[expose] public section

/-! # The two cup relations on compact complex curves -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureDisk
open Filter Function Cycles.Chains Cycles.Transport PureCup PureSurface
variable {X : TopCat.{0}} {n : ℕ}

def periods (D:Atlas X) : Submodule ℂ (V X 1) where
  carrier := {u|Holomorphic D u}
  zero_mem' := ⟨0,PureCup.zero,fun _ => ⟨fun _=>0,analyticAt_const,univ,univ_mem,
    fun _ _=>by simp [delta]⟩⟩
  add_mem' := by
    rintro x y ⟨f,hf,af⟩ ⟨g,hg,ag⟩
    refine ⟨_,hf.add hg,fun z=>?_⟩
    obtain ⟨a,ha,U,hu,t⟩ := af z
    obtain ⟨b,hb,W,hw,p⟩ := ag z
    refine ⟨a+b,ha.add hb,_,inter_mem hu hw,fun σ h=>?_⟩
    rw [Pi.add_apply,t σ (fun j=>(h j).1),p σ (fun j=>(h j).2)]
    simp only [delta,Pi.add_apply]
    ring
  smul_mem' := by
    rintro t x ⟨f,hf,af⟩
    refine ⟨_,hf.smul t,fun z=>?_⟩
    obtain ⟨a,ha,U,hu,p⟩ := af z
    refine ⟨t • a,analyticAt_const.mul ha,U,hu,fun σ h=>?_⟩
    rw [Pi.smul_apply,p σ h];simp only [delta,Pi.smul_apply,smul_eq_mul,mul_sub]

theorem separated [CompactSpace X] [T2Space X] (D : Atlas X) :
    Disjoint (periods D) ((periods D).comap (conjugation X 1)) :=
  Submodule.disjoint_def.mpr fun _ hx hy=>nonvanishing hx (isotropic hy hx)

structure Claims : Prop where
  isotropic : ∀ (X : TopCat.{0}) [CompactSpace X] (D : Atlas X) (x y : V X 1),
    x ∈ periods D → y ∈ periods D → cup X x y = 0
  nonvanishing : ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X] (D : Atlas X) (x : V X 1),
    x ∈ periods D → cup X (conjugation X 1 x) x = 0 → x = 0
  separated : ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X] (D : Atlas X),
    Disjoint (periods D) ((periods D).comap (conjugation X 1))

theorem verified : Claims where
  isotropic _ _ _ _ _ := isotropic
  nonvanishing _ _ _ _ _ := nonvanishing
  separated _ _ _ := separated

end SharpPeriods.PureDisk
