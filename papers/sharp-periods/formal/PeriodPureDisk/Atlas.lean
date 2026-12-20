module

public import PeriodPureDisk.Primitives
public import PeriodPurePotential

@[expose] public section

/-! # Conformal disks and the holomorphic period classes -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureDisk
open Filter Function Cycles.Chains Cycles.Transport PureCup PureSurface
variable {X : TopCat.{0}} {n : ℕ}

structure Atlas (X : TopCat.{0}) where
  chart : X → Chart X
  center : ∀x, x∈(chart x).target
  compatible : Conformal chart

def Has (D : Atlas X) (f : Raw X 1) := ∀x,∃a:X→ℂ,AnalyticAt ℂ (a ∘ D.chart x) ((D.chart x).symm x) ∧
  ∃ U∈𝓝 x,Pulls f a U

def Holomorphic (D : Atlas X) (u : V X 1) := ∃f,Reads f u ∧ Has D f

theorem paths (c : Chart X) {x:X} (h:x∈c.target) : PurePotential.BasisAt x := by
  have : LocallyPathConnectedSpace c.source := c.open_source.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let z : c.source := ⟨c.symm x,c.map_target h⟩
  have p := (PurePotential.basis z).map c.isOpenEmbedding_restrict.continuous c.isOpenEmbedding_restrict.isOpenMap
  change PurePotential.BasisAt (c (c.symm x)) at p
  rwa [c.right_inv h] at p

def disk (c:Chart X) (a:ℂ) (r:ℝ) : Chart X := c.restrOpen (Metric.ball a r) Metric.isOpen_ball

theorem disk_source (c:Chart X) (a:ℂ) (r:ℝ) : (disk c a r).source=c.source ∩ Metric.ball a r := rfl
theorem disk_target (c:Chart X) (a:ℂ) (r:ℝ) : (disk c a r).target=c.target ∩ c.symm ⁻¹' Metric.ball a r := rfl

theorem shrink (c:Chart X) {x:X} (hx:x∈c.target) {U:Set X} (hu:U∈𝓝 x)
    {S:Set ℂ} (hs:S∈𝓝 (c.symm x)) :
    ∃r>0,let d:=disk c (c.symm x) r
      d.source=Metric.ball (c.symm x) r ∧ d.source⊆S ∧ x∈d.target ∧ d.target⊆U := by
  have v:=c.map_target hx
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.open_source.mem_nhds v)
    (inter_mem hs ((c.continuousAt v).preimage_mem_nhds (show U∈𝓝 (c (c.symm x)) by rwa [c.right_inv hx]))))
  refine ⟨r,hr,subset_antisymm inter_subset_right (fun z hz => ⟨(ht hz).1,hz⟩),
    fun z hz => (ht hz.2).2.1,⟨hx,Metric.mem_ball_self hr⟩,fun y hy => ?_⟩
  exact (c.right_inv hy.1) ▸ (ht hy.2).2.2

theorem branches {c:X→Chart X} {f:Raw X 1} (a:X→X→ℂ)
    (h:∀i,Pulls f (a i) (c i).target) (p:∀i z,z∈(c i).source → AnalyticAt ℂ (a i ∘ c i) z) :
    ∃ b:PurePositive.Branches c,∀i,Pulls f (b.f i) (c i).target := by
  refine ⟨⟨a,p,?_⟩,h⟩
  intro i j x hi hj
  filter_upwards [reaches (inter_mem ((c i).open_target.mem_nhds hi) ((c j).open_target.mem_nhds hj))
    (paths (c i) hi)] with y hy
  obtain ⟨σ,hσ,t,u⟩ := hy
  have e:delta (a i) σ=delta (a j) σ:=(h i σ fun x=>(hσ x).1).symm.trans (h j σ fun x=>(hσ x).2)
  simpa only [delta,t,u] using e

def Round (c:Chart X) := ∃z r,c.source=Metric.ball z r

theorem refine_pair {D:Atlas X} {f g:Raw X 1} (hf:Has D f) (hg:Has D g) :
    ∃ E:Atlas X,(∀i,Round (E.chart i)) ∧ ∃ a b:PurePositive.Branches E.chart,
      (∀i,Pulls f (a.f i) (E.chart i).target) ∧ (∀i,Pulls g (b.f i) (E.chart i).target) := by
  choose a ha U hu ua using hf
  choose b hb V hv vb using hg
  choose r _ sr ar xr ur using fun x => shrink (D.chart x) (D.center x) (inter_mem (hu x) (hv x))
    ((ha x).eventually_analyticAt.and (hb x).eventually_analyticAt)
  let E:Atlas X := ⟨fun i=>disk (D.chart i) ((D.chart i).symm i) (r i),xr,
    fun i j z h=>D.compatible i j z ⟨h.1.1,h.2.1⟩⟩
  obtain ⟨p,hp⟩ := branches (c:=E.chart) (f:=f) a
    (fun i σ h=>ua i σ fun t=>(ur i (h t)).1) (fun i z h=>(ar i h).1)
  obtain ⟨q,hq⟩ := branches (c:=E.chart) (f:=g) b
    (fun i σ h=>vb i σ fun t=>(ur i (h t)).2) (fun i z h=>(ar i h).2)
  exact ⟨E,fun i=>⟨_,_,sr i⟩,p,q,hp,hq⟩

end SharpPeriods.PureDisk
