module

public import PeriodPureLogarithm

@[expose] public section

/-! # Recovery of all edge integrals from absolute periods -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureUniqueness
open PureDisk
open Filter Function Cycles.Chains Cycles.Transport PureCup PureSurface
variable {X : TopCat.{0}} {n : ℕ}

theorem compact [CompactSpace X] [T2Space X] {D:Atlas X} {f:Raw X 1} (hf:Reads f 0) (af:Has D f):f=0:=by
  have e:cup X (conjugation X 1 0) 0=0:=map_zero _
  obtain ⟨u,hu⟩ := (criterion (hf.post conj) hf).mp e
  obtain ⟨C,hC,a,_,ha,_⟩ := refine_pair af af
  have local' (i:X) : ∃p:X→ℂ,Pulls (u-base (star ∘ a.f i) f) p (C.chart i).target := by
    obtain ⟨z,r,er⟩ := hC i
    refine primitive (by rw [er];exact convex_ball _ _) ((C.chart i).map_target (C.center i)) ?_
    intro σ hσ
    rw [difference,hu,base_formula (conjugate (ha i)) hf.closed hσ,sub_self]
  choose p hp using local'
  let q := fun i => Complex.im ∘ p i
  have hq:PurePositive.Compatible a q := by
    intro i j z hi hj
    filter_upwards [reaches (inter_mem ((C.chart i).open_target.mem_nhds hi)
      ((C.chart j).open_target.mem_nhds hj)) (paths (C.chart i) hi)] with y hy
    obtain ⟨σ,hσ,t,v⟩ := hy
    have k := (area_edge (ha i) (hp i) σ (fun z=>(hσ z).1)).symm.trans
      (area_edge (ha j) (hp j) σ (fun z=>(hσ z).2))
    rwa [t,v] at k
  have t:=PurePositive.constant a C.compatible (fun z=>⟨z,C.center z⟩) q hq
  refine PureGerms.coincide hf.closed PureCup.zero.closed fun z => ⟨_,(C.chart z).open_target.mem_nhds (C.center z),fun σ hσ=>?_⟩
  rw [ha z σ hσ,delta,along σ (fun j=>t z _ (hσ j)),sub_self]
  rfl

end SharpPeriods.PureUniqueness

end

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureUniqueness
open PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable (S:PureMarks.System A M) {u:PureMarks.H M}


include S in
theorem zero [CompactSpace X][T2Space X](h:ReadsIn M f 0)(t:Log A M f):raw (W M) f=0:=by
  have k (x:X):Local A M f x 0:=by
    obtain ⟨c,m,n⟩:=t x
    by_cases s:x∈M
    · have d:=detect S h ⟨x,s⟩ n
      rw [map_zero,Pi.zero_apply] at d
      rwa [(mul_eq_zero.mp d.symm).resolve_right Disk.unitPeriod_ne_zero] at n
    rwa [m s] at n
  choose a p q using k
  simp only [zero_smul,add_zero] at q
  have b (x:X)(t:x∈W M):Near f x (a x):=(q x).self_of_nhds t
  have t:Coherent a:=by
    intro x
    filter_upwards [q x,(opens (M.erase x)).mem_nhds (by simp [W])] with y v w
    by_cases d:y=x
    · subst y
      exact .of_forall fun _=>by rw [sub_self,sub_self]
    have l:y∈W M:=fun e=>w (Finset.mem_erase.mpr ⟨d,e⟩)
    exact (v l).same (b y l) (paths (A.chart y) (A.center y))
  obtain ⟨g,⟨d,l⟩,_⟩:=glue t
  have e:raw (W M) g=raw (W M) f:=coincide (PureLocal.closed_pull (i (W M)) d) h.closed
    fun x=>((l x).map (i (W M))).agree ((b x x.prop).map (i (W M)))
  obtain ⟨w,hg⟩:=exists_class d
  have j:res M w=0:=PureCup.unique (PureGerms.read (i _) hg)
    (show Reads (raw (W M) g) 0 from e.symm ▸ h)
  rw [S.injection (j.trans (map_zero _).symm)] at hg
  rw [←e,compact hg (fun x=>⟨a x,p x,l x⟩)]
  rfl

theorem add (h:Log A M f)(l:Log A M g):Log A M (f+g):=by
  intro x
  obtain ⟨v,s,t⟩:=h x
  obtain ⟨w,s',t'⟩:=l x
  exact ⟨_,fun r=>by rw [s r,s' r,add_zero],t.add t'⟩

theorem scale (h:Log A M f)(c:ℂ):Log A M (c • f):=by
  intro x
  obtain ⟨v,s,t⟩:=h x
  exact ⟨_,fun r=>by rw [s r,mul_zero],t.smul c⟩

theorem uniqueness [CompactSpace X][T2Space X](h:ReadsIn M f u)(k:ReadsIn M g u)
    (p:Log A M f)(q:Log A M g):raw (W M) f=raw (W M) g:=by
  have r:ReadsIn M (f+(-1:ℂ) • g) (u+(-1:ℂ) • u):=h.add (k.smul (-1))
  rw [neg_one_smul ℂ u,add_neg_cancel] at r
  have t:=zero (select A M).some r (add p (scale q (-1)))
  change raw (W M) f+(-1:ℂ) • raw (W M) g=0 at t
  simpa only [neg_one_smul,←sub_eq_add_neg,sub_eq_zero] using t

end SharpPeriods.PureUniqueness
