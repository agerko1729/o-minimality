module

public import PeriodPureDisk.Atlas

@[expose] public section

/-! # Nonvanishing of the cup product with the conjugate -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureDisk
open Filter Function Cycles.Chains Cycles.Transport PureCup PureSurface
variable {X : TopCat.{0}} {n : ℕ}

def base (a:X→ℂ) (g:Raw X 1) : Raw X 1 := fun σ=>a (atV σ 0)*g σ

theorem base_formula {a:X→ℂ} {f g:Raw X 1} {U:Set X} (hf:Pulls f a U)
    (hg:diff g=0) {σ:Simp X 2} (ht:σ∈within U 2) : diff (base a g) σ=prod f g σ := by
  have h := congrFun hg σ
  simp only [three,Pi.zero_apply] at h
  rw [three,PureCup.prod_eq,hf _ (face_in ht 2)]
  simp only [base,delta,vertex]
  change a (atV σ 1)*g (face σ 0) - a (atV σ 0)*g (face σ 1) + a (atV σ 0)*g (face σ 2)
    = (a (atV σ 1) - a (atV σ 0))*g (face σ 0)
  linear_combination a (atV σ 0)*h

theorem difference (f g:Raw X 1) (σ:Simp X 2) : diff (f-g) σ=diff f σ-diff g σ := by
  simp only [three,Pi.sub_apply];ring

theorem conjugate {a:X→ℂ} {f:Raw X 1} {U:Set X} (h:Pulls f a U) :
    Pulls (post conj f) (star ∘ a) U := by
  intro σ hs
  unfold post
  rw [h σ hs]
  exact star_sub _ _

theorem area_edge {a p:X→ℂ} {f u:Raw X 1} {U:Set X}
    (hf:Pulls f a U) (hp:Pulls (u-base (star ∘ a) f) p U) (σ:Simp X 1) (hσ:σ∈within U 1) :
    (u σ).im=PurePositive.normalize a (Complex.im ∘ p) (atV σ 0) (atV σ 1) := by
  have e:=hp σ hσ
  simp only [Pi.sub_apply,base,hf σ hσ,delta,comp_apply] at e
  have t:=congrArg Complex.im e
  simp only [Complex.sub_im,Complex.mul_im,Complex.star_def,Complex.conj_im,Complex.conj_re,
    Complex.sub_re,PurePositive.normalize,PurePositive.cross,comp_apply] at *
  linear_combination t

theorem nonvanishing [CompactSpace X] [T2Space X] {D:Atlas X} {x:V X 1} (h:Holomorphic D x)
    (e:cup X (conjugation X 1 x) x=0) : x=0 := by
  obtain ⟨f,hf,af⟩ := h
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
  refine unique_small hf PureCup.zero fun z => ⟨_,(C.chart z).open_target.mem_nhds (C.center z),fun σ hσ=>?_⟩
  rw [ha z σ hσ,delta,along σ (fun j=>t z _ (hσ j)),sub_self]
  rfl

end SharpPeriods.PureDisk
