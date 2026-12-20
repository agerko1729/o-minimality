module

public import PeriodPureResidues.Partition

@[expose] public section

/-! # Subtraction of the meridian terms from arbitrary singular cocycles -/

noncomputable section
open Set Function Filter CategoryTheory Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureResidues
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1} {A:Atlas X} {M:Finset X} (S:PureMarks.System A M)

def coeff (f:Raw X 1)(x:X):=if x∈M then (S.d x).coeff f else 0
def phase (a:X→ℝ)(i y z:X):=a i * ((S.d i).germ y z).im
def Fits (a:X→ℝ)(p:X→X→ℝ):=∀i j x,x∈(S.d i).full→x∈(S.d j).full→
  ∀ᶠy in 𝓝 x,p i y+phase S a i x y-(p j y+phase S a j x y)=p i x+phase S a i x x-(p j x+phase S a j x x)

theorem potential (h:ClosedIn (W M) f):∃p,Fits S (re ∘ coeff S f) p:=by
  have k (i:X):∃b:X→ℂ,∀y∈S.inner i,Near f y (b+coeff S f i • (S.d i).germ y):=by
    unfold coeff
    split
    next t=>rw [S.marked i t];exact (S.d i).near (h.mono (S.punctures i))
    next t=>
      rw [S.free i t]
      obtain ⟨w,hw⟩:=S.ordinary i (h.mono (S.outside t))
      exact ⟨w,fun y hy=>by rw [zero_smul,add_zero];exact ⟨_,(S.c i).open_target.mem_nhds hy,hw⟩⟩
  choose b hb using k
  let p:=fun i y=>(b i y).im+(coeff S f i).im*Real.log ‖(S.d i).v y‖
  have eq (i x y):((b i+coeff S f i • (S.d i).germ x) y).im=p i y+phase S (re ∘ coeff S f) i x y:=by
    simp only [p,phase,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_im,mul_im,comp_apply,
      Disk.germ,Disk.branch,log_re,norm_mul,size,one_mul]
    ring
  refine ⟨p,fun i j x hi hj=>?_⟩
  by_cases m:x∈M
  · have e:i=j:=(S.unique m (subset_closure hi)).symm.trans (S.unique m (subset_closure hj))
    exact .of_forall fun _=>by rw [e,sub_self,sub_self]
  filter_upwards [(hb i x ⟨hi,m⟩).same (hb j x ⟨hj,m⟩) (paths (A.chart x) (A.center x))] with y h'
  have e:=congrArg im h'
  simpa only [sub_im,eq] using e

variable {a:X→ℝ}(ha:∀i∉M,a i=0) {i j:X}{z:ℂ}

include ha in
theorem analytic (k:z∈(S.c i).source)(l:S.c i z∈W M):ContDiffAt ℝ 2 (phase S a i (S.c i z) ∘ S.c i) z:=by
  by_cases h:i∈M
  · let D:=S.d i
    let x:=S.c i z
    have d:x∈D.U:=S.marked i h ▸ (show x∈S.inner i from ⟨(S.c i).map_source k,l⟩)
    have q:z∈(D.side (D.choose x)).source:=by
      have t:=(D.side (D.choose x)).map_target (D.chosen d)
      change (S.c i).symm (S.c i z)∈_ at t
      rwa [(S.c i).left_inv k] at t
    have t:ContDiffAt ℝ 2 (D.germ x ∘ D.c) z:=((D.analytic q).contDiffAt (n:=2)).restrict_scalars ℝ
    exact contDiffAt_const.mul (imCLM.contDiff.contDiffAt.comp _ t)
  have e:phase S a i (S.c i z)=fun _=>0:=funext fun _=>by rw [phase,ha i h,zero_mul]
  rw [e];exact contDiffAt_const

theorem unseen (w:z∈domain (S.c i) (S.c j))(u:i≠j):S.c i z∈W M:=by
  intro k
  exact u ((S.unique k (subset_closure ((S.c i).map_source w.1))).symm.trans (S.unique k (subset_closure w.2)))

end SharpPeriods.PureResidues
