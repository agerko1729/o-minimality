module

public import PeriodAlgebraicBundleTransport

@[expose] public section

/-! # Finite coordinate functionals and linear tests -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Filter
open scoped Topology
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
abbrev Dual (V : Type) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] ℂ
structure Coordinates (V : Type) [AddCommGroup V] [Module ℂ V] where
  I : Type
  val : I → Dual V
  all : ∀ s : I → ℂ,∃ v,∀ i,val i v = s i
  separate : ∀ v,(∀ i,val i v=0) → v=0
namespace Coordinates
variable (A : Coordinates V) (B : Coordinates W)
def space := Submodule.span ℂ (range A.val)
theorem at' (i : A.I) : A.val i∈A.space := Submodule.subset_span (mem_range_self i)
def finite (f : V →ₗ[ℂ] W) := ∀ i, (B.val i).comp f ∈ A.space
def source (B : Coordinates W) (f : V →ₗ[ℂ] W) := B.space.map f.dualMap
theorem maps {f : V →ₗ[ℂ] W} (h : A.finite B f) : B.source f ≤ A.space := by
  apply Submodule.map_le_iff_le_comap.mpr
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
theorem pull {f : V →ₗ[ℂ] W} (h : A.finite B f) (v : Dual W) (hv : v∈B.space) :
    v.comp f ∈ A.space := A.maps B h ⟨v,hv,rfl⟩
theorem represent (w : Dual (Dual V)) : ∃ x : V,∀ a∈A.space,w a = a x := by
  obtain ⟨x,hx⟩ := A.all (fun i => w (A.val i))
  refine ⟨x,fun a ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem a ha => obtain ⟨i,rfl⟩ := ha; exact (hx i).symm
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,LinearMap.add_apply,hu,hv]
  | smul c u _ hu => rw [map_smul,LinearMap.smul_apply,hu]

theorem detect {v : Dual V} (hv : v∈A.space) {Q : Submodule ℂ (Dual V)}
    (hQ : Q ≤ A.space) (h : ∀x,(∀a∈Q,a x = 0) → v x = 0) : v∈Q := by
  by_contra! hn
  obtain ⟨w,hw,hq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨x,hx⟩ := A.represent w
  refine hw ((hx v hv).trans (h x fun a ha => ?_))
  rw [← hx a (hQ ha)]
  exact (show w a ∈ (⊥ : Submodule ℂ ℂ) by rw [← hq];exact ⟨a,ha,rfl⟩)
theorem kernel (B : Coordinates W) (f : V →ₗ[ℂ] W) (x : V) (h : ∀a∈B.source f,a x=0) : f x=0 :=
  B.separate _ fun i => h _ ⟨B.val i, B.at' i,rfl⟩
theorem factor {v : Dual V} (hv : v∈A.space) {f : V →ₗ[ℂ] W}
    (hf : A.finite B f) (h : ∀x,f x=0 → v x=0) : ∃ b∈B.space,b.comp f=v :=
  A.detect hv (A.maps B hf) fun x hx => h x (B.kernel f x hx)

def Limit {I : Type} (l : Filter I) (u : I → V) (v : V) :=
  ∀i,Tendsto (fun j => A.val i (u j)) l (𝓝 (A.val i v))
theorem converge {I : Type} {l : Filter I} {u : I → V} {v : V} (h : A.Limit l u v)
    {w : Dual V} (hw : w∈A.space) : Tendsto (fun j => w (u j)) l (𝓝 (w v)) := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i,rfl⟩ := hw; exact h i
  | zero => exact tendsto_const_nhds
  | add a b _ _ ha hb => exact ha.add hb
  | smul c a _ ha => exact ha.const_smul c
end Coordinates

end SharpPeriods.AlgebraicBundleLimits


end

/-! ## Descending finite tests through a restriction of cochains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Filter
variable {C D : System} (A : Coordinates C.E) (B : Coordinates D.E) (p : Map C D)
def Testable (b : Dual C.H) := ∃u∈A.space,∀v : C.Z,u v.val=b (C.cls v)

theorem lifts (hp : Surjective p.f) (hq : Surjective p.h) : Surjective p.z := by
  intro v
  obtain ⟨_,⟨w,rfl⟩,hw⟩ : ∃ c, (∃ w,C.cls w=c) ∧ p.h c=D.cls v := by
    obtain ⟨c,hc⟩ := hq (D.cls v);exact ⟨c,C.onto c,hc⟩
  rw [p.cls] at hw
  obtain ⟨t,ht⟩ := (D.equality _ _).mp hw.symm
  obtain ⟨s,rfl⟩ := hp t
  refine ⟨w+⟨C.d s,C.square s⟩,Subtype.ext ?_⟩
  change p.f (w.val+C.d s)=v.val
  rw [map_add,← p.chain,ht];exact add_sub_cancel _ _

theorem descend (fd : A.finite A C.d) (fm : A.finite B p.f)
    (hz : Surjective p.z) (b : Dual D.H) (h : Testable A (b.comp p.h)) : Testable B b := by
  obtain ⟨u,hu,he⟩ := h
  let Q := A.source C.d ⊔ B.source p.f
  have hQ : Q ≤ A.space := sup_le (A.maps A fd) (A.maps B fm)
  have hv : u∈Q := by
    apply A.detect hu hQ
    intro x hx
    have hd := A.kernel C.d x (fun y hy => hx y (Submodule.mem_sup_left hy))
    have hg := B.kernel p.f x (fun y hy => hx y (Submodule.mem_sup_right hy))
    let w : C.Z := ⟨x,hd⟩
    have ht : p.z w = 0 := Subtype.ext hg
    change u w.val=0
    rw [he,LinearMap.comp_apply,p.cls,ht,map_zero,map_zero]
  obtain ⟨_,⟨s,_,rfl⟩,_,⟨r,hr,rfl⟩,ht⟩ := Submodule.mem_sup.mp hv
  refine ⟨r,hr,fun v => ?_⟩
  obtain ⟨w,rfl⟩ := hz v
  have e := (LinearMap.congr_fun ht w.val).trans (he w)
  change s (C.d w.val) + r (p.z w).val = b (p.h (C.cls w)) at e
  rwa [show C.d w.val=0 from w.prop,map_zero,zero_add,p.cls] at e

end SharpPeriods.AlgebraicBundleLimits


end

/-! ## The differential on singular diagrams is finite in each coefficient -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Cycles.Chains
variable {G : Diagram.Shape} {D D' : Diagram.System G} (F : Site D) (c : D.Cancel)
abbrev Index := Σ i,Σ n, ↥((F.sets i).pick n)
def item (i : G.Node) (n : ℕ) (σ : ↥((F.sets i).pick n)) : Dual (F.total c).E where
  toFun v := v i n σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def coords : Coordinates (F.total c).E where
  I := Index F
  val a := item F c a.1 a.2.1 a.2.2
  all u := ⟨fun i n σ => u ⟨i,n,σ⟩,fun _ => rfl⟩
  separate _ h := funext fun i => funext fun n => funext fun σ => h ⟨i,n,σ⟩
theorem finite_item (i n σ) : item F c i n σ ∈ (coords F c).space :=
  (coords F c).at' ⟨i,n,σ⟩
def horizontal (i n) (σ : ↥((F.sets i).pick n)) :=
  ∑ t,∑ e : G.Edge t i,G.weight t i e • item F c t n ⟨(D.map t i e).comp σ.val,F.closed t i e n _ σ.prop⟩
def vertical (i) : ∀ n,↥((F.sets i).pick n) → Dual (F.total c).E
  | 0,_ => 0
  | n+1,σ => ∑j, sign j • item F c i n ⟨face σ.val j,(F.sets i).closed σ.prop j⟩
theorem row (i n σ) : (item F c i n σ).comp (F.total c).d = G.sign i • vertical F c i n σ + horizontal F c i n σ := by
  apply LinearMap.ext;intro v
  change G.sign i • (F.sets i).d (v i) n σ + (F.block c).h v i n σ = _
  rw [LinearMap.add_apply,LinearMap.smul_apply,Block.horiz]
  simp only [Finset.sum_apply,Pi.smul_apply,horizontal,LinearMap.sum_apply,LinearMap.smul_apply]
  cases n with
  | zero => rfl
  | succ n => simp only [vertical,LinearMap.sum_apply,LinearMap.smul_apply];rfl

theorem finite_d : (coords F c).finite (coords F c) (F.total c).d := by
  rintro ⟨i,n,σ⟩
  let M := (coords F c).space
  change (item F c i n σ).comp _ ∈ M
  rw [row]
  refine M.add_mem (M.smul_mem _ ?_) (M.sum_mem fun t _ => M.sum_mem fun e _ => M.smul_mem _ (finite_item F c _ _ _))
  cases n with
  | zero => exact M.zero_mem
  | succ n => exact M.sum_mem fun j _ => M.smul_mem _ (finite_item F c _ _ _)

theorem finite_pull (F' : Site D') (c' : D'.Cancel) (p : D.Morphism D') (h : F.Preserves F' p) :
    (coords F' c').finite (coords F c) (F.pull F' p c c' h).total.f := by
  rintro ⟨i,n,σ⟩
  exact finite_item F' c' i n ⟨(p.map i).comp σ.val,h i n σ.val σ.prop⟩

end SharpPeriods.AlgebraicBundleLimits


end

/-! ## Betti classes are finite cochain tests -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLimits

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Cycles.Chains
variable {G : Diagram.Shape} {D D' : Diagram.System G} (F : Site D) (c : D.Cancel)
open Evaluation
def onChain (n i) (x : Chain (D.X i) n) :=
  ∑σ∈x.support, x σ • item (full D) c i n ⟨σ,fun _ => mem_univ _⟩
theorem on_value (n i) (x : Chain (D.X i) n) (v : (complex D c).E) :
    onChain c n i x v = cochain c v n i x := by
  conv_rhs => rw [← sum_atoms x]
  simp only [onChain,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,simple];rfl
theorem testable (k : ℕ) (a : D.Betti k) :
    Testable (coords (full D) c) ((pairing c k).flip a) := by
  obtain ⟨x,rfl⟩ := onto D k a
  let u := ∑ n∈Finset.range (k+1),∑ i,onChain c n i (x.val n i)
  let M := (coords (full D) c).space
  have hu : u ∈ M := M.sum_mem fun n _ => M.sum_mem fun i _ => M.sum_mem fun σ _ => M.smul_mem _ (finite_item _ c _ _ _)
  refine ⟨u,hu,fun v => ?_⟩
  change u v.val=pairing c k ((complex D c).cls v) (D.classOf k x)
  rw [Evaluation.formula,Evaluation.evaluate]
  simp only [u,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => on_value c n i _ _

theorem tests {C C' : System} (A : Coordinates C.E) (B : Coordinates C'.E) (p : Map C C')
    (h : A.finite B p.f) {t : Dual C'.H} (ht : Testable B t) : Testable A (t.comp p.h) := by
  obtain ⟨a,ha,he⟩ := ht
  refine ⟨a.comp p.f,A.pull B h a ha,fun x => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,p.cls]
  exact he (p.z x)

end SharpPeriods.AlgebraicBundleLimits
