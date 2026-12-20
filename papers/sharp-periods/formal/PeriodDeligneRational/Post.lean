module

public import PeriodDeligneColumns

@[expose] public section

/-! # Testing rationality of subspaces by their values on integral chains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRational
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module

theorem projections {ι : Type} [Finite ι] (a : ι → ℂ) :
    ∃ (n : ℕ) (b : Fin n → ℂ) (g : Fin n → ℂ →ₗ[ℚ] ℚ),
      ∀i,∑j,b j * (g j (a i):ℂ)=a i := by
  let M := Submodule.span ℚ (range a)
  have : Module.Finite ℚ M := Module.Finite.span_of_finite _ (finite_range a)
  let b := finBasis ℚ M
  choose g hg using fun i => (b.coord i).exists_extend
  refine ⟨_,fun i => (b i).val,g,fun i => ?_⟩
  let v : M := ⟨a i,Submodule.subset_span (mem_range_self i)⟩
  have e := congrArg M.subtype (b.sum_repr v)
  rw [map_sum] at e
  refine (Finset.sum_congr rfl fun j _ => ?_).trans e
  have h : g j (a i) = b.repr v j := DFunLike.congr_fun (hg j) v
  rw [h,map_smul,Rat.smul_def,mul_comm]; rfl

variable {M V : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup V] [Module ℂ V]
  {f : M →+ V} (h : Universal.Extends f) [Module.Finite ℤ M]

attribute [local instance] Universal.instModuleIntClean

include h in
theorem integral_basis : ∃ (n : ℕ) (b : Basis (Fin n) ℂ V) (u : Fin n → M),
    (∀i,f (u i)=b i) ∧ ∀ x,∃ a : Fin n → ℤ, ∑ i,(a i:ℂ) • b i = f x := by
  let t := finBasis ℤ (Universal.clean M)
  obtain ⟨b,hb⟩ := Universal.basis h t
  choose u hu using fun i => (Universal.tor M).mkQ_surjective (t i)
  refine ⟨_,b,u,fun i => ?_,fun x => ?_⟩
  · rw [hb,← hu,Universal.induce_mk]
  let y := (Universal.tor M).mkQ x
  exact ⟨t.repr y,by
    simp only [hb,Int.cast_smul_eq_zsmul,← (Universal.induce f).map_smul,← map_sum,t.sum_repr]
    rfl⟩

include h in
theorem fractions (x : Dual ℂ V) (r : ∀m,∃a:ℚ,(a:ℂ)=x (f m)) :
    x∈RationalHodge.fractions (Universal.integralDual f) := by
  obtain ⟨n,b,u,he,hb⟩ := integral_basis h
  choose a ha using fun i => r (u i)
  obtain ⟨d,hd,t⟩ := common a
  refine ⟨d,hd,fun m => ?_⟩
  change (d • x) (f m) ∈ ZC
  obtain ⟨c,hc⟩ := hb m
  rw [← hc,map_sum]
  apply ZC.sum_mem
  intro i _
  rw [map_smul,Int.cast_smul_eq_zsmul]
  apply ZC.smul_mem
  change d • x (b i)∈ZC
  rw [← he,← ha]; exact t i

def Projects (f : M →+ V) (W : Submodule ℂ (Dual ℂ V)) :=
  ∀x∈W,∀g:ℂ→ₗ[ℚ]ℚ,∃y∈W,∀m,y (f m)=(g (x (f m)):ℂ)

include h in
theorem rational {W : Submodule ℂ (Dual ℂ V)} (t : Projects f W) :
    Rational (Universal.integralDual f) W := by
  apply (rational_iff _ _).mpr
  apply top_unique
  intro x _
  obtain ⟨n,b,u,he,_⟩ := integral_basis h
  obtain ⟨l,c,g,eg⟩ := projections (fun i => x.val (f (u i)))
  choose y hy ey using fun j => t x.val x.prop (g j)
  let z (j) : W := ⟨y j,hy j⟩
  have ez : ∑ j,c j • z j = x := by
    apply Subtype.ext
    change W.subtype _ = x.val
    rw [map_sum]
    apply b.ext
    intro i
    rw [← he,LinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (eg i)
    change c j * y j (f (u i)) = _
    rw [ey]
  rw [← ez]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (fractions h _ (fun m => ⟨g j (x.val (f m)),(ey j m).symm⟩))))

end SharpPeriods.DeligneRational


end

/-! ## Applying a coefficient projection to diagram cochains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRational
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open RelativeBetti RationalHodge Module

variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel)

def Defined (G : Diagram.Shape) := ∀ i j e,∃a:ℚ,(a:ℂ)=G.weight i j e
theorem Defined.real (r : Defined G) : Real G := by
  intro i j e
  obtain ⟨a,ha⟩ := r i j e
  rw [← ha,star_ratCast]

abbrev Op := ℂ →+ ℂ
theorem scalar (r : Op) {a : ℂ} (ha : ∃b:ℚ,(b:ℂ)=a) (x : ℂ) :
    r (a*x)=a*r x := by
  obtain ⟨b,rfl⟩ := ha
  rw [← Rat.smul_def,← Rat.smul_def,map_rat_smul]

def post (r : Op) : (Evaluation.complex D h).E →+ (Evaluation.complex D h).E where
  toFun x i n a := r (x i n a)
  map_zero' := funext fun _ => funext fun _ => funext fun _ => map_zero r
  map_add' _ _ := funext fun _ => funext fun _ => funext fun _ => map_add r _ _

variable (r : Op) (P : Defined G)
theorem post_degree (k x) :
    (Evaluation.P D h).part k (post h r x) = post h r ((Evaluation.P D h).part k x) := by
  funext i n a
  change (if n+G.level i=k then (fun s => r (x i n s)) else 0) a =
    r ((if n+G.level i=k then x i n else 0) a)
  by_cases e : n+G.level i=k <;> simp [e]

abbrev block := (AlgebraicBundleDiagram.full D).block h
def read (i : G.Node) (n : ℕ) (a : (Cochains.all (D.X i)).pick n) :
    ((block h).X i).E →ₗ[ℂ] ℂ where
  toFun v := v n a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem post_vertical (x) : (block h).d (post h r x) = post h r ((block h).d x) := by
  funext i n a
  change G.sign i * ((block h).X i).d (post h r x i) n a =
    r (G.sign i * ((block h).X i).d (x i) n a)
  rw [scalar r ⟨(-1:ℚ)^G.level i,by simp [Diagram.Shape.sign]⟩]
  apply congrArg (G.sign i * ·)
  cases n with
  | zero => exact (map_zero _).symm
  | succ n =>
    change ∑j:Fin (n+2),Cycles.Chains.sign j * r (x i n _) =
      r (∑j:Fin (n+2),Cycles.Chains.sign j * x i n _)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (scalar r ⟨(-1:ℚ)^j.val,by simp [Cycles.Chains.sign]⟩ _).symm

include P
theorem post_horizontal (x) : (block h).h (post h r x) = post h r ((block h).h x) := by
  funext j n a
  change read h j n a ((block h).h (post h r x) j) = r (read h j n a ((block h).h x j))
  simp only [Block.horiz,map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  rw [scalar r (P i j e)]; rfl

theorem post_diff (x) : (Evaluation.complex D h).d (post h r x) = post h r ((Evaluation.complex D h).d x) := by
  change (block h).d _ + (block h).h _ = post h r ((block h).d x+(block h).h x)
  rw [map_add,post_vertical,post_horizontal _ _ P]

def transform (x : (Evaluation.complex D h).Z) : (Evaluation.complex D h).Z :=
  ⟨post h r x.val,by
    change (Evaluation.complex D h).d _=0
    rw [post_diff _ _ P,show (Evaluation.complex D h).d x.val=0 from x.prop,map_zero]⟩

theorem respects {k : ℕ} {v w : (Evaluation.complex D h).E}
    (e : ∀z:D.cycles k,Evaluation.value h k v z.val=Evaluation.value h k w z.val) :
    ∀z:D.cycles k,Evaluation.value h k (post h r v) z.val=Evaluation.value h k (post h r w) z.val := by
  obtain ⟨x,hx⟩ := Evaluation.primitive h k (v-w) (by
    intro t
    rw [map_sub,LinearMap.sub_apply,e,sub_self])
  intro t
  rw [← sub_eq_zero,← LinearMap.sub_apply,← map_sub,← map_sub,← Evaluation.marked _ _ _ t.prop.1,
    post_degree,← hx,← post_diff _ _ P,Evaluation.closed]

end SharpPeriods.DeligneRational
