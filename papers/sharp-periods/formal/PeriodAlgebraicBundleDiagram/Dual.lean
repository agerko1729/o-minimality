module

public import PeriodAlgebraicBundleDiagram.Grade
public import PeriodDiagramHomology.Continuations

@[expose] public section

/-! # Evaluation of the dual complex on chains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM Cycles.Chains Diagram.System
namespace Evaluation
variable {G : Diagram.Shape} (D : Diagram.System G) (h : D.Cancel)
abbrev complex := (full D).total h
abbrev P := (full D).grade h
variable {D} (v : (complex D h).E)
def cochain : D.Cochain := fun n i => (Cochains.all (D.X i)).eval (v i) n
theorem simple (n i) (σ : Simp (D.X i) n) :
    cochain h v n i (atom σ) = v i n ⟨σ,fun _ => mem_univ _⟩ :=
  (Cochains.all (D.X i)).at_atom _ _
theorem add (w : (complex D h).E) (n i) :
    cochain h (v+w) n i = cochain h v n i + cochain h w n i := by
  apply LinearMap.ext;intro x
  rw [← sum_atoms x]
  simp only [map_sum,map_smul,LinearMap.add_apply,simple];rfl
theorem scale (a : ℂ) (n i) :
    cochain h (a • v) n i = a • cochain h v n i := by
  apply LinearMap.ext;intro x
  rw [← sum_atoms x]
  simp only [map_sum,map_smul,LinearMap.smul_apply,simple];rfl
def value (k : ℕ) : (complex D h).E →ₗ[ℂ] (D.Total →ₗ[ℂ] ℂ) where
  toFun w := (cochain h w).total k
  map_add' x y := by
    apply LinearMap.ext;intro t
    change ∑ n ∈ Finset.range (k+1),∑ i,cochain h (x+y) n i (t n i) = _
    simp only [add h x y,LinearMap.add_apply,Finset.sum_add_distrib];rfl
  map_smul' a x := by
    apply LinearMap.ext;intro t
    change ∑ n ∈ Finset.range (k+1),∑ i,cochain h (a • x) n i (t n i) = _
    simp only [scale h x a,LinearMap.smul_apply,← Finset.smul_sum];rfl
theorem evaluate (k x) :
    value h k v x = ∑ n ∈ Finset.range (k+1),∑ i,cochain h v n i (x n i) := rfl

theorem incoming (n i) (σ : Simp (D.X i) n) :
    ((full D).block h).h v i n ⟨σ,fun _ => mem_univ _⟩ = (cochain h v).incoming n i (atom σ) := by
  rw [Block.horiz,Cochain.incoming_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,edge_apply,map_sum,map_smul,mapping_atom,simple]
  rfl

theorem check (n i) :
    cochain h ((complex D h).d v) n i = (cochain h v).check n i := by
  apply LinearMap.ext;intro x
  have ee (σ : Simp (D.X i) n) :
      cochain h ((complex D h).d v) n i (atom σ) = (cochain h v).check n i (atom σ) := by
    rw [simple]
    change G.sign i • (Cochains.all (D.X i)).d (v i) n ⟨σ,_⟩ + ((full D).block h).h v i n ⟨σ,_⟩ = _
    rw [incoming]
    cases n with
    | zero => rw [show (Cochains.all (D.X i)).d (v i) 0 _ = 0 from rfl,smul_zero,zero_add];rfl
    | succ n =>
      simp only [Cochain.check,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
        boundary_atom,map_sum,map_smul,simple]
      rfl
  rw [← sum_atoms x];simp only [map_sum,map_smul,ee]

theorem boundary (k) {x : D.Total} (hx : x ∈ D.grade (k+1)) :
    value h (k+1) ((complex D h).d v) x = value h k v (D.diff x) := by
  rw [evaluate]
  simp only [check h v]
  rw [Cochain.telescope,(cochain h v).top_zero _ hx,add_zero];rfl
theorem low {x : D.Total} (hx : x ∈ D.grade 0) : value h 0 ((complex D h).d v) x = 0 := by
  rw [evaluate]
  simp only [check h v,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Cochain.check]
  rw [Cochain.incoming_sum,Cochain.top_zero _ _ hx]
end Evaluation

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Encoding arbitrary functionals on a fixed degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM Cycles.Chains Diagram.System
namespace Evaluation
variable {G : Diagram.Shape} (D : Diagram.System G) (h : D.Cancel)
def place (n) (i : G.Node) : Chain (D.X i) n →ₗ[ℂ] D.Total :=
  (LinearMap.single ℂ D.Layer n).comp (LinearMap.single ℂ (fun i => Chain (D.X i) n) i)
theorem here (n i v) : place D n i v n i = v := by simp [place]
theorem elsewhere {n m} {i j : G.Node} (v) (g : n ≠ m ∨ i ≠ j) : place D n i v m j = 0 := by
  by_cases hm : m=n
  · subst m
    have e : j ≠ i := Ne.symm (g.resolve_left (not_not.mpr rfl))
    simp [place,e]
  simp [place,hm]
theorem home {n i k} (v) (g : n+G.level i=k) : place D n i v ∈ D.grade k := by
  intro m j e;apply elsewhere
  by_cases eq : n=m
  · exact .inr fun eg => e (eq ▸ eg ▸ g)
  exact .inl eq

variable {D}
theorem recover {x : D.Total} {k} (hx : x ∈ D.grade k) :
    ∑ n ∈ Finset.range (k+1),∑ i, place D n i (x n i) = x := by
  funext m j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single m,Finset.sum_eq_single j,here]
  · exact fun i _ e => elsewhere D _ (.inr e)
  · simp
  · exact fun n _ e => Finset.sum_eq_zero fun _ _ => elsewhere D _ (.inl e)
  intro e
  have hm : k < m := by simpa using e
  exact Finset.sum_eq_zero fun i _ => by rw [hx m i (by omega),map_zero];rfl

variable (v : (complex D h).E) (k : ℕ)
theorem position {n i} (g : n+G.level i=k) (w : Chain (D.X i) n) :
    value h k v (place D n i w) = cochain h v n i w := by
  rw [evaluate,Finset.sum_eq_single n,Finset.sum_eq_single i,here]
  · intro j _ e;rw [elsewhere D _ (.inr e.symm),map_zero]
  · simp
  · exact fun m _ e => Finset.sum_eq_zero fun _ _ => by rw [elsewhere D _ (.inl e.symm),map_zero]
  simp only [Finset.mem_range];omega

theorem marked {x : D.Total} (hx : x ∈ D.grade k) :
    value h k ((P D h).part k v) x = value h k v x := by
  rw [evaluate,evaluate]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases e : n+G.level i=k
  · have g : (P D h).part k v i n = v i n := ite_eq_left e
    rw [← sum_atoms (x n i)]
    simp only [map_sum,map_smul,simple]
    rw [g]
  rw [hx _ _ e,map_zero,map_zero]

theorem detect (g : ∀ x ∈ D.grade k,value h k v x=0) : (P D h).part k v = 0 := by
  funext i n
  by_cases e : n+G.level i=k
  · rw [Site.part,ite_eq_left e]
    funext σ
    exact (simple h v n i σ.val).symm.trans ((position h v k e _).symm.trans (g _ (home D _ e)))
  exact ite_eq_right e
def encode (f : D.Total →ₗ[ℂ] ℂ) : (complex D h).E := fun i n σ => f (place D n i (atom σ.val))
theorem put (f : D.Total →ₗ[ℂ] ℂ) (n i v) :
    cochain h (encode h f) n i v = f (place D n i v) := by
  rw [← sum_atoms v];simp only [map_sum,map_smul,simple];rfl
theorem reads (f : D.Total →ₗ[ℂ] ℂ) {x : D.Total} (hx : x ∈ D.grade k) : value h k (encode h f) x = f x := by
  rw [evaluate]
  simp only [put h f,← map_sum]
  rw [recover hx]
end Evaluation

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Singular period pairing -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM Cycles.Chains Diagram.System
namespace Evaluation
variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel) (k : ℕ)
theorem kills (v : (complex D h).Z) (x : D.Total) (hx : x ∈ D.boundaries k) : value h k v.val x = 0 := by
  obtain ⟨w,hw,rfl⟩ := hx
  rw [← boundary h _ _ hw,show (complex D h).d v.val = 0 from v.prop,map_zero,LinearMap.zero_apply]
theorem closed (v : (complex D h).E) (x : D.cycles k) : value h k ((complex D h).d v) x.val = 0 := by
  cases k with
  | zero => exact low h v x.prop.1
  | succ k => rw [boundary h v k x.prop.1,show D.diff x.val=0 from x.prop.2,map_zero]
abbrev Dual (D : Diagram.System G) (k) := D.Betti k →ₗ[ℂ] ℂ
theorem onto (D : Diagram.System G) (k) : Surjective (D.classOf k) := Classes.onto _ _ _ _
def cycle (v : (complex D h).Z) : Dual D k :=
  Classes.lift _ _ _ _ ((value h k v.val).comp (D.cycles k).subtype) (fun x hx => kills h k v x.val hx)
theorem eqn (v : (complex D h).Z) (x : D.cycles k) :
    cycle h k v (D.classOf k x) = value h k v.val x.val := rfl
def linear : (complex D h).Z →ₗ[ℂ] Dual D k where
  toFun := cycle h k
  map_add' u v := by
    apply LinearMap.ext;intro x;obtain ⟨w,rfl⟩ := onto D k x
    simp only [eqn,LinearMap.add_apply,Submodule.coe_add,map_add]
  map_smul' c u := by
    apply LinearMap.ext;intro x;obtain ⟨w,rfl⟩ := onto D k x
    simp only [eqn,LinearMap.smul_apply,Submodule.coe_smul,map_smul,RingHom.id_apply]
def pairing : (complex D h).H →ₗ[ℂ] Dual D k :=
  (complex D h).B.liftQ (linear h k) (by
    rintro z ⟨v,hv⟩
    apply LinearMap.ext;intro x;obtain ⟨w,rfl⟩ := onto D k x
    change value h k z.val w.val = 0
    change (complex D h).d v = z.val at hv
    rw [← hv,closed])
theorem formula (v : (complex D h).Z) (x : D.cycles k) :
    pairing h k ((complex D h).cls v) (D.classOf k x) = value h k v.val x.val := rfl
theorem mark (x) : pairing h k ((P D h).mark k x) = pairing h k x := by
  obtain ⟨v,rfl⟩ := (complex D h).onto x
  apply LinearMap.ext;intro t;obtain ⟨w,rfl⟩ := onto D k t
  exact marked h v.val k w.prop.1
def pair := (pairing h k).comp ((P D h).H k).subtype

theorem surj : Surjective (pair h k) := by
  intro t
  obtain ⟨f,hf⟩ := (t.comp (D.classOf k)).exists_extend
  have e (x : D.cycles k) : f x.val = t (D.classOf k x) := DFunLike.congr_fun hf x
  let u := encode h f
  have hu : (complex D h).d ((P D h).part k u)=0 := by
    rw [Grade.succ]
    apply detect
    intro x hx
    let z : D.cycles k := ⟨D.diff x,D.complex h k ⟨x,hx,rfl⟩⟩
    rw [boundary h _ k hx,reads h _ _ (D.diff_grade hx)]
    exact (e z).trans (((congrArg t ((D.class_zero k).mpr ⟨x,hx,rfl⟩)).trans (map_zero t)))
  let v : (complex D h).Z := ⟨_,hu⟩
  refine ⟨(P D h).at' k ((complex D h).cls v),?_⟩
  change pairing h k ((P D h).mark k ((complex D h).cls v)) = t
  rw [mark]
  apply LinearMap.ext;intro x;obtain ⟨w,rfl⟩ := onto D k x
  exact (marked h u k w.prop.1).trans ((reads h k f w.prop.1).trans (e w))
end Evaluation

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Perfect comparison in each degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM Cycles.Chains Diagram.System
namespace Evaluation
variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel) (k : ℕ)
theorem factor {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (a : V →ₗ[ℂ] W) (b : V →ₗ[ℂ] ℂ) (e : a.ker ≤ b.ker) : ∃ t : W →ₗ[ℂ] ℂ,∀ v,t (a v) = b v := by
  obtain ⟨r,hr⟩ := a.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (by rintro ⟨_,v,rfl⟩;exact ⟨v,rfl⟩))
  obtain ⟨t,ht⟩ := (b.comp r).exists_extend
  refine ⟨t,fun v => ?_⟩
  let u := a.rangeRestrict v
  have hu : a (r u) = a v := congrArg Subtype.val (DFunLike.congr_fun hr u)
  exact (DFunLike.congr_fun ht u).trans
    (sub_eq_zero.mp ((map_sub b (r u) v).symm.trans (e (show a (r u-v)=0 by rw [map_sub,hu,sub_self]))))

theorem primitive (v : (complex D h).E) (g : ∀ x : D.cycles k,value h k v x.val=0) :
    ∃ w,(complex D h).d w = (P D h).part k v := by
  cases k with
  | zero =>
    have hv := detect h v 0 (fun x hx => g ⟨x,hx,D.degree_zero hx⟩)
    exact ⟨0,(map_zero _).trans hv.symm⟩
  | succ k =>
    let a := D.diff.comp (D.grade (k+1)).subtype
    let b := (value h (k+1) v).comp (D.grade (k+1)).subtype
    have ht : a.ker ≤ b.ker := by
      intro x hx
      exact g ⟨x.val,x.prop,hx⟩
    obtain ⟨u,hu⟩ := factor (V := ↥(D.grade (k+1))) (W := D.Total) a b ht
    let w := encode h u
    have e : (P D h).part (k+1) ((complex D h).d w - v) = 0 := by
      apply detect
      intro x hx
      rw [map_sub,LinearMap.sub_apply,sub_eq_zero,boundary h _ _ hx,reads h k u (D.diff_grade hx)]
      exact hu ⟨x,hx⟩
    rw [map_sub,sub_eq_zero,← Grade.succ] at e
    exact ⟨_,e⟩

theorem injective : Injective (pair h k) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun x hx => Subtype.ext ?_
  obtain ⟨w,hw⟩ := x.prop
  obtain ⟨v,rfl⟩ := (complex D h).onto w
  change pairing h k x.val = 0 at hx
  rw [← hw,mark] at hx
  change x.val=0
  rw [← hw,Grade.cls,(complex D h).exact]
  exact primitive h k v.val fun t => DFunLike.congr_fun hx (D.classOf k t)

def perfect : (P D h).H k ≃ₗ[ℂ] Dual D k := LinearEquiv.ofBijective (pair h k) ⟨injective h k,surj h k⟩
end Evaluation

end SharpPeriods.AlgebraicBundleDiagram


end

/-! ## Naturality of the cycle pairing -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDiagram

open AlgebraicBundleLine AlgebraicBundleGM Cycles.Chains Diagram.System
namespace Evaluation
variable {G : Diagram.Shape} {D E : Diagram.System G} (h : D.Cancel) (e : E.Cancel) (p : D.Morphism E)
abbrev map := (full D).pull (full E) p h e (fun _ _ _ _ _ => mem_univ _)
theorem entry (v : (complex E e).E) (n i x) :
    cochain h ((map h e p).total.f v) n i x = cochain e v n i (mapping (p.map i) n x) := by
  rw [← sum_atoms x]
  simp only [map_sum,map_smul,simple,mapping_atom];rfl

theorem natural (k) (v) (x) :
    pairing h k ((map h e p).total.h v) x = pairing e k v (p.betti k x) := by
  obtain ⟨u,rfl⟩ := (complex E e).onto v
  obtain ⟨w,rfl⟩ := onto D k x
  change value h k ((map h e p).total.f u.val) w.val = value e k u.val (p.lift w.val)
  rw [evaluate,evaluate];exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => entry h e p _ n i _

end Evaluation

end SharpPeriods.AlgebraicBundleDiagram
