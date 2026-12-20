module

public import PeriodAlgebraicBundleGrid.Descent

@[expose] public section

/-! # Comparison of finite filtered complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleGrowth
variable {J : Type} {C : System} {A : J → System} {w : Flag J}
namespace Layers
variable (L : Layers A w C)
include L in
theorem acyclic [Fintype J] (h : ∀ i,Subsingleton (A i).H) : Subsingleton C.H := by
  have e : ∀ x ∈ L.span 0,x=0 := by
    apply Flag.induct (w := w) (fun k => ∀ x ∈ L.span k,x=0) L.zero
    intro k ih v hv
    apply ih v
    by_cases e : ∃ i,w.order i=k
    · obtain ⟨i,rfl⟩ := e
      obtain ⟨u,hu⟩ := (L.projects i _).mp hv
      exact (L.advance i _).mpr ((h i).elim u 0 ▸ hu)
    rwa [L.no_span k e]
  exact ⟨fun x y => (e x (L.full x)).trans (e y (L.full y)).symm⟩
end Layers

variable {S T : System}
theorem quasi_iff (p : Map S T) : Bijective p.h ↔ Subsingleton p.cone.H := by
  constructor
  · intro h
    have q (x) : p.project x = 0 := by
      apply h.1;rw [map_zero]
      exact p.range_project.le ⟨x,rfl⟩
    apply _root_.subsingleton_of_forall_eq 0;intro x
    obtain ⟨y,rfl⟩ := p.ker_project.le (q x)
    exact p.ker_insert.ge (h.2 y)
  intro e
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    obtain ⟨y,rfl⟩ := p.range_project.ge hx
    rw [e.elim y 0,map_zero]
  exact fun y => p.ker_insert.le (e.elim _ _)

variable {B : J → System} (L : Layers A w S) (M : Layers B w T)
    (p : Map S T) (q : ∀ i,Map (A i) (B i))
    (h : ∀ i v,M.at' i (p.f v) = (q i).f (L.at' i v))

def zip : p.cone.E ≃ₗ[ℂ] Rows (fun i => (q i).cone) where
  toFun v i := (L.at' i v.1,w.weight i • M.at' i v.2)
  invFun v := (L.code.symm (fun i => (v i).1),M.code.symm (fun i => (w.weight i)⁻¹ • (v i).2))
  map_add' x y := by
    funext i
    exact Prod.ext (map_add _ _ _) ((congrArg (w.weight i • ·) (map_add _ _ _)).trans (smul_add _ _ _))
  map_smul' a x := by
    funext i
    exact Prod.ext (map_smul _ _ _) ((congrArg (w.weight i • ·) (map_smul _ _ _)).trans (smul_comm _ _ _))
  left_inv x := by
    apply Prod.ext
    · exact L.code.symm_apply_apply x.1
    change M.code.symm (fun i => (w.weight i)⁻¹ • w.weight i • M.code x.2 i) = x.2
    simp only [smul_smul,inv_mul_cancel₀ (w.nz _),one_smul,LinearEquiv.symm_apply_apply]
  right_inv x := by
    funext i
    apply Prod.ext
    · exact congrFun (L.code.apply_symm_apply _) i
    change w.weight i • M.code (M.code.symm _) i = _
    rw [LinearEquiv.apply_symm_apply,smul_smul,mul_inv_cancel₀ (w.nz i),one_smul]

def joint : Layers (fun i => (q i).cone) w p.cone where
  code := zip L M p q
  step i v hv := by
    have ha : v.1 ∈ L.tail (w.order i) := fun j hj => congrArg Prod.fst (hv j hj)
    have hb : v.2 ∈ M.tail (w.order i) := fun j hj =>
      (smul_eq_zero.mp (congrArg Prod.snd (hv j hj))).resolve_left (w.nz j)
    refine Prod.ext (L.acts ha le_rfl) ?_
    change w.weight i • M.at' i (p.f v.1 - T.d v.2) =
      w.weight i • ((q i).f (L.at' i v.1) - (B i).d (w.weight i • M.at' i v.2))
    rw [map_sub,h,M.acts hb le_rfl,map_smul]

include h in
theorem comparison [Fintype J] (hq : ∀ i,Bijective (q i).h) : Bijective p.h :=
  (quasi_iff p).mpr ((joint L M p q h).acyclic (fun i => (quasi_iff _).mp (hq i)))

end SharpPeriods.AlgebraicBundleGrid


end

/-! ## Assembling the projection and exterior operators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleGrowth
variable {J : Type} {C A : System} {X Y : J → System} {w : Flag J} {B : Type} {n : ℕ}
    [CommRing B] [Algebra ℂ B] {D : Coframe.Coordinates ℂ B (Fin n)}
    (F : Family D A C) (G : ∀ j, Family D (X j) (Y j))
variable (U : Layers X w A) (T : Layers Y w C)
namespace Layers
def diag (f : ∀ j, (X j).E →ₗ[ℂ] (Y j).E) : A.E →ₗ[ℂ] C.E :=
  T.code.symm.toLinearMap.comp (LinearMap.pi (fun i => (f i).comp (U.at' i)))
theorem diag_eq (f) (v) (i) : T.at' i (U.diag T f v) = f i (U.at' i v) :=
  congrFun (T.code.apply_symm_apply _) i
theorem equal {v v'} (e : ∀ i,T.at' i v = T.at' i v') : v = v' := T.code.injective (funext e)
def act (α : ∀ i,Act B (X i)) : Act B A where
  toFun b := U.diag U (fun j => α j b)
  map_one' := LinearMap.ext fun v => U.equal fun i => by rw [diag_eq,map_one];rfl
  map_mul' x y := LinearMap.ext fun v => U.equal fun i => by
    simp only [Module.End.mul_apply,diag_eq,map_mul]
  map_zero' := LinearMap.ext fun v => U.equal fun i => by simp only [diag_eq,map_zero,LinearMap.zero_apply]
  map_add' x y := LinearMap.ext fun v => U.equal fun i => by simp only [LinearMap.add_apply,map_add,diag_eq]
  commutes' b := LinearMap.ext fun v => U.equal fun i => by
    rw [diag_eq,AlgHom.commutes]
    exact (map_smul (U.at' i) b v).symm
theorem act_eq (α : ∀ i,Act B (X i)) (b) (v) (i) :
    U.at' i (U.act α b v) = α i b (U.at' i v) := U.diag_eq _ _ _ _
end Layers

abbrev π := U.diag T (fun i => (G i).π.f)
abbrev ω (j : Fin n) := U.diag U (fun i => w.weight i • (G i).ω j)
abbrev act := U.act (fun i => (G i).act)
abbrev rel := T.act (fun i => (G i).rel)
theorem π_eq (v) (i) : T.at' i (π G U T v) = (G i).π.f (U.at' i v) := U.diag_eq _ _ _ _
theorem ω_eq (j) (v) (i) : U.at' i (ω G U j v) = w.weight i • (G i).ω j (U.at' i v) := U.diag_eq _ _ _ _
theorem act_eq (b) (v) (i) : U.at' i (act G U b v) = (G i).act b (U.at' i v) := U.act_eq _ _ _ _
theorem rel_eq (b) (v) (i) : T.at' i (rel G T b v) = (G i).rel b (T.at' i v) := T.act_eq _ _ _ _
theorem expand_eq (u : V n A) (i) :
    U.at' i (expand (ω G U) u) = w.weight i • (G i).O.sum (fun j => U.at' i (u j)) := by
  change U.at' i (∑ j,ω G U j (u j)) = _
  simp only [Sequence.sum_eq,map_sum,ω_eq,Finset.smul_sum]

structure Compatible : Prop where
  chain : ∀ v,C.d (π G U T v) = π G U T (A.d v)
  anti : ∀ i v,A.d (ω G U i v) = -ω G U i (A.d v)
  product : ∀ b v,A.d (act G U b v) = expand (ω G U) (fun i => act G U (diff D i b) v) + act G U b (A.d v)

end SharpPeriods.AlgebraicBundleGrid


end

/-! ## Family of a finite filtered complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleGrowth
variable {J : Type} {C A : System} {X Y : J → System} {w : Flag J} {B : Type} {n : ℕ}
    [CommRing B] [Algebra ℂ B] {D : Coframe.Coordinates ℂ B (Fin n)}
    (F : Family D A C) (G : ∀ j, Family D (X j) (Y j))
variable (U : Layers X w A) (T : Layers Y w C)
theorem onto : Surjective (π G U T) := by
  intro v
  choose u hu using fun i => (G i).onto (T.at' i v)
  exact ⟨U.code.symm u,T.equal fun i => (π_eq _ _ _ _ _).trans
    ((congrArg (G i).π.f (congrFun (U.code.apply_symm_apply u) i)).trans (hu i))⟩

theorem exact (v) (h : π G U T v = 0) : ∃ u, expand (ω G U) u = v := by
  have e (i) : (G i).π.f ((w.weight i)⁻¹ • U.at' i v) = 0 := by rw [map_smul,← π_eq G U T,h,map_zero,smul_zero]
  choose y hy using fun i => (G i).exact _ (e i)
  let t := fun j => U.code.symm (fun i => y i j)
  refine ⟨t,U.equal fun i => ?_⟩
  have he : (fun j => U.at' i (t j)) = y i := funext fun j => congrFun (U.code.apply_symm_apply _) i
  rw [expand_eq,he,hy,smul_smul,mul_inv_cancel₀ (w.nz i),one_smul]

theorem first (u : V n A) (h : expand (ω G U) u = 0) (i) : π G U T (u i) = 0 := by
  refine T.equal fun j => ?_
  rw [π_eq,map_zero]
  have e := expand_eq G U u j
  rw [h,map_zero] at e
  exact (G j).first _ ((smul_eq_zero.mp e.symm).resolve_left (w.nz j)) i

theorem second (u : Fin n → V n A) (h : expand (ω G U) (fun i => expand (ω G U) (u i)) = 0) (i j) :
    π G U T (u i j) = π G U T (u j i) := by
  refine T.equal fun b => ?_
  rw [π_eq,π_eq]
  have e := expand_eq G U (fun i => expand (ω G U) (u i)) b
  simp only [h,map_zero,expand_eq] at e
  let z := fun i j => U.at' b (u i j)
  have ee : (G b).O.sum (w.weight b • fun a => (G b).O.sum (z a)) = 0 :=
    (smul_eq_zero.mp e.symm).resolve_left (w.nz b)
  rw [map_smul] at ee
  exact (G b).second z ((smul_eq_zero.mp ee).resolve_left (w.nz b)) _ _

variable (g : Compatible G U T)
def combine : Family D A C where
  π := ⟨π G U T,g.chain⟩
  ω := ω G U
  onto := onto G U T
  kill i v := T.equal fun j => by
    change T.at' j (π G U T (ω G U i v)) = _
    rw [π_eq,ω_eq,map_smul,(G j).kill,smul_zero,map_zero]
  anti := g.anti
  exact := exact G U T
  first := first G U T
  second := second G U T
  act := act G U
  rel := rel G T
  project b v := T.equal fun j => by
    change T.at' j (π G U T _) = T.at' j (rel G T b (π G U T v))
    rw [π_eq,act_eq,rel_eq,π_eq,(G j).project]
  wedge b i v := U.equal fun j => by rw [act_eq,ω_eq,map_smul,ω_eq,act_eq,(G j).wedge]
  product := g.product

def adapted : Adapted (combine G U T g) G w where
  abs := U
  rel := T
  projection i v := π_eq G U T v i
  weight i j v := ω_eq G U j v i
  algebra i b v := rel_eq G T b v i

theorem regular [Fintype J] (h : ∀ i,(G i).Regular) : (combine G U T g).Regular := (adapted G U T g).regular h

end SharpPeriods.AlgebraicBundleGrid


end

/-! ## Assembly from arbitrary signed incidence maps -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleGrowth
variable {J : Type} {C A : System} {X Y : J → System} {w : Flag J} {B : Type} {n : ℕ}
    [CommRing B] [Algebra ℂ B] {D : Coframe.Coordinates ℂ B (Fin n)}
    (F : Family D A C) (G : ∀ j, Family D (X j) (Y j))
structure Edge (w : Flag J) (i : J) where
  j : J
  weight : ℂ
  sign : w.weight j = -w.weight i
  p : Map (X j) (X i)
  q : Map (Y j) (Y i)
  commutes : (G j).Compatible (G i) p q

variable {G} (U : Layers X w A) (T : Layers Y w C) {E : J → Type} [∀ i,Fintype (E i)]
    (f : ∀ i,E i → Edge G w i)

def rise (i) := ∑ a : E i,(f i a).weight • ((f i a).p.f.comp (U.at' (f i a).j))
def relative (i) := ∑ a : E i,(f i a).weight • ((f i a).q.f.comp (T.at' (f i a).j))

theorem rise_eq (i v) : rise U f i v = ∑ a,(f i a).weight • (f i a).p.f (U.at' (f i a).j v) := by
  unfold rise
  rw [LinearMap.sum_apply];rfl
theorem relative_eq (i v) : relative T f i v = ∑ a,(f i a).weight • (f i a).q.f (T.at' (f i a).j v) := by
  unfold relative
  rw [LinearMap.sum_apply];rfl
theorem rproject (i v) : relative T f i (π G U T v) = (G i).π.f (rise U f i v) := by
  simp only [relative_eq,rise_eq,
    π_eq,map_sum,map_smul,(f _ _).commutes.projection]
theorem ract (i b v) : rise U f i (act G U b v) = (G i).act b (rise U f i v) := by
  simp only [rise_eq,
    act_eq,map_sum,map_smul,(f _ _).commutes.algebra]
theorem rwedge (i j v) :
    rise U f i (ω G U j v) = -(w.weight i • (G i).ω j (rise U f i v)) := by
  simp only [rise_eq,
    ω_eq,map_sum,map_smul,Finset.smul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(f i a).sign,(f i a).commutes.exterior,neg_smul,smul_neg,smul_comm]

theorem arrows
    (ha : ∀ i v,U.at' i (A.d v) = w.weight i • (X i).d (U.at' i v) + rise U f i v)
    (hb : ∀ i v,T.at' i (C.d v) = w.weight i • (Y i).d (T.at' i v) + relative T f i v) : Compatible G U T where
  chain v := T.equal fun i => by
    rw [hb,π_eq,π_eq,ha,map_add,map_smul,(G i).π.chain,rproject]
  anti j v := U.equal fun i => by
    rw [ha,ω_eq,rwedge,map_neg,ω_eq,ha,map_add,map_smul,map_smul,(G i).anti,smul_add,neg_add,smul_neg,smul_neg]
  product b v := U.equal fun i => by
    rw [ha,ract,map_add,expand_eq,act_eq,act_eq,ha,(G i).product,smul_add,map_add,map_smul,add_assoc]
    simp only [act_eq]

end SharpPeriods.AlgebraicBundleGrid
