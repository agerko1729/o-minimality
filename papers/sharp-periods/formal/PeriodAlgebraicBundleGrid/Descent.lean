module

public import PeriodAlgebraicBundleGM

@[expose] public section

/-! # Stable linear relations between Weyl modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleGM AlgebraicBundleNode AlgebraicBundleGrowth
variable {n : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]
    (P : Weyl ℂ n M) (Q : Weyl ℂ n N)

def both : Weyl ℂ n (M × N) where
  x i := (P.x i).prodMap (Q.x i)
  d i := (P.d i).prodMap (Q.d i)
  xx i j := LinearMap.ext fun v => Prod.ext (DFunLike.congr_fun (P.xx i j) v.1) (DFunLike.congr_fun (Q.xx i j) v.2)
  dd i j := LinearMap.ext fun v => Prod.ext (DFunLike.congr_fun (P.dd i j) v.1) (DFunLike.congr_fun (Q.dd i j) v.2)
  dx i j := by
    apply LinearMap.ext;intro v
    have e := P.dx_apply i j v.1;have f := Q.dx_apply i j v.2
    split_ifs at e f ⊢ <;> exact Prod.ext e f

theorem both_eq (i : Symbol n) (v) : (both P Q).action i v = (P.action i v.1,Q.action i v.2) := by cases i <;> rfl

variable {L T : Submodule ℂ M} (S : Submodule ℂ (M × N)) (hS : (both P Q).Stable S) (hL : P.Stable L)
    (hT : P.Stable T)
include S hS in
theorem relation (hm : ∀ v, v ∈ T ↔ ∃ w, (v,w) ∈ S) (hl : ∀ v, v ∈ L ↔ (v,0) ∈ S)
    (hx : Regular (P.submodule L hL)) (hy : Regular Q) : Regular (P.submodule T hT) := by
  let W := (both P Q).submodule S hS
  let f : L →ₗ[ℂ] S := (L.subtype.prod 0).codRestrict S fun x => (hl _).mp x.property
  let g : S →ₗ[ℂ] N := (LinearMap.snd ℂ M N).comp S.subtype
  let r : S →ₗ[ℂ] T := ((LinearMap.fst ℂ M N).comp S.subtype).codRestrict T fun x => (hm _).mpr ⟨_,x.property⟩
  have hf : AlgebraicBundlePush.Linear (P.submodule L hL) W f := by
    intro i v;apply Subtype.ext
    rw [(both P Q).act_sub,both_eq]
    exact Prod.ext (P.act_sub _ _ _ _).symm (map_zero (Q.action i))
  have hg : AlgebraicBundlePush.Linear W Q g := fun i v =>
    congrArg Prod.snd (((both P Q).act_sub S hS i v).trans (both_eq P Q i v.val)).symm
  have hr : AlgebraicBundlePush.Linear W (P.submodule T hT) r := fun i v => Subtype.ext
    ((P.act_sub _ _ i _).trans (congrArg Prod.fst (((both P Q).act_sub S hS i v).trans (both_eq P Q i v.val)).symm))
  have he : f.range = g.ker := by
    ext ⟨⟨x,y⟩,h⟩
    constructor
    · rintro ⟨z,e⟩
      exact congrArg (fun a : S => a.val.2) e.symm
    intro eq;change y=0 at eq;subst y
    exact ⟨⟨x,(hl _).mpr h⟩,rfl⟩
  apply (AlgebraicBundleGM.extension hf hg he hx hy).image r hr
  intro x
  obtain ⟨v,hv⟩ := (hm _).mp x.property
  exact ⟨⟨(x.val,v),hv⟩,rfl⟩

end SharpPeriods.AlgebraicBundleGrid


end

/-! ## Leading terms of triangular cochains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleNode AlgebraicBundleGrowth SpecializationCenter
theorem trivial' {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] [Subsingleton M] (P : Weyl ℂ n M) : Regular P := by
  constructor
  · refine fun e => ⟨.C 1,0,?_,MvPolynomial.isWeightedHomogeneous_C _ _,?_⟩
    · change MvPolynomial.C (1:ℂ) ≠ 0; simp
    exact fun _ => ⟨model P _ ⟨∅,rfl⟩ ∅,Filter.Eventually.of_forall fun _ _ =>
      ⟨0,Submodule.zero_mem _,Subsingleton.elim _ _⟩⟩
  let V : Tower ℂ M := ⟨fun _ => ⊥,monotone_const,fun _ => inferInstance⟩
  have h (i) (v) : v ∈ V.F i := Subsingleton.elim v 0
  exact ⟨V,0,fun v => ⟨0,h _ v⟩,fun _ _ _ _ => h _ _,fun _ => by
    rw [Tower.size,Module.finrank_zero_of_subsingleton];exact Nat.zero_le _⟩

open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleGrowth
variable {J : Type} {C : System} (A : J → System)
abbrev Rows := ∀ i, (A i).E
structure Flag (J : Type) where
  order : J → ℕ
  inj : Injective order
  weight : J → ℂ
  nz : ∀ i, weight i ≠ 0
variable (w : Flag J)
structure Layers (C : System) where
  code : C.E ≃ₗ[ℂ] Rows A
  step : ∀ i v, (∀ j, w.order j < w.order i → code v j = 0) → code (C.d v) i = w.weight i • (A i).d (code v i)
namespace Layers
variable {A w} (L : Layers A w C)
abbrev at' (i : J) : C.E →ₗ[ℂ] (A i).E := (LinearMap.proj i).comp L.code.toLinearMap
def tail (k : ℕ) : Submodule ℂ C.E where
  carrier := {x | ∀ j, w.order j < k → L.at' j x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy j h := by rw [map_add,hx j h,hy j h,add_zero]
  smul_mem' _ _ hx j h := by rw [map_smul,hx j h,smul_zero]
theorem level {k l : ℕ} (h : k ≤ l) : L.tail l ≤ L.tail k := fun _ e i hi => e i (hi.trans_le h)
theorem acts {k} {v} (h : v ∈ L.tail k) {i} (hi : w.order i ≤ k) :
    L.at' i (C.d v) = w.weight i • (A i).d (L.at' i v) := L.step i v (L.level hi h)
theorem differential {k v} (h : v ∈ L.tail k) : C.d v ∈ L.tail k := fun i hi => by
  rw [L.acts h hi.le,h i hi,map_zero,smul_zero]
theorem next {i v} (h : v ∈ L.tail (w.order i)) (e : L.at' i v = 0) : v ∈ L.tail (w.order i + 1) := by
  intro j hj
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with g|g
  · exact h j g
  rwa [w.inj g]
def supported (k : ℕ) := (L.tail k).comap C.Z.subtype
def span (k : ℕ) := (L.supported k).map C.cls
def first (i) : L.supported (w.order i) →ₗ[ℂ] (A i).Z :=
  (((L.at' i).comp C.Z.subtype).comp (L.supported _).subtype).codRestrict _ fun x => by
    have h := L.acts (show x.val.val ∈ L.tail (w.order i) from x.property) le_rfl
    rw [show C.d x.val.val = 0 from x.val.property,map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (w.nz i)

def relation (i : J) := ((C.cls.comp (L.supported _).subtype).prod ((A i).cls.comp (L.first i))).range
theorem projects (i : J) (x : C.H) : x ∈ L.span (w.order i) ↔ ∃ y,(x,y) ∈ L.relation i := by
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,⟨v,h⟩,rfl⟩
  rintro ⟨_,v,h⟩
  exact ⟨v.val,v.property,congrArg Prod.fst h⟩
def lift (i : J) (x : (A i).E) := L.code.symm (Pi.single i x)
theorem lift_mem (i) (x : (A i).E) : L.lift i x ∈ L.tail (w.order i) := by
  intro j hj
  change L.code (L.lift i x) j = 0
  simp [lift, show j ≠ i from fun e => ne_of_lt hj (congrArg _ e)]
theorem lift_eq (i) (x : (A i).E) : L.at' i (L.lift i x) = x := by
  change L.code (L.lift i x) i = x
  simp [lift]

theorem advance (i : J) (x : C.H) : x ∈ L.span (w.order i + 1) ↔ (x,0) ∈ L.relation i := by
  constructor
  · rintro ⟨v,h,rfl⟩
    let y : L.supported (w.order i) := ⟨v,L.level (Nat.le_succ _) h⟩
    refine ⟨y,Prod.ext rfl ?_⟩
    have e : L.first i y = 0 := Subtype.ext (h i (Nat.lt_succ_self _))
    exact (congrArg (A i).cls e).trans (map_zero _)
  rintro ⟨y,e⟩
  obtain ⟨b,hb⟩ := ((A i).exact (L.first i y)).mp (congrArg Prod.snd e)
  let u := L.lift i ((w.weight i)⁻¹ • b)
  have hu := L.lift_mem i ((w.weight i)⁻¹ • b)
  have eq : L.at' i (C.d u) = L.at' i y.val.val := by
    rw [L.acts hu le_rfl,L.lift_eq,map_smul,smul_smul,mul_inv_cancel₀ (w.nz i),one_smul]
    exact hb
  let z : C.Z := ⟨C.d u,C.square _⟩
  have hz : C.cls z = 0 := (C.exact z).mpr ⟨u,rfl⟩
  refine ⟨y.val-z,?_,?_⟩
  · exact L.next ((L.tail _).sub_mem y.property (L.differential hu)) ((map_sub (L.at' i) y.val.val (C.d u)).trans (sub_eq_zero.mpr eq.symm))
  rw [map_sub,hz,sub_zero];exact congrArg Prod.fst e
end Layers

end SharpPeriods.AlgebraicBundleGrid


end

/-! ## Induction along a finite filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleGrowth
variable {J : Type} {C : System} {A : J → System} {w : Flag J}
theorem Flag.induct [Fintype J] (P : ℕ → Prop) (last : ∀ k,(∀ i,w.order i < k) → P k)
    (step : ∀ k, P (k+1) → P k) : P 0 := by
  have h (k) : P k → P 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun e => ih (step k e)
  exact h _ (last (Finset.univ.sup w.order + 1) fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))

namespace Layers
variable (L : Layers A w C)
theorem empty (k) (h : ∀ i,w.order i < k) (v : C.E) (hv : v ∈ L.tail k) : v = 0 := by
  apply L.code.injective
  rw [map_zero]
  exact funext fun i => hv i (h i)

theorem no_layer (k) (hn : ¬∃ i,w.order i = k) : L.tail (k+1) = L.tail k := by
  refine le_antisymm (L.level (Nat.le_succ k)) fun v h i hi => ?_
  exact h i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) fun e => hn ⟨i,e⟩)

theorem full (v : C.H) : v ∈ L.span 0 := by
  obtain ⟨x,rfl⟩ := C.onto v
  exact ⟨x,fun _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
theorem zero (k) (h : ∀ i,w.order i < k) (v : C.H) (hv : v ∈ L.span k) : v = 0 := by
  obtain ⟨x,e,rfl⟩ := hv
  have t : x=0 := Subtype.ext (L.empty k h x.val e)
  rw [t,map_zero]
theorem no_span (k) (hn : ¬∃ i,w.order i = k) : L.span (k+1) = L.span k := by
  unfold span supported
  rw [L.no_layer k hn]

variable [Fintype J] {n : ℕ} (P : Weyl ℂ n C.H) (Q : ∀ j, Weyl ℂ n (A j).H)
theorem regular (hs : ∀ k,P.Stable (L.span k)) (ht : ∀ i,(both P (Q i)).Stable (L.relation i))
    (hp : ∀ i,AlgebraicBundleNode.Regular (Q i)) : AlgebraicBundleNode.Regular P := by
  have he : AlgebraicBundleNode.Regular (P.submodule (L.span 0) (hs 0)) := by
    apply Flag.induct (w := w) (fun k => AlgebraicBundleNode.Regular (P.submodule (L.span k) (hs k)))
    · intro k h
      have : Subsingleton ↥(L.span k) := ⟨fun x y => Subtype.ext
        ((L.zero k h x.val x.property).trans (L.zero k h y.val y.property).symm)⟩
      exact trivial' _
    intro k h
    by_cases e : ∃ i,w.order i=k
    · obtain ⟨i,rfl⟩ := e
      exact AlgebraicBundleGrid.relation P (Q i) (L.relation i) (ht i) _ _ (L.projects i) (L.advance i) h (hp i)
    have aux (X Y : Submodule ℂ C.H) (hx : P.Stable X) (hy : P.Stable Y) (eq : X=Y) :
        AlgebraicBundleNode.Regular (P.submodule X hx) → AlgebraicBundleNode.Regular (P.submodule Y hy) :=
      by subst Y;exact id
    exact aux _ _ _ _ (L.no_span k e) h
  exact he.image (L.span 0).subtype (fun i v => (P.act_sub _ _ i v).symm)
    (fun v => ⟨⟨v,L.full v⟩,rfl⟩)
end Layers

end SharpPeriods.AlgebraicBundleGrid


end

/-! ## Leading Gauss–Manin classes and their covariant derivatives -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleGrowth
variable {J : Type} {C A : System} {X Y : J → System} {w : Flag J} {B : Type} {n : ℕ}
    [CommRing B] [Algebra ℂ B] {D : Coframe.Coordinates ℂ B (Fin n)}
    (F : Family D A C) (G : ∀ j, Family D (X j) (Y j))
structure Adapted (w : Flag J) where
  abs : Layers X w A
  rel : Layers Y w C
  projection : ∀ i v,rel.at' i (F.π.f v) = (G i).π.f (abs.at' i v)
  weight : ∀ i j v,abs.at' i (F.ω j v) = w.weight i • (G i).ω j (abs.at' i v)
  algebra : ∀ i b v, rel.at' i (F.rel b v) = (G i).rel b (rel.at' i v)

namespace Adapted
variable {F G} (h : Adapted F G w)
theorem lift {k} (x : C.Z) (hx : x ∈ h.rel.supported k) :
    ∃ (v : A.E) (u : V n A) (e : F.O.Witness v u), v ∈ h.abs.tail k ∧ F.O.cycle e = x := by
  choose y hy using fun i => (G i).onto (h.rel.at' i x.val)
  let v := h.abs.code.symm (fun i => if w.order i < k then 0 else y i)
  have ev (i) : h.abs.at' i v = if w.order i < k then 0 else y i :=
    congrFun (h.abs.code.apply_symm_apply _) i
  have hv : v ∈ h.abs.tail k := fun i hi => (ev i).trans (ite_eq_left hi)
  have he : F.π.f v = x.val := by
    apply h.rel.code.injective
    funext i
    change h.rel.at' i _ = h.rel.at' i _
    rw [h.projection,ev]
    split
    · rename_i hi;exact (map_zero _).trans (hx i hi).symm
    exact hy i
  obtain ⟨u,hu⟩ := F.exact (A.d v) (by rw [← Map.chain,he];exact x.property)
  exact ⟨v,u,hu.symm,hv,Subtype.ext he⟩

theorem entry (i) (u : V n A) :
    h.abs.at' i (F.O.sum u) = w.weight i • (G i).O.sum (fun j => h.abs.at' i (u j)) := by
  simp only [Sequence.sum_eq,map_sum,h.weight,Finset.smul_sum]
variable {k : ℕ} {v : A.E} {u : V n A} (hv : v ∈ h.abs.tail k) (e : F.O.Witness v u)
include hv e in
theorem witness {i} (hi : w.order i ≤ k) :
    (G i).O.Witness (h.abs.at' i v) (fun j => h.abs.at' i (u j)) := by
  have he := congrArg (h.abs.at' i) e
  rw [h.abs.acts hv hi,h.entry] at he
  exact (smul_right_injective _ (w.nz i)) he

include hv in
theorem supported (j : Fin n) : F.O.slot e j ∈ h.rel.supported k := by
  intro i hi
  change h.rel.at' i (F.π.f (u j)) = 0
  rw [h.projection]
  have he := h.witness hv e hi.le
  have hx : (G i).O.sum (fun j => h.abs.at' i (u j)) = 0 := by rw [← he,hv i hi,map_zero]
  exact (G i).first _ hx j

theorem action (b : B) (x : C.Z) (hx : x ∈ h.rel.supported k) :
    (F.mul b).z x ∈ h.rel.supported k := by
  intro i hi
  change h.rel.at' i (F.rel b x.val) = 0
  rw [h.algebra,show h.rel.at' i x.val = 0 from hx i hi,map_zero]

theorem stable (l : ℕ) : F.operators.Stable (h.rel.span l) := by
  rintro (i|i) _ ⟨x,hx,rfl⟩
  · exact ⟨(F.mul (D.x i)).z x,h.action _ x hx,rfl⟩
  obtain ⟨y,z,he,hy,rfl⟩ := h.lift x hx
  exact ⟨F.O.slot he i,h.supported hy he i,(F.O.apply i he).symm⟩
end Adapted

end SharpPeriods.AlgebraicBundleGrid


end

/-! ## Arithmetic and holonomicity through finite extensions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleGrowth
variable {J : Type} {C A : System} {X Y : J → System} {w : Flag J} {B : Type} {n : ℕ}
    [CommRing B] [Algebra ℂ B] {D : Coframe.Coordinates ℂ B (Fin n)}
    (F : Family D A C) (G : ∀ j, Family D (X j) (Y j))
namespace Adapted
variable {F G} (h : Adapted F G w)
theorem stable_relation (i) : (both F.operators (G i).operators).Stable (h.rel.relation i) := by
  rintro s _ ⟨x,rfl⟩
  rw [both_eq]
  rcases s with j|j
  · let y : h.rel.supported (w.order i) := ⟨(F.mul (D.x j)).z x.val,h.action _ x.val x.property⟩
    refine ⟨y,Prod.ext rfl ?_⟩
    apply congrArg (Y i).cls
    exact Subtype.ext (h.algebra i (D.x j) _)
  obtain ⟨v,u,e,hv,he⟩ := h.lift x.val x.property
  let y : h.rel.supported (w.order i) := ⟨F.O.slot e j,h.supported hv e j⟩
  refine ⟨y,Prod.ext ?_ ?_⟩
  · change C.cls (F.O.slot e j) = F.op j (C.cls x.val)
    rw [← he];exact (F.O.apply j e).symm
  symm
  change (G i).O.deriv j ((Y i).cls (h.rel.first i x)) = (Y i).cls (h.rel.first i y)
  apply (G i).O.formula (h.witness hv e le_rfl) j
  · exact (h.projection i v).symm.trans (congrArg (fun z : C.Z => h.rel.at' i z.val) he)
  exact (h.projection i (u j)).symm

include h in
theorem regular [Fintype J] (g : ∀ i,(G i).Regular) : F.Regular :=
  h.rel.regular F.operators (fun i => (G i).operators) h.stable h.stable_relation g
end Adapted

end SharpPeriods.AlgebraicBundleGrid
