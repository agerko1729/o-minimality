module

public import PeriodAlgebraicBundleLine.Sheet

@[expose] public section

/-! # Change of coefficients for exterior cochain complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleForms AlgebraicBundleGrowth AlgebraicBundlePush
abbrev Complex := AlgebraicBundlePush.Complex
variable {K : Type} [Field K]

def unmarked {E : Type} [AddCommGroup E] [Module K E]
    (d : Module.End K E) (h : ∀ v, d (d v) = 0) : Complex K 0 where
  E := E
  d := d
  square := h
  ops :=
    { x := Fin.elim0
      d := Fin.elim0
      xx i := Fin.elim0 i
      dd i := Fin.elim0 i
      dx i := Fin.elim0 i }
  linear i := by cases i <;> rename_i i <;> exact Fin.elim0 i

variable {l m n : ℕ}
structure Map (C : Complex K n) (D : Complex K m) where
  f : C.E →ₗ[K] D.E
  chain : ∀ v, D.d (f v) = f (C.d v)

namespace Map
variable {C : Complex K n} {D : Complex K m} {E : Complex K l} (p : Map C D)

theorem cycle (v : C.E) (h : C.d v = 0) : D.d (p.f v) = 0 := by rw [p.chain,h,map_zero]
def z : C.Z →ₗ[K] D.Z := C.mapZ D p.f p.cycle
def h : C.H →ₗ[K] D.H := C.map D p.f p.cycle (fun v => ⟨_,p.chain v⟩)
theorem cls (v : C.Z) : p.h (C.cls v) = D.cls (p.z v) := rfl

def comp (q : Map E C) : Map E D := ⟨p.f.comp q.f,fun v => (p.chain _).trans (congrArg p.f (q.chain v))⟩
theorem trans (q : Map E C) (v : E.H) : (p.comp q).h v = p.h (q.h v) := by
  obtain ⟨w,rfl⟩ := E.onto v
  rfl

theorem bijective (hp : Bijective p.f) : Bijective p.h := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro v hv
    obtain ⟨u,rfl⟩ := C.onto v
    obtain ⟨w,hw⟩ := (D.exact (p.z u)).mp hv
    obtain ⟨x,rfl⟩ := hp.2 w
    exact (C.exact u).mpr ⟨x,hp.1 ((p.chain _).symm.trans hw)⟩
  intro v
  obtain ⟨u,rfl⟩ := D.onto v
  obtain ⟨x,hx⟩ := hp.2 u.val
  have e : C.d x = 0 := hp.1 (by rw [← p.chain,hx,map_zero]; exact u.property)
  exact ⟨C.cls ⟨x,e⟩,congrArg D.cls (Subtype.ext hx)⟩
end Map

namespace Forms
variable {R S I : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

def lift (f : R →ₗ[K] S) : Alt.Space I R →ₗ[K] Alt.Space I S where
  toFun w := ⟨fun t => f (w.val t),fun u v i j => (congrArg f (w.property u v i j)).trans (map_neg _ _)⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => map_add f _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => map_smul f _ _

theorem onto {f : R →ₗ[K] S} (hf : Surjective f) : Surjective (lift (I := I) f) := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  exact fun w => ⟨lift g w,Subtype.ext <| funext fun t => DFunLike.congr_fun hg (w.val t)⟩

theorem faithful {f : R →ₗ[K] S} (hf : Injective f) : Injective (lift (I := I) f) :=
  fun _ _ h => Subtype.ext <| funext fun t => hf (congrArg (fun v => v.val t) h)

theorem chain (D : Cartan.Frame I R) (E : Cartan.Frame I S) (f : R →ₗ[K] S)
    (h : ∀ i x, (E i).op (f x) = f ((D i).op x)) (v : Alt.Space I R) :
    Alt.delta E (lift f v) = lift f (Alt.delta D v) := by
  apply Subtype.ext
  funext t
  induction t generalizing v with
  | nil => exact (map_zero f).symm
  | cons i t ih =>
    change (E i).op (f (v.val t)) - (Alt.delta E (lift f (Alt.insert i v))).val t =
      f ((D i).op (v.val t) - (Alt.delta D (Alt.insert i v)).val t)
    rw [h,ih,map_sub]; rfl

def delta (D : Cartan.Frame I R) (hd : ∀ i a, (D i).op (algebraMap K R a) = 0) :
    Module.End K (Alt.Space I R) where
  toFun := Alt.delta D
  map_add' _ _ := Subtype.ext (map_add (Cartan.exterior _) _ _)
  map_smul' a v := by
    change Alt.delta D (a • v) = a • Alt.delta D v
    rw [← IsScalarTower.algebraMap_smul R a,← IsScalarTower.algebraMap_smul R a]
    exact Subtype.ext (Cartan.exterior_const _ (fun i => hd i a) v.val)

def total (X : Coframe.Coordinates K R I) : Complex K 0 :=
  unmarked (delta X.frame X.base) (fun v => Subtype.ext (Cartan.square X.commute v.val))

end Forms

end SharpPeriods.AlgebraicBundleLine


end

/-! ## Relative cohomology with its position and connection -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleForms AlgebraicBundleGrowth
namespace Forms
variable {K R I : Type} [Field K] [CommRing R] [Algebra K R]
    (X : Coframe.Coordinates K R (Option I))

def directions : Cartan.Frame I R := X.frame ∘ some
def d := delta (directions X) (fun i => X.base (some i))
def t := lift (I := I) (Affine.coordinate X none)
def flow := lift (I := I) (Affine.field X none)
def ops : Weyl K 1 (Alt.Space I R) where
  x _ := t X
  d _ := flow X
  xx _ _ := rfl
  dd _ _ := rfl
  dx i j := by
    rw [ite_eq_left (Subsingleton.elim i j)]
    refine LinearMap.ext fun w => Subtype.ext <| funext fun u => ?_
    change (X.frame none).op (X.x none * w.val u) - X.x none * (X.frame none).op (w.val u) = w.val u
    rw [(X.frame _).product,X.dual,ite_eq_left rfl,one_mul,add_sub_cancel_right]

theorem commutes (w : Alt.Space I R) : d X (flow X w) = flow X (d X w) :=
  chain (directions X) (directions X) _ (fun i v => X.commute (some i) none v) w

theorem constant (a : R) (h : ∀ i, (X.frame (some i)).op a = 0) (w : Alt.Space I R) :
    d X (a • w) = a • d X w := Subtype.ext (Cartan.exterior_const _ h w.val)

theorem derivative (a : R) (v : Alt.Space I R) :
    flow X (a • v) = (X.frame none).op a • v + a • flow X v :=
  Subtype.ext <| funext fun u => (X.frame _).product a (v.val u)

def vertical : Complex K 1 where
  E := Alt.Space I R
  ops := ops X
  d := d X
  square v := Subtype.ext (Cartan.square (D := directions X) (fun i j => X.commute (some i) (some j)) v.val)
  linear s w := by
    cases s with
    | inl i => exact (constant X (X.x none) (by simp [X.dual]) w).symm
    | inr i => exact (commutes X w).symm

def split : Map (total X) (vertical X).cone where
  f := (Alt.split (I := I) (R := R)).restrictScalars K
  chain v := Prod.ext (Alt.split_delta X.frame v).symm (Subtype.ext (Alt.split_delta₂ X.frame v).symm)

theorem split_bijective [CharZero K] : Bijective (split X).h := (split X).bijective
  ⟨Alt.split_injective (Cartan.unit_two K R),Alt.split_surjective⟩

end Forms

end SharpPeriods.AlgebraicBundleLine


end

/-! ## Integral holonomy of the relative de Rham complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleForms AlgebraicBundleNode
namespace Forms
variable {K R I : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R]
    (X : Coframe.Coordinates K R (Option I)) {C : Complex K 1} (D : AlgebraicBundleForms.Model X C)
    (h : D.label (.inl 0) = none)
omit [CharZero K] in
include h in
theorem right (j : D.J) : ∃ i : I, D.label (.inr j) = some i :=
  Option.ne_none_iff_exists'.mp (fun e => Sum.inr_ne_inl (D.label.injective (e.trans h.symm)))

def order : D.J ≃ I := Equiv.ofBijective (fun j => (right X D h j).choose) (by
  constructor
  · intro a b eq
    exact Sum.inr_injective (D.label.injective ((right X D h a).choose_spec.trans
      ((congrArg some eq).trans (right X D h b).choose_spec.symm)))
  intro v
  obtain ⟨i|i,hi⟩ := D.label.surjective (some v)
  · rw [Subsingleton.elim i 0,h] at hi
    cases hi
  exact ⟨i,Option.some.inj ((right X D h i).choose_spec.symm.trans hi)⟩)

omit [CharZero K] in
theorem eqn (i) : D.label (.inr ((order X D h).symm i)) = some i :=
  (right X D h _).choose_spec.trans (congrArg some ((order X D h).apply_symm_apply i))

def code := D.code.trans ((Alt.change (R := R) (order X D h).symm).restrictScalars K)
def mapping : Map C (vertical X) where
  f := (code X D h).toLinearMap
  chain v := by
    change _ = Alt.change (order X D h).symm (D.code (C.d v))
    rw [D.delta]
    apply Subtype.ext
    change _ = Alt.pull _ (Cartan.exterior _ _)
    rw [Alt.differential]
    have he : (fun j => X.frame (D.label (.inr j))) ∘ (order X D h).symm = directions X :=
      funext fun i => congrArg _ (eqn X D h i)
    rw [he]; rfl

omit [CharZero K] in
include D h in
theorem translate (hc : Regular C.op) : Regular (vertical X).op := by
  let f := mapping X D h
  apply hc.image f.h _ (f.bijective (code X D h).bijective).2
  intro s
  apply AlgebraicBundlePush.Complex.equivariant
  intro v
  rcases s with i|i
  · change _ = Alt.change _ (D.code (C.ops.x i v))
    rw [D.x,Subsingleton.elim i 0,h]; rfl
  change _ = Alt.change _ (D.code (C.ops.d i v))
  rw [D.d,Subsingleton.elim i 0,h]; rfl

theorem finish (m : ℕ) (C : Complex K (1+m)) (B : AlgebraicBundleForms.Model X C)
    (hb : B.label (.inl (skip 1 m 0)) = none) (hc : Regular C.op) : Regular (vertical X).op := by
  induction m with
  | zero => exact translate X B hb hc
  | succ m ih => exact ih C.cone B.step hb ⟨SpecializationImage.projection C hc.criterion,C.projection hc.holonomic⟩
end Forms

namespace Sheet
variable {K R I : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R] [Fintype I]
    (X : Sheet K R (Option I))
theorem projection : Regular (Forms.vertical X.frame).op := by
  let f : Fin 1 ↪ Option I := ⟨fun _ => none,fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨m,e,he⟩ := AlgebraicBundleNode.order f
  have hg : e.symm (skip 1 m 0) = none := by rw [← he,e.symm_apply_apply]; rfl
  have w := X.regular e.symm
  let B := AlgebraicBundleForms.start X.frame e.symm
  exact Forms.finish _ m _ B hg ⟨SpecializationImage.initial _ w.criterion,
    AlgebraicBundlePush.Complex.of_terms _ w.holonomic⟩
end Sheet

end SharpPeriods.AlgebraicBundleLine
