module

public import PeriodAlgebraicBundleUnion

@[expose] public section

/-! # Testing a semilinear map over a common coefficient ring -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open scoped TensorProduct
variable {L R S T : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
    [Algebra R L] [Algebra S L] [Algebra T L] {V W X : Type}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [Module R V] [Module S W] [Module T X]

variable (L R V)
abbrev over_ := L ⊗[R] V
abbrev unit (x : V) := (1:L) ⊗ₜ[R] x
variable {V}
theorem scalar (a : R) (x : V) : unit L R V (a • x) = algebraMap R L a • unit L R V x := by
  rw [unit,unit,TensorProduct.smul_tmul',smul_eq_mul,← Algebra.smul_def,← TensorProduct.smul_tmul]
variable (S) (f : V → W)
/-- Both coefficient rings map to L. The test commutes with evaluation on simple tensors. -/
def Good := ∃ e : over_ L R V ≃ₗ[L] over_ L S W,∀x, e (unit L R V x)=unit L S W (f x)
variable {R S f} (p : R →+* S)
abbrev Agrees := ∀a,algebraMap S L (p a)=algebraMap R L a
def Extend (f : V →ₛₗ[p] W) (h : Agrees L p) :
    over_ L R V →ₗ[L] over_ L S W := by
  let v : V →ₗ[R] over_ L S W := {
    toFun := fun x => unit L S W (f x)
    map_add' := by intros;rw [map_add];exact TensorProduct.tmul_add ..
    map_smul' := by
      intro a x
      rw [map_smulₛₗ,scalar,h,IsScalarTower.algebraMap_smul]
      rfl }
  exact TensorProduct.AlgebraTensorModule.lift (LinearMap.id.smulRight v)
theorem extend_unit (f : V →ₛₗ[p] W) (h : Agrees L p) (x) :
    Extend L p f h (unit L R V x)=unit L S W (f x) := by
  simp [Extend,unit]

theorem extends_eq {Y : Type} [AddCommGroup Y] [Module L Y]
    {a b : over_ L R V →ₗ[L] Y} (h : ∀x,a (unit L R V x)=b (unit L R V x)) : a=b := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul z x =>
    have e : z ⊗ₜ[R] x = z • unit L R V x := by rw [unit,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,h]
variable {L}
theorem criterion {g : over_ L R V →ₗ[L] over_ L S W}
    (h : ∀x,g (unit L R V x)=unit L S W (f x)) : Good L R S f ↔ Bijective g := by
  refine ⟨fun ⟨e,he⟩ => ?_,fun b => ⟨LinearEquiv.ofBijective _ b,h⟩⟩
  rw [extends_eq L (a:=g) (b:=e.toLinearMap) fun x => (h x).trans (he x).symm]
  exact e.bijective

theorem Good.comp {g : W → X} (hf : Good L R S f) (hg : Good L S T g) : Good L R T (g ∘ f) := by
  obtain ⟨v,hv⟩ := hf
  obtain ⟨w,hw⟩ := hg
  exact ⟨v.trans w,fun x => (congrArg w (hv x)).trans (hw _)⟩
theorem Good.cancel {g : W → X} (h : Good L R T (g ∘ f)) (hg : Good L S T g) : Good L R S f := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := hg
  exact ⟨v.trans w.symm,fun x => w.symm_apply_eq.mpr ((hv x).trans (hw _).symm)⟩
theorem standard {Y : Type} [AddCommGroup Y] [Module R Y] (f : V →ₗ[R] Y) :
    Good L R R f ↔ Bijective (f.baseChange L) := criterion fun _ => rfl
theorem of_iso {Y : Type} [AddCommGroup Y] [Module R Y] (f : V →ₗ[R] Y) (h : Bijective f) : Good L R R f :=
  ⟨LinearEquiv.baseChange R L _ _ (LinearEquiv.ofBijective _ h),fun _ => rfl⟩

end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Exact triangles after flat base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open scoped TensorProduct
variable {L R S T : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
    [Algebra R L] [Algebra S L] [Algebra T L] {V W X : Type}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [Module R V] [Module S W] [Module T X]

open AlgebraicBundleLine
/-- Exactness as a cyclic sequence, before and after extending the scalars. -/
structure Loop {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : A → B) (q : B → C) (r : C → A) : Prop where
  pq : Exact p q
  qr : Exact q r
  rp : Exact r p
variable {A B C D E F : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
theorem Loop.turn {p : A → B} {q : B → C} {r : C → A} (h : Loop p q r) : Loop q r p := ⟨h.qr,h.rp,h.pq⟩
section Rise
variable [Module R A] [Module R B] [Module R C] [Module S D] [Module S E] [Module S F]
  (L) {a:A →ₗ[R] B} {b:B →ₗ[R] C} {c:C →ₗ[R] A} {d:D →ₗ[S] E} {e:E →ₗ[S] F} {f:F →ₗ[S] D}

theorem Loop.lift [Module.Flat R L] (h : Loop a b c) :
    Loop (a.baseChange L) (b.baseChange L) (c.baseChange L) :=
  ⟨Module.Flat.lTensor_exact L h.pq,Module.Flat.lTensor_exact L h.qr,Module.Flat.lTensor_exact L h.rp⟩
variable {p : R →+* S} (v : Agrees L p) (g : A →ₛₗ[p] D) (k : B →ₛₗ[p] E) (l : C →ₛₗ[p] F)
theorem square (h : ∀x,k (a x)=d (g x)) (x) :
    Extend L p k v ((a.baseChange L) x)=(d.baseChange L) (Extend L p g v x) := by
  let s := (Extend L p k v).comp (a.baseChange L)
  let t := (d.baseChange L).comp (Extend L p g v)
  have hs : s=t := by
    apply extends_eq
    intro z
    exact (extend_unit L p k v (a z)).trans ((congrArg (unit L S E) (h z)).trans
      (congrArg (d.baseChange L) (extend_unit L p g v z).symm))
  exact DFunLike.congr_fun hs x
include v in
theorem step [Algebra ℂ L] [Module.Flat R L] [Module.Flat S L] (h : Loop a b c) (i : Loop d e f)
    (ha : ∀ x, k (a x) = d (g x)) (hb : ∀ x, l (b x) = e (k x)) (hc : ∀ x, g (c x) = f (l x))
    (hg : Good L R S g) (hk : Good L R S k) : Good L R S l := by
  have take {P Q U : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup U]
      [Module L P] [Module L Q] [Module L U] [Module ℂ P] [Module ℂ Q] [Module ℂ U]
      [IsScalarTower ℂ L P] [IsScalarTower ℂ L Q] [IsScalarTower ℂ L U]
      {m:P →ₗ[L] Q} {n:Q →ₗ[L] U} {o:U →ₗ[L] P} (z : Loop m n o) :
      Triangle (m.restrictScalars ℂ) (n.restrictScalars ℂ) (o.restrictScalars ℂ) :=
    by
      constructor <;> symm <;> apply LinearMap.exact_iff.mp
      · exact z.pq
      · exact z.qr
      exact z.rp
  apply (criterion (extend_unit L p l v)).mpr
  exact (take (h.lift L)).last (take (i.lift L)) ((Extend L p g v).restrictScalars ℂ)
    ((Extend L p k v).restrictScalars ℂ) ((Extend L p l v).restrictScalars ℂ)
    (square L v g k ha) (square L v k l hb) (square L v l g hc)
    ((criterion (extend_unit L p g v)).mp hg) ((criterion (extend_unit L p k v)).mp hk)
end Rise

end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Complexes with a linear scalar action and a semilinear comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleCut (Action Semi)
variable {L R S T : Type} [CommRing L] [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
   [CommRing T] [Algebra ℂ T] [Algebra R L] [Algebra S L] [Algebra T L]

variable (R)
structure Data where
  C : System
  act : Action R C.E
  diff : ∀b x,C.d (act b x) = act b (C.d x)
variable {R}
namespace Data
variable (X : Data R)
abbrev times (b : R) : Map X.C X.C := ⟨X.act b,X.diff b⟩
def action : R →ₐ[ℂ] Module.End ℂ X.C.H where
  toFun b := (X.times b).h
  map_one' := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := X.C.onto x
    exact congrArg X.C.cls (Subtype.ext (DFunLike.congr_fun (map_one X.act) v.val))
  map_mul' b t := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := X.C.onto x
    exact congrArg X.C.cls (Subtype.ext (DFunLike.congr_fun (map_mul X.act b t) v.val))
  map_zero' := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := X.C.onto x
    have e : (X.times 0).z v = 0 := Subtype.ext (DFunLike.congr_fun (map_zero X.act) v.val)
    rw [Map.cls,e,map_zero];rfl
  map_add' b t := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := X.C.onto x
    have e : (X.times (b+t)).z v = (X.times b).z v + (X.times t).z v :=
      Subtype.ext (DFunLike.congr_fun (map_add X.act b t) v.val)
    rw [Map.cls,e,map_add];rfl
  commutes' c := by
    apply LinearMap.ext;intro x
    obtain ⟨v,rfl⟩ := X.C.onto x
    have e : (X.times (algebraMap ℂ R c)).z v = c • v := Subtype.ext (DFunLike.congr_fun (X.act.commutes c) v.val)
    rw [Map.cls,e,map_smul];rfl

def H := X.C.H
instance : AddCommGroup X.H := inferInstanceAs (AddCommGroup X.C.H)
instance : Module R X.H := Module.compHom X.C.H X.action.toRingHom
def arrow {p : R →ₐ[ℂ] S} (Y : Data S) (f : X.C.H →ₗ[ℂ] Y.C.H) (h : Semi X.action Y.action p f) :
    X.H →ₛₗ[p.toRingHom] Y.H where
  toFun := f
  map_add' := map_add f
  map_smul' := h
variable (Y : Data S) (p : R →ₐ[ℂ] S) (f : Map X.C Y.C)
abbrev Linear := Semi X.act Y.act p f.f
theorem lifts (h : X.Linear Y p f) : Semi X.action Y.action p f.h := by
  intro b z
  obtain ⟨t,rfl⟩ := X.C.onto z
  exact congrArg Y.C.cls (Subtype.ext (h b t.val))
abbrev map (h : X.Linear Y p f) := X.arrow Y f.h (X.lifts Y p f h)
def Test (L : Type) [CommRing L] [Algebra R L] [Algebra S L] := Good L R S (show X.H → Y.H from f.h)
theorem strong (Z : Data R) (a : Map X.C Z.C) (h : X.Linear Z (AlgHom.id ℂ R) a)
    (q : Bijective a.h) : X.Test Z a L :=
  of_iso (X.map Z _ a h) q
theorem composition (Z : Data T) (g : Map Y.C Z.C) (h : X.Test Y f L) (t : Y.Test Z g L) :
    X.Test Z (g.comp f) L := by
  have he : ⇑(g.comp f).h=⇑g.h ∘ ⇑f.h := funext fun x => by obtain ⟨v,rfl⟩ := X.C.onto x;rfl
  unfold Test;rw [he];exact h.comp t
end Data
end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Semilinearity of the cone comparison and its connecting morphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleCut (Action Semi)
variable {L R S T : Type} [CommRing L] [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
   [CommRing T] [Algebra ℂ T] [Algebra R L] [Algebra S L] [Algebra T L]

namespace Data
variable {X Y : Data R} {Z W : Data S} (a : Map X.C Y.C) (b : Map Z.C W.C)
abbrev Compatible := X.Linear Y (AlgHom.id ℂ R) a
variable (ha : Compatible a)
def both : Action R (X.C.E × Y.C.E) where
  toFun x := (X.act x).prodMap (Y.act x)
  map_mul' x y := LinearMap.ext fun z => Prod.ext (DFunLike.congr_fun (map_mul X.act x y) z.1)
    (DFunLike.congr_fun (map_mul Y.act x y) z.2)
  map_add' x y := LinearMap.ext fun z => Prod.ext (DFunLike.congr_fun (map_add X.act x y) z.1)
    (DFunLike.congr_fun (map_add Y.act x y) z.2)
  map_one' := by rw [map_one,map_one];rfl
  map_zero' := by rw [map_zero,map_zero];rfl
  commutes' c := by rw [AlgHom.commutes,AlgHom.commutes];rfl

abbrev cone : Data R where
  C := a.cone
  act := both (X:=X) (Y:=Y)
  diff u x := by
    refine Prod.ext (X.diff u x.1) (show a.f (X.act u x.1)-Y.C.d (Y.act u x.2) =
      Y.act u (a.f x.1-Y.C.d x.2) from ?_)
    rw [ha u,Y.diff,map_sub];rfl

abbrev project : (cone a ha).H →ₗ[R] X.H := (cone a ha).map X (AlgHom.id ℂ R) a.proj (fun _ _ => rfl)
theorem row : Semi Y.action (cone a ha).action (AlgHom.id ℂ R) a.insert := by
  intro u x
  obtain ⟨v,rfl⟩ := Y.C.onto x
  exact congrArg a.cone.cls (Subtype.ext (Prod.ext (map_zero (X.act u)).symm rfl))
abbrev insert_ : Y.H →ₗ[R] (cone a ha).H := Y.arrow (cone a ha) a.insert (row a ha)
theorem loop : Loop (X.map Y _ a ha) (insert_ a ha) (project a ha) :=
  ⟨(show Exact a.h a.insert from LinearMap.exact_iff.mpr a.triangle.ab.symm),(show Exact a.insert a.project from LinearMap.exact_iff.mpr a.triangle.bc.symm),
    (show Exact a.project a.h from LinearMap.exact_iff.mpr a.triangle.ca.symm)⟩
variable (hb : Compatible b) {p : R →ₐ[ℂ] S} {f : Map X.C Z.C} {g : Map Y.C W.C}
  (u : a.Commutes b f g) (hf : X.Linear Z p f) (hg : Y.Linear W p g)
include hf hg in
theorem paired : (cone a ha).Linear (cone b hb) p u.cone := fun c x => Prod.ext (hf c x.1) (hg c x.2)
variable [Algebra ℂ L] [Module.Flat R L] [Module.Flat S L] (e : Agrees L p.toRingHom)
include e hf hg
theorem relative (h : X.Test Z f L) (j : Y.Test W g L) :
    (cone a ha).Test (cone b hb) u.cone L :=
  step L e (X.map Z p f hf) (Y.map W p g hg) ((cone a ha).map _ p _ (paired a b ha hb u hf hg))
    (loop a ha) (loop b hb) u.classes u.insert u.project h j
theorem source (h : Y.Test W g L) (j : (cone a ha).Test (cone b hb) u.cone L) : X.Test Z f L :=
  step L e (Y.map W p g hg) ((cone a ha).map _ p _ (paired a b ha hb u hf hg)) (X.map Z p f hf)
    (loop a ha).turn (loop b hb).turn u.insert u.project u.classes h j
end Data
end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Comparison by compatible exact Mayer–Vietoris squares -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleCut (Action Semi)
variable {L R S T : Type} [CommRing L] [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
   [CommRing T] [Algebra ℂ T] [Algebra R L] [Algebra S L] [Algebra T L]

namespace Data
variable {A B C D : Data R} {A' B' C' D' : Data S} {τ : R →ₐ[ℂ] S}
    {f : Map A.C B.C} {g : Map C.C D.C} {p : Map A.C C.C} {q : Map B.C D.C}
    {f' : Map A'.C B'.C} {g' : Map C'.C D'.C} {p' : Map A'.C C'.C} {q' : Map B'.C D'.C}
    {a : Map A.C A'.C} {b : Map B.C B'.C} {c : Map C.C C'.C} {d : Map D.C D'.C}
theorem change (u : f.Commutes f' a b) (r : Compatible f) (s : Compatible f')
    (i : Bijective f.h) (j : Bijective f'.h) (h : B.Test B' b L) : A.Test A' a L := by
  have e : (show A.H → B'.H from ⇑f'.h ∘ ⇑a.h) = ⇑b.h ∘ ⇑f.h := funext fun x => (u.classes x).symm
  unfold Test
  apply Good.cancel _ (A'.strong B' f' s j)
  exact (congrArg (fun y : A.H → B'.H => Good L R S y) e).mpr (Good.comp (W:=B.H) (A.strong B f r i) h)

variable [Algebra ℂ L] [Module.Flat R L] [Module.Flat S L] (e : Agrees L τ.toRingHom)
include e in
theorem cube (s : Map.Commutes f g p q) (t : Map.Commutes f' g' p' q')
    (u : Map.Commutes f f' a b) (v : Map.Commutes g g' c d)
    (w : Map.Commutes p p' a c) (z : Map.Commutes q q' b d)
    (hf : Compatible f) (hg : Compatible g) (hp : Compatible p) (hq : Compatible q)
    (hf' : Compatible f') (hg' : Compatible g') (hp' : Compatible p') (hq' : Compatible q')
    (ha : A.Linear A' τ a) (hb : B.Linear B' τ b) (hc : C.Linear C' τ c) (hd : D.Linear D' τ d)
    (i : Bijective s.mv.h) (j : Bijective t.mv.h)
    (l : B.Test B' b L) (m : C.Test C' c L) (n : D.Test D' d L) : A.Test A' a L :=
  source _ _ hf hf' u ha hb e l
    (change (A:=cone f hf) (B:=cone g hg) (A':=cone f' hf') (B':=cone g' hg')
      (show Map.Commutes s.cone t.cone u.cone v.cone from fun x => Prod.ext (w x.1) (z x.2))
      (paired _ _ hf hg s hp hq) (paired _ _ hf' hg' t hp' hq')
      (s.excision i) (t.excision j) (relative _ _ hg hg' v hc hd e m n))
end Data

end SharpPeriods.AlgebraicBundleSaturated
