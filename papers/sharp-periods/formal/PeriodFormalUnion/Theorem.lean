module

public import PeriodFormalComparison.Injective
public import PeriodFormalUnion.Support

@[expose] public section

/-!
# Geometric origin for a binary union
-/

namespace SharpPeriods.FormalUnion

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Exactness in the completed total complexes
-/

section Complex

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} (A B C D : Covering m K)

structure Square where
  a : Hom A B
  b : Hom A C
  c : Hom B D
  d : Hom C D
  comm : c.comp a = d.comp b
  exact : ∀ n i, Exact (a.cell n i) (b.cell n i) (c.cell n i) (d.cell n i)

variable {A B C D}

theorem truncation (a : Hom A B) (k : ℕ) (x : A.cochains.Cochain) :
    a.total (FormalComparison.select A k x) = FormalComparison.select B k (a.total x) := by
  funext n i
  rw [Hom.total_apply]
  unfold FormalComparison.select
  split
  · rfl
  · exact map_zero _

namespace Square

variable (S : Square A B C D)

theorem commutes (x : A.cochains.Cochain) : S.c.total (S.a.total x) = S.d.total (S.b.total x) := by
  rw [← Hom.total_comp,← Hom.total_comp,S.comm]

theorem exactness : Exact S.a.total S.b.total S.c.total S.d.total where
  detects x h g := funext fun n => funext fun i =>
    (S.exact n i).detects _ (congrFun (congrFun h n) i) (congrFun (congrFun g n) i)
  glues x y h := by
    choose z hz hv using fun n i => (S.exact n i).glues (x n i) (y n i) (congrFun (congrFun h n) i)
    exact ⟨z,funext fun n => funext fun i => hz n i,funext fun n => funext fun i => hv n i⟩
  onto z := by
    choose x y h using fun n i => (S.exact n i).onto (z n i)
    exact ⟨x,y,funext fun n => funext fun i => h n i⟩

theorem unique {x y : A.cochains.Cochain} (h : S.a.total x = S.a.total y) (g : S.b.total x = S.b.total y) : x = y :=
  sub_eq_zero.mp (S.exactness.detects _ (by rw [map_sub,h,sub_self]) (by rw [map_sub,g,sub_self]))

end Square

end Complex

/-!
## Homogeneous gluing and lifting
-/

section Graded

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B C D : Covering m K}

namespace Square

variable (S : Square A B C D)

theorem glue {k : ℕ} {x : B.cochains.Cochain} {y : C.cochains.Cochain}
    (hx : x ∈ B.cochains.grade k) (hy : y ∈ C.cochains.grade k) (he : S.c.total x = S.d.total y) :
    ∃ z ∈ A.cochains.grade k, S.a.total z = x ∧ S.b.total z = y := by
  obtain ⟨z,h,g⟩ := S.exactness.glues x y he
  refine ⟨z,fun n i hn => (S.exact n i).detects _ ?_ ?_,h,g⟩
  · exact (congrFun (congrFun h n) i).trans (hx _ _ hn)
  · exact (congrFun (congrFun g n) i).trans (hy _ _ hn)

theorem lift {k : ℕ} {z : D.cochains.Cochain} (hz : z ∈ D.cochains.grade k) :
    ∃ x ∈ B.cochains.grade k, ∃ y ∈ C.cochains.grade k, S.c.total x - S.d.total y = z := by
  obtain ⟨x,y,h⟩ := S.exactness.onto z
  refine ⟨_,FormalComparison.selected B k x,_,FormalComparison.selected C k y,?_⟩
  rw [truncation,truncation]
  funext n i
  simp only [Pi.sub_apply,FormalComparison.select]
  split
  · exact congrFun (congrFun h n) i
  · rw [sub_self,hz n i (by assumption)]

theorem class_zero (k : ℕ) (x : A.cochains.cycles k) :
    A.cochains.classOf k x = 0 ↔ x.val ∈ A.cochains.boundaries k := by
  rw [← (A.cochains.classOf k).map_zero,A.cochains.same,Submodule.coe_zero,sub_zero]

end Square

end Graded

/-!
## Graph of the connecting morphism
-/

section Graph

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B C D : Covering m K}

namespace Square

variable (S : Square A B C D)

variable (k : ℕ)

def graph : Submodule K (A.cochains.Cohomology (k+1) × D.cochains.Cohomology k) where
  carrier := {z | ∃ (a : A.cochains.cycles (k+1)) (d : D.cochains.cycles k)
    (b : B.cochains.grade k) (c : C.cochains.grade k),
    S.a.total a.val = B.cochains.D b.val ∧ S.b.total a.val = C.cochains.D c.val ∧
    d.val = S.c.total b.val - S.d.total c.val ∧
    A.cochains.classOf (k+1) a = z.1 ∧ D.cochains.classOf k d = z.2}
  zero_mem' := ⟨0,0,0,0,by simp⟩
  add_mem' := by
    rintro u v ⟨a,d,b,c,h,g,p,q,r⟩ ⟨a',d',b',c',h',g',p',q',r'⟩
    refine ⟨a+a',d+d',b+b',c+c',?_⟩
    simp only [Submodule.coe_add,map_add,h,h',g,g',p,p',q,q',r',r,Prod.fst_add,Prod.snd_add,true_and,and_true]
    abel
  smul_mem' := by
    rintro t u ⟨a,d,b,c,h,g,p,q,r⟩
    refine ⟨t • a,t • d,t • b,t • c,?_⟩
    simp only [Submodule.coe_smul,map_smul,h,g,p,q,r,smul_sub,Prod.smul_fst,Prod.smul_snd,and_self]

def into := (S.a.induced k).prod (S.b.induced k)

def overlap := ((S.c.induced k).comp (LinearMap.fst K _ _)) - ((S.d.induced k).comp (LinearMap.snd K _ _))

theorem base : Function.Injective (S.into 0) := by
  refine LinearMap.ker_eq_bot.mp (le_antisymm (fun x hx => ?_) bot_le)
  obtain ⟨a,rfl⟩ := A.cochains.surj 0 x
  apply (class_zero 0 a).mpr
  exact S.exactness.detects a.val
    ((class_zero 0 (S.a.cycles 0 a)).mp (congrArg Prod.fst hx))
    ((class_zero 0 (S.b.cycles 0 a)).mp (congrArg Prod.snd hx))

theorem from_cycle (d : D.cochains.cycles k) : ∃ x, (x,D.cochains.classOf k d) ∈ S.graph k := by
  obtain ⟨b,hb,c,hc,he⟩ := S.lift d.2.1
  have hd : S.c.total (B.cochains.D b) = S.d.total (C.cochains.D c) := by
    rw [Hom.total_D,Hom.total_D,← sub_eq_zero,← map_sub,he]
    exact d.2.2
  obtain ⟨a,ha,h,g⟩ := S.glue (B.cochains.raises hb) (C.cochains.raises hc) hd
  have hh : A.cochains.D a = 0 := S.exactness.detects _
    (by rw [Hom.total_D,h,B.cochains.squared B.cancel]) (by rw [Hom.total_D,g,C.cochains.squared C.cancel])
  exact ⟨_,⟨a,ha,hh⟩,d,⟨b,hb⟩,⟨c,hc⟩,h,g,he.symm,rfl,rfl⟩

end Square

end Graph

/-!
## Independence of choices in the connecting morphism
-/

section Indep

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B C D : Covering m K}

namespace Square

variable (S : Square A B C D)

/-- Correct the two representatives by local coboundaries to make
them coincide on the intersection. -/
theorem synchronize {k : ℕ} {b : B.cochains.Cochain} {c : C.cochains.Cochain}
    (hb : b ∈ B.cochains.grade k) (hc : c ∈ C.cochains.grade k)
    (h : S.c.total b-S.d.total c ∈ D.cochains.boundaries k) :
    ∃ a ∈ A.cochains.grade k, b-S.a.total a ∈ B.cochains.boundaries k ∧ c-S.b.total a ∈ C.cochains.boundaries k := by
  cases k with
  | zero =>
    obtain ⟨a,ha,h₁,h₂⟩ := S.glue hb hc (sub_eq_zero.mp h)
    exact ⟨a,ha,sub_eq_zero.mpr h₁.symm,sub_eq_zero.mpr h₂.symm⟩
  | succ k =>
    obtain ⟨w,hw,he⟩ := h
    obtain ⟨x,hx,y,hy,hh⟩ := S.lift hw
    have ht : S.c.total (b-B.cochains.D x) = S.d.total (c-C.cochains.D y) := by
      rw [map_sub,map_sub,Hom.total_D,Hom.total_D,sub_eq_sub_iff_sub_eq_sub,← map_sub,hh]
      exact he.symm
    obtain ⟨a,ha,h₁,h₂⟩ := S.glue ((B.cochains.grade _).sub_mem hb (B.cochains.raises hx))
      ((C.cochains.grade _).sub_mem hc (C.cochains.raises hy)) ht
    refine ⟨a,ha,⟨x,hx,?_⟩,⟨y,hy,?_⟩⟩
    · rw [h₁,sub_sub_cancel]
    · rw [h₂,sub_sub_cancel]

theorem equal_d {k : ℕ} {x y : A.cochains.Cochain} (h : x-y ∈ A.cochains.boundaries k) :
    A.cochains.D x = A.cochains.D y := by
  rw [← sub_eq_zero,← map_sub]
  exact (A.cochains.complex A.cancel k h).2

variable (k : ℕ)

theorem functional {x : A.cochains.Cohomology (k+1)} (h : (x,0) ∈ S.graph k) : x = 0 := by
  obtain ⟨a,d,b,c,ha,hb,hd,hx,hy⟩ := h
  have hp := (class_zero k d).mp hy
  rw [hd] at hp
  obtain ⟨v,hv,he,hg⟩ := S.synchronize b.2 c.2 hp
  have hu : a.val = A.cochains.D v := S.unique
    (by rw [ha,Hom.total_D,equal_d he]) (by rw [hb,Hom.total_D,equal_d hg])
  exact hx.symm.trans ((class_zero _ _).mpr ⟨v,hv,hu.symm⟩)

def source := (LinearMap.snd K _ _).comp (S.graph k).subtype

theorem bijective : Function.Bijective (S.source k) := by
  constructor
  · rintro ⟨⟨x,u⟩,h⟩ ⟨⟨y,v⟩,g⟩ (he : u=v)
    subst v
    refine Subtype.ext (Prod.ext (sub_eq_zero.mp (S.functional k ?_)) rfl)
    have hf := (S.graph k).sub_mem h g
    change (x-y,u-u) ∈ S.graph k at hf
    rwa [sub_self] at hf
  intro x
  obtain ⟨d,rfl⟩ := D.cochains.surj k x
  obtain ⟨y,hy⟩ := S.from_cycle k d
  exact ⟨⟨_,hy⟩,rfl⟩

def delta : D.cochains.Cohomology k →ₗ[K] A.cochains.Cohomology (k+1) :=
  (LinearMap.fst K _ _).comp ((S.graph k).subtype.comp (LinearEquiv.ofBijective _ (S.bijective k)).symm.toLinearMap)

theorem delta_iff (x y) : S.delta k y = x ↔ (x,y) ∈ S.graph k := by
  let e := LinearEquiv.ofBijective _ (S.bijective k)
  constructor
  · intro h
    rw [← show (e.symm y).val = (x,y) from Prod.ext h (e.apply_symm_apply y)]
    exact (e.symm y).prop
  intro h
  have he : e.symm y = ⟨(x,y),h⟩ := e.symm_apply_eq.mpr rfl
  exact congrArg (fun t => t.val.1) he

end Square

end Indep

/-!
## Exactness at the completed union
-/

section Kernel

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B C D : Covering m K}

namespace Square

variable (S : Square A B C D)

variable (k : ℕ)

theorem exact_union : (S.into (k+1)).ker = (S.delta k).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,rfl⟩ := A.cochains.surj (k+1) x
    obtain ⟨b,hb,he⟩ := (class_zero _ (S.a.cycles _ a)).mp (congrArg Prod.fst hx)
    obtain ⟨c,hc,hg⟩ := (class_zero _ (S.b.cycles _ a)).mp (congrArg Prod.snd hx)
    change B.cochains.D b = S.a.total a.val at he
    change C.cochains.D c = S.b.total a.val at hg
    have hz : S.c.total b - S.d.total c ∈ D.cochains.cycles k := by
      refine ⟨(D.cochains.grade k).sub_mem (S.c.graded k hb) (S.d.graded k hc),?_⟩
      change D.cochains.D (S.c.total b - S.d.total c) = 0
      rw [map_sub,← Hom.total_D,← Hom.total_D,he,hg,S.commutes,sub_self]
    let d : D.cochains.cycles k := ⟨_,hz⟩
    refine ⟨D.cochains.classOf k d,(S.delta_iff k _ _).mpr ?_⟩
    exact ⟨a,d,⟨b,hb⟩,⟨c,hc⟩,he.symm,hg.symm,rfl,rfl,rfl⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,d,b,c,h,g,_,ha,_⟩ := (S.delta_iff k (S.delta k x) x).mp rfl
  change A.cochains.classOf _ a = S.delta k x at ha
  rw [← ha]
  exact Prod.ext ((class_zero _ (S.a.cycles _ a)).mpr ⟨b,b.prop,h.symm⟩)
    ((class_zero _ (S.b.cycles _ a)).mpr ⟨c,c.prop,g.symm⟩)

end Square

end Kernel

/-!
## The full Mayer–Vietoris sequence
-/

section Exact

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B C D : Covering m K}

namespace Square

variable (S : Square A B C D)

variable (k : ℕ)

theorem overlap_classes (b : B.cochains.cycles k) (c : C.cochains.cycles k) :
    S.overlap k (B.cochains.classOf k b,C.cochains.classOf k c) = D.cochains.classOf k (S.c.cycles k b-S.d.cycles k c) :=
  (map_sub (D.cochains.classOf k) (S.c.cycles k b) (S.d.cycles k c)).symm

theorem exact_pair : (S.overlap k).ker = (S.into k).range := by
  apply le_antisymm
  · rintro ⟨x,y⟩ h
    obtain ⟨b,rfl⟩ := B.cochains.surj k x
    obtain ⟨c,rfl⟩ := C.cochains.surj k y
    rw [LinearMap.mem_ker,S.overlap_classes,class_zero] at h
    obtain ⟨v,hv,hb,hc⟩ := S.synchronize b.2.1 c.2.1 h
    have he : A.cochains.D v = 0 := S.exactness.detects _
      (by rw [Hom.total_D,← equal_d hb]; exact b.2.2) (by rw [Hom.total_D,← equal_d hc]; exact c.2.2)
    let a : A.cochains.cycles k := ⟨v,hv,he⟩
    refine ⟨A.cochains.classOf k a,Prod.ext ?_ ?_⟩
    · exact ((B.cochains.same k (u := b) (v := S.a.cycles k a)).mpr hb).symm
    · exact ((C.cochains.same k (u := c) (v := S.b.cycles k a)).mpr hc).symm
  rintro _ ⟨x,rfl⟩
  change S.c.induced k (S.a.induced k x) - S.d.induced k (S.b.induced k x) = 0
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply,← Hom.comp_induced,← Hom.comp_induced,S.comm,sub_self]

theorem exact_inter : (S.delta k).ker = (S.overlap k).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,d,b,c,hb,hc,hd,ha,he⟩ := (S.delta_iff k 0 x).mp hx
    obtain ⟨v,hv,h⟩ := (class_zero _ a).mp ha
    let y : B.cochains.cycles k := ⟨b.1-S.a.total v,(B.cochains.grade k).sub_mem b.2 (S.a.graded k hv),
      show B.cochains.D (b.1-S.a.total v) = 0 by rw [map_sub,← Hom.total_D,h,hb,sub_self]⟩
    let z : C.cochains.cycles k := ⟨c.1-S.b.total v,(C.cochains.grade k).sub_mem c.2 (S.b.graded k hv),
      show C.cochains.D (c.1-S.b.total v) = 0 by rw [map_sub,← Hom.total_D,h,hc,sub_self]⟩
    have hu : S.c.cycles k y - S.d.cycles k z = d := by
      apply Subtype.ext
      change S.c.total (b.1-S.a.total v) - S.d.total (c.1-S.b.total v) = d.val
      rw [map_sub,map_sub,S.commutes,hd]
      abel
    exact ⟨(_, _),(S.overlap_classes k y z).trans ((congrArg _ hu).trans he)⟩
  rintro _ ⟨⟨x,y⟩,rfl⟩
  obtain ⟨b,rfl⟩ := B.cochains.surj k x
  obtain ⟨c,rfl⟩ := C.cochains.surj k y
  rw [LinearMap.mem_ker,S.delta_iff,S.overlap_classes]
  refine ⟨0,_,⟨_,b.2.1⟩,⟨_,c.2.1⟩,?_,?_,rfl,map_zero _,rfl⟩
  · exact (map_zero _).trans (show B.cochains.D b.val = 0 from b.2.2).symm
  · exact (map_zero _).trans (show C.cochains.D c.val = 0 from c.2.2).symm

end Square

end Exact

/-!
## The connecting morphism commutes with all compatible vector fields
-/

section Horizontal

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B C D : Covering m K}

namespace Square

variable (S : Square A B C D)

open FormalConnection
variable {τ : Derivation ℂ K K}
  (F : Vector τ A) (G : Vector τ B) (H : Vector τ C) (I : Vector τ D)

def Along (a : Hom A B) := ∀ x, G.total (a.total x) = a.total (F.total x)

theorem horizontal (ha : Along F G S.a) (hb : Along F H S.b)
    (hc : Along G I S.c) (hd : Along H I S.d) (k : ℕ) (z : D.cochains.Cohomology k) :
    S.delta k (I.induced k z) = F.induced (k+1) (S.delta k z) := by
  obtain ⟨x,y,b,c,h,g,p,q,r⟩ := (S.delta_iff k (S.delta k z) z).mp rfl
  apply (S.delta_iff k _ _).mpr
  refine ⟨F.cycles _ x,I.cycles _ y,⟨_,G.graded b.2⟩,⟨_,H.graded c.2⟩,?_,?_,?_,?_,?_⟩
  · change S.a.total (F.total x.val) = B.cochains.D (G.total b.val)
    rw [← ha,h,G.total_D]
  · change S.b.total (F.total x.val) = C.cochains.D (H.total c.val)
    rw [← hb,g,H.total_D]
  · change I.total y.val = S.c.total (G.total b.val) - S.d.total (H.total c.val)
    rw [p,map_sub,hc,hd]
  · exact (F.induced_class _ _).symm.trans (congrArg _ q)
  · exact (I.induced_class _ _).symm.trans (congrArg _ r)

end Square

end Horizontal

/-!
## Intrinsic Mayer–Vietoris for two closed subpairs
-/

section MV

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A : Covering m K} [∀ i, Algebra.FiniteType K (A.ring i)]

namespace Support

variable (U V : Support A)

def square : Square (U.union V).diagram U.diagram V.diagram (U.inter V).diagram where
  a := pull (U.first V)
  b := pull (U.second V)
  c := pull (U.front V)
  d := pull (U.back V)
  comm := Hom.ext rfl
  exact := U.cell_exact V

abbrev H (k : ℕ) := Homotopy.Cohomology U.variety k

def into (k : ℕ) : (U.union V).H k →ₗ[K] U.H k × V.H k := (U.square V).into k

def overlap (k : ℕ) : U.H k × V.H k →ₗ[K] (U.inter V).H k := (U.square V).overlap k

def delta (k : ℕ) : (U.inter V).H k →ₗ[K] (U.union V).H (k+1) := (U.square V).delta k

theorem injective : Function.Injective (U.into V 0) := (U.square V).base

theorem mayer_vietoris (k : ℕ) : (U.overlap V k).ker = (U.into V k).range ∧
    (U.delta V k).ker = (U.overlap V k).range ∧ (U.into V (k+1)).ker = (U.delta V k).range :=
  ⟨(U.square V).exact_pair k,(U.square V).exact_inter k,(U.square V).exact_union k⟩

variable {U V}

def restriction (h : U.Sub V) : Hom V.variety U.variety where
  map i := AlgHom.id K (A.ring i)
  comm _ _ _ := rfl
  along i := h i

theorem canonical_map (h : U.Sub V) (k : ℕ) :
    (pull h).induced k = Homotopy.functor (restriction h) k :=
  V.generate.of_lift U.generate (restriction h) (pull h) (Hom.ext rfl)

theorem compatible (τ : Derivation ℂ K K) (h : U.Sub V) :
    Square.Along (FormalConnection.vector V.generate τ) (FormalConnection.vector U.generate τ) (pull h) := by
  intro x
  funext n i
  let f := FormalConnection.polynomial τ ((Embeddings.generators A).Vars i)
  exact f.natural f _ ((pull h).along i) (x n i) (fun _ => rfl)

variable (U V)

theorem horizontal (τ : Derivation ℂ K K) (k : ℕ) (z : (U.inter V).H k) :
    U.delta V k ((FormalConnection.gauss (U.inter V).variety k).apply τ z) =
      (FormalConnection.gauss (U.union V).variety (k+1)).apply τ (U.delta V k z) :=
  (U.square V).horizontal _ _ _ _ (compatible τ (U.first V)) (compatible τ (U.second V))
    (compatible τ (U.front V)) (compatible τ (U.back V)) k z

end Support

end MV

/-!
## Geometric origin for a binary union
-/

section Origin

open AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A : Covering m K} [∀ i, Algebra.FiniteType K (A.ring i)]

namespace Support

variable {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n)) (U V : Support A) (k : ℕ)

abbrev system := FormalComparison.intrinsic Q (FormalConnection.gauss U.variety k)

def arrow {U V : Support A} (h : U.Sub V) : Mixed.Hom (system Q V k) (system Q U k) where
  map := (pull h).induced k
  rule i x := (FormalConnection.vector V.generate (Q.component i)).natural
    (FormalConnection.vector U.generate (Q.component i)) (pull h) x |>.symm

def inclusion : Mixed.Hom (system Q (U.union V) k) (Mixed.sum (system Q U k) (system Q V k)) where
  map := U.into V k
  rule i x := Prod.ext ((arrow Q k (U.first V)).rule i x) ((arrow Q k (U.second V)).rule i x)

def connecting : Mixed.Hom (system Q (U.inter V) k) (system Q (U.union V) (k+1)) where
  map := U.delta V k
  rule i x := U.horizontal V (Q.component i) k x

def sequence : Mixed.Sequence (system Q (U.inter V) k) (system Q (U.union V) (k+1))
    (Mixed.sum (system Q U (k+1)) (system Q V (k+1))) where
  left := connecting Q U V k
  right := inclusion Q U V (k+1)
  le := (U.mayer_vietoris V k).2.2.le

theorem degree_zero (h : Mixed.Origin (system Q U 0)) (g : Mixed.Origin (system Q V 0)) :
    Mixed.Origin (system Q (U.union V) 0) :=
  (inclusion Q U V 0).subspace (U.injective V) (Mixed.sum_origin _ _ h g)

theorem origin (h : Mixed.Origin (system Q U k)) (g : Mixed.Origin (system Q V k))
    (f : Mixed.Origin (system Q (U.inter V) (k-1))) : Mixed.Origin (system Q (U.union V) k) := by
  cases k with
  | zero => exact degree_zero Q U V h g
  | succ k => exact .sequence (sequence Q U V k) f (Mixed.sum_origin _ _ h g)

end Support

end Origin

end
end SharpPeriods.FormalUnion
