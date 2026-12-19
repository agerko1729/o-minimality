module

public import PeriodProper.Charts
public import PeriodProper.Forms

@[expose] public section

/-!
# Integral coherent finiteness for projective affine covers
-/

namespace SharpPeriods.Proper

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Differential forms in compatible projective coframes
-/

section Bundle

open Koszul Cartan Sheaves
open scoped Classical

variable {ι A : Type} [LinearOrder ι] [CommRing A] {R : Face ι → Type} [∀ i, CommRing (R i)]
  [∀ i, Algebra A (R i)] (X : Sheaves.Space A R) (I : Face ι → Type) [∀ i, Fintype (I i)]

/-- Change of basis of relative one-forms over a localization
of the coefficient ring. -/
structure Frames where
  transition : ∀ {i j}, i ≤ j → Cartan.Map (I i) (I j) (R i) (R j)
  ring : ∀ {i j} (h : i ≤ j), (transition h).ring = (X.res h).toRingHom
  comp : ∀ {i j l} (h : i ≤ j) (g : j ≤ l), (transition g).compose (transition h) = transition (h.trans g)
  reverse : ∀ {i j} (h : i ≤ j), Reversible (transition h)

namespace Frames

variable {X I} (F : Frames X I) (d : ℕ) {i j l : Face ι}

abbrev sections (I R : Face ι → Type) [∀ i, CommRing (R i)] (d : ℕ) := fun i => Ω (I i) (R i) d

theorem identity (x : Form (I i) (R i)) : (F.transition (le_refl i)).pull x = x := by
  let T := F.transition (le_refl i)
  have hu (y : Form (I i) (R i)) : transfer T.ring y = y := by
    funext t
    change (F.transition _).ring (y t) = _
    rw [F.ring]
    exact X.id _ _
  have hh : T.pull (T.pull x) = T.pull x := by rw [Map.composition,F.comp]
  obtain ⟨g,hg,_⟩ := (F.reverse (le_refl i)).reverse
  have he (y : Form (I i) (R i)) : g.pull (T.pull y) = y := by
    rw [pull_eq T,Map.composition,hg,Map.identity_pull,hu]
  exact (he _).symm.trans ((congrArg g.pull hh).trans (he _))

def res (h : i ≤ j) : Ω (I i) (R i) d →ₗ[A] Ω (I j) (R j) d where
  toFun x := ⟨(F.transition h).pull x.val,pull_forms d _ x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a x := by
    apply Subtype.ext
    change (F.transition h).pull (a • x.val) = a • (F.transition h).pull x.val
    rw [← IsScalarTower.algebraMap_smul (R i) a,Map.pull_smul,F.ring,
      show (X.res h).toRingHom (algebraMap A (R i) a) = _ from (X.res h).commutes a,IsScalarTower.algebraMap_smul]

theorem res_comp (h : i ≤ j) (g : j ≤ l) (x : Ω (I i) (R i) d) :
    F.res d g (F.res d h x) = F.res d (h.trans g) x := by
  apply Subtype.ext
  change (F.transition g).pull ((F.transition h).pull x.val) = _
  rw [Map.composition,F.comp]
  rfl

def modules (h : X.Localized) : X.Modules (sections I R d) where
  res := F.res d
  id i x := Subtype.ext (F.identity x.val)
  comp := F.res_comp d
  scale g a x := by
    apply Subtype.ext
    change (F.transition g).pull (a • x.val) = _
    rw [Map.pull_smul,F.ring]
    rfl
  lift i j x := by
    let g := left i j
    obtain ⟨n,y,he⟩ := (F.reverse g).lift (q := X.factor i j) (by rw [F.ring]; exact (h i j).1)
      (by rw [F.ring]; exact (h i j).2) x
    rw [F.ring] at he
    exact ⟨n,y,Subtype.ext he⟩
  vanish i j x hx :=
    (F.reverse (left i j)).vanish (by rw [F.ring]; exact (h i j).2) x (congrArg Subtype.val hx)

variable [Fintype ι] [IsNoetherianRing A] [∀ i, IsNoetherianRing (R i)]

theorem finite (h : X.Localized) (hq : X.Quotient) (hg : GradedFinite ι A) :
    Gauss.finiteCohomology (F.modules d h).cech := by
  let : ∀ i, Module.Finite (R i) (sections I R d i) := fun _ => finite_forms d
  exact (F.modules d h).cohomology hg hq

end Frames

end Bundle

/-!
## Changing frames over an integral model
-/

section DefFrame

open Koszul Cartan
open scoped Classical

namespace Frames

variable {ι K : Type} [LinearOrder ι] [Field K] {R I : Face ι → Type} [∀ i, CommRing (R i)]
  [∀ i, Algebra K (R i)] [∀ i, Fintype (I i)] {X : Sheaves.Space K R}
  (F : Frames X I) (P : Spread.Atlas K R) (S : Subring K)

def Integral := ∀ i j (g : i ≤ j),
  (∀ a b, (F.transition g).matrix a b ∈ (P j).entry S) ∧
    ∃ N, Inverse (F.transition g).matrix N ∧ ∀ a b, N a b ∈ (P j).entry S

theorem integral [Fintype ι] : ∀ᶠ U in Spread.large K, F.Integral P U := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun g => ?_
  obtain ⟨N,hN⟩ := F.reverse g
  filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr (fun b => (P j).element ((F.transition g).matrix a b))),
    eventually_all.mpr (fun a => eventually_all.mpr (fun b => (P j).element (N a b)))] with U h₁ h₂
  exact ⟨h₁,N,hN,h₂⟩

namespace Integral

variable {P S F} (w : F.Integral P S) (h : Defined X P S) {i j l : Face ι} (g : i ≤ j)

def map : Cartan.Map (I i) (I j) (Rings P S i) (Rings P S j) :=
  ⟨(h.space.res g).toRingHom,fun a b => ⟨(F.transition g).matrix a b,(w i j g).1 a b⟩⟩

theorem reduce (x : Rings P S i) : ((w.map h g).ring x).val = (F.transition g).ring x.val := by
  rw [F.ring]
  rfl

theorem reverse : Reversible (w.map h g) := by
  obtain ⟨N,hn,hb⟩ := (w i j g).2
  refine ⟨fun a b => ⟨N a b,hb a b⟩,inverse_descent ((P j).entry S).subtype Subtype.val_injective ?_⟩
  exact hn

theorem comp (t : j ≤ l) : (w.map h t).compose (w.map h g) = w.map h (g.trans t) := by
  have hr : ((w.map h t).compose (w.map h g)).ring = (w.map h (g.trans t)).ring :=
    RingHom.ext (fun x => h.space.comp g t x)
  have hm : ((w.map h t).compose (w.map h g)).matrix = (w.map h (g.trans t)).matrix := by
    funext a b
    apply Subtype.ext
    change ((P l).entry S).subtype (∑ c, (w.map h t).matrix a c * (w.map h t).ring ((w.map h g).matrix c b)) =
      (F.transition (g.trans t)).matrix a b
    rw [map_sum,← F.comp g t]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul]
    change _ * ((w.map h t).ring _).val = _
    rw [w.reduce]
    rfl
  exact congrArg₂ Cartan.Map.mk hr hm

def frames : Frames h.space I := ⟨w.map h,fun _ => rfl,w.comp h,w.reverse h⟩

theorem pull (x : Form (I i) (Rings P S i)) :
    transfer ((P j).entry S).subtype ((w.map h g).pull x) =
      (F.transition g).pull (transfer ((P i).entry S).subtype x) := by
  funext v
  induction v generalizing x with
  | nil => exact w.reduce h g (x [])
  | cons k v ih =>
    change ((P j).entry S).subtype ((w.map h g).pull x (k::v)) = _
    rw [Map.pull_cons,Map.pull_cons,map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul]
    exact congrArg ((F.transition g).matrix k t * ·) (ih (ins t x))

end Integral
end Frames

end DefFrame

/-!
## The same integral forms as homogeneous cochains
-/

section Compare

open Cartan Koszul
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Field K] {R I : Face ι → Type} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  (P : Spread.Atlas K R) (S : Subring K) (d : ℕ)

abbrev block : Submodule S (Cartan.Cochains I R) := (P.ring S).block I d

abbrev Coefficients := ∀ i, Ω (I i) (Rings P S i) d

def underlying : Coefficients (I := I) P S d →ₗ[S] Cartan.Cochains I R where
  toFun x i := transfer ((P i).entry S).subtype (x i).val
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a x := by
    funext i v
    change (a • (x i).val v).val = (a:K) • ((x i).val v).val
    simp only [Algebra.smul_def]
    change (algebraMap S (Model (P i) S) a).val * _ = _
    rw [algebra_value]

omit [LinearOrder ι] in
theorem underlying_mem (x : Coefficients (I := I) P S d) : underlying P S d x ∈ (P.ring S).block I d := by
  have h (i : Face ι) := transfer_forms d ((P i).entry S).subtype (x i).2
  exact ⟨⟨fun i t => ((x i).val t).prop,fun i => (h i).1⟩,fun i => (h i).2⟩

def identify : Coefficients (I := I) P S d ≃ₗ[S] ↥(block (I := I) P S d) :=
  LinearEquiv.ofBijective ((underlying P S d).codRestrict (block (I := I) P S d) (underlying_mem P S d)) (by
    constructor
    · intro x y he
      have he' := congrArg Subtype.val he
      exact funext fun i => Subtype.ext (funext fun t => Subtype.ext (congrFun (congrFun he' i) t))
    · intro x
      let y (i : Face ι) : Form (I i) (Rings P S i) := fun t => ⟨x.val i t,x.2.1.1 i t⟩
      have hy (i : Face ι) : y i ∈ Proper.forms (I i) (Rings P S i) d :=
        ⟨fun u v a b => Subtype.ext (x.2.1.2 i u v a b),fun t ht => Subtype.ext (x.2.2 i t ht)⟩
      exact ⟨fun i => ⟨y i,hy i⟩,rfl⟩)

variable [Fintype ι] [∀ i, Fintype (I i)] {T : Data (index ι) I R}
  (hr : T.Relative K) (s : Data.Stable (P.ring S) T) {X : Sheaves.Space K R} (F : Frames X I)
  (he : ∀ i j (g : i ≤ j), F.transition g = T.map g) (a : Defined X P S) (b : F.Integral P S)
  (hl : a.space.Localized)

include he in
theorem comparison (x : Coefficients (I := I) P S d) :
    identify P S d (((b.frames a).modules d hl).cech x) = s.cech hr d (identify P S d x) := by
  let M := (b.frames a).modules d hl
  apply Subtype.ext
  funext j
  change transfer ((P j).entry S).subtype (M.cech x j).val = T.boundary (underlying P S d x) j
  let f := (transfer ((P j).entry S).subtype).comp (Proper.forms (I j) (Rings P S j) d).subtype.toAddMonoidHom
  change f (∑ i : Face ι, incidence j.val i.val • M.diagram.send j i (x i)) =
    ∑ i : Face ι, incidence j.val i.val • T.diagram.send j i (underlying P S d x i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  unfold Diagram.send
  split
  · rename_i g
    have ht := b.pull a g (x i).val
    rw [he i j g] at ht
    exact congrArg (incidence j.val i.val • ·) ht
  · simp

end Compare

/-!
## Integral coherent finiteness for projective affine covers
-/

section Finite

open Cartan Koszul
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Fintype ι] [Field K] {R I : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] [∀ i, Fintype (I i)]
  (P : Spread.Atlas K R) (T : Data (index ι) I R)

/-- A projective coordinate presentation of the ordinary affine
overlaps. No ring of definition is needed in this input. -/
structure Projective where
  space : Sheaves.Space K R
  quotient : space.Quotient
  localized : space.Localized
  same : ∀ i j (g : i ≤ j), (@T.map i j g).ring = (space.res g).toRingHom
  reversible : ∀ i j (g : i ≤ j), Reversible (@T.map i j g)

namespace Projective

variable {T} (B : Projective (K := K) T) (h : T.Relative K)

def frames : Frames B.space I where
  transition g := T.map g
  ring g := B.same _ _ g
  comp g f := T.comp g f
  reverse g := B.reversible _ _ g

include B in
theorem noetherian : ∀ᶠ (S : Subring K) in Spread.large K, IsNoetherianRing S → Sheaves.GradedFinite ι S →
    ∀ s : Data.Stable (P.ring S) T, s.Coherent h := by
  filter_upwards [defined B.space P,Proper.quotient P B.quotient,Proper.localized P B.localized,B.frames.integral P]
    with S a hq hl u hs hg s d _
  let : IsNoetherianRing S := hs
  let : ∀ i, IsNoetherianRing (Rings P S i) := fun i => Proper.noetherian (P i) S
  let f : block (I := I) P S d →ₗ[S] block (I := I) P S d := s.cech h d
  have hf := (u.frames a).finite d (hl a) (hq a) hg
  exact Cartan.finite_equiv _ f hf (identify P S d) (comparison P S d h s B.frames (fun _ _ _ => rfl) a u (hl a))

end Projective

end Finite

end
end SharpPeriods.Proper
