module

public import PeriodFormalComparison.Connection

@[expose] public section

/-!
# Injectivity of the comparison for smooth pairs
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Homogeneous primitives in the total complex
-/

section Pure

open Hartshorne
open scoped Classical

variable {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : AlgebraicPairs.Covering m K)

def select (k : ℕ) (y : A.cochains.Cochain) : A.cochains.Cochain :=
  fun n i => if n+(Cech.shape m).level i = k then y n i else 0

theorem selected (k : ℕ) (y : A.cochains.Cochain) : select A k y ∈ A.cochains.grade k :=
  fun _ _ h => ite_eq_right h

theorem pure_exact {k : ℕ} (y : A.cochains.Cochain) (h : A.cochains.D y ∈ A.cochains.grade k) :
    A.cochains.D y ∈ A.cochains.boundaries k := by
  cases k with
  | zero =>
    change A.cochains.D y = 0
    funext n i
    by_cases e : n+(Cech.shape m).level i = 0
    · have hn : n = 0 := by omega
      subst n
      change A.cochains.V y 0 i + A.cochains.H y 0 i = 0
      rw [Algebras.V_zero,zero_add,Algebras.H_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Algebras.edge_zero _ _ _ _ (by omega),LinearMap.zero_apply]
    exact h n i e
  | succ k =>
    let x := select A k y
    have hx : x ∈ A.cochains.grade k := selected A k y
    refine ⟨x,hx,?_⟩
    funext n i
    by_cases e : n+(Cech.shape m).level i = k+1
    · change A.cochains.V x n i + A.cochains.H x n i = A.cochains.V y n i + A.cochains.H y n i
      refine congrArg₂ (·+·) ?_ ?_
      · cases n with
        | zero => rw [Algebras.V_zero,Algebras.V_zero]
        | succ n =>
          rw [Algebras.V_succ,Algebras.V_succ,show x n i = y n i from ite_eq_left (by omega)]
      · rw [Algebras.H_apply,Algebras.H_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases g : n+(Cech.shape m).level j = k
        · rw [show x n j = y n j from ite_eq_left g]
        · rw [Algebras.edge_zero _ _ _ _ (by omega),LinearMap.zero_apply,LinearMap.zero_apply]
    exact (A.cochains.raises hx n i e).trans (h n i e).symm

end Pure

/-!
## The relative components of smooth pullback
-/

section Values

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K H : Type} [Fintype J] [Fintype H] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

omit [Fintype H] in
theorem component (j : J) (n : ℕ) (w : A.cochains.Space n (P.e j))
    (a : DeRham.Omega K (A.ring (P.e j)) n) (ha : DeRham.Adic.Lifts (A.ideal (P.e j)) 1 w a) :
    vertical (P.piece Q F j n w) = P.toLabels.phase j n •
      (Coframe.relative _ (P.ordinary j)).encode n (DeRham.pull (P.map j) n a) := by
  rw [piece,map_zsmul,read,(P.above Q F j).liftForm.lifted (P.zero j) ha,
    (P.above Q F j).vertical (Coframe.relative _ (P.ordinary j)) rfl]

omit [Fintype H] in
theorem at_base (x : A.cochains.Cochain) (j : J) (n : ℕ) :
    layer K _ _ n (P.base Q F x) j = vertical (P.piece Q F j n (x n (P.e j))) := by
  change layer K _ _ n (Cartan.base (P.absolute Q F x)) j = _
  rw [layer_base]
  exact congrArg vertical (P.at_layer Q F x n j)

end Probe

end Values

/-!
## Lifting arbitrary alternating forms
-/

section Onto

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K H : Type} [Fintype J] [Fintype H] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

variable [CharZero K] (hs : ∀ j, Function.Surjective (P.map j))

omit [Fintype H] in
include hs in
theorem lift_piece (j : J) (d : ℕ) (x : Form (S.I j) (R j)) (hx : x ∈ Proper.forms (S.I j) (R j) d) :
    ∃ y : A.cochains.Space d (P.e j), vertical (P.piece Q F j d y) = x := by
  let T := Coframe.relative _ (P.ordinary j)
  obtain ⟨v,hv⟩ := FormalSmooth.onto (P.map j) (hs j) d (P.toLabels.phase j d • T.decode d x)
  refine ⟨AdicCompletion.of _ _ v,?_⟩
  rw [P.component Q F j d _ v (DeRham.Adic.of _ 1 v),hv,map_zsmul,smul_smul,Labels.phase_square,one_smul]
  exact T.encode_decode hx

omit [Fintype H] in
include hs in
theorem surjects {x : Cochains S.I R} (hx : Alternates x) : ∃ y, P.base Q F y = x := by
  have hg (d : ℕ) (i : Cech.Index m) : ∃ z : A.cochains.Space d i, ∀ j (e : P.e j = i),
      vertical (P.piece Q F j d (e.symm ▸ z)) = cut d (x j) := by
    obtain ⟨j,rfl⟩ := P.e.surjective i
    obtain ⟨z,hz⟩ := P.lift_piece Q F hs j d _ ⟨(hx j).cut d,cut_mem _ _⟩
    refine ⟨z,fun b e => ?_⟩
    have hb := P.e.injective e
    subst b
    exact hz
  choose y hy using hg
  refine ⟨y,ext_layer (K := K) fun d => funext fun j => ?_⟩
  rw [at_base]
  exact hy d (P.e j) j rfl

end Probe

end Onto

/-!
## Detection of forms in trivial ideal-adic completions
-/

section Bot

open DeRham
open scoped Classical

variable {K A R : Type} [CommRing K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]

theorem faithful (f : A →ₐ[K] R) (h : Function.Bijective f) (n : ℕ) : Function.Injective (pull f n) := by
  let g := (AlgEquiv.ofBijective f h).symm.toAlgHom
  have he : g.comp f = AlgHom.id K A := AlgHom.ext fun x => (AlgEquiv.ofBijective f h).symm_apply_apply x
  refine Function.LeftInverse.injective (g := pull g n) fun x => ?_
  rw [← pull_comp,he,pull_id]

theorem completed_zero {Z : Ideal A} (hz : Z = ⊥) {n : ℕ} {z : Completed K Z n} (h : Adic.Lifts Z 1 z 0) : z = 0 := by
  refine Adic.ext fun r => ?_
  have hv := Adic.lifts Z (r+1) z
  have he := (hv.lower (show 1 ≤ r+1 by omega)).dif h
  have hj : Adic.power Z (Omega K A n) 1 = ⊥ := by simp [Adic.power,hz]
  rw [sub_zero,hj,Submodule.mem_bot] at he
  rw [he] at hv
  exact ⟨0,hv.lower (by omega),Adic.zero Z r⟩

end Bot

/-!
## Kernel comparison for a presentation of a smooth diagram
-/

section Detects

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K H : Type} [Fintype J] [Fintype H] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

variable [CharZero K] {L : AlgebraicPairs.Covering m K} (f : Embeddings.Hom L A)
  (G : ∀ b, FormalConnection.Vector (Q.component b) L)

omit [CharZero K] [Algebra ℂ K] in
theorem trivial (j : J) (h : Function.Injective (P.map j)) : A.ideal (P.e j) = ⊥ := by
  refine le_antisymm (fun a ha => ?_) bot_le
  exact h ((P.zero j a ha).trans (map_zero _).symm)

omit [Fintype H] in
theorem detects (h : ∀ j, Function.Bijective (P.map j)) {x : L.cochains.Cochain}
    (hz : (P.comp f).base Q G x = 0) : f.total x = 0 := by
  funext n i
  obtain ⟨j,rfl⟩ := P.e.surjective i
  let v := x n (P.e j)
  let a := DeRham.Adic.approx _ 1 v
  have ha : DeRham.Adic.Lifts _ 1 v a := DeRham.Adic.lifts _ 1 v
  let T := Coframe.relative _ (P.ordinary j)
  have hr := (P.comp f).component Q G j n v a ha
  have hw := (P.comp f).at_base Q G x j n
  rw [hz,map_zero] at hw
  have he : P.toLabels.phase j n • T.encode n (DeRham.pull ((P.map j).comp (f.map (P.e j))) n a) = 0 :=
    hr.symm.trans hw.symm
  have hb := congrArg (fun w : Form (S.I j) (R j) => P.toLabels.phase j n • w) he
  rw [smul_smul,Labels.phase_square,one_smul,smul_zero,DeRham.pull_comp] at hb
  have hd := T.injective n (hb.trans (map_zero _).symm)
  have hc := faithful _ (h j) n (hd.trans (map_zero _).symm)
  have hp := DeRham.pull_lift (f.map (P.e j)) (f.along _) ha
  rw [hc] at hp
  exact completed_zero (P.trivial j (h j).1) hp

end Probe

end Detects

/-!
## Injectivity of the comparison for smooth pairs
-/

section Inject

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K : Type} [Fintype J] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m n : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K (Fin n))
  [∀ i, Algebra.FiniteType K (A.ring i)]

theorem injective_of_columns (k : ℕ) (h : ∀ j, Function.Bijective (P.map j))
    (hf : FormalSmooth.Columns (Embeddings.generators A).π) : Function.Injective (P.morph Q k).map := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let Z := Embeddings.generators A
  let G := P.ambient
  let F := lifts (A := A) Q
  let T := (S.absolute Q.commuting).groups
  have hs (j : J) : Function.Surjective (G.map j) := (h j).2.comp (Z.surjective _)
  intro u v he
  obtain ⟨x,rfl⟩ := Z.ambient.cochains.surj k u
  obtain ⟨y,rfl⟩ := Z.ambient.cochains.surj k v
  change G.induced Q F k _ = G.induced Q F k _ at he
  rw [G.induced_class,G.induced_class] at he
  have hc := (T.class_eq (G.cycles Q F x.2) (G.cycles Q F y.2)).mp he
  rw [← map_sub] at hc
  obtain ⟨t,ht,hd⟩ := hc
  obtain ⟨w,hw⟩ := G.surjects Q F hs ht
  have hv : G.base Q F (x.val - y.val - Z.ambient.cochains.D w) = 0 := by
    rw [map_sub,G.differential,hw,← hd,sub_self]
  have hz := P.detects Q Z.π F h hv
  rw [map_sub,Z.π.total_D,sub_eq_zero] at hz
  have hp := Z.ambient.cochains.cycles k |>.sub_mem x.2 y.2
  refine (Z.ambient.cochains.same k).mpr (hf.boundary hp ?_)
  rw [hz]
  exact pure_exact A _ (hz ▸ Z.π.graded k hp.1)

variable [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
  [∀ i, Algebra.FormallySmooth K (A.ring i)]

theorem injective (k : ℕ) (h : ∀ j, Function.Bijective (P.map j)) : Function.Injective (P.morph Q k).map :=
  P.injective_of_columns Q k h (FormalSmooth.columns _)

theorem smooth_origin (k : ℕ) (h : ∀ j, Function.Bijective (P.map j)) (hg : Mixed.Origin (S.connection Q.commuting)) :
    Mixed.Origin (intrinsic Q (FormalConnection.gauss A k)) := P.origin Q k hg (P.injective Q k h)

end Probe

end Inject

end
end SharpPeriods.FormalComparison
