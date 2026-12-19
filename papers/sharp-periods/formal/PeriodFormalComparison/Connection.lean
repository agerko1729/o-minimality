module

public import PeriodCoframe.Connecting
public import PeriodFormalComparison.Read

@[expose] public section

/-!
# Pullback of the intrinsic formal Gauss–Manin operator
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Signs and the exterior differential on each chart
-/

section Vertical

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K H : Type} [Fintype J] [Fintype H] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

variable (x : A.cochains.Cochain) (n : ℕ) (j : J)

section

omit [Fintype H]

theorem regular (w : A.cochains.Space n (P.e j)) :
    P.piece Q F j n w ∈ Proper.forms (H⊕S.I j) (R j) n :=
  (Proper.forms (H⊕S.I j) (R j) n).toAddSubgroup.zsmul_mem
    ((P.above Q F j).liftForm.regular (P.zero j) w) (P.toLabels.phase j n)

theorem at_layer : layer K _ _ n (P.absolute Q F x) j = P.piece Q F j n (x n (P.e j)) := by
  funext t
  rw [layer_at]
  by_cases e : t.length = n
  · subst n; rw [ite_eq_left rfl];rfl
  · rw [ite_eq_right e,(P.regular Q F n j _).2 t e]

theorem skew : Alternates (P.absolute Q F x) := by
  intro i u v a b
  let d := (u ++ a::b::v).length
  have he := (P.regular Q F d i (x d (P.e i))).1 u v a b
  rw [← P.at_layer Q F x,layer_at,layer_at] at he
  simpa only [d,List.length_append,List.length_cons,ite_true] using he

theorem empty_column : layer K _ _ 0 (P.absolute Q F (A.cochains.V x)) = 0 := by
  funext i
  rw [at_layer,V_zero,piece,map_zero,smul_zero]
  rfl

theorem next :
    layer K _ _ (n+1) (P.absolute Q F (A.cochains.V x)) j =
      P.toLabels.phase j n • P.read Q F j (n+1) (A.cochains.next n (P.e j) (x n (P.e j))) := by
  have he : Hartshorne.Algebras.twist (G := Cech.shape m) K (P.e j) = (P.toLabels.parity j : K) := by
    simp only [twist,Labels.parity,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [at_layer,V_succ,piece,he,map_smul,Int.cast_smul_eq_zsmul K,smul_smul,Labels.phase_next]

end

theorem internal_base :
    Cartan.base ((S.data Q.commuting).internal (P.absolute Q F x)) = Cartan.base (P.absolute Q F (A.cochains.V x)) := by
  refine ext_layer (K := K) fun d => ?_
  rw [layer_base,layer_base]
  cases d with
  | zero => rw [internal_zero,empty_column]
  | succ d =>
    rw [internal_step]
    funext i
    change vertical (Cartan.exterior _ (layer K _ _ d (P.absolute Q F x) i)) = vertical (layer K _ _ (d+1) (P.absolute Q F (A.cochains.V x)) i)
    rw [at_layer,piece,next,map_zsmul,map_zsmul,map_zsmul]
    exact congrArg _ ((P.above Q F i).vertical_d (P.zero i) _ (Coframe.relative _ (P.ordinary i)) rfl)

theorem internal_one (b : H) :
    Cartan.one b ((S.data Q.commuting).internal (P.absolute Q F x)) =
      P.base Q F ((F b).total x) + Cartan.one b (P.absolute Q F (A.cochains.V x)) := by
  refine ext_layer (K := K) fun d => ?_
  change _ = layer K _ _ d (Cartan.base (P.absolute Q F ((F b).total x)) + _)
  rw [map_add,layer_one,layer_one,layer_base,internal_step]
  funext i
  change first b (Cartan.exterior _ (layer K _ _ d (P.absolute Q F x) i)) =
    vertical (layer K _ _ d (P.absolute Q F ((F b).total x)) i) + first b (layer K _ _ (d+1) (P.absolute Q F (A.cochains.V x)) i)
  rw [at_layer,at_layer,next,piece,piece,map_zsmul,map_zsmul,map_zsmul,map_zsmul,← smul_add]
  exact congrArg _ ((P.above Q F i).first_d (P.zero i) _ b ((F b).lift (P.e i)) rfl)

end Probe

end Vertical

/-!
## Pullback of the Čech part of the differential
-/

section Edge

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K H : Type} [Fintype J] [Fintype H] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

variable (n : ℕ) (i j : J) (x : A.cochains.Space n (P.e i))

theorem read_act (g : B.below i j) (e : (Cech.shape m).Edge (P.e i) (P.e j)) :
    P.read Q F j n (A.cochains.act n _ _ e x) =
    ((S.data Q.commuting).map g).pull (P.read Q F i n x) := by
  let M := S.data Q.commuting
  have he (a) : (M.map g).ring (P.map i a) = P.map j (A.restrict _ _ (P.below i j g) a) :=
    AlgHom.congr_fun (P.natural i j g) a
  have hd (b a) : (P.frame Q F j b).op (A.restrict _ _ (P.below i j g) a) =
      A.restrict _ _ (P.below i j g) ((P.frame Q F i b).op a) := (F b).compatible _ _ (P.below i j g) a
  exact ((P.above Q F i).commute_read (P.zero i) x (P.above Q F j) (P.zero j) (M.map g) _
    he hd ((S.absolute Q.commuting).adapted i j g) (M.closed g) (A.along _ _ (P.below i j g))).symm

theorem phase :
    (P.toLabels.phase j n : K) * (∑ e, A.cochains.weight (P.e i) (P.e j) e) =
      ((-1:ℤ)^n * B.sign j i * P.toLabels.phase i n : ℤ) := by
  have he := congrArg (algebraMap ℂ K) (P.toLabels.phase_edge i j n)
  rw [← Cech.weight_sum,map_mul,map_sum,map_intCast,map_intCast] at he
  exact he

theorem edge : P.piece Q F j n (A.cochains.edge n (P.e i) (P.e j) x) =
    (-1:ℤ)^n • B.sign j i • (S.data Q.commuting).diagram.send j i (P.piece Q F i n x) := by
  by_cases g : B.below i j
  · simp only [Cartan.Diagram.send,dite_eq_left g]
    change _ = (-1:ℤ)^n • B.sign j i • ((S.data Q.commuting).map g).pull (P.piece Q F i n x)
    rw [edge_apply,piece,piece,map_sum,map_zsmul]
    simp only [map_smul,P.read_act Q F n i j x g,← Finset.sum_smul]
    rw [← Int.cast_smul_eq_zsmul K (P.toLabels.phase j n),smul_smul,P.phase n i j,
      Int.cast_smul_eq_zsmul K,smul_smul,smul_smul]
  · have he : A.cochains.edge n (P.e i) (P.e j) = 0 :=
      Finset.sum_eq_zero fun e _ => (g (P.back _ _ (Cech.adj e))).elim
    simp [Cartan.Diagram.send,g,he,piece]

theorem boundary (w : A.cochains.Cochain) :
    P.absolute Q F (A.cochains.H w) = signs _ _ ((S.data Q.commuting).boundary (P.absolute Q F w)) := by
  refine ext_layer (K := K) fun d => ?_
  rw [layer_signs,Data.layer_boundary]
  funext j
  rw [at_layer,H_apply,← Equiv.sum_comp P.e]
  change _ = (-1:ℤ)^d • ∑ i, B.sign j i • (S.data Q.commuting).diagram.send j i (layer K _ _ d (P.absolute Q F w) i)
  rw [piece,map_sum,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [at_layer]
  exact P.edge Q F d i j _

end Probe

end Edge

/-!
## The Gauss–Manin action on pulled-back cocycles
-/

section Total

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K H : Type} [Fintype J] [Fintype H] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

variable (x : A.cochains.Cochain)

theorem differential :
    P.base Q F (A.cochains.D x) = (S.absolute Q.commuting).relative.d (P.base Q F x) := by
  change Cartan.base (P.absolute Q F (A.cochains.V x + A.cochains.H x)) =
    (S.absolute Q.commuting).adapted.rel.differential (Cartan.base (P.absolute Q F x))
  rw [map_add,map_add,P.boundary,← P.internal_base,← map_add,← Data.differential_apply,
    (S.absolute Q.commuting).adapted.base_diff]

theorem action (b : H) : Cartan.one b ((S.data Q.commuting).differential (P.absolute Q F x)) =
    P.base Q F ((F b).total x) + Cartan.one b (P.absolute Q F (A.cochains.D x)) := by
  rw [Data.differential_apply,map_add,P.internal_one,← P.boundary,add_assoc,← map_add,← map_add]
  rfl

variable {x} {k : ℕ}

theorem cycles (h : x ∈ A.cochains.cycles k) : P.base Q F x ∈ (S.absolute Q.commuting).groups.closed :=
  ⟨(P.skew Q F x).base,by change (S.absolute Q.commuting).relative.d (P.base Q F x) = 0
                          rw [← P.differential,show A.cochains.D x = 0 from h.2,map_zero]⟩

theorem bounds (h : x ∈ A.cochains.boundaries k) : P.base Q F x ∈ (S.absolute Q.commuting).groups.exact := by
  cases k with
  | zero =>
    rw [show x = 0 from h,map_zero]
    exact (S.absolute Q.commuting).groups.exact.zero_mem
  | succ k =>
    obtain ⟨y,_,rfl⟩ := h
    exact ⟨P.base Q F y,(P.skew Q F y).base,(P.differential Q F y).symm⟩

theorem connecting (h : x ∈ A.cochains.cycles k) (b : H) :
    (S.connection Q.commuting).op b ((S.absolute Q.commuting).groups.quotient (P.base Q F x)) =
      (S.absolute Q.commuting).groups.quotient (P.base Q F ((F b).total x)) := by
  change (S.connection Q.commuting).op b ((S.absolute Q.commuting).groups.quotient (Cartan.base (P.absolute Q F x))) = _
  rw [S.connecting Q.commuting (P.skew Q F x) (P.cycles Q F h),P.action,show A.cochains.D x = 0 from h.2,
    map_zero,map_zero,add_zero]

end Probe

end Total

/-!
## Horizontality on completed relative cohomology
-/

section Induced

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K H : Type} [Fintype J] [Fintype H] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

variable (k : ℕ)

def morphism := (S.absolute Q.commuting).groups.quotient.comp ((P.base Q F).comp (A.cochains.cycles k).subtype)

theorem well_defined (x y : A.cochains.cycles k) (he : A.cochains.classOf k x = A.cochains.classOf k y) :
    P.morphism Q F k x = P.morphism Q F k y := by
  apply ((S.absolute Q.commuting).groups.class_eq (P.cycles Q F x.2) (P.cycles Q F y.2)).mpr
  rw [← map_sub]
  exact P.bounds Q F ((A.cochains.same k).mp he)

def sectionMap := ((A.cochains.classOf k).exists_rightInverse_of_surjective
  (LinearMap.range_eq_top.mpr (A.cochains.surj k))).choose

def induced := (P.morphism Q F k).comp (sectionMap (A := A) k)

theorem induced_class (x : A.cochains.cycles k) :
    P.induced Q F k (A.cochains.classOf k x) = (S.absolute Q.commuting).groups.quotient (P.base Q F x.1) :=
  P.well_defined Q F k _ x (DFunLike.congr_fun ((A.cochains.classOf k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (A.cochains.surj k))).choose_spec _)

theorem horizontal (b : H) (x : A.cochains.Cohomology k) :
    P.induced Q F k ((F b).induced k x) = (S.connection Q.commuting).op b (P.induced Q F k x) := by
  obtain ⟨v,rfl⟩ := A.cochains.surj k x
  rw [FormalConnection.Vector.induced_class,induced_class,induced_class,P.connecting Q F v.2]
  rfl

end Probe

end Induced

/-!
## Pullback of the intrinsic formal Gauss–Manin operator
-/

section Source

open AlgebraicPairs Descent
open scoped Classical

variable {m n : ℕ} {K M : Type} [Field K] [Algebra ℂ K] [AddCommGroup M] [Module K M]
  (Q : Coframe.Coordinates ℂ K (Fin n)) (D : FormalConnection.Flat K M)

def intrinsic : Connection Q.calculus M where
  op i := D.apply (Q.component i)
  product i c x := D.leibniz (Q.component i) c x
  commute i j x := D.commutes (Q.component i) (Q.component j) (Q.commute i j) x

variable {J : Type} [Fintype J] {B : Cartan.Index J} {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  {A L : Covering m K} {S : Spread.Family K B R}

namespace Probe

variable (P : Probe A S)

def comp (f : Embeddings.Hom L A) : Probe L S where
  toLabels := P.toLabels
  ordinary := P.ordinary
  map j := (P.map j).comp (f.map (P.e j))
  zero j x hx := P.zero j _ (f.along _ hx)
  natural i j g := by rw [← AlgHom.comp_assoc,P.natural,AlgHom.comp_assoc,f.comm,← AlgHom.comp_assoc]

variable [∀ i, Algebra.FiniteType K (A.ring i)] (k : ℕ)

def ambient := P.comp (Embeddings.generators A).π

def lifts := fun b => FormalConnection.vector (Embeddings.generators A) (Q.component b)

def morph : Mixed.Hom (intrinsic Q (FormalConnection.gauss A k)) (S.connection Q.commuting) :=
  ⟨P.ambient.induced Q (lifts (A := A) Q) k,P.ambient.horizontal Q (lifts (A := A) Q) k⟩

theorem origin (h : Mixed.Origin (S.connection Q.commuting)) (hp : Function.Injective (P.morph Q k).map) :
    Mixed.Origin (intrinsic Q (FormalConnection.gauss A k)) := (P.morph Q k).subspace hp h

variable {r : ℕ} {Y : Fin n → Matrix (Fin r) (Fin r) K}

def sections (Z : Point.Sections (intrinsic Q (FormalConnection.gauss A k)) Y)
    (h : LinearIndependent K (fun j => (P.morph Q k).map (Z.z j))) : Point.Sections (S.connection Q.commuting) Y where
  z j := (P.morph Q k).map (Z.z j)
  independent := h
  rule i j := by rw [← (P.morph Q k).rule,Z.rule,map_sum]; simp only [map_smul]

end Probe

end Source

end
end SharpPeriods.FormalComparison
