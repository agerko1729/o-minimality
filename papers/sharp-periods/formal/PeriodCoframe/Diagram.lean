module

public import PeriodCoframe.Inverse

@[expose] public section

/-!
# Cohomology of an algebraic diagram
-/

namespace SharpPeriods.Coframe

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Algebraic forms of mixed degree
-/

section Series

open Cartan
open scoped Classical

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

/-- A tuple of forms, one for each exterior degree. On an ordinary
coordinate chart it is supported in degrees at most the dimension. -/
abbrev Series := ∀ d, DeRham.Omega K R d

variable {K R}

def next (f : ∀ n, DeRham.Omega K R n → DeRham.Omega K R (n+1)) (v : Series K R) : Series K R
  | 0 => 0
  | n+1 => f n (v n)

def differential := next (fun n => DeRham.d K R n)
def insert (a : R) := next (fun n => DeRham.wedge K a n)

namespace Coordinates

variable {I : Type} (P : Coordinates K R I)

def bundle : Series K R →ₗ[R] Form I R where
  toFun x v := P.encode v.length (x v.length) v
  map_add' x y := funext fun v => congrFun (map_add (P.encode _) (x v.length) (y v.length)) v
  map_smul' a x := funext fun v => congrFun (map_smul (P.encode _) a (x v.length)) v

variable (x : Series K R)

theorem cut_bundle (n : ℕ) : cut n (P.bundle x) = P.encode n (x n) := by
  funext v
  rw [cut_apply]
  by_cases h : v.length = n
  · subst n; rw [ite_eq_left rfl]; rfl
  · exact (ite_eq_right h).trans ((P.encode_form _).2 v h).symm

theorem bundle_at (v : List I) {n : ℕ} (h : v.length = n) : P.bundle x v = P.encode n (x n) v := h ▸ rfl

theorem skew : Skew (P.bundle x) := by
  intro u v i j
  let n := (u ++ i::j::v).length
  rw [P.bundle_at x _ (show (u ++ i::j::v).length = n from rfl),
    P.bundle_at x _ (show (u ++ j::i::v).length = n by simp [n])]
  exact (P.encode_form _).1 u v i j

variable [Fintype I] [CharZero K]

def separate : Form I R →ₗ[R] Series K R := LinearMap.pi fun n => (P.decode n).comp (cut n)

theorem separate_bundle : P.separate (P.bundle x) = x := by
  funext n
  change P.decode n (cut n (P.bundle x)) = x n
  rw [cut_bundle,decode_encode]

theorem faith : Function.Injective P.bundle := Function.LeftInverse.injective (fun x => P.separate_bundle x)

theorem bundle_separate {w : Form I R} (h : Skew w) : P.bundle (P.separate w) = w := by
  funext t
  change P.encode t.length (P.decode t.length (cut t.length w)) t = _
  rw [P.encode_decode ⟨h.cut _,cut_mem _ _⟩,cut_apply,ite_eq_left rfl]

def mixed : Series K R ≃ₗ[R] ↥(Cartan.forms I R) :=
  LinearEquiv.ofLinearMap (P.bundle.codRestrict (Cartan.forms I R) P.skew)
    (P.separate.comp (Cartan.forms I R).subtype)
    (LinearMap.ext fun w => Subtype.ext (P.bundle_separate w.2)) (LinearMap.ext (fun x => P.separate_bundle x))

include P in
theorem vanishes {d : ℕ} (hd : Fintype.card I < d) (w : DeRham.Omega K R d) : w = 0 := by
  apply P.injective d
  rw [map_zero]
  have he := P.encode_form w
  funext v
  by_cases e : v.length = d
  · exact Skew.vanish he.1 (unit_two K R) v (e.symm ▸ hd)
  · exact he.2 v e

end Coordinates

end Series

/-!
## Pulling back, differentiating, and inserting base differentials
-/

section Move

open Cartan

variable {I R : Type} [CommRing R]

theorem lower_only (u : I → R) (w : Form I R) (t : List I)
    (h : ∀ v, v.length+1 = t.length → w v = 0) : raise u w t = 0 := by
  induction t generalizing w with
  | nil => rfl
  | cons i t ih =>
    change ins i (raise u w) t = 0
    rw [lower,Pi.sub_apply,Pi.smul_apply,h _ rfl,smul_zero,ih (ins i w),sub_self]
    intro v hv
    exact h (i::v) (by simp only [List.length_cons,hv])

namespace Coordinates

variable {K : Type} [Field K] [Algebra K R] (P : Coordinates K R I) (x : Series K R)
  (f : ∀ n, DeRham.Omega K R n → DeRham.Omega K R (n+1)) (m : Form I R →+ Form I R)

theorem bundle_next (h : ∀ n z, P.encode (n+1) (f n z) = m (P.encode n z))
    (h₀ : ∀ (w : Form I R) (t : List I), (∀ v, v.length+1 = t.length → w v = 0) → m w t = 0) :
    P.bundle (next f x) = m (P.bundle x) := by
  funext t
  cases t with
  | nil =>
    change P.encode 0 0 [] = _
    rw [map_zero,h₀ _ _ (fun v hv => by simp at hv)]
    rfl
  | cons i t =>
    change P.encode (t.length+1) (f t.length (x t.length)) (i::t) = _
    rw [h,← sub_eq_zero,← Pi.sub_apply,← map_sub]
    exact h₀ _ _ (fun v hv => sub_eq_zero.mpr (P.bundle_at x v (Nat.succ.inj hv)).symm)

theorem bundle_d : P.bundle (differential x) = exterior P.frame (P.bundle x) :=
  P.bundle_next x _ _ (fun _ => P.encode_d) (fun _ => at_degree)

theorem bundle_insert (a : R) : P.bundle (insert a x) = raise (grad P.frame a) (P.bundle x) :=
  P.bundle_next x _ (raise (grad P.frame a)).toAddMonoidHom (fun _ => P.encode_wedge a) (lower_only _)

variable {J S : Type} [Fintype I] [CommRing S] [Algebra K S] (Q : Coordinates K S J)
  (m : Cartan.Map I J R S) (g : R →ₐ[K] S)

theorem bundle_pull (hg : m.ring = g.toRingHom) (h : m.Closed P.frame Q.frame) :
    Q.bundle (fun d => DeRham.pull g d (x d)) = m.pull (P.bundle x) := by
  funext t
  change Q.encode t.length (DeRham.pull _ _ _) t = _
  rw [P.encode_pull Q m g hg h,← P.cut_bundle,← m.cut,cut_apply,ite_eq_left rfl]

end Coordinates

end Move

/-!
## Finite diagrams of exterior powers
-/

section Diagram

open scoped Classical

variable {J : Type} [Fintype J] (K : Type) [Field K] (B : Cartan.Index J)
  (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

abbrev Terms := ∀ j, Series K (R j)

/-- No coordinates enter the algebraic differential. -/
structure Diagram where
  map : ∀ {i j}, B.below i j → (R i →ₐ[K] R j)
  comp : ∀ {i j k} (h : B.below i j) (g : B.below j k), (map g).comp (map h) = map (B.trans i j k h g)

namespace Diagram

variable {K B R} (T : Diagram K B R)

def cech : Cartan.Diagram B (fun j => Series K (R j)) where
  map h :=
    { toFun x n := DeRham.pull (T.map h) n (x n)
      map_zero' := funext fun _ => map_zero _
      map_add' _ _ := funext fun _ => map_add _ _ _ }
  comp h g x := funext fun d => (DeRham.pull_comp (T.map h) d (T.map g) (x d)).symm.trans (by rw [T.comp]; rfl)

def delta (v : Terms K R) : Terms K R :=
  fun j n => differential (v j) n + (-1:ℤ)^n • T.cech.boundary v j n

end Diagram

variable (I : J → Type) [∀ j, Fintype (I j)] {K B R}

structure Model (T : Diagram K B R) (A : Cartan.Data B I R) where
  coframe : ∀ j, Coordinates K (R j) (I j)
  frame : ∀ j, (coframe j).frame = A.frame j
  ring : ∀ {i j} (g : B.below i j), (A.map g).ring = (T.map g).toRingHom

namespace Model

variable {I} {T : Diagram K B R} {A : Cartan.Data B I R} (P : Model I T A)

def code : Terms K R →ₗ[K] Cartan.Cochains I R where
  toFun w j := (P.coframe j).bundle (w j)
  map_add' x y := funext fun j => map_add (P.coframe j).bundle (x j) (y j)
  map_smul' a x := funext fun j => ((P.coframe j).bundle.restrictScalars K).map_smul a (x j)

theorem alternates (x : Terms K R) : Cartan.Alternates (P.code x) := fun j => (P.coframe j).skew (x j)

theorem boundary (x : Terms K R) : P.code (T.cech.boundary x) = A.boundary (P.code x) := by
  funext j
  change (P.coframe j).bundle (∑ i, B.sign j i • T.cech.send j i (x i)) =
    ∑ i, B.sign j i • A.diagram.send j i ((P.coframe i).bundle (x i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (map_zsmul (P.coframe j).bundle (B.sign j i) _).trans ?_
  unfold Cartan.Diagram.send
  split
  · rename_i h
    have hc : (A.map h).Closed (P.coframe i).frame (P.coframe j).frame := by rw [P.frame,P.frame]; exact A.closed h
    exact congrArg _ ((P.coframe i).bundle_pull (x i) (P.coframe j) (A.map h) (T.map h) (P.ring h) hc)
  · simp

theorem signs (x : Terms K R) :
    P.code (fun j n => (-1:ℤ)^n • x j n) = Cartan.signs I R (P.code x) := by
  funext j t
  change (P.coframe j).encode t.length ((-1:ℤ)^t.length • x j t.length) t =
    (-1:R j)^t.length * (P.coframe j).encode t.length (x j t.length) t
  simp only [map_zsmul,Pi.smul_apply,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem internal (x : Terms K R) : P.code (fun j => differential (x j)) = A.internal (P.code x) := by
  funext j
  change (P.coframe j).bundle (differential _) = Cartan.exterior (A.frame j) _
  rw [← P.frame]; exact (P.coframe j).bundle_d _

theorem delta (x : Terms K R) : P.code (T.delta x) = A.differential (P.code x) := by
  change P.code ((fun j => differential (x j)) + (fun j n => (-1:ℤ)^n • T.cech.boundary x j n)) = _
  rw [map_add,P.internal,P.signs,P.boundary,A.differential_apply]

variable [CharZero K]

def back : Cartan.Cochains I R →ₗ[K] Terms K R where
  toFun x j := (P.coframe j).separate (x j)
  map_add' x y := funext fun j => map_add (P.coframe j).separate (x j) (y j)
  map_smul' a x := funext fun j => ((P.coframe j).separate.restrictScalars K).map_smul a (x j)

theorem back_code (x : Terms K R) : P.back (P.code x) = x :=
  funext fun j => (P.coframe j).separate_bundle (x j)

theorem code_back {x : Cartan.Cochains I R} (hx : Cartan.Alternates x) : P.code (P.back x) = x :=
  funext fun j => (P.coframe j).bundle_separate (hx j)

def cochains : Terms K R ≃ₗ[K] ↥(Cartan.alternating K I R) :=
  LinearEquiv.ofLinearMap (P.code.codRestrict (Cartan.alternating K I R) P.alternates)
    (P.back.comp (Cartan.alternating K I R).subtype)
    (LinearMap.ext fun w => Subtype.ext (P.code_back w.2)) (LinearMap.ext P.back_code)

theorem injective : Function.Injective P.code := Function.LeftInverse.injective P.back_code

end Model

end Diagram

/-!
## Isomorphisms on cohomology
-/

section Transfer

open Gauss

variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (C : Groups K M) (D : Groups K N) (f : M →ₗ[K] N)

structure Agreement : Prop where
  closed : ∀ x, f x ∈ D.closed ↔ x ∈ C.closed
  exact : ∀ x, f x ∈ D.exact ↔ x ∈ C.exact
  onto : ∀ b ∈ D.closed, ∃ x, f x = b

namespace Agreement

variable {C D f} (h : Agreement C D f)

def toClass (C : Groups K M) (D : Groups K N) (f : M →ₗ[K] N) :=
  D.quotient.comp (f.comp C.closed.subtype)

include h in
theorem kernel : (toClass C D f).ker = C.coboundaries := by
  ext x
  exact (D.class_zero ((h.closed _).mpr x.2)).trans (h.exact _)

def compare : C.Cohomology →ₗ[K] D.Cohomology := C.coboundaries.liftQ _ h.kernel.ge

theorem compare_class {x : M} (hx : x ∈ C.closed) : h.compare (C.quotient x) = D.quotient (f x) := by
  rw [show C.quotient x = _ from C.projects ⟨x,hx⟩]; rfl

theorem bijective : Function.Bijective h.compare := by
  constructor
  · intro x y he
    obtain ⟨a,ha,rfl⟩ := C.rep_exists x
    obtain ⟨b,hb,rfl⟩ := C.rep_exists y
    rw [h.compare_class ha,h.compare_class hb] at he
    apply (C.class_eq ha hb).mpr
    apply (h.exact (a-b)).mp
    rw [map_sub]
    exact (D.class_eq ((h.closed a).mpr ha) ((h.closed b).mpr hb)).mp he
  · intro y
    obtain ⟨b,hb,rfl⟩ := D.rep_exists y
    obtain ⟨a,rfl⟩ := h.onto b hb
    exact ⟨_,h.compare_class ((h.closed _).mp hb)⟩

def equiv : C.Cohomology ≃ₗ[K] D.Cohomology := LinearEquiv.ofBijective h.compare h.bijective

theorem apply {x : M} (hx : x ∈ C.closed) : h.equiv (C.quotient x) = D.quotient (f x) := h.compare_class hx

end Agreement

end Transfer

/-!
## Cohomology of an algebraic diagram
-/

section Groups

open scoped Classical

variable {J K : Type} [Fintype J] [Field K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

abbrev termsModule : Module K (Terms K R) := inferInstance

attribute [local instance] termsModule

namespace Diagram

variable (T : Diagram K B R)

structure Complex : Prop where
  add : ∀ x y, T.delta (x+y) = T.delta x + T.delta y
  smul : ∀ (a : K) x, T.delta (a • x) = a • T.delta x
  square : ∀ x, T.delta (T.delta x) = 0

def Closed (x : Terms K R) := T.delta x = 0

def Exact (x : Terms K R) := ∃ w, T.delta w = x

namespace Complex

variable {T} (h : T.Complex)

def d : Terms K R →ₗ[K] Terms K R where
  toFun := T.delta
  map_add' := h.add
  map_smul' := h.smul

def groups : Gauss.Groups K (Terms K R) where
  closed := h.d.ker
  exact := h.d.range
  le := by rintro _ ⟨w,rfl⟩; exact h.square w

end Complex
end Diagram

namespace Model

variable {I : J → Type} [∀ j, Fintype (I j)] {T : Diagram K B R} {A : Cartan.Data B I R} (P : Model I T A)

include P in
theorem relative : A.Relative K where
  scalar _ _ g c := by rw [P.ring]; exact (T.map g).commutes c
  const j i c := by rw [← P.frame]; exact (P.coframe j).base i c

variable [CharZero K]

include P in
theorem complex : T.Complex where
  add x y := by apply P.injective; simp only [map_add,P.delta]
  smul a x := by
    apply P.injective
    simp only [map_smul,P.delta]
    exact P.relative.d.map_smul _ _
  square x := by apply P.injective; rw [P.delta,P.delta,A.square (P.alternates _),map_zero]

theorem closed (x : Terms K R) : P.code x ∈ P.relative.groups.closed ↔ T.Closed x := by
  change Cartan.Alternates (P.code x) ∧ A.differential (P.code x) = 0 ↔ _
  rw [and_iff_right (P.alternates _),← P.delta,← map_zero P.code,P.injective.eq_iff]
  rfl

theorem exact_iff (x : Terms K R) : P.code x ∈ P.relative.groups.exact ↔ T.Exact x := by
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨P.back w,P.injective ?_⟩
    rw [P.delta,P.code_back hw]
    exact he
  · rintro ⟨w,rfl⟩; exact ⟨_,P.alternates w,(P.delta w).symm⟩

theorem agreement : Agreement P.complex.groups P.relative.groups P.code :=
  ⟨P.closed,P.exact_iff,fun _ hx => ⟨_,P.code_back hx.1⟩⟩

def cohomology := P.agreement.equiv

theorem compare_class {x : Terms K R} (hx : T.Closed x) :
    P.cohomology (P.complex.groups.quotient x) = P.relative.groups.quotient (P.code x) :=
  P.agreement.apply hx

end Model

end Groups

end
end SharpPeriods.Coframe
