module

public import PeriodCoframe.Filtration
public import PeriodFormalComparison.Lift
public import PeriodFormalConnection.Intrinsic

@[expose] public section

/-!
# Covers of pairs and their smooth probes
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Pullback of completed forms along a locus map
-/

section Read

open Cartan SharpPeriods.Coframe DeRham
open scoped Classical

variable {K A R : Type} [Field K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
  (f : A →ₐ[K] R) (Z : Ideal A) {I : Type}

def Vanishes := ∀ a ∈ Z, f a = 0

namespace Tangents

variable {f Z} (P : Tangents f I) (h : Vanishes f Z) {n : ℕ}

include h in
theorem kill {z : Omega K A n} (hz : z ∈ Adic.power Z _ 1) : P.apply n z = 0 := by
  refine Submodule.smul_induction_on hz (fun a ha x _ => ?_) (fun u v hu hv => ?_)
  · rw [pow_one] at ha
    rw [scale,h _ ha,zero_smul]
  · rw [map_add,hu,hv,add_zero]

def value (z : Completed K Z n) := P.apply n (Adic.approx Z 1 z)

include h in
theorem reads {z : Completed K Z n} {x : Omega K A n} (hx : Adic.Lifts Z 1 z x) :
    P.value z = P.apply n x := by
  unfold value
  have he := P.kill h ((Adic.lifts Z 1 z).dif hx)
  rw [map_sub,sub_eq_zero] at he
  exact he

def read (n : ℕ) : Completed K Z n →ₗ[K] Form I R where
  toFun := P.value
  map_add' x y := by
    rw [P.reads h ((Adic.lifts Z 1 x).add (Adic.lifts Z 1 y)),map_add]
    rfl
  map_smul' c x := by
    rw [← algebraMap_smul A c x,P.reads h ((Adic.lifts Z 1 x).smul _),scale,f.commutes,algebraMap_smul]
    rfl

theorem lifted {z : Completed K Z n} {x : Omega K A n} (hx : Adic.Lifts Z 1 z x) :
    P.read h n z = P.apply n x := P.reads h hx

theorem regular (z : Completed K Z n) : P.read h n z ∈ Proper.forms I R n := P.form _

end Tangents

end Read

/-!
## Differentiation after restriction from a completed ambient ring
-/

section Chain

open Cartan DeRham
open scoped Classical

namespace Above

variable {K H I A R : Type} [Field K] [Algebra ℂ K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
  {f : A →ₐ[K] R} {T : Frame H A} {D : Frame (H⊕I) R} (h : Above f T D)
  {Z : Ideal A} (hf : Vanishes f Z) {n : ℕ} (w : Completed K Z n)

omit [Algebra ℂ K] in
theorem vertical_d (P : Coframe.Coordinates K R I) (he : P.frame = rel D) :
    Cartan.vertical (Cartan.exterior D (h.liftForm.read hf n w)) =
    Cartan.vertical (h.liftForm.read hf (n+1) (differentiate K Z n w)) := by
  have hh := Adic.lifts Z 2 w
  have hd := d_lift (r := 1) hh
  rw [vertical_exterior,h.liftForm.lifted hf (hh.lower (by decide)),h.liftForm.lifted hf hd,
    h.vertical P he,h.vertical P he,DeRham.pull_d,P.encode_d,he]

theorem first_d (b : H) {τ : Derivation ℂ K K} (F : FormalConnection.Lift τ A) (he : F.rate = (T b).op) :
    first b (Cartan.exterior D (h.liftForm.read hf n w)) =
    Cartan.vertical (h.liftForm.read hf n (F.complete Z n w)) +
      first b (h.liftForm.read hf (n+1) (differentiate K Z n w)) := by
  have hl : Lie (T := T) b F.lie := by
    refine ⟨F.lie_nil,fun _ a x => ?_,fun _ a v => ?_⟩
    · rw [← he]; exact F.lie_scale a x
    · rw [← he]; exact F.lie_cons a v
  have hh := Adic.lifts Z 2 w
  rw [h.liftForm.lifted hf (hh.lower (by decide)),h.liftForm.lifted hf (F.read (r := 1) hh),
    h.liftForm.lifted hf (d_lift (r := 1) hh),h.lie b hl]

variable {L B S : Type} [Fintype H] [Fintype I] [CommRing B] [CommRing S] [Algebra K B] [Algebra K S]
  {g : B →ₐ[K] S} {U : Frame H B} {E : Frame (H⊕L) S} (k : Above g U E)
  {Y : Ideal B} (hg : Vanishes g Y) (M : Cartan.Map (H⊕I) (H⊕L) R S) (p : A →ₐ[K] B)
  (he : ∀ a, M.ring (f a) = g (p a)) (hd : ∀ i a, (U i).op (p a) = p ((T i).op a))
  (ha : M.Adapted) (hc : M.Closed D E) (hp : Z ≤ Y.comap p)

omit [Algebra ℂ K] in
include he hd ha hc in
theorem commute_read :
    M.pull (h.liftForm.read hf n w) = k.liftForm.read hg n (transfer p hp n w) := by
  have hh := Adic.lifts Z 1 w
  rw [h.liftForm.lifted hf hh,k.liftForm.lifted hg (pull_lift p hp hh)]
  exact h.natural k M p he hd ha hc _

end Above

end Chain

/-!
## Exterior degree in the lifted cochain model
-/

section Layer

open Cartan

variable {J K H : Type} [Field K] {I R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

theorem ext_layer {x y : Cochains I R} (h : ∀ n, layer K I R n x = layer K I R n y) : x = y := by
  funext j t
  simpa only [layer_at,ite_true] using congrFun (congrFun (h t.length) j) t

theorem layer_base (n : ℕ) (x : Cochains (total H I) R) :
    layer K I R n (base x) = base (layer K _ R n x) := by
  funext j t
  change (if t.length = n then x j (t.map Sum.inr) else 0) = cut n (x j) (t.map Sum.inr)
  rw [cut_apply,List.length_map]

theorem layer_one (n : ℕ) (x : Cochains (total H I) R) (b : H) :
    layer K I R n (one b x) = one b (layer K _ R (n+1) x) := by
  funext j t
  change (if t.length = n then x j (.inl b :: t.map Sum.inr) else 0) = cut (n+1) (x j) (.inl b :: t.map Sum.inr)
  simp only [cut_apply,List.length_cons,List.length_map,Nat.add_right_cancel_iff]

variable [Fintype J] [∀ j, Fintype (I j)] {B : Index J} (T : Data B I R)

theorem internal_zero (x : Cochains I R) : layer K I R 0 (T.internal x) = 0 :=
  T.layer_internal _ _ (fun n hn => (Nat.not_lt_zero n hn).elim)

theorem internal_step (n : ℕ) (x : Cochains I R) :
    layer K I R (n+1) (T.internal x) = T.internal (layer K I R n x) := by
  funext j t
  change cut (n+1) (exterior (T.frame j) (x j)) t = exterior (T.frame j) (cut n (x j)) t
  rw [cut_apply]
  split
  · rename_i ht
    rw [← sub_eq_zero,← Pi.sub_apply,← map_sub]
    exact at_degree t (fun v hv => by rw [Pi.sub_apply,cut_apply,ite_eq_left (by omega),sub_self])
  · rename_i ht
    exact (at_degree _ (fun v hv => cut_mem n (x j) v (by omega))).symm

end Layer

/-!
## Covers of pairs and their smooth probes
-/

section Model

open Cartan AlgebraicPairs
open scoped Classical

variable {J : Type} [Fintype J] (B : Cartan.Index J) (m : ℕ)

/-- A relabeling of the vertices with a possible sign change
between the two conventions for the cone. -/
structure Labels where
  e : J ≃ Cech.Index m
  orientation : J → ℤ
  square : ∀ j, orientation j * orientation j = 1
  below : ∀ i j, B.below i j → Le (e i) (e j)
  back : ∀ i j, Cech.Adj (e i) (e j) → B.below i j
  sign : ∀ i j, (B.sign j i : ℂ) * orientation i = orientation j * Cech.coefficient (e i) (e j)

variable {B m}

namespace Labels

variable (G : Labels B m)

def parity (j : J) : ℤ := (-1) ^ Cech.level (G.e j)

def phase (j : J) (n : ℕ) := G.orientation j * (G.parity j)^n

theorem parity_square (j : J) : G.parity j * G.parity j = 1 := by
  rw [parity,← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem phase_square (j : J) (n : ℕ) : G.phase j n * G.phase j n = 1 := by
  rw [phase,mul_mul_mul_comm,G.square,← mul_pow,G.parity_square,one_pow,mul_one]

theorem phase_next (j : J) (n : ℕ) : G.phase j (n+1) * G.parity j = G.phase j n := by
  simp only [phase,pow_succ,mul_assoc,G.parity_square,mul_one]

theorem phase_edge (i j : J) (n : ℕ) :
    ((G.phase j n : ℤ):ℂ) * Cech.coefficient (G.e i) (G.e j) = ((-1:ℤ)^n * B.sign j i * G.phase i n : ℤ) := by
  have hs := G.sign i j
  by_cases he : Cech.Adj (G.e i) (G.e j)
  · have hi : G.parity j = (-1:ℤ) * G.parity i := by rw [parity,he.order,pow_succ,mul_comm];rfl
    simp only [phase,hi,Int.cast_mul,Int.cast_pow,mul_pow]
    linear_combination - ((-1:ℤ):ℂ)^n * (G.parity i:ℂ)^n * hs
  · rw [Cech.coefficient_zero he,mul_zero] at hs ⊢
    simp only [phase,Int.cast_mul]
    rw [mul_assoc,← mul_assoc (↑(B.sign j i):ℂ),hs,zero_mul,mul_zero]

end Labels

variable {K : Type} [Field K] [Algebra ℂ K] {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (A : Covering m K) (S : Spread.Family K B R)

/-- A smooth test diagram mapping into a possibly singular
pair. Its affine maps annihilate the ideals of the pair. -/
structure Probe extends Labels B m where
  ordinary : Coframe.Ordinary S
  map : ∀ j, A.ring (e j) →ₐ[K] R j
  zero : ∀ j, Vanishes (map j) (A.ideal (e j))
  natural : ∀ i j (g : B.below i j), (S.map g).comp (map i) = (map j).comp (A.restrict _ _ (below i j g))

namespace Probe

variable {A S} (P : Probe A S) {H : Type} [Fintype H] (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

def frame (j : J) : Cartan.Frame H (A.ring (P.e j)) := fun b =>
  ⟨((F b).lift (P.e j)).rate,by intro a x; rw [FormalConnection.Lift.product,mul_comm x,add_comm]⟩

omit [Fintype H] in
theorem above (j : J) : Above (P.map j) (P.frame Q F j) ((S.patch j).frame Q.calculus) where
  commute := (S.patch j).commutes Q.commuting
  base i c := (S.patch j).frame_const _ i c
  lift i c := by
    change _ = P.map j (((F i).lift (P.e j)).rate _)
    rw [(S.patch j).frame_lift,FormalConnection.Lift.base,AlgHom.commutes]
    rfl

def read (j : J) (n : ℕ) := (P.above Q F j).liftForm.read (P.zero j) n

def piece (j : J) (n : ℕ) (w : A.cochains.Space n (P.e j)) := P.toLabels.phase j n • P.read Q F j n w

def absolute : A.cochains.Cochain →ₗ[K] Cochains (total H S.I) R where
  toFun w j t := P.piece Q F j t.length (w t.length (P.e j)) t
  map_add' a b := by
    funext j t
    simp only [piece,Pi.add_apply,map_add,smul_add]
  map_smul' c a := by
    funext j t
    simp only [piece,RingHom.id_apply,Pi.smul_apply,map_smul]
    exact smul_comm _ _ _

def base : A.cochains.Cochain →ₗ[K] Cochains S.I R where
  toFun w := Cartan.base (P.absolute Q F w)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' _ _ := by rw [map_smul]; rfl

end Probe

end Model

end
end SharpPeriods.FormalComparison
