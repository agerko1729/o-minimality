module

public import PeriodDeRham
public import PeriodDiagramAtlas
public import PeriodHartshorne.Reduction
public import PeriodHartshorne.Grid

@[expose] public section

/-!
# Finite diagrams of affine rings and ideals

The maps on the rings go contravariantly.
They preserve the ideals of the respective
loci. Weights come from the base ring and
are constant along the fibers.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic
open scoped Classical

namespace SharpPeriods.Hartshorne

variable (G : Diagram.Shape) (K : Type) [CommRing K]

structure Algebras where
  ring : G.Node → Type
  [comm : ∀ i, CommRing (ring i)]
  [alg : ∀ i, Algebra K (ring i)]
  ideal : ∀ i, Ideal (ring i)
  map : ∀ i j, G.Edge i j → ring i →ₐ[K] ring j
  along : ∀ i j e, ideal i ≤ (ideal j).comap (map i j e)
  weight : ∀ i j, G.Edge i j → K

attribute [instance] Algebras.comm Algebras.alg

namespace Algebras

variable {G K} (R : Algebras G K) (n : ℕ) (i j : G.Node) (e : G.Edge i j)

abbrev Space := Completed K (R.ideal i) n

def forward := transfer (R.map i j e) (R.along i j e) n

def sign := (-1:R.ring i)^(G.level i)

def scalar := algebraMap K (R.ring j) (R.weight i j e)

abbrev Cochain := ∀ n i, R.Space n i

def vertical (u : R.Cochain) : (n : ℕ) → R.Space n i
  | 0 => 0
  | n+1 => differentiate K (R.ideal i) n (u n i)

def horizontal (u : R.Cochain) := ∑ i, ∑ e, R.scalar i j e • R.forward n i j e (u n i)

def diff (u : R.Cochain) : R.Cochain := fun n j =>
  R.sign j • R.vertical j u n + R.horizontal n j u

def Closed (k : ℕ) (u : R.Cochain) := ∀ n j, n+G.level j = k+1 → R.diff u n j = 0

def Represents (u : R.Cochain) (v : ∀ n i, Raw (R.ring i) n) :=
  ∀ n i, Adic.Lifts (R.ideal i) 2 (u n i) (project K (R.ring i) n (v n i))

theorem representatives (u : R.Cochain) : ∃ v, R.Represents u v := by
  choose w hw using fun n i => symbol_surj K (Adic.approx (R.ideal i) 2 (u n i))
  exact ⟨w,fun n i => by rw [hw]; exact Adic.lifts _ _ _⟩

end Algebras

end SharpPeriods.Hartshorne

end

/-!
## A single chart for a representative by words

The field on the receiving space is linear. Its
exterior derivative inserts the coefficient as a
leading coordinate in each determinant.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic Filter
open scoped Classical Topology

namespace SharpPeriods.Hartshorne

variable {K A : Type} [CommRing A] {a m n q : ℕ} (w : Raw A n)

abbrev width := places (elements w)

abbrev D := pick (elements w)

def linear : RealSpace (width w) →ₗ[ℝ] Form n (width w) ℂ :=
  ∑ v ∈ w.support, term (D w (w v)) (D w ∘ v)

theorem linear_apply (x : RealSpace (width w)) (u : Fin n → RealSpace (width w)) :
    linear w x u = ∑ v ∈ w.support, D w (w v) x * volume (D w ∘ v) u := by
  simp only [linear,LinearMap.sum_apply,ContinuousAlternatingMap.sum_apply,term_apply]

theorem deriv_apply (x : RealSpace (width w)) (u : Fin (n+1) → RealSpace (width w)) :
    extDeriv (linear w) x u = ∑ v ∈ w.support, volume (D w ∘ Fin.cons (w v) v) u := by
  rw [linear_d]
  simp only [linear_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : D w ∘ Fin.cons (w v) v = Fin.cons (D w (w v)) (D w ∘ v) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [he,expand]
  simp only [mul_assoc]

variable (V : A → RealSpace (a+m) → ℂ)

def chart : Chart a n m where
  width := width w
  source := univ
  map := grid (elements w) V
  constant := 0
  tensors i := linear w (frame (width w) i)

theorem chart_field : (chart w V).field = linear w := by
  funext x
  change RealSpace (width w) at x
  change 0 + ∑ i, x i • linear w (frame (width w) i) = linear w x
  simp only [zero_add,← map_smul,← map_sum]
  have he : ∑ i, x i • frame (width w) i = x := by
    simpa only [frame,Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin (width w))).sum_repr x
  rw [he]

def atlas : Atlas a n m := ⟨1,fun _ => chart w V⟩

def slice (t : RealSpace a) (b : A) (x : RealSpace m) := V b (Fin.append t x)

variable {V} [CommRing K] [Algebra K A] {S : Set (RealSpace m)} {t : RealSpace a}
    (R : Reads K A S (slice V t))

include R in
theorem regular : (atlas w V).Regular t S := by
  refine ⟨fun _ _ => ⟨⟨0,by exact Nat.zero_lt_one⟩,mem_univ _⟩,fun _ x hx _ => ?_,fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨g,hg,he⟩ := grid_smooth (elements w) (fun i _ => R.smooth x hx i)
  exact ⟨⟨g,hg,he.mono fun _ hy hs => ⟨mem_univ _,hy hs⟩⟩⟩

end SharpPeriods.Hartshorne

end

/-!
## Comparing chart and algebraic evaluations

The chart and the Kähler model yield the same
form and the same exterior derivative on every
test germ through the locus.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic Filter
open SharpPeriods.Stokes SharpPeriods.Forms
open scoped Classical Topology

namespace SharpPeriods.Hartshorne

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a m n q k : ℕ}
    {V : A → RealSpace (a+m) → ℂ} {S : Set (RealSpace m)} {t : RealSpace a}
    (w : Raw A n) (R : Reads K A S (slice V t)) (f : Test S q)

abbrev surface (w : Raw A n) (V : A → RealSpace (a+m) → ℂ) (t : RealSpace a) (f : Test S q) :=
  grid (elements w) (slice V t) ∘ f.map

include R in
theorem surface_diff : DifferentiableAt ℝ (surface w V t f) f.point :=
  (SmoothValue.germ f (grid_smooth _ (fun b _ => R.smooth _ f.mem b))).differentiableAt (by simp)

theorem picked {b : A} (hb : b ∈ elements w) :
    D w b ∘ surface w V t f = slice V t b ∘ f.map :=
  funext fun _ => pick_at _ _ _ hb

theorem direction (v : Fin k → RealSpace q) {b : A} (hb : b ∈ elements w) (i : Fin k) :
    D w b (fderiv ℝ (surface w V t f) f.point (v i)) = (R.sample f v).tangent b i := by
  have he := ((D w b).hasFDerivAt.comp f.point (surface_diff w R f).hasFDerivAt).fderiv
  rw [picked w f hb] at he
  exact (DFunLike.congr_fun he (v i)).symm

theorem read_matrix (v : Fin k → RealSpace q) (u : Word A k) (hu : ∀ i, u i ∈ elements w) :
    volume (D w ∘ u) (fderiv ℝ (surface w V t f) f.point ∘ v) = (R.sample f v).det u := by
  rw [volume_eq]
  refine congrArg Matrix.det (funext fun i => funext fun j => ?_)
  exact direction w R f v (hu i) j

theorem read_value (v : Fin n → RealSpace q) :
    (chart w V).value t f v = (R.sample f v).read (project K A n w) := by
  unfold Chart.value pullback
  rw [chart_field]
  change linear w (surface w V t f f.point) (fderiv ℝ (surface w V t f) f.point ∘ v) = _
  rw [linear_apply,Sample.read_project]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [read_matrix w R f v u (word_mem hu),R.point_apply f v]
  exact congrArg (· * _) (congrFun (picked w f (coeff_mem hu)) f.point)

theorem read_derivative (v : Fin (n+1) → RealSpace q) :
    (chart w V).derivative t f v = (R.sample f v).read (d K A n (project K A n w)) := by
  unfold Chart.derivative pullback
  rw [chart_field]
  change extDeriv (linear w) (surface w V t f f.point) (fderiv ℝ (surface w V t f) f.point ∘ v) = _
  rw [deriv_apply,Sample.read_d]
  exact Finset.sum_congr rfl fun u hu => read_matrix w R f v _ (lead_mem hu)

end SharpPeriods.Hartshorne

end

/-!
## Realizing the affine rings on a diagram of spaces

The arrow on points and the homomorphism on
rings must agree after evaluation. No ambient
extension of the arrow is required.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic Filter
open scoped Classical Topology

namespace SharpPeriods.Hartshorne

variable {G : Diagram.Shape} {a n k : ℕ} {K : Type} [CommRing K]
    {B : Diagram.Bundle G (RealSpace a)} (F : Diagram.Coordinates B) (R : Algebras G K) (U : Set (RealSpace a))

structure Realization where
  value : ∀ i, R.ring i → RealSpace (a+F.dim i) → ℂ
  reads : ∀ t ∈ U, ∀ i, Reads K (R.ring i) (range (F.place t i)) (slice (value i) t)
  zero : ∀ t ∈ U, ∀ i b, b ∈ R.ideal i → ∀ x, slice (value i) t b (F.place t i x) = 0
  weight : ∀ t ∈ U, ∀ i j e x, slice (value j) t (R.scalar i j e) (F.place t j x) = G.weight i j e
  arrows : ∀ t ∈ U, ∀ i j e b x,
    slice (value i) t b (F.place t i (B.map i j e t x)) = slice (value j) t (R.map i j e b) (F.place t j x)

namespace Realization

variable {F R U} (M : Realization F R U) {t : RealSpace a} (ht : t ∈ U)
    {j : G.Node} {q : ℕ} (f : Test (range (F.place t j)) q) (v : Fin n → RealSpace q)

def sample := (M.reads t ht j).sample f v

theorem along : (M.sample ht f v).Along (R.ideal j) := by
  apply Reads.along
  rintro b hb _ ⟨x,rfl⟩
  exact M.zero _ ht _ _ hb x

def eval : R.Space n j →+ ℂ := (M.sample ht f v).evaluate (M.along ht f v)

theorem sign (x : R.Space n j) :
    M.eval ht f v (R.sign j • x) = G.sign j * M.eval ht f v x := by
  unfold eval
  rw [Sample.scale,Algebras.sign,map_pow,map_neg,map_one]
  rfl

theorem scalar {i : G.Node} (e : G.Edge i j) (x : R.Space n j) :
    M.eval ht f v (R.scalar i j e • x) = G.weight i j e * M.eval ht f v x := by
  unfold eval
  have hu : (M.sample ht f v).point (R.scalar i j e) = slice (M.value j) t (R.scalar i j e) f.atPoint :=
    (M.reads t ht j).point_apply _ _ _
  rw [Sample.scale,hu]
  obtain ⟨x,hx⟩ := f.mem
  rw [← hx,M.weight t ht]

abbrev Representatives (R : Algebras G K) := ∀ n i, Raw (R.ring i) n

def forms (w : Representatives R) : Diagram.Charted.Forms F := fun n i => atlas (w n i) (M.value i)

include ht in
theorem smooth (w : Representatives R) : (M.forms w).Regular t k :=
  fun n i _ => regular (w n i) (M.reads t ht i)

variable {u : R.Cochain} {w : Representatives R} (hw : R.Represents u w)

include hw in
theorem read : Diagram.Charted.chooseValue (M.forms w n j) t f v = M.eval ht f v (u n j) := by
  have he := (regular (w n j) (M.reads t ht j)).cover _ f.mem
  unfold forms
  rw [Diagram.Charted.chooseValue,dite_eq_left he]
  unfold eval
  rw [Sample.compute _ _ (by decide : 1 ≤ 2) (hw n j)]
  exact read_value _ _ f v

include hw in
theorem vertical :
    Diagram.Charted.chooseBoundary n (M.forms w n.pred j) t f v = M.eval ht f v (R.vertical j u n) := by
  have he := (regular (w n.pred j) (M.reads t ht j)).cover _ f.mem
  unfold forms
  rw [Diagram.Charted.chooseBoundary,dite_eq_left he]
  cases n with
  | zero =>
    rw [Algebras.vertical,map_zero]
    rfl
  | succ n =>
    rw [Algebras.vertical,eval,Sample.on_derivative _ _ (hw n j)]
    exact read_derivative _ _ f v

end Realization

end SharpPeriods.Hartshorne