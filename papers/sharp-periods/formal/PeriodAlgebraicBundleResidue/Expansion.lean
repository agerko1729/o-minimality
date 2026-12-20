module

public import PeriodAlgebraicBundleResidue.Sheet

@[expose] public section

/-! # Replacing algebraic coefficients by polynomial variables -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open MvPolynomial AlgebraicBundleShear
namespace Expansion

variable {K L R T U : Type} [Field K] [Field L] [CommRing R] [Algebra K R] [Algebra L R]
  (u : T → L) (z : U → R) (s : Finset L)

abbrev I (T U : Type) (s : Finset L) := (T ⊕ s) ⊕ U
def a : T ⊕ s → L := Sum.elim u Subtype.val
def base : T ⊕ s → R := algebraMap L R ∘ a u s
def point : I T U s → R := Sum.elim (base u s) z

def Expresses (p : MvPolynomial U L) (q : MvPolynomial (I T U s) K) :=
  aeval (point u z s) q = aeval z p ∧
    ∀ j, aeval (point u z s) (pderiv (.inr j) q) = aeval z (pderiv j p)

variable {u z s}

theorem Expresses.constant (c : L) (hc : c ∈ s) :
    Expresses (K := K) u z s (C c) (X (.inl (.inr ⟨c,hc⟩))) := by
  constructor
  · simp [point,base,a]
  · intro j; simp

theorem Expresses.variable' (i : U) : Expresses (K := K) u z s (X i) (X (.inr i)) := by
  constructor
  · simp [point]
  · intro j; by_cases h : i=j <;> simp [h]

variable {p p' : MvPolynomial U L} {q q' : MvPolynomial (I T U s) K}

theorem Expresses.add (h : Expresses u z s p q) (g : Expresses u z s p' q') :
    Expresses u z s (p+p') (q+q') :=
  ⟨by rw [map_add,h.1,g.1,map_add],fun j => by simp only [map_add,h.2,g.2]⟩

theorem Expresses.mul (h : Expresses u z s p q) (g : Expresses u z s p' q') :
    Expresses u z s (p*p') (q*q') :=
  ⟨by rw [map_mul,h.1,g.1,map_mul],fun j => by simp only [pderiv_mul,map_mul,map_add,h.1,h.2,g.1,g.2]⟩

variable (u z)

theorem polynomial (p : MvPolynomial U L) :
    ∀ᶠ s : Finset L in Filter.atTop, ∃ q, Expresses (K := K) u z s p q := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    filter_upwards [Filter.eventually_ge_atTop ({c} : Finset L)] with s hs
    exact ⟨_,Expresses.constant c (hs (Finset.mem_singleton_self c))⟩
  | add p p' h g =>
    filter_upwards [h,g] with s hs gs
    obtain ⟨q,hq⟩ := hs
    obtain ⟨q',hq'⟩ := gs
    exact ⟨_,hq.add hq'⟩
  | mul_X p i h =>
    filter_upwards [h] with s hs
    obtain ⟨q,hq⟩ := hs
    exact ⟨_,hq.mul (Expresses.variable' i)⟩

variable [Algebra K L] [IsScalarTower K L R] (s)

theorem scalar_eval (p : MvPolynomial (T ⊕ s) K) :
    aeval (base (R := R) u s) p = algebraMap L R (aeval (a u s) p) := by
  let f := IsScalarTower.toAlgHom K L R
  change aeval (fun i => f (a u s i)) p = f _
  rw [← comp_aeval]
  rfl

theorem scalar_unit [Fintype T] (q : T ⊕ s → MvPolynomial (T ⊕ s) K)
    (h : IsUnit (jacobian (a u s) q).det) : IsUnit (jacobian (base (R := R) u s) q).det := by
  have he : jacobian (base (R := R) u s) q = (algebraMap L R).mapMatrix (jacobian (a u s) q) :=
    Matrix.ext fun _ _ => scalar_eval u s _
  rw [he,← RingHom.map_det]
  exact h.map _

end Expansion

end SharpPeriods.AlgebraicBundleResidue


end

/-! ## A simultaneous polynomial sheet for an ordinary family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open MvPolynomial
namespace Expansion

variable {K F L R T : Type} [Field K] [Field F] [Field L] [Algebra F L] [Algebra K L]
    [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R] [Fintype T]
    (Q : Coframe.Coordinates K L T) (P : Spread.Smooth L R) (o : P.logarithmic = ∅)

abbrev Z := Fin P.patch.m
abbrev Axes (s : Finset L) := I T (Z P) s
def label (s : Finset L) : T ⊕ P.Index ↪ Axes (T := T) P s :=
  ⟨Sum.elim (fun i => .inl (.inl i)) (fun i => .inr i.val),by
    rintro (i|i) (j|j) h
    · exact congrArg _ (Sum.inl_injective (Sum.inl_injective h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inl_ne_inr h.symm).elim
    · exact congrArg _ (Subtype.ext (Sum.inr_injective h))⟩

theorem coord (p : MvPolynomial (Z P) L) : aeval P.toLocal.coord p = P.patch.poly p := by
  let f : MvPolynomial (Z P) L →ₐ[L] R := { P.patch.poly with commutes' := P.scalar }
  exact DFunLike.congr_fun (aeval_unique f).symm p

variable (s : Finset L)
  (p : s → MvPolynomial (Option T) K) (q : Z P → MvPolynomial (Axes (T := T) P s) K)
  (hp : ∀ i : s, aeval (Coefficient.atX Q.x i.val) (p i) = 0)
  (hd : ∀ i : s, aeval (Coefficient.atX Q.x i.val) (pderiv none (p i)) ≠ 0)
  (hq : ∀ i, Expresses Q.x P.toLocal.coord s (P.patch.chart i) (q i))

private theorem eqDet {W A : Type} [CommRing A] {d e : DecidableEq W} {f g : Fintype W}
    (M : Matrix W W A) (h : IsUnit (@Matrix.det W d f A _ M)) : IsUnit (@Matrix.det W e g A _ M) := by
  rw [Subsingleton.elim e d,Subsingleton.elim g f]
  exact h

def chart : Chart (Q.absolute P o) (Axes (T := T) P s) where
  z := point Q.x P.toLocal.coord s
  q := Blocks.join (Coefficient.system p) q
  unit := by
    have hg := Coefficient.unit Q.x Subtype.val p hd
    have hh := scalar_unit (R := R) Q.x s _ (eqDet _ hg)
    have he : Blocks.diagonal (base Q.x s) P.toLocal.coord q = Arithmetic.jacobian P.patch.poly P.patch.chart := by
      ext i j
      exact ((hq i).2 j).trans (coord P _)
    have hv : IsUnit (Blocks.diagonal (base Q.x s) P.toLocal.coord q).det := by
      rw [he]
      exact P.patch.unit
    have hw := Blocks.unit (base Q.x s) P.toLocal.coord (Coefficient.system p) q (eqDet _ hh) (eqDet _ hv)
    exact eqDet _ hw
  label := label P s
  value i := by
    cases i with
    | inl i =>
      change aeval (Sum.elim (base Q.x s) P.toLocal.coord) (Blocks.join (Coefficient.system p) q (.inl (.inl i))) = _
      rw [Blocks.eval_left,scalar_eval,Coefficient.system,a,Blocks.eval_left,aeval_X]
      rfl
    | inr i => exact (hq i.val).1.trans (coord P _)
  zero i hi := by
    rcases i with (i|i)|i
    · exact (hi ⟨.inl i,rfl⟩).elim
    · change aeval (Sum.elim (base Q.x s) P.toLocal.coord) (Blocks.join (Coefficient.system p) q (.inl (.inr i))) = _
      rw [Blocks.eval_left,scalar_eval]
      change algebraMap L R (aeval (Sum.elim Q.x Subtype.val) (rename (Coefficient.index i) (p i))) = 0
      rw [Coefficient.evaluate,hp,map_zero]
    · have he : i ∈ P.slots := by
        by_contra h
        exact hi ⟨.inr ⟨i,h⟩,rfl⟩
      exact (hq _).1.trans ((coord P _).trans (P.equation he))

variable [Algebra.IsSeparable F L]
theorem sheets (h : Coefficient.Dense (K := K) (F := F) Q.x) :
    ∀ᶠ s : Finset L in Filter.atTop, ∃ A : Chart (Q.absolute P o) (Axes (T := T) P s),
      A.z = point Q.x P.toLocal.coord s := by
  filter_upwards [Filter.eventually_all.mpr (fun i => polynomial (K := K) Q.x P.toLocal.coord (P.patch.chart i))] with s hs
  choose q hq using hs
  choose p hp hd using fun i : s => Coefficient.equation Q.x h i.val (Algebra.IsSeparable.isSeparable F i.val)
  exact ⟨chart Q P o s p q hp hd hq,rfl⟩

end Expansion

end SharpPeriods.AlgebraicBundleResidue


end

/-! ## Clearing denominators of a smooth affine algebra over a function field -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open MvPolynomial
namespace Fraction
variable {K F L R T : Type} [Field K] [Field F] [Field L] [Algebra F L] [Algebra K L]
    [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R]
    (u : T → L) (A : Subalgebra K R)

def base := (aeval (R := K) u).range
def Supported := ∀ b ∈ base (K := K) u, algebraMap L R b ∈ A

def fraction (h : Supported u A) : Subalgebra K R where
  carrier := {x | ∃ b ∈ base (K := K) u, b ≠ 0 ∧ algebraMap L R b * x ∈ A}
  zero_mem' := ⟨1,Subalgebra.one_mem _,one_ne_zero,by simp⟩
  one_mem' := ⟨1,Subalgebra.one_mem _,one_ne_zero,by simp⟩
  algebraMap_mem' a := ⟨1,Subalgebra.one_mem _,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,ha',hx⟩ ⟨b,hb,hb',hy⟩
    refine ⟨a*b,Subalgebra.mul_mem _ ha hb,mul_ne_zero ha' hb',?_⟩
    rw [map_mul,mul_add,mul_right_comm _ _ x,mul_assoc _ _ y]
    exact A.add_mem (A.mul_mem hx (h _ hb)) (A.mul_mem (h _ ha) hy)
  mul_mem' := by
    rintro x y ⟨a,ha,ha',hx⟩ ⟨b,hb,hb',hy⟩
    exact ⟨a*b,Subalgebra.mul_mem _ ha hb,mul_ne_zero ha' hb',by rw [map_mul,mul_mul_mul_comm]; exact A.mul_mem hx hy⟩

variable (h : Supported u A)
omit [IsScalarTower K L R] in
theorem includes : A ≤ fraction u A h := fun _ hx => ⟨1,Subalgebra.one_mem _,one_ne_zero,by simpa using hx⟩

omit [IsScalarTower K L R] in
theorem constants (hf : Coefficient.Dense (K := K) (F := F) u) [Module.Finite F L]
    (hb : ∀ i, algebraMap L R (Module.finBasis F L i) ∈ A) (x : L) :
    algebraMap L R x ∈ fraction u A h := by
  let B := fraction u A h
  have hs (a : F) : algebraMap L R (algebraMap F L a) ∈ B := by
    obtain ⟨b,c,hb',hc⟩ := hf a
    refine ⟨aeval u b,⟨b,rfl⟩,hb',?_⟩
    rw [← map_mul,← hc]
    exact h _ ⟨c,rfl⟩
  rw [← (Module.finBasis F L).sum_repr x,map_sum]
  refine B.sum_mem fun i _ => ?_
  rw [Algebra.smul_def,map_mul]
  exact B.mul_mem (hs _) (includes u A h (hb i))

theorem supported (s : Finset L) {U : Type} (z : U → R) :
    Supported u (aeval (R := K) (Expansion.point u z s)).range := by
  rintro _ ⟨p,rfl⟩
  refine ⟨rename Sum.inl (rename Sum.inl p),?_⟩
  change aeval (Expansion.point u z s) _ = _
  rw [aeval_rename]
  change aeval (Expansion.base u s) _ = _
  rw [Expansion.scalar_eval,aeval_rename]; rfl

theorem dense [Module.Finite F L] (hf : Coefficient.Dense (K := K) (F := F) u)
    (P : Spread.Smooth L R) (s : Finset L) (hs : ∀ i, Module.finBasis F L i ∈ s) (x : R) :
    ∃ b ∈ base (K := K) u, b ≠ 0 ∧ b • x ∈ (aeval (R := K) (Expansion.point u P.toLocal.coord s)).range := by
  let A := (aeval (R := K) (Expansion.point u P.toLocal.coord s)).range
  have h := supported (K := K) u s P.toLocal.coord
  let B := fraction u A h
  have hb (i) : algebraMap L R (Module.finBasis F L i) ∈ A :=
    ⟨X (.inl (.inr ⟨_,hs i⟩)),aeval_X _ _⟩
  have ht : x ∈ B := by
    obtain ⟨p,rfl⟩ := P.onto x
    induction p using MvPolynomial.induction_on with
    | C a => rw [P.scalar]; exact constants u A h hf hb a
    | add p q h g => rw [map_add]; exact B.add_mem h g
    | mul_X p j g =>
      rw [map_mul]
      exact B.mul_mem g (includes u A h ⟨X (.inr j),aeval_X _ _⟩)
  obtain ⟨b,hb',he,hx⟩ := ht
  exact ⟨b,hb',he,by rw [Algebra.smul_def]; exact hx⟩

end Fraction

end SharpPeriods.AlgebraicBundleResidue
