module

public import PeriodCoframe.Filtration
public import PeriodAlgebraicBundleRelative.Submersion

@[expose] public section

/-! # The vertical quotient in a coordinate coframe -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
open AlgebraicBundleForms AlgebraicBundleGrowth
attribute [local instance] scalar
variable {B R} {I : Type} [Fintype I]
structure Adapted (X : Coframe.Coordinates ℂ R (Fin n ⊕ I)) : Prop where
  scalar : ∀ i, X.x (.inl i) = t R D i

variable {D} {X : Coframe.Coordinates ℂ R (Fin n ⊕ I)} (h : Adapted D X)
namespace Adapted
omit [IsScalarTower ℂ B R] [Fintype I] in
include h in
theorem submersive : Submersive R D := fun i => ⟨X.component (.inl i),fun j => by
  change (X.frame (.inl i)).op _ = _
  rw [← h.scalar,X.dual];simp⟩
variable (X)

def read : Forms ℂ R →ₗ[R] Alt.Space I R :=
  (Cartan.vertical.comp X.bundle).codRestrict (Cartan.forms I R) fun v => (X.skew v).vertical
def write : Alt.Space I R →ₗ[R] Forms ℂ R :=
  X.separate.comp (Cartan.embed.comp (Cartan.forms I R).subtype)

theorem writes (w : Alt.Space I R) : X.bundle (write X w) = Cartan.embed w.val :=
  X.bundle_separate (Cartan.Skew.embed w.property)
theorem id (w : Alt.Space I R) : read X (write X w) = w :=
  Subtype.ext ((congrArg Cartan.vertical (writes X w)).trans (Cartan.vertical_embed _))

variable {X}
omit [IsScalarTower ℂ B R] [Fintype I] in
include h in
theorem inserted (i) (w) : X.bundle (ω R D i w) = Coframe.baseWedge i (X.bundle w) := by
  rw [← X.raise_base i,h.scalar]
  exact X.bundle_insert w _
omit [IsScalarTower ℂ B R] [Fintype I] in
include h in
theorem expansion (u : V n (absolute R)) :
    X.bundle (expand (ω R D) u) = ∑ i,Coframe.baseWedge i (X.bundle (u i)) := by
  change X.bundle (∑ i,ω R D i (u i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => h.inserted i _)
omit [IsScalarTower ℂ B R] [Fintype I] in
include h in
theorem initial (u : V n (absolute R)) (i) :
    Cartan.first i (X.bundle (expand (ω R D) u)) = (read X (u i)).val := by
  rw [h.expansion,map_sum]
  rw [Finset.sum_eq_single i]
  · rw [Coframe.wedge_first,ite_eq_left rfl]; rfl
  · intro j _ hj;rw [Coframe.wedge_first,ite_eq_right hj.symm]
  simp

include h in
theorem iff (w : Forms ℂ R) : (π B R).f w = 0 ↔ read X w = 0 := by
  constructor
  · intro e
    obtain ⟨u,rfl⟩ := kernel R D _ e
    apply Subtype.ext
    change Cartan.vertical (X.bundle (expand (ω R D) u)) = 0
    rw [h.expansion]
    simp only [map_sum,Coframe.wedge_vertical,Finset.sum_const_zero]
  intro e
  have he : Cartan.vertical (X.bundle w) = 0 := congrArg Subtype.val e
  obtain ⟨f,hf,hg⟩ := Coframe.finite_span (Cartan.unit_two ℂ R) Finset.univ (X.skew w) he (by simp)
  let u : V n (absolute R) := fun i => X.separate (f i)
  have hx : expand (ω R D) u = w := by
    apply X.mixed.injective
    apply Subtype.ext
    exact (h.expansion _).trans (by simp only [u,X.bundle_separate (hf _)];exact hg)
  rw [← hx]
  exact (family R D h.submersive).O.null _

include h in
theorem same (w z : Forms ℂ R) : (π B R).f w = (π B R).f z ↔ read X w = read X z := by
  have e : reduce B R (w-z) = 0 ↔ read X (w-z) = 0 := h.iff _
  rw [map_sub (reduce B R) w z,map_sub (read X) w z] at e
  change reduce B R w = reduce B R z ↔ read X w = read X z
  apply sub_eq_zero.symm.trans (e.trans sub_eq_zero)


variable (B X)
abbrev reduce' := (reduce B R).comp (write X)
variable {B X}
include h in
theorem reconstruct (v) : reduce' B X (read X v) = (π B R).f v := (h.same _ _).mpr (id X _)
include h in
theorem bijective : Bijective (reduce' B X) := by
  constructor
  · intro v w e
    have q := (h.same (write X v) (write X w)).mp e
    rwa [id,id] at q
  intro v
  obtain ⟨w,rfl⟩ := surjective B R v
  exact ⟨_,h.reconstruct _⟩
def code : Alt.Space I R ≃ₗ[R] Forms B R := LinearEquiv.ofBijective (reduce' B X) h.bijective
end Adapted

end SharpPeriods.AlgebraicBundleRelative


end

/-! ## Projection intertwines the Weyl and Gauss–Manin actions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
open AlgebraicBundleForms AlgebraicBundleGrowth
attribute [local instance] scalar
variable {B R} {I : Type} [Fintype I]
variable {D} {X : Coframe.Coordinates ℂ R (Fin n ⊕ I)} (h : Adapted D X)
namespace Adapted
abbrev C := total B R
abbrev F := family R D h.submersive
theorem differential (v : Alt.Space I R) :
    (total B R).d (h.code v) = h.code (Alt.delta (Cartan.rel X.frame) v) := by
  have e : read X ((absolute R).d (write X v)) = Alt.delta (Cartan.rel X.frame) v := by
    apply Subtype.ext
    change Cartan.vertical (X.bundle (Coframe.differential (write X v))) = _
    rw [X.bundle_d,Cartan.vertical_exterior,writes,Cartan.vertical_embed];rfl
  exact ((π B R).chain (write X v)).trans ((h.reconstruct _).symm.trans (congrArg _ e))

theorem rising (i : Fin n) (v : Alt.Space I R) :
    Cartan.first i (X.bundle ((absolute R).d (write X v))) = (along (Affine.field X (.inl i)) v).val := by
  change Cartan.first i (X.bundle (Coframe.differential (write X v))) = _
  rw [X.bundle_d,Cartan.first_exterior,writes,Cartan.first_embed,Cartan.vertical_embed,map_zero,sub_zero]
  rfl

theorem connection (i : Fin n) (v : Alt.Space I R) (x y : (total B R).Z)
    (hx : h.code v = x.val) (hy : h.code (along (Affine.field X (.inl i)) v) = y.val) :
    h.F.op i ((total B R).cls x) = (total B R).cls y := by
  let z := write X v
  have he : (π B R).f z = x.val := hx
  obtain ⟨u,hu⟩ := h.F.exact ((absolute R).d z) ((Map.chain _ _).symm.trans
    ((congrArg (total B R).d he).trans x.property))
  apply h.F.O.formula hu.symm i x y he
  have e : read X (u i) = along (Affine.field X (.inl i)) v := by
    apply Subtype.ext
    rw [← h.initial]
    exact (congrArg (fun w => Cartan.first i (X.bundle w)) hu).trans (rising i v)
  exact ((h.reconstruct (u i)).symm.trans (congrArg (reduce' B X) e)).trans hy

variable {W : AlgebraicBundleLine.Complex ℂ n} (l : W.E ≃ₗ[ℂ] Alt.Space I R)
    (e : ∀ v, l (W.d v) = Alt.delta (Cartan.rel X.frame) (l v))
    (p : ∀ i v, l (W.ops.x i v) = along (Affine.coordinate X (.inl i)) (l v))
    (q : ∀ i v, l (W.ops.d i v) = along (Affine.field X (.inl i)) (l v))
def compare : Map W (total B R) :=
  ⟨(l.trans (h.code.restrictScalars ℂ)).toLinearMap,fun v => (h.differential _).trans (congrArg h.code (e v).symm)⟩
include p q in
theorem linear : AlgebraicBundlePush.Linear W.op h.F.operators (h.compare l e).h := by
  rintro (i|i) w <;> obtain ⟨v,rfl⟩ := W.onto w
  · rw [Map.cls,W.act,Map.cls]
    change (h.F.mul (D.x i)).h _ = _
    rw [Map.cls]
    apply congrArg _;apply Subtype.ext
    change t R D i • h.code (l v.val) = h.code (l (W.ops.x i v.val))
    rw [p,← h.scalar,← map_smul]
    rfl
  rw [Map.cls,W.act,Map.cls]
  refine h.connection i (l v.val) _ _ rfl ?_
  exact congrArg h.code (q _ _).symm
include e p q in
theorem regular (hw : AlgebraicBundleNode.Regular W.op) : h.F.Regular :=
  hw.image _ (h.linear l e p q) ((h.compare l e).bijective (l.trans (h.code.restrictScalars ℂ)).bijective).2
end Adapted

end SharpPeriods.AlgebraicBundleRelative


end

/-! ## Holonomic geometric origin on all aligned affine sheets -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
open AlgebraicBundleForms AlgebraicBundleGrowth
attribute [local instance] scalar
variable {B R} {I : Type} [Fintype I]
variable {D} (X : Sheet ℂ R I) (h : Submersive R D)
theorem terminal (m : ℕ) (W : AlgebraicBundleLine.Complex ℂ (n+m))
    (M : Model X.frame W) (e : ∀ i, X.frame.x (M.label (.inl (AlgebraicBundleNode.skip n m i))) = t R D i)
    (g : AlgebraicBundleNode.Regular W.op) : (family R D h).Regular := by
  induction m with
  | zero =>
    let _ : Fintype M.J := Fintype.ofInjective (fun j => M.label (.inr j)) (M.label.injective.comp Sum.inr_injective)
    let Y := X.relabel M.label
    have k : Adapted D Y.frame := ⟨e⟩
    exact k.regular M.code M.delta M.x M.d g
  | succ m ih =>
    exact ih W.cone M.step e ⟨SpecializationImage.projection W g.criterion,W.projection g.holonomic⟩

def Aligned := ∃ l : Fin n ↪ I, ∀ i, X.frame.x (l i) = t R D i
variable (D)
def Framed := ∃ (J : Type) (_ : Fintype J) (Y : Sheet ℂ R J), Aligned (D := D) Y
variable {D}
omit [IsScalarTower ℂ B R] [Fintype I] in
theorem Aligned.submersive (e : Aligned (D := D) X) : Submersive R D := by
  obtain ⟨l,h⟩ := e
  refine fun i => ⟨X.frame.component (l i),fun j => ?_⟩
  change (X.frame.frame (l i)).op _ = _
  rw [← h,X.frame.dual]
  simp [l.injective.eq_iff]
omit [IsScalarTower ℂ B R] in
theorem Framed.submersive (e : Framed (R := R) D) : Submersive R D := by
  obtain ⟨J,_,Y,k⟩ := e
  exact k.submersive

theorem Aligned.regular (e : Aligned (D := D) X) : (family R D h).Regular := by
  obtain ⟨l,hl⟩ := e
  obtain ⟨m,z,hz⟩ := AlgebraicBundleNode.order l
  have he (i) : X.frame.x (z.symm (AlgebraicBundleNode.skip n m i)) = t R D i := by
    rw [← hz,Equiv.symm_apply_apply,hl]
  have w := X.regular z.symm
  exact terminal X h m _ (AlgebraicBundleForms.start X.frame z.symm) he
    ⟨SpecializationImage.initial _ w.criterion, AlgebraicBundlePush.Complex.of_terms _ w.holonomic⟩

theorem Framed.regular (e : Framed (R := R) D) : (family R D h).Regular := by
  obtain ⟨J,_,Y,k⟩ := e
  exact Aligned.regular Y h k

end SharpPeriods.AlgebraicBundleRelative
