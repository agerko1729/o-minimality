module

public import PeriodAlgebraicBundleCut.Slice

@[expose] public section

/-! # Relative differentials under a principal base localization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open DeRham RelativeBase AlgebraicBundleDescent
namespace Open
variable (K L B : Type) [CommRing K] [CommRing L] [CommRing B] [Algebra K L] [Algebra L B] [Algebra K B]
  [IsScalarTower K L B] (a : K) [IsLocalization.Away a L]
include a in
theorem rule (k) : Rule L (symbol K (A := B) (n := k)) := by
  refine ⟨fun v _ _ => symbol_equal K v,fun v i x hv => ?_,symbol_sum K,symbol_mul K⟩
  obtain ⟨⟨y,d⟩,hd⟩ := IsLocalization.surj (Submonoid.powers a) x
  have hu : IsUnit (algebraMap K B d.val) := by
    rw [IsScalarTower.algebraMap_apply K L]
    exact (IsLocalization.map_units L d).map _
  have eq : v i * algebraMap K B d.val = algebraMap K B y := by
    rw [hv,IsScalarTower.algebraMap_apply K L,← map_mul,hd,IsScalarTower.algebraMap_apply K L B]
  have e := symbol_mul K v i (v i) (algebraMap K B d.val)
  rw [eq,symbol_base K _ i y (by simp),symbol_base K _ i d.val (by simp),
    smul_zero,zero_add,Function.update_eq_self] at e
  exact hu.smul_eq_zero.mp e.symm

def up : Lift (algebraMap K L) B B := ⟨RingHom.id B,IsScalarTower.algebraMap_apply K L B⟩
include a in
theorem bijective (k) : Bijective ((up K L B).pull k) := by
  let r := rule K L B a k
  have h (v : Word B k) : (up K L B).pull k (symbol K v) = symbol L v := (up K L B).pull_symbol _ _
  have h' (x b) : (up K L B).pull k (x • b) = x • (up K L B).pull k b := (up K L B).pull_smul k x b
  constructor
  · apply LeftInverse.injective (g := r.descend)
    intro x;obtain ⟨t,rfl⟩ := symbol_surj K x
    simp only [project_sum,map_sum,h,h',map_smul,r.on_symbol]
  apply RightInverse.surjective (g := r.descend)
  intro x;obtain ⟨t,rfl⟩ := symbol_surj L x
  simp only [project_sum,map_sum,h,h',map_smul,r.on_symbol]
end Open

end SharpPeriods.AlgebraicBundleCut


end

/-! ## Clearing denominators in relative forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleDescent RelativeBase DeRham
open scoped TensorProduct
namespace Open
variable (L) [Algebra K L] [IsScalarTower ℂ K L] (S : Rings K G) (i : G.Node)
abbrev f := Algebra.TensorProduct.includeRight (R := K) (A := L) (B := S.R i)
theorem formula (k x) : (incl L S).pull i k x =
    (up K L (entry L S i)).pull k (DeRham.pull (f L S i) k x) := by
  obtain ⟨t,rfl⟩ := symbol_surj K x
  simp only [project_sum,map_sum,Lift.pull_smul,Lift.pull_symbol,DeRham.pull_smul,DeRham.pull_symbol];rfl

variable (a : K) [IsLocalization.Away a L]
omit [Algebra ℂ L] [IsScalarTower ℂ K L] in
theorem away : Away (f L S i) (algebraMap K (S.R i) a) := by
  let _ : Algebra (S.R i) (entry L S i) := Algebra.TensorProduct.rightAlgebra
  exact (inferInstance : IsLocalization.Away (algebraMap K (S.R i) a) (entry L S i))

variable (k : ℕ)
theorem kill (v : Omega K (S.R i) k) (hv : (incl L S).pull i k v = 0) :
    ∃ n,algebraMap K (S.R i) (a^n) • v=0 := by
  rw [formula] at hv
  have e := (bijective K L (entry L S i) a k).1 (hv.trans (map_zero _).symm)
  obtain ⟨n,hn⟩ := (away L S i a).kill k (e.trans (map_zero _).symm)
  exact ⟨n,by rw [map_pow,hn,smul_zero]⟩
theorem lift (v : Omega L (entry L S i) k) :
    ∃ n w,(incl L S).pull i k w = algebraMap L (entry L S i) (algebraMap K L (a^n)) • v := by
  obtain ⟨w,rfl⟩ := (bijective K L (entry L S i) a k).2 v
  obtain ⟨n,u,hu⟩ := (away L S i a).lift k w
  refine ⟨n,u,?_⟩
  rw [formula,← hu,Lift.pull_smul,← map_pow,← map_pow,AlgHom.commutes,IsScalarTower.algebraMap_apply K L]
  rfl
end Open

end SharpPeriods.AlgebraicBundleCut


end

/-! ## Uniform clearing on a diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {r : ℕ}
namespace Open
theorem synchronize {J : Type} [Fintype J] (P : J → ℕ → ℕ → Prop)
    (inc : ∀ j k n d,P j k n → P j k (d+n)) (few : ∀ j,∃ l,∀ k,l<k → P j k 0)
    (h : ∀ j k,∃ n,P j k n) : ∃ n,∀ j k,P j k n := by
  choose l hl using few
  choose t ht using h
  let q := fun j => (Finset.range (l j+1)).sup (t j)
  let n := Finset.univ.sup q
  refine ⟨n,fun j k => ?_⟩
  by_cases e : l j < k
  · exact inc j k 0 n (hl j k e)
  have a : t j k ≤ q j := Finset.le_sup (Finset.mem_range.mpr (by omega))
  have b : q j ≤ n := Finset.le_sup (Finset.mem_univ j)
  rw [← Nat.sub_add_cancel (a.trans b)]
  exact inc _ _ _ _ (ht _ _)

structure Extension (α : Action K V) (β : Action L W) (p : K →ₐ[ℂ] L) (f : V →ₗ[ℂ] W) (a : K) : Prop where
  semi : Semi α β p f
  kill : ∀ v,f v=0 → ∃ n,α (a^n) v=0
  lift : ∀ w,∃ n v,f v = β (p (a^n)) w
variable (L) [Algebra K L] [IsScalarTower ℂ K L] (S : Rings K G)
  [∀ i,Algebra.Smooth K (S.R i)] (a : K) [IsLocalization.Away a L]
abbrev base := IsScalarTower.toAlgHom ℂ K L
attribute [local instance] terms

theorem clear (x : S.rel.E) (hx : (incl L S).rel.f x=0) : ∃ n,act S (a^n) x=0 := by
  let P := fun i k n => algebraMap K (S.R i) (a^n) • x i k = 0
  have inc (i k n d) (e : P i k n) : P i k (d+n) := by
    unfold P;rw [pow_add,map_mul,mul_smul,e,smul_zero]
  have few (i) : ∃ l,∀ k,l<k → P i k 0 := by
    obtain ⟨m,h⟩ := bounded K (S.R i)
    exact ⟨m,fun k hk => (h k hk).elim _ _⟩
  obtain ⟨n,hn⟩ := synchronize P inc few (fun i k => kill L S i a k _ (congrFun (congrFun hx i) k))
  exact ⟨n,funext fun i => funext fun k => hn i k⟩

theorem lifts (x : (tensor L S).rel.E) :
    ∃ n y,(incl L S).rel.f y = act (tensor L S) (base L (a^n)) x := by
  let P := fun i k n => ∃ w,(incl L S).pull i k w =
    algebraMap L (entry L S i) (algebraMap K L (a^n)) • x i k
  have inc (i k n d) (e : P i k n) : P i k (d+n) := by
    obtain ⟨w,hw⟩ := e
    refine ⟨algebraMap K (S.R i) (a^d) • w,?_⟩
    rw [Morphism.pull_base,hw,pow_add,map_mul,map_mul,mul_smul];rfl
  have few (i) : ∃ l,∀ k,l<k → P i k 0 := by
    have : Algebra.Smooth L (entry L S i) := smooth L S i
    obtain ⟨m,h⟩ := bounded L (entry L S i)
    exact ⟨m,fun k hk => ⟨0,(h k hk).elim _ _⟩⟩
  obtain ⟨n,hn⟩ := synchronize P inc few (fun i k => lift L S i a k _)
  choose w hw using hn
  exact ⟨n,w,funext fun i => funext fun k => hw i k⟩
end Open

end SharpPeriods.AlgebraicBundleCut


end

/-! ## Localization of cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase
attribute [local instance] terms
namespace Open
variable (L) [Algebra K L] [IsScalarTower ℂ K L] (S : Rings K G)
  [∀ i,Algebra.Smooth K (S.R i)] (a : K) [IsLocalization.Away a L]

theorem extend : Extension (action S) (action (tensor L S)) (base L) (incl L S).rel.h a where
  semi := (incl L S).linear
  kill x hx := by
    let U := tensor L S
    let p := incl L S
    obtain ⟨v,rfl⟩ := S.rel.onto x
    obtain ⟨w,hw⟩ := (U.rel.exact (p.rel.z v)).mp hx
    obtain ⟨n,u,hu⟩ := lifts L S a w
    change U.rel.d w = p.rel.f v.val at hw
    change p.rel.f u = (times U (base L (a^n))).f w at hu
    have e : p.rel.f ((times S (a^n)).f v.val - S.rel.d u) = 0 := by
      rw [p.rel.f.map_sub,p.scale,← hw,← Map.chain,← hu,Map.chain,sub_self]
    obtain ⟨k,hk⟩ := clear L S a _ e
    rw [(AlgebraicBundleBase.act S (a^k)).map_sub,sub_eq_zero] at hk
    refine ⟨k+n,(S.rel.exact ((times S (a^(k+n))).z v)).mpr ⟨(times S (a^k)).f u,?_⟩⟩
    rw [Map.chain]
    change act S (a^k) (S.rel.d u) = act S (a^(k+n)) v.val
    rw [pow_add,map_mul];exact hk.symm
  lift y := by
    let U := tensor L S
    let p := incl L S
    obtain ⟨v,rfl⟩ := U.rel.onto y
    obtain ⟨n,u,hu⟩ := lifts L S a v.val
    have e : p.rel.f (S.rel.d u) = 0 := by
      rw [← Map.chain,hu]
      exact (times U (base L (a^n))).cycle _ v.prop
    obtain ⟨k,hk⟩ := clear L S a _ e
    let t : S.rel.Z := ⟨(times S (a^k)).f u,((times S (a^k)).chain _).trans hk⟩
    refine ⟨k+n,S.rel.cls t,congrArg U.rel.cls (Subtype.ext ?_)⟩
    change p.rel.f ((times S (a^k)).f u) = act U (base L (a^(k+n))) v.val
    rw [p.scale,pow_add,map_mul,map_mul,Module.End.mul_apply,hu];rfl

theorem degree (k) : Extension (restricted S k) (restricted (tensor L S) k) (base L) ((incl L S).coho k) a where
  semi := (incl L S).graded k
  kill x h := by
    obtain ⟨n,hn⟩ := (extend L S a).kill x.val (congrArg Subtype.val h)
    exact ⟨n,Subtype.ext hn⟩
  lift y := by
    obtain ⟨n,u,hu⟩ := (extend L S a).lift y.val
    refine ⟨n,S.grade.at' k u,?_⟩
    change (incl L S).grade.map k (S.grade.at' k u) = _
    rw [Grade.Preserves.comm,hu]
    exact Subtype.ext ((mark _ _ _ _).trans (congrArg _ ((Grade.mem _ _ _).mp y.prop)))
end Open

end SharpPeriods.AlgebraicBundleCut


end

/-! ## A basis on a principal open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {r : ℕ}
namespace Open
structure Supports (α : Action K V) (v : Fin r → V) (p : K) : Prop where
  independent : Injective (combo α v)
  spans : ∀ x,∃ (n : ℕ) (u : Fin r → K),α (p^n) x = combo α v u

variable {α : Action K V} {β : Action L W} {f : V →ₗ[ℂ] W} {v : Fin r → V}
theorem supports (h : Frame α v) (a : K) : Supports α v a :=
  ⟨h.1,fun x => let ⟨u,hu⟩ := h.2 (α (a^0) x); ⟨0,u,hu.symm⟩⟩
variable [Algebra K L] [IsScalarTower ℂ K L] {a : K} [IsLocalization.Away a L]
theorem uniform (u : Fin r → L) : ∃ (n : ℕ) (b : Fin r → K),base L (a^n) • u = base L ∘ b := by
  have he (i) : ∃ (n : ℕ) (z : K),base L (a^n) * u i = base L z := by
    obtain ⟨⟨z,d,hd⟩,hz⟩ := IsLocalization.surj (Submonoid.powers a) (u i)
    obtain ⟨n,rfl⟩ := hd
    exact ⟨n,z,(mul_comm _ _).trans hz⟩
  choose t b hb using he
  let n := Finset.univ.sup t
  refine ⟨n,fun i => a^(n-t i)*b i,funext fun i => ?_⟩
  change base L (a^n) * u i = base L (a^(n-t i)*b i)
  rw [map_mul,← hb,← mul_assoc,← map_mul,← pow_add,Nat.sub_add_cancel (show t i ≤ n from Finset.le_sup (Finset.mem_univ i))]
theorem unit (k : ℕ) : IsUnit (base L (a^k)) :=
  IsLocalization.map_units L (⟨a^k,k,rfl⟩ : Submonoid.powers a)

theorem Extension.basis (h : Extension α β (base L) f a) {p : K} (hv : Supports α v p)
    (hp : IsUnit (base L p)) : Frame β (f ∘ v) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
    obtain ⟨n,z,hz⟩ := uniform (a := a) u
    have he : f (combo α v z) = 0 := by rw [h.semi.sum,← hz,combo_scale,hu,map_zero]
    obtain ⟨k,hk⟩ := h.kill _ he
    rw [← combo_scale] at hk
    have eq := hv.independent (hk.trans (map_zero _).symm)
    funext i
    apply (unit (L := L) (a := a) n).mul_right_eq_zero.mp
    change (base L (a^n) • u) i = 0
    rw [hz];apply (unit (L := L) (a := a) k).mul_right_eq_zero.mp
    change base L (a^k) * base L (z i) = 0
    rw [← map_mul,show a^k*z i=0 from congrFun eq i,map_zero]
  intro y
  obtain ⟨n,x,hx⟩ := h.lift y
  obtain ⟨k,u,hu⟩ := hv.spans x
  let c := base L (p^k) * base L (a^n)
  have hc : IsUnit c := by unfold c;rw [map_pow];exact (hp.pow _).mul (unit n)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hc
  refine ⟨b • (base L ∘ u),?_⟩
  rw [combo_scale,← h.semi.sum,← hu,h.semi,hx,← Module.End.mul_apply (β (base L (p^k))),← map_mul,
    ← Module.End.mul_apply,← map_mul,show b*c=1 from (mul_comm _ _).trans hb,map_one];rfl

theorem Extension.frame (h : Extension α β (base L) f a) (hv : Frame α v) : Frame β (f ∘ v) :=
  h.basis (supports hv 1) (by rw [map_one]; exact isUnit_one)
end Open

end SharpPeriods.AlgebraicBundleCut
