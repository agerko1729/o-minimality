module

public import PeriodAlgebraicBundleAdic
public import PeriodAlgebraicBundleCut.Slice

@[expose] public section

/-! # A regular scalar on an adic completion -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCuts

open DeRham.Adic FormalUnion.Completion
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [IsNoetherianRing A] [Module.Finite A M] (I : Ideal A) (g : A)
    (h : Injective (fun x : M => g • x))
include h
theorem depth : ∃ k : ℕ,∀ n x, g • x ∈ power I M (n+k) → x ∈ power I M n := by
  let f : M →ₗ[A] M := g • LinearMap.id
  obtain ⟨k,hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I f.range
  refine ⟨k,fun n x hx => ?_⟩
  have hy : f x ∈ I^(n+k) • (⊤ : Submodule A M) ⊓ f.range := ⟨hx,x,rfl⟩
  rw [hk _ (by omega),Nat.add_sub_cancel_right] at hy
  have hz : f x ∈ I^n • f.range := Submodule.smul_mono le_rfl inf_le_right hy
  rw [LinearMap.range_eq_map,← Submodule.map_smul''] at hz
  obtain ⟨y,hy,he⟩ := hz
  exact (show y=x from h he) ▸ hy

theorem regular : Injective (fun x : AdicCompletion I M => g • x) := by
  obtain ⟨k,hk⟩ := depth I g h
  intro x y he
  change g • x = g • y at he
  refine DeRham.Adic.ext fun n => ?_
  have p := lifts I (n+k) x
  have q := lifts I (n+k) y
  have u := p.smul g
  rw [he] at u
  have hz := u.dif (q.smul g)
  rw [← smul_sub] at hz
  exact ⟨_,p.lower (Nat.le_add_right _ _),substitute (q.lower (Nat.le_add_right _ _)) (hk n _ hz)⟩

theorem divides (x : AdicCompletion I M) (hp : ∀n,∃ z : M,Lifts I n x (g • z)) :
    ∃y : AdicCompletion I M,g • y=x := by
  obtain ⟨k,hk⟩ := depth I g h
  choose z hz using fun n => hp (n+k)
  have hy (n) : z (n+1)-z n ∈ power I M n := by
    apply hk
    rw [smul_sub]
    exact ((hz (n+1)).lower (by omega)).dif (hz n)
  obtain ⟨y,hu⟩ := complete z hy
  exact ⟨y,DeRham.Adic.ext fun n => ⟨_,(hu n).smul g,(hz n).lower (Nat.le_add_right _ _)⟩⟩

end SharpPeriods.AlgebraicBundleCuts


end

/-! ## The regular quotient of a formal neighborhood -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCuts

open DeRham Adic AlgebraicBundleCut
variable {K L A B : Type} [CommRing K] [CommRing L] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra L B] {p : K →+* L}
    {f : RelativeBase.Lift p A B} {g : K} (h : Cut f g)
    {I : Ideal A} {J : Ideal B} (e : J=I.map f.map) (m : I≤J.comap f.map) (n : ℕ)
include h e
theorem powers (r : ℕ) (y : Omega L B n) (hy : y ∈ power J _ r) :
    ∃ x ∈ power I _ r, f.pull n x=y := by
  refine Submodule.smul_induction_on hy (fun b hb w _ => ?_) (fun u v hu hv => ?_)
  · rw [e,← Ideal.map_pow] at hb
    obtain ⟨a,ha,he⟩ := (Ideal.mem_map_iff_of_surjective f.map h.onto).mp hb
    obtain ⟨x,hx⟩ := h.surj n w
    exact ⟨a • x,Submodule.smul_mem_smul ha Submodule.mem_top,by rw [f.pull_smul,he,hx]⟩
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact ⟨a+b,Submodule.add_mem _ ha hb,map_add _ _ _⟩
theorem surjective : Surjective (f.forward m n) :=
  (f.respects m n).surjective (h.surj n) (powers h e n)

variable [Algebra.Smooth K A] [IsNoetherianRing A] (hg : g ∈ nonZeroDivisors K)
include hg
theorem kernel (x : Completed K I n) : f.forward m n x = 0 ↔ ∃ y,algebraMap K A g • y=x := by
  have := finite K A n
  constructor
  · intro hx
    apply divides I _ (injective K A n hg)
    intro r
    have hi := lifts I r x
    have ht := f.lifts m hi
    rw [hx] at ht
    obtain ⟨u,hu,he⟩ := powers h e n r _ ht.null
    obtain ⟨v,hv⟩ := (h.kernel (approx I r x-u)).mp (by rw [map_sub,he,sub_self])
    refine ⟨v,FormalUnion.Completion.substitute hi ?_⟩
    rw [hv,sub_sub_cancel_left]
    exact (power I _ r).neg_mem hu
  rintro ⟨y,rfl⟩
  refine Adic.ext fun r => ?_
  have ht := f.lifts m ((lifts I r y).smul (algebraMap K A g))
  rw [f.pull_smul,h.vanishes,zero_smul] at ht
  exact ⟨_,ht,Adic.zero _ _⟩
omit h e in
theorem injective : Injective (fun w : Completed K I n => algebraMap K A g • w) := by
  have := finite K A n
  exact regular I _ (AlgebraicBundleCut.injective K A n hg)

end SharpPeriods.AlgebraicBundleCuts


end

/-! ## Restriction of the ambient polynomial algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCuts

open AlgebraicBundleCut AlgebraicBundleAdic DeRham
variable {K ι : Type} [CommRing K] [Algebra ℂ K] (g : K)
theorem polynomial : Cut (lift K (cut g) ι) g := by
  let f := lift K (cut g) ι
  let h := principal (Single.rings K (Poly K ι)) g 0
  let e := iso (K:=K) (ι:=ι) (cut g)
  have he (x : Poly K ι) : f.map x = e (inc (cut g) x) :=
    (DFunLike.congr_fun (eqn (cut g)) x).symm
  refine ⟨fun y => ?_,h.base,fun x => ?_⟩
  · obtain ⟨z,hz⟩ := h.onto (e.symm y)
    exact ⟨z,(he z).trans ((congrArg e hz).trans (e.apply_symm_apply y))⟩
  change f.map x=0 ↔ _
  rw [he,← map_zero e,e.injective.eq_iff]
  exact h.kill x
structure Claims : Prop where
  exact' : ∀ {K L A B : Type} [CommRing K] [CommRing L] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra L B] [IsNoetherianRing A] [Algebra.Smooth K A] {p : K →+* L}
    (f : RelativeBase.Lift p A B) (g : K) (_ : Cut f g) (_ : g∈nonZeroDivisors K)
    (I : Ideal A) (n : ℕ),
    let d := f.forward (I:=I) (J:=I.map f.map) Ideal.le_comap_map n
    let a := fun w : Completed K I n => algebraMap K A g • w
    Injective a ∧ Surjective d ∧ ∀ x,d x=0 ↔ ∃ y,a y=x
  polynomial : ∀ {K ι : Type} [CommRing K] [Algebra ℂ K] (g : K),Cut (lift K (cut g) ι) g
theorem verified : Claims where
  exact' _ _ h hg _ n := ⟨injective n hg,surjective h rfl _ n,kernel h rfl _ n hg⟩
  polynomial g := polynomial g

end SharpPeriods.AlgebraicBundleCuts
