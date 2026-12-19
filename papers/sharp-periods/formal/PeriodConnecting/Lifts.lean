module

public import PeriodConnecting.Absolute
public import PeriodConnecting.Wedge
public import PeriodFormalConnection.Intrinsic
public import PeriodBaseChange.Homotopy

@[expose] public section

/-! # Adding the differential of a time coordinate -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne.Algebras
open SharpPeriods.RelativeBase (Arrow restrict ascend)
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K : Type} [CommRing K] [Algebra ℂ K] {τ : Derivation ℂ K K}
    {m k : ℕ} (A : Covering m K) (c : K) (i : (shape m).Node)

def coefficient : (absolute A).ring i := algebraMap K (A.ring i) c

def insertCell (n : ℕ) : (absolute A).cochains.Space n i →+ (absolute A).cochains.Space (n+1) i :=
  insertD ℂ ((absolute A).ideal i) (coefficient A c i) n

theorem projectCell (n : ℕ) (u : (absolute A).cochains.Space n i) :
    (quotient A).cell (n+1) i (insertCell A c i n u) = 0 :=
  projection (coefficient A c i) ((quotient A).atNode i) ((quotient A).along i) c rfl u

def prepend (y : (absolute A).cochains.Cochain) : (absolute A).cochains.Cochain
  | 0, _ => 0
  | n+1, j => twist ℂ j • insertCell A c j n (y n j)

theorem prepend_grade {y : (absolute A).cochains.Cochain} (h : y ∈ (absolute A).cochains.grade k) :
    prepend A c y ∈ (absolute A).cochains.grade (k+1) := by
  intro n j hn
  cases n with
  | zero => rfl
  | succ n => rw [prepend,h n j (by omega),map_zero,smul_zero]

theorem prepend_kernel (y : (absolute A).cochains.Cochain) :
    (quotient A).total (prepend A c y) = 0 := by
  funext n i
  cases n with
  | zero => rw [Arrow.component,prepend,map_zero];rfl
  | succ n => simp only [Arrow.component,prepend,map_smulₛₗ,projectCell,smul_zero,Pi.zero_apply]

namespace Vector

variable {A} (F : Vector τ A)

theorem rate_base : ((quotient A).atNode i).map ((F.tangent.defect i).rate (coefficient A c i)) =
    algebraMap K (A.ring i) (τ c) := by
  change (F.lift i).rate (algebraMap K (A.ring i) c) - 0 = _
  rw [sub_zero,Lift.base]

theorem contractCell (n : ℕ) (u : (absolute A).cochains.Space n i) :
    (quotient A).cell n i (F.tangent.cell n i (insertCell A c i n u)) = τ c • (quotient A).cell n i u := by
  have he := FormalConnection.contraction (coefficient A c i) ((quotient A).atNode i)
    (F.tangent.defect i) ((quotient A).along i) (F.tangent.hom.along i) rfl c rfl u
  rw [rate_base,IsScalarTower.algebraMap_smul] at he
  exact he

theorem prepend_contract (y : (absolute A).cochains.Cochain) :
    F.contract (prepend A c y) = τ c • (quotient A).total y := by
  change (quotient A).total (F.tangent.total (prepend A c y)) = _
  funext n j
  simp only [Arrow.component,Difference.total_apply,prepend,map_smul,smul_smul,Homotopy.Flow.twist_sq,
    one_smul,Pi.smul_apply,contractCell]

end Vector
end SharpPeriods.FormalConnection


end

/-! # Simultaneously prescribing the cochain derivatives in base coordinates -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.RelativeBase (Arrow)
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A : Covering m K}
    {ι : Type} [Fintype ι] (t : ι → K) {d : ι → Derivation ℂ K K}
    (F : ∀ j, Vector (d j) A) (e : ∀ i j, d i (t j) = if i = j then 1 else 0)

include e in
theorem prescribed {x : A.cochains.Cochain} (hx : x ∈ A.cochains.grade (k+1))
    (z : ι → A.cochains.Cochain) (hz : ∀ i, z i ∈ A.cochains.grade k) :
    ∃ y ∈ (absolute A).cochains.grade (k+1), (quotient A).total y = x ∧ ∀ i, (F i).contract y = z i := by
  obtain ⟨y,hy,he⟩ := ascend_graded (ground K) A hx
  choose a ha hv using fun i => ascend_graded (ground K) A
    ((A.cochains.grade k).sub_mem (hz i) ((F i).contraction hy))
  let u := ∑ i,prepend A (t i) (a i)
  have hu : u ∈ (absolute A).cochains.grade (k+1) :=
    Submodule.sum_mem _ (fun i _ => prepend_grade A (t i) (ha i))
  have hp : (quotient A).total u = 0 := by simp only [u,map_sum,prepend_kernel,Finset.sum_const_zero]
  refine ⟨y+u,Submodule.add_mem _ hy hu,by rw [map_add,he,hp,add_zero],fun i => ?_⟩
  have hf : (F i).contract u = (quotient A).total (a i) := by
    simp only [u,map_sum,Vector.prepend_contract]
    rw [Finset.sum_eq_single i]
    · rw [e,ite_eq_left rfl]
      exact one_smul K ((quotient A).total (a i))
    · intro j _ hj
      rw [e,ite_eq_right hj.symm]
      exact zero_smul K ((quotient A).total (a j))
    simp
  rw [map_add,hf,hv,add_sub_cancel]

include e in
theorem adjusted (x : A.cochains.cycles k) (w : ι → A.cochains.cycles k)
    (h : ∀ i, (F i).induced k (A.cochains.classOf k x) = A.cochains.classOf k (w i)) :
    ∃ y ∈ (absolute A).cochains.grade k, (quotient A).total y = x.val ∧
      ∀ i, (F i).contract ((absolute A).cochains.D y) = (w i).val := by
  have he (i) : (F i).total x.val - (w i).val ∈ A.cochains.boundaries k := by
    have ha := h i
    rw [Vector.induced_class,A.cochains.same] at ha
    exact ha
  cases k with
  | zero =>
    obtain ⟨y,hy,hq⟩ := ascend_graded (ground K) A x.2.1
    refine ⟨y,hy,hq,fun i => ?_⟩
    rw [(F i).connecting_formula hq,(F i).contraction_zero hy,map_zero,sub_zero]
    exact sub_eq_zero.mp (he i)
  | succ k =>
    choose z hz hg using he
    obtain ⟨y,hy,hq,hc⟩ := prescribed t F e x.2.1 z hz
    refine ⟨y,hy,hq,fun i => ?_⟩
    rw [(F i).connecting_formula hq,hc,hg,sub_sub_cancel]

end SharpPeriods.FormalConnection


end

/-! # The intrinsic connection is the absolute de Rham connecting map -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.RelativeBase (Arrow)
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {τ : Derivation ℂ K K} {σ : Derivation ℂ L L}
    {m k : ℕ} {A : Covering m K} {B : Covering m L}
    {u : K →ₐ[ℂ] L} (f : Arrow u A B) (P : Generators A) (Q : Generators B)

theorem base_change (h : Related u τ σ) (x : P.H k) :
    (connection Q k).apply σ (f.action P Q k x) = f.action P Q k ((connection P k).apply τ x) :=
  (vector P τ).base_change (vector Q σ) h (f.polynomial P Q) x

theorem absolute_horizontal {C : Covering m ℂ} (b : Arrow (ground K) C A) (R : Generators C)
    (x : R.H k) : (connection P k).apply τ (b.action R P k x) = 0 := by
  rw [base_change b R P over_ground,map_zero,AddMonoidHom.zero_apply,map_zero]

/-- One absolute lift of a representative computes all directional
derivatives simultaneously. -/
theorem connecting (z : P.H k) :
    ∃ (x : P.ambient.cochains.cycles k) (y : (absolute P.ambient).cochains.Cochain),
      P.ambient.cochains.classOf k x = z ∧ y ∈ (absolute P.ambient).cochains.grade k ∧
      (quotient P.ambient).total y = x.1 ∧ (quotient P.ambient).total ((absolute P.ambient).cochains.D y) = 0 ∧
      ∀ d : Derivation ℂ K K, ∃ w : P.ambient.cochains.cycles k,
        w.1 = (vector P d).contract ((absolute P.ambient).cochains.D y) ∧
        P.ambient.cochains.classOf k w = (connection P k).apply d z := by
  obtain ⟨x,rfl,y,hy,he⟩ := lifts z
  refine ⟨x,y,rfl,hy,he,Vector.in_kernel he,fun d => ?_⟩
  exact ⟨_,rfl,((vector P d).connecting hy he).symm⟩

theorem every_lift (z : P.H k) (x : P.ambient.cochains.cycles k)
    (hx : P.ambient.cochains.classOf k x = z)
    (y : (absolute P.ambient).cochains.Cochain) (hy : y ∈ (absolute P.ambient).cochains.grade k)
    (he : (quotient P.ambient).total y = x.1) (d : Derivation ℂ K K) (F : Vector d P.ambient) :
    P.ambient.cochains.classOf k ⟨F.contract ((absolute P.ambient).cochains.D y),F.connecting_cycle hy he⟩ =
      (connection P k).apply d z := by
  rw [← F.connecting hy he,hx,F.independent (vector P d) k]
  rfl

end SharpPeriods.FormalConnection


end

/-! # Simultaneous absolute lifts of a finite differential system -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A : Covering m K}
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : ι → K) {d : ι → Derivation ℂ K K}
    (F : ∀ j, Vector (d j) A) (M : ι → κ → κ → K) (z : κ → A.cochains.Cohomology k)

structure LiftsSystem where
  x : κ → A.cochains.cycles k
  y : κ → (absolute A).cochains.Cochain
  represents : ∀ j, A.cochains.classOf k (x j) = z j
  graded : ∀ j, y j ∈ (absolute A).cochains.grade k
  projects : ∀ j, (quotient A).total (y j) = (x j).val
  differential : ∀ i j, (F i).contract ((absolute A).cochains.D (y j)) =
    ∑ a,M i j a • (x a).val

theorem lift_system (e : ∀ i j, d i (t j) = if i = j then 1 else 0)
    (h : ∀ i j, (F i).induced k (z j) = ∑ a,M i j a • z a) :
    Nonempty (LiftsSystem F M z) := by
  choose x hx using fun j => A.cochains.surj k (z j)
  let w (j : κ) (i : ι) : A.cochains.cycles k := ∑ a,M i j a • x a
  have hw j i : (F i).induced k (A.cochains.classOf k (x j)) = A.cochains.classOf k (w j i) := by
    simp only [w,map_sum,map_smul,hx,h]
  choose y hy he hg using fun j => adjusted t F e (x j) (w j) (hw j)
  refine ⟨⟨x,y,hx,hy,he,fun i j => ?_⟩⟩
  rw [hg]
  exact map_sum (A.cochains.cycles k).subtype _ _

theorem intrinsic_system (P : Generators A) (w : κ → P.H k)
    (e : ∀ i j, d i (t j) = if i = j then 1 else 0)
    (h : ∀ i j, (connection P k).apply (d i) (w j) = ∑ a,M i j a • w a) :
    Nonempty (LiftsSystem (fun i => vector P (d i)) M w) :=
  lift_system t _ M _ e h

end SharpPeriods.FormalConnection
