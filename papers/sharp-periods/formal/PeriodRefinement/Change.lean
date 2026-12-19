module

public import PeriodEmbeddings.CohomologyMap
public import PeriodCech.Commute

@[expose] public section

/-! # Restriction of a ring diagram to the image indices of a refinement -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Refinement

variable {m l : ℕ} {K : Type} [CommRing K] (A : Covering l K) (f : Fin m → Fin l)

theorem mono {i j : Index m} (h : Le i j) : Le (Change.target f i) (Change.target f j) := by
  simp only [Le,Change.set_target]
  exact Finset.image_mono _ h

abbrev shift : Covering m K where
  ring i := A.ring (Change.target f i)
  ideal i := A.ideal (Change.target f i)
  restrict _ _ h := A.restrict _ _ (mono f h)
  id _ := A.id _
  comp _ _ _ h k := A.comp _ _ _ (mono f h) (mono f k)
  along _ _ h := A.along _ _ (mono f h)

variable {A} {B : Covering l K} (a : Hom A B)

def shiftMap : Hom (shift A f) (shift B f) :=
  ⟨fun i => a.map (Change.target f i),fun _ _ h => a.comm _ _ (mono f h),fun _ => a.along _⟩

theorem shift_closed (h : a.Closed) : (shiftMap f a).Closed := fun i => h (Change.target f i)

variable [Algebra ℂ K] (A : Covering l K) (n : ℕ) (i j : Index l)

def transferMap (h : Le i j) : A.cochains.Space n i →ₗ[K] A.cochains.Space n j where
  toFun := transfer (A.restrict i j h) (A.along i j h) n
  map_add' := (transfer (A.restrict i j h) (A.along i j h) n).map_add
  map_smul' c x := by
    have he := transfer_scale (A.restrict i j h) (A.along i j h) x (algebraMap K (A.ring i) c)
    simpa only [AlgHom.commutes,IsScalarTower.algebraMap_smul,RingHom.id_apply] using he

def res : A.cochains.Space n i →ₗ[K] A.cochains.Space n j :=
  if h : Le i j then transferMap A n i j h else 0

theorem res_self : res A n i i = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  unfold res
  rw [dite_eq_left (show Le i i from le_rfl)]
  change transfer (A.restrict i i le_rfl) (A.along i i le_rfl) n x = _
  simp only [A.id,transfer_id,LinearMap.id_apply]

theorem res_act (e : (shape l).Edge i j) : A.cochains.act n i j e = res A n i j := by
  unfold res
  rw [dite_eq_left (adj e).subset]
  rfl

theorem res_comp (k : Index l) (hi : Le i j) (hj : Le j k) :
    (res A n j k).comp (res A n i j) = res A n i k := by
  unfold res
  rw [dite_eq_left hj,dite_eq_left hi,dite_eq_left (show Le i k from le_trans hi hj)]
  refine LinearMap.ext fun x => ?_
  have hh := transfer_comp (A.restrict i j hi) (A.along i j hi) (A.restrict j k hj) (A.along j k hj)
    (show A.ideal i ≤ (A.ideal k).comap ((A.restrict j k hj).comp (A.restrict i j hi)) from
      fun _ h => A.along j k hj (A.along i j hi h)) x
  simp only [A.comp] at hh
  exact hh.symm

theorem edge : A.cochains.edge n i j = algebraMap ℂ K (coefficient i j) • res A n i j := by
  unfold Hartshorne.Algebras.edge
  simp only [res_act,← Finset.sum_smul]
  change (∑ e,algebraMap ℂ K ((shape l).weight i j e)) • _ = _
  rw [← map_sum,weight_sum]

end SharpPeriods.Refinement


end

/-! # The change of indices commutes with alternating restrictions -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Hartshorne
open scoped Classical
namespace SharpPeriods.Refinement

variable {m l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    (A : Covering l K) (f : Fin m → Fin l)

theorem act_weight (n : ℕ) (i j : Index m) (x : A.cochains.Space n (Change.target f i)) :
    (shift A f).cochains.edge n i j x =
      algebraMap ℂ K (coefficient i j) • res A n (Change.target f i) (Change.target f j) x := by
  rw [edge,LinearMap.smul_apply]
  by_cases h : Adj i j
  · unfold res
    rw [dite_eq_left h.subset,dite_eq_left (mono f h.subset)]
    rfl
  simp only [coefficient_zero h,map_zero,zero_smul]

theorem signed_sum {M : Type} [AddCommGroup M] [Module K M]
    (j : Index m) (v : Index l → M) :
    algebraMap ℂ K (Change.weight f j) • (∑ i,algebraMap ℂ K (coefficient i (Change.target f j)) • v i) =
      ∑ a,algebraMap ℂ K (coefficient a j * Change.weight f a) • v (Change.target f a) := by
  have hc (i : Index l) :
      Change.weight f j * coefficient i (Change.target f j) = ∑ a, coefficient a j * Change.entry f i a := by
    rw [← Change.commute,mul_comm]
    simp only [Change.entry_eq,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  simp only [Finset.smul_sum,← mul_smul,← map_mul,hc,map_sum,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (Change.target f a)]
  · rfl
  · intro i _ hi
    simp only [Change.entry_eq,ite_eq_right hi,mul_zero,map_zero,zero_smul]
  simp

def total : A.cochains.Cochain →ₗ[K] (shift A f).cochains.Cochain where
  toFun x n i := algebraMap ℂ K (Change.weight f i) • x n (Change.target f i)
  map_add' x y := by funext n i; exact smul_add _ _ _
  map_smul' c x := by funext n i; exact smul_comm (algebraMap ℂ K (Change.weight f i)) c (x n (Change.target f i))

theorem total_apply (x : A.cochains.Cochain) (n : ℕ) (i : Index m) :
    total A f x n i = algebraMap ℂ K (Change.weight f i) • x n (Change.target f i) := rfl

theorem total_H (x : A.cochains.Cochain) :
    total A f (A.cochains.H x) = (shift A f).cochains.H (total A f x) := by
  funext n j
  rw [total_apply,Algebras.H_apply,Algebras.H_apply]
  simp only [total_apply,act_weight,map_smul,edge A,LinearMap.smul_apply,← mul_smul,← map_mul]
  simpa only [mul_comm] using signed_sum (K:=K) f j (fun i => res A n i (Change.target f j) (x n i))

theorem total_V (x : A.cochains.Cochain) :
    total A f (A.cochains.V x) = (shift A f).cochains.V (total A f x) := by
  funext n j
  cases n with
  | zero => simp only [total_apply,Algebras.V_zero,smul_zero]
  | succ n =>
    simp only [total_apply,Algebras.V_succ,map_smul]
    by_cases hw : Change.weight f j = 0
    · simp only [hw,map_zero,zero_smul,smul_zero]
    have he : Algebras.twist K (G:=shape l) (Change.target f j) = Algebras.twist K (G:=shape m) j :=
      congrArg (fun t => (-1 : K)^t) (Change.entry_support f hw).2
    rw [he,smul_comm]
    rfl

theorem total_D (x : A.cochains.Cochain) :
    total A f (A.cochains.D x) = (shift A f).cochains.D (total A f x) := by
  simp only [Algebras.D,LinearMap.add_apply,map_add,total_H,total_V]

end SharpPeriods.Refinement


end

/-! # Refinement of completed cohomology -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.Refinement

variable {m l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    (A : Covering l K) (f : Fin m → Fin l) (k : ℕ)

theorem graded {u : A.cochains.Cochain} (h : u ∈ A.cochains.grade k) :
    total A f u ∈ (shift A f).cochains.grade k := by
  intro n i hn
  rw [total_apply]
  by_cases hz : Change.weight f i = 0
  · simp only [hz,map_zero,zero_smul]
  have he : (shape l).level (Change.target f i) = (shape m).level i := (Change.entry_support f hz).2
  rw [h n _ (by rw [he];exact hn),smul_zero]

theorem cycle {u : A.cochains.Cochain} (h : u ∈ A.cochains.cycles k) : total A f u ∈ (shift A f).cochains.cycles k :=
  ⟨graded A f k h.1,(total_D A f u).symm.trans ((congrArg (total A f) h.2).trans (total A f).map_zero)⟩

theorem boundary {u : A.cochains.Cochain} (h : u ∈ A.cochains.boundaries k) :
    total A f u ∈ (shift A f).cochains.boundaries k := by
  cases k with
  | zero => exact (congrArg (total A f) h).trans (total A f).map_zero
  | succ k =>
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨total A f x,graded A f k hx,(total_D A f x).symm⟩

def cycles : A.cochains.cycles k →ₗ[K] (shift A f).cochains.cycles k :=
  ((total A f).domRestrict _).codRestrict _ (fun x => cycle A f k x.2)

def induced : A.cochains.Cohomology k →ₗ[K] (shift A f).cochains.Cohomology k :=
  Diagram.System.Classes.lift _ _ _ _ (((shift A f).cochains.classOf k).comp (cycles A f k)) (by
    intro x hx
    change (shift A f).cochains.classOf k (cycles A f k x) = 0
    rw [← ((shift A f).cochains.classOf k).map_zero,(shift A f).cochains.same,Submodule.coe_zero,sub_zero]
    exact boundary A f k hx)

theorem induced_class (x : A.cochains.cycles k) :
    induced A f k (A.cochains.classOf k x) = (shift A f).cochains.classOf k (cycles A f k x) := rfl

variable {A} {B : Covering l K} (g : Hom A B)

theorem total_shift (u : A.cochains.Cochain) :
    (shiftMap f g).total (total A f u) = total B f (g.total u) := by
  funext n i
  simp only [Hom.total_apply,total_apply,map_smul]
  rfl

theorem induced_shift (u : A.cochains.Cohomology k) :
    (shiftMap f g).induced k (induced A f k u) = induced B f k (g.induced k u) := by
  obtain ⟨x,rfl⟩ := A.cochains.surj k u
  simp only [Hom.induced_class,induced_class]
  exact congrArg _ (Subtype.ext (total_shift f g x.val))

def pull {C : Covering m K} (b : Hom (shift A f) C) :
    A.cochains.Cohomology k →ₗ[K] C.cochains.Cohomology k :=
  (b.induced k).comp (induced A f k)

end SharpPeriods.Refinement
