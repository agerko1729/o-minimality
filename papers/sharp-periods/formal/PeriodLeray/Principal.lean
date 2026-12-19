module

public import PeriodLeray.Corners
public import PeriodKoszul.Exact
public import PeriodLocalization.Compatibility

@[expose] public section

/-! # Successive extension over the omitted intersections -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open scoped Classical
namespace SharpPeriods.Leray

variable {l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering l K)
    (V : Finset (Vertex l)) (U : Set (Index l))

def ExactCorners := ∀ r ∈ U, Disjoint (setAt r) V → ∀ n (v : Row A n V r),
  delta A n V r v = 0 → ∃ u, delta A n V r u = v

namespace ExactCorners

variable {A V U} (h : ExactCorners A V U) (s : Splits V U) (hU : Upper U)
    {n p : ℕ} {u : A.cochains.Cochain} (hu : u ∈ supported A U) (hc : A.cochains.H u n = 0)

include h s hU hu hc in
theorem step (hp : AtLeast A n V p u) :
    ∃ x ∈ supported A U, AtLeast A n V (p+1) (u-A.cochains.H x) := by
  have he (c : Core V U p) : ∃ v, delta A n V c.val v = take A n V c.val u := by
    apply h _ c.2.1 c.2.2.1 n
    rw [← take_horizontal c.2.2.1 A n u (c.2.2.2.symm ▸ hp)]
    exact funext fun _ => congrFun hc _
  choose w hw using he
  let x := patch A n V U p w
  have hx := patch_supp A n V U p w hU
  have hl := patch_ge A n V U p w
  refine ⟨x,hx,fun j hj => ?_⟩
  by_cases hm : j ∈ U
  swap
  · exact (Submodule.sub_mem _ hu (hU.horizontal hx)) n j hm
  change u n j - A.cochains.H x n j = 0
  by_cases hb : (outside V j).card < p
  · rw [hp j hb,hl.horizontal A n j hb,sub_self]
  obtain ⟨⟨c,S⟩,rfl⟩ := covers V U p s hm (by omega)
  have hh : take A n V c.val (A.cochains.H x) = take A n V c.val u := by
    rw [take_horizontal c.2.2.1 A n x (c.2.2.2.symm ▸ hl),show x = patch A n V U p w from rfl,take_patch,hw]
  exact sub_eq_zero.mpr (congrFun hh S).symm

include h s hU hu hc in
theorem truncate (p : ℕ) : ∃ x ∈ supported A U, AtLeast A n V p (u-A.cochains.H x) := by
  induction p with
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ hp => (Nat.not_lt_zero _ hp).elim⟩
  | succ p ih =>
    obtain ⟨x,hx,hp⟩ := ih
    have he : A.cochains.H (u-A.cochains.H x) n = 0 := by
      rw [map_sub,A.cochains.H_squared A.cancel,sub_zero,hc]
    obtain ⟨y,hy,hj⟩ := h.step s hU (Submodule.sub_mem _ hu (hU.horizontal hx)) he hp
    exact ⟨x+y,Submodule.add_mem _ hx hy,by rwa [map_add,sub_add_eq_sub_sub]⟩

include h s hU in
theorem rows : Rows A U := by
  intro u hu n hc
  obtain ⟨x,hx,he⟩ := h.truncate s hU hu hc (Fintype.card (Vertex l)+1)
  exact ⟨x,hx,funext fun j => (sub_eq_zero.mp (he j (Nat.lt_succ_of_le (Finset.card_le_univ _)))).symm⟩

end ExactCorners

variable {m : ℕ} (f : Fin m → Fin l)

def kept := Finset.univ.image (fun a => (f a).succ)

theorem splits : Splits (kept f) (deleted f) := by
  intro i hi
  change i ∉ range (Change.target f) at hi
  rw [in_range] at hi
  push Not at hi
  obtain ⟨a,ha,hb⟩ := hi
  have hz : a ≠ 0 := fun he => hb ⟨0,(Change.at_zero f).trans he.symm⟩
  have hg : a ∈ outside (kept f) i := Finset.mem_sdiff.mpr ⟨ha,fun hx => by
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hx
    exact hb ⟨b.succ,(Change.at_chart f b).trans he⟩⟩
  let r := index _ ⟨a,hg,hz⟩
  have hr : setAt r = outside (kept f) i := setAt_index _ _
  exact ⟨r,fun ht => hb ((in_range f _).mp ht a (hr.symm ▸ hg)),hr.symm⟩

theorem subcover (h : Injective f) (e : ExactCorners A (kept f) (deleted f)) (k : ℕ) :
    Bijective (Refinement.induced A f k) :=
  restriction A f h ((e.rows (splits f) (upper f)).acyclic (upper f)) k

end SharpPeriods.Leray


end

/-! # Ordering the vertices in a corner -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open scoped Classical
namespace SharpPeriods.Leray

variable {l : ℕ} {V : Finset (Vertex l)} {r : Index l}
    (h : Disjoint (setAt r) V) (S : Keys V) (a : ↥V)

def factor (r : Index l) (S : Keys V) := ∏ a ∈ S, Cube.parity (setAt r) a.val

theorem factor_sq : factor r S * factor r S = 1 := by
  simp only [factor,← Finset.prod_mul_distrib,Cube.parity_sq,Finset.prod_const_one]

include h in
theorem node_sign : Cube.parity (setAt (node V r S)) a.val = Cube.parity (setAt r) a.val * Cube.parity S a := by
  have he : Disjoint (setAt r) (S.image Subtype.val) := by
    refine Finset.disjoint_left.mpr ?_
    rintro _ hv hS
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hS
    exact Finset.disjoint_left.mp h hv b.2
  rw [set_node,Cube.parity,Finset.prod_union he,Finset.prod_image (Subtype.val_injective.injOn)]
  rfl

include h in
theorem coefficient_face (ha : a ∈ S) :
    coefficient (node V r (S.erase a)) (node V r S) * factor r (S.erase a) = factor r S * Cube.parity S a := by
  have hj := (key_mem h S a).mpr ha
  have h₁ : a.val ∉ setAt (node V r (S.erase a)) := by rw [erase_node h];exact Finset.notMem_erase _ _
  have h₂ : setAt (node V r S) = insert a.val (setAt (node V r (S.erase a))) := by rw [erase_node h,Finset.insert_erase hj]
  rw [coefficient_eq h₁ h₂,erase_node h,Cube.parity_erase,node_sign h,mul_right_comm]
  exact congrArg (· * Cube.parity S a) (Finset.mul_prod_erase S (fun b => Cube.parity (setAt r) b.val) ha)

end SharpPeriods.Leray


end

/-! # Completed forms on a principal affine cover -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Leray

theorem parity {α : Type} [LinearOrder α] (S : Finset α) (i : α) :
    Cube.parity S i = (Koszul.sign S i : ℂ) := by
  simp only [Cube.parity,Cube.swapSign,← Finset.prod_filter,Finset.prod_const,Koszul.sign,Int.cast_pow,Int.cast_neg,Int.cast_one]

variable {l : ℕ} {K : Type} [CommRing K] (A : Covering l K) (V : Finset (Vertex l)) (r : Index l)

structure Principal where
  p : ↥V → A.ring r
  cover : Ideal.span (Set.range p) ⊔ A.ideal r = ⊤
  localize : ∀ S, Localization.Sections (A.restrict r (node V r S) (below V r S))
    (Submonoid.powers (Koszul.prodAt p S)) (A.ideal r) (A.ideal (node V r S))

structure Coordinates (R : Type) [CommRing R] [Algebra K R] where
  I : Ideal R
  p : ↥V → R
  cover : Ideal.span (Set.range p) ⊔ I = ⊤
  map : ∀ S, R →ₐ[K] A.ring (node V r S)
  comm : ∀ S T (h : S ⊆ T), (A.restrict _ _ (node_mono V r h)).comp (map S) = map T
  localize : ∀ S, Localization.Sections (map S) (Submonoid.powers (Koszul.prodAt p S)) I (A.ideal (node V r S))

variable {A V r}

def Principal.coords (P : Principal A V r) : Coordinates A V r (A.ring r) :=
  ⟨A.ideal r,P.p,P.cover,fun S => A.restrict _ _ (below V r S),
    fun S _ h => A.comp _ _ _ (below V r S) (node_mono V r h),P.localize⟩


namespace Coordinates

variable [Algebra ℂ K] {R : Type} [CommRing R] [Algebra K R]
    (P : Coordinates A V r R) (h : Disjoint (setAt r) V) (n : ℕ)

abbrev Source := Koszul.Formal P.I (Omega K R n) P.p

def rotate (w : P.Source n) : Row A n V r := fun S =>
  algebraMap ℂ K (factor r S) • (P.localize S).complete n (w S)

def unrotate (w : Row A n V r) : P.Source n := fun S =>
  ((P.localize S).complete n).symm (algebraMap ℂ K (factor r S) • w S)

theorem left (w : P.Source n) : P.unrotate n (P.rotate n w) = w := by
  funext S
  simp only [unrotate,rotate,smul_smul,← map_mul,factor_sq,map_one,one_smul,AddEquiv.symm_apply_apply]

theorem right (w : Row A n V r) : P.rotate n (P.unrotate n w) = w := by
  funext S
  simp only [unrotate,rotate,smul_smul,← map_mul,factor_sq,map_one,one_smul,AddEquiv.apply_symm_apply]

theorem link {S T : Keys V} (h : S ⊆ T) (w : P.Source n) :
    Refinement.res A n (node V r S) (node V r T) ((P.localize S).complete n (w S)) =
      (P.localize T).complete n (AdicCompletion.map P.I
        (Koszul.Away.restrict _ (Koszul.prod_sub P.p h)) (w S)) := by
  rw [Refinement.res,dite_eq_left (node_mono V r h)]
  exact Localization.Sections.restrict n _ (A.along _ _ (node_mono V r h)) (P.comm S T h)
    (P.localize S) (P.localize T) (Koszul.prod_sub P.p h) (w S)

theorem completed_entry {ι R₀ M : Type} [LinearOrder ι] [CommRing R₀] [AddCommGroup M] [Module R₀ M]
    (I : Ideal R₀) (p : ι → R₀) (w : Koszul.Formal I M p) (d : DecidableEq ι) (S : Finset ι) :
    letI := d
    Koszul.completed I M p w S = ∑ a ∈ S, Koszul.sign S a • AdicCompletion.map I
      (Koszul.Away.restrict _ (Koszul.prod_sub p (Finset.erase_subset a S))) (w (S.erase a)) := by
  rw [Subsingleton.elim d (LinearOrder.toDecidableEq : DecidableEq ι)]
  rfl

include h in
theorem commutes (w : P.Source n) :
    delta A n V r (P.rotate n w) = P.rotate n (Koszul.completed _ _ _ w) := by
  funext S
  simp only [delta,rotate]
  rw [completed_entry _ _ _ (inferInstance : DecidableEq ↥V)]
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Refinement.edge,LinearMap.smul_apply,map_smul,smul_smul,← map_mul,coefficient_face h S a ha,
    map_mul,mul_smul,P.link n (Finset.erase_subset a S),map_zsmul,parity,map_intCast,Int.cast_smul_eq_zsmul]

include P h in
theorem primitive (u : Row A n V r) (hu : delta A n V r u = 0) : ∃ v, delta A n V r v = u := by
  let D := Koszul.completed P.I (Omega K R n) P.p
  have he : P.rotate n (D (P.unrotate n u)) = 0 := by
    rw [← P.commutes h n,P.right,hu]
  have hz : P.rotate n 0 = 0 := by
    funext S
    simp only [rotate,Pi.zero_apply,map_zero,smul_zero]
  have hx : P.unrotate n u ∈ D.ker := LeftInverse.injective (P.left n) (he.trans hz.symm)
  have hy := Koszul.completed_affine P.I (Omega K R n) P.p P.cover
  obtain ⟨w,hw⟩ := hy.le hx
  exact ⟨P.rotate n w,by rw [P.commutes h n,hw,P.right]⟩

end Coordinates

variable {m : ℕ} [Algebra ℂ K]

theorem Principal.primitive (P : Principal A V r) (h : Disjoint (setAt r) V)
    (n : ℕ) (u : Row A n V r) (hu : delta A n V r u = 0) : ∃ v, delta A n V r v = u :=
  P.coords.primitive h n u hu

def PrincipalCorners (A : Covering l K) (V : Finset (Vertex l)) (U : Set (Index l)) :=
  ∀ r ∈ U, Disjoint (setAt r) V → Nonempty (Principal A V r)

theorem PrincipalCorners.exact {U : Set (Index l)} (h : PrincipalCorners A V U) : ExactCorners A V U :=
  fun r hr he => (h r hr he).some.primitive he

theorem principal (f : Fin m → Fin l) (hf : Injective f) (h : PrincipalCorners A (kept f) (deleted f)) (k : ℕ) :
    Bijective (Refinement.induced A f k) := subcover A f hf h.exact k

end SharpPeriods.Leray
