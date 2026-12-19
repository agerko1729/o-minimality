module

public import PeriodDescent.Realization

@[expose] public section

/-!
# Integral coordinate models for a finite field extension
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Restriction of scalars on a finite algebraic frame
-/

section Scalar

open Matrix SharpPeriods.Lattice

variable {ι K L M : Type*} [Field K] [Field L] [Algebra K L] {D : Calculus K ι} {H : Calculus L ι}
  [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M] {d r : ℕ}

def Extends (H : Calculus L ι) (D : Calculus K ι) :=
  ∀ i a, H.diff i (algebraMap K L a) = algebraMap K L (D.diff i a)

def Connection.restrict (B : Connection H M) (h : Extends H D) : Connection D M where
  op := B.op
  product i a x := by
    rw [← IsScalarTower.algebraMap_smul L a x,B.product,h]
    simp only [IsScalarTower.algebraMap_smul]
  commute := B.commute

def index (i : Fin r) (b : Fin d) : Fin (r*d) := finProdFinEquiv (i,b)

def block (a : Fin (r*d)) : Fin r := (finProdFinEquiv.symm a).1

def slot (a : Fin (r*d)) : Fin d := (finProdFinEquiv.symm a).2

@[simp] theorem block_index (i : Fin r) (b : Fin d) : block (index i b) = i := by simp [block,index]

@[simp] theorem slot_index (i : Fin r) (b : Fin d) : slot (index i b) = b := by simp [slot,index]

@[simp] theorem index_block (a : Fin (r*d)) : index (block a) (slot a) = a := finProdFinEquiv.apply_symm_apply a

variable (E : Basis K L d) (F : Basis L M r)

def induced : Basis K M (r*d) where
  toFun x a := E (F x (block a)) (slot a)
  invFun y := F.symm (fun i => E.symm (fun b => y (index i b)))
  left_inv x := by simp only [block_index,slot_index,LinearEquiv.symm_apply_apply]
  right_inv y := by ext a; simp only [LinearEquiv.apply_symm_apply,index_block]
  map_add' x y := by ext; simp only [map_add,Pi.add_apply]
  map_smul' a x := by
    ext b
    simp only [RingHom.id_apply,Pi.smul_apply]
    rw [← IsScalarTower.algebraMap_smul L a x,map_smul,Pi.smul_apply,IsScalarTower.algebraMap_smul,map_smul]
    rfl

theorem induced_vec (a : Fin (r*d)) : vec (induced E F) a = vec E (slot a) • vec F (block a) := by
  apply (induced E F).injective
  rw [vec,LinearEquiv.apply_symm_apply]
  funext t
  change (Pi.single a 1 : Row K (r*d)) t = E (F (vec E (slot a) • vec F (block a)) (block t)) (slot t)
  simp only [map_smul,vec,LinearEquiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  by_cases e : block t = block a
  · rw [ite_eq_left e,mul_one,E.apply_symm_apply,Pi.single_apply]
    have he : slot t = slot a ↔ t = a := ⟨fun h => by rw [← index_block t,e,h,index_block],congrArg _⟩
    simp only [he]
  · simp [e,mt (congrArg block) e]

theorem expand {V : Type*} [AddCommGroup V] [Module K V] (U : Basis K V r) (x : V) :
    x = ∑ i, U x i • vec U i := by
  apply U.injective
  simp only [map_sum,map_smul,vec,LinearEquiv.apply_symm_apply]
  ext t
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

end Scalar

/-!
## Integral coordinate models for a finite field extension
-/

section Tables

open SharpPeriods.Lattice Arithmetic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ} (E : Basis K L d)

def integral (S : Subring K) (x : L) := ∀ i, E x i ∈ S

theorem mul_table (x y : L) (a : Fin d) :
    E (x*y) a = ∑ i, ∑ j, E x i * E y j * E (vec E i * vec E j) a := by
  nth_rw 1 [expand E x,expand E y]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [mul_left_comm, mul_assoc]

variable (S : Subring K) (h₁ : integral E S 1) (h₂ : ∀ i j, integral E S (vec E i * vec E j))

def table : Subring L where
  carrier := {x | integral E S x}
  zero_mem' i := by rw [map_zero]; exact S.zero_mem
  one_mem' := h₁
  add_mem' hx hy i := by rw [map_add]; exact S.add_mem (hx i) (hy i)
  neg_mem' hx i := by rw [map_neg]; exact S.neg_mem (hx i)
  mul_mem' hx hy i := by
    rw [mul_table]
    exact S.sum_mem fun a _ => S.sum_mem fun b _ => S.mul_mem (S.mul_mem (hx a) (hy b)) (h₂ a b i)

theorem table_vec (i : Fin d) : vec E i ∈ table E S h₁ h₂ := by
  intro k
  rw [vec,E.apply_symm_apply,Pi.single_apply]
  split <;> simp

theorem table_map (x : K) (hx : x ∈ S) : algebraMap K L x ∈ table E S h₁ h₂ := by
  have he : algebraMap K L x = x • (1:L) := by simp [Algebra.smul_def]
  intro k
  rw [he,map_smul]
  exact S.mul_mem hx (h₁ k)

theorem table_generated (h : Generated S) : Generated (table E S h₁ h₂) := by
  classical
  obtain ⟨s,hs⟩ := h
  let U := algebraMap K L '' (s : Set K) ∪ range (vec E)
  have hu : U.Finite := (s.finite_toSet.image _).union (finite_range _)
  let T := Subring.closure U
  have ha : S ≤ T.comap (algebraMap K L) := by
    rw [← hs]
    exact Subring.closure_le.mpr fun x hx => Subring.subset_closure (Or.inl ⟨x,hx,rfl⟩)
  have he : T = table E S h₁ h₂ := by
    apply le_antisymm
    · apply Subring.closure_le.mpr
      rintro _ (⟨x,hx,rfl⟩ | ⟨i,rfl⟩)
      · exact table_map E S h₁ h₂ x (hs ▸ Subring.subset_closure hx)
      · exact table_vec E S h₁ h₂ i
    intro x hx
    rw [expand E x]
    refine T.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact T.mul_mem (ha (hx j)) (Subring.subset_closure (Or.inr ⟨j,rfl⟩))
  exact he ▸ Generated.of_finite hu

def data (T : Set L) := {1} ∪ T ∪ range (fun a : Fin d × Fin d => vec E a.1 * vec E a.2)

theorem data_finite {T : Set L} (h : T.Finite) : (data E T).Finite :=
  ((finite_singleton _).union h).union (finite_range _)

theorem exists_model {T : Subring L} (ht : Generated T) :
    ∃ R : Subring K, Generated R ∧ ∀ x ∈ T, integral E R x := by
  obtain ⟨t,rfl⟩ := ht
  let U := data E (t : Set L)
  let V := ⋃ i, (fun x => E x i) '' U
  let R := Subring.closure V
  have hv : V.Finite := finite_iUnion fun _ => (data_finite E t.finite_toSet).image _
  have h (x : L) (hx : x ∈ U) : integral E R x :=
    fun i => Subring.subset_closure (mem_iUnion.mpr ⟨i,⟨x,hx,rfl⟩⟩)
  have hi : integral E R 1 := h 1 (Or.inl (Or.inl rfl))
  have hm (i j) : integral E R (vec E i * vec E j) := h _ (Or.inr ⟨(i,j),rfl⟩)
  have hT : Subring.closure (t : Set L) ≤ table E R hi hm :=
    Subring.closure_le.mpr fun x hx => h x (Or.inl (Or.inr hx))
  exact ⟨R,Generated.of_finite hv,fun _ hx => hT hx⟩

end Tables

end
end SharpPeriods.Descent
