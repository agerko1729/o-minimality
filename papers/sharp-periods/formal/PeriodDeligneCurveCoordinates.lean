module

public import PeriodDeligneCurveEquation

@[expose] public section

/-! # Two opposing systems of generators on the normalized line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveCoordinates
open DeligneCurveField DeligneCurveEquation
variable {L:Type} [Field L] [Algebra ℂ L] {z:L}
theorem generators (s:Subalgebra ℂ L) [Algebra.FiniteType ℂ s] :
    ∃u:Finset L,Algebra.adjoin ℂ (↑u:Set L)=s := by
  obtain ⟨u,h⟩ := (inferInstance:Algebra.FiniteType ℂ s).out
  refine ⟨u.image s.val,?_⟩
  rw [Finset.coe_image,←AlgHom.map_adjoin,h,Algebra.map_top]
  exact s.range_val

def Equation (z:L) (N:ℕ) (a:L) := Bounded z N a ∨ Bounded z⁻¹ N (a/z^N)
theorem allows {N k} (e:k≤N) : Equation z N (z^k) :=
  Or.inl ⟨1,by decide,fun _ => z^k,fun _ => basic e,by simp⟩

theorem Equation.rings {N} {a:L} (t:Equation z N a) (u:z≠0) :
    a∈ring z ∧ a/z^N∈ring z⁻¹ := by
  rcases t with h|h
  · exact ⟨h.here,h.opposite u⟩
  refine ⟨?_,h.here⟩
  simpa [inv_pow,u] using h.opposite (inv_ne_zero u)

structure System (z:L) where
  N : ℕ
  positive : 0<N
  m : ℕ
  q : Fin m → L
  all : ∀k≤N,z^k∈range q
  equation : ∀i,Equation z N (q i)
  near : Algebra.adjoin ℂ (range q)=ring z
  far : Algebra.adjoin ℂ (range (fun i => q i/z^N))=ring z⁻¹
end SharpPeriods.DeligneCurveCoordinates


end

/-! ## An algebraic projective coordinate list with both complete charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveCoordinates
open DeligneCurveField DeligneCurveEquation
variable {L:Type} [Field L] [Algebra ℂ L] {z:L}
theorem system (h:Parameter z) : Nonempty (System z) := by
  have := h.finiteRing.1
  have := h.inv.finiteRing.1
  obtain ⟨u,hu⟩ := generators (ring z)
  obtain ⟨v,hv⟩ := generators (ring z⁻¹)
  obtain ⟨n,a⟩ := simultaneous u (hu ▸ Algebra.subset_adjoin)
  obtain ⟨p,b⟩ := simultaneous v (hv ▸ Algebra.subset_adjoin)
  let N := n+p+1
  let s := (Finset.range (N+1)).image (z^·) ∪ u ∪ v.image (· * z^N)
  let e := (Fintype.equivFin s).symm
  let q := fun i => (e i).val
  have r : range q = ↑s := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩;exact (e i).prop
    intro t
    exact ⟨e.symm ⟨y,t⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have t (i) : Equation z N (q i) := by
    have t' : q i∈s := (e i).prop
    simp only [s,Finset.mem_union,Finset.mem_image,Finset.mem_range] at t'
    rcases t' with (⟨k,w,d⟩ | w) | ⟨y,w,d⟩
    · rw [←d];exact allows (Nat.lt_succ_iff.mp w)
    · exact Or.inl ((a _ w).larger (by omega))
    right
    rw [←d,mul_div_cancel_right₀ _ (pow_ne_zero _ h.ne)]
    exact (b _ w).larger (by omega)
  refine ⟨⟨N,by omega,_,q,?_,t,?_,?_⟩⟩
  · intro k w
    rw [r]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨k,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr w),rfl⟩))
  · refine le_antisymm (Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩;exact ((t i).rings h.ne).1)) ?_
    rw [←hu,r]
    exact Algebra.adjoin_mono fun _ w => Finset.mem_union_left _ (Finset.mem_union_right _ w)
  refine le_antisymm (Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩;exact ((t i).rings h.ne).2)) ?_
  rw [←hv]
  apply Algebra.adjoin_mono
  intro y hy
  have c : y*z^N∈s := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
  obtain ⟨i,hi⟩ := r.symm ▸ (show y*z^N∈(↑s:Set L) from c)
  exact ⟨i,by change q i/z^N=y;rw [hi,mul_div_cancel_right₀ _ (pow_ne_zero _ h.ne)]⟩

structure Claims : Prop where
  charts : ∀(L:Type) [Field L] [Algebra ℂ L] (z:L),Parameter z → Nonempty (System z)
theorem verified : Claims := ⟨@system⟩
end SharpPeriods.DeligneCurveCoordinates
