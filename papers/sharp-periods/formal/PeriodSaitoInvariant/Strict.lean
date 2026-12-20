module

public import PeriodSaitoDifferential.Theorem

@[expose] public section

/-!
# Strictness of the intermediate inclusion from the exceptional grade
-/

noncomputable section

namespace SharpPeriods.SaitoInvariant

open Set Function Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal
open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryCyclic (meet)
set_option autoImplicit false

variable {r : ℕ} {A : Sq K r} (h : Specializable A) {W : Submodule K (Row K r)}
  {U R : Submodule O (Row K r)}


open BoundaryFiltered (term graded startFlag)
variable {F : ℤ → Submodule K (Row K r)} (g : BoundaryFiltered.Hodge A F)
local notation "U₀" => V A 0
local notation "U₁" => higher A 0

include h
theorem included (i : ℤ) : term g U₁ i≤term g U₀ i⊓middle A := by
  apply le_inf
  · apply (startFlag g U₁).least A (term g U₀)
    · exact fun k _ v => (startFlag g U₀).base A k ⟨(ordered h 0).2 v.1,v.2⟩
    exact (startFlag g U₀).filtered A
  rw [← (BoundaryFiltered.extensions h g).middle]
  exact BoundaryCompatibility.included _ _ _

theorem strict_of_zero (v : ∀ i,graded 0 g U₀ i⊓grade A 0 (middle A)≤graded 0 g U₁ i) :
    ∀ i,term g U₁ i=term g U₀ i⊓middle A := by
  let Z (L : Submodule O (Row K r)) := ∀ i,(term g U₀ i⊓middle A)⊓L≤term g U₁ i
  have high : Z U₁ := fun i _ t => (startFlag g U₁).base A _ ⟨t.2,BoundaryFiltered.generic _ _ _ t.1.1⟩
  have go (b : ℚ) (q : Z (higher A b))
      (d : ∀ i,grade A b (term g U₀ i⊓middle A)≤graded b g U₁ i) : Z (V A b) := by
    rintro i x ⟨y,a⟩
    let z : complex (V A b) := ⟨x,a⟩
    obtain ⟨r,t,e⟩ := d i (in_grade b (x:=z) y)
    have w := (BoundaryV.represents z r).mp e.symm
    exact (sub_add_cancel x r.val) ▸ (term g U₁ i).add_mem
      (q i ⟨(term g U₀ i⊓middle A).sub_mem y (included h g i t),w⟩) t
  have init : Z U₀ := go 0 high fun i => (le_inf (grade_le _ inf_le_left) (grade_le _ inf_le_right)).trans (v i)
  have next (b : ℚ) (q : b<0) (u : Z (higher A b)) : Z (V A b) := by
    apply go b u
    rintro i x ⟨y,⟨c,t⟩,rfl⟩
    have e := BoundaryFiltered.d_graded h b g U₀ q.le (nested h q) i
    obtain ⟨_,⟨x₀,m,rfl⟩,n⟩ := e.ge (in_grade b (x:=y) c)
    obtain ⟨_,⟨z,d,rfl⟩,o⟩ :=
      (derivative_iso h b (U:=middle A) (stable A _) q.ne).ge (in_grade b (x:=y) t)
    have a : gr A (b+1) x₀=gr A (b+1) z := (d_iso h b q.ne).1 (n.trans o.symm)
    have hc := (BoundaryCompatibility.active h g U₀ (Or.inl rfl) (⊤ : Submodule K (Row K r))
      (fun _ _ => Submodule.mem_top) (by
        intro f j
        unfold BoundaryEigen.Compatible
        rw [inf_top_eq,show induced A f ⊤=⊤ from grade_top f le_top,inf_top_eq]))
    have ht : SaitoDifferential.Localizes (middle A) (⊤ : Submodule K (Row K r)) :=
      fun y => ⟨fun _ => full h y,fun _ => Submodule.mem_top⟩
    have b' := SaitoDifferential.joint h (fun _ _ => Submodule.mem_top) (stable A _) ht g U₀ (Or.inl rfl) hc (b+1) (i+1)
    obtain ⟨l,f,k⟩ := b'.ge ⟨in_grade _ (x:=x₀) m,a.symm ▸ in_grade _ (x:=z) d⟩
    have f' := u (i+1) ⟨f,nested h (lt_add_one b) l.prop⟩
    rw [← n,← k]
    exact differentiate h b ((startFlag g U₁).filtered A i) (in_grade _ (x:=l) f')
  intro i
  refine le_antisymm (included h g i) ?_
  intro x hx
  obtain ⟨b,t⟩ := (properties h).exhaustive x
  rcases le_total 0 b with q|q
  · exact init i ⟨hx,(properties h).decreasing q t⟩
  exact BoundaryMinimal.descend h (U:=Z) q init (fun y _ => next y) i ⟨hx,t⟩


end SharpPeriods.SaitoInvariant
