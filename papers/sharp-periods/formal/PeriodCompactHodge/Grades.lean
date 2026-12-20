module

public import PeriodCompactHodge.Absolute
public import PeriodConstantGrades

@[expose] public section

/-!
# The weight grades are constant along every path
-/

noncomputable section

namespace SharpPeriods.CompactHodge

open Set Function Filter CategoryTheory AlgebraicGeometry PureCup
open Schemes (Space Point along affine)
open DeligneTerms (Pure)
open DeligneCech (points)
open DeligneRational (dual)
open DeligneMarked (Mark mixed)
open DelignePureAbsolute (absolute)
open RelativePotential (Gives)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable (X : Space) [Pure X] {U : Mark X} (t : U.Finite)


open GeometricPeriods (Pair)
open CompactRows (first)
open CompactMotion (Marking)
open DeligneStrata (Structure)
attribute [local instance] hausdorff
variable {X} {S : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
  (L : Marking P.space (points X) n)

open DeligneSystems (travel)
variable (h : Isomorphism L)
local notation "M" => family L h

theorem zero_path {x y : Point S} (γ : Path x y) {a : MixedComparison.V (first P) x}
    (t : a∈(M x).W 0) : travel γ a∈(M y).W 0 := by
  rw [kernel] at t ⊢
  exact (travels L h γ a).trans t

theorem zero_loop {x : Point S} (γ : Path x x) {a : MixedComparison.V (first P) x}
    (t : a∈(M x).W 0) : travel γ a=a := by
  obtain ⟨p,rfl⟩ := (two L h x).1.le t
  exact L.flat γ P.stable p

theorem one_path {x y : Point S} (γ : Path x y) (p : ℤ) {a : MixedComparison.V (first P) x}
    (t : a∈(M x).F p) : travel γ a∈(M y).F p⊔(M y).W 0 := by
  have s := ((maps L h y).identifies (onto L h y) p).1
  obtain ⟨b,u,g⟩ := s.ge ((maps L h x).hodge p t)
  have k : travel γ a-b∈(M y).W 0 := by
    rw [kernel]
    change projection L h y (CompactRows.Move (first P) γ a-b)=0
    rw [map_sub,travels,g,sub_self]
  exact Submodule.mem_sup.mpr ⟨b,u,_,k,by abel⟩

theorem loops (j : Fin 2) : ConstantGrades.Loops M 0 j := by
  intro x γ a k
  fin_cases j
  · rw [zero_loop L h γ k,sub_self];exact Submodule.zero_mem _
  change travel γ a-a∈(M x).W 0
  rw [kernel]
  change projection L h x (CompactRows.Move (first P) γ a-a)=0
  rw [map_sub,travels,sub_self]

theorem paths (j : Fin 2) : ConstantGrades.Paths M 0 j := by
  intro x y γ p a u k
  fin_cases j
  · change travel γ a∈(M y).F p⊓(M y).W 0⊔(M y).W (-1)
    by_cases q : p≤0
    · have d : (M y).F p=⊤ := (effective L h y).flag _ false q
      rw [d,top_inf_eq]
      exact Submodule.mem_sup_left (zero_path L h γ k)
    have v := (effective L h x).neutral _ false (lt_of_not_ge q)
    have e : a=0 := v.le ⟨u,k⟩
    rw [e,map_zero];exact Submodule.zero_mem _
  change travel γ a∈(M y).F p⊓(M y).W 1⊔(M y).W 0
  rw [(two L h y).2,inf_top_eq]
  exact one_path L h γ p u

end SharpPeriods.CompactHodge
