module

public import PeriodIntrinsicFibers.Reindex

@[expose] public section

/-!
# Closed images of complex fibers and clopen restrictions of schemes
-/

noncomputable section

namespace SharpPeriods.OrderedMarks

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ join)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X S T Z : Space} {n : ℕ}


theorem detects [LocallyOfFiniteType X.hom] {A : Set X.left} (h : IsClosed A) (k : A.Nonempty) :
    ∃ x : Point X,origin x∈A := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨y,a,c⟩ := nonempty_inter_closedPoints k h.isLocallyClosed
  obtain ⟨x,b⟩ := (Schemes.closedPoints X).surjective ⟨y,c⟩
  exact ⟨x,(show origin x=y from congrArg Subtype.val b).symm ▸ a⟩

theorem image [LocallyOfFiniteType X.hom] [LocallyOfFiniteType S.hom] (q : X ⟶ S) (x : Point S)
    {A : Set X.left} (h : IsClosed A) :
    origin x∈q.left '' A ↔ ∃z,origin z∈A ∧ along q z=x := by
  constructor
  · rintro ⟨y,b,e⟩
    obtain ⟨z,c,f⟩ := detects (h.inter ((Schemes.origin_closed x).preimage q.left.continuous)) ⟨y,b,e⟩
    exact ⟨z,c,Schemes.origin_injective f⟩
  rintro ⟨z,a,rfl⟩;exact ⟨_,a,rfl⟩

variable {U : Set X.left} (c : IsClopen U)
abbrev opens : X.left.Opens := ⟨U,c.2⟩
abbrev patch := Over.mk ((opens c).ι ≫ X.hom)
abbrev incl : patch c ⟶ X := Over.homMk (opens c).ι rfl
instance open_on : IsOpenImmersion (incl c).left := inferInstanceAs (IsOpenImmersion (opens c).ι)
theorem support : range (incl c).left=U := (opens c).range_ι
instance closed_on : IsClosedImmersion (incl c).left :=
  ⟨⟨(incl c).left.isOpenEmbedding.toIsEmbedding,by rw [support];exact c.1⟩⟩
theorem incidence (x : Point X) : x∈range (along (incl c)) ↔ origin x∈U := by
  rw [Schemes.origin_mem,support]


end SharpPeriods.OrderedMarks
