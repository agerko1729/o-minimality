module

public import PeriodSaitoInvariant.Spectrum

@[expose] public section

/-!
# Rational comparison and the three open extension weights on the unit eigenspace
-/

noncomputable section

namespace SharpPeriods.SaitoInvariant

open Function Set Module
open Module.End (maxGenEigenspace)
open scoped Classical
set_option autoImplicit false
variable {K V L E : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Field L] [AddCommGroup E] [Module L E] [FiniteDimensional L E] (A : End K V) (B : End L E)


open SaitoNearby (Matches)
open KashiwaraGlue (openStar openShriek Flag)

theorem descend {X : Submodule K V} {Y : Submodule L E} {f : V →+ E}
    (s : Matches f X Y) (t : ∀ x,B (f x)=f (A x)) (i : Injective f)
    (p : MapsTo (part B) Y Y) : Matches f (fixed A⊓X) (fixed B⊓Y) := by
  have m (v : V) : f v∈fixed B ↔ v∈fixed A := by
    rw [mem,mem]
    exact exists_congr fun k => by rw [powers A B f t,← f.map_zero,i.eq_iff]
  have n (v : V) : f v∈fixed B⊓Y ↔ v∈fixed A⊓X := and_congr (m _) (s.2 v)
  let Z := AdmissibleScalars.extend (L:=L) f (fixed A⊓X)
  have a : Y≤Z.comap (part B) := by
    rw [s.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change part B (f x)∈Z
    have b := p ((s.2 x).mpr hx)
    rw [natural A B f t] at b ⊢
    exact Submodule.subset_span ⟨part A x,⟨belongs A x,(s.2 _).mp b⟩,rfl⟩
  refine ⟨le_antisymm (fun x u => ?_) (Submodule.span_le.mpr ?_),n⟩
  · rw [← self B u.1]
    exact a u.2
  rintro _ ⟨x,hx,rfl⟩
  exact (n x).mpr hx

structure Action (A N : End K V) (W M : Flag K V) : Prop where
  commute : Commute (part A) N
  weights : ∀ j,MapsTo (part A) (W j) (W j)
  relative : ∀ j,MapsTo (part A) (M j) (M j)

namespace Action
variable {A} {N : End K V} {W M : Flag K V} (s : Action A N W M)
include s
theorem operator (v : V) : part A (N v)=N (part A v) := DFunLike.congr_fun s.commute.eq v

theorem range : MapsTo (part A) N.range N.range := by
  rintro _ ⟨v,rfl⟩
  exact ⟨part A v,(s.operator _).symm⟩

theorem star (j : ℤ) : MapsTo (part A) (openStar N W M j) (openStar N W M j) :=
  KashiwaraGlue.maps (part A).toAddMonoidHom (part A).toAddMonoidHom s.operator (fun _ => rfl)
    s.weights (fun _ => s.relative _) j

theorem shriek (j : ℤ) : MapsTo (part A) (openShriek N W M j) (openShriek N W M j) :=
  KashiwaraGlue.maps (part A).toAddMonoidHom (part A).toAddMonoidHom (fun _ => rfl) s.operator
    s.weights s.relative j

theorem formula (j : ℤ) : fixed A⊓openStar N W M j =
    (fixed A⊓W (j-1)).map N ⊔ (fixed A⊓(M (j-2)⊓W (j-1))) := by
  rw [restrict_image A N s.commute (s.weights _)]
  symm
  apply summands
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨part A v,s.weights _ hv,(s.operator _).symm⟩
  exact fun _ v => ⟨s.relative _ v.1,s.weights _ v.2⟩
end Action


end SharpPeriods.SaitoInvariant
