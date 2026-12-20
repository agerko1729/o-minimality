module

public import PeriodRegularSections.Subspaces

@[expose] public section

/-!
# An exact analytic arc criterion for individual global sections
-/

noncomputable section

namespace SharpPeriods.RegularSections

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (C : Chart D.M)


variable (v : Sect P)

def Test := ∀ (C : Chart D.M) j,RationalSections.Holomorphic C.t (row D C v j) ∧ onArcs D C (row D C v j)

theorem criterion : Algebraic D v ↔ Test D v := by
  constructor
  · intro t J i
    obtain ⟨s,hs,_⟩ := t J.U.val
    let a := J.frame.equivFun s i
    have f : row D J v i=(fun x => x a) := by
      funext x
      unfold row
      rw [← hs _ (Op.mem _ x),BoundaryMixed.evaluated]
      rfl
    rw [f]
    refine ⟨fun q => ?_,fun _ e => e a⟩
    obtain ⟨u⟩ := RationalMorphism.inverse J q
    exact ⟨u,u.analytic a⟩
  exact fun h => glue D v (fun J i => (scalar D J _ (h J i).1).mpr (h J i).2)

theorem global_iff : (∃ s : Γ(D.M,⊤),Represents D v s) ↔ Test D v := by
  rw [← criterion]
  constructor
  · rintro ⟨s,hs⟩ U
    let a := Stalk.cut D.M (show U≤⊤ from le_top) s
    have t : Represents D v a := fun x hx => (MixedFlags.cut D le_top hx s).trans (hs _ _)
    exact ⟨a,t,fun _ hv => unique D v hv t⟩
  exact fun h => (h _).exists

structure Claims : Prop where
  sections : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (v : Sect P),
    (Algebraic D v ↔ Test D v) ∧ ((∃ s : Γ(D.M,⊤),Represents D v s) ↔ Test D v)
  subbundle : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) {ι : Type} [Fintype ι]
    (b : ι → Sect P),(∀ i,Test D (b i)) → (∀ x,LinearIndependent ℂ (fun i => b i x)) →
      HodgeFlags.Step D (span b)

theorem verified : Claims where
  sections D v := ⟨criterion D v,global_iff D v⟩
  subbundle D _ _ b h := subbundle D b (fun i => (criterion D (b i)).mpr (h i))


end SharpPeriods.RegularSections
