module

public import PeriodConstantGrades.Path

@[expose] public section

/-!
# A horizontal integral polarization from any fiberwise polarization
-/

noncomputable section

namespace SharpPeriods.ConstantGrades

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point)
open MixedComparison (V)
open DeligneStrata (Structure Variation)
open DeligneSystems (space lattice act lo hi At Layers Span Realized Admissible depth)
open DeligneLayers (Layer projection filtration)
open scoped Classical Schemes Topology ComplexOrder
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} (v : Variation M)
  {d l : ℕ} (j : Fin l) {x y z : Point S}



open FiniteHodge (center reaches centers)
variable (u : Trivial v j d) (t : Filtered v j d) (B : ∀ x,At M d l x j)

def push (γ : Path x y) : At M d l y j := by
  let A := PureTransfer.push (B x).full (B y).full (act v γ j) (fun z => (DeligneSystems.integral v γ j z).symm)
    (B x).polarization
  exact ⟨(B y).full,A.H,A.real,A.integral,fun p => (match_step v j t γ p).symm.trans (A.steps p)⟩

theorem pushes (γ : Path x y) (a b : space M d x j) :
    (push v j t B γ).H.B (act v γ j a) (act v γ j b)=(B x).H.B a b :=
  PureTransfer.form_eval _ (act v γ j) (B x).polarization a b

def layer (x : Point S) : At M d l x j := push v j t B (reaches x).symm.somePath

include u
theorem initial (g : x=center y) (γ : Path x y) (a b : space M d x j) :
    (layer v j t B y).H.B (act v γ j a) (act v γ j b)=(B x).H.B a b := by
  subst x
  rw [same v j u γ (reaches y).symm.somePath]
  exact pushes v j t B _ a b

theorem preserves (γ : Path x y) (a b : space M d x j) :
    (layer v j t B y).H.B (act v γ j a) (act v γ j b)=(layer v j t B x).H.B a b := by
  let c := (reaches x).symm.somePath
  obtain ⟨a,rfl⟩ := (act v c j).surjective a
  obtain ⟨b,rfl⟩ := (act v c j).surjective b
  have p := initial v j u t B (centers γ) (c.trans γ) a b
  rw [join,LinearEquiv.trans_apply,LinearEquiv.trans_apply] at p
  exact p.trans (initial v j u t B rfl c a b).symm

end SharpPeriods.ConstantGrades
