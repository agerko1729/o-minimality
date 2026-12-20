module

public import PeriodSaitoPolarizations.Ordinary

@[expose] public section

/-!
# Transport on arbitrary subquotients of the integral weight system
-/

noncomputable section

namespace SharpPeriods.SaitoPolarizations

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}

open DeligneGradedMap (Grade)
open FiniteHodge (Bil)
variable (v : Ordinary M) {a b : ℤ} {n : ℕ}

abbrev fiber (M : Structure P) (a b : ℤ) := fun x => DeligneGradedMap.Space (M x) a b
abbrev integers (M : Structure P) (a b : ℤ) := fun x => DeligneGradedMap.lattice (M x) a b
abbrev Column (M : Structure P) (a b : ℤ) (n : ℕ) := ∀ x, Grade (M x) a b n
abbrev Forms (M : Structure P) (a b : ℤ) := ∀ x,Bil (fiber M a b x)

include v in
theorem moves (γ : Path x y) (k : ℤ) : Agrees (travel (P:=P) γ) ((M x).W k) ((M y).W k) :=
  RationalHodge.transport P.space P.degree P.stable γ 1 γ.target (RelativeBetti.contracts_scheme S).joins
    (fun z => (M z).W k) (v.parallel k)

def act (γ : Path x y) (a b : ℤ) : fiber M a b x ≃ₗ[ℂ] fiber M a b y :=
  RationalHodge.map (travel (P:=P) γ) (moves v γ a) (moves v γ b)

theorem integral (γ : Path x y) : Agrees (act v γ a b) (integers M a b x) (integers M a b y) :=
  RationalHodge.maps _ _ _ (RationalHodge.lattice P γ 1 γ.target)

def Preserved (B : Forms M a b) := ∀ (x y) (γ : Path x y) t u,
  B y (act v γ a b t) (act v γ a b u)=B x t u

abbrev pairing (B : Column M a b n) : Forms M a b := fun x => (B x).H.B
def Ready (a b : ℤ) (n : ℕ) := ∃ B:Column M a b n,Preserved v (pairing B)
def All := ∀n:ℕ,Ready v (n-1) n n

variable {Q : Pair S} {N : Structure Q} (w : Ordinary N) (f : BoundaryProjection.Map P Q)
  (s : DeligneDescentFlags.Maps f M N)
abbrev project (a b : ℤ) (x : Point S) := DeligneGradedMap.map (s x) a b

theorem commute (γ : Path x y) (u : fiber M a b x) :
    project f s a b y (act v γ a b u)=act w γ a b (project f s a b x u) := by
  obtain ⟨t,rfl⟩ := (RationalHodge.low _ _).mkQ_surjective u
  let g := RationalHodge.restrict (travel (P:=P) γ) (moves v γ b)
  let h := RationalHodge.restrict (travel (P:=Q) γ) (moves w γ b)
  let z := fun x => DeligneGradedMap.step (s x) b
  have e : z y (g t)=h (z x t) := Subtype.ext (f.move γ t.val)
  exact congrArg (DeligneGradedMap.pr (N y) a b) e


end SharpPeriods.SaitoPolarizations
