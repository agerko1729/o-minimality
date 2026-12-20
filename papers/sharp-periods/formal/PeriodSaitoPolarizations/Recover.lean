module

public import PeriodSaitoPolarizations.Normalize

@[expose] public section

/-!
# Exact recovery from a rational flat polarization, with no bound by cohomological degree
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

open DeligneIntegralSystem (data)
variable (T : (flags M d l).Polarization (depth d l)) (r : RationalHodge.RationalData (data T))
  (j : Fin l)

def Grades := ∀i : Fin l,Ready v (slot d l i.castSucc) (slot d l i.succ) (depth d l i)
abbrev form : Forms M (slot d l j.castSucc) (slot d l j.succ) := fun x => (T.H x j).B

include r in
theorem positive : Scaled (form T j) (depth d l j) := by
  intro x
  have h := DeligneIntegralSystem.full (M:=M) (d:=d) x j
  have g : lattice M d x j ⊆ RationalHodge.Q (data T) x j := by
    rintro _ ⟨t,u,rfl⟩;exact ⟨t,RationalHodge.integral _ u,rfl⟩
  have y := (RationalHodge.real_structure h).choose_spec.2 (T.H x j).conjugate (fun a b => r.conjugation _ _ a (g b))
  obtain ⟨t,u,z⟩ := RationalHodge.denominator h (T.H x j).B (fun a c b e => r.values _ _ a (g c) b (g e))
  let H := DeligneMinimal.scale (T.H x j) (t:ℝ) (by exact_mod_cast u)
  have w : ∀a∈lattice M d x j,∀b∈lattice M d x j,H.B a b∈RationalHodge.ZC := by
    intro a c b e
    change (t:ℂ)*(T.H x j).B a b∈_
    rw [←nsmul_eq_mul]
    exact z a c b e
  exact ⟨⟨h,H,y,w,DeligneIntegralSystem.step T x j⟩,t,by exact_mod_cast u,rfl⟩

include T r in
theorem fromData : Grades (d:=d) (l:=l) v := by
  have q := conditions v (PerversePeriods.canonical P 0) _ (DeligneSystems.monotone d l)
  have w : RationalHodge.Weights (data T) := ⟨fun x i => q.rising i x,q.parallel⟩
  intro i
  exact scaled v _ (fun _ _ γ t u => RationalHodge.pairing γ 1 γ.target w i r t u) (positive T r i)

theorem recover (s : Realized M d l) : Grades (d:=d) (l:=l) v := by
  obtain ⟨⟨w,g,n,a,T,r,k,b⟩,⟨e,u,p,t⟩,_⟩ := s
  change w=weights M d l at e
  change g=F M at u
  change n=depth d l at p
  change a=(fun _ => 0) at t
  subst w;subst g;subst n;subst a
  exact fromData v T r


end SharpPeriods.SaitoPolarizations
