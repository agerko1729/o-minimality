module

public import PeriodRelativeBettiBaseChange.Ultra
public import PeriodAlgebraicPairs.Points

@[expose] public section

/-!
# Points of a finite-type affine scheme over the ultrapower are sequences of complex points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open Filter Topology Set
open scoped Topology Classical AffineRings
namespace Ultra
variable {ι A : Type} (U : Ultrafilter ι) [CommRing A] [Algebra ℂ A]

abbrev Char (A : Type) [CommRing A] [Algebra ℂ A] := A →ₐ[ℂ] ℂ

theorem equal {p q : ι → Char A} (h : p =ᶠ[(U : Filter ι)] q) : sample U p = sample U q := by
  ext a
  exact Germ.coe_eq.mpr (h.mono fun _ he => DFunLike.congr_fun he a)

theorem agrees [Algebra.FiniteType ℂ A] {p q : ι → Char A} (h : sample U p = sample U q) :
    p =ᶠ[(U : Filter ι)] q := by
  let B := AffineRings.affine A
  have e (j : Fin B.number) : ∀ᶠ i in (U : Filter ι), p i (B.π (MvPolynomial.X j)) = q i (B.π (MvPolynomial.X j)) :=
    Germ.coe_eq.mp (DFunLike.congr_fun h _)
  filter_upwards [eventually_all.mpr e] with i hi
  have eq : (p i).comp B.π = (q i).comp B.π := MvPolynomial.algHom_ext hi
  ext a
  obtain ⟨b,rfl⟩ := B.onto a
  exact DFunLike.congr_fun eq b

theorem polynomial (n : ℕ) (h : MvPolynomial (Fin n) ℂ →ₐ[ℂ] K U) :
    ∃ p, sample U p = h := by
  have e (j : Fin n) : ∃ v,cls U v = h (MvPolynomial.X j) :=
    Germ.inductionOn (p := fun z => ∃ v,cls U v = z) _ (fun v => ⟨v,rfl⟩)
  choose v hv using e
  refine ⟨fun i => MvPolynomial.aeval (fun j => v j i),MvPolynomial.algHom_ext fun j => ?_⟩
  change cls U (fun i => MvPolynomial.aeval (fun j => v j i) (MvPolynomial.X j)) = _
  simpa only [MvPolynomial.aeval_X] using hv j

theorem representatives [Algebra.FiniteType ℂ A] (h : A →ₐ[ℂ] K U) :
    ∃ p, sample U p = h := by
  let E := AffineRings.affine A
  let J := RingHom.ker E.π.toRingHom
  obtain ⟨p,hp⟩ := polynomial U E.number (h.comp E.π)
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian J
  have zero (t : T) : ∀ᶠ i in (U : Filter ι),p i t.val = 0 := by
    have h₁ : t.val ∈ J := hT ▸ Submodule.subset_span t.2
    have eq : cls U (fun i => p i t.val) = cls U (fun _ => 0) :=
      (DFunLike.congr_fun hp t.val).trans ((congrArg h h₁).trans (map_zero _))
    exact Germ.coe_eq.mp eq
  have lift : ∀ᶠ i in (U : Filter ι), ∃ z : Char A, z.comp E.π = p i := by
    filter_upwards [eventually_all.mpr zero] with i hi
    have H : J ≤ RingHom.ker (p i).toRingHom := by
      rw [← hT,Submodule.span_le]
      exact fun _ hx => hi ⟨_,hx⟩
    exact ⟨_,AlgHom.liftOfSurjective_comp E.π E.onto _ H⟩
  obtain ⟨_,z,_⟩ := lift.exists
  let q i := if e : ∃ v : Char A, v.comp E.π = p i then e.choose else z
  have he : (fun i => (q i).comp E.π) =ᶠ[(U : Filter ι)] p := lift.mono fun _ he => by
    simp only [q,dite_eq_left he]
    exact he.choose_spec
  have hh : (sample U q).comp E.π = h.comp E.π := (equal U he).trans hp
  refine ⟨q,?_⟩
  ext a
  obtain ⟨b,rfl⟩ := E.onto a
  exact DFunLike.congr_fun hh b

end Ultra

end SharpPeriods.RelativeBetti.BaseChange
