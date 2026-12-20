module

public import PeriodHodgeArcs.Germ

@[expose] public section

/-!
# Rational interpolation of regular functions near a finite puncture or infinity
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open HodgeCurves RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  (T : Table t) (γ : ℂ → V n)

theorem curves (E : AffineRings.Affine R) (L : ∀ x,Nonempty (RationalSections.Local t x))
    (u v : V n) (w : Option ℂ) (h : missing T u v w) : Curve T (puncture u v w) := by
  let a := RationalFunctions.line u v
  have ha (s : R) : RationalSections.Holomorphic t (fun x => x s) :=
    fun x => ⟨(L x).some,(L x).some.analytic s⟩
  have hg (s : R) (i) : Sphere (fun z => vector T a s z i) := by
    have he : RationalSections.Defined E (fun x => x s) := by
      simpa only [map_one,div_one] using HodgeFlags.fraction E s 1
    have t' : HodgeCoordinates.OnCurves T.H (fun y => T.coeff (fun x => x s) y i) :=
      fun b c z hz => ((RationalSections.analytic_coeff T (ha s) i _ hz).comp (line_analytic b c z)).meromorphicAt
    obtain ⟨hv,hi⟩ := necessary (he.coeff T i) t' u v h.1
    exact ⟨fun z => if k : a z ∈ principal T.H then t' _ _ _ k else hv z k,hi⟩
  have ht : ∀ᶠ z in cofinite,a z ∈ principal T.H := by
    filter_upwards [(slice T.H u v).roots.toFinset.eventually_cofinite_notMem] with z hz
    change MvPolynomial.eval (RationalFunctions.line u v z) T.H ≠ 0
    simpa only [Multiset.mem_toFinset,Polynomial.mem_roots h.1,Polynomial.IsRoot,slice_eval] using hz
  have map (g : ℂ → ℂ) (hi : Injective g) (hc : ∀ z,z ≠ 0 → ContinuousAt g z)
      (hs : ∀ s i,Sphere (fun z => vector T a s (g z) i)) : Curve T (a ∘ g) := by
    have hb := hi.tendsto_cofinite.eventually ht
    obtain ⟨z,hz,hne⟩ := (hb.and (eventually_cofinite_ne 0)).exists
    exact ⟨hb,hs,z,hz,fun s i => ((RationalSections.analytic_coeff T (ha s) i _ hz).continuousAt.comp (f:=a ∘ g)
      ((line_analytic u v _).continuousAt.comp (f:=g) (hc z hne)))⟩
  cases w with
  | none => exact map _ inv_injective (fun _ hn => continuousAt_inv₀ hn) (fun s i => inv_sphere (hg s i))
  | some x =>
    exact map (fun z => z+x) (fun _ _ e => add_right_cancel e) (fun _ _ => continuousAt_id.add continuousAt_const)
      (fun s i => translate (hg s i) x)

end SharpPeriods.HodgeArcs
