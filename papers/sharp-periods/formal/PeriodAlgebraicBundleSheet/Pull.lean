module

public import PeriodAlgebraicBundleSheet.Coordinates

@[expose] public section

/-! # Functoriality of the tame cochains of complex points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open AlgebraicBundleLine
open scoped AffineRings
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (E : Emb R) (F : Emb S) (u : R →ₐ[ℂ] S) {U : Set (Pt R)} {V : Set (Pt S)}

theorem tuple {k l m : ℕ} {g : SharpLN.LN.RealSpace k → SharpLN.LN.RealSpace l}
    {f : SharpLN.LN.RealSpace l → SharpLN.LN.RealSpace m}
    (h : Stokes.Description.Tuple f) (j : Stokes.Description.Tuple g) : Stokes.Description.Tuple (f ∘ g) := by
  choose d p _ hp using j
  intro i
  obtain ⟨_,q,_,hq⟩ := h i
  let v := MvPolynomial.bind₁ p q
  refine ⟨v.totalDegree,v,le_rfl,fun x => ?_⟩
  have e : (fun i => MvPolynomial.aeval x (p i)) = g x := funext fun i => hp i x
  change MvPolynomial.aeval x (MvPolynomial.bind₁ p q) = _
  rw [MvPolynomial.aeval_bind₁,e]; exact hq _

def pre : C(Pt S,Pt R) := ⟨fun x => x.comp u,AffineRings.continuous_pre u⟩
theorem preserves (h : MapsTo (pre u) V U) : Cochains.Preserves (kind F V) (kind E U) (pre u) := by
  intro k σ hσ
  refine ⟨fun x => h (hσ.1 x),Stokes.tame_of_defined ((Stokes.defined_of_tame hσ.2).along
    (P := fun x y => y = E.pre F u x) (fun hu hv => hv.eqv (tuple (E.pre_poly F u) hu)) ?_)⟩
  intro x y
  change y = E.pre F u (F.store (σ x)) ↔ y = E.store ((σ x).comp u)
  rw [E.pre_store]

def pull (h : MapsTo (pre u) V U) : Map (cochains E U) (cochains F V) :=
  Cochains.pull (pre u) (preserves E F u h)
def cut {W : Set (Pt R)} (h : W ⊆ U) := Cochains.cut (frame E).map h

theorem pull_bijective (h : MapsTo (pre u) V U) (a : Cochains.Captures (frame E) U)
    (b : Cochains.Captures (frame F) V) (t : ContinuousMap.HomotopyEquiv V U)
    (ht : ∀ x, (t.toFun x).val = pre u x.val) : Bijective (pull E F u h).h := by
  have e : Cochains.sliced (pre u) h = t.toFun := ContinuousMap.ext fun x => Subtype.ext (ht x).symm
  rw [pull,← Cochains.natural b a (pre u) h,e]
  exact Cochains.induced_bijective b a t

theorem maps : MapsTo (pre u) univ univ := fun _ _ => mem_univ _
def morphism := pull E F u (maps u)
theorem iso (h : Bijective u) : Bijective (morphism E F u).h := by
  let e := AlgEquiv.ofBijective u h
  let t : Pt S ≃ₜ Pt R := {
    toFun := pre u
    invFun := pre e.symm.toAlgHom
    left_inv x := DFunLike.ext _ _ fun b => congrArg x (e.apply_symm_apply b)
    right_inv x := DFunLike.ext _ _ fun b => congrArg x (e.symm_apply_apply b)
    continuous_toFun := (pre u).continuous
    continuous_invFun := (pre e.symm.toAlgHom).continuous }
  exact pull_bijective E F u _ (full E).captures (full F).captures
    (((Homeomorph.Set.univ _).trans t).trans (Homeomorph.Set.univ _).symm).toHomotopyEquiv (fun _ => rfl)

end SharpPeriods.AlgebraicBundleSheet


end

/-! ## Induced isomorphisms for the actual central fiber and punctured locus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open AlgebraicBundleLine
open scoped AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R]
    (X : Sheet ℂ R (Option I)) (E : Emb R) (a : ℂ)

def embedFiber := standard (X.fiber a)
theorem inside : MapsTo (pre (X.cut a)) univ (central X a) :=
  fun x _ => (fiberHomeo X a x).property
def center := pull E (embedFiber X a) (X.cut a) (inside X a)
theorem center_bijective : Bijective (center X E a).h :=
  pull_bijective _ _ _ _ (described_central _ _ _).captures (full _).captures
    ((Homeomorph.Set.univ _).trans (fiberHomeo X a)).toHomotopyEquiv fun _ => rfl

abbrev outer := (central X a)ᶜ
theorem outer_eq : AffineRings.basic (X.param a) = outer X a := by
  ext x
  change x (X.param a) ≠ 0 ↔ x X.t - a ≠ 0
  simp [Sheet.param]
theorem outer_open : IsOpen (outer X a) := by rw [← outer_eq]; exact AffineRings.basic_open _

variable [Fintype I]
def punctured := standard (X.away (X.param a))
theorem outside : MapsTo (pre (AlgebraicBundleCurve.Arrow.away X (X.param a)).f) univ (outer X a) := by
  rw [← outer_eq]
  exact fun x _ => (AffineRings.Away.homeo _ _ x).property

def puncture := pull E (punctured X a) _ (outside X a)
theorem puncture_bijective : Bijective (puncture X E a).h :=
  pull_bijective _ _ _ _ ((full _).open' (outer_open _ _)) (full _).captures
    (((Homeomorph.Set.univ _).trans (AffineRings.Away.homeo _ _)).trans
      (Homeomorph.setCongr (outer_eq X a))).toHomotopyEquiv fun _ => rfl

end SharpPeriods.AlgebraicBundleSheet
