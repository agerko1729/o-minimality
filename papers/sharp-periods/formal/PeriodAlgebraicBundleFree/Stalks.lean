module

public import PeriodAlgebraicBundleFree.Relations
public import PeriodAlgebraicBundle.Connection
public import PeriodAlgebraicBundle.FunctionField

@[expose] public section

/-! # Realizing and differentiating a finite stalk relation -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree.Stalks

open AlgebraicBundle AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
variable {X : Schemes.Space} (M : X.left.Modules) (x : X.left)

theorem cut_cut {U V W : X.left.Opens} (h : V ≤ U) (k : W ≤ V) (a : Γ(M,U)) :
    Stalk.cut M k (Stalk.cut M h a) = Stalk.cut M (k.trans h) a :=
  (M.presheaf.map_comp_apply (homOfLE h).op (homOfLE k).op a).symm

theorem cut_smul {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left,U)) (b : Γ(M,U)) :
    Stalk.cut M h (a • b) = Stalk.cutRing h a • Stalk.cut M h b :=
  M.map_smul (homOfLE h) a b

theorem representatives {U : X.left.Opens} (hx : x ∈ U) {ι : Type} [Fintype ι] (v : ι → Stalk.space M x) :
    ∃ V : X.left.Opens, ∃ (_ : V ≤ U) (h : x ∈ V) (w : ι → Γ(M,V)), ∀ i, Stalk.germ M x h (w i) = v i := by
  choose V hv c e using fun i => M.presheaf.exists_germ_eq (v i)
  let W := U ⊓ ⨅ i,V i
  have hw : x ∈ W := by
    refine ⟨hx,?_⟩
    change x ∈ (↑(⨅ i,V i) : Set X.left)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact mem_iInter.mpr hv
  have h (i) : W ≤ V i := inf_le_right.trans (iInf_le _ i)
  exact ⟨W,inf_le_left,hw,fun i => Stalk.cut M (h i) (c i),fun i => (Stalk.germ_cut M _ _ _ _).trans (e i)⟩

theorem relation (O : Op X) (ho : x ∈ O.val) {m : ℕ} (v : Fin m → Stalk.space M x)
    (a : Fin m → Stalk.ring x) (e : Relation v a) :
    ∃ (U : Op X) (_ : U ≤ O) (h : x ∈ U.val) (s : Fin m → Op.sections U M) (b : Fin m → Op.ring U),
      (∀ i, Stalk.germ M x h (s i) = v i) ∧ (∀ i, Stalk.scalar x h (b i) = a i) ∧ Relation s b := by
  obtain ⟨W,hW,hw,w,ew⟩ := representatives M x ho v
  obtain ⟨V,hV,hv,c,ec⟩ := Stalk.coefficients x hw a
  let t := fun i => Stalk.cut M hV (w i)
  have et (i) : Stalk.germ M x hv (t i) = v i := (Stalk.germ_cut M x hV hv _).trans (ew i)
  have hg : Stalk.germ M x hv (∑ i, c i • t i) = 0 := by
    simp only [map_sum,Stalk.germ_smul,et,ec]
    exact e
  obtain ⟨P,hP,hp,he⟩ := Stalk.null M x hv hg
  obtain ⟨U,hu,hU⟩ := Op.neighborhood P x hp
  let k := hU.trans hP
  refine ⟨U,(k.trans hV).trans hW,hu,fun i => Stalk.cut M k (t i),fun i => Stalk.cutRing k (c i),
    fun i => (Stalk.germ_cut M x k hu _).trans (et i),fun i => (Stalk.scalar_cut x k hu _).trans (ec i),?_⟩
  have hh : Stalk.cut M k (∑ i, c i • t i) = 0 := by
    rw [← cut_cut M hP hU,he,map_zero]
  simpa only [map_sum,Relation,cut_smul] using hh

variable [Algebra ℂ (Stalk.ring x)] (O : Op X) (hx : x ∈ O.val) {n : ℕ}
    (d : Fin n → Derivation ℂ (Stalk.ring x) (Stalk.ring x))

def LocalFields := ∀ k (U : Op X) (_ : U ≤ O) (h : x ∈ U.val),
    ∃ δ : Derivation ℂ (Op.ring U) (Op.ring U), ∀ a, d k (Stalk.scalar x h a) = Stalk.scalar x h (δ a)

include hx in
theorem stable (F : Connection M) (hd : LocalFields x O d) (m : ℕ) (v : Fin m → Stalk.space M x) :
    Stable d v := by
  intro a ha k
  obtain ⟨U,hU,hu,s,b,es,eb,e⟩ := relation M x O hx v a ha
  obtain ⟨δ,hδ⟩ := hd k U hU hu
  refine ⟨fun i => Stalk.germ M x hu ((F.affine U).apply δ (s i)),?_⟩
  have hh := congrArg (fun w => Stalk.germ M x hu ((F.affine U).apply δ w)) e
  simpa only [map_sum,map_zero,(F.affine U).leibniz,map_add,Stalk.germ_smul,← hδ,es,eb] using hh

end SharpPeriods.AlgebraicBundleFree.Stalks


end

/-! ## Coordinates generating the maximal ideal of a complex point -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree

open IsLocalRing
variable {n : ℕ}

theorem at_zero (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) (hq : ∀ i, q (MvPolynomial.X i) = 0) :
    RingHom.ker q = Ideal.span (range MvPolynomial.X) := by
  let J := Ideal.span (range (MvPolynomial.X : Fin n → MvPolynomial _ ℂ))
  have h (a : MvPolynomial (Fin n) ℂ) : a - MvPolynomial.C (q a) ∈ J := by
    induction a using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb =>
      rw [map_add,map_add,add_sub_add_comm]
      exact J.add_mem ha hb
    | mul_X a i _ =>
      rw [map_mul,hq,mul_zero,map_zero,sub_zero]
      exact J.mul_mem_left _ (Ideal.subset_span (mem_range_self _))
  refine le_antisymm ?_ (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hq i))
  intro a ha
  simpa only [show q a = 0 from ha,map_zero,sub_zero] using h a

variable {B A S : Type} [CommRing B] [CommRing A] [CommRing S] [Algebra A S] [IsLocalRing S]

theorem extended (g : B →+* A) (hg : g.Etale) (I : Ideal A) [I.IsPrime] [IsLocalization.AtPrime S I] :
    (I.comap g).map ((algebraMap A S).comp g) = maximalIdeal S := by
  let _ := g.toAlgebra
  let _ := RingHom.etale_algebraMap.mp hg
  let J := I.comap g
  have _ : J.IsPrime := inferInstance
  have _ : I.LiesOver J := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver J I
  let L := Localization.AtPrime I
  have eqn : J.map (algebraMap B L) = I.map (algebraMap A L) :=
    ((Algebra.isUnramifiedAt_iff_map_eq B J I).mp inferInstance).2.trans
      (IsLocalization.AtPrime.map_eq_maximalIdeal I L).symm
  let e := IsLocalization.algEquiv I.primeCompl L S
  have hr : e.toRingHom.comp (algebraMap A L) = algebraMap A S := RingHom.ext e.commutes
  have he := congrArg (fun K : Ideal L => K.map e.toRingHom) eqn
  rw [Ideal.map_map,Ideal.map_map,IsScalarTower.algebraMap_eq B A L,← RingHom.comp_assoc,hr] at he
  exact he.trans (IsLocalization.AtPrime.map_eq_maximalIdeal I S)

variable [Algebra ℂ A] [Algebra.Smooth ℂ A] (q : A →ₐ[ℂ] ℂ) (I : Ideal A) [I.IsPrime] [IsLocalization.AtPrime S I]
    {u : Fin n → A} {d : Fin n → Derivation ℂ A A}

theorem parameters (hi : I = RingHom.ker q) (hc : Variation.Coordinates u d) (hu : ∀ i, q (u i) = 0) :
    Ideal.span (range (algebraMap A S ∘ u)) = maximalIdeal S := by
  let g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A := MvPolynomial.aeval u
  have h := extended (S := S) g.toRingHom (SpecializationModules.etale hc) I
  have e : I.comap g.toRingHom = RingHom.ker (q.comp g) := hi ▸ rfl
  rw [e,at_zero (q.comp g) (by simpa [g] using hu),Ideal.map_span,← range_comp] at h
  change Ideal.span (range fun i => algebraMap A S (MvPolynomial.aeval u (MvPolynomial.X i))) = _ at h
  simpa only [comp_def,MvPolynomial.aeval_X] using h

end SharpPeriods.AlgebraicBundleFree


end

/-! ## Freeness of coherent connections at closed complex points -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree.Stalks

open AlgebraicBundle AlgebraicGeometry
open scoped AlgebraicGeometry
variable {X : Schemes.Space} (x : X.left) (O : Op X) (hx : x ∈ O.val)

abbrev base : Algebra ℂ (Stalk.ring x) :=
  ((Stalk.scalar x hx).comp (algebraMap ℂ (Op.ring O))).toAlgebra

section Base
variable [Algebra ℂ (Stalk.ring x)]
  (he : ∀ z, algebraMap ℂ (Stalk.ring x) z = Stalk.scalar x hx (algebraMap ℂ (Op.ring O) z))

include he in
theorem extend (v : Derivation ℂ (Op.ring O) (Op.ring O)) :
    ∃ d : Derivation ℂ (Stalk.ring x) (Stalk.ring x), ∀ a, d (Stalk.scalar x hx a) = Stalk.scalar x hx (v a) := by
  let _ := X.left.presheaf.algebra_section_stalk (⟨x,hx⟩ : O.val)
  let _ : IsScalarTower ℂ (Op.ring O) (Stalk.ring x) := IsScalarTower.of_algebraMap_eq he
  let I := (O.property.primeIdealOf ⟨x,hx⟩).asIdeal
  have _ : IsLocalization.AtPrime (Stalk.ring x) I := O.property.isLocalization_stalk ⟨x,hx⟩
  have _ := Algebra.FormallyEtale.of_isLocalization (Rₘ := Stalk.ring x) I.primeCompl
  exact ⟨Variation.Localization.prolong _ _ v,Variation.Localization.related _ _ v⟩

include he in
theorem fields {n : ℕ} (v : Fin n → Derivation ℂ (Op.ring O) (Op.ring O))
    (d : Fin n → Derivation ℂ (Stalk.ring x) (Stalk.ring x))
    (hd : ∀ i a, d i (Stalk.scalar x hx a) = Stalk.scalar x hx (v i a)) : LocalFields x O d := by
  intro i U h hu
  let g := Op.res O U h
  have e (a) : Stalk.scalar x hu (g a) = Stalk.scalar x hx a := Stalk.scalar_cut _ h hu a
  let w := Op.prolong O U h (v i)
  have eu (z) : algebraMap ℂ (Stalk.ring x) z = Stalk.scalar x hu (algebraMap ℂ (Op.ring U) z) := by
    rw [he,← g.commutes,e]
  obtain ⟨D,hD⟩ := extend x U hu eu w
  let _ := X.left.presheaf.algebra_section_stalk (⟨x,hx⟩ : O.val)
  let I := (O.property.primeIdealOf ⟨x,hx⟩).asIdeal
  have _ : IsLocalization.AtPrime (Stalk.ring x) I := O.property.isLocalization_stalk ⟨x,hx⟩
  have _ := Algebra.FormallyEtale.of_isLocalization (Rₘ := Stalk.ring x) I.primeCompl
  have heq : d i = D := Fields.determined (K := Op.ring O) (by
    intro a
    change d i (Stalk.scalar x hx a) = D (Stalk.scalar x hx a)
    rw [hd,← e a,hD,show w (g a) = g (v i a) from Op.related O U h (v i) a,e])
  exact ⟨w,heq.symm ▸ hD⟩

end Base

variable {M : X.left.Modules} [Smooth X.hom]

/-- Only the Leibniz identity is needed for freeness. -/
theorem locally (F : Connection M) (p : FieldPoint X ℂ) [Module.Finite p.ring (Stalk.space M p.center)] :
    Module.Free p.ring (Stalk.space M p.center) := by
  obtain ⟨U,h,_,hU⟩ := Op.standard (X := X) ⊤ p.center trivial
  let _ := Frame.nontrivial h
  obtain ⟨n,t,d,hc⟩ := Variation.SmoothBase.standard_coordinates (Op.ring U)
  let q := p.onRing U h
  let u := Variation.Coordinates.centered t q
  let c := hc.center q
  let I := (U.property.primeIdealOf ⟨p.center,h⟩).asIdeal
  let _ := X.left.presheaf.algebra_section_stalk (⟨p.center,h⟩ : U.val)
  have _ : IsLocalization.AtPrime p.ring I := U.property.isLocalization_stalk ⟨p.center,h⟩
  have _ : IsNoetherianRing p.ring := IsLocalization.isNoetherianRing I.primeCompl p.ring
    (Algebra.FiniteType.isNoetherianRing ℂ (Op.ring U))
  let _ := base p.center U h
  choose v hv using fun i => extend p.center U h (fun _ => rfl) (d i)
  let s := Stalk.scalar p.center h ∘ u
  have hs : Ideal.span (range s) = IsLocalRing.maximalIdeal p.ring :=
    parameters q I (p.stalk_prime U h) c (Variation.Coordinates.vanishes q)
  have hd (i j) : v i (s j) = if i=j then 1 else 0 := by
    rw [show s j = Stalk.scalar p.center h (u j) from rfl,hv]
    have he := c.dual i j
    change d i (u j) = _ at he
    rw [he]
    split <;> simp [*]
  exact free v s hs hd (stable M _ U h v F (fields _ U h (fun _ => rfl) d v hv))


end SharpPeriods.AlgebraicBundleFree.Stalks
