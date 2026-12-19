module

public import PeriodVariation.Branch
public import PeriodConnecting.Lifts
public import PeriodCycles.Travel

@[expose] public section

/-! # The intrinsic Gauss–Manin system acts on the actual ordinary periods -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

open Horizontal Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K] {m k l r : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)]
    {E : Layout A.cochains} {t : Fin l → K} {d : Fin l → Derivation ℂ K K}
    {X : Type} [TopologicalSpace X] {B : Cycles.Transport.Bundle E.base.Ambient X}
    {V : Set E.base.Ambient} {C : Family B V m} (H : A.Atlas E C)
    (hc : Coordinates t d) (Q : Chart E.base t) (hV : Q.region ⊆ V)
    (β : Classes B k) (hβ : Parallel B k Q.region β)
    {M : Fin l → Fin r → Fin r → K} {z : Fin r → Homotopy.Cohomology A k}

def integral (c : Homotopy.Cohomology A k) (x : Space l) :=
  (Homotopy.pairing H c).value (Q.point x) (β (Q.point x))

def values (z : Fin r → Homotopy.Cohomology A k) (x : Space l) (j : Fin r) := integral H Q β (z j) x

include hc hV hβ in
theorem horizontal (h : System (gauss A k) d M z) :
    Horizontal.Section Q.domain (Q.coefficients M) (values H Q β z) := by
  let R := Embeddings.generators A
  obtain ⟨P⟩ := intrinsic_system t M R z hc.dual h
  exact section_of_system (R.atlas H) hc Q hV P β hβ

include hc hV hβ in
theorem fundamental (h : System (gauss A k) d M z) (hz : LinearIndependent K z) :
    ∃ S, Horizontal.Fundamental Q.domain (Q.coefficients M) S ∧
      ∀ x ∈ Q.domain, values H Q β z x = S x *ᵥ values H Q β z 0 := by
  have hF := Q.connected hc M (h.flat hc hz)
  obtain ⟨S,hS⟩ := hF.fundamental
  exact ⟨S,hS,hF.represent hS (horizontal H hc Q hV β hβ h)⟩

include hc hV in
theorem is_basis (e : Module.Basis (Fin r) K (Homotopy.Cohomology A k)) :
    let N := Q.coefficients (matrix (gauss A k) d e)
    ∃ S, Horizontal.Fundamental Q.domain N S ∧ ∀ α : Classes B k, Parallel B k Q.region α →
      Horizontal.Section Q.domain N (values H Q α e) ∧
      ∀ x ∈ Q.domain, values H Q α e x = S x *ᵥ values H Q α e 0 := by
  have h := basis_system (gauss A k) d e
  have hF := Q.connected hc _ (h.flat hc e.linearIndependent)
  obtain ⟨S,hS⟩ := hF.fundamental
  refine ⟨S,hS,fun α hα => ?_⟩
  have hY := horizontal H hc Q hV α hα h
  exact ⟨hY,hF.represent hS hY⟩

end SharpPeriods.Variation


end

/-! # Cohomology classes contained in finite stable submodules -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

variable {K Y : Type} [CommRing K] [Algebra ℂ K] [AddCommGroup Y] [Module K Y]
    {l : ℕ} (F : FormalConnection.Flat K Y) (d : Fin l → Derivation ℂ K K)

def FiniteClass (c : Y) :=
  ∃ N : Submodule K Y, N.FG ∧ c ∈ N ∧ ∀ i, MapsTo (F.apply (d i)) N N

theorem finite_class [Module.Finite K Y] (c : Y) : FiniteClass F d c :=
  ⟨⊤,Module.Finite.fg_top,Submodule.mem_top,fun _ _ _ => Submodule.mem_top⟩

variable {F d} {c : Y}

theorem FiniteClass.system (h : FiniteClass F d c) :
    ∃ r, ∃ (z : Fin (r+1) → Y) (M : Fin l → Fin (r+1) → Fin (r+1) → K),
      z 0 = c ∧ System F d M z := by
  obtain ⟨N,hN,hc,hF⟩ := h
  let _ := Module.Finite.of_fg hN
  obtain ⟨r,v,hv⟩ := Module.Finite.exists_fin (R:=K) (M:=N)
  let z : Fin (r+1) → N := Fin.cons ⟨c,hc⟩ v
  have hm i (j : Fin (r+1)) : ∃ a : Fin (r+1) → K,
      F.apply (d i) (z j).val = ∑ b,a b • (z b).val := by
    let y : N := ⟨_,hF i (z j).property⟩
    have hy : y ∈ Submodule.span K (range v) := by rw [hv]; exact Submodule.mem_top
    obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy
    refine ⟨Fin.cons 0 w,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,zero_smul,zero_add,z,Fin.cons_succ]
    have he := congrArg N.subtype hw.symm
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he
  choose M hM using hm
  exact ⟨r,fun i => (z i).val,M,rfl,hM⟩

end SharpPeriods.Variation


end

/-! # Evaluation of linear combinations at an ordinary Betti class -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {m k l r : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    {E : Layout A.cochains} {t : Fin l → K} {d : Fin l → Derivation ℂ K K}
    {X : Type} [TopologicalSpace X] {B : Cycles.Transport.Bundle E.base.Ambient X}
    {V : Set E.base.Ambient} {C : Family B V m} (H : A.Atlas E C)
    (hc : Coordinates t d) (Q : Chart E.base t) (hV : Q.region ⊆ V)
    {F : ∀ i, Vector (d i) A} {M : Fin l → Fin r → Fin r → K} {z : Fin r → A.cochains.Cohomology k}
    (P : LiftsSystem F M z)


theorem evaluate_sum (p : E.base.Ambient) (hp : p ∈ E.base.locus ⊥) (hv : p ∈ V)
    (x : (Cycles.Transport.singular k).obj (B.fiber p)) (c : Fin r → K) :
    (H.pairing (∑ j,c j • z j)).value p x = ∑ j,E.base.value (c j) p * (H.pairing (z j)).value p x := by
  let s := E.base.point hp
  have hs := E.over_point A.constant s
  rw [E.base.store_point hp] at hs
  let g := specialized (mem_univ p) (E.geometry A.constant A.cancel k) (E.realize A.constant)
    (subset_univ _) s.toRingHom hs
  let y := (H.realize.equiv k hv).symm x
  have he (u : A.cochains.Cohomology k) : (H.pairing u).value p x = g u y := by
    have h := agrees H.realize (E.geometry A.constant A.cancel k) (E.realize A.constant)
      (subset_univ _) (subset_univ _) u hv y
    rw [show H.realize.equiv k hv y = x from Equiv.apply_symm_apply _ _] at h
    exact h
  rw [he,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ,Pi.smul_apply,smul_eq_mul,he]
  exact congrArg (· * g (z j) y) (E.base.point_value hp _)

end SharpPeriods.Variation


end

/-! # Covariant differentiation under the period pairing -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K] {m k l r : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)]
    {E : Layout A.cochains} {t : Fin l → K} {d : Fin l → Derivation ℂ K K}
    {X : Type} [TopologicalSpace X] {B : Cycles.Transport.Bundle E.base.Ambient X}
    {V : Set E.base.Ambient} {C : Family B V m} (H : A.Atlas E C)
    (hc : Coordinates t d) (Q : Chart E.base t) (hV : Q.region ⊆ V)
    (β : Classes B k) (hβ : Parallel B k Q.region β)
    {M : Fin l → Fin r → Fin r → K} {z : Fin r → Homotopy.Cohomology A k}

def Differentiates (d : Fin l → Derivation ℂ K K) (c : Homotopy.Cohomology A k) :=
  AnalyticOnNhd ℂ (integral H Q β c) Q.domain ∧
    ∀ x ∈ Q.domain, ∀ i, Horizontal.direction i (integral H Q β c) x =
      integral H Q β ((gauss A k).apply (d i) c) x

include hc hV hβ in
theorem system_member (h : System (gauss A k) d M z) (j : Fin r) : Differentiates H Q β d (z j) := by
  have hX := horizontal H hc Q hV β hβ h
  refine ⟨hX.1 j,fun x hx i => ?_⟩
  refine (congrFun (hX.2 i x hx) j).trans ?_
  rw [h i j]
  have ha := Q.into hx
  exact (evaluate_sum (z:=z) ((Embeddings.generators A).atlas H) (Q.point x)
    (Q.locus ha) (hV ha) (β (Q.point x)) (M i j)).symm

include hc hV hβ in
theorem finite_horizontal {c : Homotopy.Cohomology A k} (h : FiniteClass (gauss A k) d c) :
    Differentiates H Q β d c := by
  obtain ⟨r,v,N,rfl,he⟩ := h.system
  exact system_member H hc Q hV β hβ he 0

include hc hV hβ in
theorem differentiates [Module.Finite K (Homotopy.Cohomology A k)] (c : Homotopy.Cohomology A k) :
    Differentiates H Q β d c :=
  finite_horizontal H hc Q hV β hβ (finite_class (gauss A k) d c)

end SharpPeriods.Variation


end

/-! # Transport of any initial Betti class -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

open Cycles Cycles.Transport

variable {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] {B : Bundle T Y}
    {k : ℕ} {U : Set T} (P : Product B U)

def classSection (c : (singular k).obj P.model) : Classes B k :=
  fun t => if h : t ∈ U then (singular k).map (P.pairIso t h).hom c else 0

theorem classSection_at (c : (singular k).obj P.model) {s : T} (hs : s ∈ U) :
    classSection P c s = (singular k).map (P.pairIso s hs).hom c :=
  dite_eq_left hs

theorem parallel (hP : P.Joint) (c : (singular k).obj P.model) : Parallel B k U (classSection P c) := by
  intro a b γ hγ
  have ha : a ∈ U := γ.source ▸ hγ 0
  have hb : b ∈ U := γ.target ▸ hγ 1
  rw [classSection_at P c ha,classSection_at P c hb]
  exact P.transport γ hγ hP k ha hb c

theorem parallel_at (hP : P.Joint) {s : T} (hs : s ∈ U) (c : (singular k).obj (B.fiber s)) :
    ∃ β, Parallel B k U β ∧ β s = c := by
  let w := (singular k).map (P.pairIso s hs).inv c
  refine ⟨_,parallel P hP w,?_⟩
  rw [classSection_at P w hs]
  exact ((singular k).mapIso (P.pairIso s hs)).inv_hom_id_apply c

include P in
theorem arrives {V : Set T} (hv : V ⊆ U) {β : Classes B k} (hβ : Parallel B k V β)
    {s t : T} (γ : Path s t) (hγ : ∀ a, γ a ∈ V) {c : (singular k).obj (B.fiber t)}
    (h : B.Travels γ (singular k) (β s) c) : c = β t := by
  have hs : s ∈ U := γ.source ▸ hv (hγ 0)
  have ht : t ∈ U := γ.target ▸ hv (hγ 1)
  exact (P.endpoint γ (fun x => hv (hγ x)) hs ht h).trans
    (P.endpoint γ (fun x => hv (hγ x)) hs ht (hβ γ hγ)).symm

end SharpPeriods.Variation


end

/-! # Recovery from the values at a single fiber -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

open Cycles Cycles.Transport Matrix
variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K] {m k l r : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)]
    {E : Layout A.cochains} {t : Fin l → K} {d : Fin l → Derivation ℂ K K}
    {X : Type} [TopologicalSpace X] {B : Cycles.Transport.Bundle E.base.Ambient X}
    {V : Set E.base.Ambient} {C : Family B V m} (H : A.Atlas E C)
    (hc : Coordinates t d) (Q : Chart E.base t) (hV : Q.region ⊆ V)
    (β : Classes B k) (hβ : Parallel B k Q.region β)
    {M : Fin l → Fin r → Fin r → K} {z : Fin r → Homotopy.Cohomology A k}
variable {U : Set E.base.Ambient} (P : Product B U) (hP : P.Joint) (hU : Q.region ⊆ U)

def atClass (z : Fin r → Homotopy.Cohomology A k) (x : Space l)
    (c : (singular k).obj (B.fiber (Q.point x))) (j : Fin r) := (Homotopy.pairing H (z j)).value (Q.point x) c

include hc hV hP hU in
theorem initial (h : System (gauss A k) d M z) (c : (singular k).obj (B.fiber (Q.point 0))) :
    ∃ Y, Horizontal.Section Q.domain (Q.coefficients M) Y ∧ Y 0 = atClass H Q z 0 c ∧
      ∀ x ∈ Q.domain, ∀ (γ : Path (Q.point 0) (Q.point x)), (∀ a, γ a ∈ U) →
        ∀ b, B.Travels γ (singular k) c b → Y x = atClass H Q z x b := by
  obtain ⟨β,hβ,hc'⟩ := parallel_at P hP (hU (Q.into Q.origin)) c
  have hβ' : Parallel B k Q.region β := fun _ _ γ hγ => hβ γ fun t => hU (hγ t)
  refine ⟨values H Q β z,horizontal H hc Q hV β hβ' h,?_,fun x _ γ hγ b hb => ?_⟩
  · exact congrArg (atClass H Q z 0) hc'
  · rw [← hc'] at hb
    exact congrArg (atClass H Q z x) (arrives P Subset.rfl hβ γ hγ hb).symm

include hc hV hP hU in
theorem transport_matrix (e : Module.Basis (Fin r) K (Homotopy.Cohomology A k)) :
    let N := Q.coefficients (matrix (gauss A k) d e)
    ∃ S, Horizontal.Fundamental Q.domain N S ∧
      ∀ x ∈ Q.domain, ∀ γ : Path (Q.point 0) (Q.point x), (∀ a, γ a ∈ U) →
        ∀ c b, B.Travels γ (singular k) c b → atClass H Q e x b = S x *ᵥ atClass H Q e 0 c := by
  have h := basis_system (gauss A k) d e
  have hF := Q.connected hc _ (h.flat hc e.linearIndependent)
  obtain ⟨S,hS⟩ := hF.fundamental
  refine ⟨S,hS,fun x hx γ hγ c b hb => ?_⟩
  obtain ⟨Y,hY,h₀,h₁⟩ := initial H hc Q hV P hP hU h c
  rw [← h₀,← h₁ x hx γ hγ b hb,hF.represent hS hY x hx]

end SharpPeriods.Variation
