module

public import PeriodAffineSphere.Language
public import PeriodAffineSphere.Smooth
public import PeriodAffineSphere.Models
public import PeriodSphere.Holomorphic

@[expose] public section

/-!
# Simultaneous sharp estimates for intrinsic periods on scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

/-! ## Simultaneous sharp estimates for all intrinsic generators -/

section Bounds

open Set DeRham
open scoped Classical

open SharpLN SharpLN.LN SharpLN.Filtration Cycles Converse Boxes Counts
variable {J K G : ℕ → ℕ} {B L : Assignment}

attribute [local irreducible] upper periodFormat

def Bounds (B : Assignment) (G K : ℕ → ℕ) :=
  ∀ b a m N r (Z : Cycles.Branch b a m N r), Schemes.Admits Z →
    let F := max (K N) (b+a+r)
    Z.Price (K N) ∧ B (b+m) Z.graph F Z.degree ∧
      ∀ (p : RPoly (b+m)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros Z.domain Z.value p) ≤ (↑((Z.degree+d+2)^G F) : ℕ∞)

theorem bounded (hk : ∀ n, upper 582 n ≤ K n) : Templates.Bounded (Schemes.Generated K) :=
  Templates.bounded_periods (fun _ _ _ n _ _ h => Elementary.price_enlarge h.given.price (hk n))

theorem estimates (h : Common.Sharp L B G) (hL : Integrals L) (hk : ∀ n, upper 582 n ≤ K n) : Bounds B G K := by
  intro b a m N r Z hz
  have he := h.keep (bounded hk) (Schemes.included K hL) _ _ _ _ (.graph Z hz)
  exact ⟨Elementary.price_enlarge hz.given.price (hk N),he,fun p _ hp => polynomial_zero_bound h.structureTheorem he p hp⟩

/-- The same filtration and the same component exponent
work for the intrinsic scheme generators and all of the
estimates of the realized period theorem. -/
def FullConclusion (L : Assignment) : Prop :=
  ∃ B G, Common.Sharp L B G ∧ Realized.Results B G periodFormat ∧ Realized.Results B G (upper 630) ∧
    (∀ K, Primrec K → (∀ n, upper 630 n ≤ K n) → Realized.Results B G K) ∧
    Bounds B G periodFormat ∧ Bounds B G (upper 582) ∧
    ∀ K, (∀ n, upper 582 n ≤ K n) → Bounds B G K

theorem full (h : Common.Scope L) : FullConclusion L := by
  obtain ⟨B,G,hs,hu,hv,hw⟩ := Realized.conclusion h
  refine ⟨B,G,hs,hu,hv,hw,estimates hs h.2.integrals (fun n => ?_),estimates hs h.2.integrals (fun _ => le_rfl),
    fun _ hk => estimates hs h.2.integrals hk⟩
  exact Counts.budget (by omega : 582 ≤ 2^20+n)

theorem scheme_filtration (J : ℕ → ℕ) : FullConclusion (Schemes.Generated J) := full (scope J)

end Bounds

/-! ## Unquantified formats and equivalent language assignments -/

section Consequences

open Set DeRham
open scoped Classical

open SharpLN SharpLN.LN SharpLN.Filtration Converse Boxes Counts
variable {K G : ℕ → ℕ} {B L : Assignment}

theorem Bounds.unquantified {a b m N : ℕ} (h : Bounds B G K) (hk : N ≤ K N)
    (Z : Cycles.Branch b a m N 0) (hZ : Schemes.Admits Z) :
    Psi (b+m) Z.graph (K N) ((K N+3)*(Z.degree+K N+2)^(1000^(b+a+2))) ∧
      B (b+m) Z.graph (K N) Z.degree ∧
      ∀ (p : RPoly (b+m)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros Z.domain Z.value p) ≤ (↑((Z.degree+d+2)^G (K N)) : ℕ∞) := by
  have hd := Z.dimension
  have hx := h _ _ _ _ _ _ hZ
  rw [max_eq_left (by omega : b+a+0 ≤ K N)] at hx
  exact hx

theorem FullConclusion.realized (h : FullConclusion L) : Realized.Conclusion L :=
  let ⟨B,G,hs,hu,hv,hw,_⟩ := h
  ⟨B,G,hs,hu,hv,hw⟩

theorem scope_iff (J : ℕ → ℕ) : Common.Scope L ↔ Included (Schemes.Generated J) L ∧ Included L Leaves := by
  rw [Realized.scope_iff J,Realized.Projective,Cyclic.complex_language,period_language]

theorem between {J : ℕ → ℕ} (h : Included (Schemes.Generated J) L) (g : Included L Leaves) :
    FullConclusion L :=
  full ((scope_iff J).mpr ⟨h,g⟩)

theorem projective (J : ℕ → ℕ) : FullConclusion (Realized.Projective J) := full (Realized.scope_projective J)

theorem integrals_filtration (J : ℕ → ℕ) : FullConclusion (Templates.Integrals J) := full (Common.scope_integrals J)

end Consequences

/-! ## The converse and sharp filtration for algebraic periods on scheme pairs -/

section Results

open Set DeRham
open scoped Classical

open SharpLN SharpLN.LN SharpLN.Filtration Converse Boxes
open scoped Schemes

structure RealizationClaims : Prop where
  smooth : ∀ {a n q : ℕ} (P : Sphere.System a n q), AlgebraicGeometry.Smooth (proj P).left
  absolute : ∀ {a n q : ℕ} (P : Sphere.System a n q) (s : Sphere.Space a), (family P).boundary s = ∅
  closed : ∀ {a n q : ℕ} (P : Sphere.System a n q), 0 < n → d (K a) P.CoverRing n (omega P) = 0
  models : ∀ {a n q : ℕ} (P : Sphere.System a n q),
    ∃ N, Triangulating.Models (Single.embedded (frame P)) (family P) P.branch N
  reads : ∀ {a n q : ℕ} (P : Sphere.System a n q) (hn : 0 < n) (s : P.branch),
    ((regions P).pairing (proj P) (data P) (intrinsic P hn)).value s.val (cycle P s) = P.period (Sphere.read s.val)
  betti : ∀ {a n q : ℕ} (P : Sphere.System a n q) (s : P.branch) (hn : 0 < n),
    (regions P).period (proj P) (data P) (intrinsic P hn) (basePoint s.val) (AlgSphere.betti P s) = P.period (Sphere.read s.val)
  analytic : ∀ {a n q : ℕ} (P : Sphere.System a n q) (s : Sphere.CSpace a), s ∈ P.region → DifferentiableAt ℂ P.period s
  member : ∀ {a n q : ℕ} (P : Sphere.System a n q) (hn : 0 < n),
    Schemes.Admits (presentation P hn).branch ∧ (presentation P hn).branch.graph = P.graph

theorem realization_verified : RealizationClaims :=
  ⟨@smooth_family,@absolute,@closed,@subdivision,@intrinsic_eq,@betti_period,fun P _ h => P.period_holomorphic h,
    fun P hn => ⟨admitted P hn,graph_eq P hn⟩⟩

structure Conclusions : Prop where
  sphere : RealizationClaims
  converse : ∀ J L, Included (Schemes.Generated J) L ↔ Integrals L
  projective : ∀ J H n (X : Set (RealSpace n)), Def (Schemes.Generated J) X ↔ Def (Realized.Projective H) X
  scope : ∀ J L, Common.Scope L ↔ Included (Schemes.Generated J) L ∧ Included L Leaves
  sharp : ∀ J, FullConclusion (Schemes.Generated J)
  realized : ∀ J, Realized.Conclusion (Schemes.Generated J)

theorem verified : Conclusions :=
  ⟨realization_verified,period_language,same_projective,fun J _ => scope_iff J,scheme_filtration,conclusion⟩

end Results

end SharpPeriods.AlgSphere
