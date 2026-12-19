module

public import PeriodVariation.Reading
public import PeriodVariation.Equation
public import PeriodAlgebraicPairs.GraphBound

@[expose] public section

/-! # Restriction of an absolute combination to one fiber -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (U : Set E.base.Ambient) {ι κ : Type} [Fintype κ]
    {d : ι → Derivation ℂ K K} {F : ∀ i, Vector (d i) A} {M : ι → κ → κ → K}
    {z : κ → A.cochains.Cohomology k} (P : LiftsSystem F M z)
    (w : E.base.Ambient → κ → ℂ) (s : E.base.Ambient)

omit [∀ i, IsScalarTower ℂ K (A.ring i)] [Fintype κ] in
theorem specialize_total (y : (varied A κ).cochains.Cochain) :
    (atFiber E w s).total y = (quotient A).total ((specialize (absolute A) (w s)).total y) := by
  rw [← RelativeBase.Arrow.fixed_total,← RelativeBase.Arrow.compose_total]
  exact RelativeBase.Arrow.congr_total _ _ (fun _ => rfl) y

def mix := ∑ j,algebraMap ℂ K (w s j) • P.x j

def classes (z : κ → A.cochains.Cohomology k) := ∑ j,algebraMap ℂ K (w s j) • z j

omit [∀ i, IsScalarTower ℂ K (A.ring i)] in
theorem mix_class : A.cochains.classOf k (mix E P w s) = classes E w s z := by
  simp only [mix,classes,map_sum,map_smul,P.represents]

omit [∀ i, IsScalarTower ℂ K (A.ring i)] in
theorem mix_value : (atFiber E w s).total (integrand P) = (mix E P w s).val := by
  rw [specialize_total,integrand,weighted_value,map_sum]
  change _ = (A.cochains.cycles k).subtype (mix E P w s)
  rw [mix,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ,map_smul,P.projects]
  rfl

end SharpPeriods.Variation.Sheet


end

/-! # Pairing on the whole preimage of a coordinate slice -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

local instance (priority := high) orbitAlgebra {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : Covering m K)
    (i : Cech.Index m) : Algebra ℂ ((absolute A).ring i) := (absolute A).alg i

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (U : Set E.base.Ambient) {ι κ : Type} [Fintype κ]
    {d : ι → Derivation ℂ K K} {F : ∀ i, Vector (d i) A} {M : ι → κ → κ → K}
    {z : κ → A.cochains.Cohomology k} (P : LiftsSystem F M z)
    (w : E.base.Ambient → κ → ℂ) (s : E.base.Ambient)

variable (hw : Smooth E U w) (i : ι) (c : K)

def Evolves (d : Derivation ℂ K K) (t : K) (N : κ → κ → K) :=
  ∀ n j (f : Intrinsic.Test (range ((coords E U).place 0 j)) (n+1)),
    evolution j ((realization E U w hw).sample (mem_univ (0:E.base.Ambient)) f (Cycles.frame (n+1))) d t N

variable (he : Evolves E U w hw (d i) c (M i))

include he in
theorem closed_form {W : Realization.Representatives (varied A κ).cochains}
    (hW : (varied A κ).cochains.Represents (integrand P) W) :
    Diagram.Charted.Forms.Cocycle 0 ((realization E U w hw).forms W) k := by
  let L := realization E U w hw
  refine ⟨L.smooth (mem_univ _) W,fun n j _ g x hg ha => ?_⟩
  rw [L.differential (mem_univ _) g x hg ha hW,← Hartshorne.Algebras.D_eq]
  cases n with
  | zero => exact zero_closed P j _ _
  | succ n => exact closed P i c j _ _ (he n j _)

variable [Nontrivial K] (hU : Described (· ∈ U))

include P he hU in
theorem orbit :
    ∃ v : ((bundle E U).fiber 0).H k → ℂ, ∀ t (ht : t ∈ U),
      readClass (E.geometry A.constant A.cancel k) (E.realize A.constant) (subset_univ _) (classes E w t z) t =
        v ∘ (enter E U ht).classes k := by
  let T := geometry E U hU A.constant A.cancel k
  let Q := E.geometry A.constant A.cancel k
  let R := E.realize A.constant
  obtain ⟨W,hW⟩ := (varied A κ).cochains.representatives (integrand P)
  have hF := closed_form E U P w hw i c he hW
  obtain ⟨v,hv,_⟩ := T.pairing 0 (mem_univ _) _ hF.realizes
  refine ⟨v,fun t ht => ?_⟩
  obtain ⟨Y,hY⟩ := A.cochains.representatives (mix E P w t).val
  have h₁ := Hartshorne.evaluates Q R (subset_univ _) _ (mem_univ t) (mix E P w t) (mix_class E P w t) Y hY
  have h₂ := R.cocycle (mem_univ t) hY (A.cochains.isClosed (mix E P w t).property)
  rw [← mix_value E P w t] at hY
  exact (Q.pairing t (mem_univ _) _ h₂.realizes).unique h₁
    ((compatible E U w hw t ht).reads (mem_univ _) (mem_univ t) hW hY hv)

end SharpPeriods.Variation.Sheet


end

/-! # The ordinary relative period of a weighted class -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (U : Set E.base.Ambient) {ι κ : Type} [Fintype κ]
    {d : ι → Derivation ℂ K K} {F : ∀ i, Vector (d i) A} {M : ι → κ → κ → K}
    {z : κ → A.cochains.Cohomology k} (P : LiftsSystem F M z)
    (w : E.base.Ambient → κ → ℂ) (s : E.base.Ambient)

variable [Nontrivial K] {X : Type} [TopologicalSpace X]
    {B : Cycles.Transport.Bundle E.base.Ambient X} {V : Set E.base.Ambient} {C : Family B V m}
    (H : A.Atlas E C)

theorem read_sum (hs : s ∈ E.base.locus ⊥) (hV : s ∈ V) (x : (E.bundle.fiber s).H k) :
    readClass (E.geometry A.constant A.cancel k) (E.realize A.constant) (subset_univ _) (classes E w s z) s x =
      ∑ j,w s j * (H.pairing (z j)).value s (H.realize.equiv k hV x) := by
  let p := E.base.point hs
  have hp := E.over_point A.constant p
  rw [E.base.store_point hs] at hp
  let g := specialized (mem_univ s) (E.geometry A.constant A.cancel k) (E.realize A.constant)
    (subset_univ _) p.toRingHom hp
  change g (classes E w s z) x = _
  rw [classes,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ,Pi.smul_apply,smul_eq_mul]
  change p (algebraMap ℂ K (w s j)) * _ = _
  rw [p.commutes]
  exact congrArg _ (agrees H.realize (E.geometry A.constant A.cancel k) (E.realize A.constant)
    (subset_univ _) (subset_univ _) (z j) hV x).symm

variable (hw : Smooth E U w) (i : ι) (c : K) (he : Evolves E U w hw (d i) c (M i))
    (hU : Described (· ∈ U)) (hl : U ⊆ E.base.locus ⊥) (hV : U ⊆ V)

include P he hU hl hV in
theorem invariant {a b : E.base.Ambient} {γ : Path a b} (hγ : ∀ l, γ l ∈ U)
    {x : (Cycles.Transport.singular k).obj (B.fiber a)} {y : (Cycles.Transport.singular k).obj (B.fiber b)}
    (h : B.Travels γ (Cycles.Transport.singular k) x y) :
    ∑ j,w a j * (H.pairing (z j)).value a x = ∑ j,w b j * (H.pairing (z j)).value b y := by
  have ha : a ∈ U := γ.source ▸ hγ 0
  have hb : b ∈ U := γ.target ▸ hγ 1
  obtain ⟨v,hv⟩ := orbit E U P w hw i c he hU
  let α := (H.realize.equiv k (hV ha)).symm x
  let β := (H.realize.equiv k (hV hb)).symm y
  have hr := (H.realize.travels_symm k γ (fun q => hV (hγ q)) (hV ha) (hV hb) x y).2 h
  have hers := congrArg v (travels E U ha hb hγ hr)
  have h₁ := read_sum (z:=z) E w a H (hl ha) (hV ha) α
  have h₂ := read_sum (z:=z) E w b H (hl hb) (hV hb) β
  simp only [α,Equiv.apply_symm_apply,hv a ha] at h₁
  simp only [β,Equiv.apply_symm_apply,hv b hb] at h₂
  exact h₁.symm.trans (hers.trans h₂)

end SharpPeriods.Variation.Sheet
