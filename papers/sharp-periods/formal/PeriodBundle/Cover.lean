module

public import PeriodBundle.Gauge
public import PeriodBundle.Projective

@[expose] public section

/-!
# Étale coordinates at projective points
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Logarithmic charts and algebraic readouts
-/

section Patch

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal

variable {j v : ℕ}

/-- One pair of local frames. The first system is defined on the
open part and the second extends logarithmically across the divisor.
The projection and readout refer to the original frame. -/
structure Sheet (j v : ℕ) where
  n : ℕ
  a : ℕ
  r : ℕ
  l : ℕ
  chart : Affine n a
  map : Fin j → Fraction (n+a)
  output : Fin v → Fin r → Fraction (n+a)
  map_regular : ∀ x ∈ chart.good, ∀ i, (map i).regular x
  output_regular : ∀ x ∈ chart.good, ∀ i t, (output i t).regular x
  connection : Connection chart r
  frame : Extension connection l
  circles : connection.Circles

namespace Sheet

variable (P : Sheet j v)

def base := point P.map

def result (x : Space (P.n+P.a)) (u : Horizontal.Vector P.r) := values P.output x *ᵥ u

def readout (x : Space (P.n+P.a)) (u : Horizontal.Vector P.l) :=
  P.result x (values P.frame.recover x *ᵥ u)

theorem agrees {x : Space (P.n+P.a)} (hx : x ∈ P.chart.good) (u : Horizontal.Vector P.r) :
    P.readout x (values P.frame.rows x *ᵥ u) = P.result x u := by
  rw [readout,mulVec_mulVec,P.frame.inverse x hx,one_mulVec]

/-- A square logarithmic bundle with rational exponents gives a
sheet directly. The recovery matrix is constructed by Cramer's rule. -/
def ofFrame {n a r : ℕ} {A : Affine n a} {B : Connection A r} (F : Frame B)
    (π : Fin j → Fraction (n+a)) (q : Fin v → Fin r → Fraction (n+a))
    (hπ : ∀ x ∈ A.good, ∀ i, (π i).regular x) (hq : ∀ x ∈ A.good, ∀ i t, (q i t).regular x)
    (h : ∀ x ∈ A.part, ∀ i, A.u x i = 0 → RationalSpectrum (values (F.left i) x)) : Sheet j v :=
  ⟨n,a,r,r,A,π,q,hπ,hq,B,F.extension,(F.quasi h).circles⟩

end Sheet

structure Patch (j v : ℕ) where
  P : Sheet j v
  D : P.chart.Disc

namespace Patch

variable (T : Patch j v)

abbrev system := T.P.connection.system T.D

abbrev presentation := T.P.frame.presentation T.D

theorem coefficients :
    ∃ m d b, ∃ H : ComplexSystem T.P.n m T.D.s d b 16, Nonempty (LeftCoefficients H T.presentation.left) :=
  T.P.frame.coefficients T.D

theorem circles (i : Fin T.D.s) : CircleSpectrum (T.system.monodromy i) := T.P.circles T.D i

def covers (y : Space j) := ∃ z ∈ regularDisc T.P.n T.D.s 1, T.P.base (T.D.lift z) = y

theorem inner {x : Space (T.P.n+T.P.a)} (hx : x ∈ T.P.chart.good) (hi : x ∈ T.D.inner) :
    T.covers (T.P.base x) := by
  obtain ⟨z,hz,he⟩ := T.D.represents hx hi
  exact ⟨z,hz,congrArg T.P.base he⟩

theorem recover {z : Space T.P.n} (hz : z ∈ regularDisc T.P.n T.D.s 1) (u : Horizontal.Vector T.P.r) :
    T.P.readout (T.D.lift z) (T.presentation.rows z *ᵥ u) = T.P.result (T.D.lift z) u :=
  T.P.agrees (T.D.into_good (Affine.Model.to_large T.D (by norm_num) hz)) u

end Patch

end Patch

/-!
## Finite polydisc coverings from a compactification
-/

section Cover

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal
open scoped Classical

variable {j v m : ℕ} {X : Type*} [TopologicalSpace X]
  {B : Set (Space j)} (ι : B → X) (P : Sheet j v) (x : X)

/-- Local coordinates near a point of a compactification. On
ordinary points they lie off the coordinate divisor and invert
the rational map of the sheet. -/
def LiftsAt := ∃ u : X → Space (P.n+P.a), ContinuousAt u x ∧ u x ∈ P.chart.part ∧
  ∀ᶠ w in 𝓝 x, ∀ y : B, ι y = w → u w ∈ P.chart.good ∧ P.base (u w) = y.val

theorem disc_at (h : LiftsAt ι P x) :
    ∃ D : P.chart.Disc, ∀ᶠ w in 𝓝 x, ∀ y : B, ι y = w → (Patch.mk P D).covers y.val := by
  obtain ⟨u,hc,hx,hl⟩ := h
  obtain ⟨D,hd⟩ := P.chart.disc_exists hx
  have hi : u x ∈ D.inner := hd ▸ D.center_inner
  refine ⟨D,?_⟩
  filter_upwards [hl,hc (D.inner_open.mem_nhds hi)] with z hz hu
  intro y hy
  obtain ⟨hm,he⟩ := hz y hy
  rw [← he]
  exact (Patch.mk P D).inner hm hu

/-- A finite covering of all ordinary points. The predicate may
record the source of the local frames and the rule for pulling
back or continuing sections. -/
def Covered (B : Set (Space j)) (Q : Sheet j v → Prop) :=
  ∃ s : Finset (Patch j v), (∀ T ∈ s, Q T.P) ∧ ∀ y ∈ B, ∃ T ∈ s, T.covers y

theorem compact_cover {K : Set X} (hc : IsCompact K) (hm : ∀ y, ι y ∈ K)
    {Q : Sheet j v → Prop} (hl : ∀ x ∈ K, ∃ P, Q P ∧ LiftsAt ι P x) : Covered B Q := by
  let U (T : {T : Patch j v // Q T.P}) := interior {w | ∀ y : B, ι y = w → T.val.covers y.val}
  have hu : K ⊆ ⋃ T, U T := by
    intro x hx
    obtain ⟨P,hP,h⟩ := hl x hx
    obtain ⟨D,hd⟩ := disc_at ι P x h
    exact mem_iUnion.mpr ⟨⟨⟨P,D⟩,hP⟩,mem_interior_iff_mem_nhds.mpr hd⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_interior) hu
  refine ⟨s.image Subtype.val,?_,fun y hy => ?_⟩
  · rintro _ h
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp h
    exact T.property
  obtain ⟨T,hT,hp⟩ := mem_iUnion₂.mp (hs (hm ⟨y,hy⟩))
  exact ⟨T.val,Finset.mem_image.mpr ⟨T,hT,rfl⟩,interior_subset hp ⟨y,hy⟩ rfl⟩

/-- A pointwise SNC compactification with logarithmic frames.
The atlas, radii, holomorphic bounds and semialgebraic disc
incidences do not occur in the input. -/
structure Compactification (B : Set (Space j)) (Q : Sheet j v → Prop) where
  m : ℕ
  model : Projective m
  includeAt : B → Cyclic.Ambient m
  inside : ∀ y, includeAt y ∈ model.space
  localFrame : ∀ x ∈ model.space, ∃ P, Q P ∧ LiftsAt includeAt P x

theorem Compactification.cover {Q : Sheet j v → Prop} (Y : Compactification B Q) : Covered B Q :=
  compact_cover Y.includeAt Y.model.compact Y.inside Y.localFrame

end Cover

/-!
## Étale coordinates at projective points
-/

section GCover

open Boxes SharpLN.LN AlgebraicChart Horizontal MvPolynomial
open scoped Classical

variable {j m v : ℕ} {B : Set (Space j)} (ι : B → Cyclic.Ambient m) (P : Sheet j v) (x : Cyclic.Ambient m)

/-- An affine presentation around a point in a projective coordinate
patch. Coordinates of the implicit affine chart are rational in the
normalized homogeneous coordinates. A principal open specifies
where the base projection and the SNC divisor equations hold. -/
structure EtaleAt where
  pivot : Fin (m+2)
  valid : Cyclic.col pivot x pivot ≠ 0
  param : Fin (P.n+P.a) → Fraction (m+2)
  window : CPoly (m+2)
  regular : ∀ i, (param i).regular (Cyclic.normal pivot x)
  interior : eval (Cyclic.normal pivot x) window ≠ 0
  member : point param (Cyclic.normal pivot x) ∈ P.chart.part
  ordinary : ∀ y : B, Cyclic.col pivot (ι y) pivot ≠ 0 →
    eval (Cyclic.normal pivot (ι y)) window ≠ 0 →
    point param (Cyclic.normal pivot (ι y)) ∈ P.chart.domain →
    point param (Cyclic.normal pivot (ι y)) ∈ P.chart.good ∧ P.base (point param (Cyclic.normal pivot (ι y))) = y.val

theorem EtaleAt.lifts {ι : B → Cyclic.Ambient m} {P : Sheet j v} {x : Cyclic.Ambient m}
    (T : EtaleAt ι P x) : LiftsAt ι P x := by
  let f := Cyclic.normal T.pivot
  have hf : ContinuousAt f x := (Cyclic.smooth_normal T.valid).continuousAt
  have hu : ContinuousAt (point T.param ∘ f) x :=
    (continuousAt_pi.mpr fun i => ((T.param i).analytic (T.regular i)).continuousAt).comp hf
  have h₁ := (((continuous_apply T.pivot).comp (Cyclic.col T.pivot).continuous).continuousAt).eventually_ne T.valid
  have h₂ := ((continuous_eval T.window).continuousAt.comp hf).eventually_ne T.interior
  refine ⟨point T.param ∘ f,hu,T.member,?_⟩
  filter_upwards [h₁,h₂,hu (P.chart.isOpen.mem_nhds T.member.1)] with w h₁ h₂ h₃
  rintro y rfl
  exact T.ordinary y h₁ h₂ h₃

def Compactification.of_etale {Q : Sheet j v → Prop} (Y : Projective m) (hi : ∀ y, ι y ∈ Y.space)
    (hl : ∀ x ∈ Y.space, ∃ P, Q P ∧ Nonempty (EtaleAt ι P x)) : Compactification B Q :=
  ⟨m,Y,ι,hi,fun x hx => let ⟨P,h,T⟩ := hl x hx; ⟨P,h,T.some.lifts⟩⟩

theorem etale_cover {Q : Sheet j v → Prop} (Y : Projective m) (hi : ∀ y, ι y ∈ Y.space)
    (hl : ∀ x ∈ Y.space, ∃ P, Q P ∧ Nonempty (EtaleAt ι P x)) : Covered B Q :=
  (Compactification.of_etale ι Y hi hl).cover

end GCover

end
end SharpPeriods.Bundle
