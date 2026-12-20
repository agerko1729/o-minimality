module

public import PeriodPurePeriods
public import PeriodDeligneCech

@[expose] public section

/-! # Real cocycle representatives and imaginary-period primitives. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PureReality
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
variable {G : Diagram.Shape} (S : Rings ℂ G) (E : S.Presentation)

section site
variable {D : Diagram.System G} (F : Site D) (d : D.Cancel) (r : Real G) (k : ℕ)

theorem real_representative (x : (F.split d).grade.H k) (hx : (starSite F d r k).bar x=x) :
    ∃w : (F.total d).Z,(F.total d).cls w=x.val ∧ ∀i n σ,(w.val i n σ).im=0 := by
  let C := F.total d
  let P := (F.split d).grade
  let J := DeligneDiagram.conjugation (coefficients F d)
  let a := (conjugates F d r).total
  obtain ⟨v,hv⟩ := C.onto x.val
  have h : P.at' k (C.cls v)=x := by rw [hv,P.fixes]
  let z := P.z k v
  let b := P.z k (conjugate J a v)
  have hz : C.cls z=x.val := congrArg Subtype.val h
  have hb : C.cls b=x.val := by
    have e := real_cycle J a (exhaustive (F.split d)) k v
    change (starSite F d r k).bar (P.at' k (C.cls v)) = P.at' k (C.cls (conjugate J a v)) at e
    rw [h,hx] at e
    exact congrArg Subtype.val e.symm
  have e : b.val=J.bar z.val := a.degree k v.val
  refine ⟨(2:ℂ)⁻¹ • (z+b),?_,fun i n σ => ?_⟩
  · change C.cls _=_
    rw [map_smul,map_add,hz,hb,←two_smul ℂ,smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul]
  · change ((2:ℂ)⁻¹ * (z.val i n σ + b.val i n σ)).im=0
    rw [e]
    change ((2:ℂ)⁻¹ * (z.val i n σ + star (z.val i n σ))).im=0
    simp

end site

abbrev complex := (S.tame E).total S.square

theorem primitive (r : Real G) (k : ℕ) (x : S.abs.H k)
    (z : S.absolute.Z) (hz : S.absolute.cls z=x.val)
    (hx : (starSite (AlgebraicBundleDiagram.full S.space) S.square r k).bar (S.graded E k x)=S.graded E k x) :
    ∃v : (complex S E).E,∀i n σ,(AlgebraicBundleCompare.read (E i) univ n (z.val i n) σ).im =
      ((complex S E).d v i n σ).im := by
  obtain ⟨w,hw,p⟩ := real_representative _ _ r k _ hx
  let f := (S.integrate E).total
  let g := (S.restrict E).total
  change S.singular.cls w = S.comparison E x.val at hw
  have h : (complex S E).cls (f.z z-g.z w)=0 := by
    rw [map_sub,← f.cls,← g.cls,hz,hw,S.determines,sub_self]
  obtain ⟨v,hv⟩ := ((complex S E).exact _).mp h
  refine ⟨v,fun i n σ => ?_⟩
  rw [hv]
  change _ = (AlgebraicBundleCompare.read (E i) univ n (z.val i n) σ-w.val i n ⟨σ.val,_⟩).im
  rw [Complex.sub_im,p,sub_zero]

end SharpPeriods.PureReality
