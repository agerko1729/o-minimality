module

public import PeriodRelativeBettiMonodromy.Theorem

@[expose] public section

/-!
# Transport of a local monodromy certificate across a free homotopy and a change of radius
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods Monodromy
open scoped Topology Schemes

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) {c e : ℝ} (h : e ≤ c)
  (f : C(punctured c,Schemes.Point S))

def widen : C(punctured e,punctured c) where
  toFun x := ⟨x.val,x.property.1,x.property.2.trans_le (Real.exp_le_exp.mpr h)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def widenLog : C(left e,left c) where
  toFun x := ⟨x.val,x.property.trans_le h⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def Generator : Prop := ∃ (x : Schemes.Point S) (γ : Path x x) (u : left c),
    Lifted (f.comp (parameter c)) u (Monodromy.translate c u) γ ∧ Bound P γ

theorem larger (g : Generator P (f.comp (widen h))) : Generator P f := by
  obtain ⟨x,γ,u,⟨a,ha⟩,hg⟩ := g
  exact ⟨x,γ,widenLog h u,⟨a.map (widenLog h).continuous,ha⟩,hg⟩

theorem propagate (g : Generator P f) {a : punctured c} (γ : Path a a) :
    Conclusion P (γ.map f.continuous) := by
  obtain ⟨x,δ,u,hu,hδ⟩ := g
  obtain ⟨v,w,hw⟩ := lift c γ
  have he := jump c (hw.source.symm.trans hw.target)
  obtain ⟨b,hb⟩ := hw
  exact (winding P (f.comp (parameter c)) (Monodromy.translate c) (fun z => congrArg f (periodic c z))
    hu hδ ⟨b,fun i => congrArg f (hb i)⟩ he).conclusion

theorem invariant {g : C(punctured c,Schemes.Point S)}
    (w : C(unitInterval × punctured c,Schemes.Point S))
    (h₀ : ∀ z, w (0,z) = f z) (h₁ : ∀ z, w (1,z) = g z)
    (hg : Generator P g) : Generator P f := by
  let _ : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let q : C(unitInterval × left c,Schemes.Point S) :=
    w.comp ⟨fun x => (x.1,parameter c x.2), continuous_fst.prodMk ((parameter c).continuous.comp continuous_snd)⟩
  let d : C(unitInterval × left c,unitInterval × left c) :=
    ⟨fun x => (x.1,Monodromy.translate c x.2),continuous_fst.prodMk ((Monodromy.translate c).continuous.comp continuous_snd)⟩
  have hd (x) : q (d x) = q x := congrArg (fun a => w (x.1,a)) (periodic c x.2)
  obtain ⟨y,γ,u,⟨a,ha⟩,hb⟩ := hg
  let z := f (parameter c u)
  obtain ⟨δ,hw⟩ : ∃ δ : Path z z, Lifted (f.comp (parameter c)) u (Monodromy.translate c u) δ :=
    connector _ rfl (congrArg f (periodic c u)).symm
  refine ⟨z,δ,u,hw,?_⟩
  have hA : Lifted q (1,u) (d (1,u)) γ :=
    ⟨a.map (continuous_const.prodMk continuous_id),fun t => (ha t).trans (h₁ _).symm⟩
  obtain ⟨b,hb'⟩ := hw
  have hB : Lifted q (0,u) (d (0,u)) δ :=
    ⟨b.map (continuous_const.prodMk continuous_id),fun t => (hb' t).trans (h₀ _).symm⟩
  exact winding P q d hd hA hb hB ⟨1,.inl rfl⟩

end SharpPeriods.RelativeBetti.DiscMonodromy
