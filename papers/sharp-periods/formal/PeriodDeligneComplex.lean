module

public import PeriodDeligneComplex.Passage
public import PeriodDeligneComplex.Theorem

@[expose] public section

/-! # The induced comparison on the cohomology of the full complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

namespace Levels
variable {T : Levels P} {S : Levels Q} {l : ℕ}
    (e : Passage T S) (h : (T.W l).v=⊤) (g : (S.W l).v=⊤) (k : ℕ)

def Passage.total : P.H k ≃ₗ[ℂ] Q.H k :=
  (Face.iso k h).symm.trans ((e.step l k).trans (Face.iso k g))

theorem Passage.apply (x) : e.total h g k (Face.iso k h x) = Face.iso k g (e.step l k x) := by
  unfold total
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply]

theorem Passage.real (R : S.Reality) :
    (conjugation (e.pull R) h k).Real (conjugation R g k) (e.total h g k).toLinearMap := by
  intro x
  obtain ⟨u,rfl⟩ := (Face.iso k h).surjective x
  have ha := ((e.pull R).stage l k).real_transfer (Face.iso k h) u
  have hb := (R.stage l k).real_transfer (Face.iso k g) (e.step l k u)
  change e.total h g k ((conjugation (e.pull R) h k).bar (Face.iso k h u)) =
    (conjugation R g k).bar (e.total h g k (Face.iso k h u))
  change Face.iso k h _ = (conjugation (e.pull R) h k).bar (Face.iso k h u) at ha
  change Face.iso k g _ = (conjugation R g k).bar (Face.iso k g (e.step l k u)) at hb
  rw [← ha,e.apply,e.apply,← hb]
  exact congrArg (Face.iso k g) (e.real_step R l k u)

theorem Passage.total_weight (j : ℕ) (hj : j≤l) :
    (T.onWeight k j).map (e.total h g k).toLinearMap = S.onWeight k j := by
  have eq : (e.total h g k).toLinearMap.comp ((T.W l).arrow k) =
      ((S.W l).arrow k).comp (e.step l k).toLinearMap := LinearMap.ext (e.apply h g k)
  unfold onWeight
  rw [← Face.image k h,← Submodule.map_comp,eq,Submodule.map_comp]
  exact congrArg (Submodule.map ((S.W l).arrow k)) (e.weight l k j hj) |>.trans (Face.image k g _)

theorem Filtered.Quasi.eqn (p : Map C D) (v : Filtered T S p.f) (r : v.Quasi) :
    (r.passage.total h g k).toLinearMap = (show P.Preserves Q p from v.degree).map k := by
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := (Face.iso k h).surjective x
  change r.passage.total h g k (Face.iso k h u) = _
  rw [Passage.apply]
  obtain ⟨u,rfl⟩ := (T.stage l).onto k u
  exact ((show P.Preserves Q p from v.degree).comm k (C.cls ((T.W l).z k u))).symm

theorem Passage.mixed {R : S.Reality} {F : Filtration P} {b : ℤ}
    (hyp : Hypotheses (e.pull R) F b l)
    (G : ℤ → Submodule ℂ (Q.H k)) (d : Antitone G)
    (m : ∀ p,(F.on k p).map (e.total h g k).toLinearMap=G p) :
    ((conjugation R g k).flags G d).Mixed (S.onWeight k) (k+b) l :=
  (hyp.mixed h k).move (identifies (e.real h g k R) m) (e.total_weight h g k)

end Levels

end SharpPeriods.DeligneComplex


end

/-! ## The mixed Hodge complex theorem -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

structure Claims : Prop where
  stages : ∀ {C : System} {P : Grade C} {T : Levels P} {R : T.Reality} {F : Filtration P}
    {b : ℤ} {l : ℕ}, Levels.Hypotheses R F b l → ∀ i ≤ l,Levels.Result R F b i
  mixed : ∀ {C : System} {P : Grade C} {T : Levels P} {R : T.Reality} {F : Filtration P}
    {b : ℤ} {l : ℕ}, Levels.Hypotheses R F b l → ∀ (h : (T.W l).v=⊤) (k : ℕ),
      (Levels.flags R F h k).Mixed (T.onWeight k) (k+b) l
  degeneration : ∀ {C : System} {P : Grade C} {T : Levels P} {R : T.Reality} {F : Filtration P}
    {b : ℤ} {l : ℕ}, Levels.Hypotheses R F b l → (T.W l).v=⊤ → F.Strict
  weight : ∀ {C : System} {P : Grade C} {T : Levels P} {R : T.Reality} {F : Filtration P}
    {b : ℤ} {l : ℕ}, Levels.Hypotheses R F b l → ∀ {j : ℕ}, j < l → ∀ (k p : ℤ) {x : C.E},
      x∈(T.W l).v → proj P k x=x → C.d x∈(T.W j).v → C.d x∈F.sub p →
      ∃ y∈(T.W (j+1)).v,y∈F.sub p ∧ proj P k y=y ∧ C.d y=C.d x
  compare : ∀ {C D : System} {P : Grade C} {Q : Grade D} {T : Levels P} {S : Levels Q}
    {l : ℕ} (e : Levels.Passage T S) (h : (T.W l).v=⊤) (g : (S.W l).v=⊤)
    (k : ℕ) {R : S.Reality} {F : Filtration P} {b : ℤ},
    Levels.Hypotheses (e.pull R) F b l →
    ∀ (G : ℤ → Submodule ℂ (Q.H k)) (d : Antitone G),
      (∀ p,(F.on k p).map (e.total h g k).toLinearMap=G p) →
      ((Levels.conjugation R g k).flags G d).Mixed (S.onWeight k) (k+b) l
  zigzag : ∀ {C D : System} {P : Grade C} {Q : Grade D} {T : Levels P} {S : Levels Q}
    {f : C.E →ₗ[ℂ] D.E} {h : Levels.Filtered T S f}, h.Quasi → Nonempty (Levels.Passage T S)

theorem verified : Claims where
  stages := Levels.Hypotheses.result
  mixed := Levels.Hypotheses.mixed
  degeneration := Levels.Hypotheses.strict_total
  weight := Levels.Hypotheses.both
  compare := Levels.Passage.mixed
  zigzag := fun g => ⟨g.passage⟩

end SharpPeriods.DeligneComplex
