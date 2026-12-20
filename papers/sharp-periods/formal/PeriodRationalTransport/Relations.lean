module

public import PeriodRationalTransport.Charts

@[expose] public section

/-!
# Rationality transfers to regular realizations of local-system subquotients
-/

namespace SharpPeriods.RationalTransport

open Set Function Filter AlgebraicBundle AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## The action of a punctured-disc loop in the Betti representation
-/

section tLoop

open scoped Classical Topology Schemes AlgebraicGeometry
variable {X : Schemes.Space} {M N : X.left.Modules}

open Matrix SharpLN.LN
variable {F : Connection M} {G : Connection N} {r k : ℕ} {A : Exponential.Mat r} {B : Exponential.Mat k}

def loop (D : DiscTransport F A) : Path (D.p (arc 0)) (D.p (arc 0)) where
  toFun t := D.p (arc t.val)
  continuous_toFun := (continuous_arc D).comp continuous_subtype_val
  source' := rfl
  target' := by
    change D.p (arc 1) = _
    rw [arc_shift,D.periodic _ (arc_pos _)]

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

theorem parallel_deck (D : DiscTransport F A) (v : Space r) :
    parallel F (.mk (loop D)) (D.b (arc 0) v) = D.b (arc 0) (A *ᵥ v) := by
  let w := fun t : unitInterval => D.b (arc t.val) v
  have hw : Along F (loop D) w := by
    intro t
    obtain ⟨O,ho,hx,g,hg,he⟩ := along_arc D v t.val
    exact ⟨O,ho,hx,g,hg,continuous_subtype_val.continuousAt.eventually he⟩
  have he := along_monodromy F (loop D) w hw (a := D.b (arc 0) v) HEq.rfl
  have hh : HEq (w 1) (D.b (arc 0) (A *ᵥ v)) := by
    change HEq (D.b (arc 1) v) _
    rw [arc_shift]
    exact D.shift _ (arc_pos _) v
  exact eq_of_heq (he.symm.trans hh)

/-- The second local system is a quotient of a subsystem of the first.
The subsystem is the projection of the graph onto the first factor. -/
structure Factor (F : Connection M) (G : Connection N) where
  graph : ∀ x, Submodule ℂ (Dual M x × Dual N x)
  full : ∀ x v, ∃ u, (u,v) ∈ graph x
  faithful : ∀ x v, (0,v) ∈ graph x → v = 0
  carry : ∀ x y (p : Path.Homotopic.Quotient x y) u v, (u,v) ∈ graph x →
    (parallel F p u,parallel G p v) ∈ graph y

def Iso.factor (e : Iso F G) : Factor F G where
  graph x := LinearMap.ker (((e.equiv x).toLinearMap.comp (LinearMap.fst ℂ (Dual M x) (Dual N x))) - LinearMap.snd ℂ (Dual M x) (Dual N x))
  full x v := ⟨(e.equiv x).symm v,sub_eq_zero.mpr ((e.equiv x).apply_symm_apply v)⟩
  faithful x v h := by
    change e.equiv x 0 - v = 0 at h
    simpa using h
  carry x y p u v h := by
    change e.equiv x u - v = 0 at h
    change e.equiv y (parallel F p u) - parallel G p v = 0
    rw [← sub_eq_zero.mp h]
    exact sub_eq_zero.mpr (e.flat.intertwines x y p u)

end tLoop

/-!
## Invariant linear relations and deck transformations
-/

section tPair

open SharpLN.LN Matrix Exponential
variable {r k : ℕ} (P : Submodule ℂ (Space r × Space k))

def Invariant (A : Mat r) (B : Mat k) := ∀ u v, (u,v) ∈ P → (A *ᵥ u,B *ᵥ v) ∈ P

variable {P} {A : Mat r} {B : Mat k} (h : Invariant P A B)
include h
theorem Invariant.pow (i : ℕ) : Invariant P (A^i) (B^i) := by
  induction i with
  | zero => intro u v hv; simpa using hv
  | succ i ih =>
    intro u v hv
    rw [pow_succ,pow_succ,← mulVec_mulVec,← mulVec_mulVec]
    exact ih _ _ (h u v hv)

theorem Invariant.reduced : Invariant P (A-1) (B-1) := by
  intro u v hv
  rw [sub_mulVec,sub_mulVec,one_mulVec,one_mulVec]
  exact P.sub_mem (h u v hv) hv

theorem Invariant.quasi (full : ∀ v, ∃ u, (u,v) ∈ P) (faithful : ∀ v, (0,v) ∈ P → v = 0)
    (hq : QuasiUnipotent A) : QuasiUnipotent B := by
  obtain ⟨i,hi,j,hj⟩ := hq
  refine ⟨i,hi,j,?_⟩
  ext a b
  obtain ⟨u,hu⟩ := full (Pi.single b 1)
  have he := (h.pow i).reduced.pow j _ _ hu
  rw [hj,zero_mulVec] at he
  simpa [mulVec,dotProduct,Pi.single_apply,mul_ite] using congrFun (faithful _ he) a

end tPair

/-!
## Rationality transfers to regular realizations of local-system subquotients
-/

section tFactor

open scoped Classical Topology Schemes AlgebraicGeometry
variable {X : Schemes.Space} {M N : X.left.Modules}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

open Matrix SharpLN.LN
variable {F : Connection M} {G : Connection N} {r k : ℕ} {A : Exponential.Mat r} {B : Exponential.Mat k}

theorem Factor.deck (f : Factor F G) (D : DiscTransport F A) (E : DiscTransport G B) (he : D.p = E.p)
    (h : Exponential.QuasiUnipotent A) : Exponential.QuasiUnipotent B := by
  rcases D with ⟨p,a,ha,fa,pa,sa⟩
  rcases E with ⟨q,b,hb,fb,pb,sb⟩
  change p = q at he
  subst q
  let D : DiscTransport F A := ⟨p,a,ha,fa,pa,sa⟩
  let E : DiscTransport G B := ⟨p,b,hb,fb,pb,sb⟩
  let z := arc 0
  let P := (f.graph (p z)).comap ((a z).toLinearMap.prodMap (b z).toLinearMap)
  have hi : Invariant P A B := by
    intro u v hu
    change (D.b z (A *ᵥ u), E.b z (B *ᵥ v)) ∈ f.graph (p z)
    rw [← parallel_deck D,← parallel_deck E]
    exact f.carry _ _ (.mk (loop D)) _ _ hu
  refine hi.quasi (fun v => ?_) (fun v hv => ?_) h
  · obtain ⟨u,hu⟩ := f.full (p z) (b z v)
    refine ⟨(a z).symm u,?_⟩
    change (a z ((a z).symm u), b z v) ∈ f.graph (p z)
    rwa [LinearEquiv.apply_symm_apply]
  change (a z 0,b z v) ∈ f.graph (p z) at hv
  rw [map_zero] at hv
  exact (b z).injective ((f.faithful _ _ hv).trans (map_zero _).symm)

theorem Factor.rational (h : Factor F G) (hf : Rational F) (hg : RegularSingular G) : Rational G := by
  apply test_patches (N := M)
  intro P
  apply ((singular_iff G).mp hg P.C).test
  intro c γ B
  obtain ⟨A⟩ := γ.solution P.D.t (P.D.matrix F)
  exact h.deck (Arc.transport P.D F γ A) (Arc.transport P.C G γ B) rfl (((rational_iff F).mp hf P.D).monodromy _ γ A)

theorem Factor.frames (h : Factor F G) (hf : Rational F) (hg : RegularSingular G) : DefinableFrames G :=
  (h.rational hf hg).frames G

end tFactor

end
end SharpPeriods.RationalTransport
