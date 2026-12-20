module

public import PeriodSmoothCover.Pull
public import PeriodAlteration.Order

@[expose] public section

/-!
# Realizing a coordinate face by a smooth affine base change
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

namespace Face
open AlgebraicChart
variable {n a : ℕ} (V : Affine n a) (J : Finset (Fin n))

/-- The polynomial base change sets the marked coordinates to
zero. Unused free coordinates add harmless affine factors. -/
def mask (b : Vec n) : Vec n := fun i => if i ∈ J then 0 else b i
def vars : Fin (n+a) → Poly n := Fin.append (fun i => if i ∈ J then 0 else X i) 0

def face := pull (aeval (vars (a := a) J)) (Square.coord V.eqs) (Square.etale _)
abbrev R := (face V J).R
abbrev axes := (face V J).left
abbrev morphism := (face V J).right.comp (Square.map V.eqs)

instance smooth : Algebra.Smooth ℂ (R V J) := SpecializationEtale.Frame.smooth (axes V J) (face V J).etale

def Matches (b : Vec n) (p : Vec (n+a)) := p ∈ V.part ∧ V.u p = mask J b
def Reads (z : Point (R V J)) (b : Vec n) (p : Vec (n+a)) :=
  z.comp (axes V J) = aeval b ∧ z.comp (morphism V J) = aeval p

theorem nonzero {p : Vec (n+a)} (h : p ∈ V.part) : (aeval p : Point _) (Square.det V.eqs) ≠ 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (V.nonsingular p h.1)
  change eval p (jacobian V.eqs).det ≠ 0
  rw [RingHom.map_det]
  exact hu.ne_zero

theorem exists_point {b : Vec n} {p : Vec (n+a)} (h : Matches V J b p) :
    ∃ z, Reads V J z b p := by
  let u := lift (Square.det V.eqs) (aeval p) (nonzero V h.1)
  have he : u.comp (Square.map V.eqs) = aeval p := lift_map _ _ _
  have eq : (aeval b : Point _).comp (aeval (vars J)) = u.comp (Square.coord V.eqs) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,Square.coord,aeval_X,Square.value]
    change aeval b (vars J i) = (u.comp (Square.map V.eqs)) (V.eqs i)
    rw [he]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have hd := congrFun h.2 i
      change eval p (V.eqs (Fin.castAdd a i)) = _ at hd
      simp only [vars,Fin.append_left,aeval_eq_eval,hd,mask]
      split <;> simp
    · simp only [vars,Fin.append_right,Pi.zero_apply,map_zero]
      exact (h.1.2 i).symm
  obtain ⟨z,hz,ht⟩ := (face V J).points (aeval b) u eq
  exact ⟨z,hz,by rw [morphism,← AlgHom.comp_assoc,ht,he]⟩

theorem lim {I : Type*} {l : Filter I} {u : I → Point (R V J)} {z : Point (R V J)}
    {v : I → Vec n} {b : Vec n} {w : I → Vec (n+a)} {p : Vec (n+a)}
    (hv : Tendsto v l (𝓝 b)) (hw : Tendsto w l (𝓝 p))
    (hu : ∀ᶠ i in l, Reads V J (u i) (v i) (w i)) (h : Reads V J z b p) : Tendsto u l (𝓝 z) := by
  apply (face V J).lim
  · rw [show z.comp _ = aeval b from h.1]
    exact (lim_eval hv).congr' (hu.mono fun _ ht => ht.1.symm)
  · apply lim_away (Square.det V.eqs)
    change Tendsto (fun i => (u i).comp (morphism V J)) l (𝓝 (z.comp (morphism V J)))
    rw [h.2]
    exact (lim_eval hw).congr' (hu.mono fun _ ht => ht.2.symm)

end Face

end SharpPeriods.SmoothCover
