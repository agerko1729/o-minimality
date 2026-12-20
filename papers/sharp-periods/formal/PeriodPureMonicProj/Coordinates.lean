module

public import PeriodPureMonic

@[expose] public section

/-! # Standard graded projective models of monic curves -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureMonicProj
open Koszul Schemes PureCurve PureAdjunction PureMonic LaurentPolynomial
variable {m d : ℕ} (H : Data m d)

abbrev Index (d : ℕ) := Fin (d+2)
def i (d n : ℕ) (h : n ≤ d) : Index d := ⟨n,by omega⟩
abbrev W (d : ℕ) := i d 0 (by omega)
abbrev E (d : ℕ) := i d d le_rfl
def M (d : ℕ) : Index d := ⟨d+1,by omega⟩

theorem distinct (h : 0<d) : W d ≠ E d := by
  intro t;have e := congrArg Fin.val t;change 0=d at e;omega

theorem cases (j : Index d) : (∃ n h,j = i d n h) ∨ j = M d := by
  by_cases h : j.val ≤ d
  · exact Or.inl ⟨j.val,h,rfl⟩
  right;apply Fin.ext;change j.val=d+1;have := j.isLt;omega

abbrev X (f:Polynomial P) := c f Polynomial.X
abbrev τ (n : ℤ) := c H.t (T n)
abbrev ψ := y H.t

theorem τ_add (n k) : τ H (n+k) = τ H n * τ H k := by unfold τ;rw [T_add,map_mul]
theorem τ_pow (n : ℤ) (k : ℕ) : τ H n ^ k = τ H (k*n) := by unfold τ;rw [←map_pow,T_pow]
theorem τ_zero : τ H 0 = 1 := by unfold τ;rw [T_zero,map_one]
theorem τ_unit (n) : IsUnit (τ H n) := (isUnit_T n).map (c H.t)

theorem u_x : H.u (X H.f) = τ H 1 := by rw [Data.u,X,Change.left,incl_X]
theorem v_x : H.v (X H.g) = τ H (-1) := by rw [Data.v,X,Change.left,reverse_X]
theorem u_y : H.u (y H.f) = ψ H := by rw [Data.u,Change.right,map_one,one_mul]
theorem v_y : H.v (y H.g) = τ H (-(d:ℤ)) * ψ H := by rw [Data.v,Change.right]

theorem u_inj : Injective H.u := by
  intro a b e
  apply H.fw.terms.injective;funext j;apply incl_injective
  rw [←Data.termsW H,←Data.termsW H,e]

theorem v_inj : Injective H.v := by
  intro a b e
  apply H.eg.terms.injective;funext j
  exact twist_injective _ ((H.termsE a j).symm.trans (e ▸ H.termsE b j))

instance : Nontrivial H.O := H.middle.terms.surjective.nontrivial

def q (j : Index d) : H.O := if j=M d then ψ H else τ H (j.val:ℤ)

@[simp] theorem qi (n h) : q H (i d n h) = τ H n := by
  unfold q;rw [ite_eq_right];rfl
  intro e;have := congrArg Fin.val e;change n=d+1 at this;omega

@[simp] theorem qm : q H (M d) = ψ H := by unfold q;rw [ite_eq_left rfl]

theorem qw : q H (W d) = 1 := (qi H 0 _).trans (τ_zero H)
theorem qe : q H (E d) = τ H d := qi ..

abbrev p := PureCone.point (q H)
abbrev grading := PureCone.grading (q H)
abbrev standard : Proj.Standard ℂ (p H) (grading H) := PureCone.standard (q H)
abbrev scheme := PureProj.space (grading H)
abbrev morphism := PureAtlas.structureMap (scheme H)

instance proper : IsProper (morphism H).left := PureCone.verified.proper (q H)
instance compact : CompactSpace (scheme H).left := PureProj.compact _ _ (standard H)
instance points : CompactSpace (Point (scheme H)) :=
  PureCompact.projective _ _ (PureCone.homogeneous _) (PureCone.onto _)

end SharpPeriods.PureMonicProj
