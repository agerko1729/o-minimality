module

public import PeriodAffineSphere.Lift
public import PeriodAffineSphere.Global
public import PeriodAffineSphere.Atlas
public import PeriodSphere.Integral
public import PeriodAffineSphere.OneCycle
public import PeriodAffineSphere.Closed
public import PeriodAlgebraicPairs.Dual

@[expose] public section

/-!
# Lifted singular cycles and integration on the relative quadric
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

/-! ## The lifted sphere in a single column of the algebraic diagram -/

section Node

open Set DeRham
open scoped Classical

open Sphere Single
open scoped AffineRings Schemes
variable {a n q : ℕ} (P : System a n q)

abbrev algebra := absolute (K a) P.CoverRing
abbrev layout := model (I := (⊤ : Ideal P.CoverRing)) (K a) (baseFrame a) (frame P)
abbrev node (s : P.branch) := ((layout P).bundle.fiber s.val).X main

theorem in_main (z : Surface P) : atPoint P z ∈ AffineRings.V (ideal (⊤ : Ideal P.CoverRing) main) := by
  rw [main_ideal]
  exact show (⊥ : Ideal P.CoverRing) ≤ RingHom.ker _ from bot_le

def position (s : P.branch) (x : Sphere.sphere n) : node P s :=
  ⟨(frame P).store (atPoint P (s,x)),(frame P).store_mem (in_main P _),
    ((baseFrame a).pre_store (frame P) _ _).trans (over_base P (s,x))⟩

def chartMap (s : P.branch) : C(Sphere.sphere n,node P s) :=
  ⟨position P s,((frame P).continuous_store.comp ((continuous_point P).comp
    (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem reading (s : P.branch) (x : Sphere.sphere n) :
    ((algebra P).readPoint (layout P) main s.val (chartMap P s x)).val = atPoint P (s,x) := by
  apply (frame P).injective
  exact (algebra P).read_eq (layout P) main s.val (chartMap P s x)

variable (A : Schemes.Regions (fullCover P.CoverRing) (mark P))

abbrev atlas := Single.atlas A (K a) (baseFrame a) (frame P)

theorem comparison (s : P.branch) :
    (((atlas P A).realize.fiber (mem_univ s.val)).map main).comp (chartMap P s) = (lift P).mapAt s := by
  apply ContinuousMap.ext
  intro x
  refine Subtype.ext ?_
  change (atlas P A).chart main ((algebra P).readPoint (layout P) main s.val (chartMap P s x)) =
    Schemes.specMap (atPoint P (s,x))
  exact (Single.atlas_at _ _ _ _ _ _).trans (congrArg Schemes.specMap (reading P s x))

end Node

/-! ## Semialgebraicity of every lifted orthant -/

section Tame

open Set DeRham
open scoped Classical

open SharpLN.LN Sphere Cycles Cycles.Chains Stokes Stokes.Description Boxes

variable {a k : ℕ} (s : Sphere.Space a)

def pad (z : Sphere.Space k) := write (Fin.append (read s) (read z))

theorem pad_test : Stokes.Relation (fun (u : Sphere.Space k) v => v = pad s u) := by
  intro j u v hu hv
  apply hv.eqv
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [pad,write,Fin.append_left]
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact Poly.const _
    | right i => simp only [Fin.append_right]; exact hu (Fin.castAdd k i)
  | right i =>
    simp only [pad,write,Fin.append_right]
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact Poly.const _
    | right i => simp only [Fin.append_right]; exact hu _

variable {n q : ℕ} (P : System a n q) (t : P.branch) (e : Orthant n)

abbrev chartAt := (chartMap P t).comp (Sphere.chart e)

theorem chart_eq (x : Delta n) :
    (layout P).coords.place t.val Single.main (chartAt P t e x) = pad t.val (P.surface t e x) :=
  displays P _

theorem chart_tame : chartAt P t e ∈ tame ((layout P).coords.place t.val Single.main) n :=
  tame_of_defined ((defined_of_tame (P.simplex_tame t e)).along (P := fun u v => v = pad t.val u)
    (pad_test (k := arity n q) t.val)
    (fun x y => by
      change y = pad t.val (P.surface t e x) ↔ y = _
      exact iff_of_eq (congrArg (y = ·) (chart_eq P t e x).symm)))

end Tame

/-! ## The absolute signed cycle and its diagram representative -/

section Cycle

open Set DeRham
open scoped Classical

open Sphere Single Cycles Cycles.Chains Diagram.System.Description
open scoped Schemes
variable {a n q : ℕ} (P : System a n q) (s : P.branch)

def chain : Chain (node P s) n := mapping (chartMap P s) n (Sphere.chain n)

theorem chain_eq : chain P s = ∑ e, (orientation e : ℂ) • atom (chartAt P s e) := by
  simp only [chain,Sphere.chain,map_sum,map_smul,mapping_atom]

theorem chain_tame : chain P s ∈ supports (tame ((layout P).coords.place s.val main) n) := by
  rw [chain_eq]
  exact Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _ (supported_atom (chart_tame P s e)))

theorem chain_closed : ClosedNode (D := (layout P).bundle.fiber s.val) n main (chain P s) := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary _ n (mapping _ _ _) = 0
    rw [boundary_mapping,Sphere.boundary_chain,map_zero]

def placed : ((layout P).bundle.fiber s.val).cycles n :=
  ⟨Column.one _ 0 (chain P s),Column.cycle _ _ _ (chain_closed P s)⟩

theorem placed_tame : (layout P).coords.Tame s.val (placed P s).val :=
  Column.tame _ _ _ _ (chain_tame P s)

variable (A : Schemes.Regions (fullCover P.CoverRing) (mark P))

theorem represents :
    (atlas P A).realize.equiv n (mem_univ s.val) (((layout P).bundle.fiber s.val).project n (placed P s)) = cycle P s := by
  apply Column.project s.val 0 (chain P s) _ _ (chain_closed P s)
  let f : C(node P s,(family P).space s.val) := ((atlas P A).realize.fiber (mem_univ s.val)).map main
  have he : f.comp (chartMap P s) = (lift P).mapAt s := comparison P A s
  have hh : mapping f n (chain P s) = mapping ((lift P).mapAt s) n (Sphere.chain n) := by
    rw [chain,← mapping_comp,he]
  exact hh.symm ▸ (lift P).represents s

end Cycle

/-! ## Values and differential jets in the lifted charts -/

section Germ

open Set DeRham
open scoped Classical

open SharpLN.LN Sphere Single Cycles Cycles.Chains Hartshorne
variable {a n q : ℕ} (P : System a n q) (s : P.branch) (e : Orthant n)

abbrev realization := (layout P).realize (algebra P).constant

abbrev input := (layout P).coords.place s.val main ∘ sample (chartAt P s e)

def functionAt (b : P.CoverRing) : RealSpace n → ℂ :=
  slice ((realization P).value main) s.val b ∘ input P s e

theorem function_eq (b : P.CoverRing) (x : RealSpace n) :
    functionAt P s e b x = atPoint P (s,Sphere.chart e (asDelta x)) b := by
  let t := atPoint P (s,Sphere.chart e (asDelta x))
  exact ((layout P).value_at main b s.val _).trans ((frame P).value_store b t)

theorem function_weight {x : RealSpace n} (hx : x ∈ simplex n) :
    functionAt P s e (weight P) x = P.integrand (read s.val) e x := by
  rw [function_eq,atPoint,apply_weight]
  change P.weight _ (read (sample (P.surface s e) x)) = _
  rw [P.surface_eq s e hx]
  rfl

theorem function_square {x : RealSpace n} (hx : x ∈ simplex n) (j : Fin n) :
    functionAt P s e (squares (y P) j) x = (x j : ℂ) := by
  rw [function_eq,squares,map_pow,atPoint,apply_y]
  exact P.surface_square s e hx j

variable (x : RealSpace n) (hg : ContDiffAt ℝ ⊤ (input P s e) x)

abbrev test := Diagram.Charted.test (layout P).coords s.val (sample (chartAt P s e)) x hg

def germ : DeRham.Sample (K a) P.CoverRing ℂ n :=
  (realization P).sample (mem_univ s.val) (test P s e x hg) (Cycles.frame n)

theorem germ_eq (b : P.CoverRing) : (germ P s e x hg).point b = functionAt P s e b x :=
  ((realization P).reads s.val (mem_univ _) main).point_apply _ _ _

theorem germ_derivative (b : P.CoverRing) (j : Fin n) :
    (germ P s e x hg).tangent b j = fderiv ℝ (functionAt P s e b) x (Cycles.frame n j) := rfl

end Germ

/-! ## Evaluation of the relative top wedge at each regular germ -/

section Determinant

open Set DeRham
open scoped Classical

open SharpLN.LN Cycles Sphere Filter
open scoped Topology
variable {a n q : ℕ} (P : System a n q) (s : P.branch) (e : Orthant n)
  {x : RealSpace n} (hg : ContDiffAt ℝ ⊤ (input P s e) x) (hx : x ∈ interior (simplex n))

include hx in
theorem derivative_square (i j : Fin n) :
    (germ P s e x hg).tangent (squares (y P) i) j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  let L : RealSpace n →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have he : functionAt P s e (squares (y P) i) =ᶠ[𝓝 x] L :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (fun _ h => function_square P s e h i)
  rw [germ_derivative,he.fderiv_eq,L.hasFDerivAt.fderiv]
  change ((Cycles.frame n j i : ℝ) : ℂ) = _
  simp [Cycles.frame,Pi.single_apply,Matrix.one_apply,apply_ite]

include hx in
theorem determinant : (germ P s e x hg).det (squares (y P)) = 1 := by
  let M : Matrix (Fin n) (Fin n) ℂ := (germ P s e x hg).tangent ∘ squares (y P)
  have hM : M = 1 := funext (fun i => funext (fun j => derivative_square P s e hg hx i j))
  change M.det = 1
  rw [hM,Matrix.det_one]

include hx in
theorem read_form : (germ P s e x hg).read (omega P) = P.integrand (read s.val) e x := by
  rw [omega,Sample.read_scale,Sample.read_symbol,determinant P s e hg hx,mul_one,germ_eq]
  exact function_weight P s e (interior_subset hx)

end Determinant

/-! ## The analytic simplex integrals of the algebraic representative -/

section Integral

open Set DeRham
open scoped Classical

open SharpLN.LN Cycles Cycles.Chains Sphere Single Hartshorne Filter MeasureTheory Boxes
open scoped Topology
variable {a n q : ℕ} (P : System a n q) (s : P.branch) (e : Orthant n)
  {w : Realization.Representatives (algebra P).cochains}
  (hw : (algebra P).cochains.Represents (concrete (omega P)) w)

include hw in
theorem density_form {x : RealSpace n} (hg : ContDiffAt ℝ ⊤ (input P s e) x) (hx : x ∈ interior (simplex n)) :
    density (input P s e) (((realization P).forms w).ambient.field s.val n main) x =
      P.integrand (read s.val) e x := by
  have he := (realization P).read_density (mem_univ s.val) hw (sample (chartAt P s e)) x hg
  refine he.trans ?_
  let b : Completed (K a) (ideal (⊤ : Ideal P.CoverRing) main) n := concrete (omega P) n main
  have hz : Adic.Lifts (ideal (⊤ : Ideal P.CoverRing) main) 1 b (omega P) := by
    rw [show b = AdicCompletion.of (ideal (⊤ : Ideal P.CoverRing) main) _ (omega P) from concrete_eq _ main]
    exact Adic.of _ _ _
  exact ((germ P s e x hg).compute _ le_rfl hz).trans (read_form P s e hg hx)

include hw in
theorem integral_form :
    ((realization P).forms w).ambient.cochain s.val n main (atom (chartAt P s e)) =
      ∫ x in simplex n, P.integrand (read s.val) e x := by
  obtain ⟨d,hd⟩ := chart_tame P s e
  change Volumes.Signs (mapGraph (simplex n) (input P s e)) d at hd
  let f := (layout P).coords.place s.val main
  let g := ((realization P).forms w).ambient.field s.val n main
  change extend (fun σ : Simp (node P s) n => integrate (f.comp σ) g) (atom (chartAt P s e)) = _
  rw [extend_atom]
  change (∫ x in simplex n, density (input P s e) _ x) = _
  rw [setIntegral_congr_set (interior_simplex_ae n).symm,setIntegral_congr_set (interior_simplex_ae n).symm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (analytic_ae hd),ae_restrict_mem isOpen_interior.measurableSet] with x hx hy
  exact density_form P s e hw (hx (interior_subset hy)) hy

end Integral

/-! ## The ordinary integration pairing of the affine sphere class -/

section Evaluation

open Set DeRham
open scoped Classical

open Cycles Cycles.Chains Sphere Single Hartshorne MeasureTheory
open scoped Schemes
variable {a n q : ℕ} (P : System a n q) (s : P.branch)

def globalClass (hn : 0 < n) := ofForm (omega P) (closed P hn)

theorem on_chain {w : Realization.Representatives (algebra P).cochains}
    (hw : (algebra P).cochains.Represents (concrete (omega P)) w) :
    (((realization P).forms w).ambient.cochain s.val).total n (placed P s).val =
      P.period (read s.val) := by
  refine (Column.evaluates _ 0 (chain P s) _).trans ?_
  change ((realization P).forms w).ambient.cochain s.val n main (chain P s) = _
  rw [chain_eq,map_sum,System.period]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [map_smul,integral_form P s e hw,smul_eq_mul]

variable (A : Schemes.Regions (fullCover P.CoverRing) (mark P))

/-- The canonical integration functional, evaluated at the
transported sphere class, is the signed sum of actual
simplex integrals. -/
theorem global_eq (hn : 0 < n) :
    ((atlas P A).pairing (globalClass P hn)).value s.val (cycle P s) = P.period (read s.val) := by
  let v : (algebra P).cochains.cycles n := ⟨_,concrete_closed _ (closed P hn)⟩
  obtain ⟨w,hw⟩ := (algebra P).cochains.representatives (concrete (omega P))
  have he := (atlas P A).integrates (globalClass P hn) (mem_univ s.val)
    v rfl w hw (placed P s) (placed_tame P s)
  rw [← represents P s A]
  exact he.trans (on_chain P s hw)

end Evaluation

end SharpPeriods.AlgSphere
