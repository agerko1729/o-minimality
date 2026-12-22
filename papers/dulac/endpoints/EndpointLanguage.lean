import EndpointSupply
import DulacOmin.EndpointsLanguage

/-!
# An expansion by all five models at once

Index the symbols by all admissible data, including the center of the
ordinary parameter box. Name total pullbacks of the endpoints in every
arity. In particular the input chart may fix any unused arguments.
-/

noncomputable section
open Set Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin.EndpointExpansion

set_option autoImplicit false

structure Rule where
  P : FiniteSpace
  D : ℝ → ℝ → Set (P.X × ℝ)
  f : P.X × Dulac.Plane → ℝ
  allowed : Allowed P D f

def Rule.graph (R : Rule) (c l : ℝ) : Set ((R.P.X × ℝ) × ℝ) :=
  {w | w.1 ∈ R.D c l ∧ Terminal R.f w.1 w.2}

/-- A chart has a code independently of any endpoint symbol. -/
def Pullbacks (c l : Rule → ℝ) (n : ℕ) : Set (Vec n → ℝ) :=
  {f | ∃ (R : Rule) (g : Vec n → R.P.X × ℝ), AnalyticOnNhd ℝ g univ ∧
    Code ∅ univ g ∧ (∀ x, g x ∈ R.D (c R) (l R)) ∧ f = value R.f ∘ g}

/-- Ordered real arithmetic, restricted analytic functions, exponential
and real constants. The transition and extra relation lists are empty. -/
abbrev base := Named.language ∅ (fun _ => 0) true (fun _ => ∅)

def language (c l : Rule → ℝ) : FirstOrder.Language where
  Functions n := base.Functions n ⊕ ↥(Pullbacks c l n)
  Relations := base.Relations

instance (c l : Rule → ℝ) : (language c l).Structure ℝ where
  funMap f x := Sum.elim (fun op => Named.opVal op x) (fun v => v.val x) f
  RelMap r x := Named.relVal r x

variable {T : Set Atom} {c l : Rule → ℝ}

theorem interprets (h : ∀ R : Rule, Certified T (R.D (c R) (l R)) R.f) :
    Interprets T (language c l) := by
  have hb : Interprets T base := Named.interprets (fun x => x.property.elim)
    (fun _ => empty_subset _)
  constructor
  · intro n op
    rcases op with op | ⟨f, R, g, hg, hc, hsub, rfl⟩
    · exact hb.functions op
    change DefMap T univ (value R.f ∘ g)
    exact Definable.graph (fun x hx => ((h R).analytic _ (hsub x)).comp (hg x hx))
      ((h R).code.comp (hc.widen (empty_subset _)) (fun x _ => hsub x))
  · exact fun r => hb.relations r

/-- A name really is available for every endpoint. In linear coordinates
the graph of the partial endpoint is the image of a total parametrization. -/
def Represented (c l : Rule → ℝ) (R : Rule) : Prop :=
  ∃ (n : ℕ) (g : Vec n → R.P.X × ℝ) (f : Vec n → ℝ), AnalyticOnNhd ℝ g univ ∧
    Code ∅ univ g ∧ f ∈ Pullbacks c l n ∧
    range (fun x => (g x, f x)) = R.graph (c R) (l R)

theorem represented {R : Rule} (h : Certified T (R.D (c R) (l R)) R.f) :
    Represented c l R ∧ Definable T (R.graph (c R) (l R)) := by
  obtain ⟨A⟩ := h.chart
  let n := Module.finrank ℝ (R.P.X × ℝ)
  let e : Vec n ≃L[ℝ] R.P.X × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [n, Vec])
  let g := fun x => A.map (e x)
  let f := value R.f ∘ g
  have hg : AnalyticOnNhd ℝ g univ :=
    fun x _ => (A.analytic _).comp (e.toContinuousLinearMap.analyticAt x)
  have hc : Code ∅ univ g := (Code.linear e.toContinuousLinearMap).map A.code
  have hsub (x) : g x ∈ R.D (c R) (l R) := A.into _
  have he : range (fun x => (g x, f x)) = R.graph (c R) (l R) := by
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨hsub x, (h.terminal _ (hsub x) _).mpr rfl⟩
    · rintro ⟨hw, ht⟩
      obtain ⟨y,hy⟩ := A.onto w.1 hw
      have hey : g (e.symm y) = w.1 := by simpa [g] using hy
      exact ⟨e.symm y,Prod.ext hey
        ((congrArg (value R.f) hey).trans ((h.terminal w.1 hw w.2).mp ht))⟩
  refine ⟨⟨n,g,f,hg,hc,⟨R,g,hg,hc,hsub,rfl⟩,he⟩,?_⟩
  rw [← he]
  have code := hc.widen (empty_subset T)
  exact Definable.range (fun x hx => (hg x hx).prod ((h.analytic _ (hsub x)).comp (hg x hx)))
    (code.pair (h.code.comp code (fun x _ => hsub x)))

/-- Scale limits are prescribed for every symbol before choosing the
common domains. Further shrinking works for every symbol simultaneously.
The last quantifier ranges over first-order definability with parameters. -/
def Comparison (T : Set Atom) : Prop :=
  ∀ a b : Rule → ℝ, (∀ R, 0 < a R) →
    ∃ c l : Rule → ℝ, (∀ R, 0 < c R ∧ c R < min (a R) (1/2) ∧ max (b R) 0 < l R) ∧
      ∀ c' l' : Rule → ℝ, (∀ R, 0 < c' R ∧ c' R ≤ c R ∧ l R ≤ l' R) →
        (∀ R, Certified T (R.D (c' R) (l' R)) R.f ∧ Represented c' l' R ∧
          Definable T (R.graph (c' R) (l' R))) ∧
        Interprets T (language c' l') ∧
        ∀ (A : Set ℝ) (n : ℕ) (S : Set (Vec n)), A.Definable (language c' l') S → Definable T S

theorem comparison (s : Supply T) : Comparison T := by
  intro a b ha
  have batch (R : Rule) : Available T R.D R.f := offered s R.allowed
  choose r q hr hq hb using batch
  let B := fun R => min (a R) (1/2)
  let c := fun R => min (r R) (B R) / 2
  let l := fun R => max (b R) (q R) + 1
  have hp R : 0 < min (r R) (B R) := lt_min (hr R) (lt_min (ha R) (by norm_num))
  have hl R : max (b R) (q R) < l R := lt_add_one _
  refine ⟨c, l, ?_, ?_⟩
  · intro R
    exact ⟨half_pos (hp R), (half_lt_self (hp R)).trans_le (min_le_right _ _),
      (max_le_max_left _ (hq R).le).trans_lt (hl R)⟩
  intro c' l' h
  have cert (R : Rule) : Certified T (R.D (c' R) (l' R)) R.f :=
    hb R _ _ (h R).1 (((h R).2.1.trans_lt (half_lt_self (hp R))).trans_le (min_le_left _ _))
      (((le_max_right _ _).trans_lt (hl R)).trans_le (h R).2.2)
  have hi := interprets cert
  exact ⟨fun R => ⟨cert R, represented (cert R)⟩, hi, fun _ _ _ hx => hi.definable hx⟩

end DulacOmin.EndpointExpansion
