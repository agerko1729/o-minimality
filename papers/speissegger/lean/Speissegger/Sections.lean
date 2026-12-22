module

public import Speissegger.Transitions
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Connected first returns, disc passages and periodic trajectories

In the disc example the variable radius is the absolute value of the
radius parameter. We use the Euclidean metric, even though Lean equips
the product of two real lines with the maximum norm.
-/

noncomputable section
open Set Dulac DulacOmin Hilbert16.Assembly
namespace Speissegger

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {d : ℕ} {V : A × Plane → Plane} {W H : Set (A × Plane)}

/-- Use physical points as both section coordinates. -/
def planar (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) : Passage A Plane Plane where
  d := d
  V := V
  W := W
  H := H
  I := univ
  J := univ
  i := Prod.snd
  j := Prod.snd
  polynomial := hp
  defV := hv
  defW := hw
  defH := hh
  connected := hc
  defi := DefMap.var.snd
  defj := DefMap.var.snd

theorem connected_returns (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) :
    Named.Names (language transitions) (Returns.returns V W (H \ W)) ∧
    Named.Names (language transitions) (Returns.markedReturns V W (H \ W)) := by
  let P := planar hp hv hw hh hc
  have hg : P.graph = Returns.returns V W (H \ W) := by
    ext ⟨a,x,y⟩
    exact ⟨fun h => h.2,fun h => ⟨⟨mem_univ _,mem_univ _⟩, h⟩⟩
  have hm : P.marked = Returns.markedReturns V W (H \ W) := by
    ext ⟨⟨a,x,y⟩,z⟩
    exact ⟨fun h => h.2,fun h => ⟨⟨⟨mem_univ _,mem_univ _⟩,mem_univ _⟩,h⟩⟩
  rw [← hg, ← hm]
  exact P.named

def point (c : A → Plane) : Set (A × Plane) := {w | w.2 = c w.1}

theorem point_returns (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    {c : A → Plane} (hc : DefMap sourceAtoms univ c) (hh : Definable sourceAtoms H) :
    Named.Names (language transitions) (Returns.returns V (point c) (H \ point c)) ∧
    Named.Names (language transitions) (Returns.markedReturns V (point c) (H \ point c)) := by
  let w := DefMap.var (T := sourceAtoms) (X := A × Plane)
  have hd : Definable sourceAtoms (point c) := Returns.plane_eq w.snd (w.fst.map hc)
  refine connected_returns hp hv hd hh (fun a => ?_)
  have he : sliceAt (point c) a = {c a} := Set.ext (fun _ => mem_singleton_iff.symm)
  rw [he]
  exact isPreconnected_singleton

def distanceSquared (x c : Plane) : ℝ :=
  (x.1 - c.1) * (x.1 - c.1) + (x.2 - c.2) * (x.2 - c.2)

def circle (c : A → Plane) (r : A → ℝ) : Set (A × Plane) :=
  {w | distanceSquared w.2 (c w.1) = r w.1 * r w.1}

def disc (c : A → Plane) (r : A → ℝ) : Set (A × Plane) :=
  {w | distanceSquared w.2 (c w.1) < r w.1 * r w.1}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem circle_connected (c : A → Plane) (r : A → ℝ) (a : A) :
    IsPreconnected (sliceAt (circle c r) a) := by
  let e := Complex.equivRealProdCLM
  let O := e.symm (c a)
  have hdist (z : ℂ) : distanceSquared (e z) (c a) = ‖z - O‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rfl
  have hmem (z : ℂ) : e z ∈ sliceAt (circle c r) a ↔ z ∈ Metric.sphere O |r a| := by
    change distanceSquared (e z) (c a) = r a * r a ↔ _
    rw [hdist, ← pow_two, ← sq_abs (r a), Metric.mem_sphere, dist_eq_norm,
      sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
  have heq : sliceAt (circle c r) a = e '' Metric.sphere O |r a| := by
    ext p
    constructor
    · intro h
      refine ⟨e.symm p, (hmem _).mp ?_, e.apply_symm_apply p⟩
      rwa [e.apply_symm_apply]
    rintro ⟨z,hz,rfl⟩
    exact (hmem _).mpr hz
  rw [heq]
  exact (isPreconnected_sphere (by simp) O |r a|).image e e.continuous.continuousOn

theorem circle_disc_definable {c : A → Plane} {r : A → ℝ}
    (hc : DefMap sourceAtoms univ c) (hr : DefMap sourceAtoms univ r) :
    Definable sourceAtoms (circle c r) ∧ Definable sourceAtoms (disc c r) := by
  let w := DefMap.var (T := sourceAtoms) (X := A × Plane)
  have h := w.snd.sub (w.fst.map hc)
  have k := w.fst.map hr
  have hu : DefMap sourceAtoms univ (fun z : A × Plane => distanceSquared z.2 (c z.1)) :=
    (h.fst.smul h.fst).add (h.snd.smul h.snd)
  have hv : DefMap sourceAtoms univ (fun z : A × Plane => r z.1 * r z.1) := k.smul k
  refine ⟨?_,hu.less hv⟩
  simpa only [mem_singleton_iff,sub_eq_zero,circle] using (hu.sub hv).test Definable.origin

/-- Any additional definable condition on the open trajectory can be
imposed by intersecting the open disc with `H`. -/
theorem disc_returns (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    {c : A → Plane} {r : A → ℝ} (hc : DefMap sourceAtoms univ c)
    (hr : DefMap sourceAtoms univ r) (hh : Definable sourceAtoms H) :
    Named.Names (language transitions) (Returns.returns V (circle c r) (disc c r ∩ H)) ∧
    Named.Names (language transitions) (Returns.markedReturns V (circle c r) (disc c r ∩ H)) := by
  obtain ⟨hW,hD⟩ := circle_disc_definable hc hr
  have hk : (disc c r ∩ H) \ circle c r = disc c r ∩ H := by
    ext w
    exact ⟨fun h => h.1, fun h => ⟨h,ne_of_lt h.1⟩⟩
  simpa only [hk] using connected_returns hp hv hW (hD.inter hh) (circle_connected c r)

/-- Coefficients, disc centre and radius are independent variables. -/
abbrev DiscData (d : ℕ) := Hilbert16.Connector.Data d × Plane × ℝ

def discField (d : ℕ) (z : DiscData d × Plane) : Plane := coefficientField d (z.1.1,z.2)

def discPassages (d : ℕ) : Set (DiscData d × Ends) :=
  Returns.returns (discField d) (circle (fun w => w.2.1) (fun w => w.2.2))
    (disc (fun w => w.2.1) (fun w => w.2.2))

def markedDiscPassages (d : ℕ) : Set ((DiscData d × Ends) × Plane) :=
  Returns.markedReturns (discField d) (circle (fun w => w.2.1) (fun w => w.2.2))
    (disc (fun w => w.2.1) (fun w => w.2.2))

theorem all_discs : Named.Minimal (language transitions) ∧
    ∀ d, Named.Names (language transitions) (discPassages d) ∧
      Named.Names (language transitions) (markedDiscPassages d) := by
  refine ⟨transitions_ominimal, fun d => ?_⟩
  let w := DefMap.var (T := sourceAtoms) (X := DiscData d × Plane)
  let a := DefMap.var (T := sourceAtoms) (X := DiscData d)
  have hp : PolynomialFamily d (discField d) := fun p => ⟨p.1,rfl⟩
  have hv : DefMap sourceAtoms univ (discField d) :=
    (w.fst.fst.pair w.snd).map (coefficientField_definable d)
  simpa only [inter_univ,discPassages,markedDiscPassages,id_eq] using
    disc_returns hp hv a.snd.fst a.snd.snd w.domain

end Speissegger
