module

public import PeriodEtale.Sheets
public import PeriodEtale.Cut
public import PeriodEtale.Hardt

@[expose] public section

/-!
# Agreement of a scalar continuation with one vector on a path component
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description Matrix

open scoped Topology
variable {n a k r v : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r}

theorem Mesh.joined {m : ℕ} {B G : Set (RealSpace m)} (T : Mesh B G) {L : T.Label}
    {x y : RealSpace m} (hx : x ∈ T.side L) (hy : y ∈ T.side L) : JoinedIn B x y := by
  let u : B := ⟨x,T.side_sub L hx⟩
  let z : B := ⟨y,T.side_sub L hy⟩
  have he : T.index u = T.index z := ((T.side_iff (x := u)).mp hx).trans ((T.side_iff (x := z)).mp hy).symm
  obtain ⟨γ⟩ := Continuation.join_faces (x := T.e.symm u) (y := T.e.symm z) he.subset
  have hj : Joined (T.e (T.e.symm u)) (T.e (T.e.symm z)) := ⟨γ.map T.e.continuous⟩
  rw [T.e.apply_symm_apply,T.e.apply_symm_apply] at hj
  obtain ⟨δ⟩ := hj
  exact ⟨δ.map continuous_subtype_val,fun t => (δ t).prop⟩

variable {S W : Set (RealSpace (Descent.size k n a))}
  {Q : Fin v → Fin r → Fraction (n+a)} {f : RealSpace k → Space v}

theorem endpoint (h : Descent.Regular A Y) (hS : S ⊆ base A k) (hs : Single A Y W Q f)
    {x : RealSpace (Descent.size k n a)} (hx : x ∈ W) :
    ∃ c, ∀ w : RealSpace (Descent.size k n a) → Space r, w x = c →
      (system h).Along (proj A hS) (fun t => w t.val) →
      ∀ y, JoinedIn (W ∩ S) x y → values Q (Grid.join y) *ᵥ w y = f (initial y) := by
  obtain ⟨c,hc⟩ := hs x hx
  refine ⟨c,fun w hw ha y ⟨γ,hγ⟩ => ?_⟩
  obtain ⟨z,hz,h0,h1⟩ := hc y γ (fun t => (hγ t).1)
  let g : unitInterval → S := fun t => ⟨γ t,(hγ t).2⟩
  have hg : Continuous g := γ.continuous.subtype_mk _
  have hp := (proj_cont A hS).comp hg
  have he : (fun t => w (γ t)) = z := Atlas.Along.unique hp (ha.comp hg)
    ((along_iff h hp).mpr hz) 0 (by simpa only [Function.comp_apply,g,Path.source] using hw.trans h0.symm)
  rw [← he] at h1
  simpa only [Path.target] using h1

end SharpPeriods.Etale
