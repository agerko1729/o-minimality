module

public import PeriodEtale.Tests

@[expose] public section

/-!
# Labeling the principal open before triangulating the base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes Cycles Cycles.Transport.Flags Stokes.Description Triangulating Volumes

open scoped Classical
variable {m : ℕ} {B G : Set (RealSpace m)}

theorem mesh (hs : Described (· ∈ B)) (ht : Described (· ∈ G)) : Nonempty (Mesh B G) := by
  let A := pairData B G
  let F := idFrame m
  let N := m+hs.choose+ht.choose
  have hx (Z : Set (RealSpace m)) (h : Described (· ∈ Z)) (hh : h.choose ≤ N) :
      Triangulating.Low N 0 (· ∈ F.incidence (fun _ : RealSpace 0 => Z)) := by
    have he : F.incidence (fun _ : RealSpace 0 => Z) = suffix ⁻¹' Z := by
      change {z : RealSpace (0+m) | suffix z ∈ id '' Z} = _
      rw [image_id]
      rfl
    rw [he]
    exact Triangulating.Low.of_signs (Tests.pull h.choose_spec (Copy.right 0 m)) (Cycles.Size.Fits.start hh)
  have hi : Cycles.Size.Fits N 0 (Fintype.card Empty) := Cycles.Size.Fits.start (by simp)
  let P : Empty → RealSpace 0 → Set (RealSpace m) := Empty.elim
  have hm := Cycles.Size.Fits.start (by omega : m ≤ N)
  obtain ⟨_,_,h⟩ := Triangulating.hardt (F := F) (B := A) (P := P)
    (Cycles.Size.Fits.start (by omega : 0+m ≤ N)) hi (hx _ hs (by omega))
    (hx _ ht (by omega)) (fun i => i.elim)
  obtain ⟨T⟩ := h {0} (singleton_nonempty _) (by rintro _ rfl _ rfl; exact fun _ _ => Iff.rfl)
  let u := T.product.point
  refine ⟨⟨_,T.product.parts A.locus,T.product.relative,T.product.fiber u,
    T.product.preserves T.relative u,?_⟩⟩
  exact simplex_test T.description T.product (hm.widen (Nat.zero_le _)) hs u

end SharpPeriods.Etale
