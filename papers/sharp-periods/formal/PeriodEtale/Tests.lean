module

public import PeriodEtale.Mesh
public import PeriodTriangulation.Hardt

@[expose] public section

/-!
# Semialgebraic descriptions of individual open simplex images
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes Cycles Cycles.Transport.Flags Stokes.Description Triangulating Volumes

open scoped Classical
variable {m k N j : ℕ} {B G : Set (RealSpace m)}

theorem support_test (L : Finset (Fin k)) : Described (fun z : RealSpace k => support z = L) := by
  have hi (i : Fin k) : Described (fun z : RealSpace k => z i ≠ 0 ↔ i ∈ L) := by
    have h := (Poly.var i).eqv (Poly.const 0)
    by_cases hx : i ∈ L
    · exact h.neg.of_iff (by simp [hx])
    · exact h.of_iff (by simp [hx])
  exact (Described.all hi).of_iff fun _ => by simp only [Finset.ext_iff,mem_support]

def idFrame (m : ℕ) : Frame (RealSpace m) m :=
  ⟨ContinuousMap.id _,Topology.IsEmbedding.id⟩

def pairData (B G : Set (RealSpace m)) := Cycles.Transport.Bundle.mk
  (fun _ : RealSpace 0 => B) (fun _ => G)

variable {W : Set (RealSpace 0)} {C : Triangulating.Chart W m} (D : C.Description N j)
  (T : Trivialization (idFrame m) (pairData B G) C)

theorem coordinates (u : W) (y : B) (z : RealSpace C.dim) :
    D.test u.val (C.vector z) (pack y.val) ↔ z = ((T.fiber u).symm y).val := by
  let v := (T.fiber u).symm y
  have hr : T.run (u,v) = y.val := congrArg Subtype.val ((T.fiber u).apply_symm_apply y)
  have he : C.map (u,T.lift v) = pack y.val := by
    change T.raw (u,v) = _
    rw [← T.run_raw,hr]
    rfl
  rw [D.computes]
  constructor
  · rintro ⟨hz,hy⟩
    have hv : (⟨C.vector z,hz⟩ : C.shape) = T.lift v :=
      congrArg Prod.snd (C.inj (u,⟨C.vector z,hz⟩) (u,T.lift v) rfl (hy.trans he.symm))
    have hh := congrArg (fun s : C.shape => C.tuple s.val) hv
    simpa only [Trivialization.lift,Triangulating.Chart.tuple_vector] using hh
  · rintro rfl
    exact ⟨(T.lift v).prop,he⟩

theorem coordinate_test (hm : Cycles.Size.Fits N j m) (u : W) :
    Described (fun s : RealSpace (m+C.dim) =>
      D.test u.val (C.vector (suffix s)) (pack (initial s))) := by
  have h := (D.widen (Nat.le_succ j)).pull_pack (t := fun _ => u.val)
    (x := fun s => C.vector (suffix s))
    (Tests.of_rep (fun i => Rep.const _ _)) (fun i => Rep.coordinate (Copy.right m C.dim) (C.number i))
    ((Copy.left m C.dim).poly le_rfl) (hm.widen (by omega)) (fits_add hm D.size)
  exact ⟨_,h⟩

include D in
theorem simplex_test (hm : Cycles.Size.Fits N j m) (hs : Described (· ∈ B))
    (u : W) (L : Finset (Fin C.dim)) :
    Described (fun y => ∃ h : y ∈ B, support ((T.fiber u).symm ⟨y,h⟩).val = L) := by
  have he := (coordinate_test D hm u).both
    ((support_test L).pull (Tuple.copy (Copy.right m C.dim)))
  have ht : Described (fun y : RealSpace m => ∃ z : RealSpace C.dim,
      D.test u.val (C.vector z) (pack y) ∧ support z = L) := by
    obtain ⟨d,hd⟩ := he
    refine ⟨Tests.projectCost (m+C.dim) d,?_⟩
    simpa only [mem_ofPred_eq,initial_append,suffix_append] using Tests.exBlock hd
  refine (hs.both ht).of_iff fun y => ?_
  constructor
  · rintro ⟨hy,z,h₁,h₂⟩
    rw [(coordinates D T u ⟨y,hy⟩ z).mp h₁] at h₂
    exact ⟨hy,h₂⟩
  · rintro ⟨hy,he'⟩
    exact ⟨hy,_,(coordinates D T u ⟨y,hy⟩ _).mpr rfl,he'⟩

end SharpPeriods.Etale
