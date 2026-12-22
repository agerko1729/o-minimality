import LeafSources

/-!
# Projection walls

A full intersection already has local sheets and constant rank labels.
Regard it as a patch with no further equations to use the existing
projection alternatives. Lift relatively open strata to compact sources
with the same distance function as in
`SharpPfaffian.Geometry.LiftedPatch` and `RelativeWalls`.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Rolle

open LN Filtration Presentation Extension Set Filter Function Module
open scoped Topology

open Triangular (margin lift lifted_lipschitz init_lift padding padded wallFormat wallExponent startFormat
  atSource_le LiftedStrata liftIndex)
variable {m n F D : ℕ} {A : Assignment} {W : Set (RealSpace m)}

theorem free_last (P : System W) :
    (P.product (System.free 1)).locus (m+1) = Fin.init ⁻¹' P.locus m := by
  rw [P.product_locus,System.free_locus]
  ext z
  exact and_iff_left (mem_univ _)

namespace Stratum

variable {P : System W} (T : Stratum P)

private theorem free_plane (p : RealSpace m → CoordinateRanks.Plane m) (j) (x) :
    (Triangular.Model.free m).plane p j x = p x := by
  ext v; simp [Triangular.Model.mem_plane,Triangular.Model.free]

def resolved : Triangular.Patch (Triangular.Model.free m) where
  source := T.carrier m
  plane := P.plane T.plane m
  subset := subset_univ _
  charts := fun _ hx => T.sheets le_rfl hx
  labels j _ x hx y hy := by
    rw [free_plane,free_plane]
    exact T.labels m le_rfl x hx.1 y hy.1

theorem resolved_eq : T.resolved.carrier m = T.carrier m := by
  unfold Triangular.Patch.carrier
  rw [Triangular.Model.locus_all]
  ext x; exact and_iff_left rfl

theorem lifted_patch {K : Compact m} (hk : (K : Set (RealSpace m)) ⊆ W)
    (ht : T.source ⊆ K) {u q : ℕ → ℕ} (hm : m+m ≤ F) (hr : Kernels A P F D)
    (hc : Cost A m T.source (u F) ((D+2)^q F)) (hl : IsLocallyClosed T.source) :
    ∃ (f : RealSpace m → ℝ) (S : Compact (m+1)), LipschitzWith 1 f ∧
      sources (RelativeBlocks A) (m+1) (S : Set (RealSpace (m+1))) (padded u F) ((D+2)^padded q F) ∧
      patch S (fun z => z (Fin.last m)) = lift f '' T.carrier m := by
  obtain ⟨v⟩ := margin (by omega : m ≤ u F+F) (hc.enlarge (Nat.le_add_right _ _) le_rfl) hl
  let f := v.f
  let B := closure T.source
  have hB : B ⊆ K := closure_minimal ht K.isCompact.isClosed
  have hBk := K.isCompact.of_isClosed_subset isClosed_closure hB
  let Y := lift f '' B
  have hY : IsCompact Y := hBk.image (lifted_lipschitz v.lip).continuous
  have hW : Y ⊆ joinSet W univ := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,mem_univ _⟩
    change Fin.init (lift f x) ∈ W
    rw [init_lift]
    exact hk (hB hx)
  let Q := P.product (System.free 1)
  let S : Compact (m+1) := ⟨Y ∩ Q.locus (m+1),Q.compact _ hY hW⟩
  let H := u F + F + 4*m + 4
  let c := D + 5*(D+2)^q F + 30*m + 34
  have hk' : Kernels A Q H c :=
    (((hr.copies hm).product Copies.free).kernels).mono (by unfold H; omega) (by unfold c; omega)
  have hY' : Cost A (m+1) Y H c := v.cost.enlarge le_rfl (by unfold c; omega)
  have hs := relative_source Q (by unfold H; omega) hY hW hY' hk'
  have hp := padding q F D
  refine ⟨f,S,v.lip,sources_mono hs (by unfold H padded; omega) (by unfold c; omega),?_⟩
  change (Y ∩ (P.product (System.free 1)).locus (m+1)) ∩ _ = _
  rw [free_last]
  ext z
  constructor
  · rintro ⟨⟨⟨x,hx,rfl⟩,hx'⟩,hp⟩
    have hf : 0 < f x := by simpa [lift] using hp
    have ht : x ∈ T.source := (Set.ext_iff.mp v.pos _).mpr ⟨hx,hf⟩
    exact ⟨x,⟨ht,by simpa only [mem_preimage,init_lift] using hx'⟩,rfl⟩
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    have hf := (Set.ext_iff.mp v.pos _).mp hx
    exact ⟨⟨mem_image_of_mem _ hf.1,by simpa only [mem_preimage,init_lift] using hx'⟩,
      by simpa [lift] using hf.2⟩

end Stratum

variable {u q : ℕ → ℕ}

theorem BaseGeometry.lifted (h : BaseGeometry A u q) :
    LiftedStrata (RelativeBlocks A) (wallFormat u) (wallExponent q) := by
  classical
  intro n m F D X hx e
  obtain ⟨W,P,K,d,hd,hw,⟨hm,hr,hc⟩,he⟩ := source_model hx
  let G := startFormat F
  let H := wallFormat u F
  let M := (D+2)^wallExponent q F
  have hb : (d+2)^padded q G ≤ M := atSource_le _ hd
  have hp := padding q G d
  obtain ⟨s,hs,hK,hT⟩ := h _ G d _ P K hm hw hc hr
  have hi (T : Stratum P) (ht : T ∈ s) : T.source ⊆ K := by
    rw [hK]
    exact subset_iUnion₂_of_subset T ht subset_rfl
  have hsub (T : Stratum P) (ht : T ∈ s) : T.carrier m ⊆ X := by
    rw [he]; exact inter_subset_inter_left _ (hi T ht)
  let t := s.filter fun T => T.resolved.dimension m ≤ n
  have hwall (T : t) : ∃ Q : WallStratum (RelativeBlocks A) (liftIndex e) H M,
      Fin.init '' Q.carrier = T.val.carrier m := by
    obtain ⟨ht,hdim⟩ := Finset.mem_filter.mp T.prop
    obtain ⟨hl,hA⟩ := hT _ ht
    obtain ⟨f,S,hf,hS,he⟩ := T.val.lifted_patch hw (hi _ ht) hm hr hA hl
    rw [← T.val.resolved_eq] at he ⊢
    exact T.val.resolved.lifted_wall e hdim hf S (sources_mono hS le_rfl hb) (by omega) he
  choose Q hQ using hwall
  refine ⟨t.attach.image Q,Finset.card_image_le.trans ?_,?_,?_⟩
  · rw [Finset.card_attach]
    exact ((Finset.card_filter_le _ _).trans hs).trans (show (d+2)^q G ≤ M by omega)
  · intro Y hY
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hY
    rw [hQ]
    exact hsub _ (Finset.mem_filter.mp T.prop).1
  · intro z hz
    have hh : z ∈ (K : Set (RealSpace m)) ∩ P.locus m := he ▸ hz
    obtain ⟨T,ht,hz⟩ := mem_iUnion₂.mp (hK ▸ hh.1)
    have hz' : z ∈ T.carrier m := ⟨hz,hh.2⟩
    rcases lt_or_ge n (T.resolved.dimension m) with hd | hd
    · rw [← T.resolved_eq] at hz'
      exact .inl ((T.resolved.regular le_rfl e hd hz').mono (T.resolved_eq.subset.trans (hsub T ht)))
    · let Z : t := ⟨T,Finset.mem_filter.mpr ⟨ht,hd⟩⟩
      exact .inr ⟨Q Z,Finset.mem_image_of_mem _ (Finset.mem_attach t Z),by rw [hQ]; exact hz'⟩


end SharpLN.Rolle
