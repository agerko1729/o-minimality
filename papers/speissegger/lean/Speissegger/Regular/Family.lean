module

public import Speissegger.Regular.Regularity
public import Speissegger.Regular.Extraction
public import Hilbert16.Flags.Freezing.Generated
public import Hilbert16.Flags.FeedAtom

/-!
# Assembly of the coefficient tree

The leading positive labels release signed products on slower levels. Every
faster level has only the label zero. We use the Hilbert16 catalogue and tree
operations for finite algebra on the slower levels. The assembly follows the
pattern of Hilbert16.Flags.Freezing.Comparable, with a missing zero branch.
-/

@[expose] public section
noncomputable section

open Function Set Filter Topology
open Hilbert16 Hilbert16.Flags Hilbert16.Flags.Layout
open Transfer Generated
open scoped Classical
namespace Speissegger.Regular

variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {i r : Fin (n+1)} {M A B U p e : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {T : L.Moving m A B U p} {ord : β × ℂ → Y} {V : L.View bg J r}

namespace Reading
variable (P : Reading V) [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

structure Works (D : Tree n Y q) (hq : q ≤ n+1) : Prop where
  legal : D.Legal J
  fits : ∀ A, P.Safe A → L.FitsAll A bg J D hq
  joint : ∀ A, P.Safe A → L.JointAll A bg J D hq

structure Centered (D : Tree n Y q) (hq : q ≤ n+1) : Prop where
  clean : D.Clean
  center : D.centerValue = 0
  limit : ∀ A, P.Safe A → L.ConcentratesAll A bg J D hq

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma centered_zero (hq : q ≤ n+1) : P.Centered 0 hq :=
  ⟨Tree.clean_zero, Tree.center_zero, fun _ _ _ _ _ _ _ _ T _ _ _ => T.concentrates_zero _⟩

def Releases (M : ℝ) (j q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  (∀ x, V.Good x → P.row j x = D.root x) ∧ P.Works D hq ∧
  L.SideTree bg J D hq ∧ L.FreezingOnTree M bg J D hq ∧
  (∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K r) (height r) D.root)

lemma releases [l.NeBot] (hM : ∀ A ≥ M, P.Safe A) (j : ℕ) : P.Releases M j r.val r.isLt.le := by
  have ht : (prev r).val+1 = r.val := by
    have h : r.val ≠ 0 := fun he => V.nonzero (Fin.ext he)
    unfold prev; simp only; omega
  suffices P.Releases M j ((prev r).val+1) (prev r).isLt by simpa only [ht] using this
  obtain ⟨C,_,s,H,ha,hv⟩ := P.row_read j
  refine ⟨Tree.generated (prev r).isLt (V.book.gen s) H, hv, ⟨Tree.generated_legal _ _ ha, ?_, ?_⟩,
    SideTree.generated L bg _ _ ha,
    FreezingOnTree.generated (hM M le_rfl).1 _ _ (fun A hA => (hM A hA).2.2) ha, ?_⟩
  · intro A h β m _ B U p T ord K hK
    exact T.fits_generated _ _ h.1 h.2.2 hK.band (fun _ hy => ha _ (hK.subset hy))
  · intro A h β m _ B U p T ord K hK
    exact T.joint_generated _ _ h.1 h.2.2 hK.band (fun _ hy => ha _ (hK.subset hy))
  intro K hK hc
  have he : (prev r).val+1+1 ≤ n+1 := by rw [ht]; exact r.isLt
  have hh := side_child_generated (L := L) (bg := bg) he (V.book.gen s) (fun _ hy => ha _ (hK hy)) hc
  rwa [show top he = r from Fin.ext ht] at hh

def Carries (M : ℝ) (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  D.root = P.value ∧ L.SideTree bg J D hq ∧ L.FreezingOnTree M bg J D hq ∧
  P.Works D hq ∧ P.Centered D hq

variable (hM : ∀ A ≥ M, P.Safe A)
include hM

lemma carry_node {κ : Type} (S : Transfer.Index κ) (D : κ → Tree n Y i.val)
    (h₀ : r ≤ i) (hp : ∀ v, 0 ≤ S.rate v) (hw : ∀ v, P.Works (D v) i.isLt.le)
    (hc : P.Centered (S.next D 0) i.isLt.le)
    (hu : ∀ v, L.FreezingOnTree M bg J (D v) i.isLt.le)
    (hs : L.SideTree bg J (S.node D P.value) i.isLt)
    (hf : ∀ A, P.Safe A → L.FitsAll A bg J (S.node D P.value) i.isLt) :
    P.Carries M (i.val+1) i.isLt := by
  have hy : (S.node D P.value).centerValue = 0 := hc.center
  refine ⟨S.node D P.value, rfl, hs, FreezingOnTree.index _ (P.freezing_value hM h₀) hu,
    ⟨S.node_legal _ (fun v => (hw v).legal), hf, ?_⟩, ⟨⟨?_, hc.clean⟩, hy, ?_⟩⟩
  · intro A hs β m _ B U p T ord K hK
    refine ⟨(P.joint hK hs h₀).row, fun t => ?_⟩
    change T.JointRows ord (S.next D t) _
    unfold Index.next
    split
    · exact (hw _).joint A hs T hK
    exact T.joint_zero _
  · rintro t ⟨v,rfl⟩; exact hp v
  intro A hs β m _ B U p T ord K hK
  refine ⟨?_, hc.limit A hs T hK⟩
  intro k hk y hy' ho
  rw [hy]
  exact (P.near hK hs).mono_left ((hk.trans (T.annulus_zone _ _)).trans (T.zone_le h₀ 0))

variable [l.NeBot]

lemma carry_rate : P.Carries M (r.val+1) r.isLt := by
  choose D hd hw hsd hu hsub using P.releases hM
  have hp (j : ℕ) : 0 < P.S.rate j := mul_pos (P.s.pos j) P.rate
  have hn : 0 ∉ range P.S.rate := by rintro ⟨j,hj⟩; exact (hp j).ne' hj
  have he : P.S.next D 0 = 0 := dite_eq_right hn
  refine P.carry_node hM P.S D le_rfl (fun j => (hp j).le) hw ?_ hu ?_ ?_
  · rw [he]; exact P.centered_zero _
  · exact SideTree.index P.S (fun K hk hc => SideFit.index_surplus P.S D
      (fun v => hsub v K hk hc) (P.side_extract hd hk)) hsd
  intro A hs β m _ B U p T ord K hK
  exact T.fits_index P.S D hK.band hK.subset (fun v => (hw v).legal)
    (fun v => (hw v).fits A hs T hK) (P.regular hK hs le_rfl) (P.extract hd hK hs)

lemma carry_above (hi : r ≤ i) : P.Carries M (i.val+1) i.isLt := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact P.carry_rate hM
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have ht : (prev i).val+1 = i.val := by
      have h : i.val ≠ 0 := fun he => hz (Fin.ext he)
      unfold prev; simp only; omega
    have hr : P.Carries M i.val i.isLt.le := by simpa only [ht] using ih _ (prev_lt hz) (le_prev hi)
    obtain ⟨D,hd,hsd,hu,hw,hc⟩ := hr
    refine P.carry_node hM (Index.single 0) (fun _ => D) hi.le (fun _ => le_rfl)
      (fun _ => hw) ?_ (fun _ => hu) ?_ ?_
    · rw [show (Index.single 0).next (fun _ => D) 0 = D from (Index.single 0).next_rate _ ()]
      exact hc
    · exact SideTree.index _ (fun _ hk _ => SideFit.single_zero D hd (P.side_value hi.le hk)) (fun _ => hsd)
    intro A hs β m _ B U p T ord K hK
    refine T.fits_single hK.band hK.subset hw.legal (hw.fits A hs T hK) (P.regular hK hs hi.le) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]

theorem family : ∃ D : Tree n Y (n+1), D.root = P.value ∧ D.centerValue = 0 ∧
    L.Family bg J D ∧ L.SideTree bg J D le_rfl ∧ L.FreezingOnTree M bg J D le_rfl := by
  obtain ⟨D,hd,hsd,hu,hw,hc⟩ := P.carry_above hM (Fin.le_last r)
  refine ⟨D,hd,hc.center,⟨⟨hw.legal,P.safe.mono hw.fits⟩,hc.clean,P.safe.mono hc.limit,
    P.safe.mono hw.joint,?_⟩,hsd,hu⟩
  rw [hd]
  filter_upwards [P.safe] with A h
  intro β m _ B U p T ord K H
  exact (P.analytic H h).filter_mono (T.zone_le (Fin.le_last r) 0)

end Reading
end Speissegger.Regular
