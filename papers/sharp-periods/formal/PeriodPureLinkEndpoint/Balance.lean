module

public import PeriodPureLink

@[expose] public section

/-! # Balancing an endpoint class against the puncture periods -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkEndpoint
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

open PureMarks (W Space ReadsIn)

theorem liftAt {U:Set X}(l:IsOpen U){y:PureGerms.Part U}{q r:Raw X n}
    (e:At y (raw U q) (raw U r)):At (y:X) q r:=by
  obtain ⟨T,h,k⟩:=e
  refine ⟨_,l.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h,fun σ t=>?_⟩
  have j:σ∈within U n:=fun z=>by obtain ⟨a,_,p⟩:=t z;rw [←p];exact a.prop
  apply k (lift σ j)
  intro z
  obtain ⟨a,u,p⟩:=t z
  exact (show a=lift σ j z from Subtype.ext p) ▸ u

theorem completeIn {U:Set X}{q:Raw X (n+1)}(l:IsOpen U)(h:∀x∈U,At x (diff q) 0):
    ∃r,In U r∧∀x∈U,At x r q:=by
  have k (x:PureGerms.Part U):At x (diff (raw U q)) 0:=(h _ x.prop).pull (i U)
  obtain ⟨r,j,s⟩:=complete k
  refine ⟨up r,In.iff.mpr (by rw [raw_up];exact j),fun x hx=>liftAt l (y:=⟨x,hx⟩) ?_⟩
  rw [raw_up];exact s _

theorem coincideIn {U:Set X}(h:In U f)(k:In U g)(l:∀x∈U,At x f g):EqIn U f g:=
  PureHigher.eq_iff.mpr (coincide (In.iff.mp h) (In.iff.mp k) (fun x=>(l _ x.prop).pull (i U)))

def Constant (D:Set X)(a:X→ℂ):=∀x∈D,∀ᶠy in 𝓝 x,a y=a x
theorem Constant.vanish (h:Constant D a):Vanish D (delta a):=by
  intro x hx
  refine ⟨_,h x hx,fun σ t=>?_⟩
  exact sub_eq_zero.mpr ((t (.single 1)).trans (t (.single 0)).symm)

theorem adjust (S:System A M)(a:X→ℂ):∃b,Constant M b ∧ ∀x∈M,b x=a x:=by
  obtain ⟨b,t,_⟩:=patch S (fun x _=>a x)
  have k (x:X)(m:x∈M):b x=a x:=(t ⟨x,m⟩).eq_of_nhds
  exact ⟨b,fun x hx=>(t ⟨x,hx⟩).mono fun _ e=>e.trans (k x hx).symm,k⟩

theorem change (h:R (delta a) u)(t:∀x∈D,b x=a x):R (delta b) u:=by
  have k:R (D:=D) (delta b-delta a) 0:=exact_rel.mpr ⟨b-a,fun _ m=>sub_eq_zero.mpr (t _ m),funext fun _=>sub_sub_sub_comm ..⟩
  simpa only [zero_add,sub_add_cancel] using k.add h

end SharpPeriods.PureLinkEndpoint
end

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkEndpoint
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

open PureMarks (W Space ReadsIn)

variable [T2Space X] [CompactSpace X]{v:Open (M:Set X)}{u:Rel (M:Set X)}

theorem balance {p:Raw X 1}(l:Constant M a)(k:ReadsIn M g v)
    (h:∀x,At x (diff p) (B (delta a) g)):∑x:M,a x*S.periods v x=0:=by
  let b:=p-base a g
  have e:In (W M) g:=In.iff.mpr k.closed
  have w (x:X)(m:x∈W M):At x (diff b) 0:=by
    have y:At x (diff (base a g)) (B (delta a) g):=⟨_,(PureMarks.opens M).mem_nhds m,baseIn e⟩
    simpa only [b,PureHigher.sub,sub_self] using (h x).sub y
  obtain ⟨q,s,y⟩:=completeIn (PureMarks.opens M) w
  obtain ⟨t,c⟩:=exists_class (In.iff.mp s)
  have r (x:M):S.periods t x=-(a x*S.periods v x):=by
    obtain ⟨U,u,j⟩:=(h x).trans ((l.vanish x x.prop).product g)
    obtain ⟨d,m⟩:=PureMarks.small A x (inter_mem ((S.c x).open_target.mem_nhds (S.patch x).mem)
      (inter_mem u (l x x.prop)))
    have z:d.toDisk.full⊆(S.d x).full:=fun _ b=>(m b).1
    have i:d.toDisk.U⊆W M:=(d.restrict (S.patch x) z).trans (S.punctures x)
    have p':In d.toDisk.full p:=fun σ o=>j _ fun v=>(m (o v)).2.1
    obtain ⟨a',h'⟩:=PureDisk.primitive (by rw [d.toDisk.source];exact convex_ball _ _) d.toDisk.src p'
    have hp:d.toDisk.read p=0:=d.toDisk.trivial (a:=a') fun σ o=>h' σ fun v=>(o v).1
    let f:=p-a x • g
    have f':In d.toDisk.U f:=by
      intro σ o
      have y':diff (a x • g) σ=0:=by
        rw [three]
        have l':=e σ (fun v=>i (o v))
        rw [three] at l'
        simp only [Pi.smul_apply,smul_eq_mul]
        linear_combination a x*l'
      rw [show diff f=diff p-diff (a x • g) from PureHigher.sub _ _,Pi.sub_apply,p' _ (fun v=>(o v).1),y',sub_zero]
    have f'' (v:X)(r:v∈d.toDisk.U):At v q f:=by
      refine (y _ (i r)).trans ⟨_,d.c.open_target.mem_nhds r.1,fun σ t=>?_⟩
      change p σ-a (atV σ 0)*g σ=p σ-a x*g σ
      rw [show a (atV σ 0)=a x from (m (t (.single 0))).2.2]
    have eq:=coincideIn (s.mono i) f' f''
    have eq':d.toDisk.read q=d.toDisk.read f:=by
      have b (j):=eq (d.toDisk.edge j) (fun z=>d.toDisk.mem j (d.toDisk.inside j z))
      exact congrArg₂ (·-·) (b true) (b false)
    rw [S.eval c,S.eval k,←d.nested (S.patch x) z (s.mono (S.punctures x)),
      ←d.nested (S.patch x) z (e.mono (S.punctures x)),eq']
    unfold f;rw [map_sub,map_smul,hp,zero_sub,smul_eq_mul]
  have j:=PureResidues.total S t
  simpa only [r,Finset.sum_neg_distrib,neg_eq_zero] using j

end SharpPeriods.PureLinkEndpoint
