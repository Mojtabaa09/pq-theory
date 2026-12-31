-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/-! #5879 shrink: exact value of #1182 game, deps `Nr`/`Nrt`. -/
open OracleComp OracleSpec ENNReal Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open B_d4737b8825b553398344a183d13bb1dd84d5a7ebda134a07d62ddc44a5f05c8e B_657d404a17af11ea9d7df5b3fa517b37bf670b06466b68c99d67df09554f54f7
local notation "ℓ"=>lazyRandomPermutationOracles
local notation "R"=>RandomPermutationOracles
local notation "EN"=>ℝ≥0∞
local notation "ε"=>(2:EN)⁻¹
local notation "U"=>uniformAvoiding
local notation "sq"=>simulateQ
local notation "pe"=>prEvent
local notation "qc"=>QueryCostAtMost
local notation "pc"=>permutationCallCost
local notation "KS"=>KeccakState
local notation "Dg"=>Digest256
local notation "PC"=>ProbComp
local notation "OC"=>OracleComp
local notation "LU"=>List UInt8
local notation "W"=>runWithRandomPermutation
local notation "sup"=>support
namespace Nr2
open Nr
theorem ment2 {σ:Type} (D:PC σ) (k:ℕ)
  (hk:∀m,Pr{let v←D}[v=m]≤ε^k) (g g':σ→KS) (P:Prop)
  (hg:∀m m',m∈sup D→m'∈sup D→g m=g m'→m=m')
  (hg':∀m m',m∈sup D→m'∈sup D→g' m=g' m'→m=m')
  (hc:P→∀m m',m∈sup D→m'∈sup D→g m=g' m'→m=m')
  (l:List KS):
  Pr{let m←D}[g m∈l∨(P∧g' m∈l)]≤(l.length:EN)*ε^k:=by
 induction l with
 | nil=>
  rw [prEvent_eq_zero_of_forall_mem_support D _ fun _ _ h=>by simp at h]
  exact zero_le
 | cons e l ih=>
  have h1:Pr{let m←D}[g m=e∨(P∧g' m=e)]≤ε^k:=by
   by_cases hex:∃m0∈sup D,g m0=e∨(P∧g' m0=e)
   · obtain ⟨m0,hm0,he⟩:=hex
    refine (prEvent_mono_of_support D _ (·=m0) fun m hm h=>?_).trans (hk m0)
    rcases h with h | ⟨hP,h⟩
    · rcases he with he | ⟨hP',he⟩
     · exact hg m m0 hm hm0 (h.trans he.symm)
     · exact hc hP' m m0 hm hm0 (h.trans he.symm)
    · rcases he with he | ⟨_,he⟩
     · exact (hc hP m0 m hm0 hm (he.trans h.symm)).symm
     · exact hg' m m0 hm hm0 (h.trans he.symm)
   · rw [prEvent_eq_zero_of_forall_mem_support D _ fun m hm h=>hex ⟨m,hm,h⟩]
    exact zero_le
  calc Pr{let m←D}[g m∈e::l∨(P∧g' m∈e::l)]
    ≤Pr{let m←D}[(g m=e∨(P∧g' m=e))∨(g m∈l∨(P∧g' m∈l))]:=
     prEvent_mono_of_support D _ _ fun m _ h=>by
      simp only [List.mem_cons] at h; tauto
   _≤Pr{let m←D}[g m=e∨(P∧g' m=e)]+Pr{let m←D}[g m∈l∨(P∧g' m∈l)]:=
     prEvent_or_le D _ _
   _≤ε^k+(l.length:EN)*ε^k:=add_le_add h1 ih
   _=((e::l).length:EN)*ε^k:=by
     rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
theorem mid2 {α γ σ:Type} (w:α→Dg→OC R γ)
  (D:PC σ) (x:α→σ→KS) (x':γ→σ→KS) (ok:α→γ→Prop)
  (K₂:ℕ) (hsep:∀a c m,m∈sup D→ok a c→x' c m≠x a m)
  (hpost:∀a d,qc (w a d) pc K₂)
  (a:α) (m:σ) (hm:m∈sup D) (E:PermutationEdges KS):
  pe ((ℓ (Sum.inr (.forward (x a m)))).run E>>=fun q=>
    (fun r=>ok a r.1∧x' r.1 m∈r.2.map Prod.fst)<$>
     (sq ℓ (w a (dig q.1))).run q.2)≤
   pe (U (E.map Prod.snd)>>=fun y=>
    (fun r=>(x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst))∨
      y∈r.2.map Prod.snd)<$>
     (sq ℓ (w a (dig y))).run E):=by
 cases hl:forwardLookup E (x a m) with
 | some _=>
  have h1:pe (U (E.map Prod.snd)>>=fun y=>
    (fun r=>(x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst))∨
      y∈r.2.map Prod.snd)<$>
     (sq ℓ (w a (dig y))).run E)=1:=
   n3_bind_one _ _ fun y _=>prEvent_eq_one_of_forall_mem_support _ _ fun r hr=>by
    obtain ⟨N,hr2,_⟩:=n3_run_supp _ K₂ E (hpost a (dig y)) r hr
    rw [hr2,List.map_append]
    exact Or.inl (Or.inl (List.mem_append_right _ (n3_fl_mem hl)))
  rw [h1]
  exact prEvent_le_one _
 | none=>
  rw [n3_run_fwd_none hl,bind_map_left]
  refine prEvent_bind_mono_of_support _ _ _ fun u _=>?_
  refine (n3_post (w a (dig u)) (x a m) u E
   (fun r=>ok a r.1∧x' r.1 m∈r.2.map Prod.fst)).trans
   (prEvent_mono_of_support _ _ _ fun r _ h=>?_)
  rcases h with ⟨hok,hmem⟩ | hb
  · rcases (n3f_fst _ _ _ _ _).1 hmem with he | he
   · exact absurd he (hsep a r.1 m hm hok)
   · exact Or.inl (Or.inr ⟨hok,he⟩)
  · rcases hb with hb | hb
   · exact Or.inl (Or.inl hb)
   · exact Or.inr hb
theorem bad2 {α γ σ:Type} (w:α→Dg→OC R γ)
  (D:PC σ) (x:α→σ→KS) (x':γ→σ→KS) (ok:α→γ→Prop) (k K₁ K₂:ℕ)
  (hk:∀m,Pr{let v←D}[v=m]≤ε^k)
  (hx:∀a m m',m∈sup D→m'∈sup D→x a m=x a m'→m=m')
  (hx':∀c m m',m∈sup D→m'∈sup D→x' c m=x' c m'→m=m')
  (hc:∀a c m m',m∈sup D→m'∈sup D→ok a c→x a m=x' c m'→m=m')
  (hpost:∀a d,qc (w a d) pc K₂)
  (hT:K₁+K₂+2≤2^64)
  (a:α) (E:PermutationEdges KS) (hE:E.length≤K₁):
  pe (D>>=fun m=>U (E.map Prod.snd)>>=fun y=>
    (fun r=>(x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst))∨
      y∈r.2.map Prod.snd)<$>
     (sq ℓ (w a (dig y))).run E)≤
   ((K₁+K₂:ℕ):EN)*ε^k+(K₂:EN)*ε^256:=by
 have hor:∀m y,pe ((fun r=>(x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst))∨
    y∈r.2.map Prod.snd)<$>
     (sq ℓ (w a (dig y))).run E)≤
   pe ((fun r=>x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst))<$>
     (sq ℓ (w a (dig y))).run E)+
   pe ((fun r=>y∈r.2.map Prod.snd)<$>
     (sq ℓ (w a (dig y))).run E):=fun m y=>
  prEvent_or_le ((sq ℓ (w a (dig y))).run E)
   (fun r=>x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst))
   (fun r=>y∈r.2.map Prod.snd)
 refine (n3_bind_le_add D _
  (fun m=>U (E.map Prod.snd)>>=fun y=>
   (fun r=>x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst))<$>
    (sq ℓ (w a (dig y))).run E)
  (fun _=>U (E.map Prod.snd)>>=fun y=>
   (fun r=>y∈r.2.map Prod.snd)<$>
    (sq ℓ (w a (dig y))).run E)
  fun m _=>n3_bind_le_add (U (E.map Prod.snd)) _ _ _
   fun y _=>hor m y).trans (add_le_add ?_ ?_)
 · calc pe (D>>=fun m=>U (E.map Prod.snd)>>=fun y=>
     (fun r=>x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst))<$>
      (sq ℓ (w a (dig y))).run E)
    =pe (D>>=fun m=>
     (fun r=>x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst))<$>
      (U (E.map Prod.snd)>>=fun y=>
       (sq ℓ (w a (dig y))).run E)):=by
     simp only [map_bind]
   _≤_:=n3_swap_le _ _ _ _ fun r hr=>by
     rw [mem_support_bind_iff] at hr
     obtain ⟨y,_,hr⟩:=hr
     obtain ⟨N,hr2,hN⟩:=n3_run_supp _ K₂ E (hpost a (dig y)) r hr
     have hlen:(r.2.map Prod.fst).length≤K₁+K₂:=by
      rw [List.length_map,hr2,List.length_append]
      omega
     calc Pr{let m←D}[x a m∈r.2.map Prod.fst∨(ok a r.1∧x' r.1 m∈r.2.map Prod.fst)]
       ≤((r.2.map Prod.fst).length:EN)*ε^k:=
        ment2 D k hk (x a) (x' r.1) (ok a r.1) (hx a) (hx' r.1)
         (fun hP m m' hm hm' h=>hc a r.1 m m' hm hm' hP h) _
      _≤_:=by
        gcongr
 · rw [OracleComp.prEvent_bind_const]
  have hcard:Fintype.card (Fin 4→UInt64)=2^256:=by
   rw [Fintype.card_fun,Fintype.card_fin,← FinEnum.card_eq_fintypeCard,
    FinEnum.card_UInt64,← pow_mul]
  have hE64:E.length≤2^64:=by omega
  calc pe (U (E.map Prod.snd)>>=fun y=>
     (fun r=>y∈r.2.map Prod.snd)<$>
      (sq ℓ (w a (dig y))).run E)
    =pe (U (E.map Prod.snd)>>=fun y=>
     (fun r=>y∈r.2.map Prod.snd)<$>
      (fun d=>(sq ℓ (w a (n3g d))).run E)
       (fun i:Fin 4=>Keccak.lane y i)):=rfl
   _≤(Fintype.card (Fin 4→UInt64):EN)*
      ((K₂:EN) / ((2:EN)^1600 - (E.map Prod.snd).length)):=
     n3_fib (δ:=Fin 4→UInt64) (U (E.map Prod.snd))
      (fun y (i:Fin 4)=>Keccak.lane y i)
      (fun d=>(sq ℓ (w a (n3g d))).run E)
      (fun y r=>y∈r.2.map Prod.snd) _ fun d r hr=>by
      obtain ⟨N,hr2,hN⟩:=n3_run_supp _ K₂ E (hpost a (n3g d)) r hr
      have e:Pr{let y←U (E.map Prod.snd)}[y∈r.2.map Prod.snd]=
        Pr{let y←U (E.map Prod.snd)}[
         y∈(N.map Prod.snd++E.map Prod.snd).toFinset]:=
       prEvent_congr _ _ _ fun y=>by
        rw [List.mem_toFinset,hr2,List.map_append]
      show Pr{let y←U (E.map Prod.snd)}[y∈r.2.map Prod.snd]≤_
      rw [e,← n3_cardE]
      refine n3_avoid_ub _ _ _ ((n3_filt_app _ _).trans ?_) ?_
      · rw [List.length_map]
       exact hN
      · rw [n3_card,List.length_map]
       exact n3_lt _ 1600 hE64 (by norm_num)
   _≤_:=by
     rw [hcard,List.length_map]
     exact n3_epsy K₂ E.length hE64
theorem hide2 {α γ σ:Type} (pre:OC R α) (D:PC σ)
  (x:α→σ→KS) (w:α→Dg→OC R γ)
  (x':γ→σ→KS) (ok:α→γ→Prop) (tgt:γ→Dg) (k K₁ K₂:ℕ)
  (hk:∀m,Pr{let v←D}[v=m]≤ε^k)
  (hx:∀a m m',m∈sup D→m'∈sup D→x a m=x a m'→m=m')
  (hx':∀c m m',m∈sup D→m'∈sup D→x' c m=x' c m'→m=m')
  (hsep:∀a c m,m∈sup D→ok a c→x' c m≠x a m)
  (hc:∀a c m m',m∈sup D→m'∈sup D→ok a c→x a m=x' c m'→m=m')
  (hpre:qc pre pc K₁)
  (hpost:∀a d,qc (w a d) pc K₂)
  (hT:K₁+K₂+2≤2^64):
  Pr{let b←W (hideGame pre D x w x' ok tgt)}[b=true]≤
   ((K₁+K₂:ℕ):EN)*ε^k+
    ((K₂+2:ℕ):EN)*ε^256:=by
 rw [n3_game]
 calc pe ((sq ℓ pre).run []>>=fun p=>D>>=fun m=>
    (ℓ (Sum.inr (.forward (x p.1 m)))).run p.2>>=fun q=>
    (sq ℓ (w p.1 (dig q.1))).run q.2>>=fun r=>
    (fun s=>ok p.1 r.1∧dig s.1=tgt r.1)<$>
     (ℓ (Sum.inr (.forward (x' r.1 m)))).run r.2)
   ≤pe ((sq ℓ pre).run []>>=fun p=>D>>=fun m=>
    (ℓ (Sum.inr (.forward (x p.1 m)))).run p.2>>=fun q=>
    (fun r=>ok p.1 r.1∧x' r.1 m∈r.2.map Prod.fst)<$>
     (sq ℓ (w p.1 (dig q.1))).run q.2)+
     2*ε^256:=
    n3_bind_add _ _ _ _ fun p hp=>n3_bind_add _ _ _ _ fun m _=>
     n3_bind_add _ _ _ _ fun q hq=>n3_bind_split _ _ _ _ fun r hr hn=>by
      obtain ⟨N1,h1,l1⟩:=n3_run_supp pre K₁ [] hpre p hp
      obtain ⟨N2,h2,l2⟩:=n3_step_supp _ p.2 q hq
      obtain ⟨N3,h3,l3⟩:=n3_run_supp _ K₂ q.2 (hpost p.1 (dig q.1)) r hr
      rw [n3_pcc_inr] at l2
      have hlen:r.2.length≤2^64:=by
       rw [h3,List.length_append,h2,List.length_append,h1,List.length_append]
       simp only [List.length_nil]
       omega
      exact n3_last r.2 (x' r.1 m) (ok p.1 r.1) (tgt r.1) hlen hn
  _≤pe ((sq ℓ pre).run []>>=fun p=>D>>=fun m=>
    U (p.2.map Prod.snd)>>=fun y=>
    (fun r=>(x p.1 m∈r.2.map Prod.fst∨(ok p.1 r.1∧x' r.1 m∈r.2.map Prod.fst))∨
      y∈r.2.map Prod.snd)<$>
     (sq ℓ (w p.1 (dig y))).run p.2)+
     2*ε^256:=by
    gcongr ?_ + _
    exact prEvent_bind_mono_of_support _ _ _ fun p _=>
     prEvent_bind_mono_of_support _ _ _ fun m hm=>
      mid2 w D x x' ok K₂ hsep hpost p.1 m hm p.2
  _≤(((K₁+K₂:ℕ):EN)*ε^k+(K₂:EN)*ε^256)+
     2*ε^256:=by
    gcongr ?_ + _
    exact n3_bind_le _ _ _ fun p hp=>by
     obtain ⟨N1,h1,l1⟩:=n3_run_supp pre K₁ [] hpre p hp
     refine bad2 w D x x' ok k K₁ K₂ hk hx hx' hc hpost hT p.1 p.2 ?_
     rw [h1,List.append_nil]
     exact l1
  _=((K₁+K₂:ℕ):EN)*ε^k+
     ((K₂+2:ℕ):EN)*ε^256:=by
    push_cast; ring
variable {Seed PublicKey SecretKey Req Msg Sig Forgery Aux:Type}
theorem upper (B:Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
  (y:PublicKey→LU) (mr:Aux→Msg→Req) (tm:Dg→Msg)
  (mk:Msg→Sig→Forgery) (a:Aux) (D:PC (LU))
  (A:PublicKey→Sig × Dg→
   OC R (PublicKey × (Sig × Dg)))
  (n L k K S Q:ℕ) (hlen:∀pk,(y pk).length=n)
  (hinj:Function.Injective y) (hL:n+L≤135)
  (hD:∀M∈sup D,M.length≤L) (hk:∀M,Pr{let x←D}[x=M]≤ε^k)
  (hK:∀seed,qc (B.generateKeys seed) pc K)
  (hS:∀sk r,qc (B.sign sk r) pc S)
  (hA:∀pk s,qc (A pk s) pc Q)
  (hT:K+Q+S+2≤2^64):
  Pr{let b←W (nrGame B y mr tm mk a D A)}[b=true]≤
   ((K+S+Q:ℕ):EN)*ε^k+
    ((S+Q+2:ℕ):EN)*ε^256:=by
 have hlenM:∀ (p:PublicKey) M,M∈sup D→(y p++M).length≤135:=by
  intro p M hM
  rw [List.length_append,hlen]
  have:=hD M hM
  omega
 have hML:∀M,M∈sup D→M.length≤135:=fun M hM=>by
  have:=hD M hM
  omega
 refine le_trans (nr_le_hide' B y mr tm mk a D A n L hlen hL hD) ?_
 refine le_trans (hide2 (preN B) D (fun key M=>blk (y key.1++M))
  (postN B mr tm a A) (xN' y) okN tgtN k K (S+Q) hk ?_ ?_ ?_ ?_
  (nc_pre B K hK) (nc_post B mr tm a A S Q hS hA) (by omega)) ?_
 · intro key m m' hm hm' h
  exact List.append_cancel_left (blk_inj' (hlenM _ m hm) (hlenM _ m' hm') h)
 · intro c m m' hm hm' h
  rcases c with _ | c
  · exact blk_inj' (hML m hm) (hML m' hm') h
  · exact List.append_cancel_left (blk_inj' (hlenM _ m hm) (hlenM _ m' hm') h)
 · intro key c m hm hok h
  rcases c with _ | c
  · exact hok
  · have e:=blk_inj' (hlenM _ m hm) (hlenM _ m hm) h
   have e2:y c.1=y key.1:=by
    have h1:=congrArg (List.take n) e
    rwa [List.take_left' (hlen _),List.take_left' (hlen _)] at h1
   exact hok (hinj e2)
 · intro key c m m' hm hm' hok h
  rcases c with _ | c
  · exact hok.elim
  · have e:=blk_inj' (hlenM _ m hm) (hlenM _ m' hm') h
   exact (List.append_inj e (by rw [hlen,hlen])).2
 · rw [show K+(S+Q)=K+S+Q by omega,show S+Q+2=S+Q+2 from rfl]
theorem pn (M:LU) (d:Dg):
  ∀ (l:List (LU)) (hs:List Dg),Nrt.good M d l hs→M∉l→Nrt.pick l hs d=[]
 | [],[],_,_=>rfl
 | m::l,h::hs,⟨e,g⟩,hM=>by
  rw [Nrt.pick_cons]
  have hm:m≠M:=fun h'=>hM (h' ▸ List.mem_cons_self)
  have hd:h≠d:=fun h'=>hm (e.1 h')
  simp only [hd,↓reduceIte]
  exact pn M d l hs g fun h'=>hM (List.mem_cons_of_mem _ h')
theorem pg (M:LU) (d:Dg) (l:List (LU)) (hs:List Dg)
  (g:Nrt.good M d l hs) (hM:M∈l∨(M=[]∧[]∉l)):Nrt.pick l hs d=M:=by
 rcases hM with hM | ⟨rfl,h0⟩
 · exact Nrt.pick_good M d l hs g hM
 · exact pn [] d l hs g h0
theorem nw (S:List (LU)) (hS:S.Nodup) (hSL:∀m∈S,m.length≤134)
  (hT:S.length+1≤2^64) (M:LU) (hM:M.length≤134)
  (hMS:M∈S∨(M=[]∧[]∉S)):
  Pr{let z←((sq ℓ (keccak256With queryPermutation (Nrt.kb false++M))).run []>>=fun a_1=>
     (sq ℓ (Nrt.resign S false ((),a_1.1))).run a_1.2>>=fun a_2=>
     (sq ℓ (keccak256With queryPermutation (Nrt.kb a_2.1.1++M))).run a_2.2>>=fun a=>
     pure (Nr.cdec (a_2.1.1≠false∧a.1=a_2.1.2.2) && true,a.2))}[¬ z.1=true]≤
   S.length*(2*2⁻¹^256):=by
 rw [Nr.keccak_one' _ _ (Nrt.kb_len false M hM),simulateQ_map,StateT.run_map,Nr.n3_run_qp,
  Nr.n3_run_fwd_none rfl]
 delta Nrt.resign
 simp only [simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,bind_map_left,
  Functor.map_map,pure_bind,bind_assoc,map_bind]
 refine Nr.n3_bind_le _ _ _ fun y _=>(Nrt.bind_le_bad _ _ (fun r=>¬ Nrt.good M (Nr.dig y) S r.1)
  fun r hr=>?_).trans ?_
 · rw [pg M (Nr.dig y) S r.1 (not_not.1 hr) hMS]
  rw [Nr.keccak_one' _ _ (Nrt.kb_len _ M hM)]
  simp only [simulateQ_map,StateT.run_map,Nr.n3_run_qp,bind_map_left]
  refine Nrt.pe_zero _ fun b hb=>?_
  rw [mem_support_bind_iff] at hb
  obtain ⟨q,hq,hb⟩:=hb
  rw [Nr.n3_run_fwd_some (Nrt.fwd_rec _ _ q hq),pure_bind,map_pure,support_pure,
   Set.mem_singleton_iff] at hb
  rw [hb,not_not,Bool.and_true,Nr.n3_cdec]
  exact ⟨Bool.noConfusion,rfl⟩
 · exact Nrt.tests_bad false M hM y S _ hS hSL (Nrt.fl_hit _ _ _) (fun m hm hmM=>by
   simp only [Nr.n3_fl_cons,Nrt.blk_ne false false M m hM (hSL m hm) (Ne.symm hmM),↓reduceIte]; rfl)
   (by simp only [List.length_cons,List.length_nil]; omega)
theorem lower (D:PC (LU)) (S:List (LU)) (hS:S.Nodup)
  (hSL:∀m∈S,m.length≤134) (hD:∀M∈sup D,M.length≤134)
  (hT:S.length+1≤2^64) (h0:[]∉S):
  Pr{let M←D}[M∈S∨M=[]]≤Nrt.win D (Nrt.resign S)+S.length*(2*2⁻¹^256):=by
 have e1:W (Nr.nrGame Nrt.triv Nrt.kb (fun _ _=>()) id (fun _ _=>()) () D
   (Nrt.resign S))=Prod.fst<$>(sq ℓ (Nr.nrGame Nrt.triv Nrt.kb
    (fun _ _=>()) id (fun _ _=>()) () D (Nrt.resign S))).run []:=rfl
 delta Nrt.win
 rw [e1,Functor.map_map]
 delta Nr.nrGame
 simp only [Nrt.triv,simulateQ_bind,StateT.run_bind,Nr.n3_run_liftM,simulateQ_pure,StateT.run_pure,
  pure_bind,bind_map_left,map_bind]
 rw [map_eq_bind_pure_comp]
 refine Nr.n3_bind_add D _ _ _ fun M hM=>?_
 by_cases hMS:M∈S∨M=[]
 · simp only [Function.comp_apply,prEvent_pure_prop,hMS,↓reduceIte]
  have h:=nw S hS hSL hT M (hD M hM) (hMS.imp_right fun e=>⟨e,h0⟩)
  rw [prEvent_not_eq_one_sub] at h
  have h2:=tsub_le_iff_left.1 h
  simpa only [map_bind] using h2
 · simp only [Function.comp_apply,prEvent_pure_prop,hMS,↓reduceIte]
  exact zero_le
theorem result:
  (∀ {Seed PublicKey SecretKey Req Msg Sig Forgery Aux:Type}
   (B:Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
   (y:PublicKey→LU) (mr:Aux→Msg→Req) (tm:Dg→Msg)
   (mk:Msg→Sig→Forgery) (a:Aux) (D:PC (LU))
   (A:PublicKey→Sig × Dg→
    OC R (PublicKey × (Sig × Dg)))
   (n L k K S Q:ℕ),(∀pk,(y pk).length=n)→Function.Injective y→
   n+L≤135→(∀M∈sup D,M.length≤L)→
   (∀M,Pr{let x←D}[x=M]≤ε^k)→
   (∀seed,qc (B.generateKeys seed) pc K)→
   (∀sk r,qc (B.sign sk r) pc S)→
   (∀pk s,qc (A pk s) pc Q)→
   K+Q+S+2≤2^64→
   Pr{let b←W (Nr.nrGame B y mr tm mk a D A)}[b=true]≤
    ((K+S+Q:ℕ):EN)*ε^k+
     ((S+Q+2:ℕ):EN)*ε^256)∧
  (∀ (D:PC (LU)) (S:List (LU)) (k:ℕ),S.Nodup→
   (∀m∈S,m.length≤134)→[]∉S→(∀M∈sup D,M.length≤134)→
   (∀M,Pr{let x←D}[x=M]≤ε^k)→S.length+3≤2^64→
   ∃ (B:Scheme Unit Bool Unit Unit (Option Unit) Unit) (y:Bool→LU)
    (A:Bool→Unit × Dg→
     OC R (Bool × (Unit × Dg))),
    (∀pk s,qc (A pk s) pc (S.length+1))∧
    Pr{let M←D}[M∈S∨M=[]]≤
     Pr{let b←W (Nr.nrGame B y (fun _ _=>()) id (fun _ _=>()) () D A)}[b=true]+
      S.length*(2*ε^256)):=by
 refine ⟨fun B y mr tm mk a D A n L k K S Q h1 h2 h3 h4 h5 h6 h7 h8 h9=>
  upper B y mr tm mk a D A n L k K S Q h1 h2 h3 h4 h5 h6 h7 h8 h9,?_⟩
 intro D S k hS hSL h0 hD hk hT
 exact ⟨Nrt.triv,Nrt.kb,Nrt.resign S,(Nrt.result D S k hS hSL hD hk hT).1,
  lower D S hS hSL hD (by omega) h0⟩
end Nr2
