private def RD (z:(F × F)) (E:(Fin 4→F)):Prop :=
 E 0*z.1+E 1*z.2=0∧E 2*z.1+E 3*z.2=0
private def CD (z:(F × F)) (E:(Fin 4→F)):Prop :=
 z.1*E 0+z.2*E 2=0∧z.1*E 1+z.2*E 3=0
private theorem cc {a b:(Fin 4→F)} (ha3:a 3≠0)
   (hda:dt a=0) (hdb:dt b=0) (hdab:dt (a+b)=0) :
   (∃ z:(F × F),z≠0∧RD z a∧RD z b) ∨
   (∃ z:(F × F),z≠0∧CD z a∧CD z b):=by
 simp only [dt,Pi.add_apply] at hda hdb hdab
 have hP:a 3*b 0+a 0*b 3-a 1*b 2-a 2*b 1=0:=by
   linear_combination hdab-hda-hdb
 have huv:(a 2*b 3-a 3*b 2)*(a 1*b 3-a 3*b 1)=0:=by
   linear_combination -(a 3 ^ 2)*hdb+(a 3*b 3)*hP-(b 3 ^ 2)*hda
 rcases mul_eq_zero.mp huv with hu | hv
 · refine Or.inl ⟨(-a 3,a 2),by simp [ha3],⟨by linear_combination -hda,by ring⟩,
     ⟨?_,by linear_combination hu⟩⟩
   have h1:a 3*(b 0*-a 3+b 1*a 2)=0:=by
     linear_combination a 1*hu-a 3*hP+b 3*hda
   exact (mul_eq_zero.mp h1).resolve_left ha3
 · refine Or.inr ⟨(-a 3,a 1),by simp [ha3],⟨by linear_combination -hda,by ring⟩,
     ⟨?_,by linear_combination hv⟩⟩
   have h1:a 3*(-a 3*b 0+a 1*b 2)=0:=by
     linear_combination a 2*hv-a 3*hP+b 3*hda
   exact (mul_eq_zero.mp h1).resolve_left ha3
private theorem cl (hdt:∀ a b:F,dt (a•α+b•β)=0) :
   (∃ z:(F × F),z≠0∧RD z α∧RD z β) ∨
   (∃ z:(F × F),z≠0∧CD z α∧CD z β):=by
 have hα:dt α=0:=by simpa using hdt 1 0
 have hβ:dt β=0:=by simpa using hdt 0 1
 have hαβ:dt (α+β)=0:=by simpa using hdt 1 1
 by_cases h3:α 3≠0
 · exact cc h3 hα hβ hαβ
 by_cases h3':β 3≠0
 · rcases cc h3' hβ hα (by rw [add_comm]; exact hαβ) with
     ⟨z,hz,h1,h2⟩ | ⟨z,hz,h1,h2⟩
   · exact Or.inl ⟨z,hz,h2,h1⟩
   · exact Or.inr ⟨z,hz,h2,h1⟩
 by_cases h3'':(α+β) 3≠0
 · rcases cc h3'' hαβ hα (by
       have h:=hdt 2 1
       convert h using 2
       funext i; simp; ring) with ⟨z,hz,h1,h2⟩ | ⟨z,hz,h1,h2⟩
   · simp only [RD,Pi.add_apply] at h1 h2
     exact Or.inl ⟨z,hz,h2,⟨by linear_combination h1.1-h2.1,
       by linear_combination h1.2-h2.2⟩⟩
   · simp only [CD,Pi.add_apply] at h1 h2
     exact Or.inr ⟨z,hz,h2,⟨by linear_combination h1.1-h2.1,
       by linear_combination h1.2-h2.2⟩⟩
 · simp only [Pi.add_apply,ne_eq,not_not] at h3 h3' h3''
   simp only [dt,h3,h3',mul_zero,zero_sub] at hα hβ
   have hpol:α 1*β 2+β 1*α 2=0:=by
     have h:=hαβ
     simp only [dt,Pi.add_apply,h3,h3',add_zero,mul_zero,zero_sub] at h
     linear_combination -h+hα+hβ
   have key:(α 1=0∧β 1=0)∨(α 2=0∧β 2=0):=by
     have hα':α 1*α 2=0:=by linear_combination -hα
     have hβ':β 1*β 2=0:=by linear_combination -hβ
     rcases mul_eq_zero.mp hα' with h | h <;> rcases mul_eq_zero.mp hβ' with h' | h'
     · exact Or.inl ⟨h,h'⟩
     · rw [h,h'] at hpol; simp at hpol
       rcases hpol with h'' | h''
       · exact Or.inl ⟨h,h''⟩
       · exact Or.inr ⟨h'',h'⟩
     · rw [h,h'] at hpol; simp at hpol
       rcases hpol with h'' | h''
       · exact Or.inl ⟨h'',h'⟩
       · exact Or.inr ⟨h,h''⟩
     · exact Or.inr ⟨h,h'⟩
   rcases key with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact Or.inl ⟨(0,1),by simp,⟨by simp [RD,h1],by simp [RD,h3]⟩,
       ⟨by simp [RD,h2],by simp [RD,h3']⟩⟩
   · exact Or.inr ⟨(0,1),by simp,⟨by simp [CD,h1],by simp [CD,h3]⟩,
       ⟨by simp [CD,h2],by simp [CD,h3']⟩⟩
private def Φ (z:(F × F)) (E:(Fin 4→F)):(F × F) :=
 if z.1≠0 then (E 1 / z.1,E 3 / z.1) else (-E 0 / z.2,-E 2 / z.2)
private theorem Φ_add (z:(F × F)) (E E':(Fin 4→F)) :
   Φ z (E+E')=Φ z E+Φ z E':=by
 unfold Φ; split_ifs <;> apply Prod.ext <;> simp [Pi.add_apply,add_div,neg_add] <;> ring
private theorem Φ_smul (z:(F × F)) (s:F) (E:(Fin 4→F)) :
   Φ z (s•E)=s•Φ z E:=by
 unfold Φ; split_ifs <;> apply Prod.ext <;> simp only [Pi.smul_apply,smul_eq_mul,Prod.smul_fst,Prod.smul_snd] <;> ring
private theorem e0 {z:(F × F)} (hz:z≠0) {E:(Fin 4→F)}
   (hR:RD z E) (hΦ:Φ z E=0):E=0:=by
 have key:∀ {u v w:F},u*w+v*z.2=0→v=0→w≠0→u=0:=by
   intro u v w h hv hw; rw [hv] at h; simp at h; exact h.resolve_right hw
 unfold Φ at hΦ; split_ifs at hΦ with hz1
 · simp only [Prod.mk_eq_zero,div_eq_zero_iff] at hΦ
   have h1:E 1=0:=hΦ.1.resolve_right hz1
   have h3:E 3=0:=hΦ.2.resolve_right hz1
   funext i; fin_cases i <;> simp only [Pi.zero_apply]
   · exact key hR.1 h1 hz1
   · exact h1
   · exact key hR.2 h3 hz1
   · exact h3
 · have hz2:z.2≠0:=fun h => hz (Prod.ext (by simpa using hz1) (by simpa using h))
   simp only [Prod.mk_eq_zero,div_eq_zero_iff,neg_eq_zero] at hΦ
   have h0:E 0=0:=hΦ.1.resolve_right hz2
   have h2:E 2=0:=hΦ.2.resolve_right hz2
   funext i; fin_cases i <;> simp only [Pi.zero_apply]
   · exact h0
   · exact key (u:=E 1) (by linear_combination hR.1+(z.2-z.1)*h0) h0 hz2
   · exact h2
   · exact key (u:=E 3) (by linear_combination hR.2+(z.2-z.1)*h2) h2 hz2
private theorem gf {z:(F × F)} (hz:z≠0) {E:(Fin 4→F)} (hR:RD z E)
   (t1 t2 p p':F) :
   gv t1 t2 E p p'=(z.1*(1+t1*p)-z.2*p) *
     (p'*(Φ z E).1+(1+t2*p')*(Φ z E).2):=by
 unfold Φ; split_ifs with hz1
 · apply mul_left_cancel₀ hz1
   field_simp
   unfold gv
   linear_combination (p*p')*hR.1+(p*(1+t2*p'))*hR.2
 · have hz1':z.1=0:=by simpa using hz1
   have hz2:z.2≠0:=fun h => hz (Prod.ext (by simp [hz1']) (by simpa using h))
   have hE1:E 1=0:=by
     have:=hR.1; rw [hz1'] at this; simp at this
     exact this.resolve_right hz2
   have hE3:E 3=0:=by
     have:=hR.2; rw [hz1'] at this; simp at this
     exact this.resolve_right hz2
   field_simp
   unfold gv; rw [hz1',hE1,hE3]; ring
private theorem pd {Φ:((Fin 4→F))→(F × F)}
   (hadd:∀ E E',Φ (E+E')=Φ E+Φ E')
   (hsmul:∀ (s:F) E,Φ (s•E)=s•Φ E)
   (h0:∀ a b:F,Φ (a•α+b•β)=0→a•α+b•β=0)
   (hI:Ind α β)
   (hx:Function.Injective x) (θ':F) :
   (∀ k,(Φ (tab x α β k)).2≠0 ∨
     (Φ (tab x α β k)).1+θ'*(Φ (tab x α β k)).2≠0) ∧
   (∀ k j,k≠j →
     (Φ (tab x α β k)).1+θ'*(Φ (tab x α β k)).2≠0 ∨
     (Φ (tab x α β j)).1+θ'*(Φ (tab x α β j)).2≠0) ∧
   (∀ k j,k≠j →
     (Φ (tab x α β k)).1+θ'*(Φ (tab x α β k)).2≠0 →
     (Φ (tab x α β j)).1+θ'*(Φ (tab x α β j)).2≠0 →
     -(Φ (tab x α β k)).2 / ((Φ (tab x α β k)).1+θ'*(Φ (tab x α β k)).2) ≠
     -(Φ (tab x α β j)).2 / ((Φ (tab x α β j)).1+θ'*(Φ (tab x α β j)).2)):=by
 set A:Fin 4→(F × F):=fun k => Φ (tab x α β k) with hA
 have hΦn:∀ k,A k≠0:=by
   intro k hk
   have h1:(1:F)•α+(((x 0+x 1+x 2+x 3))-x k)•β=0 :=
     h0 1 _ (by simpa [hA,tab] using hk)
   exact one_ne_zero (hI 1 _ h1).1
 have prop:∀ {k j:Fin 4} {s:F},k≠j →
     A k=s•A j→False:=by
   intro k j s hkj hs
   have e:(1-s)•α +
       ((((x 0+x 1+x 2+x 3))-x k)-s*(((x 0+x 1+x 2+x 3))-x j))•β =
       tab x α β k+(-s)•tab x α β j:=by
     funext i; simp [tab,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
   have hΦ:Φ ((1-s)•α +
       ((((x 0+x 1+x 2+x 3))-x k)-s*(((x 0+x 1+x 2+x 3))-x j))•β)=0:=by
     rw [e,hadd,hsmul,show Φ (tab x α β k)=s•Φ (tab x α β j) from hs]; simp [neg_smul]
   have h0':=h0 _ _ hΦ
   rw [e] at h0'
   exact tab_not_prop hx hI (Ne.symm hkj) s (by
     have:tab x α β k=s•tab x α β j:=by
       rw [← sub_eq_zero]; simpa [sub_eq_add_neg] using h0'
     exact this)
 have key:∀ {k j:Fin 4},k≠j→(A j).2≠0 →
     (A k).2*(A j).1=(A j).2*(A k).1→False:=by
   intro k j hkj hv hd
   refine prop hkj (s:=(A k).2 / (A j).2) ?_
   refine Prod.ext ?_ ?_
   · simp only [Prod.smul_fst,smul_eq_mul]
     rw [div_mul_eq_mul_div,eq_div_iff hv]
     linear_combination -hd
   · simp only [Prod.smul_snd,smul_eq_mul]
     exact (div_mul_cancel₀ _ hv).symm
 refine ⟨fun k => ?_,fun k j hkj => ?_,fun k j hkj hk hj hr => ?_⟩
 · by_contra hco
   push Not at hco
   apply hΦn k
   refine Prod.ext ?_ hco.1
   simp only [Prod.fst_zero]
   linear_combination hco.2-θ'*hco.1
 · by_contra hco
   push Not at hco
   obtain ⟨hk,hj⟩:=hco
   have hv:(A j).2≠0:=by
     intro h2
     apply hΦn j
     refine Prod.ext ?_ h2
     simp only [Prod.fst_zero]
     linear_combination hj-θ'*h2
   exact key hkj hv (by linear_combination (A k).2*hj-(A j).2*hk)
 · have hd:(A k).2*(A j).1 =
       (A j).2*(A k).1:=by
     have h:=(div_eq_div_iff hk hj).mp hr
     linear_combination -h
   by_cases hv:(A j).2≠0
   · exact key hkj hv hd
   · have hv1:(A j).1≠0:=by
       intro h1
       apply hΦn j
       exact Prod.ext h1 (by simpa using hv)
     have hk2:(A k).2=0:=by
       rw [show (A j).2=0 by simpa using hv] at hd
       simp at hd
       exact hd.resolve_right hv1
     refine prop hkj (s:=(A k).1 / (A j).1) ?_
     refine Prod.ext ?_ ?_
     · simp only [Prod.smul_fst,smul_eq_mul]
       exact (div_mul_cancel₀ _ hv1).symm
     · simp only [Prod.smul_snd,smul_eq_mul,hk2,mul_zero,
         show (A j).2=0 by simpa using hv]
private def ev (P:(F × F)) (t:F):F:=P.1+P.2*t
private theorem fam {h:F→F} {L:Fin 4→F→F} {A B:F}
   {Ak Bk:(Fin 4→F)} (hq:4≤Fintype.card F) (hx:Function.Injective x)
   (hh:∀ p,h p=A+B*p) (hAB:A≠0∨B≠0)
   (hL:∀ k p,L k p=Ak k+Bk k*p) (hL0:∀ k,Ak k≠0∨Bk k≠0)
   (hmiss:∀ k j,k≠j→Bk k≠0∨Bk j≠0)
   (hdist:∀ k j,k≠j→Bk k≠0→Bk j≠0→-Ak k / Bk k≠-Ak j / Bk j) :
   ∃ T:Finset (((F × F)) × ((F × F))),
     (∀ ℓ∈T,∃ m n,m≠n∧h (ev ℓ.1 (x m))*L n (ev ℓ.2 (x m))=0 ∧
       h (ev ℓ.1 (x n))*L m (ev ℓ.2 (x n))=0) ∧
     (if B≠0 then 10*(Fintype.card F:ℤ) ^ 2-15*Fintype.card F+6
      else 3*(Fintype.card F:ℤ) ^ 2)≤(#T:ℤ):=by
 classical
 set q:=Fintype.card F with hqd
 set r:(Fin 4→F):=fun k => -Ak k / Bk k with hrd
 have hLr:∀ k,Bk k≠0→L k (r k)=0:=by
   intro k hk; rw [hL k]; show Ak k+Bk k*(-Ak k / Bk k)=0; field_simp; ring
 have hS:3≤#(univ.filter fun k:Fin 4 => Bk k≠0):=by
   have hcomp:#(univ.filter fun k:Fin 4 => ¬ Bk k≠0)≤1:=by
     rw [card_le_one]
     intro a ha b hb
     simp only [mem_filter,mem_univ,true_and,not_not] at ha hb
     by_contra hab
     rcases hmiss a b hab with h | h <;> simp [ha,hb] at h
   have hsu:=card_filter_add_card_filter_not (s:=univ) (fun k:Fin 4 => Bk k≠0)
   simp only [card_univ,Fintype.card_fin] at hsu; omega
 obtain ⟨T3,hT3sub,hT3card⟩:=exists_subset_card_eq hS
 obtain ⟨k1,k2,k3,h12,h13,h23,rfl⟩:=card_eq_three.mp hT3card
 have hkB:∀ k∈({k1,k2,k3}:Finset (Fin 4)),Bk k≠0:=by
   intro k hk
   have:=hT3sub hk
   simpa using this
 have hk1:Bk k1≠0:=hkB k1 (by simp)
 have hk2:Bk k2≠0:=hkB k2 (by simp)
 have hk3:Bk k3≠0:=hkB k3 (by simp)
 by_cases hB:B≠0
 ·
   set c:F:=-A / B with hcdef
   have hhc:h c=0:=by rw [hh c]; show A+B*(-A / B)=0; field_simp; ring
   set Pk:Fin 4→Finset ((F × F)):=fun k =>
     (univ \ {0}).image fun s => (c-s*x k,s) with hPk
   set Qk:Fin 4→Finset ((F × F)):=fun k =>
     (univ \ {k}).biUnion fun n => univ.image fun s => (r k-s*x n,s) with hQk
   have hPc:∀ k,#(Pk k)=q-1:=by
     intro k
     rw [hPk,card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2),
       card_sdiff]
     simp [hqd]
   have hQc:∀ k,#(Qk k)=3*q-2:=by
     intro k
     have hq4:4≤q:=hq
     have hQ:Qk k=insert (r k,0) ((univ \ {k}).biUnion fun n =>
         (univ \ {0}).image fun s => (r k-s*x n,s)):=by
       ext Q
       simp only [hQk,mem_biUnion,mem_image,mem_univ,mem_insert,mem_singleton,
         mem_sdiff,true_and]
       constructor
       · rintro ⟨n,hn,s,rfl⟩
         by_cases hs:s=0
         · left; simp [hs]
         · right; exact ⟨n,hn,s,hs,rfl⟩
       · rintro (rfl | ⟨n,hn,s,hs,rfl⟩)
         · obtain ⟨n,hn⟩:∃ n:Fin 4,n≠k:=by
             by_cases hk:k=0
             · exact ⟨1,by simp [hk]⟩
             · exact ⟨0,fun h => hk h.symm⟩
           exact ⟨n,hn,0,by simp⟩
         · exact ⟨n,hn,s,rfl⟩
     have hd:∀ n∈univ \ {k},∀ n'∈univ \ {k},n≠n' →
         Disjoint ((univ \ {0}).image fun s => (r k-s*x n,s))
           ((univ \ {0}).image fun s => (r k-s*x n',s)):=by
       intro n _ n' _ hnn'
       rw [disjoint_left]
       rintro Q hQ hQ'
       obtain ⟨s,hs,rfl⟩:=mem_image.mp hQ
       obtain ⟨s',hs',h'⟩:=mem_image.mp hQ'
       simp only [mem_sdiff,mem_univ,mem_singleton,true_and] at hs
       have hss:s'=s:=(Prod.mk.inj h').2
       have hfst:r k-s'*x n'=r k-s*x n:=(Prod.mk.inj h').1
       rw [hss] at hfst
       have:s*(x n-x n')=0:=by linear_combination hfst
       exact hs ((mul_eq_zero.mp this).resolve_right
         (sub_ne_zero.mpr (fun h => hnn' (hx h))))
     have hn:(r k,0)∉(univ \ {k}).biUnion fun n =>
         (univ \ {0}).image fun s => (r k-s*x n,s):=by
       simp only [mem_biUnion,mem_image,mem_sdiff,mem_univ,mem_singleton,true_and,
         not_exists,not_and]
       intro n _ s hs h
       exact hs (Prod.mk.inj h).2
     rw [hQ,card_insert_of_notMem hn,card_biUnion hd]
     have hAc:∀ n:Fin 4,#((univ \ {0}).image fun s:F => (r k-s*x n,s))=q-1:=by
       intro n
       rw [card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2),card_sdiff]
       simp [hqd]
     rw [sum_congr rfl (fun n _ => hAc n),sum_const,
       show #(univ \ {k}:Finset (Fin 4))=3 by rw [card_sdiff]; simp,smul_eq_mul]
     omega
   have hPM:∀ {k:Fin 4} {Q:(F × F)},Q∈Pk k↔Q.2≠0∧Q.1=c-Q.2*x k:=by
     intro k Q
     simp only [hPk,mem_image,mem_sdiff,mem_univ,mem_singleton,true_and]
     constructor
     · rintro ⟨s,hs,rfl⟩; exact ⟨hs,rfl⟩
     · rintro ⟨hs,h1⟩; exact ⟨Q.2,hs,Prod.ext h1.symm rfl⟩
   have hQM:∀ {k:Fin 4} {Q:(F × F)},Q∈Qk k↔∃ n,n≠k∧Q.1=r k-Q.2*x n:=by
     intro k Q
     simp only [hQk,mem_biUnion,mem_image,mem_univ,mem_sdiff,mem_singleton,true_and]
     constructor
     · rintro ⟨n,hn,s,rfl⟩; exact ⟨n,hn,rfl⟩
     · rintro ⟨n,hn,h1⟩; exact ⟨n,hn,Q.2,Prod.ext h1.symm rfl⟩
   set F0:Finset (((F × F)) × ((F × F))):={(c,0)} ×ˢ univ with hF0
   set Fk:Fin 4→Finset (((F × F)) × ((F × F))):=fun k => Pk k ×ˢ Qk k with hFk
   have hF0c:#F0=q ^ 2:=by simp [hF0,hqd,sq]
   have hFkc:∀ k,#(Fk k)=(q-1)*(3*q-2):=by
     intro k; rw [hFk,card_product,hPc k,hQc k]
   have hd0:∀ k,Disjoint F0 (Fk k):=by
     intro k
     rw [disjoint_left]
     rintro ℓ hℓ hℓ'
     simp only [hF0,mem_product,mem_singleton,mem_univ,and_true] at hℓ
     exact (hPM.mp (mem_product.mp hℓ').1).1 (by rw [hℓ])
   have hdkk:∀ k k':Fin 4,k≠k'→Disjoint (Fk k) (Fk k'):=by
     intro k k' hkk'
     rw [disjoint_left]
     rintro ℓ hℓ hℓ'
     obtain ⟨hs,h1⟩:=hPM.mp (mem_product.mp hℓ).1
     obtain ⟨-,h2⟩:=hPM.mp (mem_product.mp hℓ').1
     have:ℓ.1.2*(x k'-x k)=0:=by linear_combination h2-h1
     exact hs ((mul_eq_zero.mp this).resolve_right
       (sub_ne_zero.mpr (fun h => hkk' (hx h.symm))))
   have hevF:∀ k,Bk k≠0→∀ ℓ∈Fk k,∃ n,n≠k ∧
       h (ev ℓ.1 (x k))*L n (ev ℓ.2 (x k))=0 ∧
       h (ev ℓ.1 (x n))*L k (ev ℓ.2 (x n))=0:=by
     intro k hkB' ℓ hℓ
     obtain ⟨-,h1⟩:=hPM.mp (mem_product.mp hℓ).1
     obtain ⟨n,hn,h2⟩:=hQM.mp (mem_product.mp hℓ).2
     refine ⟨n,hn,?_,?_⟩
     · have:ev ℓ.1 (x k)=c:=by simp only [ev]; rw [h1]; ring
       rw [this,hhc]; simp
     · have:ev ℓ.2 (x n)=r k:=by simp only [ev]; rw [h2]; ring
       rw [this,hLr k hkB']; simp
   refine ⟨F0 ∪ Fk k1 ∪ Fk k2 ∪ Fk k3,fun ℓ hℓ => ?_,?_⟩
   · simp only [mem_union] at hℓ
     rcases hℓ with ((hℓ | hℓ) | hℓ) | hℓ
     · simp only [hF0,mem_product,mem_singleton,mem_univ,and_true] at hℓ
       refine ⟨k1,k2,h12,?_,?_⟩ <;> rw [hℓ] <;> simp [ev,hhc]
     · obtain ⟨n,hn,h1,h2⟩:=hevF k1 hk1 ℓ hℓ
       exact ⟨k1,n,fun h => hn h.symm,h1,h2⟩
     · obtain ⟨n,hn,h1,h2⟩:=hevF k2 hk2 ℓ hℓ
       exact ⟨k2,n,fun h => hn h.symm,h1,h2⟩
     · obtain ⟨n,hn,h1,h2⟩:=hevF k3 hk3 ℓ hℓ
       exact ⟨k3,n,fun h => hn h.symm,h1,h2⟩
   · rw [if_pos hB,card_union_of_disjoint,card_union_of_disjoint,
       card_union_of_disjoint,hF0c,hFkc k1,hFkc k2,hFkc k3]
     · have hq':(4:ℤ)≤q:=by rw [hqd]; exact_mod_cast hq
       push_cast [Nat.cast_sub (by omega:1≤q),Nat.cast_sub (by omega:2≤3*q)]
       nlinarith [sq_nonneg ((q:ℤ)-4)]
     · exact hd0 k1
     · exact disjoint_union_left.mpr ⟨hd0 k2,hdkk k1 k2 h12⟩
     · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
         ⟨hd0 k3,hdkk k1 k3 h13⟩,hdkk k2 k3 h23⟩
 ·
   have hB0:B=0:=by simpa using hB
   set Qp:Fin 4→Fin 4→(F × F):=fun m n =>
     (r n-((r m-r n) / (x n-x m))*x m,(r m-r n) / (x n-x m)) with hQp
   have hevQ:∀ {m n:Fin 4},m≠n→ev (Qp m n) (x m)=r n ∧
       ev (Qp m n) (x n)=r m:=by
     intro m n hmn
     have hne:x n-x m≠0:=sub_ne_zero.mpr (fun h => hmn (hx h.symm))
     constructor <;> simp only [hQp,ev] <;> field_simp <;> ring
   set Fp:Fin 4→Fin 4→Finset (((F × F)) × ((F × F))) :=
     fun m n => univ ×ˢ {Qp m n} with hFp
   have hFpc:∀ m n,#(Fp m n)=q ^ 2:=by simp [hFp,hqd,sq]
   have hevP:∀ {m n:Fin 4},m≠n→Bk m≠0→Bk n≠0 →
       ∀ ℓ∈Fp m n,∃ a b,a≠b ∧
         h (ev ℓ.1 (x a))*L b (ev ℓ.2 (x a))=0 ∧
         h (ev ℓ.1 (x b))*L a (ev ℓ.2 (x b))=0:=by
     intro m n hmn hm hn ℓ hℓ
     simp only [hFp,mem_product,mem_univ,mem_singleton,true_and] at hℓ
     refine ⟨m,n,hmn,?_,?_⟩ <;> rw [hℓ]
     · rw [(hevQ hmn).1,hLr n hn]; simp
     · rw [(hevQ hmn).2,hLr m hm]; simp
   have hdFp:∀ {m n m' n':Fin 4} {k:Fin 4},
       ev (Qp m n) (x k)≠ev (Qp m' n') (x k) →
       Disjoint (Fp m n) (Fp m' n'):=by
     intro m n m' n' k hk
     rw [disjoint_left]
     rintro ℓ hℓ hℓ'
     simp only [hFp,mem_product,mem_univ,mem_singleton,true_and] at hℓ hℓ'
     exact hk (by rw [← hℓ,← hℓ'])
   refine ⟨Fp k1 k2 ∪ Fp k1 k3 ∪ Fp k2 k3,fun ℓ hℓ => ?_,?_⟩
   · simp only [mem_union] at hℓ
     rcases hℓ with (hℓ | hℓ) | hℓ
     · exact hevP h12 hk1 hk2 ℓ hℓ
     · exact hevP h13 hk1 hk3 ℓ hℓ
     · exact hevP h23 hk2 hk3 ℓ hℓ
   · rw [if_neg hB,card_union_of_disjoint,card_union_of_disjoint,
       hFpc k1 k2,hFpc k1 k3,hFpc k2 k3]
     · push_cast; ring_nf; simp [sq]
     · exact hdFp (k:=k1) (by
         rw [(hevQ h12).1,(hevQ h13).1]
         exact hdist k2 k3 h23 hk2 hk3)
     · exact disjoint_union_left.mpr ⟨hdFp (k:=k2) (by
           rw [(hevQ h12).2,(hevQ h23).1]
           exact hdist k1 k3 h13 hk1 hk3),
         hdFp (k:=k3) (by
           rw [(hevQ h13).2,(hevQ h23).2]
           exact hdist k1 k2 h12 hk1 hk2)⟩
private theorem caseK (hx:Function.Injective x) (hI:Ind α β)
   (hq:4≤Fintype.card F) {z:(F × F)} (hz:z≠0)
   (hRα:RD z α) (hRβ:RD z β) :
   (Gq (Fintype.card F):ℤ)
      +(4*(Fintype.card F:ℤ) ^ 4-7*(Fintype.card F:ℤ) ^ 2
          +5*(Fintype.card F:ℤ))
    ≤∑ θ:(F × F),(#(goodUnion x α β θ):ℤ):=by
 classical
 set q:ℤ:=(Fintype.card F:ℤ) with hqd
 have hq':(4:ℤ)≤q:=by rw [hqd]; exact_mod_cast hq
 have hf:∀ S:Finset ((F × F)),(#S:ℤ)≤q →
     (∀ θ∉S,10*q ^ 2-15*q+6≤(#(goodUnion x α β θ):ℤ)) →
     (∀ θ∈S,3*q ^ 2≤(#(goodUnion x α β θ):ℤ)) →
     (Gq (Fintype.card F):ℤ)+(4*q ^ 4-7*q ^ 2+5*q) ≤
       ∑ θ:(F × F),(#(goodUnion x α β θ):ℤ):=by
   intro S hS h1 h2
   have h:=sum_helper (fun θ => #(goodUnion x α β θ)) S q
     (10*q ^ 2-15*q+6) (3*q ^ 2) hS
     (by nlinarith [sq_nonneg (q-4)]) h1 h2
   rw [Gq_cast hq]
   nlinarith [h,sq_nonneg (q-4),mul_nonneg (show (0:ℤ)≤q-4 by linarith)
     (show (0:ℤ)≤q-4 by linarith)]
 have hRD:∀ a b:F,RD z (a•α+b•β):=by
   intro a b
   constructor <;>
     simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
   · linear_combination a*hRα.1+b*hRβ.1
   · linear_combination a*hRα.2+b*hRβ.2
 have h0:∀ a b:F,Φ z (a•α+b•β)=0→a•α+b•β=0 :=
   fun a b h => e0 hz (hRD a b) h
 have hp:∀ θ:(F × F),
     (if z.1*θ.1-z.2≠0 then 10*q ^ 2-15*q+6 else 3*q ^ 2) ≤
       (#(goodUnion x α β θ):ℤ):=by
   intro θ
   obtain ⟨hL0,hmiss,hdist⟩:=pd (Φ_add z) (Φ_smul z) h0 hI hx θ.2
   obtain ⟨T,hT,hTc⟩:=fam (h:=fun p => z.1+(z.1*θ.1-z.2)*p)
     (L:=fun k p' => (Φ z (tab x α β k)).2 +
       ((Φ z (tab x α β k)).1+θ.2*(Φ z (tab x α β k)).2)*p')
     (A:=z.1) (B:=z.1*θ.1-z.2)
     (Ak:=fun k => (Φ z (tab x α β k)).2)
     (Bk:=fun k => (Φ z (tab x α β k)).1+θ.2*(Φ z (tab x α β k)).2)
     hq hx (fun p => rfl) (by
       by_contra hco; push Not at hco
       exact hz (Prod.ext_iff.mpr ⟨hco.1,by
         simp only [Prod.snd_zero]
         linear_combination -hco.2+θ.1*hco.1⟩))
     (fun k p' => rfl) hL0 hmiss hdist
   have hev:∀ {ℓ:((F × F)) × ((F × F))} {m n:Fin 4},
     (z.1+(z.1*θ.1-z.2)*ev ℓ.1 (x m)) *
       ((Φ z (tab x α β n)).2+((Φ z (tab x α β n)).1 +
         θ.2*(Φ z (tab x α β n)).2)*ev ℓ.2 (x m))=0 →
     pt ℓ (x m)∈Zs θ.1 θ.2 (tab x α β n):=by
     intro ℓ m n h
     rw [mem_Zs,show pt ℓ (x m)=(ev ℓ.1 (x m),ev ℓ.2 (x m)) from rfl,
     gf hz (by simpa [tab] using hRD 1 (((x 0+x 1+x 2+x 3))-x n))
       θ.1 θ.2 (ev ℓ.1 (x m)) (ev ℓ.2 (x m))]
     have e1:z.1*(1+θ.1*ev ℓ.1 (x m))-z.2*ev ℓ.1 (x m) =
       z.1+(z.1*θ.1-z.2)*ev ℓ.1 (x m):=by ring
     have e2:ev ℓ.2 (x m)*(Φ z (tab x α β n)).1 +
       (1+θ.2*ev ℓ.2 (x m))*(Φ z (tab x α β n)).2 =
       (Φ z (tab x α β n)).2+((Φ z (tab x α β n)).1 +
         θ.2*(Φ z (tab x α β n)).2)*ev ℓ.2 (x m):=by ring
     rw [e1,e2]; exact h
   refine hTc.trans ?_
   have hs:T ⊆ goodUnion x α β θ:=by
     intro ℓ hℓ
     obtain ⟨m,n,hmn,hev1,hev2⟩:=hT ℓ hℓ
     refine Ev_subset_goodUnion hx hmn ?_
     rw [mem_Ev]
     exact ⟨hev hev1,hev hev2⟩
   exact_mod_cast card_le_card hs
 refine hf (univ.filter fun θ:(F × F) => z.1*θ.1-z.2=0) ?_ ?_ ?_
 · by_cases hz1:z.1=0
   · have hz2:z.2≠0:=fun h => hz (Prod.ext (by exact hz1) (by simpa using h))
     have hemp:(univ.filter fun θ:(F × F) => z.1*θ.1-z.2=0)=∅:=by
       rw [filter_eq_empty_iff]
       intro θ _ hθ
       rw [hz1,zero_mul,zero_sub] at hθ
       exact hz2 (neg_eq_zero.mp hθ)
     rw [hemp,card_empty,hqd]; exact_mod_cast Nat.zero_le _
   · have hl:#(univ.filter fun θ:(F × F) => z.1*θ.1-z.2=0)≤#(univ:Finset F):=card_le_card_of_injOn Prod.snd (fun θ _ => mem_univ θ.2) (by
       intro θ hθ θ' hθ' h
       have hθ:=(mem_filter.mp hθ).2; have hθ':=(mem_filter.mp hθ').2
       refine Prod.ext ?_ h
       apply mul_left_cancel₀ hz1
       linear_combination hθ-hθ')
     rw [Finset.card_univ] at hl; rw [hqd]; exact_mod_cast hl
 · intro θ hθ
   simp only [mem_filter,mem_univ,true_and,not_not] at hθ
   have:=hp θ
   rwa [if_pos hθ] at this
 · intro θ hθ
   simp only [mem_filter,mem_univ,true_and] at hθ
   have:=hp θ
   rwa [if_neg (by simp [hθ])] at this
theorem classA_good_ge (hx:Function.Injective x)
   (hInd:∀ a b:F,a•α+b•β=0→a=0∧b=0)
   (hq:4≤Fintype.card F)
   (hdt:∀ a b:F,dt (a•α+b•β)=0) :
   (Gq (Fintype.card F):ℤ)
      +(4*(Fintype.card F:ℤ) ^ 4-7*(Fintype.card F:ℤ) ^ 2
          +5*(Fintype.card F:ℤ))
    ≤∑ θ:(F × F),(#(goodUnion x α β θ):ℤ):=by
 classical
 rcases cl hdt with ⟨z,hz,h1,h2⟩ | ⟨z,hz,h1,h2⟩
 · exact caseK hx hInd hq hz h1 h2
 · have hR:∀ E:(Fin 4→F),CD z E→RD z (swE E):=by
     intro E h
     show E 0*z.1+E 2*z.2=0∧E 1*z.1+E 3*z.2=0
     constructor
     · linear_combination h.1
     · linear_combination h.2
   have hI':Ind (swE α) (swE β):=by
     intro a b h
     rw [← sw_comb] at h
     have h0:a•α+b•β=0:=by
       funext i
       fin_cases i
       · simpa [swE] using congrFun h 0
       · simpa [swE] using congrFun h 2
       · simpa [swE] using congrFun h 1
       · simpa [swE] using congrFun h 3
     exact hInd a b h0
   have hc:∀ θ:(F × F),
       #(goodUnion x (swE α) (swE β) θ.swap)=#(goodUnion x α β θ):=by
     intro θ
     rw [goodUnion_eq_biUnion,goodUnion_eq_biUnion]
     exact card_swap fun P => by simp only [mem_biUnion,sw_Ev]
   have hsu:∑ θ:(F × F),(#(goodUnion x (swE α) (swE β) θ):ℤ) =
       ∑ θ:(F × F),(#(goodUnion x α β θ):ℤ):=by
     rw [← Equiv.sum_comp (Equiv.prodComm F F)
       (fun θ => (#(goodUnion x (swE α) (swE β) θ):ℤ))]
     exact sum_congr rfl fun θ _ => by
       simp only [Equiv.prodComm_apply]; rw [hc θ]
   rw [← hsu]
   exact caseK (α:=swE α) (β:=swE β) hx hI' hq hz (hR α h1) (hR β h2)