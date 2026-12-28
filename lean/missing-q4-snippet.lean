private def fE (θ:F×F) (R A B c:F):Fin 4→F:=
 ![R-θ.1*B-θ.2*A+θ.1*θ.2*c,B-θ.2*c,A-θ.1*c,c]
private theorem fEs (R A B c:F):rr θ.1 θ.2 (fE θ R A B c)=R∧Ac θ (fE θ R A B c)=A∧
 Bc θ (fE θ R A B c)=B∧(fE θ R A B c) 3=c:=by
 refine ⟨?_,?_,?_,?_⟩<;>simp only[fE,rr,Ac,Bc,Matrix.cons_val_zero,Matrix.cons_val_one,
 Matrix.head_cons,Matrix.cons_val_two,Matrix.tail_cons,Matrix.cons_val_three]<;>ring
private theorem gvE (R A B c p p':F):gv θ.1 θ.2 (fE θ R A B c) p p'=R*p*p'+A*p+B*p'+c:=by
 obtain ⟨h1,h2,h3,h4⟩:=fEs (θ := θ) R A B c
 rw[gv_expand,h1,h2,h3,h4]
private def eM (θ:F×F) (y1 y2:F×F):(Fin 4→F)→ₗ[F](Fin 2→F) where
 toFun E:=![gv θ.1 θ.2 E y1.1 y1.2,gv θ.1 θ.2 E y2.1 y2.2]
 map_add' E E':=by funext i;fin_cases i<;>simp[gv_add]
 map_smul' s E:=by funext i;fin_cases i<;>simp[gv_smul]
private theorem msp (hI:Ind α β){y1 y2:F×F}(hy:y1≠y2) (h1:y1∈BLs θ α β) (h2:y2∈BLs θ α β)
 {E:Fin 4→F}(hE1:gv θ.1 θ.2 E y1.1 y1.2=0) (hE2:gv θ.1 θ.2 E y2.1 y2.2=0):
 ∃a b:F,E=a•α+b•β:=by
 classical
 have hΨ:∀E:Fin 4→F,eM θ y1 y2 E=![gv θ.1 θ.2 E y1.1 y1.2,gv θ.1 θ.2 E y2.1 y2.2]:=fun _=>rfl
 have hle:Submodule.span F {α,β}≤LinearMap.ker (eM θ y1 y2):=by
  rw[Submodule.span_le];intro z hz
  simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hz
  rcases hz with rfl|rfl<;>simp[hΨ,(mem_BLs.mp h1).1,(mem_BLs.mp h2).1,(mem_BLs.mp h1).2,
  (mem_BLs.mp h2).2]
 have hsurj:Function.Surjective (eM θ y1 y2):=by
  intro w
  by_cases hp:y1.1≠y2.1
  ·refine ⟨fE θ 0 ((w 1-w 0)/(y2.1-y1.1)) 0 (w 0-(w 1-w 0)/(y2.1-y1.1)*y1.1),?_⟩
   rw[hΨ];funext i;fin_cases i<;>simp[gvE]<;>field_simp<;>ring
  ·have hp':y1.2≠y2.2:=fun h=>hy (Prod.ext (by simpa using hp) h)
   refine ⟨fE θ 0 0 ((w 1-w 0)/(y2.2-y1.2)) (w 0-(w 1-w 0)/(y2.2-y1.2)*y1.2),?_⟩
   rw[hΨ];funext i;fin_cases i<;>simp[gvE]<;>field_simp<;>ring
 have hs2:Module.finrank F (Submodule.span F {α,β})=2:=by
  have h:=finrank_span_eq_card (LinearIndependent.pair_iff.mpr hI:LinearIndependent F ![α,β])
  rw[show Set.range ![α,β]={α,β} by simp[Matrix.range_cons,Set.pair_comm]]at h
  simpa using h
 have hk2:Module.finrank F (LinearMap.ker (eM θ y1 y2))=2:=by
  have h:=LinearMap.finrank_range_add_finrank_ker (eM θ y1 y2)
  rw[LinearMap.range_eq_top.mpr hsurj]at h
  simp only[finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]at h
  omega
 have hE:E∈Submodule.span F {α,β}:=by
  rw[Submodule.eq_of_le_of_finrank_eq hle (by rw[hs2,hk2])]
  simp[hΨ,hE1,hE2]
 obtain ⟨a,b,h⟩:=Submodule.mem_span_pair.mp hE
 exact ⟨a,b,h.symm⟩
private theorem cdr (hI:Ind α β){y1 y2:F×F}(hy:y1≠y2) (h1:y1∈BLs θ α β) (h2:y2∈BLs θ α β):
 ∃a b a' b':F,dt (a•α+b•β)=0∧ rr θ.1 θ.2 (a•α+b•β)=1∧dt (a'•α+b'•β)=0∧
 rr θ.1 θ.2 (a'•α+b'•β)=1∧(a≠0∨a'≠0)∧(a=0→ rr θ.1 θ.2 β≠0)∧(a'=0→ rr θ.1 θ.2 β≠0)∧
 (a≠0→a'≠0→b/a≠b'/a'):=by
 obtain ⟨a,b,hab⟩:=msp hI hy h1 h2 (E := fE θ 1 (-y2.2) (-y1.1) (y1.1*y2.2))
  (by rw[gvE];ring) (by rw[gvE];ring)
 obtain ⟨a',b',hab'⟩:=msp hI hy h1 h2 (E := fE θ 1 (-y1.2) (-y2.1) (y2.1*y1.2))
  (by rw[gvE];ring) (by rw[gvE];ring)
 obtain ⟨hrr,hAc,hBc,h3⟩:=fEs (θ := θ) 1 (-y2.2) (-y1.1) (y1.1*y2.2)
 obtain ⟨hrr',hAc',hBc',h3'⟩:=fEs (θ := θ) 1 (-y1.2) (-y2.1) (y2.1*y1.2)
 rw[hab]at hrr hAc hBc h3
 rw[hab']at hrr' hAc' hBc' h3'
 have hd:∀{u v A B c:F},rr θ.1 θ.2 (u•α+v•β)=1→Ac θ (u•α+v•β)=A→Bc θ (u•α+v•β)=B→
 (u•α+v•β) 3=c→c=A*B→dt (u•α+v•β)=0:=by
  intro u v A B c h1 h2 h3 h4 h5
  have h:(u•α+v•β) 3*rr θ.1 θ.2 (u•α+v•β)-Ac θ (u•α+v•β)*Bc θ (u•α+v•β)=
  dt (u•α+v•β):=dt_eq _ _ _
  rw[h1,h2,h3,h4,h5]at h;linear_combination -h
 have hβ:∀{u v:F},u=0→ rr θ.1 θ.2 (u•α+v•β)=1→v*rr θ.1 θ.2 β=1:=by
  intro u v hu h;rw[hu,rr_combo]at h;simpa using h
 refine ⟨a,b,a',b',hd hrr hAc hBc h3 (by ring),hrr,hd hrr' hAc' hBc' h3' (by ring),hrr',?_,?_,?_,?_⟩
 ·by_contra hcon
  push Not at hcon
  obtain ⟨ha,ha'⟩:=hcon
  have hbβ:=hβ ha hrr
  have hb'β:=hβ ha' hrr'
  have hne:rr θ.1 θ.2 β≠0:=fun h=>by rw[h]at hbβ;simp at hbβ
  have hbb:b=b':=mul_right_cancel₀ hne (by rw[hbβ,hb'β])
  have h1:b*Ac θ β=-y2.2:=by rw[ha,Ac_combo]at hAc;simpa using hAc
  have h2:b*Bc θ β=-y1.1:=by rw[ha,Bc_combo]at hBc;simpa using hBc
  have h1':b'*Ac θ β=-y1.2:=by rw[ha',Ac_combo]at hAc';simpa using hAc'
  have h2':b'*Bc θ β=-y2.1:=by rw[ha',Bc_combo]at hBc';simpa using hBc'
  rw[hbb]at h1 h2
  exact hy (Prod.ext (neg_injective (h2.symm.trans h2')) (neg_injective (h1'.symm.trans h1)))
 ·intro ha hβ0;have:=hβ ha hrr;rw[hβ0]at this;simp at this
 ·intro ha' hβ0;have:=hβ ha' hrr';rw[hβ0]at this;simp at this
 ·intro ha ha' hτ
  have h1:(a'/a)*b=b':=by
   field_simp[ha,ha']at hτ;field_simp[ha];linear_combination hτ
  have hprop:a'•α+b'•β=(a'/a)•(a•α+b•β):=by
   rw[smul_add,smul_smul,smul_smul,div_mul_cancel₀ a' ha,h1]
  have hsm:∀(s:F) (E:Fin 4→F),rr θ.1 θ.2 (s•E)=s*rr θ.1 θ.2 E∧Ac θ (s•E)=s*Ac θ E∧
  Bc θ (s•E)=s*Bc θ E:=fun s E=>⟨by unfold rr;simp;ring,by unfold Ac;simp;ring,
  by unfold Bc;simp;ring⟩
  rw[hprop,(hsm _ _).1,hrr]at hrr'
  have hs:a'/a=1:=by simpa using hrr'
  rw[hprop,(hsm _ _).2.1,hAc,hs]at hAc'
  rw[hprop,(hsm _ _).2.2,hBc,hs]at hBc'
  simp only[one_mul]at hAc' hBc'
  exact hy (Prod.ext (neg_injective hBc') (neg_injective hAc'.symm))
private theorem etr (hx:Function.Injective x) (hq:qF=4){a b:F}(ha:a≠0)
 (hd:dt (a•α+b•β)=0) (hr:rr θ.1 θ.2 (a•α+b•β)=1):
 ∃k:Fin 4,dt (tab x α β k)=0∧ rr θ.1 θ.2 (tab x α β k)≠0∧b/a=(x 0+x 1+x 2+x 3)-x k:=by
 obtain ⟨k,hk⟩:∃k:Fin 4,x k=(x 0+x 1+x 2+x 3)-b/a:=
 ((Fintype.bijective_iff_injective_and_card x).mpr ⟨hx,by simp[hq]⟩).surjective _
 have hτ:(x 0+x 1+x 2+x 3)-x k=b/a:=by linear_combination -hk
 have ht:tab x α β k=a⁻¹•(a•α+b•β):=by
  rw[tab,hτ,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ ha,one_smul]
  congr 1;rw[div_eq_mul_inv,mul_comm]
 refine ⟨k,?_,?_,hτ.symm⟩
 ·have h:dt (a⁻¹•(a•α+b•β))=(a⁻¹)^2*dt (a•α+b•β):=by unfold dt;simp;ring
  rw[ht,h,hd];ring
 ·have h:rr θ.1 θ.2 (a⁻¹•(a•α+b•β))=a⁻¹*rr θ.1 θ.2 (a•α+b•β):=by unfold rr;simp;ring
  rw[ht,h,hr];simp[ha]
private theorem q4k (hx:Function.Injective x) (hI:Ind α β) (hq:qF=4){s:Finset (Fin 4)}
 (hs:∀k:Fin 4,dt (tab x α β k)=0→ rr θ.1 θ.2 (tab x α β k)≠0→k∈s) (h0:#s=0):
 #(BLs θ α β)≤1:=by
 classical
 by_contra hcon
 push Not at hcon
 obtain ⟨y1,hy1,y2,hy2,hy⟩:=Finset.one_lt_card.mp hcon
 obtain ⟨a,b,a',b',hdt,hrr,hdt',hrr',ha,-,-,-⟩:=cdr hI hy hy1 hy2
 have key:∀{u v:F},u≠0→dt (u•α+v•β)=0→ rr θ.1 θ.2 (u•α+v•β)=1→False:=by
  intro u v hu hd hr
  obtain ⟨k,hk1,hk2,-⟩:=etr hx hq hu hd hr
  have:=hs k hk1 hk2
  rw[card_eq_zero]at h0;simp[h0]at this
 rcases ha with ha|ha
 ·exact key ha hdt hrr
 ·exact key ha hdt' hrr'
private theorem q4C (hx:Function.Injective x) (hI:Ind α β) (hq:qF=4) (hd:ndt0 x α β=0):
 #(BLs θ α β)≤1:=
 q4k hx hI hq (fun k h _=>mem_filter.mpr ⟨mem_univ k,h⟩) hd
private theorem q4B (hx:Function.Injective x) (hI:Ind α β) (hq:qF=4) (hc:ncross x α β θ=0):
 #(BLs θ α β)≤1:=
 q4k hx hI hq (fun k h1 h2=>mem_filter.mpr ⟨mem_univ k,h1,h2⟩) hc
private theorem q4D (hx:Function.Injective x) (hI:Ind α β) (hq:qF=4) (hd:ndt0 x α β=1)
 (hr:rr θ.1 θ.2 β=0):#(BLs θ α β)≤1:=by
 classical
 by_contra hcon
 push Not at hcon
 obtain ⟨y1,hy1,y2,hy2,hy⟩:=Finset.one_lt_card.mp hcon
 obtain ⟨a,b,a',b',hdt,hrr,hdt',hrr',-,haβ,ha'β,hτ⟩:=cdr hI hy hy1 hy2
 by_cases ha:a=0
 ·exact haβ ha hr
 by_cases ha':a'=0
 ·exact ha'β ha' hr
 obtain ⟨k,hk1,-,hkτ⟩:=etr hx hq ha hdt hrr
 obtain ⟨k',hk1',-,hk'τ⟩:=etr hx hq ha' hdt' hrr'
 have hkk':k≠k':=fun h=>hτ ha ha' (by rw[hkτ,hk'τ,h])
 have h2:1<#(univ.filter fun k:Fin 4=>dt (tab x α β k)=0):=
 Finset.one_lt_card.mpr ⟨k,mem_filter.mpr ⟨mem_univ k,hk1⟩,k',
 mem_filter.mpr ⟨mem_univ k',hk1'⟩,hkk'⟩
 unfold ndt0 at hd;omega
