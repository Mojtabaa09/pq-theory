import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding
import Mathlib.Tactic
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
open Polynomial Finset
set_option linter.all false
namespace FoldD0
variable {F:Type*} [Field F]
local notation "qZ" => (Fintype.card F:ℤ)
local notation "qN" => Fintype.card F
local notation "V4" => Fin 4→ F
local notation "P2" => F×F
abbrev flt {α:Type*} [Fintype α] (p:α→Prop) [DecidablePred p]:Finset α:=univ.filter p
macro "lc" e:term:tactic => `(tactic|linear_combination (norm:=ring_nf) (exp:=1) $e)
def gv (t1 t2:F) (E:V4) (p p':F):F :=
 p'*p*E 0+p'*(1+t1*p)*E 1+(1+t2*p')*p*E 2+(1+t2*p')*(1+t1*p)*E 3
def pt (ℓ:(P2)×(P2)) (x:F):P2:=(ℓ.1.1+ℓ.1.2*x,ℓ.2.1+ℓ.2.2*x)
variable [Fintype F] [DecidableEq F]
def Z (θ:P2) (e:V4):Finset (P2) :=
 flt fun P => gv θ.1 θ.2 e P.1 P.2=0
def PC (C C':Finset (P2)):ℕ :=
 #((C ×ˢ C').filter fun PQ => PQ.1.1≠PQ.2.1∧PQ.1.2≠PQ.2.2)
def det (e:V4):F:=e 0*e 3-e 1*e 2
def rr (θ:P2) (e:V4):F :=
 e 0+θ.1*e 1+θ.2*e 2+θ.1*θ.2*e 3
def ps (θ:P2) (e:V4):F:=-(e 1+θ.2*e 3) / rr θ e
def qs (θ:P2) (e:V4):F:=-(e 2+θ.1*e 3) / rr θ e
omit [Fintype F] [DecidableEq F] in
lemma zaa (θ:P2) (e:V4) (p p':F):gv θ.1 θ.2 e p p'=e 3+(e 2+θ.1*e 3)*p+(e 1+θ.2*e 3)*p'+rr θ e*p*p':=by
 unfold gv rr;ring
omit [Fintype F] [DecidableEq F] in
lemma zab (θ:P2) (e:V4):e 3*rr θ e-(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=det e:=by
 unfold rr det;ring
lemma zac {θ:P2} {e:V4} {P:P2}:P∈Z θ e↔gv θ.1 θ.2 e P.1 P.2=0:=by simp [Z]
lemma zad {θ:P2} {e:V4} {P:P2}:P∈Z θ e↔e 3+(e 2+θ.1*e 3)*P.1+(e 1+θ.2*e 3)*P.2+rr θ e*P.1*P.2=0:=by
 rw [zac,zaa]
omit [Fintype F] [DecidableEq F] in
lemma zae {θ:P2} {e:V4} (h3:e 3=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3=0) (hr:rr θ e=0):e=0:=by
 have he2:e 2=0:=by lc hm-θ.1*h3
 have he1:e 1=0:=by lc hn-θ.2*h3
 have he0:e 0=0:=by
   have hr':e 0+θ.1*e 1+θ.2*e 2+θ.1*θ.2*e 3=0:=hr
   lc hr'-θ.1*he1-θ.2*he2-θ.1*θ.2*h3
 funext i
 fin_cases i <;> simp [he0,he1,he2,h3]
def Q (k m n r:F):Finset (P2) :=
 flt fun P => k+m*P.1+n*P.2+r*P.1*P.2=0
lemma zaf {k m n r:F} {P:P2}:P∈Q k m n r↔k+m*P.1+n*P.2+r*P.1*P.2=0:=by simp [Q]
lemma zag (θ:P2) (e:V4):Z θ e=Q (e 3) (e 2+θ.1*e 3) (e 1+θ.2*e 3) (rr θ e):=by
 ext P;rw [zad,zaf]
def zah (C:Finset (P2)) (p:F):ℕ:=#(C.filter fun P => P.1=p)
def zai (C:Finset (P2)) (p':F):ℕ:=#(C.filter fun P => P.2=p')
omit [Field F] in
lemma zaj (C:Finset (P2)):∑ p,zah C p=#C :=
 (card_eq_sum_card_fiberwise (s:=C) (t:=univ) (f:=Prod.fst)
   (fun P _ => mem_univ P.1)).symm
lemma zak (a b:F):#(flt fun x:F => a*x=b)=if a≠0 then 1 else if b=0 then qN else 0:=by
 by_cases ha:a≠0
 · rw [ite_eq_left ha]
   have h:flt (fun x:F => a*x=b)={a⁻¹*b}:=by
     ext x
     simp only [mem_filter,mem_univ,true_and,mem_singleton]
     constructor
     · intro hx
       have h2:=congrArg (fun y => a⁻¹*y) hx
       rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul] at h2
       exact h2
     · intro hx
       rw [hx,← mul_assoc,mul_inv_cancel₀ ha,one_mul]
   rw [h,card_singleton]
 · rw [ite_eq_right ha]
   push Not at ha
   by_cases hb:b=0
   · rw [ite_eq_left hb]
     have h:flt (fun x:F => a*x=b)=univ:=by
       ext x;simp [ha,hb]
     rw [h,card_univ]
   · rw [ite_eq_right hb]
     have h:flt (fun x:F => a*x=b)=∅:=by
       ext x
       simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false,ha,zero_mul]
       exact fun h => hb h.symm
     rw [h,card_empty]
lemma zal (k m n r p:F):zah (Q k m n r) p=#(flt fun p':F => (n+r*p)*p'=-(k+m*p)):=by
 apply card_bij (fun P _ => P.2)
 · intro P hP
   simp only [mem_filter] at hP
   rw [zaf] at hP
   simp only [mem_filter,mem_univ,true_and]
   have h1:P.1=p:=hP.2
   subst h1
   lc hP.1
 · intro P hP P' hP' h
   simp only [mem_filter] at hP hP'
   exact Prod.ext (by rw [hP.2,hP'.2]) h
 · intro p' hp'
   simp only [mem_filter,mem_univ,true_and] at hp'
   refine ⟨(p,p'),?_,?_⟩
   · simp only [mem_filter]
     refine ⟨?_,trivial⟩
     rw [zaf]
     simp only
     lc hp'
   · rfl
lemma zam (k m n r p':F):zai (Q k m n r) p'=#(flt fun p:F => (m+r*p')*p=-(k+n*p')):=by
 apply card_bij (fun P _ => P.1)
 · intro P hP
   simp only [mem_filter] at hP
   rw [zaf] at hP
   simp only [mem_filter,mem_univ,true_and]
   have h2:P.2=p':=hP.2
   subst h2
   lc hP.1
 · intro P hP P' hP' h
   simp only [mem_filter] at hP hP'
   exact Prod.ext h (by rw [hP.2,hP'.2])
 · intro p hp
   simp only [mem_filter,mem_univ,true_and] at hp
   refine ⟨(p,p'),?_,?_⟩
   · simp only [mem_filter]
     refine ⟨?_,trivial⟩
     rw [zaf]
     simp only
     lc hp
   · rfl
lemma zan (θ:P2) (e:V4) (p:F):zah (Z θ e) p=if (e 1+θ.2*e 3)+rr θ e*p≠0 then 1
     else if -(e 3+(e 2+θ.1*e 3)*p)=0 then qN else 0:=by
 rw [zag,zal,zak]
lemma zao (θ:P2) (e:V4) (p':F):zai (Z θ e) p'=if (e 2+θ.1*e 3)+rr θ e*p'≠0 then 1
     else if -(e 3+(e 1+θ.2*e 3)*p')=0 then qN else 0:=by
 rw [zag,zam,zak]
omit [Fintype F] [DecidableEq F] in
lemma zap {θ:P2} {e:V4} (hr:rr θ e≠0) (p:F):(e 1+θ.2*e 3)+rr θ e*p≠0↔p≠ps θ e:=by
 constructor
 · intro h hp
   apply h
   rw [hp]
   unfold ps
   field_simp
   ring
 · intro hp h
   apply hp
   unfold ps
   rw [eq_div_iff hr]
   lc h
omit [Fintype F] [DecidableEq F] in
lemma zaq {θ:P2} {e:V4} (hr:rr θ e≠0) (p':F):(e 2+θ.1*e 3)+rr θ e*p'≠0↔p'≠qs θ e:=by
 constructor
 · intro h hp
   apply h
   rw [hp]
   unfold qs
   field_simp
   ring
 · intro hp h
   apply hp
   unfold qs
   rw [eq_div_iff hr]
   lc h
omit [Fintype F] [DecidableEq F] in
lemma zar {θ:P2} {e:V4} (hr:rr θ e≠0):(e 3+(e 2+θ.1*e 3)*ps θ e)*rr θ e=det e:=by
 unfold ps
 rw [← zab θ e]
 field_simp
 ring
omit [Fintype F] [DecidableEq F] in
lemma zas {θ:P2} {e:V4} (hr:rr θ e≠0):(e 3+(e 1+θ.2*e 3)*qs θ e)*rr θ e=det e:=by
 unfold qs
 rw [← zab θ e]
 field_simp
 ring
lemma zat {θ:P2} {e:V4} (hd:det e≠0) (hr:rr θ e≠0) (p:F):zah (Z θ e) p=if p=ps θ e then 0 else 1:=by
 rw [zan]
 by_cases hp:p=ps θ e
 · rw [ite_eq_left hp,ite_eq_right (by rw [zap hr];exact not_not_intro hp)]
   rw [ite_eq_right]
   intro h
   apply hd
   have h2:e 3+(e 2+θ.1*e 3)*p=0:=by lc -h
   rw [← zar hr,← hp,h2,zero_mul]
 · rw [ite_eq_right hp,ite_eq_left ((zap hr p).mpr hp)]
lemma zau {θ:P2} {e:V4} (hd:det e≠0) (hr:rr θ e≠0) (p':F):zai (Z θ e) p'=if p'=qs θ e then 0 else 1:=by
 rw [zao]
 by_cases hp:p'=qs θ e
 · rw [ite_eq_left hp,ite_eq_right (by rw [zaq hr];exact not_not_intro hp)]
   rw [ite_eq_right]
   intro h
   apply hd
   have h2:e 3+(e 1+θ.2*e 3)*p'=0:=by lc -h
   rw [← zas hr,← hp,h2,zero_mul]
 · rw [ite_eq_right hp,ite_eq_left ((zaq hr p').mpr hp)]
lemma zav {θ:P2} {e:V4} (hd:det e=0) (hr:rr θ e≠0) (p:F):zah (Z θ e) p=if p=ps θ e then qN else 1:=by
 rw [zan]
 by_cases hp:p=ps θ e
 · rw [ite_eq_left hp,ite_eq_right (by rw [zap hr];exact not_not_intro hp)]
   rw [ite_eq_left]
   have h2:=zar hr
   rw [hd] at h2
   have h3:e 3+(e 2+θ.1*e 3)*ps θ e=0:=(mul_eq_zero.mp h2).resolve_right hr
   rw [hp,h3,neg_zero]
 · rw [ite_eq_right hp,ite_eq_left ((zap hr p).mpr hp)]
lemma zaw {θ:P2} {e:V4} (hd:det e=0) (hr:rr θ e≠0) (p':F):zai (Z θ e) p'=if p'=qs θ e then qN else 1:=by
 rw [zao]
 by_cases hp:p'=qs θ e
 · rw [ite_eq_left hp,ite_eq_right (by rw [zaq hr];exact not_not_intro hp)]
   rw [ite_eq_left]
   have h2:=zas hr
   rw [hd] at h2
   have h3:e 3+(e 1+θ.2*e 3)*qs θ e=0:=(mul_eq_zero.mp h2).resolve_right hr
   rw [hp,h3,neg_zero]
 · rw [ite_eq_right hp,ite_eq_left ((zaq hr p').mpr hp)]
omit [Fintype F] [DecidableEq F] in
lemma zax {θ:P2} {e:V4} (hd:det e≠0) (hr:rr θ e=0):e 2+θ.1*e 3≠0∧e 1+θ.2*e 3≠0:=by
 have h:=zab θ e
 rw [hr,mul_zero,zero_sub] at h
 constructor <;> intro h0 <;> apply hd <;> rw [← h,h0] <;> ring
lemma zay {θ:P2} {e:V4} (hd:det e≠0) (hr:rr θ e=0) (p:F):zah (Z θ e) p=1:=by
 rw [zan,hr,zero_mul,add_zero,ite_eq_left (zax hd hr).2]
lemma zaz {θ:P2} {e:V4} (hd:det e≠0) (hr:rr θ e=0) (p':F):zai (Z θ e) p'=1:=by
 rw [zao,hr,zero_mul,add_zero,ite_eq_left (zax hd hr).1]
lemma za0 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0) (p:F):zah (Z θ e) p=if p=-e 3 / (e 2+θ.1*e 3) then qN else 0:=by
 rw [zan,hr,hn,zero_mul,add_zero,ite_eq_right (not_not_intro rfl)]
 by_cases hp:p=-e 3 / (e 2+θ.1*e 3)
 · rw [ite_eq_left hp,ite_eq_left]
   have hmul:(e 2+θ.1*e 3)*(-e 3 / (e 2+θ.1*e 3))=-e 3:=by
     field_simp
   rw [hp,hmul]
   ring
 · rw [ite_eq_right hp,ite_eq_right]
   intro h
   apply hp
   rw [eq_div_iff hm]
   have h2:e 3+(e 2+θ.1*e 3)*p=0:=by lc -h
   lc h2
lemma za1 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3≠0) (p':F):zai (Z θ e) p'=1:=by
 rw [zao,hr,zero_mul,add_zero,ite_eq_left hm]
lemma za2 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3≠0) (p:F):zah (Z θ e) p=1:=by
 rw [zan,hr,zero_mul,add_zero,ite_eq_left hn]
lemma za3 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0) (p':F):zai (Z θ e) p'=if p'=-e 3 / (e 1+θ.2*e 3) then qN else 0:=by
 rw [zao,hr,hm,zero_mul,add_zero,ite_eq_right (not_not_intro rfl)]
 by_cases hp:p'=-e 3 / (e 1+θ.2*e 3)
 · rw [ite_eq_left hp,ite_eq_left]
   have hmul:(e 1+θ.2*e 3)*(-e 3 / (e 1+θ.2*e 3))=-e 3:=by
     field_simp
   rw [hp,hmul]
   ring
 · rw [ite_eq_right hp,ite_eq_right]
   intro h
   apply hp
   rw [eq_div_iff hn]
   have h2:e 3+(e 1+θ.2*e 3)*p'=0:=by lc -h
   lc h2
omit [Fintype F] [DecidableEq F] in
lemma za4 {θ:P2} {e:V4} (he:e≠0) (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3=0):e 3≠0:=by
 intro h3
 exact he (zae h3 hm hn hr)
lemma za5 {θ:P2} {e:V4} (he:e≠0) (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3=0) (p:F):zah (Z θ e) p=0:=by
 rw [zan,hr,hn,zero_mul,add_zero,ite_eq_right (not_not_intro rfl)]
 rw [ite_eq_right]
 intro h
 have hk:=za4 he hr hm hn
 apply hk
 have h2:e 3+(e 2+θ.1*e 3)*p=0:=by lc -h
 rw [hm,zero_mul,add_zero] at h2
 exact h2
omit [Field F] in
lemma za6 (a:F):∑ p,(if p=a then (0:ℕ) else 1)=qN-1:=by
 have h:=(add_sum_erase (univ:Finset F)
   (fun p => if p=a then (0:ℕ) else 1) (mem_univ a)).symm
 rw [h,ite_eq_left rfl,erase_eq,zero_add]
 have h2:∑ p∈univ \ {a},(if p=a then (0:ℕ) else 1)=#(univ \ {a}):=by
   trans ∑ p∈univ \ {a},(1:ℕ)
   · apply sum_congr rfl
     intro p hp
     rw [mem_sdiff,mem_singleton] at hp
     rw [ite_eq_right hp.2]
   · simp
 rw [h2,card_sdiff];simp
omit [Field F] in
lemma za7 (a:F):∑ p,(if p=a then qN else 1)=qN+(qN-1):=by
 have h:=(add_sum_erase (univ:Finset F)
   (fun p => if p=a then qN else 1) (mem_univ a)).symm
 rw [h,ite_eq_left rfl,erase_eq]
 have h2:∑ p∈univ \ {a},(if p=a then qN else 1)=#(univ \ {a}):=by
   trans ∑ p∈univ \ {a},(1:ℕ)
   · apply sum_congr rfl
     intro p hp
     rw [mem_sdiff,mem_singleton] at hp
     rw [ite_eq_right hp.2]
   · simp
 rw [h2,card_sdiff];simp
omit [Field F] in
lemma za8 (a:F):∑ p,(if p=a then qN else 0)=qN:=by
 simp
lemma za9 {θ:P2} {e:V4} (hd:det e≠0) (hr:rr θ e≠0):#(Z θ e)=qN-1:=by
 rw [← zaj]
 simp only [zat hd hr]
 exact za6 _
lemma zba {θ:P2} {e:V4} (hd:det e≠0) (hr:rr θ e=0):#(Z θ e)=qN:=by
 rw [← zaj]
 simp only [zay hd hr]
 simp
lemma zbb {θ:P2} {e:V4} (hd:det e=0) (hr:rr θ e≠0):#(Z θ e)=2*qN-1:=by
 rw [← zaj]
 simp only [zav hd hr]
 rw [za7]
 have hq:1≤qN:=Fintype.card_pos
 omega
lemma zbc {θ:P2} {e:V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0):#(Z θ e)=qN:=by
 rw [← zaj]
 simp only [za0 hr hn hm]
 exact za8 _
lemma zbd {θ:P2} {e:V4} (hr:rr θ e=0)
   (_hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0):#(Z θ e)=qN:=by
 rw [← zaj]
 simp only [za2 hr hn]
 simp
lemma zbe {θ:P2} {e:V4} (he:e≠0) (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3=0):#(Z θ e)=0:=by
 rw [← zaj]
 simp only [za5 he hr hm hn]
 simp
lemma zbf {θ:P2} {e:V4} (he:e≠0) (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3=0):Z θ e=∅ :=
 card_eq_zero.mp (zbe he hr hm hn)
omit [Field F] [Fintype F] in
lemma zbg (C C':Finset (P2)):PC C C'=PC C' C:=by
 apply card_bij (fun PQ _ => (PQ.2,PQ.1))
 · intro PQ hPQ
   simp only [mem_filter,mem_product] at hPQ ⊢
   exact ⟨⟨hPQ.1.2,hPQ.1.1⟩,fun h => hPQ.2.1 h.symm,fun h => hPQ.2.2 h.symm⟩
 · intro PQ _ PQ' _ h
   simp only [Prod.mk.injEq] at h
   exact Prod.ext h.2 h.1
 · intro PQ hPQ
   exact ⟨(PQ.2,PQ.1),by
     simp only [mem_filter,mem_product] at hPQ ⊢
     exact ⟨⟨hPQ.1.2,hPQ.1.1⟩,fun h => hPQ.2.1 h.symm,fun h => hPQ.2.2 h.symm⟩,rfl⟩
omit [Field F] [Fintype F] in
lemma zbh (C':Finset (P2)):PC ∅ C'=0:=by simp [PC]
omit [Field F] in
lemma zbi (C C':Finset (P2)):PC C C'+(∑ p,zah C p*zah C' p)+(∑ p',zai C p'*zai C' p')=#C*#C'+#(C ∩ C'):=by
 set A:Finset ((P2)×(P2)):=(C ×ˢ C').filter fun PQ => PQ.1.1=PQ.2.1 with hAdef
 set B:Finset ((P2)×(P2)):=(C ×ˢ C').filter fun PQ => PQ.1.2=PQ.2.2 with hBdef
 have hA:#A=∑ p,zah C p*zah C' p:=by
   rw [card_eq_sum_card_fiberwise (s:=A) (t:=univ)
     (f:=fun PQ => PQ.1.1) (fun PQ _ => mem_univ PQ.1.1)]
   apply sum_congr rfl
   intro p _
   have hfiber:A.filter (fun PQ => PQ.1.1=p)=(C.filter fun P => P.1=p) ×ˢ (C'.filter fun P => P.1=p):=by
     ext PQ
     obtain ⟨P,Q⟩:=PQ
     simp only [hAdef,mem_filter,mem_product]
     constructor
     · rintro ⟨⟨⟨hP,hQ⟩,hPQ⟩,hp⟩
       exact ⟨⟨hP,hp⟩,⟨hQ,by rw [← hPQ];exact hp⟩⟩
     · rintro ⟨⟨hP,hp⟩,⟨hQ,hq⟩⟩
       exact ⟨⟨⟨hP,hQ⟩,by rw [hp,hq]⟩,hp⟩
   rw [hfiber,card_product]
   rfl
 have hB:#B=∑ p',zai C p'*zai C' p':=by
   rw [card_eq_sum_card_fiberwise (s:=B) (t:=univ)
     (f:=fun PQ => PQ.1.2) (fun PQ _ => mem_univ PQ.1.2)]
   apply sum_congr rfl
   intro p' _
   have hfiber:B.filter (fun PQ => PQ.1.2=p')=(C.filter fun P => P.2=p') ×ˢ (C'.filter fun P => P.2=p'):=by
     ext PQ
     obtain ⟨P,Q⟩:=PQ
     simp only [hBdef,mem_filter,mem_product]
     constructor
     · rintro ⟨⟨⟨hP,hQ⟩,hPQ⟩,hp⟩
       exact ⟨⟨hP,hp⟩,⟨hQ,by rw [← hPQ];exact hp⟩⟩
     · rintro ⟨⟨hP,hp⟩,⟨hQ,hq⟩⟩
       exact ⟨⟨⟨hP,hQ⟩,by rw [hp,hq]⟩,hp⟩
   rw [hfiber,card_product]
   rfl
 have hAB:#(A ∩ B)=#(C ∩ C'):=by
   have hdiag:A ∩ B=(C ∩ C').image (fun P => (P,P)):=by
     ext PQ
     obtain ⟨P,Q⟩:=PQ
     simp only [hAdef,hBdef,mem_inter,mem_filter,mem_product,mem_image,Prod.mk.injEq]
     constructor
     · rintro ⟨⟨⟨hP,hQ⟩,h1⟩,⟨⟨-,-⟩,h2⟩⟩
       have hPQ:P=Q:=Prod.ext h1 h2
       exact ⟨P,⟨hP,by rw [hPQ];exact hQ⟩,rfl,hPQ⟩
     · rintro ⟨x,⟨hx,hx'⟩,rfl,rfl⟩
       exact ⟨⟨⟨hx,hx'⟩,rfl⟩,⟨⟨hx,hx'⟩,rfl⟩⟩
   rw [hdiag,card_image_of_injective]
   intro a b h
   exact congrArg Prod.fst h
 have hPC:PC C C'+#(A ∪ B)=#C*#C':=by
   have hcompl:(C ×ˢ C').filter (fun PQ => ¬(PQ.1.1≠PQ.2.1∧PQ.1.2≠PQ.2.2))=A ∪ B:=by
     ext PQ
     obtain ⟨P,Q⟩:=PQ
     simp only [hAdef,hBdef,mem_filter,mem_product,mem_union]
     constructor
     · rintro ⟨⟨hP,hQ⟩,h⟩
       by_cases h1:P.1=Q.1
       · exact Or.inl ⟨⟨hP,hQ⟩,h1⟩
       · right
         refine ⟨⟨hP,hQ⟩,?_⟩
         by_contra h2
         exact h ⟨h1,h2⟩
     · rintro (⟨⟨hP,hQ⟩,h1⟩ | ⟨⟨hP,hQ⟩,h2⟩)
       · exact ⟨⟨hP,hQ⟩,fun h => h.1 h1⟩
       · exact ⟨⟨hP,hQ⟩,fun h => h.2 h2⟩
   have h:=card_filter_add_card_filter_not (s:=C ×ˢ C')
     (p:=fun PQ => PQ.1.1≠PQ.2.1∧PQ.1.2≠PQ.2.2)
   rw [hcompl,card_product] at h
   exact h
 have hUnion:#(A ∪ B)+#(A ∩ B)=#A+#B:=card_union_add_card_inter A B
 omega
omit [Field F] in
lemma zbj (C C':Finset (P2)):(PC C C':ℤ)=(#C:ℤ)*(#C':ℤ)-(∑ p,(zah C p:ℤ)*(zah C' p:ℤ))-(∑ p',(zai C p':ℤ)*(zai C' p':ℤ))+(#(C ∩ C'):ℤ):=by
 have h:=zbi C C'
 have h2:((PC C C'+(∑ p,zah C p*zah C' p)+(∑ p',zai C p'*zai C' p'):ℕ):ℤ)=((#C*#C'+#(C ∩ C'):ℕ):ℤ):=by exact_mod_cast h
 push_cast at h2
 lc h2
private def ind (a p:F):ℤ:=if p=a then 1 else 0
omit [Field F] in
lemma zbk (a:F):∑ p,ind a p=1:=by simp [ind]
omit [Field F] in
lemma zbl (a b:F):∑ p,ind a p*ind b p=if a=b then 1 else 0:=by
 by_cases hab:a=b
 · subst hab
   rw [ite_eq_left rfl]
   trans ∑ p,ind a p
   · apply sum_congr rfl
     intro p _
     unfold ind
     split <;> simp
   · exact zbk a
 · rw [ite_eq_right hab]
   apply sum_eq_zero
   intro p _
   unfold ind
   by_cases hp:p=a
   · rw [ite_eq_left hp,ite_eq_right (fun h => hab (hp.symm.trans h)),mul_zero]
   · rw [ite_eq_right hp,zero_mul]
omit [Field F] [DecidableEq F] in
lemma zbm:∑ _p:F,(1:ℤ)=qZ:=by simp
omit [Field F] in
lemma zbn (a b:F):∑ p,(1-ind a p)*(1-ind b p)=qZ-2+(if a=b then 1 else 0):=by
 have h:(∑ p,(1-ind a p)*(1-ind b p))=∑ p,(1-ind a p-ind b p+ind a p*ind b p):=sum_congr rfl fun p _ => by ring
 rw [h,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,zbm,zbk,zbk,zbl]
 ring
omit [Field F] in
lemma zbo (a b:F):∑ p,(1+(qZ-1)*ind a p)*(1-ind b p)=2*qZ-2-(qZ-1)*(if a=b then 1 else 0):=by
 have h:(∑ p,(1+(qZ-1)*ind a p)*(1-ind b p))=∑ p,(1-ind b p+(qZ-1)*ind a p-(qZ-1)*(ind a p*ind b p)):=sum_congr rfl fun p _ => by ring
 rw [h,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,zbm,zbk,zbk,zbl]
 ring
omit [Field F] in
lemma zbp (a b:F):∑ p,(1+(qZ-1)*ind a p)*(1+(qZ-1)*ind b p)=3*qZ-2+(qZ-1) ^ 2*(if a=b then 1 else 0):=by
 have h:(∑ p,(1+(qZ-1)*ind a p)*(1+(qZ-1)*ind b p))=∑ p,(1+(qZ-1)*ind a p+(qZ-1)*ind b p+(qZ-1) ^ 2*(ind a p*ind b p)):=sum_congr rfl fun p _ => by ring
 rw [h,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,zbm,zbk,zbk,zbl]
 ring
omit [Field F] in
lemma zbq (a b:F):∑ p,(qZ*ind a p)*(1-ind b p)=qZ-qZ*(if a=b then 1 else 0):=by
 have h:(∑ p,(qZ*ind a p)*(1-ind b p))=∑ p,(qZ*ind a p-qZ*(ind a p*ind b p)):=sum_congr rfl fun p _ => by ring
 rw [h,sum_sub_distrib,← mul_sum,← mul_sum,zbk,zbl]
 ring
omit [Field F] in
lemma zbr (a b:F):∑ p,(qZ*ind a p)*(qZ*ind b p)=qZ ^ 2*(if a=b then 1 else 0):=by
 have h:(∑ p,(qZ*ind a p)*(qZ*ind b p))=∑ p,qZ ^ 2*(ind a p*ind b p):=sum_congr rfl fun p _ => by ring
 rw [h,← mul_sum,zbl]
omit [Field F] in
lemma zbs (a:F):∑ p,(1-ind a p)*(1:ℤ)=qZ-1:=by
 simp only [mul_one]
 rw [sum_sub_distrib,zbm,zbk]
omit [Field F] in
lemma zbt (a:F):∑ p,(1:ℤ)*(1-ind a p)=qZ-1:=by
 simp only [one_mul]
 rw [sum_sub_distrib,zbm,zbk]
omit [Field F] in
lemma zbu (a:F):∑ p,(1+(qZ-1)*ind a p)*(1:ℤ)=2*qZ-1:=by
 simp only [mul_one]
 rw [sum_add_distrib,← mul_sum,zbm,zbk]
 ring
omit [Field F] in
lemma zbv (a:F):∑ p,(qZ*ind a p)*(1:ℤ)=qZ:=by
 simp only [mul_one]
 rw [← mul_sum,zbk,mul_one]
omit [Field F] [DecidableEq F] in
lemma zbw:∑ _p:F,(1:ℤ)*1=qZ:=by
 simp
lemma zbx {θ:P2} {e:V4} (hd:det e≠0)
   (hr:rr θ e≠0) (p:F):(zah (Z θ e) p:ℤ)=1-ind (ps θ e) p:=by
 rw [zat hd hr]
 unfold ind
 split <;> simp
lemma zby {θ:P2} {e:V4} (hd:det e≠0)
   (hr:rr θ e≠0) (p':F):(zai (Z θ e) p':ℤ)=1-ind (qs θ e) p':=by
 rw [zau hd hr]
 unfold ind
 split <;> simp
lemma zbz {θ:P2} {e:V4} (hd:det e=0)
   (hr:rr θ e≠0) (p:F):(zah (Z θ e) p:ℤ)=1+(qZ-1)*ind (ps θ e) p:=by
 rw [zav hd hr]
 unfold ind
 split <;> simp
lemma zb0 {θ:P2} {e:V4} (hd:det e=0)
   (hr:rr θ e≠0) (p':F):(zai (Z θ e) p':ℤ)=1+(qZ-1)*ind (qs θ e) p':=by
 rw [zaw hd hr]
 unfold ind
 split <;> simp
lemma zb1 {θ:P2} {e:V4} (hd:det e≠0)
   (hr:rr θ e=0) (p:F):(zah (Z θ e) p:ℤ)=1:=by
 rw [zay hd hr];simp
lemma zb2 {θ:P2} {e:V4} (hd:det e≠0)
   (hr:rr θ e=0) (p':F):(zai (Z θ e) p':ℤ)=1:=by
 rw [zaz hd hr];simp
lemma zb3 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0) (p:F):(zah (Z θ e) p:ℤ)=qZ*ind (-e 3 / (e 2+θ.1*e 3)) p:=by
 rw [za0 hr hn hm]
 unfold ind
 split <;> simp
lemma zb4 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3≠0) (p':F):(zai (Z θ e) p':ℤ)=1:=by
 rw [za1 hr hm];simp
lemma zb5 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3≠0) (p:F):(zah (Z θ e) p:ℤ)=1:=by
 rw [za2 hr hn];simp
lemma zb6 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0) (p':F):(zai (Z θ e) p':ℤ)=qZ*ind (-e 3 / (e 1+θ.2*e 3)) p':=by
 rw [za3 hr hm hn]
 unfold ind
 split <;> simp
lemma zb7 {θ:P2} {e:V4} (hd:det e≠0)
   (hr:rr θ e≠0):(#(Z θ e):ℤ)=qZ-1:=by
 rw [za9 hd hr,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
lemma zb8 {θ:P2} {e:V4} (hd:det e≠0)
   (hr:rr θ e=0):(#(Z θ e):ℤ)=qZ:=by
 rw [zba hd hr]
lemma zb9 {θ:P2} {e:V4} (hd:det e=0)
   (hr:rr θ e≠0):(#(Z θ e):ℤ)=2*qZ-1:=by
 rw [zbb hd hr,Nat.cast_sub (by have h:=Fintype.card_pos (α:=F);omega)]
 push_cast
 ring
lemma zca {θ:P2} {e:V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0):(#(Z θ e):ℤ)=qZ:=by
 rw [zbc hr hn hm]
lemma zcb {θ:P2} {e:V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0):(#(Z θ e):ℤ)=qZ:=by
 rw [zbd hr hm hn]
lemma zcc {θ:P2} {e e':V4} (hd:det e≠0) (hr:rr θ e≠0)
   (hd':det e'≠0) (hr':rr θ e'≠0):(PC (Z θ e) (Z θ e'):ℤ)=qZ ^ 2-4*qZ+5-(if ps θ e=ps θ e' then 1 else 0)-(if qs θ e=qs θ e' then 1 else 0)+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zb7 hd hr,zb7 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=qZ-2+(if ps θ e=ps θ e' then 1 else 0):=by
   simp only [zbx hd hr,zbx hd' hr']
   exact zbn _ _
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=qZ-2+(if qs θ e=qs θ e' then 1 else 0):=by
   simp only [zby hd hr,zby hd' hr']
   exact zbn _ _
 rw [hrow,hcol]
 ring
lemma zcd {θ:P2} {e e':V4} (hd:det e≠0) (hr:rr θ e≠0)
   (hd':det e'≠0) (hr':rr θ e'=0):(PC (Z θ e) (Z θ e'):ℤ)=qZ ^ 2-3*qZ+2+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zb7 hd hr,zb8 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=qZ-1:=by
   simp only [zbx hd hr,zb1 hd' hr']
   exact zbs _
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=qZ-1:=by
   simp only [zby hd hr,zb2 hd' hr']
   exact zbs _
 rw [hrow,hcol]
 ring
lemma zce {θ:P2} {e e':V4} (hd:det e≠0) (hr:rr θ e=0)
   (hd':det e'≠0) (hr':rr θ e'=0):(PC (Z θ e) (Z θ e'):ℤ)=qZ ^ 2-2*qZ+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zb8 hd hr,zb8 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=qZ:=by
   simp only [zb1 hd hr,zb1 hd' hr']
   exact zbw
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=qZ:=by
   simp only [zb2 hd hr,zb2 hd' hr']
   exact zbw
 rw [hrow,hcol]
 ring
lemma zcf {θ:P2} {e e':V4} (hd:det e=0) (hr:rr θ e≠0)
   (hd':det e'≠0) (hr':rr θ e'≠0):(PC (Z θ e) (Z θ e'):ℤ)=2*qZ ^ 2-7*qZ+5+(qZ-1)*((if ps θ e=ps θ e' then 1 else 0)+(if qs θ e=qs θ e' then 1 else 0))+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zb9 hd hr,zb7 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=2*qZ-2-(qZ-1)*(if ps θ e=ps θ e' then 1 else 0):=by
   simp only [zbz hd hr,zbx hd' hr']
   exact zbo _ _
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=2*qZ-2-(qZ-1)*(if qs θ e=qs θ e' then 1 else 0):=by
   simp only [zb0 hd hr,zby hd' hr']
   exact zbo _ _
 rw [hrow,hcol]
 ring
lemma zcg {θ:P2} {e e':V4} (hd:det e=0) (hr:rr θ e≠0)
   (hd':det e'≠0) (hr':rr θ e'=0):(PC (Z θ e) (Z θ e'):ℤ)=2*qZ ^ 2-5*qZ+2+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zb9 hd hr,zb8 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=2*qZ-1:=by
   simp only [zbz hd hr,zb1 hd' hr']
   exact zbu _
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=2*qZ-1:=by
   simp only [zb0 hd hr,zb2 hd' hr']
   exact zbu _
 rw [hrow,hcol]
 ring
lemma zch {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0)
   (hd':det e'≠0) (hr':rr θ e'≠0):(PC (Z θ e) (Z θ e'):ℤ)=qZ ^ 2-3*qZ+1+qZ*(if -e 3 / (e 2+θ.1*e 3)=ps θ e' then 1 else 0)+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zca hr hn hm,zb7 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=qZ-qZ*(if -e 3 / (e 2+θ.1*e 3)=ps θ e' then 1 else 0):=by
   simp only [zb3 hr hn hm,zbx hd' hr']
   exact zbq _ _
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=qZ-1:=by
   simp only [zb4 hr hm,zby hd' hr']
   exact zbt _
 rw [hrow,hcol]
 ring
lemma zci {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0)
   (hd':det e'≠0) (hr':rr θ e'≠0):(PC (Z θ e) (Z θ e'):ℤ)=qZ ^ 2-3*qZ+1+qZ*(if -e 3 / (e 1+θ.2*e 3)=qs θ e' then 1 else 0)+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zcb hr hm hn,zb7 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=qZ-1:=by
   simp only [zb5 hr hn,zbx hd' hr']
   exact zbt _
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=qZ-qZ*(if -e 3 / (e 1+θ.2*e 3)=qs θ e' then 1 else 0):=by
   simp only [zb6 hr hm hn,zby hd' hr']
   exact zbq _ _
 rw [hrow,hcol]
 ring
lemma zcj {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0)
   (hd':det e'≠0) (hr':rr θ e'=0):(PC (Z θ e) (Z θ e'):ℤ)=qZ ^ 2-2*qZ+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zca hr hn hm,zb8 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=qZ:=by
   simp only [zb3 hr hn hm,zb1 hd' hr']
   exact zbv _
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=qZ:=by
   simp only [zb4 hr hm,zb2 hd' hr']
   exact zbw
 rw [hrow,hcol]
 ring
lemma zck {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0)
   (hd':det e'≠0) (hr':rr θ e'=0):(PC (Z θ e) (Z θ e'):ℤ)=qZ ^ 2-2*qZ+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zcb hr hm hn,zb8 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=qZ:=by
   simp only [zb5 hr hn,zb1 hd' hr']
   exact zbw
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=qZ:=by
   simp only [zb6 hr hm hn,zb2 hd' hr']
   exact zbv _
 rw [hrow,hcol]
 ring
lemma zcl {θ:P2} {e e':V4} (hd:det e=0) (hr:rr θ e≠0)
   (hd':det e'=0) (hr':rr θ e'≠0):(PC (Z θ e) (Z θ e'):ℤ)=4*qZ ^ 2-10*qZ+5-(qZ-1) ^ 2*((if ps θ e=ps θ e' then 1 else 0)+(if qs θ e=qs θ e' then 1 else 0))+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zb9 hd hr,zb9 hd' hr']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=3*qZ-2+(qZ-1) ^ 2*(if ps θ e=ps θ e' then 1 else 0):=by
   simp only [zbz hd hr,zbz hd' hr']
   exact zbp _ _
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=3*qZ-2+(qZ-1) ^ 2*(if qs θ e=qs θ e' then 1 else 0):=by
   simp only [zb0 hd hr,zb0 hd' hr']
   exact zbp _ _
 rw [hrow,hcol]
 ring
lemma zcm {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0)
   (hr':rr θ e'=0) (hn':e' 1+θ.2*e' 3=0) (hm':e' 2+θ.1*e' 3≠0):(PC (Z θ e) (Z θ e'):ℤ)=-qZ-qZ ^ 2*(if -e 3 / (e 2+θ.1*e 3)=-e' 3 / (e' 2+θ.1*e' 3) then 1 else 0)+qZ ^ 2+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zca hr hn hm,zca hr' hn' hm']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=qZ ^ 2*(if -e 3 / (e 2+θ.1*e 3)=-e' 3 / (e' 2+θ.1*e' 3) then 1 else 0):=by
   simp only [zb3 hr hn hm,zb3 hr' hn' hm']
   exact zbr _ _
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=qZ:=by
   simp only [zb4 hr hm,zb4 hr' hm']
   exact zbw
 rw [hrow,hcol]
 ring
lemma zcn {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0)
   (hr':rr θ e'=0) (hm':e' 2+θ.1*e' 3=0) (hn':e' 1+θ.2*e' 3≠0):(PC (Z θ e) (Z θ e'):ℤ)=-qZ-qZ ^ 2*(if -e 3 / (e 1+θ.2*e 3)=-e' 3 / (e' 1+θ.2*e' 3) then 1 else 0)+qZ ^ 2+(#(Z θ e ∩ Z θ e'):ℤ):=by
 rw [zbj,zcb hr hm hn,zcb hr' hm' hn']
 have hrow:(∑ p,(zah (Z θ e) p:ℤ)*(zah (Z θ e') p:ℤ))=qZ:=by
   simp only [zb5 hr hn,zb5 hr' hn']
   exact zbw
 have hcol:(∑ p',(zai (Z θ e) p':ℤ)*(zai (Z θ e') p':ℤ))=qZ ^ 2*(if -e 3 / (e 1+θ.2*e 3)=-e' 3 / (e' 1+θ.2*e' 3) then 1 else 0):=by
   simp only [zb6 hr hm hn,zb6 hr' hm' hn']
   exact zbr _ _
 rw [hrow,hcol]
 ring
lemma zco {θ:P2} {e e':V4} (he:e≠0) (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3=0):PC (Z θ e) (Z θ e')=0:=by
 rw [zbf he hr hm hn,zbh]
omit [Field F] [Fintype F] in
lemma zcp (a b:F):(if a=b then (1:ℤ) else 0)≤1:=by
 split_ifs <;> norm_num
omit [Field F] [Fintype F] in
lemma zcq (a b:F):(0:ℤ)≤(if a=b then 1 else 0):=by
 split_ifs <;> norm_num
lemma zcr {θ:P2} {e e':V4} (hd:det e≠0) (hr:rr θ e≠0)
   (hd':det e'≠0) (hr':rr θ e'≠0):qZ ^ 2-4*qZ+3+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zcc hd hr hd' hr']
 have h1:=zcp (ps θ e) (ps θ e')
 have h2:=zcp (qs θ e) (qs θ e')
 linarith
lemma zcs {θ:P2} {e e':V4} (hd:det e≠0) (hr:rr θ e≠0)
   (hd':det e'≠0) (hr':rr θ e'=0):qZ ^ 2-3*qZ+2+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zcd hd hr hd' hr']
lemma zct {θ:P2} {e e':V4} (hd:det e≠0) (hr:rr θ e=0)
   (hd':det e'≠0) (hr':rr θ e'=0):qZ ^ 2-2*qZ+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zce hd hr hd' hr']
lemma zcu {θ:P2} {e e':V4} (hd:det e=0) (hr:rr θ e≠0)
   (hd':det e'≠0) (hr':rr θ e'≠0):2*qZ ^ 2-7*qZ+5+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zcf hd hr hd' hr']
 have hq:(1:ℤ)≤qZ:=by
   exact_mod_cast Fintype.card_pos (α:=F)
 have h:=mul_nonneg (show (0:ℤ)≤qZ-1 by linarith)
   (add_nonneg (zcq (ps θ e) (ps θ e')) (zcq (qs θ e) (qs θ e')))
 linarith
lemma zcv {θ:P2} {e e':V4} (hd:det e=0) (hr:rr θ e≠0)
   (hd':det e'≠0) (hr':rr θ e'=0):2*qZ ^ 2-5*qZ+2+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zcg hd hr hd' hr']
lemma zcw {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0)
   (hd':det e'≠0) (hr':rr θ e'≠0):qZ ^ 2-3*qZ+1+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zch hr hn hm hd' hr']
 have h:=mul_nonneg (show (0:ℤ)≤qZ by positivity)
   (zcq (-e 3 / (e 2+θ.1*e 3)) (ps θ e'))
 linarith
lemma zcx {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0)
   (hd':det e'≠0) (hr':rr θ e'≠0):qZ ^ 2-3*qZ+1+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zci hr hm hn hd' hr']
 have h:=mul_nonneg (show (0:ℤ)≤qZ by positivity)
   (zcq (-e 3 / (e 1+θ.2*e 3)) (qs θ e'))
 linarith
lemma zcy {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0)
   (hd':det e'≠0) (hr':rr θ e'=0):qZ ^ 2-2*qZ+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zcj hr hn hm hd' hr']
lemma zcz {θ:P2} {e e':V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0)
   (hd':det e'≠0) (hr':rr θ e'=0):qZ ^ 2-2*qZ+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zck hr hm hn hd' hr']
lemma zc0 {θ:P2} {e e':V4} (hd:det e=0) (hr:rr θ e≠0)
   (hd':det e'=0) (hr':rr θ e'≠0):4*qZ ^ 2-10*qZ+5-(qZ-1) ^ 2*((if ps θ e=ps θ e' then 1 else 0)+(if qs θ e=qs θ e' then 1 else 0))+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
 rw [zcl hd hr hd' hr']
lemma zc1 {θ:P2} {e:V4} (hd:det e≠0) (hr:rr θ e≠0):(PC (Z θ e) (Z θ e):ℤ)=qZ ^ 2-3*qZ+2:=by
 rw [zcc hd hr hd hr,inter_self,zb7 hd hr]
 simp only [ite_eq_left]
 ring
lemma zc2 {θ:P2} {e:V4} (hd:det e≠0) (hr:rr θ e=0):(PC (Z θ e) (Z θ e):ℤ)=qZ*(qZ-1):=by
 rw [zce hd hr hd hr,inter_self,zb8 hd hr]
 ring
lemma zc3 {θ:P2} {e:V4} (hd:det e=0) (hr:rr θ e≠0):(PC (Z θ e) (Z θ e):ℤ)=2*(qZ-1) ^ 2:=by
 rw [zcl hd hr hd hr,inter_self,zb9 hd hr]
 simp only [ite_eq_left]
 ring
lemma zc4 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hn:e 1+θ.2*e 3=0) (hm:e 2+θ.1*e 3≠0):PC (Z θ e) (Z θ e)=0:=by
 have h:=zcm hr hn hm hr hn hm
 rw [inter_self,zca hr hn hm] at h
 simp only [ite_eq_left] at h
 have h2:(PC (Z θ e) (Z θ e):ℤ)=0:=by
   rw [h];ring
 exact_mod_cast h2
lemma zc5 {θ:P2} {e:V4} (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3≠0):PC (Z θ e) (Z θ e)=0:=by
 have h:=zcn hr hm hn hr hm hn
 rw [inter_self,zcb hr hm hn] at h
 simp only [ite_eq_left] at h
 have h2:(PC (Z θ e) (Z θ e):ℤ)=0:=by
   rw [h];ring
 exact_mod_cast h2
lemma zc6 {θ:P2} {e:V4} (he:e≠0) (hr:rr θ e=0)
   (hm:e 2+θ.1*e 3=0) (hn:e 1+θ.2*e 3=0):PC (Z θ e) (Z θ e)=0 :=
 zco he hr hm hn
omit [Fintype F] [DecidableEq F] in
lemma zc7 {c0 c1 c2 x y z:F} (hxy:x≠y) (hxz:x≠z)
   (hyz:y≠z) (hx:c0+c1*x+c2*x ^ 2=0)
   (hy:c0+c1*y+c2*y ^ 2=0) (hz:c0+c1*z+c2*z ^ 2=0):c2=0∧c1=0∧c0=0:=by
 have h1:c1+c2*(x+y)=0:=by
   have h:(x-y)*(c1+c2*(x+y))=0:=by lc hx-hy
   exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy)
 have h2:c1+c2*(x+z)=0:=by
   have h:(x-z)*(c1+c2*(x+z))=0:=by lc hx-hz
   exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxz)
 have h3:c2=0:=by
   have h:(y-z)*c2=0:=by lc h1-h2
   exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hyz)
 have h4:c1=0:=by lc h1-(x+y)*h3
 exact ⟨h3,h4,by lc hx-x*h4-x ^ 2*h3⟩
lemma zc8 {θ:P2} {e:V4} {ℓ:(P2)×(P2)}
   {x0 x1 x2:F} (he:e≠0) (hb1:ℓ.1.2≠0) (hb2:ℓ.2.2≠0)
   (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (h0:pt ℓ x0∈Z θ e) (h1:pt ℓ x1∈Z θ e) (h2:pt ℓ x2∈Z θ e):det e≠0∧rr θ e=0∧∀ x,pt ℓ x∈Z θ e:=by
 have eq:∀ x,pt ℓ x∈Z θ e→ (e 3+(e 2+θ.1*e 3)*ℓ.1.1+(e 1+θ.2*e 3)*ℓ.2.1+rr θ e*ℓ.1.1*ℓ.2.1)+((e 2+θ.1*e 3)*ℓ.1.2+(e 1+θ.2*e 3)*ℓ.2.2+rr θ e*(ℓ.1.1*ℓ.2.2+ℓ.1.2*ℓ.2.1))*x+(rr θ e*ℓ.1.2*ℓ.2.2)*x ^ 2=0:=by
   intro x hx
   have h:e 3+(e 2+θ.1*e 3)*(ℓ.1.1+ℓ.1.2*x)+(e 1+θ.2*e 3)*(ℓ.2.1+ℓ.2.2*x)+rr θ e*(ℓ.1.1+ℓ.1.2*x)*(ℓ.2.1+ℓ.2.2*x)=0:=zad.mp hx
   lc h
 obtain ⟨hC,hB,hA⟩:=zc7 h01 h02 h12 (eq x0 h0) (eq x1 h1) (eq x2 h2)
 have hr:rr θ e=0:=by simpa [hb1,hb2] using hC
 have hB':(e 2+θ.1*e 3)*ℓ.1.2+(e 1+θ.2*e 3)*ℓ.2.2=0:=by
   lc hB-(ℓ.1.1*ℓ.2.2+ℓ.1.2*ℓ.2.1)*hr
 have hA':e 3+(e 2+θ.1*e 3)*ℓ.1.1+(e 1+θ.2*e 3)*ℓ.2.1=0:=by
   lc hA-(ℓ.1.1*ℓ.2.1)*hr
 have hd:det e≠0:=by
   intro hd0
   have hmn:(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=0:=by
     have h:=zab θ e
     rw [hr,hd0] at h
     lc -h
   have hm:e 2+θ.1*e 3=0:=by
     rcases mul_eq_zero.mp hmn with hm | hn
     · exact hm
     · rw [hn,zero_mul,add_zero] at hB'
       exact (mul_eq_zero.mp hB').resolve_right hb1
   have hn:e 1+θ.2*e 3=0:=by
     rcases mul_eq_zero.mp hmn with hm' | hn
     · rw [hm',zero_mul,zero_add] at hB'
       exact (mul_eq_zero.mp hB').resolve_right hb2
     · exact hn
   have hk:e 3=0:=by
     rw [hm,hn,zero_mul,zero_mul,add_zero,add_zero] at hA'
     exact hA'
   exact he (zae hk hm hn hr)
 refine ⟨hd,hr,fun x => ?_⟩
 rw [zad]
 show e 3+(e 2+θ.1*e 3)*(ℓ.1.1+ℓ.1.2*x)+(e 1+θ.2*e 3)*(ℓ.2.1+ℓ.2.2*x)+rr θ e*(ℓ.1.1+ℓ.1.2*x)*(ℓ.2.1+ℓ.2.2*x)=0
 lc hA+x*hB+x ^ 2*hC
omit [Field F] [DecidableEq F] in
lemma zc9 (P:F→ F→ Prop) [∀ a b,Decidable (P a b)]:#(flt fun θ:P2 => P θ.1 θ.2)=∑ a,#(flt fun b => P a b):=by
 rw [card_filter,Fintype.sum_prod_type]
 apply sum_congr rfl
 intro a _
 rw [card_filter]
lemma zda {e:V4} (hd:det e≠0):#(flt fun θ:P2 => rr θ e=0)=if e 3=0 then qN else qN-1:=by
 have hfilter:(flt fun θ:P2 => rr θ e=0)=flt fun θ:P2 => (e 2+θ.1*e 3)*θ.2=-(e 0+θ.1*e 1):=by
   ext θ
   simp only [mem_filter,mem_univ,true_and]
   unfold rr
   constructor <;> intro h <;> lc h
 rw [hfilter,zc9 (fun a b => (e 2+a*e 3)*b=-(e 0+a*e 1))]
 by_cases h3:e 3=0
 · rw [ite_eq_left h3]
   have he2:e 2≠0:=by
     intro h
     apply hd
     simp [det,h3,h]
   trans ∑ _a:F,(1:ℕ)
   · apply sum_congr rfl
     intro a _
     rw [zak,ite_eq_left]
     simp [h3,he2]
   · simp
 · rw [ite_eq_right h3]
   trans ∑ a,(if a=-e 2 / e 3 then (0:ℕ) else 1)
   · apply sum_congr rfl
     intro a _
     by_cases ha:a=-e 2 / e 3
     · rw [ite_eq_left ha,zak,ite_eq_right (not_not_intro (show e 2+a*e 3=0 by
           rw [ha];field_simp;ring)),ite_eq_right]
       intro h
       apply hd
       have h2:e 0+a*e 1=0:=by lc -h
       rw [ha] at h2
       have hmul:(e 0+(-e 2 / e 3)*e 1)*e 3=0:=by rw [h2,zero_mul]
       have heq:(e 0+(-e 2 / e 3)*e 1)*e 3=det e:=by
         unfold det;field_simp;ring
       rw [heq] at hmul
       exact hmul
     · rw [ite_eq_right ha,zak,ite_eq_left]
       intro hcoeff
       apply ha
       rw [eq_div_iff h3]
       lc hcoeff
   · exact za6 _
omit [Field F] in
lemma zdb (a:F):#(univ \ {a})=qN-1:=by
 rw [card_sdiff];simp
lemma zdc {e:V4} (hd:det e=0) (he:e≠0):(qN-1) ^ 2≤#(flt fun θ:P2 => rr θ e≠0):=by
 by_cases h3:e 3≠0
 · have hfact:∀ θ:P2,rr θ e=e 3*(θ.1+e 2 / e 3)*(θ.2+e 1 / e 3):=by
     intro θ
     have hd':e 0*e 3-e 1*e 2=0:=hd
     unfold rr
     field_simp
     lc hd'
   have hfilt:(flt fun θ:P2 => rr θ e≠0)=(univ \ {-(e 2 / e 3)}) ×ˢ (univ \ {-(e 1 / e 3)}):=by
     ext θ
     simp only [mem_filter,mem_univ,true_and,mem_product,mem_sdiff,mem_singleton]
     rw [hfact θ]
     constructor
     · intro h
       have h12:=mul_ne_zero_iff.mp h
       have h1:=(mul_ne_zero_iff.mp h12.1).2
       exact ⟨fun hc => h1 (by rw [hc,neg_add_cancel]),fun hc => h12.2 (by rw [hc,neg_add_cancel])⟩
     · rintro ⟨h1,h2⟩
       exact mul_ne_zero (mul_ne_zero h3
         (fun hz => h1 (eq_neg_of_add_eq_zero_left hz)))
         (fun hz => h2 (eq_neg_of_add_eq_zero_left hz))
   rw [hfilt,card_product,zdb,zdb,pow_two]
 · push Not at h3
   by_cases h1:e 1≠0
   · have he2:e 2=0:=by
       have hd':e 0*e 3-e 1*e 2=0:=hd
       rw [h3] at hd'
       simp only [mul_zero,zero_sub,neg_eq_zero] at hd'
       exact (mul_eq_zero.mp hd').resolve_left h1
     have hfact:∀ θ:P2,rr θ e=e 1*(θ.1+e 0 / e 1):=by
       intro θ
       unfold rr
       rw [h3,he2]
       field_simp
       ring
     have hfilt:(flt fun θ:P2 => rr θ e≠0)=(univ \ {-(e 0 / e 1)}) ×ˢ univ:=by
       ext θ
       simp only [mem_filter,mem_univ,true_and,mem_product,mem_sdiff,mem_singleton]
       rw [hfact θ]
       constructor
       · intro h
         have h1':=(mul_ne_zero_iff.mp h).2
         exact ⟨fun hc => h1' (by rw [hc,neg_add_cancel]),trivial⟩
       · rintro ⟨h1',-⟩
         exact mul_ne_zero h1 (fun hz => h1' (eq_neg_of_add_eq_zero_left hz))
     rw [hfilt,card_product,zdb,card_univ,pow_two]
     exact Nat.mul_le_mul le_rfl (Nat.sub_le _ _)
   · push Not at h1
     by_cases h2:e 2≠0
     · have hfact:∀ θ:P2,rr θ e=e 2*(θ.2+e 0 / e 2):=by
         intro θ
         unfold rr
         rw [h3,h1]
         field_simp
         ring
       have hfilt:(flt fun θ:P2 => rr θ e≠0)=univ ×ˢ (univ \ {-(e 0 / e 2)}):=by
         ext θ
         simp only [mem_filter,mem_univ,true_and,mem_product,mem_sdiff,mem_singleton]
         rw [hfact θ]
         constructor
         · intro h
           have h2':=(mul_ne_zero_iff.mp h).2
           exact fun hc => h2' (by rw [hc,neg_add_cancel])
         · intro h2'
           exact mul_ne_zero h2 (fun hz => h2' (eq_neg_of_add_eq_zero_left hz))
       rw [hfilt,card_product,zdb,card_univ,pow_two]
       exact Nat.mul_le_mul (Nat.sub_le _ _) le_rfl
     · push Not at h2
       have he0:e 0≠0:=by
         intro h0
         apply he
         funext i
         fin_cases i <;> simp [h0,h1,h2,h3]
       have hfilt:(flt fun θ:P2 => rr θ e≠0)=univ:=by
         ext θ
         simp only [mem_filter,mem_univ,true_and]
         unfold rr
         rw [h3,h1,h2]
         simpa using he0
       rw [hfilt,card_univ,Fintype.card_prod,pow_two]
       exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
lemma zdd {e:V4} (hd:det e=0) (he:e≠0):#(flt fun θ:P2 => Z θ e=∅)≤1:=by
 have hsub:(flt fun θ:P2 => Z θ e=∅) ⊆
     {(-(e 2 / e 3),-(e 1 / e 3))}:=by
   intro θ hθ
   simp only [mem_filter,mem_univ,true_and] at hθ
   simp only [mem_singleton]
   have hm:e 2+θ.1*e 3=0:=by
     by_contra hm
     have hmem:(-e 3 / (e 2+θ.1*e 3),(0:F))∈Z θ e:=by
       rw [zad]
       show e 3+(e 2+θ.1*e 3)*(-e 3 / (e 2+θ.1*e 3))+(e 1+θ.2*e 3)*0+rr θ e*(-e 3 / (e 2+θ.1*e 3))*0=0
       have hmul:(e 2+θ.1*e 3)*(-e 3 / (e 2+θ.1*e 3))=-e 3:=by
         field_simp
       lc hmul
     rw [hθ] at hmem
     exact notMem_empty _ hmem
   have hn:e 1+θ.2*e 3=0:=by
     by_contra hn
     have hmem:((0:F),-e 3 / (e 1+θ.2*e 3))∈Z θ e:=by
       rw [zad]
       show e 3+(e 2+θ.1*e 3)*0+(e 1+θ.2*e 3)*(-e 3 / (e 1+θ.2*e 3))+rr θ e*0*(-e 3 / (e 1+θ.2*e 3))=0
       have hmul:(e 1+θ.2*e 3)*(-e 3 / (e 1+θ.2*e 3))=-e 3:=by
         field_simp
       lc hmul
     rw [hθ] at hmem
     exact notMem_empty _ hmem
   have hr:rr θ e=0:=by
     by_contra hr
     have hmem:(ps θ e,(0:F))∈Z θ e:=by
       rw [zad]
       show e 3+(e 2+θ.1*e 3)*ps θ e+(e 1+θ.2*e 3)*0+rr θ e*ps θ e*0=0
       have hconst:e 3+(e 2+θ.1*e 3)*ps θ e=0:=by
         have h:=zar hr
         rw [hd,mul_eq_zero] at h
         exact h.resolve_right hr
       lc hconst
     rw [hθ] at hmem
     exact notMem_empty _ hmem
   have he3:e 3≠0:=za4 he hr hm hn
   apply Prod.ext
   · show θ.1=-(e 2 / e 3)
     rw [← neg_div,eq_div_iff he3]
     lc hm
   · show θ.2=-(e 1 / e 3)
     rw [← neg_div,eq_div_iff he3]
     lc hn
 calc #(flt fun θ:P2 => Z θ e=∅)≤#{(-(e 2 / e 3),-(e 1 / e 3))}:=card_le_card hsub
   _=1:=card_singleton _
def ae (e:V4):Option F :=
 if e 3≠0 then some (-e 2 / e 3) else if e 1≠0 then some (-e 0 / e 1) else none
def be (e:V4):Option F :=
 if e 3≠0 then some (-e 1 / e 3) else if e 2≠0 then some (-e 0 / e 2) else none
omit [Fintype F] in
lemma zde (e:V4):(e 3≠0∧ae e=some (-e 2 / e 3))∨(e 3=0∧e 1≠0∧ae e=some (-e 0 / e 1))∨(e 3=0∧e 1=0∧ae e=none):=by
 by_cases h3:e 3≠0
 · exact Or.inl ⟨h3,by unfold ae;rw [ite_eq_left h3]⟩
 · push Not at h3
   by_cases h1:e 1≠0
   · exact Or.inr (Or.inl ⟨h3,h1,by
       unfold ae;rw [ite_eq_right (not_not_intro h3),ite_eq_left h1]⟩)
   · push Not at h1
     exact Or.inr (Or.inr ⟨h3,h1,by
       unfold ae;rw [ite_eq_right (not_not_intro h3),ite_eq_right (not_not_intro h1)]⟩)
omit [Fintype F] in
lemma zdf (e:V4):(e 3≠0∧be e=some (-e 1 / e 3))∨(e 3=0∧e 2≠0∧be e=some (-e 0 / e 2))∨(e 3=0∧e 2=0∧be e=none):=by
 by_cases h3:e 3≠0
 · exact Or.inl ⟨h3,by unfold be;rw [ite_eq_left h3]⟩
 · push Not at h3
   by_cases h2:e 2≠0
   · exact Or.inr (Or.inl ⟨h3,h2,by
       unfold be;rw [ite_eq_right (not_not_intro h3),ite_eq_left h2]⟩)
   · push Not at h2
     exact Or.inr (Or.inr ⟨h3,h2,by
       unfold be;rw [ite_eq_right (not_not_intro h3),ite_eq_right (not_not_intro h2)]⟩)
omit [Fintype F] [DecidableEq F] in
lemma zdg {e:V4} (hd:det e=0) (h3:e 3=0)
   (h1:e 1≠0):e 2=0:=by
 unfold det at hd
 rw [h3,mul_zero,zero_sub] at hd
 exact (mul_eq_zero.mp (neg_eq_zero.mp hd)).resolve_left h1
omit [Fintype F] [DecidableEq F] in
lemma zdh {e:V4} (hd:det e=0) (h3:e 3=0)
   (h2:e 2≠0):e 1=0:=by
 unfold det at hd
 rw [h3,mul_zero,zero_sub] at hd
 exact (mul_eq_zero.mp (neg_eq_zero.mp hd)).resolve_right h2
omit [Fintype F] in
lemma zdi {e:V4} (hd:det e=0) (he:e≠0) (θ:P2):rr θ e≠0↔ae e≠some θ.1∧be e≠some θ.2:=by
 rcases zde e with ⟨h3,hae⟩ | ⟨h3,h1,hae⟩ | ⟨h3,h1,hae⟩
 · have hbe:be e=some (-e 1 / e 3):=by
     rcases zdf e with ⟨-,h⟩ | ⟨h3',-,-⟩ | ⟨h3',-,-⟩
     · exact h
     · exact absurd h3' h3
     · exact absurd h3' h3
   rw [hae,hbe]
   have hmn:(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=e 3*rr θ e:=by
     have h:=zab θ e
     rw [hd,sub_eq_zero] at h
     exact h.symm
   constructor
   · intro hr
     constructor
     · intro hcon
       apply hr
       have ht:θ.1=-e 2 / e 3:=(Option.some_inj.mp hcon).symm
       have hm:e 2+θ.1*e 3=0:=by rw [ht];field_simp;ring
       have h0:e 3*rr θ e=0:=by rw [← hmn,hm,zero_mul]
       exact (mul_eq_zero.mp h0).resolve_left h3
     · intro hcon
       apply hr
       have ht:θ.2=-e 1 / e 3:=(Option.some_inj.mp hcon).symm
       have hn:e 1+θ.2*e 3=0:=by rw [ht];field_simp;ring
       have h0:e 3*rr θ e=0:=by rw [← hmn,hn,mul_zero]
       exact (mul_eq_zero.mp h0).resolve_left h3
   · rintro ⟨ha,hb⟩ hr
     have hm:e 2+θ.1*e 3≠0:=by
       intro hm
       apply ha
       congr 1
       rw [div_eq_iff h3]
       lc -hm
     have hn:e 1+θ.2*e 3≠0:=by
       intro hn
       apply hb
       congr 1
       rw [div_eq_iff h3]
       lc -hn
     have h0:(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=0:=by
       rw [hmn,hr,mul_zero]
     rcases mul_eq_zero.mp h0 with h | h
     · exact hm h
     · exact hn h
 · have he2:e 2=0:=zdg hd h3 h1
   have hbe:be e=none:=by
     rcases zdf e with ⟨h,-⟩ | ⟨-,h2,-⟩ | ⟨-,-,h⟩
     · exact absurd h3 h
     · exact absurd he2 h2
     · exact h
   rw [hae,hbe]
   have hrr:rr θ e=e 0+θ.1*e 1:=by unfold rr;rw [h3,he2];ring
   rw [hrr]
   constructor
   · intro hr
     refine ⟨?_,by simp⟩
     intro hcon
     apply hr
     have ht:θ.1=-e 0 / e 1:=(Option.some_inj.mp hcon).symm
     rw [ht];field_simp;ring
   · rintro ⟨ha,-⟩ hr
     apply ha
     congr 1
     rw [div_eq_iff h1]
     lc -hr
 · by_cases h2:e 2≠0
   · have hbe:be e=some (-e 0 / e 2):=by
       rcases zdf e with ⟨h,-⟩ | ⟨-,-,h⟩ | ⟨-,h2',-⟩
       · exact absurd h3 h
       · exact h
       · exact absurd h2' h2
     rw [hae,hbe]
     have hrr:rr θ e=e 0+θ.2*e 2:=by unfold rr;rw [h3,h1];ring
     rw [hrr]
     constructor
     · intro hr
       refine ⟨by simp,?_⟩
       intro hcon
       apply hr
       have ht:θ.2=-e 0 / e 2:=(Option.some_inj.mp hcon).symm
       rw [ht];field_simp;ring
     · rintro ⟨-,hb⟩ hr
       apply hb
       congr 1
       rw [div_eq_iff h2]
       lc -hr
   · push Not at h2
     have he0:e 0≠0:=by
       intro h0
       apply he
       funext i
       fin_cases i <;> simp [h0,h1,h2,h3]
     have hbe:be e=none:=by
       rcases zdf e with ⟨h,-⟩ | ⟨-,h2',-⟩ | ⟨-,-,h⟩
       · exact absurd h3 h
       · exact absurd h2 h2'
       · exact h
     rw [hae,hbe]
     have hrr:rr θ e=e 0:=by unfold rr;rw [h3,h1,h2];ring
     rw [hrr]
     simp [he0]
omit [Fintype F] in
lemma zdj {e:V4} {θ:P2} (hd:det e=0)
   (hr:rr θ e≠0) {a:F} (ha:ae e=some a):ps θ e=(a-θ.1)⁻¹:=by
 rcases zde e with ⟨h3,hae⟩ | ⟨h3,h1,hae⟩ | ⟨h3,h1,hae⟩
 · rw [hae] at ha
   injection ha with ha
   subst ha
   have hmn:(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=e 3*rr θ e:=by
     have h:=zab θ e
     rw [hd,sub_eq_zero] at h
     exact h.symm
   apply eq_inv_of_mul_eq_one_left
   have haθ:-e 2 / e 3-θ.1=-(e 2+θ.1*e 3) / e 3:=by field_simp;ring
   rw [haθ]
   unfold ps
   rw [div_mul_div_comm,neg_mul_neg,div_eq_one_iff_eq (mul_ne_zero hr h3)]
   lc hmn
 · rw [hae] at ha
   injection ha with ha
   subst ha
   have he2:e 2=0:=zdg hd h3 h1
   have hrr:rr θ e=e 0+θ.1*e 1:=by unfold rr;rw [h3,he2];ring
   apply eq_inv_of_mul_eq_one_left
   have haθ:-e 0 / e 1-θ.1=-(rr θ e) / e 1:=by
     rw [hrr];field_simp;ring
   rw [haθ]
   unfold ps
   rw [h3,mul_zero,add_zero]
   field_simp
 · rw [hae] at ha
   simp at ha
omit [Fintype F] in
lemma zdk {e:V4} {θ:P2} (ha:ae e=none):ps θ e=0:=by
 rcases zde e with ⟨-,hae⟩ | ⟨-,-,hae⟩ | ⟨h3,h1,-⟩
 · rw [hae] at ha;simp at ha
 · rw [hae] at ha;simp at ha
 · unfold ps
   rw [h1,h3]
   simp
omit [Fintype F] in
lemma zdl {e:V4} {θ:P2} (hd:det e=0)
   (hr:rr θ e≠0) {b:F} (hb:be e=some b):qs θ e=(b-θ.2)⁻¹:=by
 rcases zdf e with ⟨h3,hbe⟩ | ⟨h3,h2,hbe⟩ | ⟨h3,h2,hbe⟩
 · rw [hbe] at hb
   injection hb with hb
   subst hb
   have hmn:(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=e 3*rr θ e:=by
     have h:=zab θ e
     rw [hd,sub_eq_zero] at h
     exact h.symm
   apply eq_inv_of_mul_eq_one_left
   have hbθ:-e 1 / e 3-θ.2=-(e 1+θ.2*e 3) / e 3:=by field_simp;ring
   rw [hbθ]
   unfold qs
   rw [div_mul_div_comm,neg_mul_neg,div_eq_one_iff_eq (mul_ne_zero hr h3)]
   lc hmn
 · rw [hbe] at hb
   injection hb with hb
   subst hb
   have hrr:rr θ e=e 0+θ.2*e 2:=by
     have he1:e 1=0:=zdh hd h3 h2
     unfold rr;rw [h3,he1];ring
   apply eq_inv_of_mul_eq_one_left
   have hbθ:-e 0 / e 2-θ.2=-(rr θ e) / e 2:=by
     rw [hrr];field_simp;ring
   rw [hbθ]
   unfold qs
   rw [h3,mul_zero,add_zero]
   field_simp
 · rw [hbe] at hb
   simp at hb
omit [Fintype F] in
lemma zdm {e:V4} {θ:P2} (hb:be e=none):qs θ e=0:=by
 rcases zdf e with ⟨-,hbe⟩ | ⟨-,-,hbe⟩ | ⟨h3,h2,-⟩
 · rw [hbe] at hb;simp at hb
 · rw [hbe] at hb;simp at hb
 · unfold qs
   rw [h2,h3]
   simp
omit [Fintype F] in
lemma zdn {e e':V4} {θ:P2} (hd:det e=0)
   (he:e≠0) (hr:rr θ e≠0) (hd':det e'=0) (he':e'≠0)
   (hr':rr θ e'≠0):ps θ e=ps θ e'↔ae e=ae e':=by
 cases ha:ae e with
 | none =>
   cases ha':ae e' with
   | none =>
     rw [zdk ha,zdk ha']
     simp
   | some a' =>
     rw [zdk ha,zdj hd' hr' ha']
     constructor
     · intro h
       have hne:a'≠θ.1:=fun hc =>
         ((zdi hd' he' θ).mp hr').1 (by rw [ha',hc])
       exact (inv_ne_zero (sub_ne_zero.mpr hne) h.symm).elim
     · intro h
       simp at h
 | some a =>
   cases ha':ae e' with
   | none =>
     rw [zdj hd hr ha,zdk ha']
     constructor
     · intro h
       have hne:a≠θ.1:=fun hc =>
         ((zdi hd he θ).mp hr).1 (by rw [ha,hc])
       exact (inv_ne_zero (sub_ne_zero.mpr hne) h).elim
     · intro h
       simp at h
   | some a' =>
     rw [zdj hd hr ha,zdj hd' hr' ha']
     constructor
     · intro h
       congr 1
       have h2:=inv_injective h
       lc h2
     · intro h
       injection h with h
       rw [h]
omit [Fintype F] in
lemma zdo {e e':V4} {θ:P2} (hd:det e=0)
   (he:e≠0) (hr:rr θ e≠0) (hd':det e'=0) (he':e'≠0)
   (hr':rr θ e'≠0):qs θ e=qs θ e'↔be e=be e':=by
 cases hb:be e with
 | none =>
   cases hb':be e' with
   | none =>
     rw [zdm hb,zdm hb']
     simp
   | some b' =>
     rw [zdm hb,zdl hd' hr' hb']
     constructor
     · intro h
       have hne:b'≠θ.2:=fun hc =>
         ((zdi hd' he' θ).mp hr').2 (by rw [hb',hc])
       exact (inv_ne_zero (sub_ne_zero.mpr hne) h.symm).elim
     · intro h
       simp at h
 | some b =>
   cases hb':be e' with
   | none =>
     rw [zdl hd hr hb,zdm hb']
     constructor
     · intro h
       have hne:b≠θ.2:=fun hc =>
         ((zdi hd he θ).mp hr).2 (by rw [hb,hc])
       exact (inv_ne_zero (sub_ne_zero.mpr hne) h).elim
     · intro h
       simp at h
   | some b' =>
     rw [zdl hd hr hb,zdl hd' hr' hb']
     constructor
     · intro h
       congr 1
       have h2:=inv_injective h
       lc h2
     · intro h
       injection h with h
       rw [h]
omit [Field F] [Fintype F] [DecidableEq F] in
lemma zdp (a:Option F) (t:F):t∈a.toFinset↔a=some t:=by
 cases a <;> simp [eq_comm]
omit [Field F] [Fintype F] [DecidableEq F] in
lemma zdq (a:Option F):#(a.toFinset)≤1:=by
 cases a <;> simp
omit [Fintype F] in
lemma zdr {e:V4} (hd:det e=0) (he:e≠0) (θ:P2):rr θ e≠0↔θ.1∉(ae e).toFinset∧θ.2∉(be e).toFinset:=by
 rw [zdi hd he θ]
 simp only [zdp,ne_eq]
def zds (x0 x1 x2:F) (C:Finset (P2)):Finset ((P2)×(P2)) :=
 flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x0∈C∧pt ℓ x1∈C∧pt ℓ x2∈C
lemma zdt {e:V4} {x0 x1 x2:F}
   (he:e≠0) (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (θ:P2) (hr:rr θ e≠0):#(zds x0 x1 x2 (Z θ e))=0:=by
 rw [card_eq_zero]
 apply eq_empty_of_forall_notMem
 intro ℓ hℓ
 simp only [zds,mem_filter,mem_univ,true_and] at hℓ
 obtain ⟨-,hr0,-⟩:=zc8 he hℓ.1 hℓ.2.1 h01 h02 h12
   hℓ.2.2.1 hℓ.2.2.2.1 hℓ.2.2.2.2
 exact hr hr0
lemma zdu {e:V4} {x0 x1 x2:F}
   (he:e≠0) (hd:det e=0) (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (θ:P2):#(zds x0 x1 x2 (Z θ e))=0:=by
 rw [card_eq_zero]
 apply eq_empty_of_forall_notMem
 intro ℓ hℓ
 simp only [zds,mem_filter,mem_univ,true_and] at hℓ
 obtain ⟨hd0,-,-⟩:=zc8 he hℓ.1 hℓ.2.1 h01 h02 h12
   hℓ.2.2.1 hℓ.2.2.2.1 hℓ.2.2.2.2
 exact hd0 hd
def zdv (m n y:F) (P:P2) (b:F):(P2)×(P2) :=
 ((P.1-b*y,b),(P.2-(-(m*b) / n)*y,-(m*b) / n))
omit [Fintype F] [DecidableEq F] in
lemma zdw (m n y:F) (P:P2) (b x:F):pt (zdv m n y P b) x=(P.1+b*(x-y),P.2+(-(m*b) / n)*(x-y)):=by
 simp only [pt,zdv,Prod.ext_iff]
 constructor <;> ring
lemma zdx {e:V4} {x0 x1 x2:F}
   (hd:det e≠0) (h01:x0≠x1) (_h02:x0≠x2) (_h12:x1≠x2)
   (θ:P2) (hr:rr θ e=0):#(zds x0 x1 x2 (Z θ e))=qN*(qN-1):=by
 obtain ⟨hm,hn⟩:=zax hd hr
 have htangent:∀ ℓ:(P2)×(P2),ℓ∈zds x0 x1 x2 (Z θ e)→ (e 2+θ.1*e 3)*ℓ.1.2+(e 1+θ.2*e 3)*ℓ.2.2=0:=by
   intro ℓ hℓ
   simp only [zds,mem_filter,mem_univ,true_and] at hℓ
   have h0:e 3+(e 2+θ.1*e 3)*(ℓ.1.1+ℓ.1.2*x0)+(e 1+θ.2*e 3)*(ℓ.2.1+ℓ.2.2*x0)=0:=by
     have h:=zad.mp hℓ.2.2.1
     rw [hr] at h
     simpa only [pt,zero_mul,add_zero] using h
   have h1:e 3+(e 2+θ.1*e 3)*(ℓ.1.1+ℓ.1.2*x1)+(e 1+θ.2*e 3)*(ℓ.2.1+ℓ.2.2*x1)=0:=by
     have h:=zad.mp hℓ.2.2.2.1
     rw [hr] at h
     simpa only [pt,zero_mul,add_zero] using h
   have hdiff:(x0-x1)*((e 2+θ.1*e 3)*ℓ.1.2+(e 1+θ.2*e 3)*ℓ.2.2)=0:=by lc h0-h1
   exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h01)
 have hbij:#(zds x0 x1 x2 (Z θ e))=#(Z θ e ×ˢ (univ \ {(0:F)})):=by
   apply card_bij (fun ℓ _ => (pt ℓ x0,ℓ.1.2))
   · intro ℓ hℓ
     simp only [zds,mem_filter,mem_univ,true_and] at hℓ
     simp only [mem_product,mem_sdiff,mem_univ,mem_singleton,true_and]
     exact ⟨hℓ.2.2.1,hℓ.1⟩
   · intro ℓ hℓ ℓ' hℓ' h
     simp only [Prod.mk.injEq] at h
     obtain ⟨hP,hb⟩:=h
     have hf:ℓ.1.1+ℓ.1.2*x0=ℓ'.1.1+ℓ'.1.2*x0:=congrArg Prod.fst hP
     have hs:ℓ.2.1+ℓ.2.2*x0=ℓ'.2.1+ℓ'.2.2*x0:=congrArg Prod.snd hP
     have ht:=htangent ℓ hℓ
     have ht':=htangent ℓ' hℓ'
     have hb2:ℓ.2.2=ℓ'.2.2:=by
       have h0:(e 1+θ.2*e 3)*(ℓ.2.2-ℓ'.2.2)=0:=by
         lc ht-ht'-(e 2+θ.1*e 3)*hb
       have:=(mul_eq_zero.mp h0).resolve_left hn
       lc this
     obtain ⟨⟨a1,b1⟩,⟨a2,b2⟩⟩:=ℓ
     obtain ⟨⟨a1',b1'⟩,⟨a2',b2'⟩⟩:=ℓ'
     dsimp only at hf hs hb hb2
     simp only [Prod.mk.injEq]
     exact ⟨⟨by lc hf-x0*hb,hb⟩,⟨by lc hs-x0*hb2,hb2⟩⟩
   · intro Pb hPb
     obtain ⟨P,b⟩:=Pb
     simp only [mem_product,mem_sdiff,mem_univ,mem_singleton,true_and] at hPb
     obtain ⟨hP,hb⟩:=hPb
     refine ⟨zdv (e 2+θ.1*e 3) (e 1+θ.2*e 3) x0 P b,?_,?_⟩
     · simp only [zds,mem_filter,mem_univ,true_and]
       have hP':e 3+(e 2+θ.1*e 3)*P.1+(e 1+θ.2*e 3)*P.2=0:=by
         have h:=zad.mp hP
         rw [hr] at h
         simpa only [zero_mul,add_zero] using h
       have hnb2:(e 1+θ.2*e 3)*(-((e 2+θ.1*e 3)*b) / (e 1+θ.2*e 3))=-((e 2+θ.1*e 3)*b):=by field_simp
       have hmem:∀ x:F,pt (zdv (e 2+θ.1*e 3) (e 1+θ.2*e 3) x0 P b) x∈Z θ e:=by
         intro x
         rw [zad,zdw]
         show e 3+(e 2+θ.1*e 3)*(P.1+b*(x-x0))+(e 1+θ.2*e 3)*(P.2+(-((e 2+θ.1*e 3)*b) /
               (e 1+θ.2*e 3))*(x-x0))+rr θ e*(P.1+b*(x-x0))*(P.2+(-((e 2+θ.1*e 3)*b) / (e 1+θ.2*e 3))*(x-x0))=0
         simp only [hr,zero_mul,add_zero]
         lc hP'+(x-x0)*hnb2
       refine ⟨hb,?_,hmem x0,hmem x1,hmem x2⟩
       show (-((e 2+θ.1*e 3)*b) / (e 1+θ.2*e 3))≠0
       exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hm hb)) hn
     · show (pt (zdv (e 2+θ.1*e 3) (e 1+θ.2*e 3) x0 P b) x0,b)=(P,b)
       rw [zdw]
       simp only [sub_self,mul_zero,add_zero]
 rw [hbij,card_product,zba hd hr,zdb]
lemma zdy {e:V4} (hd:det e≠0):(qN) ^ 2*(qN-1)≤∑ θ,#(Z θ e):=by
 have hper:∀ θ:P2,qN-1≤#(Z θ e):=by
   intro θ
   by_cases hr:rr θ e=0
   · rw [zba hd hr]
     exact Nat.sub_le _ _
   · rw [za9 hd hr]
 calc (qN) ^ 2*(qN-1)=∑ _θ:P2,(qN-1):=by
       rw [sum_const,card_univ,Fintype.card_prod,smul_eq_mul,pow_two]
   _≤∑ θ,#(Z θ e):=sum_le_sum fun θ _ => hper θ
lemma zdz {e:V4} (hd:det e=0) (he:e≠0):(qN-1) ^ 2*(2*qN-1)≤∑ θ,#(Z θ e):=by
 have hsub:∑ θ∈flt (fun θ:P2 => rr θ e≠0),#(Z θ e)≤∑ θ,#(Z θ e):=sum_le_sum_of_subset_of_nonneg (subset_univ _)
     (fun θ _ _ => Nat.zero_le _)
 have hX:∑ θ∈flt (fun θ:P2 => rr θ e≠0),#(Z θ e)=#(flt (fun θ:P2 => rr θ e≠0))*(2*qN-1):=by
   rw [sum_congr rfl (g:=fun _ => 2*qN-1)
     (fun θ hθ => zbb hd (by
       simpa using (mem_filter.mp hθ).2)),sum_const,smul_eq_mul]
 calc (qN-1) ^ 2*(2*qN-1)≤#(flt (fun θ:P2 => rr θ e≠0))*(2*qN-1):=Nat.mul_le_mul (zdc hd he) le_rfl
   _=∑ θ∈flt (fun θ:P2 => rr θ e≠0),#(Z θ e):=hX.symm
   _≤∑ θ,#(Z θ e):=hsub
def zd0 (a b:Option F):V4 :=
 match a,b with
 | some a,some b => ![a*b,-b,-a,1]
 | some a,none => ![-a,1,0,0]
 | none,some b => ![-b,0,1,0]
 | none,none => ![1,0,0,0]
omit [Fintype F] in
lemma zd1 {e:V4} (hd:det e=0) (he:e≠0):∃ s:F,s≠0∧e=s•zd0 (ae e) (be e):=by
 by_cases h3:e 3≠0
 · have hae:ae e=some (-e 2 / e 3):=by simp [ae,h3]
   have hbe:be e=some (-e 1 / e 3):=by simp [be,h3]
   have hd':e 0*e 3=e 1*e 2:=by
     unfold det at hd
     lc hd
   refine ⟨e 3,h3,?_⟩
   rw [hae,hbe]
   funext i
   fin_cases i <;> simp [zd0,Pi.smul_apply,smul_eq_mul,h3] <;> try field_simp
   lc hd'
 · push Not at h3
   by_cases h1:e 1≠0
   · have he2:e 2=0:=zdg hd h3 h1
     have hae:ae e=some (-e 0 / e 1):=by simp [ae,h3,h1]
     have hbe:be e=none:=by simp [be,h3,he2]
     refine ⟨e 1,h1,?_⟩
     rw [hae,hbe]
     funext i
     fin_cases i <;> simp [zd0,Pi.smul_apply,smul_eq_mul,h3,he2,h1] <;> try field_simp
   · push Not at h1
     by_cases h2:e 2≠0
     · have hae:ae e=none:=by simp [ae,h3,h1]
       have hbe:be e=some (-e 0 / e 2):=by simp [be,h3,h2]
       refine ⟨e 2,h2,?_⟩
       rw [hae,hbe]
       funext i
       fin_cases i <;> simp [zd0,Pi.smul_apply,smul_eq_mul,h3,h1,h2] <;> field_simp
     · push Not at h2
       have he0:e 0≠0:=by
         intro h0
         apply he
         funext i
         fin_cases i <;> simp [h0,h1,h2,h3]
       have hae:ae e=none:=by simp [ae,h3,h1]
       have hbe:be e=none:=by simp [be,h3,h2]
       refine ⟨e 0,he0,?_⟩
       rw [hae,hbe]
       funext i
       fin_cases i <;> simp [zd0,Pi.smul_apply,smul_eq_mul,h1,h2,h3]
omit [Fintype F] in
lemma zd2 {e e':V4} (hd:det e=0)
   (he:e≠0) (hd':det e'=0) (he':e'≠0) (hae:ae e=ae e')
   (hbe:be e=be e'):∃ s:F,s≠0∧e'=s•e:=by
 obtain ⟨s,hs,heq⟩:=zd1 hd he
 obtain ⟨s',hs',heq'⟩:=zd1 hd' he'
 rw [← hae,← hbe] at heq'
 refine ⟨s' / s,div_ne_zero hs' hs,?_⟩
 calc e'=s'•zd0 (ae e) (be e):=heq'
   _=(s' / s)•(s•zd0 (ae e) (be e)):=by
       rw [smul_smul,div_mul_cancel₀ _ hs]
   _=(s' / s)•e:=by rw [← heq]
omit [Field F] [Fintype F] in
lemma zd3 {a a':Option F}:a.toFinset=a'.toFinset↔a=a':=by
 constructor
 · intro h
   cases a with
   | none =>
     cases a' with
     | none => rfl
     | some y => simp at h
   | some x =>
     cases a' with
     | none => simp at h
     | some y =>
       have hxy:x=y:=by simpa using h
       rw [hxy]
 · intro h
   rw [h]
omit [Fintype F] in
lemma zd4 {e e':V4}
   (hd:det e=0) (he:e≠0) (hd':det e'=0) (he':e'≠0)
   (hnotprop:∀ s:F,e'≠s•e):¬((ae e).toFinset=(ae e').toFinset∧(be e).toFinset=(be e').toFinset):=by
 rintro ⟨ha,hb⟩
 obtain ⟨s,-,hs⟩:=zd2 hd he hd' he'
   (zd3.mp ha) (zd3.mp hb)
 exact hnotprop s hs
def zd5 (θ:P2) (u v:V4):ℕ :=
 (if det u≠0∧rr θ u=0 then 1 else 0)+(if det v≠0∧rr θ v=0 then 1 else 0)+(if det (u-v)≠0∧rr θ (u-v)=0 then 1 else 0)
def zd6 (θ:P2) (u v:V4):ℕ:=#(Z θ u ∩ Z θ v)
def zd7 (u v:V4):ℕ :=
 (if u 3=0 then 1 else 0)+(if v 3=0 then 1 else 0)+(if (u-v) 3=0 then 1 else 0)
def zd8 (u v:V4):Prop:=∀ a b:F,a•u+b•v=0→ a=0∧b=0
def dot (c e:V4):F:=c 0*e 0+c 1*e 1+c 2*e 2+c 3*e 3
def W (u v:V4):Finset (V4) :=
 flt fun c => c 0*u 0+c 1*u 1+c 2*u 2+c 3*u 3=0∧c 0*v 0+c 1*v 1+c 2*v 2+c 3*v 3=0
def zd9 (c:V4):Prop :=
 c 0=1∨(c 0=0∧c 1=1)∨(c 0=0∧c 1=0∧c 2=1)∨(c 0=0∧c 1=0∧c 2=0∧c 3=1)
instance (c:V4):Decidable (zd9 c):=by
 unfold zd9;infer_instance
def zea (u v:V4):Finset F :=
 flt fun t => u 2+t*u 3=0∧v 2+t*v 3=0
def zeb (u v:V4):Finset F :=
 flt fun t => u 1+t*u 3=0∧v 1+t*v 3=0
def zec (u v:V4):Finset (P2) :=
 flt fun θ => rr θ u=0∧rr θ v=0
def Bp (u v:V4):ℕ:=if zd7 u v=3 then 1 else 0
def Ap (u v:V4):ℕ:=#(zea u v)+#(zeb u v)
def zed (u v:V4):ℕ:=#(zec u v)+Ap u v
def sig (u v:V4):ℕ:=zed u v+Bp u v
def zee (θ P:P2):V4 :=
 ![P.1*P.2,P.2*(1+θ.1*P.1),P.1*(1+θ.2*P.2),(1+θ.1*P.1)*(1+θ.2*P.2)]
def zef (u v:V4):ℕ:=∑ θ,zd6 θ u v
def zeg (u v:V4):ℕ:=∑ θ,zd5 θ u v*zd6 θ u v
def zeh (θ:P2) (e e':V4):ℕ :=
 if rr θ e≠0∧rr θ e'≠0∧ps θ e=ps θ e' then 1 else 0
def zei (θ:P2) (e e':V4):ℕ :=
 if rr θ e≠0∧rr θ e'≠0∧qs θ e=qs θ e' then 1 else 0
def zej (u v:V4):ℕ :=
 ∑ θ,((zeh θ u v+zeh θ u (u-v)+zeh θ v (u-v))+(zei θ u v+zei θ u (u-v)+zei θ v (u-v)))
section Basics
variable {u v:Fin 4→ F} {θ:F×F} {e:Fin 4→ F}
lemma zek {c:V4}:c∈W u v↔dot c u=0∧dot c v=0:=by
 simp [W,dot]
lemma zel (θ:P2) (e:V4) (p p':F):gv θ.1 θ.2 e p p'=e 3+(e 2+θ.1*e 3)*p+(e 1+θ.2*e 3)*p'+rr θ e*p*p':=by
 unfold gv rr;ring
lemma zem (θ:P2) (u v:V4):rr θ (u-v)=rr θ u-rr θ v:=by
 unfold rr;simp only [Pi.sub_apply];ring
lemma zen (a t:F) (e:V4):rr (a,t) e=(e 0+t*e 2)+a*(e 1+t*e 3):=by
 unfold rr;ring
lemma zeo (s b:F) (e:V4):rr (s,b) e=(e 0+s*e 1)+b*(e 2+s*e 3):=by
 unfold rr;ring
lemma zep (t:F) (e:V4):det e=e 3*(e 0+t*e 2)-e 2*(e 1+t*e 3):=by
 unfold det;ring
lemma zeq (s:F) (e:V4):det e=e 3*(e 0+s*e 1)-e 1*(e 2+s*e 3):=by
 unfold det;ring
lemma zer (θ P:P2) (e:V4):dot (zee θ P) e=gv θ.1 θ.2 e P.1 P.2:=by
 simp [dot,zee,gv];ring
lemma zes {θ P:P2}:zee θ P∈W u v↔P∈Z θ u∧P∈Z θ v:=by
 rw [zek,zer,zer,zac,zac]
lemma zet {t:F}:t∈zea u v↔u 2+t*u 3=0∧v 2+t*v 3=0:=by simp [zea]
lemma zeu {t:F}:t∈zeb u v↔u 1+t*u 3=0∧v 1+t*v 3=0:=by simp [zeb]
lemma zev {θ:P2}:θ∈zec u v↔rr θ u=0∧rr θ v=0:=by simp [zec]
lemma zew (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0):zd5 θ u v=3↔θ∈zec u v:=by
 rw [zev]
 unfold zd5
 rw [zem]
 constructor
 · intro h
   by_cases h1:rr θ u=0 <;> by_cases h2:rr θ v=0 <;> by_cases h3:rr θ u-rr θ v=0 <;> simp [hu,hv,hd,h1,h2,h3] at h ⊢
 · rintro ⟨h1,h2⟩
   simp [hu,hv,hd,h1,h2]
lemma zex (hu:det u≠0) (hv:det v≠0)
   (hd:det (u-v)≠0):#(flt fun θ => zd5 θ u v=3)=#(zec u v):=by
 congr 1
 ext θ
 simp [zew hu hv hd]
lemma zey:zd7 u v=0∨zd7 u v=1∨zd7 u v=3:=by
 unfold zd7
 by_cases h1:u 3=0 <;> by_cases h2:v 3=0 <;> by_cases h3:(u-v) 3=0 <;> simp only [h1,h2,h3,↓reduceIte] <;> norm_num
 all_goals
   first
     | (apply h3;simp [Pi.sub_apply,h1,h2])
     | (apply h2;simpa [Pi.sub_apply,h1] using h3)
     | (apply h1;simpa [Pi.sub_apply,h2] using h3)
lemma zez:Bp u v=1↔u 3=0∧v 3=0:=by
 unfold Bp zd7
 by_cases h1:u 3=0 <;> by_cases h2:v 3=0 <;> simp [h1,h2,Pi.sub_apply,sub_eq_zero]
 · split_ifs <;> simp_all
lemma ze0:Bp u v≤1:=by unfold Bp;split <;> omega
lemma ze1 (hu:det u≠0) (hv:det v≠0)
   (hd:det (u-v)≠0)
   (hz:u 3=0∨v 3=0∨(u-v) 3=0):Ap u v=0:=by
 have hA:zea u v=∅:=by
   rw [eq_empty_iff_forall_notMem]
   intro t ht
   rw [zet] at ht
   have hd':(u-v) 2+t*(u-v) 3=0:=by
     simp only [Pi.sub_apply];lc ht.1-ht.2
   rcases hz with h | h | h
   · rw [h,mul_zero,add_zero] at ht
     exact hu (by unfold det;rw [h,ht.1];ring)
   · rw [h,mul_zero,add_zero] at ht
     exact hv (by unfold det;rw [h,ht.2];ring)
   · rw [h,mul_zero,add_zero] at hd'
     exact hd (by unfold det;rw [h,hd'];ring)
 have hB:zeb u v=∅:=by
   rw [eq_empty_iff_forall_notMem]
   intro t ht
   rw [zeu] at ht
   have hd':(u-v) 1+t*(u-v) 3=0:=by
     simp only [Pi.sub_apply];lc ht.1-ht.2
   rcases hz with h | h | h
   · rw [h,mul_zero,add_zero] at ht
     exact hu (by unfold det;rw [h,ht.1];ring)
   · rw [h,mul_zero,add_zero] at ht
     exact hv (by unfold det;rw [h,ht.2];ring)
   · rw [h,mul_zero,add_zero] at hd'
     exact hd (by unfold det;rw [h,hd'];ring)
 unfold Ap;rw [hA,hB];simp
lemma ze2 (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0)
   (hz:zd7 u v=1∨zd7 u v=3):Ap u v=0:=by
 apply ze1 hu hv hd
 unfold zd7 at hz
 by_cases h1:u 3=0
 · exact Or.inl h1
 by_cases h2:v 3=0
 · exact Or.inr (Or.inl h2)
 right;right
 by_contra h3
 have h3':u 3-v 3≠0:=by simpa [Pi.sub_apply] using h3
 simp [h1,h2,h3'] at hz
end Basics
def ze3 (e e':V4) (t:F):F :=
 (e 1+t*e 3)*(e' 0+t*e' 2)-(e' 1+t*e' 3)*(e 0+t*e 2)
def ze4 (e e':V4) (s:F):F :=
 (e 2+s*e 3)*(e' 0+s*e' 1)-(e' 2+s*e' 3)*(e 0+s*e 1)
section Singular
variable {u v:Fin 4→ F}
lemma ze5 (hu:det u≠0):#(zea u v)≤1:=by
 rw [card_le_one]
 intro t ht t' ht'
 rw [zet] at ht ht'
 by_contra hne
 have hmul:(t-t')*u 3=0:=by lc ht.1-ht'.1
 have hu3:u 3=0:=(mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
 rw [hu3,mul_zero,add_zero] at ht
 exact hu (by unfold det;rw [hu3,ht.1];ring)
lemma ze6 (hu:det u≠0):#(zeb u v)≤1:=by
 rw [card_le_one]
 intro t ht t' ht'
 rw [zeu] at ht ht'
 by_contra hne
 have hmul:(t-t')*u 3=0:=by lc ht.1-ht'.1
 have hu3:u 3=0:=(mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
 rw [hu3,mul_zero,add_zero] at ht
 exact hu (by unfold det;rw [hu3,ht.1];ring)
lemma ze7 (hu:det u≠0):Set.InjOn Prod.snd ((zec u v):Set (P2)):=by
 intro θ hθ θ' hθ' hEq
 simp only [mem_coe] at hθ hθ'
 rw [zev] at hθ hθ'
 apply Prod.ext _ hEq
 by_contra hne
 have hsub:(θ.1-θ'.1)*(u 1+θ.2*u 3)=0:=by
   have h1:=hθ.1;have h2:=hθ'.1
   unfold rr at h1 h2
   lc h1-h2-(u 2+θ'.1*u 3)*hEq
 have hn:u 1+θ.2*u 3=0:=(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
 have hA:u 0+θ.2*u 2=0:=by
   have h1:=hθ.1;unfold rr at h1
   lc h1-θ.1*hn
 exact hu (by rw [zep θ.2 u,hA,hn];ring)
lemma ze8 (hu:det u≠0):Set.InjOn Prod.fst ((zec u v):Set (P2)):=by
 intro θ hθ θ' hθ' hEq
 simp only [mem_coe] at hθ hθ'
 rw [zev] at hθ hθ'
 apply Prod.ext hEq
 by_contra hne
 have hsub:(θ.2-θ'.2)*(u 2+θ.1*u 3)=0:=by
   have h1:=hθ.1;have h2:=hθ'.1
   unfold rr at h1 h2
   lc h1-h2-(u 1+θ'.2*u 3)*hEq
 have hm:u 2+θ.1*u 3=0:=(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
 have hB:u 0+θ.1*u 1=0:=by
   have h1:=hθ.1;unfold rr at h1
   lc h1-θ.2*hm
 exact hu (by rw [zeq θ.1 u,hB,hm];ring)
lemma ze9 {θ:P2} (hθ:θ∈zec u v):ze3 u v θ.2=0:=by
 rw [zev] at hθ
 have h1:=hθ.1;have h2:=hθ.2
 unfold rr at h1 h2
 unfold ze3
 lc (u 1+θ.2*u 3)*h2-(v 1+θ.2*v 3)*h1
lemma zfa {t:F} (ht:t∈zeb u v):ze3 u v t=0:=by
 rw [zeu] at ht
 unfold ze3;rw [ht.1,ht.2];ring
lemma zfb (hu:det u≠0) {t:F} (hF:ze3 u v t=0):t∈zeb u v∨∃ θ∈zec u v,θ.2=t:=by
 by_cases hn:u 1+t*u 3=0
 · left
   rw [zeu]
   refine ⟨hn,?_⟩
   have hA:u 0+t*u 2≠0:=by
     intro hA;exact hu (by rw [zep t u,hA,hn];ring)
   unfold ze3 at hF
   rw [hn] at hF
   simp only [zero_mul,zero_sub] at hF
   exact (mul_eq_zero.mp (neg_eq_zero.mp hF)).resolve_right hA
 · right
   refine ⟨(-(u 0+t*u 2) / (u 1+t*u 3),t),?_,rfl⟩
   rw [zev]
   constructor
   · rw [zen,div_mul_cancel₀ _ hn];ring
   · have hmul:(u 1+t*u 3)*rr (-(u 0+t*u 2) / (u 1+t*u 3),t) v=ze3 u v t:=by
       rw [zen];unfold ze3;field_simp;ring
     rw [hF] at hmul
     exact (mul_eq_zero.mp hmul).resolve_left hn
lemma zfc {θ:P2} (hθ:θ∈zec u v):ze4 u v θ.1=0:=by
 rw [zev] at hθ
 have h1:=hθ.1;have h2:=hθ.2
 unfold rr at h1 h2
 unfold ze4
 lc (u 2+θ.1*u 3)*h2-(v 2+θ.1*v 3)*h1
lemma zfd {s:F} (hs:s∈zea u v):ze4 u v s=0:=by
 rw [zet] at hs
 unfold ze4;rw [hs.1,hs.2];ring
lemma zfe (hu:det u≠0) {s:F} (hG:ze4 u v s=0):s∈zea u v∨∃ θ∈zec u v,θ.1=s:=by
 by_cases hm:u 2+s*u 3=0
 · left
   rw [zet]
   refine ⟨hm,?_⟩
   have hB:u 0+s*u 1≠0:=by
     intro hB;exact hu (by rw [zeq s u,hB,hm];ring)
   unfold ze4 at hG
   rw [hm] at hG
   simp only [zero_mul,zero_sub] at hG
   exact (mul_eq_zero.mp (neg_eq_zero.mp hG)).resolve_right hB
 · right
   refine ⟨(s,-(u 0+s*u 1) / (u 2+s*u 3)),?_,rfl⟩
   rw [zev]
   constructor
   · rw [zeo,div_mul_cancel₀ _ hm];ring
   · have hmul:(u 2+s*u 3)*rr (s,-(u 0+s*u 1) / (u 2+s*u 3)) v=ze4 u v s:=by
       rw [zeo];unfold ze4;field_simp;ring
     rw [hG] at hmul
     exact (mul_eq_zero.mp hmul).resolve_left hm
lemma zff (hu:det u≠0)
   (h0:u 1*v 0=v 1*u 0)
   (h1:u 1*v 2+u 3*v 0=v 1*u 2+v 3*u 0)
   (h2:u 3*v 2=v 3*u 2):∃ lam:F,v=lam•u:=by
 obtain ⟨lam,hv0,hv1⟩:∃ lam:F,v 0=lam*u 0∧v 1=lam*u 1:=by
   by_cases hu0:u 0=0
   · have hu1:u 1≠0:=by
       intro h;exact hu (by simp [det,hu0,h])
     refine ⟨v 1 / u 1,?_,(div_mul_cancel₀ _ hu1).symm⟩
     have hv0:v 0=0:=by
       have:u 1*v 0=0:=by rw [h0,hu0];ring
       exact (mul_eq_zero.mp this).resolve_left hu1
     rw [hv0,hu0];ring
   · refine ⟨v 0 / u 0,(div_mul_cancel₀ _ hu0).symm,?_⟩
     rw [div_mul_eq_mul_div,eq_div_iff hu0]
     lc -h0
 have hX1:u 1*(v 2-lam*u 2)-u 0*(v 3-lam*u 3)=0:=by
   lc h1-u 3*hv0+u 2*hv1
 have hX2:u 3*(v 2-lam*u 2)-u 2*(v 3-lam*u 3)=0:=by
   lc h2
 have hX:v 2-lam*u 2=0:=by
   have hmul:det u*(v 2-lam*u 2)=0:=by
     unfold det;lc -u 2*hX1+u 0*hX2
   exact (mul_eq_zero.mp hmul).resolve_left hu
 have hY:v 3-lam*u 3=0:=by
   have hmul:det u*(v 3-lam*u 3)=0:=by
     unfold det;lc -u 3*hX1+u 1*hX2
   exact (mul_eq_zero.mp hmul).resolve_left hu
 exact ⟨lam,by
   funext i;fin_cases i <;> simp only [Pi.smul_apply,smul_eq_mul]
   · exact hv0
   · exact hv1
   · exact sub_eq_zero.mp hX
   · exact sub_eq_zero.mp hY⟩
lemma zfg (hu:det u≠0)
   (h0:u 2*v 0=v 2*u 0)
   (h1:u 2*v 1+u 3*v 0=v 2*u 1+v 3*u 0)
   (h2:u 3*v 1=v 3*u 1):∃ lam:F,v=lam•u:=by
 obtain ⟨lam,hv0,hv2⟩:∃ lam:F,v 0=lam*u 0∧v 2=lam*u 2:=by
   by_cases hu0:u 0=0
   · have hu2:u 2≠0:=by
       intro h;exact hu (by simp [det,hu0,h])
     refine ⟨v 2 / u 2,?_,(div_mul_cancel₀ _ hu2).symm⟩
     have hv0:v 0=0:=by
       have:u 2*v 0=0:=by rw [h0,hu0];ring
       exact (mul_eq_zero.mp this).resolve_left hu2
     rw [hv0,hu0];ring
   · refine ⟨v 0 / u 0,(div_mul_cancel₀ _ hu0).symm,?_⟩
     rw [div_mul_eq_mul_div,eq_div_iff hu0]
     lc -h0
 have hX1:u 2*(v 1-lam*u 1)-u 0*(v 3-lam*u 3)=0:=by
   lc h1-u 3*hv0+u 1*hv2
 have hX2:u 3*(v 1-lam*u 1)-u 1*(v 3-lam*u 3)=0:=by
   lc h2
 have hX:v 1-lam*u 1=0:=by
   have hmul:det u*(v 1-lam*u 1)=0:=by
     unfold det;lc -u 1*hX1+u 0*hX2
   exact (mul_eq_zero.mp hmul).resolve_left hu
 have hY:v 3-lam*u 3=0:=by
   have hmul:det u*(v 3-lam*u 3)=0:=by
     unfold det;lc -u 3*hX1+u 2*hX2
   exact (mul_eq_zero.mp hmul).resolve_left hu
 exact ⟨lam,by
   funext i;fin_cases i <;> simp only [Pi.smul_apply,smul_eq_mul]
   · exact hv0
   · exact sub_eq_zero.mp hX
   · exact hv2
   · exact sub_eq_zero.mp hY⟩
lemma zfh (t:F):ze3 u v t=(u 1*v 0-v 1*u 0)+(u 1*v 2+u 3*v 0-(v 1*u 2+v 3*u 0))*t+(u 3*v 2-v 3*u 2)*t ^ 2:=by
 unfold ze3;ring
lemma zfi (s:F):ze4 u v s=(u 2*v 0-v 2*u 0)+(u 2*v 1+u 3*v 0-(v 2*u 1+v 3*u 0))*s+(u 3*v 1-v 3*u 1)*s ^ 2:=by
 unfold ze4;ring
lemma zfj (hI:zd8 u v) (hu:det u≠0):#(zec u v)+#(zeb u v)≤2:=by
 by_contra hlt
 have hlt:2<#(zec u v)+#(zeb u v):=Nat.lt_of_not_le hlt
 set R:=(zec u v).image Prod.snd ∪ zeb u v with hR
 have hdisj:Disjoint ((zec u v).image Prod.snd) (zeb u v):=by
   rw [disjoint_left]
   intro t ht1 ht2
   rw [mem_image] at ht1
   obtain ⟨θ,hθ,rfl⟩:=ht1
   rw [zev] at hθ
   rw [zeu] at ht2
   have hA:u 0+θ.2*u 2=0:=by
     have h1:=hθ.1;unfold rr at h1
     lc h1-θ.1*ht2.1
   exact hu (by rw [zep θ.2 u,hA,ht2.1];ring)
 have hcardR:#R=#(zec u v)+#(zeb u v):=by
   rw [hR,card_union_of_disjoint hdisj,card_image_of_injOn (ze7 hu)]
 obtain ⟨s,hs,hscard⟩:=exists_subset_card_eq (s:=R) (n:=3) (by omega)
 obtain ⟨t1,t2,t3,h12,h13,h23,rfl⟩:=card_eq_three.mp hscard
 have hroot:∀ t∈({t1,t2,t3}:Finset F),ze3 u v t=0:=by
   intro t ht
   have htR:t∈R:=hs ht
   rw [hR,mem_union] at htR
   rcases htR with htR | htR
   · rw [mem_image] at htR
     obtain ⟨θ,hθ,rfl⟩:=htR
     exact ze9 hθ
   · exact zfa htR
 have hr1:=hroot t1 (by simp)
 have hr2:=hroot t2 (by simp)
 have hr3:=hroot t3 (by simp)
 rw [zfh] at hr1 hr2 hr3
 obtain ⟨hc2,hc1,hc0⟩:=zc7 h12 h13 h23 hr1 hr2 hr3
 obtain ⟨lam,hv⟩:=zff hu
   (sub_eq_zero.mp hc0) (sub_eq_zero.mp hc1) (sub_eq_zero.mp hc2)
 have hzero:(-lam)•u+(1:F)•v=0:=by rw [hv];module
 exact one_ne_zero (hI (-lam) 1 hzero).2
lemma zfk (hI:zd8 u v) (hu:det u≠0):#(zec u v)+#(zea u v)≤2:=by
 by_contra hlt
 have hlt:2<#(zec u v)+#(zea u v):=Nat.lt_of_not_le hlt
 set R:=(zec u v).image Prod.fst ∪ zea u v with hR
 have hdisj:Disjoint ((zec u v).image Prod.fst) (zea u v):=by
   rw [disjoint_left]
   intro s hs1 hs2
   rw [mem_image] at hs1
   obtain ⟨θ,hθ,rfl⟩:=hs1
   rw [zev] at hθ
   rw [zet] at hs2
   have hB:u 0+θ.1*u 1=0:=by
     have h1:=hθ.1;unfold rr at h1
     lc h1-θ.2*hs2.1
   exact hu (by rw [zeq θ.1 u,hB,hs2.1];ring)
 have hcardR:#R=#(zec u v)+#(zea u v):=by
   rw [hR,card_union_of_disjoint hdisj,card_image_of_injOn (ze8 hu)]
 obtain ⟨s,hs,hscard⟩:=exists_subset_card_eq (s:=R) (n:=3) (by omega)
 obtain ⟨t1,t2,t3,h12,h13,h23,rfl⟩:=card_eq_three.mp hscard
 have hroot:∀ t∈({t1,t2,t3}:Finset F),ze4 u v t=0:=by
   intro t ht
   have htR:t∈R:=hs ht
   rw [hR,mem_union] at htR
   rcases htR with htR | htR
   · rw [mem_image] at htR
     obtain ⟨θ,hθ,rfl⟩:=htR
     exact zfc hθ
   · exact zfd htR
 have hr1:=hroot t1 (by simp)
 have hr2:=hroot t2 (by simp)
 have hr3:=hroot t3 (by simp)
 rw [zfi] at hr1 hr2 hr3
 obtain ⟨hc2,hc1,hc0⟩:=zc7 h12 h13 h23 hr1 hr2 hr3
 obtain ⟨lam,hv⟩:=zfg hu
   (sub_eq_zero.mp hc0) (sub_eq_zero.mp hc1) (sub_eq_zero.mp hc2)
 have hzero:(-lam)•u+(1:F)•v=0:=by rw [hv];module
 exact one_ne_zero (hI (-lam) 1 hzero).2
lemma zfl (hI:zd8 u v) (hu:det u≠0)
   {ta tb:F} {θ:P2} (ha:ta∈zea u v) (hb:tb∈zeb u v)
   (hθ:θ∈zec u v):False:=by
 rw [zet] at ha
 rw [zeu] at hb
 rw [zev] at hθ
 have hu3:u 3≠0:=by
   intro h
   rw [h,mul_zero,add_zero] at ha
   exact hu (by unfold det;rw [h,ha.1];ring)
 have hru:=hθ.1;have hrv:=hθ.2
 unfold rr at hru hrv
 have hzero:v 3•u+(-u 3)•v=0:=by
   funext i
   fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Fin.isValue]
   · show v 3*u 0+(-u 3)*v 0=0
     lc v 3*hru-u 3*hrv-θ.1*v 3*hb.1+θ.1*u 3*hb.2-θ.2*v 3*ha.1+θ.2*u 3*ha.2
   · show v 3*u 1+(-u 3)*v 1=0
     lc v 3*hb.1-u 3*hb.2
   · show v 3*u 2+(-u 3)*v 2=0
     lc v 3*ha.1-u 3*ha.2
   · show v 3*u 3+(-u 3)*v 3=0
     ring
 have h2:=(hI (v 3) (-u 3) hzero).2
 exact hu3 (neg_eq_zero.mp h2)
lemma zfm (hI:zd8 u v) (hu:det u≠0) (_hv:det v≠0)
   (hBp:Bp u v=1):#(zec u v)≤1:=by
 obtain ⟨hu3,hv3⟩:=zez.mp hBp
 rw [card_le_one]
 intro θ hθ θ' hθ'
 rw [zev] at hθ hθ'
 by_contra hne
 have hru:u 0+θ.1*u 1+θ.2*u 2=0:=by
   have h:=hθ.1;simp [rr,hu3] at h;lc h
 have hrv:v 0+θ.1*v 1+θ.2*v 2=0:=by
   have h:=hθ.2;simp [rr,hv3] at h;lc h
 have hru':u 0+θ'.1*u 1+θ'.2*u 2=0:=by
   have h:=hθ'.1;simp [rr,hu3] at h;lc h
 have hrv':v 0+θ'.1*v 1+θ'.2*v 2=0:=by
   have h:=hθ'.2;simp [rr,hv3] at h;lc h
 have hdu:(θ.1-θ'.1)*u 1+(θ.2-θ'.2)*u 2=0:=by
   lc hru-hru'
 have hdv:(θ.1-θ'.1)*v 1+(θ.2-θ'.2)*v 2=0:=by
   lc hrv-hrv'
 by_cases hΔ1:θ.1=θ'.1
 · have hΔ2:θ.2≠θ'.2:=by
     intro h2;exact hne (Prod.ext hΔ1 h2)
   have hu2:u 2=0:=by
     have hmul:(θ.2-θ'.2)*u 2=0:=by
       lc hdu-u 1*(sub_eq_zero.mpr hΔ1)
     exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hΔ2)
   exact hu (by unfold det;rw [hu3,hu2];ring)
 · have hi1:-v 2*u 1+u 2*v 1=0:=by
     have hmul:(θ.1-θ'.1)*(-v 2*u 1+u 2*v 1)=0:=by
       lc -v 2*hdu+u 2*hdv
     exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hΔ1)
   have hzero:(-v 2)•u+u 2•v=0:=by
     funext i
     fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Fin.isValue]
     · show (-v 2)*u 0+u 2*v 0=0
       lc -v 2*hru+u 2*hrv-θ.1*hi1
     · show (-v 2)*u 1+u 2*v 1=0
       lc hi1
     · show (-v 2)*u 2+u 2*v 2=0
       ring
     · show (-v 2)*u 3+u 2*v 3=0
       rw [hu3,hv3];ring
   have hu2:u 2=0:=(hI (-v 2) (u 2) hzero).2
   exact hu (by unfold det;rw [hu3,hu2];ring)
lemma zfn (hI:zd8 u v) (hu:det u≠0) (hv:det v≠0)
   (hd:det (u-v)≠0):sig u v≤2:=by
 by_cases hBp:Bp u v=1
 · have hAp:Ap u v=0:=ze1 hu hv hd (Or.inl (zez.mp hBp).1)
   have hn3:=zfm hI hu hv hBp
   unfold sig zed
   omega
 · have hBp0:Bp u v=0:=by have:=ze0 (u:=u) (v:=v);omega
   have hα:=zfk hI hu
   have hβ:=zfj hI hu
   have hα1:=ze5 hu (u:=u) (v:=v)
   have hβ1:=ze6 hu (u:=u) (v:=v)
   have hcontra:¬ (1≤#(zec u v)∧#(zea u v)=1∧#(zeb u v)=1):=by
     rintro ⟨hn3,hαc,hβc⟩
     obtain ⟨ta,ha⟩:=card_pos.mp (by omega:0<#(zea u v))
     obtain ⟨tb,hb⟩:=card_pos.mp (by omega:0<#(zeb u v))
     obtain ⟨θ,hθ⟩:=card_pos.mp (by omega:0<#(zec u v))
     exact zfl hI hu ha hb hθ
   unfold sig zed Ap
   omega
lemma zfo (hI:zd8 u v) (hu:det u≠0) (hv:det v≠0)
   (hd:det (u-v)≠0) (hz:zd7 u v=3):zed u v≤1:=by
 have hBp:Bp u v=1:=by unfold Bp;simp [hz]
 have hAp:Ap u v=0:=ze2 hu hv hd (Or.inr hz)
 have hn3:=zfm hI hu hv hBp
 unfold zed
 omega
end Singular
section SingRepsCard
variable {u v:Fin 4→ F}
end SingRepsCard
section SumsProof
variable {u v:Fin 4→ F}
def zfp (u v:V4):Finset ((P2)×(P2)) :=
 flt fun x => zee x.1 x.2∈W u v
lemma zfq {θ P:P2} (hp:P.1≠0) (hp':P.2≠0) (e:V4):gv θ.1 θ.2 e P.1 P.2=P.1*P.2*rr (θ.1+1 / P.1,θ.2+1 / P.2) e:=by
 unfold gv rr;field_simp;ring
lemma zfr {θ:P2} {p':F} (hp':p'≠0) (e:V4):gv θ.1 θ.2 e 0 p'=p'*(e 1+(θ.2+1 / p')*e 3):=by
 unfold gv;field_simp;ring
lemma zfs {θ:P2} {p:F} (hp:p≠0) (e:V4):gv θ.1 θ.2 e p 0=p*(e 2+(θ.1+1 / p)*e 3):=by
 unfold gv;field_simp;ring
lemma zft (θ:P2) (e:V4):gv θ.1 θ.2 e 0 0=e 3:=by
 simp [gv]
lemma zfu {x:(P2)×(P2)}:x∈zfp u v↔x.2∈Z x.1 u∧x.2∈Z x.1 v:=by
 simp only [zfp,mem_filter,mem_univ,true_and]
 exact zes
lemma zfv:#(flt fun p:F => p≠0)=qN-1:=by
 have h:flt (fun p:F => p≠0)=univ \ {0}:=by
   ext p;simp [eq_comm]
 rw [h,card_sdiff_of_subset (subset_univ _),card_univ,card_singleton]
lemma zfw:zef u v=#(zfp u v):=by
 unfold zef zd6 zfp
 rw [card_filter]
 conv_rhs => rw [Fintype.sum_prod_type]
 apply sum_congr rfl
 intro θ _
 rw [← card_filter]
 congr 1
 ext P
 simp only [mem_filter,mem_univ,true_and,mem_inter]
 exact zes.symm
lemma zfx (f:(P2)×(P2)→ ℤ):∑ x∈zfp u v,f x=(∑ x∈(zfp u v).filter (fun x => x.2.1≠0∧x.2.2≠0),f x)+(∑ x∈(zfp u v).filter (fun x => x.2.1=0∧x.2.2≠0),f x)+(∑ x∈(zfp u v).filter (fun x => x.2.1≠0∧x.2.2=0),f x)+(∑ x∈(zfp u v).filter (fun x => x.2.1=0∧x.2.2=0),f x):=by
 have h1:=sum_filter_add_sum_filter_not (zfp u v)
   (fun x => x.2.1=0) f
 have h2:=sum_filter_add_sum_filter_not
   ((zfp u v).filter (fun x => x.2.1=0)) (fun x => x.2.2=0) f
 have h3:=sum_filter_add_sum_filter_not
   ((zfp u v).filter (fun x => ¬ x.2.1=0)) (fun x => x.2.2=0) f
 simp only [filter_filter] at h2 h3
 have e1:(zfp u v).filter (fun x => x.2.1=0∧¬ x.2.2=0)=(zfp u v).filter (fun x => x.2.1=0∧x.2.2≠0):=rfl
 have e2:(zfp u v).filter (fun x => ¬ x.2.1=0∧x.2.2=0)=(zfp u v).filter (fun x => x.2.1≠0∧x.2.2=0):=rfl
 have e3:(zfp u v).filter (fun x => ¬ x.2.1=0∧¬ x.2.2=0)=(zfp u v).filter (fun x => x.2.1≠0∧x.2.2≠0):=rfl
 rw [e1] at h2;rw [e2,e3] at h3
 linarith [h1,h2,h3]
lemma zfy:#((zfp u v).filter (fun x => x.2.1≠0∧x.2.2≠0))=#(zec u v)*(qN-1)*(qN-1):=by
 rw [← zfv,← card_product,← card_product]
 apply card_nbij'
   (fun x => (((x.1.1+1 / x.2.1,x.1.2+1 / x.2.2),x.2.1),x.2.2))
   (fun y => ((y.1.1.1-1 / y.1.2,y.1.1.2-1 / y.2),(y.1.2,y.2)))
 · intro x hx
   simp only [mem_coe,mem_filter] at hx
   obtain ⟨hxW,hp,hp'⟩:=hx
   rw [zfu] at hxW
   simp only [zac] at hxW
   simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and]
   refine ⟨⟨?_,hp⟩,hp'⟩
   rw [zev]
   constructor
   · have h:=hxW.1
     rw [zfq hp hp'] at h
     exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hp hp')
   · have h:=hxW.2
     rw [zfq hp hp'] at h
     exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hp hp')
 · intro y hy
   simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and] at hy
   obtain ⟨⟨hy3,hp⟩,hp'⟩:=hy
   rw [zev] at hy3
   simp only [mem_coe,mem_filter]
   refine ⟨?_,hp,hp'⟩
   rw [zfu,zac,zac]
   have e1:y.1.1.1-1 / y.1.2+1 / y.1.2=y.1.1.1:=by ring
   have e2:y.1.1.2-1 / y.2+1 / y.2=y.1.1.2:=by ring
   constructor
   · rw [zfq hp hp',e1,e2]
     have h:rr (y.1.1.1,y.1.1.2) u=0:=hy3.1
     rw [show (y.1.1.1,y.1.1.2)=y.1.1 from Prod.ext rfl rfl] at h
     rw [h,mul_zero]
   · rw [zfq hp hp',e1,e2]
     have h:rr (y.1.1.1,y.1.1.2) v=0:=hy3.2
     rw [show (y.1.1.1,y.1.1.2)=y.1.1 from Prod.ext rfl rfl] at h
     rw [h,mul_zero]
 · intro x hx
   simp only [mem_coe,mem_filter] at hx
   obtain ⟨-,hp,hp'⟩:=hx
   dsimp only
   apply Prod.ext
   · apply Prod.ext <;> ring
   · rfl
 · intro y hy
   simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and] at hy
   obtain ⟨⟨-,hp⟩,hp'⟩:=hy
   dsimp only
   apply Prod.ext
   · apply Prod.ext
     · apply Prod.ext <;> ring
     · rfl
   · rfl
lemma zfz:#((zfp u v).filter (fun x => x.2.1=0∧x.2.2≠0))=#(zeb u v)*qN*(qN-1):=by
 rw [← zfv,← card_univ,← card_product,← card_product]
 apply card_nbij'
   (fun x => ((x.1.2+1 / x.2.2,x.1.1),x.2.2))
   (fun y => ((y.1.2,y.1.1-1 / y.2),(0,y.2)))
 · intro x hx
   simp only [mem_coe,mem_filter] at hx
   obtain ⟨hxW,hp,hp'⟩:=hx
   rw [zfu] at hxW
   simp only [zac] at hxW
   have hP:x.2=(0,x.2.2):=Prod.ext hp rfl
   simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and]
   refine ⟨⟨?_,trivial⟩,hp'⟩
   rw [zeu]
   constructor
   · have h:=hxW.1
     rw [hP] at h
     rw [zfr hp'] at h
     exact (mul_eq_zero.mp h).resolve_left hp'
   · have h:=hxW.2
     rw [hP] at h
     rw [zfr hp'] at h
     exact (mul_eq_zero.mp h).resolve_left hp'
 · intro y hy
   simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and] at hy
   obtain ⟨⟨hyb,-⟩,hp'⟩:=hy
   rw [zeu] at hyb
   simp only [mem_coe,mem_filter]
   refine ⟨?_,trivial,hp'⟩
   rw [zfu,zac,zac]
   have e2:y.1.1-1 / y.2+1 / y.2=y.1.1:=by ring
   constructor
   · rw [zfr hp',e2,hyb.1,mul_zero]
   · rw [zfr hp',e2,hyb.2,mul_zero]
 · intro x hx
   simp only [mem_coe,mem_filter] at hx
   obtain ⟨-,hp,hp'⟩:=hx
   dsimp only
   apply Prod.ext
   · dsimp only
     refine Prod.ext rfl ?_
     ring
   · exact Prod.ext hp.symm rfl
 · intro y hy
   dsimp only
   apply Prod.ext
   · dsimp only
     apply Prod.ext
     · ring
     · rfl
   · rfl
lemma zf0:#((zfp u v).filter (fun x => x.2.1≠0∧x.2.2=0))=#(zea u v)*qN*(qN-1):=by
 rw [← zfv,← card_univ,← card_product,← card_product]
 apply card_nbij'
   (fun x => ((x.1.1+1 / x.2.1,x.1.2),x.2.1))
   (fun y => ((y.1.1-1 / y.2,y.1.2),(y.2,0)))
 · intro x hx
   simp only [mem_coe,mem_filter] at hx
   obtain ⟨hxW,hp,hp'⟩:=hx
   rw [zfu] at hxW
   simp only [zac] at hxW
   have hP:x.2=(x.2.1,0):=Prod.ext rfl hp'
   simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and]
   refine ⟨⟨?_,trivial⟩,hp⟩
   rw [zet]
   constructor
   · have h:=hxW.1
     rw [hP] at h
     rw [zfs hp] at h
     exact (mul_eq_zero.mp h).resolve_left hp
   · have h:=hxW.2
     rw [hP] at h
     rw [zfs hp] at h
     exact (mul_eq_zero.mp h).resolve_left hp
 · intro y hy
   simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and] at hy
   obtain ⟨⟨hya,-⟩,hp⟩:=hy
   rw [zet] at hya
   simp only [mem_coe,mem_filter]
   refine ⟨?_,hp,trivial⟩
   rw [zfu,zac,zac]
   have e1:y.1.1-1 / y.2+1 / y.2=y.1.1:=by ring
   constructor
   · rw [zfs hp,e1,hya.1,mul_zero]
   · rw [zfs hp,e1,hya.2,mul_zero]
 · intro x hx
   simp only [mem_coe,mem_filter] at hx
   obtain ⟨-,hp,hp'⟩:=hx
   dsimp only
   apply Prod.ext
   · dsimp only
     refine Prod.ext ?_ rfl
     ring
   · exact Prod.ext rfl hp'.symm
 · intro y hy
   dsimp only
   apply Prod.ext
   · dsimp only
     refine Prod.ext ?_ rfl
     ring
   · rfl
lemma zf1:#((zfp u v).filter (fun x => x.2.1=0∧x.2.2=0))=Bp u v*(qN) ^ 2:=by
 by_cases h:u 3=0∧v 3=0
 · have hBp:Bp u v=1:=zez.mpr h
   rw [hBp,one_mul]
   have hset:(zfp u v).filter (fun x => x.2.1=0∧x.2.2=0)=univ.image (fun θ:P2 => (θ,(0,0))):=by
     ext x
     simp only [mem_filter,mem_image,mem_univ,true_and]
     constructor
     · rintro ⟨-,hp,hp'⟩
       exact ⟨x.1,Prod.ext rfl (Prod.ext hp.symm hp'.symm)⟩
     · rintro ⟨θ,rfl⟩
       refine ⟨?_,rfl,rfl⟩
       rw [zfu,zac,zac,zft,zft]
       exact h
   rw [hset,card_image_of_injective _ (fun a b hab => by
     exact congrArg Prod.fst hab),card_univ,Fintype.card_prod]
   ring
 · have hBp:Bp u v=0:=by
     have hle:=ze0 (u:=u) (v:=v)
     by_contra hne
     exact h (zez.mp (by omega))
   rw [hBp,zero_mul]
   rw [card_eq_zero,eq_empty_iff_forall_notMem]
   intro x hx
   simp only [mem_filter] at hx
   obtain ⟨hxW,hp,hp'⟩:=hx
   rw [zfu] at hxW
   simp only [zac] at hxW
   have hP:x.2=(0,0):=Prod.ext hp hp'
   apply h
   constructor
   · have hh:=hxW.1;rw [hP] at hh;simp only [] at hh
     rwa [zft] at hh
   · have hh:=hxW.2;rw [hP] at hh;simp only [] at hh
     rwa [zft] at hh
lemma zf2:(zef u v:ℤ)=(Bp u v:ℤ)*qZ ^ 2+(zed u v:ℤ)*(qZ-1) ^ 2+(Ap u v:ℤ)*(qZ-1):=by
 have hcard:#(zfp u v)=#((zfp u v).filter (fun x => x.2.1≠0∧x.2.2≠0))+#((zfp u v).filter (fun x => x.2.1=0∧x.2.2≠0))+#((zfp u v).filter (fun x => x.2.1≠0∧x.2.2=0))+#((zfp u v).filter (fun x => x.2.1=0∧x.2.2=0)):=by
   have h:=zfx (u:=u) (v:=v) (fun _ => 1)
   simp only [sum_const,nsmul_eq_mul,mul_one] at h
   exact_mod_cast h
 rw [zfw,hcard,zfy,zfz,zf0,zf1]
 have hq1:1≤qN:=Fintype.card_pos
 unfold zed Ap
 push_cast [Nat.cast_sub hq1]
 ring
lemma zf3 (a b:F):#(flt fun x:F => a*x=b)=if a≠0 then 1 else if b=0 then qN else 0:=by
 by_cases ha:a≠0
 · rw [ite_eq_left ha]
   have h:flt (fun x:F => a*x=b)={a⁻¹*b}:=by
     ext x
     simp only [mem_filter,mem_univ,true_and,mem_singleton]
     constructor
     · intro hx
       have h2:=congrArg (fun y => a⁻¹*y) hx
       rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul] at h2
       exact h2
     · intro hx
       rw [hx,← mul_assoc,mul_inv_cancel₀ ha,one_mul]
   rw [h,card_singleton]
 · rw [ite_eq_right ha]
   push Not at ha
   by_cases hb:b=0
   · rw [ite_eq_left hb]
     have h:flt (fun x:F => a*x=b)=univ:=by
       ext x;simp [ha,hb]
     rw [h,card_univ]
   · rw [ite_eq_right hb]
     have h:flt (fun x:F => a*x=b)=∅:=by
       ext x
       simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false,ha,zero_mul]
       exact fun h => hb h.symm
     rw [h,card_empty]
lemma zf4 (a b:F):∑ x:F,(if a*x=b then (1:ℤ) else 0)=if a≠0 then 1 else if b=0 then qZ else 0:=by
 have h:(∑ x:F,(if a*x=b then (1:ℤ) else 0))=(#(flt fun x:F => a*x=b):ℤ):=by
   rw [card_filter]
   push_cast
   apply sum_congr rfl
   intro x _
   split_ifs <;> simp
 rw [h,zf3]
 split_ifs <;> simp
lemma zf5 {θ:P2} (hu:det u≠0) (hv:det v≠0)
   (hd:det (u-v)≠0):(zd5 θ u v:ℤ)=(if rr θ u=0 then 1 else 0)+(if rr θ v=0 then 1 else 0)+(if rr θ (u-v)=0 then 1 else 0):=by
 unfold zd5
 by_cases h1:rr θ u=0 <;> by_cases h2:rr θ v=0 <;> by_cases h3:rr θ (u-v)=0 <;> simp [hu,hv,hd,h1,h2,h3]
lemma zf6 {e:V4} {t:F} (hd:det e≠0)
   (hn:e 1+t*e 3=0):e 0+t*e 2≠0:=by
 intro hA
 exact hd (by rw [zep t e,hA,hn];ring)
lemma zf7 {e:V4} {s:F} (hd:det e≠0)
   (hm:e 2+s*e 3=0):e 0+s*e 1≠0:=by
 intro hB
 exact hd (by rw [zeq s e,hB,hm];ring)
lemma zf8 {e:V4} {θ:P2} (hd:det e≠0)
   (hr:rr θ e=0):e 2+θ.1*e 3≠0:=by
 intro hm
 have hB:e 0+θ.1*e 1=0:=by
   have h:rr (θ.1,θ.2) e=0:=by
     have:(θ.1,θ.2)=θ:=Prod.ext rfl rfl
     rw [this];exact hr
   rw [zeo,hm,mul_zero,add_zero] at h
   exact h
 exact zf7 hd hm hB
lemma zf9 {e:V4} {θ:P2} (hd:det e≠0)
   (hr:rr θ e=0):e 1+θ.2*e 3≠0:=by
 intro hn
 have hA:e 0+θ.2*e 2=0:=by
   have h:rr (θ.1,θ.2) e=0:=by
     have:(θ.1,θ.2)=θ:=Prod.ext rfl rfl
     rw [this];exact hr
   rw [zen,hn,mul_zero,add_zero] at h
   exact h
 exact zf6 hd hn hA
lemma zga {e:V4} (hd:det e≠0):∑ θ:P2,(if rr θ e=0 then (1:ℤ) else 0)=qZ-1+(if e 3=0 then 1 else 0):=by
 have hsum:∑ θ:P2,(if rr θ e=0 then (1:ℤ) else 0)=∑ t:F,(if e 1+t*e 3≠0 then (1:ℤ) else 0):=by
   rw [Fintype.sum_prod_type,sum_comm]
   apply sum_congr rfl
   intro t _
   have h1:∀ a:F,(if rr (a,t) e=0 then (1:ℤ) else 0)=(if (e 1+t*e 3)*a=-(e 0+t*e 2) then 1 else 0):=by
     intro a
     rw [zen]
     congr 1
     exact propext ⟨fun h => by lc h,fun h => by lc h⟩
   rw [sum_congr rfl (fun a _ => h1 a),zf4]
   by_cases hn:e 1+t*e 3≠0
   · rw [ite_eq_left hn,ite_eq_left hn]
   · push Not at hn
     rw [ite_eq_right (not_not_intro hn),ite_eq_right (not_not_intro hn),ite_eq_right (neg_ne_zero.mpr (zf6 hd hn))]
 rw [hsum]
 have h2:∀ t:F,(if e 1+t*e 3≠0 then (1:ℤ) else 0)=1-(if e 3*t=-e 1 then 1 else 0):=by
   intro t
   by_cases h:e 3*t=-e 1
   · have hn:e 1+t*e 3=0:=by lc h
     rw [ite_eq_left h,ite_eq_right (not_not_intro hn)];norm_num
   · have hn:e 1+t*e 3≠0:=by
       intro hn;apply h;lc hn
     rw [ite_eq_right h,ite_eq_left hn];norm_num
 rw [sum_congr rfl (fun t _ => h2 t),sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,zf4]
 by_cases h3:e 3=0
 · have he1:e 1≠0:=by
     intro h1;exact hd (by unfold det;rw [h3,h1];ring)
   rw [ite_eq_left h3,ite_eq_right (not_not_intro h3),ite_eq_right (neg_ne_zero.mpr he1)]
   ring
 · rw [ite_eq_right h3,ite_eq_left h3]
   ring
lemma zgb (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0):∑ θ:P2,(zd5 θ u v:ℤ)=3*(qZ-1)+(zd7 u v:ℤ):=by
 rw [sum_congr rfl (fun θ _ => zf5 hu hv hd),sum_add_distrib,sum_add_distrib,zga hu,zga hv,zga hd]
 unfold zd7
 push_cast
 split_ifs <;> ring
lemma zgc (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0)
   {s:F} (hm:u 2+s*u 3≠0∧v 2+s*v 3≠0∧(u-v) 2+s*(u-v) 3≠0):∑ b:F,(zd5 (s,b) u v:ℤ)=3:=by
 rw [sum_congr rfl (fun b _ => zf5 hu hv hd),sum_add_distrib,sum_add_distrib]
 have key:∀ e:V4,e 2+s*e 3≠0→ ∑ b:F,(if rr (s,b) e=0 then (1:ℤ) else 0)=1:=by
   intro e hm
   have h1:∀ b:F,(if rr (s,b) e=0 then (1:ℤ) else 0)=(if (e 2+s*e 3)*b=-(e 0+s*e 1) then 1 else 0):=by
     intro b
     rw [zeo]
     congr 1
     exact propext ⟨fun h => by lc h,fun h => by lc h⟩
   rw [sum_congr rfl (fun b _ => h1 b),zf4,ite_eq_left hm]
 rw [key u hm.1,key v hm.2.1,key (u-v) hm.2.2]
 norm_num
lemma zgd (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0)
   {t:F} (hn:u 1+t*u 3≠0∧v 1+t*v 3≠0∧(u-v) 1+t*(u-v) 3≠0):∑ a:F,(zd5 (a,t) u v:ℤ)=3:=by
 rw [sum_congr rfl (fun a _ => zf5 hu hv hd),sum_add_distrib,sum_add_distrib]
 have key:∀ e:V4,e 1+t*e 3≠0→ ∑ a:F,(if rr (a,t) e=0 then (1:ℤ) else 0)=1:=by
   intro e hn
   have h1:∀ a:F,(if rr (a,t) e=0 then (1:ℤ) else 0)=(if (e 1+t*e 3)*a=-(e 0+t*e 2) then 1 else 0):=by
     intro a
     rw [zen]
     congr 1
     exact propext ⟨fun h => by lc h,fun h => by lc h⟩
   rw [sum_congr rfl (fun a _ => h1 a),zf4,ite_eq_left hn]
 rw [key u hn.1,key v hn.2.1,key (u-v) hn.2.2]
 norm_num
lemma zge (hu:det u≠0) (hv:det v≠0)
   (hd:det (u-v)≠0) {s:F} (hs:s∈zea u v):∑ b:F,(zd5 (s,b) u v:ℤ)=0:=by
 rw [zet] at hs
 have hmd:(u-v) 2+s*(u-v) 3=0:=by
   simp only [Pi.sub_apply];lc hs.1-hs.2
 apply sum_eq_zero
 intro b _
 rw [zf5 hu hv hd]
 have key:∀ e:V4,det e≠0→ e 2+s*e 3=0→ (if rr (s,b) e=0 then (1:ℤ) else 0)=0:=by
   intro e hde hm
   rw [ite_eq_right]
   rw [zeo,hm,mul_zero,add_zero]
   exact zf7 hde hm
 rw [key u hu hs.1,key v hv hs.2,key (u-v) hd hmd]
 norm_num
lemma zgf (hu:det u≠0) (hv:det v≠0)
   (hd:det (u-v)≠0) {t:F} (ht:t∈zeb u v):∑ a:F,(zd5 (a,t) u v:ℤ)=0:=by
 rw [zeu] at ht
 have hnd:(u-v) 1+t*(u-v) 3=0:=by
   simp only [Pi.sub_apply];lc ht.1-ht.2
 apply sum_eq_zero
 intro a _
 rw [zf5 hu hv hd]
 have key:∀ e:V4,det e≠0→ e 1+t*e 3=0→ (if rr (a,t) e=0 then (1:ℤ) else 0)=0:=by
   intro e hde hn
   rw [ite_eq_right]
   rw [zen,hn,mul_zero,add_zero]
   exact zf6 hde hn
 rw [key u hu ht.1,key v hv ht.2,key (u-v) hd hnd]
 norm_num
lemma zgg (s:F) (G:F→ ℤ):∑ p∈flt (fun p:F => p≠0),G (s-1 / p)=∑ a∈univ.erase s,G a:=by
 apply sum_nbij' (fun p => s-1 / p) (fun a => 1 / (s-a))
 · intro p hp
   simp only [mem_filter,mem_univ,true_and] at hp
   simp only [mem_erase,mem_univ,and_true]
   intro h
   have h1:(1:F) / p=0:=by lc -h
   exact one_ne_zero (by
     have:=congrArg (fun y => p*y) h1
     rwa [mul_one_div_cancel hp,mul_zero] at this)
 · intro a ha
   simp only [mem_erase,mem_univ,and_true] at ha
   simp only [mem_filter,mem_univ,true_and]
   exact one_div_ne_zero (sub_ne_zero.mpr (Ne.symm ha))
 · intro p hp
   simp only [mem_filter,mem_univ,true_and] at hp
   field_simp
   ring
 · intro a ha
   simp only [mem_erase,mem_univ,and_true] at ha
   field_simp
   ring
 · intro p _
   rfl
lemma zgh:(zeg u v:ℤ)=∑ x∈zfp u v,(zd5 x.1 u v:ℤ):=by
 have hI:∀ θ:P2,(zd6 θ u v:ℤ)=∑ P:P2,(if zee θ P∈W u v then (1:ℤ) else 0):=by
   intro θ
   unfold zd6
   have hset:flt (fun P:P2 => zee θ P∈W u v)=Z θ u ∩ Z θ v:=by
     ext P
     simp only [mem_filter,mem_univ,true_and,mem_inter]
     exact zes
   rw [← hset,card_filter]
   push_cast
   apply sum_congr rfl
   intro P _
   split_ifs <;> simp
 have hR:∑ x∈zfp u v,(zd5 x.1 u v:ℤ)=∑ θ:P2,(zd5 θ u v:ℤ)*(zd6 θ u v:ℤ):=by
   unfold zfp
   rw [sum_filter,Fintype.sum_prod_type]
   apply sum_congr rfl
   intro θ _
   rw [hI θ,mul_sum]
   apply sum_congr rfl
   intro P _
   split_ifs <;> simp
 rw [hR]
 unfold zeg
 push_cast [Nat.cast_sum]
 apply sum_congr rfl
 intro θ _
 push_cast
 ring
lemma zgi (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0):∑ x∈(zfp u v).filter (fun x => x.2.1≠0∧x.2.2≠0),(zd5 x.1 u v:ℤ)=(#(zec u v):ℤ)*((∑ θ:P2,(zd5 θ u v:ℤ))-3):=by
 have hbij:∑ x∈(zfp u v).filter (fun x => x.2.1≠0∧x.2.2≠0),(zd5 x.1 u v:ℤ)=∑ y∈(zec u v ×ˢ flt (fun p:F => p≠0)) ×ˢ
         flt (fun p:F => p≠0),(zd5 (y.1.1.1-1 / y.1.2,y.1.1.2-1 / y.2) u v:ℤ):=by
   apply sum_nbij'
     (fun x => (((x.1.1+1 / x.2.1,x.1.2+1 / x.2.2),x.2.1),x.2.2))
     (fun y => ((y.1.1.1-1 / y.1.2,y.1.1.2-1 / y.2),(y.1.2,y.2)))
   · intro x hx
     simp only [mem_filter] at hx
     obtain ⟨hxW,hp,hp'⟩:=hx
     rw [zfu] at hxW
     simp only [zac] at hxW
     simp only [mem_product,mem_filter,mem_univ,true_and]
     refine ⟨⟨?_,hp⟩,hp'⟩
     rw [zev]
     constructor
     · have h:=hxW.1
       rw [zfq hp hp'] at h
       exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hp hp')
     · have h:=hxW.2
       rw [zfq hp hp'] at h
       exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hp hp')
   · intro y hy
     simp only [mem_product,mem_filter,mem_univ,true_and] at hy
     obtain ⟨⟨hy3,hp⟩,hp'⟩:=hy
     rw [zev] at hy3
     simp only [mem_filter]
     refine ⟨?_,hp,hp'⟩
     rw [zfu,zac,zac]
     have e1:y.1.1.1-1 / y.1.2+1 / y.1.2=y.1.1.1:=by ring
     have e2:y.1.1.2-1 / y.2+1 / y.2=y.1.1.2:=by ring
     constructor
     · rw [zfq hp hp',e1,e2]
       have h:rr (y.1.1.1,y.1.1.2) u=0:=hy3.1
       rw [show (y.1.1.1,y.1.1.2)=y.1.1 from Prod.ext rfl rfl] at h
       rw [h,mul_zero]
     · rw [zfq hp hp',e1,e2]
       have h:rr (y.1.1.1,y.1.1.2) v=0:=hy3.2
       rw [show (y.1.1.1,y.1.1.2)=y.1.1 from Prod.ext rfl rfl] at h
       rw [h,mul_zero]
   · intro x hx
     simp only [mem_filter] at hx
     obtain ⟨-,hp,hp'⟩:=hx
     dsimp only
     apply Prod.ext
     · apply Prod.ext <;> ring
     · rfl
   · intro y hy
     simp only [mem_product,mem_filter,mem_univ,true_and] at hy
     obtain ⟨⟨-,hp⟩,hp'⟩:=hy
     dsimp only
     apply Prod.ext
     · dsimp only
       apply Prod.ext
       · apply Prod.ext <;> ring
       · rfl
     · rfl
   · intro x hx
     simp only [mem_filter] at hx
     obtain ⟨-,hp,hp'⟩:=hx
     dsimp only
     have hx1:x.1=(x.1.1+1 / x.2.1-1 / x.2.1,x.1.2+1 / x.2.2-1 / x.2.2):=Prod.ext (by ring) (by ring)
     exact congrArg (fun θ => (zd5 θ u v:ℤ)) hx1
 rw [hbij,sum_product,sum_product]
 rw [sum_congr rfl (g:=fun _:P2 =>
   (∑ θ:P2,(zd5 θ u v:ℤ))-3) ?_]
 · rw [sum_const,nsmul_eq_mul]
 · intro θstar hθstar
   rw [sum_congr rfl (g:=fun p:F =>
     ∑ b∈univ.erase θstar.2,(zd5 (θstar.1-1 / p,b) u v:ℤ)) ?_]
   · have hswap:=zgg θstar.1
       (fun a => ∑ b∈univ.erase θstar.2,(zd5 (a,b) u v:ℤ))
     rw [hswap]
     have hD:∑ θ:P2,(zd5 θ u v:ℤ)=∑ a:F,∑ b:F,(zd5 (a,b) u v:ℤ):=Fintype.sum_prod_type _
     have hm:u 2+θstar.1*u 3≠0∧v 2+θstar.1*v 3≠0∧(u-v) 2+θstar.1*(u-v) 3≠0:=by
       rw [zev] at hθstar
       refine ⟨zf8 hu hθstar.1,zf8 hv hθstar.2,?_⟩
       apply zf8 hd
       rw [zem,hθstar.1,hθstar.2,sub_zero]
     have hn:u 1+θstar.2*u 3≠0∧v 1+θstar.2*v 3≠0∧(u-v) 1+θstar.2*(u-v) 3≠0:=by
       rw [zev] at hθstar
       refine ⟨zf9 hu hθstar.1,zf9 hv hθstar.2,?_⟩
       apply zf9 hd
       rw [zem,hθstar.1,hθstar.2,sub_zero]
     have hrow:=zgc hu hv hd hm
     have hcol:=zgd hu hv hd hn
     have ht3:(zd5 θstar u v:ℤ)=3:=by
       have h:=(zew hu hv hd).mpr hθstar
       rw [h];norm_num
     have hθstar':θstar=(θstar.1,θstar.2):=(Prod.ext rfl rfl).symm
     have e1:∑ a∈univ.erase θstar.1,∑ b:F,(zd5 (a,b) u v:ℤ)=(∑ a:F,∑ b:F,(zd5 (a,b) u v:ℤ))-∑ b:F,(zd5 (θstar.1,b) u v:ℤ):=by
       have h:=add_sum_erase univ
         (fun a => ∑ b:F,(zd5 (a,b) u v:ℤ)) (mem_univ θstar.1)
       linarith [h]
     have e2:∀ a:F,∑ b∈univ.erase θstar.2,(zd5 (a,b) u v:ℤ)=(∑ b:F,(zd5 (a,b) u v:ℤ))-(zd5 (a,θstar.2) u v:ℤ):=by
       intro a
       have h:=add_sum_erase univ
         (fun b => (zd5 (a,b) u v:ℤ)) (mem_univ θstar.2)
       linarith [h]
     rw [sum_congr rfl (fun a _ => e2 a),sum_sub_distrib,e1]
     have e3:∑ a∈univ.erase θstar.1,(zd5 (a,θstar.2) u v:ℤ)=(∑ a:F,(zd5 (a,θstar.2) u v:ℤ))-(zd5 (θstar.1,θstar.2) u v:ℤ):=by
       have h:=add_sum_erase univ
         (fun a => (zd5 (a,θstar.2) u v:ℤ)) (mem_univ θstar.1)
       linarith [h]
     rw [e3,← hD,hrow,hcol]
     have:(zd5 (θstar.1,θstar.2) u v:ℤ)=3:=by
       rw [← hθstar'];exact ht3
     rw [this]
     ring
   · intro p _
     exact zgg θstar.2 (fun b => (zd5 (θstar.1-1 / p,b) u v:ℤ))
lemma zgj (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0):∑ x∈(zfp u v).filter (fun x => x.2.1=0∧x.2.2≠0),(zd5 x.1 u v:ℤ)=(#(zeb u v):ℤ)*(∑ θ:P2,(zd5 θ u v:ℤ)):=by
 have hbij:∑ x∈(zfp u v).filter (fun x => x.2.1=0∧x.2.2≠0),(zd5 x.1 u v:ℤ)=∑ y∈(zeb u v ×ˢ univ) ×ˢ flt (fun p:F => p≠0),(zd5 (y.1.2,y.1.1-1 / y.2) u v:ℤ):=by
   apply sum_nbij'
     (fun x => ((x.1.2+1 / x.2.2,x.1.1),x.2.2))
     (fun y => ((y.1.2,y.1.1-1 / y.2),(0,y.2)))
   · intro x hx
     simp only [mem_filter] at hx
     obtain ⟨hxW,hp,hp'⟩:=hx
     rw [zfu] at hxW
     simp only [zac] at hxW
     have hP:x.2=(0,x.2.2):=Prod.ext hp rfl
     simp only [mem_product,mem_filter,mem_univ,true_and]
     refine ⟨⟨?_,trivial⟩,hp'⟩
     rw [zeu]
     constructor
     · have h:=hxW.1
       rw [hP] at h
       rw [zfr hp'] at h
       exact (mul_eq_zero.mp h).resolve_left hp'
     · have h:=hxW.2
       rw [hP] at h
       rw [zfr hp'] at h
       exact (mul_eq_zero.mp h).resolve_left hp'
   · intro y hy
     simp only [mem_product,mem_filter,mem_univ,true_and] at hy
     obtain ⟨⟨hyb,-⟩,hp'⟩:=hy
     rw [zeu] at hyb
     simp only [mem_filter]
     refine ⟨?_,trivial,hp'⟩
     rw [zfu,zac,zac]
     have e2:y.1.1-1 / y.2+1 / y.2=y.1.1:=by ring
     constructor
     · rw [zfr hp',e2,hyb.1,mul_zero]
     · rw [zfr hp',e2,hyb.2,mul_zero]
   · intro x hx
     simp only [mem_filter] at hx
     obtain ⟨-,hp,hp'⟩:=hx
     dsimp only
     apply Prod.ext
     · dsimp only
       refine Prod.ext rfl ?_
       ring
     · exact Prod.ext hp.symm rfl
   · intro y hy
     dsimp only
     apply Prod.ext
     · dsimp only
       apply Prod.ext
       · ring
       · rfl
     · rfl
   · intro x hx
     dsimp only
     have hx1:x.1=(x.1.1,x.1.2+1 / x.2.2-1 / x.2.2):=Prod.ext rfl (by ring)
     exact congrArg (fun θ => (zd5 θ u v:ℤ)) hx1
 rw [hbij,sum_product,sum_product]
 rw [sum_congr rfl (g:=fun _:F =>
   (∑ θ:P2,(zd5 θ u v:ℤ))) ?_]
 · rw [sum_const,nsmul_eq_mul]
 · intro t ht
   rw [sum_comm]
   have hswap:=zgg t
     (fun b => ∑ a:F,(zd5 (a,b) u v:ℤ))
   rw [sum_congr rfl (g:=fun p:F =>
     ∑ a:F,(zd5 (a,t-1 / p) u v:ℤ)) (fun p _ => rfl),hswap]
   have hD:∑ θ:P2,(zd5 θ u v:ℤ)=∑ b:F,∑ a:F,(zd5 (a,b) u v:ℤ):=by
     rw [Fintype.sum_prod_type,sum_comm]
   have e1:∑ b∈univ.erase t,∑ a:F,(zd5 (a,b) u v:ℤ)=(∑ b:F,∑ a:F,(zd5 (a,b) u v:ℤ))-∑ a:F,(zd5 (a,t) u v:ℤ):=by
     have h:=add_sum_erase univ
       (fun b => ∑ a:F,(zd5 (a,b) u v:ℤ)) (mem_univ t)
     linarith [h]
   rw [e1,← hD,zgf hu hv hd ht,sub_zero]
lemma zgk (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0):∑ x∈(zfp u v).filter (fun x => x.2.1≠0∧x.2.2=0),(zd5 x.1 u v:ℤ)=(#(zea u v):ℤ)*(∑ θ:P2,(zd5 θ u v:ℤ)):=by
 have hbij:∑ x∈(zfp u v).filter (fun x => x.2.1≠0∧x.2.2=0),(zd5 x.1 u v:ℤ)=∑ y∈(zea u v ×ˢ univ) ×ˢ flt (fun p:F => p≠0),(zd5 (y.1.1-1 / y.2,y.1.2) u v:ℤ):=by
   apply sum_nbij'
     (fun x => ((x.1.1+1 / x.2.1,x.1.2),x.2.1))
     (fun y => ((y.1.1-1 / y.2,y.1.2),(y.2,0)))
   · intro x hx
     simp only [mem_filter] at hx
     obtain ⟨hxW,hp,hp'⟩:=hx
     rw [zfu] at hxW
     simp only [zac] at hxW
     have hP:x.2=(x.2.1,0):=Prod.ext rfl hp'
     simp only [mem_product,mem_filter,mem_univ,true_and]
     refine ⟨⟨?_,trivial⟩,hp⟩
     rw [zet]
     constructor
     · have h:=hxW.1
       rw [hP] at h
       rw [zfs hp] at h
       exact (mul_eq_zero.mp h).resolve_left hp
     · have h:=hxW.2
       rw [hP] at h
       rw [zfs hp] at h
       exact (mul_eq_zero.mp h).resolve_left hp
   · intro y hy
     simp only [mem_product,mem_filter,mem_univ,true_and] at hy
     obtain ⟨⟨hya,-⟩,hp⟩:=hy
     rw [zet] at hya
     simp only [mem_filter]
     refine ⟨?_,hp,trivial⟩
     rw [zfu,zac,zac]
     have e1:y.1.1-1 / y.2+1 / y.2=y.1.1:=by ring
     constructor
     · rw [zfs hp,e1,hya.1,mul_zero]
     · rw [zfs hp,e1,hya.2,mul_zero]
   · intro x hx
     simp only [mem_filter] at hx
     obtain ⟨-,hp,hp'⟩:=hx
     dsimp only
     apply Prod.ext
     · dsimp only
       refine Prod.ext ?_ rfl
       ring
     · exact Prod.ext rfl hp'.symm
   · intro y hy
     dsimp only
     apply Prod.ext
     · dsimp only
       refine Prod.ext ?_ rfl
       ring
     · rfl
   · intro x hx
     dsimp only
     have hx1:x.1=(x.1.1+1 / x.2.1-1 / x.2.1,x.1.2):=Prod.ext (by ring) rfl
     exact congrArg (fun θ => (zd5 θ u v:ℤ)) hx1
 rw [hbij,sum_product,sum_product]
 rw [sum_congr rfl (g:=fun _:F =>
   (∑ θ:P2,(zd5 θ u v:ℤ))) ?_]
 · rw [sum_const,nsmul_eq_mul]
 · intro s hs
   rw [sum_comm]
   have hswap:=zgg s
     (fun a => ∑ b:F,(zd5 (a,b) u v:ℤ))
   rw [sum_congr rfl (g:=fun p:F =>
     ∑ b:F,(zd5 (s-1 / p,b) u v:ℤ)) (fun p _ => rfl),hswap]
   have hD:∑ θ:P2,(zd5 θ u v:ℤ)=∑ a:F,∑ b:F,(zd5 (a,b) u v:ℤ):=Fintype.sum_prod_type _
   have e1:∑ a∈univ.erase s,∑ b:F,(zd5 (a,b) u v:ℤ)=(∑ a:F,∑ b:F,(zd5 (a,b) u v:ℤ))-∑ b:F,(zd5 (s,b) u v:ℤ):=by
     have h:=add_sum_erase univ
       (fun a => ∑ b:F,(zd5 (a,b) u v:ℤ)) (mem_univ s)
     linarith [h]
   rw [e1,← hD,zge hu hv hd hs,sub_zero]
lemma zgl:∑ x∈(zfp u v).filter (fun x => x.2.1=0∧x.2.2=0),(zd5 x.1 u v:ℤ)=(Bp u v:ℤ)*(∑ θ:P2,(zd5 θ u v:ℤ)):=by
 by_cases h:Bp u v=1
 · have h3:u 3=0∧v 3=0:=zez.mp h
   have hset:(zfp u v).filter (fun x => x.2.1=0∧x.2.2=0)=univ.image (fun θ:P2 => (θ,(0,0))):=by
     ext x
     simp only [mem_filter,mem_image,mem_univ,true_and]
     constructor
     · rintro ⟨-,hp,hp'⟩
       exact ⟨x.1,Prod.ext rfl (Prod.ext hp.symm hp'.symm)⟩
     · rintro ⟨θ,rfl⟩
       refine ⟨?_,rfl,rfl⟩
       rw [zfu,zac,zac,zft,zft]
       exact h3
   rw [hset,sum_image]
   · rw [h];simp
   · intro a _ b _ hab
     exact congrArg Prod.fst hab
 · have hBp:Bp u v=0:=by
     have hle:=ze0 (u:=u) (v:=v)
     omega
   have hempty:(zfp u v).filter (fun x => x.2.1=0∧x.2.2=0)=∅:=by
     rw [← card_eq_zero,zf1,hBp,zero_mul]
   rw [hempty,hBp]
   simp
lemma zgm (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0):(zeg u v:ℤ)=((zed u v:ℤ)-(Ap u v:ℤ))*(3*qZ-6+(zd7 u v:ℤ))+((Ap u v:ℤ)+(Bp u v:ℤ))*(3*qZ-3+(zd7 u v:ℤ)):=by
 rw [zgh,zfx,zgi hu hv hd,zgj hu hv hd,zgk hu hv hd,zgl,zgb hu hv hd]
 unfold zed Ap
 push_cast
 ring
lemma zgn (θ:P2) (e:V4):rr θ e=(e 0+θ.2*e 2)+θ.1*(e 1+θ.2*e 3):=by
 have h:=zen θ.1 θ.2 e
 rwa [show (θ.1,θ.2)=θ from Prod.ext rfl rfl] at h
lemma zgo (θ:P2) (e:V4):rr θ e=(e 0+θ.1*e 1)+θ.2*(e 2+θ.1*e 3):=by
 have h:=zeo θ.1 θ.2 e
 rwa [show (θ.1,θ.2)=θ from Prod.ext rfl rfl] at h
lemma zgp (t:F):ze3 u (u-v) t=-ze3 u v t:=by
 unfold ze3;simp only [Pi.sub_apply];ring
lemma zgq (t:F):ze3 v (u-v) t=-ze3 u v t:=by
 unfold ze3;simp only [Pi.sub_apply];ring
lemma zgr (s:F):ze4 u (u-v) s=-ze4 u v s:=by
 unfold ze4;simp only [Pi.sub_apply];ring
lemma zgs (s:F):ze4 v (u-v) s=-ze4 u v s:=by
 unfold ze4;simp only [Pi.sub_apply];ring
lemma zgt {e e':V4} {θ:P2}
   (hr:rr θ e≠0) (hr':rr θ e'≠0):ps θ e=ps θ e'↔ze3 e e' θ.2=0:=by
 unfold ps ze3
 rw [div_eq_div_iff hr hr',zgn θ e,zgn θ e']
 constructor <;> intro h <;> lc -h
lemma zgu {e e':V4} {θ:P2}
   (hr:rr θ e≠0) (hr':rr θ e'≠0):qs θ e=qs θ e'↔ze4 e e' θ.1=0:=by
 unfold qs ze4
 rw [div_eq_div_iff hr hr',zgo θ e,zgo θ e']
 constructor <;> intro h <;> lc -h
lemma zgv {θ:P2} {e e':V4}:(zeh θ e e':ℤ)=if rr θ e≠0∧rr θ e'≠0∧ze3 e e' θ.2=0 then 1 else 0:=by
 unfold zeh
 by_cases hr:rr θ e≠0 <;> by_cases hr':rr θ e'≠0
 · simp only [zgt hr hr']
   split_ifs <;> simp_all
 all_goals simp [hr,hr']
lemma zgw {θ:P2} {e e':V4}:(zei θ e e':ℤ)=if rr θ e≠0∧rr θ e'≠0∧ze4 e e' θ.1=0 then 1 else 0:=by
 unfold zei
 by_cases hr:rr θ e≠0 <;> by_cases hr':rr θ e'≠0
 · simp only [zgu hr hr']
   split_ifs <;> simp_all
 all_goals simp [hr,hr']
lemma zgx (hu:det u≠0) {t:F} (ht:t∈zeb u v):¬ ∃ θ∈zec u v,θ.2=t:=by
 rintro ⟨θ,hθ,rfl⟩
 rw [zeu] at ht
 rw [zev] at hθ
 have hA:u 0+θ.2*u 2=0:=by
   have h:=hθ.1
   rw [zgn,ht.1,mul_zero,add_zero] at h
   exact h
 exact zf6 hu ht.1 hA
lemma zgy (hu:det u≠0) {s:F} (hs:s∈zea u v):¬ ∃ θ∈zec u v,θ.1=s:=by
 rintro ⟨θ,hθ,rfl⟩
 rw [zet] at hs
 rw [zev] at hθ
 have hB:u 0+θ.1*u 1=0:=by
   have h:=hθ.1
   rw [zgo,hs.1,mul_zero,add_zero] at h
   exact h
 exact zf7 hu hs.1 hB
lemma zgz (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0)
   (t:F):∑ a:F,((zeh (a,t) u v+zeh (a,t) u (u-v)+zeh (a,t) v (u-v):ℕ):ℤ)=if t∈zeb u v then 3*qZ
     else if ∃ θ∈zec u v,θ.2=t then 3*(qZ-1)
     else 0:=by
 have hcast:∀ a:F,((zeh (a,t) u v+zeh (a,t) u (u-v)+zeh (a,t) v (u-v):ℕ):ℤ)=(if rr (a,t) u≠0∧rr (a,t) v≠0∧ze3 u v t=0 then 1 else 0)+(if rr (a,t) u≠0∧rr (a,t) (u-v)≠0∧ze3 u (u-v) t=0
       then 1 else 0)+(if rr (a,t) v≠0∧rr (a,t) (u-v)≠0∧ze3 v (u-v) t=0
       then 1 else 0):=by
   intro a
   push_cast
   rw [zgv,zgv,zgv]
 rw [sum_congr rfl (fun a _ => hcast a)]
 by_cases ht:t∈zeb u v
 · rw [ite_eq_left ht]
   have hF:ze3 u v t=0:=zfa ht
   rw [zeu] at ht
   have hnd:(u-v) 1+t*(u-v) 3=0:=by
     simp only [Pi.sub_apply];lc ht.1-ht.2
   have hrr:∀ a:F,∀ e:V4,det e≠0→ e 1+t*e 3=0→ rr (a,t) e≠0:=by
     intro a e hde hn
     rw [zen,hn,mul_zero,add_zero]
     exact zf6 hde hn
   rw [sum_congr rfl (g:=fun _:F => (3:ℤ)) ?_]
   · rw [sum_const,card_univ,nsmul_eq_mul];ring
   · intro a _
     rw [ite_eq_left ⟨hrr a u hu ht.1,hrr a v hv ht.2,hF⟩,ite_eq_left ⟨hrr a u hu ht.1,hrr a (u-v) hd hnd,by
         rw [zgp,hF,neg_zero]⟩,ite_eq_left ⟨hrr a v hv ht.2,hrr a (u-v) hd hnd,by
         rw [zgq,hF,neg_zero]⟩]
     norm_num
 · rw [ite_eq_right ht]
   by_cases hθ:∃ θ∈zec u v,θ.2=t
   · rw [ite_eq_left hθ]
     obtain ⟨θstar,hθstar,hθ2⟩:=hθ
     have hF:ze3 u v t=0:=by
       rw [← hθ2];exact ze9 hθstar
     rw [zev] at hθstar
     have hrrstar:∀ e:V4,e=u∨e=v∨e=u-v→ rr (θstar.1,t) e=0:=by
       intro e he
       have hθeq:(θstar.1,t)=θstar:=Prod.ext rfl hθ2.symm
       rw [hθeq]
       rcases he with rfl | rfl | rfl
       · exact hθstar.1
       · exact hθstar.2
       · rw [zem,hθstar.1,hθstar.2,sub_zero]
     have hn:∀ e:V4,det e≠0→ rr θstar e=0→ e 1+t*e 3≠0:=by
       intro e hde hr
       have h:=zf9 hde hr
       rwa [hθ2] at h
     have hrr:∀ a:F,a≠θstar.1→ ∀ e:V4,det e≠0→ rr θstar e=0→ rr (a,t) e≠0:=by
       intro a ha e hde hrstar hr0
       have h1:rr (a,t) e=(e 0+t*e 2)+a*(e 1+t*e 3):=zen a t e
       have h2:rr (θstar.1,t) e=(e 0+t*e 2)+θstar.1*(e 1+t*e 3):=zen θstar.1 t e
       have h3:rr (θstar.1,t) e=0:=by
         have hθeq:(θstar.1,t)=θstar:=Prod.ext rfl hθ2.symm
         rw [hθeq];exact hrstar
       have hmul:(a-θstar.1)*(e 1+t*e 3)=0:=by
         lc hr0-h3-h1+h2
       exact (mul_eq_zero.mp hmul).elim (fun h => ha (sub_eq_zero.mp h))
         (hn e hde hrstar)
     have hrd:rr θstar (u-v)=0:=by
       rw [zem,hθstar.1,hθstar.2,sub_zero]
     have hterm:∀ a:F,(if rr (a,t) u≠0∧rr (a,t) v≠0∧ze3 u v t=0
           then (1:ℤ) else 0)+(if rr (a,t) u≠0∧rr (a,t) (u-v)≠0∧ze3 u (u-v) t=0
           then 1 else 0)+(if rr (a,t) v≠0∧rr (a,t) (u-v)≠0∧ze3 v (u-v) t=0
           then 1 else 0)=if a=θstar.1 then 0 else 3:=by
       intro a
       by_cases ha:a=θstar.1
       · rw [ite_eq_left ha]
         subst ha
         rw [ite_eq_right (fun h => h.1 (hrrstar u (Or.inl rfl))),ite_eq_right (fun h => h.1 (hrrstar u (Or.inl rfl))),ite_eq_right (fun h => h.1 (hrrstar v (Or.inr (Or.inl rfl))))]
         norm_num
       · rw [ite_eq_right ha]
         rw [ite_eq_left ⟨hrr a ha u hu hθstar.1,hrr a ha v hv hθstar.2,hF⟩,ite_eq_left ⟨hrr a ha u hu hθstar.1,hrr a ha (u-v) hd hrd,by
             rw [zgp,hF,neg_zero]⟩,ite_eq_left ⟨hrr a ha v hv hθstar.2,hrr a ha (u-v) hd hrd,by
             rw [zgq,hF,neg_zero]⟩]
         norm_num
     rw [sum_congr rfl (fun a _ => hterm a)]
     have h:=add_sum_erase univ
       (fun a => if a=θstar.1 then (0:ℤ) else 3) (mem_univ θstar.1)
     rw [ite_eq_left rfl,zero_add] at h
     rw [← h,sum_congr rfl (g:=fun _:F => (3:ℤ))
       (fun a ha => ite_eq_right (mem_erase.mp ha).1),sum_const,card_erase_of_mem (mem_univ θstar.1),card_univ,nsmul_eq_mul]
     have hq1:1≤qN:=Fintype.card_pos
     push_cast [Nat.cast_sub hq1]
     ring
   · rw [ite_eq_right hθ]
     have hF:ze3 u v t≠0:=by
       intro hF
       rcases zfb hu hF with h | h
       · exact ht h
       · exact hθ h
     apply sum_eq_zero
     intro a _
     rw [ite_eq_right (fun h => hF h.2.2),ite_eq_right (fun h => hF (by
         have:=h.2.2;rw [zgp] at this
         exact neg_eq_zero.mp this)),ite_eq_right (fun h => hF (by
         have:=h.2.2;rw [zgq] at this
         exact neg_eq_zero.mp this))]
     norm_num
lemma zg0 (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0)
   (s:F):∑ b:F,((zei (s,b) u v+zei (s,b) u (u-v)+zei (s,b) v (u-v):ℕ):ℤ)=if s∈zea u v then 3*qZ
     else if ∃ θ∈zec u v,θ.1=s then 3*(qZ-1)
     else 0:=by
 have hcast:∀ b:F,((zei (s,b) u v+zei (s,b) u (u-v)+zei (s,b) v (u-v):ℕ):ℤ)=(if rr (s,b) u≠0∧rr (s,b) v≠0∧ze4 u v s=0 then 1 else 0)+(if rr (s,b) u≠0∧rr (s,b) (u-v)≠0∧ze4 u (u-v) s=0
       then 1 else 0)+(if rr (s,b) v≠0∧rr (s,b) (u-v)≠0∧ze4 v (u-v) s=0
       then 1 else 0):=by
   intro b
   push_cast
   rw [zgw,zgw,zgw]
 rw [sum_congr rfl (fun b _ => hcast b)]
 by_cases hs:s∈zea u v
 · rw [ite_eq_left hs]
   have hG:ze4 u v s=0:=zfd hs
   rw [zet] at hs
   have hmd:(u-v) 2+s*(u-v) 3=0:=by
     simp only [Pi.sub_apply];lc hs.1-hs.2
   have hrr:∀ b:F,∀ e:V4,det e≠0→ e 2+s*e 3=0→ rr (s,b) e≠0:=by
     intro b e hde hm
     rw [zeo,hm,mul_zero,add_zero]
     exact zf7 hde hm
   rw [sum_congr rfl (g:=fun _:F => (3:ℤ)) ?_]
   · rw [sum_const,card_univ,nsmul_eq_mul];ring
   · intro b _
     rw [ite_eq_left ⟨hrr b u hu hs.1,hrr b v hv hs.2,hG⟩,ite_eq_left ⟨hrr b u hu hs.1,hrr b (u-v) hd hmd,by
         rw [zgr,hG,neg_zero]⟩,ite_eq_left ⟨hrr b v hv hs.2,hrr b (u-v) hd hmd,by
         rw [zgs,hG,neg_zero]⟩]
     norm_num
 · rw [ite_eq_right hs]
   by_cases hθ:∃ θ∈zec u v,θ.1=s
   · rw [ite_eq_left hθ]
     obtain ⟨θstar,hθstar,hθ1⟩:=hθ
     have hG:ze4 u v s=0:=by
       rw [← hθ1];exact zfc hθstar
     rw [zev] at hθstar
     have hrrstar:∀ e:V4,e=u∨e=v∨e=u-v→ rr (s,θstar.2) e=0:=by
       intro e he
       have hθeq:(s,θstar.2)=θstar:=Prod.ext hθ1.symm rfl
       rw [hθeq]
       rcases he with rfl | rfl | rfl
       · exact hθstar.1
       · exact hθstar.2
       · rw [zem,hθstar.1,hθstar.2,sub_zero]
     have hm:∀ e:V4,det e≠0→ rr θstar e=0→ e 2+s*e 3≠0:=by
       intro e hde hr
       have h:=zf8 hde hr
       rwa [hθ1] at h
     have hrr:∀ b:F,b≠θstar.2→ ∀ e:V4,det e≠0→ rr θstar e=0→ rr (s,b) e≠0:=by
       intro b hb e hde hrstar hr0
       have h2:rr (s,θstar.2) e=(e 0+s*e 1)+θstar.2*(e 2+s*e 3):=zeo s θstar.2 e
       have h3:rr (s,θstar.2) e=0:=by
         have hθeq:(s,θstar.2)=θstar:=Prod.ext hθ1.symm rfl
         rw [hθeq];exact hrstar
       have h1:rr (s,b) e=(e 0+s*e 1)+b*(e 2+s*e 3):=zeo s b e
       have hmul:(b-θstar.2)*(e 2+s*e 3)=0:=by
         lc hr0-h3-h1+h2
       exact (mul_eq_zero.mp hmul).elim (fun h => hb (sub_eq_zero.mp h))
         (hm e hde hrstar)
     have hrd:rr θstar (u-v)=0:=by
       rw [zem,hθstar.1,hθstar.2,sub_zero]
     have hterm:∀ b:F,(if rr (s,b) u≠0∧rr (s,b) v≠0∧ze4 u v s=0
           then (1:ℤ) else 0)+(if rr (s,b) u≠0∧rr (s,b) (u-v)≠0∧ze4 u (u-v) s=0
           then 1 else 0)+(if rr (s,b) v≠0∧rr (s,b) (u-v)≠0∧ze4 v (u-v) s=0
           then 1 else 0)=if b=θstar.2 then 0 else 3:=by
       intro b
       by_cases hb:b=θstar.2
       · rw [ite_eq_left hb]
         subst hb
         rw [ite_eq_right (fun h => h.1 (hrrstar u (Or.inl rfl))),ite_eq_right (fun h => h.1 (hrrstar u (Or.inl rfl))),ite_eq_right (fun h => h.1 (hrrstar v (Or.inr (Or.inl rfl))))]
         norm_num
       · rw [ite_eq_right hb]
         rw [ite_eq_left ⟨hrr b hb u hu hθstar.1,hrr b hb v hv hθstar.2,hG⟩,ite_eq_left ⟨hrr b hb u hu hθstar.1,hrr b hb (u-v) hd hrd,by
             rw [zgr,hG,neg_zero]⟩,ite_eq_left ⟨hrr b hb v hv hθstar.2,hrr b hb (u-v) hd hrd,by
             rw [zgs,hG,neg_zero]⟩]
         norm_num
     rw [sum_congr rfl (fun b _ => hterm b)]
     have h:=add_sum_erase univ
       (fun b => if b=θstar.2 then (0:ℤ) else 3) (mem_univ θstar.2)
     rw [ite_eq_left rfl,zero_add] at h
     rw [← h,sum_congr rfl (g:=fun _:F => (3:ℤ))
       (fun b hb => ite_eq_right (mem_erase.mp hb).1),sum_const,card_erase_of_mem (mem_univ θstar.2),card_univ,nsmul_eq_mul]
     have hq1:1≤qN:=Fintype.card_pos
     push_cast [Nat.cast_sub hq1]
     ring
   · rw [ite_eq_right hθ]
     have hG:ze4 u v s≠0:=by
       intro hG
       rcases zfe hu hG with h | h
       · exact hs h
       · exact hθ h
     apply sum_eq_zero
     intro b _
     rw [ite_eq_right (fun h => hG h.2.2),ite_eq_right (fun h => hG (by
         have:=h.2.2;rw [zgr] at this
         exact neg_eq_zero.mp this)),ite_eq_right (fun h => hG (by
         have:=h.2.2;rw [zgs] at this
         exact neg_eq_zero.mp this))]
     norm_num
lemma zg1 (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0):(zej u v:ℤ)=(zed u v:ℤ)*(6*qZ-6)-(Ap u v:ℤ)*(3*qZ-6):=by
 have hE:(zej u v:ℤ)=(∑ t:F,∑ a:F,((zeh (a,t) u v+zeh (a,t) u (u-v)+zeh (a,t) v (u-v):ℕ):ℤ))+(∑ s:F,∑ b:F,((zei (s,b) u v+zei (s,b) u (u-v)+zei (s,b) v (u-v):ℕ):ℤ)):=by
   unfold zej
   push_cast [Nat.cast_sum]
   rw [sum_add_distrib]
   congr 1
   · rw [Fintype.sum_prod_type,sum_comm]
   · rw [Fintype.sum_prod_type]
 rw [hE,sum_congr rfl (fun t _ => zgz hu hv hd t),sum_congr rfl (fun s _ => zg0 hu hv hd s)]
 have hPs:∀ t:F,(if t∈zeb u v then 3*qZ
      else if ∃ θ∈zec u v,θ.2=t then 3*(qZ-1)
      else 0)=(if t∈zeb u v then 3*qZ else 0)+(if t∈(zec u v).image Prod.snd then
       3*(qZ-1) else 0):=by
   intro t
   by_cases ht:t∈zeb u v
   · have himg:t∉(zec u v).image Prod.snd:=by
       intro himg
       rw [mem_image] at himg
       obtain ⟨θ,hθ,hθ2⟩:=himg
       exact zgx hu ht ⟨θ,hθ,hθ2⟩
     rw [ite_eq_left ht,ite_eq_left ht,ite_eq_right himg,add_zero]
   · rw [ite_eq_right ht,ite_eq_right ht,zero_add]
     by_cases himg:t∈(zec u v).image Prod.snd
     · rw [mem_image] at himg
       obtain ⟨θ,hθ,hθ2⟩:=himg
       rw [ite_eq_left ⟨θ,hθ,hθ2⟩,ite_eq_left (mem_image.mpr ⟨θ,hθ,hθ2⟩)]
     · have hnex:¬ ∃ θ∈zec u v,θ.2=t:=by
         rintro ⟨θ,hθ,hθ2⟩
         exact himg (mem_image.mpr ⟨θ,hθ,hθ2⟩)
       rw [ite_eq_right hnex,ite_eq_right himg]
 have hQs:∀ s:F,(if s∈zea u v then 3*qZ
      else if ∃ θ∈zec u v,θ.1=s then 3*(qZ-1)
      else 0)=(if s∈zea u v then 3*qZ else 0)+(if s∈(zec u v).image Prod.fst then
       3*(qZ-1) else 0):=by
   intro s
   by_cases hs:s∈zea u v
   · have himg:s∉(zec u v).image Prod.fst:=by
       intro himg
       rw [mem_image] at himg
       obtain ⟨θ,hθ,hθ1⟩:=himg
       exact zgy hu hs ⟨θ,hθ,hθ1⟩
     rw [ite_eq_left hs,ite_eq_left hs,ite_eq_right himg,add_zero]
   · rw [ite_eq_right hs,ite_eq_right hs,zero_add]
     by_cases himg:s∈(zec u v).image Prod.fst
     · rw [mem_image] at himg
       obtain ⟨θ,hθ,hθ1⟩:=himg
       rw [ite_eq_left ⟨θ,hθ,hθ1⟩,ite_eq_left (mem_image.mpr ⟨θ,hθ,hθ1⟩)]
     · have hnex:¬ ∃ θ∈zec u v,θ.1=s:=by
         rintro ⟨θ,hθ,hθ1⟩
         exact himg (mem_image.mpr ⟨θ,hθ,hθ1⟩)
       rw [ite_eq_right hnex,ite_eq_right himg]
 rw [sum_congr rfl (fun t _ => hPs t),sum_congr rfl (fun s _ => hQs s),sum_add_distrib,sum_add_distrib]
 have hsum_ind:∀ (S:Finset F) (c:ℤ),∑ t:F,(if t∈S then c else 0)=(#S:ℤ)*c:=by
   intro S c
   rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
 rw [hsum_ind,hsum_ind,hsum_ind,hsum_ind,card_image_of_injOn (ze7 hu),card_image_of_injOn (ze8 hu)]
 unfold zed Ap
 push_cast
 ring
end SumsProof
set_option linter.unusedSectionVars false
def zg2 (x0 x1 x2:F) (θ:P2) (u v:V4):Finset ((P2)×(P2)) :=
 flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧((pt ℓ x1∈Z θ u∧pt ℓ x2∈Z θ v)∨(pt ℓ x0∈Z θ u∧pt ℓ x2∈Z θ (u-v))∨(pt ℓ x0∈Z θ v∧pt ℓ x1∈Z θ (u-v)))
def zg3 (x0 x1 x2:F) (u v:V4):ℕ :=
 ∑ θ,#(zg2 x0 x1 x2 θ u v)
def Gq (q:ℕ):ℤ:=3*(q:ℤ) ^ 4-12*(q:ℤ) ^ 3+21*(q:ℤ) ^ 2-30*(q:ℤ)+26
def zg4 (θ:P2) (e:V4):Prop:=det e≠0∧rr θ e=0
instance (θ:P2) (e:V4):Decidable (zg4 θ e) :=
 inferInstanceAs (Decidable (det e≠0∧rr θ e=0))
lemma zg5 (ℓ:(P2)×(P2)) (x:F):(pt ℓ x).1=ℓ.1.1+ℓ.1.2*x:=rfl
lemma zg6 (ℓ:(P2)×(P2)) (x:F):(pt ℓ x).2=ℓ.2.1+ℓ.2.2*x:=rfl
lemma zg7 (t1 t2:F) (A B:V4) (p p':F):gv t1 t2 (A+B) p p'=gv t1 t2 A p p'+gv t1 t2 B p p':=by
 unfold gv;simp only [Pi.add_apply];ring
lemma zg8 (t1 t2:F) (A B:V4) (p p':F):gv t1 t2 (A-B) p p'=gv t1 t2 A p p'-gv t1 t2 B p p':=by
 unfold gv;simp only [Pi.sub_apply];ring
lemma zg9 {θ:P2} {e:V4} {P:P2}:P∈Z θ e↔e 3+(e 2+θ.1*e 3)*P.1+(e 1+θ.2*e 3)*P.2+rr θ e*P.1*P.2=0:=by
 rw [zac,zel]
lemma zha (θ:P2) (e:V4):e 3*rr θ e-(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=det e:=by
 unfold det rr;ring
lemma zhb {θ:P2} {e e':V4} {t:F}
   (h3:e' 3=t*e 3) (hm:e' 2+θ.1*e' 3=t*(e 2+θ.1*e 3))
   (hn:e' 1+θ.2*e' 3=t*(e 1+θ.2*e 3))
   (hr:rr θ e'=t*rr θ e):e'=t•e:=by
 have h2:e' 2=t*e 2:=by lc hm-θ.1*h3
 have h1:e' 1=t*e 1:=by lc hn-θ.2*h3
 have h0:e' 0=t*e 0:=by
   unfold rr at hr
   lc hr-θ.1*h1-θ.2*h2-(θ.1*θ.2)*h3
 funext i
 fin_cases i <;> simp only [Pi.smul_apply,smul_eq_mul] <;> assumption
lemma zhc {k m n r:F} (hD:k*r-m*n≠0) {P P':P2} (hP:P∈Q k m n r)
   (hP':P'∈Q k m n r) (h:P.1=P'.1):P=P':=by
 rw [zaf] at hP hP'
 have hn:n+r*P.1≠0:=fun h0 => hD (by lc r*hP-(m+r*P.2)*h0)
 refine Prod.ext h ?_
 have:(n+r*P.1)*(P.2-P'.2)=0:=by rw [← h] at hP';lc hP-hP'
 exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hn)
lemma BL {k m n r k' m' n' r':F} (hD:k*r-m*n≠0)
   (hind:¬ ∃ t:F,k'=t*k∧m'=t*m∧n'=t*n∧r'=t*r):#(Q k m n r ∩ Q k' m' n' r')≤2:=by
 by_contra hc
 obtain ⟨P1,h1,Q2,h2,P3,h3,h12,h13,h23⟩:=two_lt_card.mp (not_le.mp hc)
 have poly:∀ P∈Q k m n r ∩ Q k' m' n' r',(k'*n-n'*k)+(k'*r+m'*n-n'*m-r'*k)*P.1+(m'*r-r'*m)*P.1 ^ 2=0:=by
   intro P hP
   obtain ⟨hP,hP'⟩:=mem_inter.mp hP
   rw [zaf] at hP hP'
   lc (n+r*P.1)*hP'-(n'+r'*P.1)*hP
 have ne:∀ P∈Q k m n r ∩ Q k' m' n' r',∀ P'∈Q k m n r ∩ Q k' m' n' r',P≠P'→ P.1≠P'.1:=fun P hP P' hP' hne h =>
   hne (zhc hD (mem_inter.mp hP).1 (mem_inter.mp hP').1 h)
 obtain ⟨c2,c1,c0⟩:=zc7 (ne _ h1 _ h2 h12) (ne _ h1 _ h3 h13) (ne _ h2 _ h3 h23)
   (poly _ h1) (poly _ h2) (poly _ h3)
 refine hind ⟨(k'*r-m'*n) / (k*r-m*n),?_,?_,?_,?_⟩ <;> rw [div_mul_eq_mul_div,eq_div_iff hD] <;> apply mul_left_cancel₀ hD
 · lc m ^ 2*n*c0-k*m*n*c1+k ^ 2*n*c2
 · lc m ^ 2*r*c0-k*m*r*c1+k ^ 2*r*c2
 · lc -r*(k*r-2*m*n)*c0-m*n ^ 2*c1+k*n ^ 2*c2
 · lc m*r ^ 2*c0-k*r ^ 2*c1+n*(2*k*r-m*n)*c2
def zhd {y z:F} (h:y≠z):((P2)×(P2)) ≃ ((P2)×(P2)) where
 toFun ℓ:=(pt ℓ y,pt ℓ z)
 invFun P:=(((z*P.1.1-y*P.2.1) / (z-y),(P.2.1-P.1.1) / (z-y)),((z*P.1.2-y*P.2.2) / (z-y),(P.2.2-P.1.2) / (z-y)))
 left_inv ℓ:=by
   have:z-y≠0:=sub_ne_zero.mpr h.symm
   obtain ⟨⟨a,b⟩,c,d⟩:=ℓ
   simp only [pt,Prod.mk.injEq]
   refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> field_simp <;> ring
 right_inv P:=by
   have:z-y≠0:=sub_ne_zero.mpr h.symm
   obtain ⟨⟨a,b⟩,c,d⟩:=P
   simp only [pt,Prod.mk.injEq]
   refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> field_simp <;> ring
lemma zhe {y z:F} (h:y≠z) (U:Finset ((P2)×(P2))):#(flt fun ℓ => (pt ℓ y,pt ℓ z)∈U)=#U :=
 card_equiv (zhd h) fun ℓ => by simp [zhd]
lemma ie3 {α:Type*} [DecidableEq α] (A B C:Finset α):#(A ∪ B ∪ C)+#(A ∩ B)+#(A ∩ C)+#(B ∩ C)=#A+#B+#C+#(A ∩ B ∩ C):=by
 have h1:=card_union_add_card_inter (A ∪ B) C
 have h2:=card_union_add_card_inter A B
 have h3:=card_union_add_card_inter (A ∩ C) (B ∩ C)
 rw [union_inter_distrib_right] at h1
 rw [show A ∩ C ∩ (B ∩ C)=A ∩ B ∩ C by ext;simp only [mem_inter];tauto] at h3
 omega
section Independent
variable {x0 x1 x2:F} {θ:F×F} {u v:Fin 4→ F}
lemma zd8.ne_zero_left (h:zd8 u v):u≠0:=by
 intro hu
 have:=(h 1 0 (by simp [hu])).1
 exact one_ne_zero this
lemma zd8.ne_zero_right (h:zd8 u v):v≠0:=by
 intro hv
 have:=(h 0 1 (by simp [hv])).2
 exact one_ne_zero this
lemma zd8.sub_ne_zero (h:zd8 u v):u-v≠0:=by
 intro hd
 have huv:u=v:=sub_eq_zero.mp hd
 have:=(h (-1) 1 (by rw [huv];simp)).2
 exact one_ne_zero this
lemma zd8.not_smul (h:zd8 u v) {t:F} (ht:v=t•u):False:=by
 have:=(h (-t) 1 (by rw [ht];simp [neg_smul])).2
 exact one_ne_zero this
lemma zhf {a b:V4} {P:P2} (ha:P∈Z θ a) (hb:P∈Z θ b):P∈Z θ (a+b):=by
 rw [zac] at ha hb ⊢;rw [zg7,ha,hb,add_zero]
lemma zhg {a b:V4} {P:P2} (ha:P∈Z θ a) (hb:P∈Z θ b):P∈Z θ (a-b):=by
 rw [zac] at ha hb ⊢;rw [zg8,ha,hb,sub_zero]
lemma zhh:Z θ u ∩ Z θ v=Z θ u ∩ Z θ (u-v):=by
 ext P
 simp only [mem_inter]
 constructor
 · rintro ⟨hu,hv⟩;exact ⟨hu,zhg hu hv⟩
 · rintro ⟨hu,hd⟩
   refine ⟨hu,?_⟩
   have:v=u-(u-v):=by abel
   rw [this];exact zhg hu hd
lemma zhi:Z θ u ∩ Z θ v=Z θ v ∩ Z θ (u-v):=by
 ext P
 simp only [mem_inter]
 constructor
 · rintro ⟨hu,hv⟩;exact ⟨hv,zhg hu hv⟩
 · rintro ⟨hv,hd⟩
   refine ⟨?_,hv⟩
   have:u=v+(u-v):=by abel
   rw [this];exact zhf hv hd
lemma zhj {e:V4} (he:e≠0)
   (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   {ℓ:(P2)×(P2)} (hb1:ℓ.1.2≠0) (hb2:ℓ.2.2≠0)
   (h0:pt ℓ x0∈Z θ e) (h1:pt ℓ x1∈Z θ e) (h2:pt ℓ x2∈Z θ e):zg4 θ e∧(e 2+θ.1*e 3)*ℓ.1.2+(e 1+θ.2*e 3)*ℓ.2.2=0∧e 3+(e 2+θ.1*e 3)*ℓ.1.1+(e 1+θ.2*e 3)*ℓ.2.1=0:=by
 rw [zg9,zg5,zg6] at h0 h1 h2
 obtain ⟨hc2,hc1,hc0⟩:=zc7 (c0:=e 3+(e 2+θ.1*e 3)*ℓ.1.1+(e 1+θ.2*e 3)*ℓ.2.1+rr θ e*ℓ.1.1*ℓ.2.1)
   (c1:=(e 2+θ.1*e 3)*ℓ.1.2+(e 1+θ.2*e 3)*ℓ.2.2+rr θ e*(ℓ.1.1*ℓ.2.2+ℓ.2.1*ℓ.1.2))
   (c2:=rr θ e*ℓ.1.2*ℓ.2.2) h01 h02 h12
   (by lc h0) (by lc h1) (by lc h2)
 have hr:rr θ e=0:=by
   have:rr θ e*(ℓ.1.2*ℓ.2.2)=0:=by lc hc2
   exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hb1 hb2)
 have htan:(e 2+θ.1*e 3)*ℓ.1.2+(e 1+θ.2*e 3)*ℓ.2.2=0:=by
   rw [hr] at hc1;lc hc1
 have hint:e 3+(e 2+θ.1*e 3)*ℓ.1.1+(e 1+θ.2*e 3)*ℓ.2.1=0:=by
   rw [hr] at hc0;lc hc0
 have hmn:(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=-det e:=by
   have:=zha θ e;rw [hr] at this;lc -this
 have hm:e 2+θ.1*e 3≠0:=by
   intro hm0
   have hn0:e 1+θ.2*e 3=0:=by
     rw [hm0] at htan
     simp only [zero_mul,zero_add] at htan
     exact (mul_eq_zero.mp htan).resolve_right hb2
   have he3:e 3=0:=by rw [hm0,hn0] at hint;simpa using hint
   apply he
   have he2:e 2=0:=by lc hm0-θ.1*he3
   have he1:e 1=0:=by lc hn0-θ.2*he3
   have he0:e 0=0:=by
     unfold rr at hr;lc hr-θ.1*he1-θ.2*he2-(θ.1*θ.2)*he3
   funext i
   fin_cases i <;> simp [he0,he1,he2,he3]
 have hn:e 1+θ.2*e 3≠0:=by
   intro hn0
   rw [hn0] at htan
   simp only [zero_mul,add_zero] at htan
   exact hm ((mul_eq_zero.mp htan).resolve_right hb1)
 have hdet:det e≠0:=by
   intro hd
   rw [hd] at hmn
   simp only [neg_zero] at hmn
   exact (mul_ne_zero hm hn) hmn
 exact ⟨⟨hdet,hr⟩,htan,hint⟩
lemma zhk (m n y:F) (P:P2) (b:F):pt (zdv m n y P b) y=P:=by
 simp only [pt,zdv,Prod.ext_iff]
 constructor <;> ring
lemma zhl {e:V4} (he:e≠0)
   (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   {S:Finset (P2)} (hS:S ⊆ Z θ e) (y:F):#(flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x0∈Z θ e∧pt ℓ x1∈Z θ e∧pt ℓ x2∈Z θ e∧pt ℓ y∈S)=if zg4 θ e then (qN-1)*#S else 0:=by
 by_cases hd:zg4 θ e
 · simp only [hd,ite_true]
   have hmn:(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=-det e:=by
     have h:=zha θ e;rw [hd.2] at h;lc -h
   have hm:e 2+θ.1*e 3≠0:=fun h0 => hd.1 (by rw [h0] at hmn;simpa using hmn.symm)
   have hn:e 1+θ.2*e 3≠0:=fun h0 => hd.1 (by rw [h0] at hmn;simpa using hmn.symm)
   have hset:(flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x0∈Z θ e∧pt ℓ x1∈Z θ e∧pt ℓ x2∈Z θ e∧pt ℓ y∈S)=(S ×ˢ (univ.erase 0)).image
         (fun Pb => zdv (e 2+θ.1*e 3) (e 1+θ.2*e 3) y Pb.1 Pb.2):=by
     ext ℓ
     simp only [mem_filter,mem_univ,true_and,mem_image,mem_product,mem_erase]
     constructor
     · rintro ⟨hb1,hb2,h0,h1,h2,hy⟩
       obtain ⟨-,htan,-⟩:=zhj he h01 h02 h12 hb1 hb2 h0 h1 h2
       have hb2eq:ℓ.2.2=-((e 2+θ.1*e 3)*ℓ.1.2) / (e 1+θ.2*e 3):=by
         rw [eq_div_iff hn];lc htan
       refine ⟨(pt ℓ y,ℓ.1.2),⟨hy,hb1,trivial⟩,?_⟩
       simp only [zdv,zg5,zg6,Prod.ext_iff]
       refine ⟨⟨by ring,trivial⟩,⟨?_,hb2eq.symm⟩⟩
       rw [← hb2eq];ring
     · rintro ⟨⟨P,b⟩,⟨hP,hb,-⟩,rfl⟩
       have hb2:-((e 2+θ.1*e 3)*b) / (e 1+θ.2*e 3)≠0:=div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hm hb)) hn
       have hP0:e 3+(e 2+θ.1*e 3)*P.1+(e 1+θ.2*e 3)*P.2=0:=by
         have h:=zg9.mp (hS hP);rw [hd.2] at h;lc h
       have htan':(e 2+θ.1*e 3)*b+(e 1+θ.2*e 3)*(-((e 2+θ.1*e 3)*b) / (e 1+θ.2*e 3))=0:=by
         rw [mul_comm (e 1+θ.2*e 3) (-((e 2+θ.1*e 3)*b) / (e 1+θ.2*e 3)),div_mul_cancel₀ _ hn];simp
       have hmem:∀ x:F,pt (zdv (e 2+θ.1*e 3) (e 1+θ.2*e 3) y P b) x∈Z θ e:=by
         intro x
         rw [zg9,hd.2]
         simp only [zdv,zg5,zg6]
         lc hP0+(x-y)*htan'
       refine ⟨hb,hb2,hmem x0,hmem x1,hmem x2,?_⟩
       rw [zhk];exact hP
   rw [hset,card_image_of_injOn,card_product,card_erase_of_mem (mem_univ 0),card_univ,mul_comm]
   rintro ⟨P,b⟩-⟨P',b'⟩-h
   have hb:b=b':=by
     have:=congrArg (fun ℓ => ℓ.1.2) h
     simpa [zdv] using this
   have hP:P=P':=by
     have:=congrArg (fun ℓ => pt ℓ y) h
     rwa [zhk,zhk] at this
   exact Prod.ext hP hb
 · simp only [hd,ite_false]
   rw [card_eq_zero,filter_eq_empty_iff]
   intro ℓ _ hℓ
   obtain ⟨hb1,hb2,h0,h1,h2,-⟩:=hℓ
   exact hd (zhj he h01 h02 h12 hb1 hb2 h0 h1 h2).1
lemma zhm {y z:F} (hyz:y≠z) (ℓ:(P2)×(P2)):(pt ℓ y).1≠(pt ℓ z).1↔ℓ.1.2≠0:=by
 rw [zg5,zg5]
 constructor
 · intro h hb;apply h;rw [hb];simp
 · intro hb h;apply hb
   have:ℓ.1.2*(y-z)=0:=by lc h
   exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hyz)
lemma zhn {y z:F} (hyz:y≠z) (ℓ:(P2)×(P2)):(pt ℓ y).2≠(pt ℓ z).2↔ℓ.2.2≠0:=by
 rw [zg6,zg6]
 constructor
 · intro h hb;apply h;rw [hb];simp
 · intro hb h;apply hb
   have:ℓ.2.2*(y-z)=0:=by lc h
   exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hyz)
lemma zho {y z:F} (hyz:y≠z) (S T:Finset (P2)):#(flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ y∈S∧pt ℓ z∈T)=PC S T:=by
 unfold PC
 rw [← zhe hyz ((S ×ˢ T).filter fun PQ => PQ.1.1≠PQ.2.1∧PQ.1.2≠PQ.2.2)]
 congr 1
 ext ℓ
 simp only [mem_filter,mem_univ,true_and,mem_product]
 constructor
 · rintro ⟨hb1,hb2,hS,hT⟩
   exact ⟨⟨hS,hT⟩,(zhm hyz ℓ).mpr hb1,(zhn hyz ℓ).mpr hb2⟩
 · rintro ⟨⟨hS,hT⟩,h1,h2⟩
   exact ⟨(zhm hyz ℓ).mp h1,(zhn hyz ℓ).mp h2,hS,hT⟩
def ev0 (_x0 x1 x2:F) (θ:P2) (u v:V4):Finset ((P2)×(P2)) :=
 flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x1∈Z θ u∧pt ℓ x2∈Z θ v
def ev1 (x0 _x1 x2:F) (θ:P2) (u v:V4):Finset ((P2)×(P2)) :=
 flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x0∈Z θ u∧pt ℓ x2∈Z θ (u-v)
def ev2 (x0 x1 _x2:F) (θ:P2) (u v:V4):Finset ((P2)×(P2)) :=
 flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x0∈Z θ v∧pt ℓ x1∈Z θ (u-v)
def zhp (u v:V4):ℕ:=∑ θ',zd5 θ' u v*zd6 θ' u v
lemma zd8.not_smul' (h:zd8 u v) {t:F} (ht:u=t•v):False:=by
 have:=(h 1 (-t) (by rw [ht];simp [neg_smul])).1
 exact one_ne_zero this
lemma zhq (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2) (hind:zd8 u v):(#(zg2 x0 x1 x2 θ u v):ℤ)=(PC (Z θ u) (Z θ v):ℤ)+(PC (Z θ u) (Z θ (u-v)):ℤ)+(PC (Z θ v) (Z θ (u-v)):ℤ)-(qZ-1)*(zd5 θ u v:ℤ)*(zd6 θ u v:ℤ):=by
 have hu:u≠0:=hind.ne_zero_left
 have hv:v≠0:=hind.ne_zero_right
 have hd:u-v≠0:=hind.sub_ne_zero
 have hZu_of:∀ {P:P2},P∈Z θ v→ P∈Z θ (u-v)→ P∈Z θ u:=by
   intro P h1 h2
   have h:u=v+(u-v):=by abel
   rw [h];exact zhf h1 h2
 have hZv_of:∀ {P:P2},P∈Z θ u→ P∈Z θ (u-v)→ P∈Z θ v:=by
   intro P h1 h2
   have h:v=u-(u-v):=by abel
   rw [h];exact zhg h1 h2
 have hgood:zg2 x0 x1 x2 θ u v=ev0 x0 x1 x2 θ u v ∪ ev1 x0 x1 x2 θ u v ∪ ev2 x0 x1 x2 θ u v:=by
   ext ℓ
   simp only [zg2,ev0,ev1,ev2,mem_filter,mem_univ,true_and,mem_union]
   tauto
 have hs0:#(ev0 x0 x1 x2 θ u v)=PC (Z θ u) (Z θ v):=zho h12 _ _
 have hs1:#(ev1 x0 x1 x2 θ u v)=PC (Z θ u) (Z θ (u-v)):=zho h02 _ _
 have hs2:#(ev2 x0 x1 x2 θ u v)=PC (Z θ v) (Z θ (u-v)):=zho h01 _ _
 have hpair01:ev0 x0 x1 x2 θ u v ∩ ev1 x0 x1 x2 θ u v=flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x0∈Z θ u∧pt ℓ x1∈Z θ u∧pt ℓ x2∈Z θ u∧pt ℓ x2∈Z θ u ∩ Z θ v:=by
   ext ℓ
   simp only [ev0,ev1,mem_inter,mem_filter,mem_univ,true_and]
   constructor
   · rintro ⟨⟨hb1,hb2,h1u,h2v⟩,-,-,h0u,h2d⟩
     have h2u:pt ℓ x2∈Z θ u:=hZu_of h2v h2d
     exact ⟨hb1,hb2,h0u,h1u,h2u,h2u,h2v⟩
   · rintro ⟨hb1,hb2,h0u,h1u,-,h2u,h2v⟩
     exact ⟨⟨hb1,hb2,h1u,h2v⟩,hb1,hb2,h0u,zhg h2u h2v⟩
 have hpair02:ev0 x0 x1 x2 θ u v ∩ ev2 x0 x1 x2 θ u v=flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x0∈Z θ v∧pt ℓ x1∈Z θ v∧pt ℓ x2∈Z θ v∧pt ℓ x1∈Z θ u ∩ Z θ v:=by
   ext ℓ
   simp only [ev0,ev2,mem_inter,mem_filter,mem_univ,true_and]
   constructor
   · rintro ⟨⟨hb1,hb2,h1u,h2v⟩,-,-,h0v,h1d⟩
     have h1v:pt ℓ x1∈Z θ v:=hZv_of h1u h1d
     exact ⟨hb1,hb2,h0v,h1v,h2v,h1u,h1v⟩
   · rintro ⟨hb1,hb2,h0v,-,h2v,h1u,h1v⟩
     exact ⟨⟨hb1,hb2,h1u,h2v⟩,hb1,hb2,h0v,zhg h1u h1v⟩
 have hpair12:ev1 x0 x1 x2 θ u v ∩ ev2 x0 x1 x2 θ u v=flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x0∈Z θ (u-v)∧pt ℓ x1∈Z θ (u-v)∧pt ℓ x2∈Z θ (u-v)∧pt ℓ x0∈Z θ u ∩ Z θ v:=by
   ext ℓ
   simp only [ev1,ev2,mem_inter,mem_filter,mem_univ,true_and]
   constructor
   · rintro ⟨⟨hb1,hb2,h0u,h2d⟩,-,-,h0v,h1d⟩
     exact ⟨hb1,hb2,zhg h0u h0v,h1d,h2d,h0u,h0v⟩
   · rintro ⟨hb1,hb2,-,h1d,h2d,h0u,h0v⟩
     exact ⟨⟨hb1,hb2,h0u,h2d⟩,hb1,hb2,h0v,h1d⟩
 have hp01:#(ev0 x0 x1 x2 θ u v ∩ ev1 x0 x1 x2 θ u v)=if zg4 θ u then (qN-1)*zd6 θ u v else 0:=by
   rw [hpair01];exact zhl hu h01 h02 h12 inter_subset_left x2
 have hp02:#(ev0 x0 x1 x2 θ u v ∩ ev2 x0 x1 x2 θ u v)=if zg4 θ v then (qN-1)*zd6 θ u v else 0:=by
   rw [hpair02];exact zhl hv h01 h02 h12 inter_subset_right x1
 have hp12:#(ev1 x0 x1 x2 θ u v ∩ ev2 x0 x1 x2 θ u v)=if zg4 θ (u-v) then (qN-1)*zd6 θ u v else 0:=by
   rw [hpair12]
   refine zhl hd h01 h02 h12 ?_ x0
   intro P hP
   exact zhg (mem_inter.mp hP).1 (mem_inter.mp hP).2
 have htriple:#(ev0 x0 x1 x2 θ u v ∩ ev1 x0 x1 x2 θ u v ∩ ev2 x0 x1 x2 θ u v)=0:=by
   rw [card_eq_zero,eq_empty_iff_forall_notMem]
   intro ℓ hℓ
   simp only [ev0,ev1,ev2,mem_inter,mem_filter,mem_univ,true_and] at hℓ
   obtain ⟨⟨⟨hb1,hb2,h1u,h2v⟩,-,-,h0u,h2d⟩,-,-,h0v,h1d⟩:=hℓ
   have h2u:pt ℓ x2∈Z θ u:=hZu_of h2v h2d
   have h1v:pt ℓ x1∈Z θ v:=hZv_of h1u h1d
   obtain ⟨hdu,htanu,hintu⟩:=zhj hu h01 h02 h12 hb1 hb2 h0u h1u h2u
   obtain ⟨hdv,htanv,hintv⟩:=zhj hv h01 h02 h12 hb1 hb2 h0v h1v h2v
   have hmu:u 2+θ.1*u 3≠0:=by
     intro h0
     have hmn:(u 2+θ.1*u 3)*(u 1+θ.2*u 3)=-det u:=by
       have h:=zha θ u;rw [hdu.2] at h;lc -h
     rw [h0] at hmn
     exact hdu.1 (by simpa using hmn.symm)
   set lam:F:=(v 2+θ.1*v 3) / (u 2+θ.1*u 3) with hlam
   have hm_eq:v 2+θ.1*v 3=lam*(u 2+θ.1*u 3):=by
     rw [hlam,div_mul_cancel₀ _ hmu]
   have hn_eq:v 1+θ.2*v 3=lam*(u 1+θ.2*u 3):=by
     have h:(v 1+θ.2*v 3)*ℓ.2.2=(lam*(u 1+θ.2*u 3))*ℓ.2.2:=by
       lc htanv-lam*htanu-ℓ.1.2*hm_eq
     exact mul_right_cancel₀ hb2 h
   have hk_eq:v 3=lam*u 3:=by
     lc hintv-lam*hintu-ℓ.1.1*hm_eq-ℓ.2.1*hn_eq
   have hr_eq:rr θ v=lam*rr θ u:=by rw [hdv.2,hdu.2,mul_zero]
   exact hind.not_smul (zhb hk_eq hm_eq hn_eq hr_eq)
 have hie:=ie3 (ev0 x0 x1 x2 θ u v) (ev1 x0 x1 x2 θ u v) (ev2 x0 x1 x2 θ u v)
 have hpair:((if zg4 θ u then (qN-1)*zd6 θ u v else 0:ℕ):ℤ)+((if zg4 θ v then (qN-1)*zd6 θ u v else 0:ℕ):ℤ)+((if zg4 θ (u-v) then (qN-1)*zd6 θ u v else 0:ℕ):ℤ)=(qZ-1)*(zd5 θ u v:ℤ)*(zd6 θ u v:ℤ):=by
   have ht:zd5 θ u v=(if zg4 θ u then 1 else 0)+(if zg4 θ v then 1 else 0)+(if zg4 θ (u-v) then 1 else 0):=rfl
   by_cases hdu:zg4 θ u <;> by_cases hdv:zg4 θ v <;> by_cases hdd:zg4 θ (u-v) <;> simp only [ht,hdu,hdv,hdd,ite_true,ite_false] <;> push_cast [Nat.cast_sub (Fintype.card_pos (α:=F))] <;> ring
 have hieZ:(#(zg2 x0 x1 x2 θ u v):ℤ)+(qZ-1)*(zd5 θ u v:ℤ)*(zd6 θ u v:ℤ)=(PC (Z θ u) (Z θ v):ℤ)+(PC (Z θ u) (Z θ (u-v)):ℤ)+(PC (Z θ v) (Z θ (u-v)):ℤ):=by
   have h:=congrArg (Nat.cast:ℕ→ ℤ) hie
   push_cast at h
   rw [← hgood,hs0,hs1,hs2,hp01,hp02,hp12,htriple] at h
   simp only [Nat.cast_zero,add_zero] at h
   rw [← hpair]
   linarith [h]
 linarith [hieZ]
lemma zhr (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (hind:zd8 u v):(zg3 x0 x1 x2 u v:ℤ)=(∑ θ',((PC (Z θ' u) (Z θ' v):ℤ)+(PC (Z θ' u) (Z θ' (u-v)):ℤ)+(PC (Z θ' v) (Z θ' (u-v)):ℤ)))-(qZ-1)*(zhp u v:ℤ):=by
 have h1:(zg3 x0 x1 x2 u v:ℤ)=∑ θ',((PC (Z θ' u) (Z θ' v):ℤ)+(PC (Z θ' u) (Z θ' (u-v)):ℤ)+(PC (Z θ' v) (Z θ' (u-v)):ℤ)-(qZ-1)*(zd5 θ' u v:ℤ)*(zd6 θ' u v:ℤ)):=by
   unfold zg3
   rw [Nat.cast_sum]
   exact sum_congr rfl fun θ' _ => zhq h01 h02 h12 hind
 rw [h1,sum_sub_distrib]
 congr 1
 rw [zhp,Nat.cast_sum,mul_sum]
 exact sum_congr rfl fun θ' _ => by push_cast;ring
lemma zhs (hind:zd8 u v)
   (hdet:det u≠0∨det v≠0∨det (u-v)≠0):zd6 θ u v≤2:=by
 have hD_of:∀ {e:V4},det e≠0→ e 3*rr θ e-(e 2+θ.1*e 3)*(e 1+θ.2*e 3)≠0:=by
   intro e he;rw [zha];exact he
 rcases hdet with hdu | hdv | hdd
 · unfold zd6
   rw [zag θ u,zag θ v]
   refine BL (hD_of hdu) ?_
   rintro ⟨t,h3,hm,hn,hr⟩
   exact hind.not_smul (zhb h3 hm hn hr)
 · unfold zd6
   rw [inter_comm,zag θ v,zag θ u]
   refine BL (hD_of hdv) ?_
   rintro ⟨t,h3,hm,hn,hr⟩
   exact hind.not_smul' (zhb h3 hm hn hr)
 · unfold zd6
   rw [zhh,inter_comm,zag θ (u-v),zag θ u]
   refine BL (hD_of hdd) ?_
   rintro ⟨t,h3,hm,hn,hr⟩
   have hu_eq:u=t•(u-v):=zhb h3 hm hn hr
   have hsum:(1-t)•u+t•v=0:=by
     have h:(1-t)•u+t•v=u-t•(u-v):=by module
     rw [h,← hu_eq,sub_self]
   have ht:t=0:=(hind (1-t) t hsum).2
   rw [ht] at hu_eq
   simp only [zero_smul] at hu_eq
   exact hind.ne_zero_left hu_eq
lemma zht {q z σ' A' B:ℕ} {good base E S0 S1 N3:ℤ}
   (hq:4≤q) (hz:z=0∨z=1∨z=3)
   (hAσ:A'≤σ') (hσ:σ'≤2)
   (hA:z=1∨z=3→ A'=0) (hσ3:z=3→ σ'≤1)
   (hB:B=if z=3 then 1 else 0)
   (hN3:N3=(σ':ℤ)-(A':ℤ))
   (hbase:base=3*(q:ℤ) ^ 4-12*(q:ℤ) ^ 3+21*(q:ℤ) ^ 2-24*(q:ℤ)+18+(2*(q:ℤ)-6)*(z:ℤ)+3*N3)
   (hE:E=(σ':ℤ)*(6*(q:ℤ)-6)-(A':ℤ)*(3*(q:ℤ)-6))
   (hS0:S0=(B:ℤ)*(q:ℤ) ^ 2+(σ':ℤ)*((q:ℤ)-1) ^ 2+(A':ℤ)*((q:ℤ)-1))
   (hS1:S1=((σ':ℤ)-(A':ℤ))*(3*(q:ℤ)-6+(z:ℤ))+((A':ℤ)+(B:ℤ))*(3*(q:ℤ)-3+(z:ℤ)))
   (hgood:good=base-E+3*S0-((q:ℤ)-1)*S1):Gq q≤good∧(good=Gq q↔z=1∧σ'=2):=by
 have hqZ:(4:ℤ)≤(q:ℤ):=by exact_mod_cast hq
 interval_cases σ' <;> interval_cases A' <;> rcases hz with rfl | rfl | rfl <;> simp at hB hA hσ3 <;> subst hB <;> subst hN3 <;> subst hbase <;> subst hE <;> subst hS0 <;> subst hS1 <;> subst hgood <;> unfold Gq <;> ring_nf <;> refine ⟨by nlinarith [hqZ],?_,?_⟩ <;> intro h <;> first
     | trivial
     | (exfalso;nlinarith [h,hqZ])
lemma zhu {lam mu:F} (_hlam0:lam≠0) (_hlam1:lam≠1)
   (_hmu0:mu≠0) (_hmu1:mu≠1) (_hne:lam≠mu):det (![0,1,1,0]:V4)=-1∧det (![-lam*mu,lam+mu,0,1]:V4)=-lam*mu∧det ((![0,1,1,0]:V4)-![-lam*mu,lam+mu,0,1])=-((lam-1)*(mu-1))∧zd7 (![0,1,1,0]:V4) ![-lam*mu,lam+mu,0,1]=1∧zd8 (![0,1,1,0]:V4) ![-lam*mu,lam+mu,0,1]:=by
 refine ⟨by simp [det],by simp [det],by simp [det,Pi.sub_apply];ring,by simp [zd7],?_⟩
 intro a b hab
 have h3:=congrFun hab 3
 have h1:=congrFun hab 1
 simp at h3 h1
 exact ⟨by lc h1-(lam+mu)*h3,h3⟩
end Independent
def zhv (xi xj:F) (C C':Finset (P2)):Finset ((P2)×(P2)) :=
 flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ xi∈C∧pt ℓ xj∈C'
def zhw (x:F) (C:Finset (P2)):Finset ((P2)×(P2)) :=
 flt fun ℓ => ℓ.1.2≠0∧ℓ.2.2≠0∧pt ℓ x∈C
def Mq (q:ℕ):ℤ :=
 min (((q:ℤ)-2) ^ 2*(4*(q:ℤ) ^ 2-10*(q:ℤ)+5))
   (((q:ℤ)-1)*((q:ℤ)-2)*(3*(q:ℤ) ^ 2-8*(q:ℤ)+4))
omit [Fintype F] [DecidableEq F] in
lemma zhx (t1 t2:F) (s:F) (A:V4) (p p':F):gv t1 t2 (s•A) p p'=s*gv t1 t2 A p p':=by
 unfold gv;simp only [Pi.smul_apply,smul_eq_mul];ring
omit [Fintype F] [DecidableEq F] in
lemma zhy (t1 t2:F) (p p':F):gv t1 t2 (0:V4) p p'=0:=by
 unfold gv;simp only [Pi.zero_apply,mul_zero,add_zero]
lemma zhz {θ:P2} {s:F} (hs:s≠0) (e:V4):Z θ (s•e)=Z θ e:=by
 ext P
 simp only [zac,zhx,mul_eq_zero,hs,false_or]
lemma zh0 (θ:P2):Z θ (0:V4)=univ:=by
 ext P
 simp only [zac,zhy,mem_univ]
def zh1 (xi xj:F) (PQ:(P2)×(P2)):(P2)×(P2) :=
 ((PQ.1.1-(PQ.2.1-PQ.1.1) / (xj-xi)*xi,(PQ.2.1-PQ.1.1) / (xj-xi)),
  (PQ.1.2-(PQ.2.2-PQ.1.2) / (xj-xi)*xi,(PQ.2.2-PQ.1.2) / (xj-xi)))
omit [Fintype F] [DecidableEq F] in
lemma zh2 {xi xj:F} (h:xi≠xj) (PQ:(P2)×(P2)):pt (zh1 xi xj PQ) xi=PQ.1:=by
 have h':xj-xi≠0:=sub_ne_zero.mpr (Ne.symm h)
 apply Prod.ext <;> simp only [pt,zh1] <;> field_simp <;> ring
omit [Fintype F] [DecidableEq F] in
lemma zh3 {xi xj:F} (h:xi≠xj) (PQ:(P2)×(P2)):pt (zh1 xi xj PQ) xj=PQ.2:=by
 have h':xj-xi≠0:=sub_ne_zero.mpr (Ne.symm h)
 apply Prod.ext <;> simp only [pt,zh1] <;> field_simp <;> ring
lemma zh4 {xi xj:F} (h:xi≠xj) (C C':Finset (P2)):#(zhv xi xj C C')=PC C C':=by
 have h':xj-xi≠0:=sub_ne_zero.mpr (Ne.symm h)
 unfold PC
 apply card_nbij' (fun ℓ => (pt ℓ xi,pt ℓ xj)) (zh1 xi xj)
 · intro ℓ hℓ
   simp only [mem_coe,zhv,mem_filter,mem_univ,true_and] at hℓ
   obtain ⟨hb1,hb2,hC,hC'⟩:=hℓ
   simp only [mem_coe,mem_filter,mem_product]
   refine ⟨⟨hC,hC'⟩,?_,?_⟩
   · intro heq
     have hdiff:ℓ.1.2*(xj-xi)=0:=by
       simp only [pt] at heq;lc -heq
     exact (mul_ne_zero hb1 h') hdiff
   · intro heq
     have hdiff:ℓ.2.2*(xj-xi)=0:=by
       simp only [pt] at heq;lc -heq
     exact (mul_ne_zero hb2 h') hdiff
 · intro PQ hPQ
   simp only [mem_coe,mem_filter,mem_product] at hPQ
   obtain ⟨⟨hC,hC'⟩,hd1,hd2⟩:=hPQ
   simp only [mem_coe,zhv,mem_filter,mem_univ,true_and]
   refine ⟨?_,?_,?_,?_⟩
   · show (PQ.2.1-PQ.1.1) / (xj-xi)≠0
     exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hd1)) h'
   · show (PQ.2.2-PQ.1.2) / (xj-xi)≠0
     exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hd2)) h'
   · rw [zh2 h];exact hC
   · rw [zh3 h];exact hC'
 · intro ℓ _
   obtain ⟨⟨a1,b1⟩,⟨a2,b2⟩⟩:=ℓ
   apply Prod.ext <;> apply Prod.ext <;> simp only [zh1,pt] <;> field_simp <;> ring
 · intro PQ _
   obtain ⟨P,Q⟩:=PQ
   show (pt (zh1 xi xj (P,Q)) xi,pt (zh1 xi xj (P,Q)) xj)=(P,Q)
   rw [zh2 h,zh3 h]
lemma zh5 (x0 x1 x2:F) (θ:P2) (u v:V4):zg2 x0 x1 x2 θ u v=zhv x1 x2 (Z θ u) (Z θ v) ∪ zhv x0 x2 (Z θ u) (Z θ (u-v)) ∪
       zhv x0 x1 (Z θ v) (Z θ (u-v)):=by
 ext ℓ
 simp only [zg2,zhv,mem_union,mem_filter,mem_univ,true_and]
 tauto
lemma zh6 (x:F) (C:Finset (P2)):#(zhw x C)=#C*(qN-1) ^ 2:=by
 have hcard:#(univ \ {(0:F)})=qN-1:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,card_singleton]
 calc #(zhw x C)=#(C ×ˢ ((univ \ {(0:F)}) ×ˢ (univ \ {(0:F)}))):=by
       apply card_nbij' (fun ℓ => (pt ℓ x,ℓ.1.2,ℓ.2.2))
         (fun Pb => ((Pb.1.1-Pb.2.1*x,Pb.2.1),(Pb.1.2-Pb.2.2*x,Pb.2.2)))
       · intro ℓ hℓ
         simp only [mem_coe,zhw,mem_filter,mem_univ,true_and] at hℓ
         obtain ⟨hb1,hb2,hC⟩:=hℓ
         simp only [mem_coe,mem_product,mem_sdiff,mem_univ,mem_singleton,true_and]
         exact ⟨hC,hb1,hb2⟩
       · intro Pb hPb
         simp only [mem_coe,mem_product,mem_sdiff,mem_univ,mem_singleton,true_and] at hPb
         obtain ⟨hC,hb1,hb2⟩:=hPb
         simp only [mem_coe,zhw,mem_filter,mem_univ,true_and]
         refine ⟨hb1,hb2,?_⟩
         have hpt:pt ((Pb.1.1-Pb.2.1*x,Pb.2.1),(Pb.1.2-Pb.2.2*x,Pb.2.2)) x=Pb.1:=Prod.ext (by simp only [pt];ring) (by simp only [pt];ring)
         rw [hpt];exact hC
       · intro ℓ _
         obtain ⟨⟨a1,b1⟩,⟨a2,b2⟩⟩:=ℓ
         apply Prod.ext <;> apply Prod.ext <;> simp only [pt] <;> ring
       · intro Pb _
         obtain ⟨P,b1,b2⟩:=Pb
         apply Prod.ext
         · exact Prod.ext (by simp only [pt];ring) (by simp only [pt];ring)
         · rfl
   _=#C*((qN-1)*(qN-1)):=by
       rw [card_product,card_product,hcard]
   _=#C*(qN-1) ^ 2:=by ring
lemma zh7 (q:ℕ):((q:ℤ)-2) ^ 2*(4*(q:ℤ) ^ 2-10*(q:ℤ)+5)-((q:ℤ)-1)*((q:ℤ)-2)*(3*(q:ℤ) ^ 2-8*(q:ℤ)+4)=((q:ℤ)-2) ^ 2*((q:ℤ) ^ 2-5*(q:ℤ)+3):=by ring
lemma zh8 {q:ℕ} (hq:5≤q):Mq q=((q:ℤ)-1)*((q:ℤ)-2)*(3*(q:ℤ) ^ 2-8*(q:ℤ)+4):=by
 have hq':(5:ℤ)≤(q:ℤ):=by exact_mod_cast hq
 unfold Mq
 apply min_eq_right
 have h1:(0:ℤ)≤((q:ℤ)-2) ^ 2*((q:ℤ) ^ 2-5*(q:ℤ)+3):=by
   apply mul_nonneg (sq_nonneg _)
   nlinarith [mul_nonneg (show (0:ℤ)≤(q:ℤ) by linarith)
     (show (0:ℤ)≤(q:ℤ)-5 by linarith)]
 have h2:=zh7 q
 linarith
lemma zh9 {q:ℕ} (hq:4≤q):4≤2*(q:ℤ) ^ 4-10*(q:ℤ) ^ 3+4*(q:ℤ) ^ 2+22*(q:ℤ)-20:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hq
 have hId:(2*((4+n:ℕ):ℤ) ^ 4-10*((4+n:ℕ):ℤ) ^ 3+4*((4+n:ℕ):ℤ) ^ 2+22*((4+n:ℕ):ℤ)-20)-4=2*(n:ℤ) ^ 4+22*(n:ℤ) ^ 3+76*(n:ℤ) ^ 2+86*(n:ℤ):=by
   push_cast;ring
 have hpos:(0:ℤ)≤2*(n:ℤ) ^ 4+22*(n:ℤ) ^ 3+76*(n:ℤ) ^ 2+86*(n:ℤ):=by
   positivity
 linarith
lemma zia {q:ℕ} (hq:4≤q):4≤2*(((q:ℤ)-1) ^ 2*(2*(q:ℤ) ^ 2-7*(q:ℤ)+5)+(2*(q:ℤ)-2)*((q:ℤ) ^ 2-3*(q:ℤ)+1))+(q:ℤ) ^ 2*((q:ℤ) ^ 2-4*(q:ℤ)+3)+(10*(q:ℤ)-4*(q:ℤ) ^ 2)-Gq q:=by
 have hId:2*(((q:ℤ)-1) ^ 2*(2*(q:ℤ) ^ 2-7*(q:ℤ)+5)+(2*(q:ℤ)-2)*((q:ℤ) ^ 2-3*(q:ℤ)+1))+(q:ℤ) ^ 2*((q:ℤ) ^ 2-4*(q:ℤ)+3)+(10*(q:ℤ)-4*(q:ℤ) ^ 2)-Gq q=2*(q:ℤ) ^ 4-10*(q:ℤ) ^ 3+4*(q:ℤ) ^ 2+22*(q:ℤ)-20:=by
   unfold Gq;ring
 rw [hId];exact zh9 hq
lemma zib {q:ℕ} (hq:5≤q):488≤4*(q:ℤ) ^ 4-23*(q:ℤ) ^ 3+37*(q:ℤ) ^ 2-10*(q:ℤ)-12:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hq
 have hId:(4*((5+n:ℕ):ℤ) ^ 4-23*((5+n:ℕ):ℤ) ^ 3+37*((5+n:ℕ):ℤ) ^ 2-10*((5+n:ℕ):ℤ)-12)-488=4*(n:ℤ) ^ 4+57*(n:ℤ) ^ 3+292*(n:ℤ) ^ 2+635*(n:ℤ):=by
   push_cast;ring
 have hpos:(0:ℤ)≤4*(n:ℤ) ^ 4+57*(n:ℤ) ^ 3+292*(n:ℤ) ^ 2+635*(n:ℤ):=by
   positivity
 linarith
lemma zic {q:ℕ} (hq:4≤q):88≤2*(((q:ℤ)-1) ^ 2*(2*(q:ℤ) ^ 2-7*(q:ℤ)+5)+(2*(q:ℤ)-2)*((q:ℤ) ^ 2-3*(q:ℤ)+1))+Mq q+(6*(q:ℤ)-2*(q:ℤ) ^ 2)-Gq q:=by
 rcases eq_or_lt_of_le hq with rfl | hq5
 · norm_num [Mq,Gq]
 · have hId:2*(((q:ℤ)-1) ^ 2*(2*(q:ℤ) ^ 2-7*(q:ℤ)+5)+(2*(q:ℤ)-2)*((q:ℤ) ^ 2-3*(q:ℤ)+1))+((q:ℤ)-1)*((q:ℤ)-2)*(3*(q:ℤ) ^ 2-8*(q:ℤ)+4)+(6*(q:ℤ)-2*(q:ℤ) ^ 2)-Gq q=4*(q:ℤ) ^ 4-23*(q:ℤ) ^ 3+37*(q:ℤ) ^ 2-10*(q:ℤ)-12:=by
     unfold Gq;ring
   rw [zh8 hq5,hId]
   have:=zib hq5
   linarith
lemma zid {q:ℕ} (hq:5≤q):628≤6*(q:ℤ) ^ 4-39*(q:ℤ) ^ 3+81*(q:ℤ) ^ 2-54*(q:ℤ)-2:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hq
 have hId:(6*((5+n:ℕ):ℤ) ^ 4-39*((5+n:ℕ):ℤ) ^ 3+81*((5+n:ℕ):ℤ) ^ 2-54*((5+n:ℕ):ℤ)-2)-628=6*(n:ℤ) ^ 4+81*(n:ℤ) ^ 3+396*(n:ℤ) ^ 2+831*(n:ℤ):=by
   push_cast;ring
 have hpos:(0:ℤ)≤6*(n:ℤ) ^ 4+81*(n:ℤ) ^ 3+396*(n:ℤ) ^ 2+831*(n:ℤ):=by
   positivity
 linarith
lemma zie {q:ℕ} (hq:4≤q):106≤3*Mq q-Gq q:=by
 rcases eq_or_lt_of_le hq with rfl | hq5
 · norm_num [Mq,Gq]
 · have hId:3*(((q:ℤ)-1)*((q:ℤ)-2)*(3*(q:ℤ) ^ 2-8*(q:ℤ)+4))-Gq q=6*(q:ℤ) ^ 4-39*(q:ℤ) ^ 3+81*(q:ℤ) ^ 2-54*(q:ℤ)-2:=by
     unfold Gq;ring
   rw [zh8 hq5,hId]
   have:=zid hq5
   linarith
lemma zif {q S T:ℤ} (hq:4≤q) (hT1:T≤2*S)
   (hT2:T≤4*q):10*q-4*q ^ 2≤3*S-(q-1)*T:=by
 by_cases h:S≤2*q
 · have hT':(q-1)*T≤(q-1)*(2*S):=mul_le_mul_of_nonneg_left hT1 (by linarith)
   have hprod:(0:ℤ)≤(2*q-5)*(2*q-S):=mul_nonneg (by linarith) (by linarith)
   nlinarith [hprod,hT']
 · have hT':(q-1)*T≤(q-1)*(4*q):=mul_le_mul_of_nonneg_left hT2 (by linarith)
   nlinarith [hT',h]
lemma zig {q S T:ℤ} (hq:4≤q) (hT1:T≤S)
   (hT2:T≤2*q):6*q-2*q ^ 2≤2*S-(q-1)*T:=by
 by_cases h:S≤2*q
 · have hT':(q-1)*T≤(q-1)*S:=mul_le_mul_of_nonneg_left hT1 (by linarith)
   have hprod:(0:ℤ)≤(q-3)*(2*q-S):=mul_nonneg (by linarith) (by linarith)
   nlinarith [hprod,hT']
 · have hT':(q-1)*T≤(q-1)*(2*q):=mul_le_mul_of_nonneg_left hT2 (by linarith)
   nlinarith [hT',h]
lemma zih {q:ℕ} (hq:4≤q):Gq q+22≤(q:ℤ) ^ 4*((q:ℤ)-1) ^ 2:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hq
 have hId:((4+n:ℕ):ℤ) ^ 4*(((4+n:ℕ):ℤ)-1) ^ 2-(Gq (4+n)+22)=(n:ℤ) ^ 6+22*(n:ℤ) ^ 5+198*(n:ℤ) ^ 4+940*(n:ℤ) ^ 3+2491*(n:ℤ) ^ 2+3510*(n:ℤ)+2040:=by
   unfold Gq;push_cast;ring
 have hpos:(0:ℤ)≤(n:ℤ) ^ 6+22*(n:ℤ) ^ 5+198*(n:ℤ) ^ 4+940*(n:ℤ) ^ 3+2491*(n:ℤ) ^ 2+3510*(n:ℤ)+2040:=by positivity
 linarith
lemma zii {q:ℕ} (hq:4≤q):Gq q+22≤3*((q:ℤ) ^ 2-(q:ℤ))*((q:ℤ)-1)*((q:ℤ)-2)+(q:ℤ) ^ 2*((q:ℤ)-1):=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hq
 have hId:(3*(((4+n:ℕ):ℤ) ^ 2-((4+n:ℕ):ℤ))*(((4+n:ℕ):ℤ)-1)*(((4+n:ℕ):ℤ)-2)+((4+n:ℕ):ℤ) ^ 2*(((4+n:ℕ):ℤ)-1))-(Gq (4+n)+22)=(n:ℤ) ^ 3+5*(n:ℤ) ^ 2+16*(n:ℤ):=by
   unfold Gq;push_cast;ring
 have hpos:(0:ℤ)≤(n:ℤ) ^ 3+5*(n:ℤ) ^ 2+16*(n:ℤ):=by positivity
 linarith
lemma zij {q:ℕ} (hq:4≤q):Gq q+22≤6*((q:ℤ)-1) ^ 4:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hq
 have hId:6*(((4+n:ℕ):ℤ)-1) ^ 4-(Gq (4+n)+22)=3*(n:ℤ) ^ 4+36*(n:ℤ) ^ 3+159*(n:ℤ) ^ 2+318*(n:ℤ)+222:=by
   unfold Gq;push_cast;ring
 have hpos:(0:ℤ)≤3*(n:ℤ) ^ 4+36*(n:ℤ) ^ 3+159*(n:ℤ) ^ 2+318*(n:ℤ)+222:=by positivity
 linarith
lemma zik {q:ℕ} (hq:4≤q):Gq q+22≤(q:ℤ) ^ 2*((q:ℤ)-1) ^ 3:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hq
 have hId:((4+n:ℕ):ℤ) ^ 2*(((4+n:ℕ):ℤ)-1) ^ 3-(Gq (4+n)+22)=(n:ℤ) ^ 5+14*(n:ℤ) ^ 4+79*(n:ℤ) ^ 3+222*(n:ℤ) ^ 2+318*(n:ℤ)+168:=by
   unfold Gq;push_cast;ring
 have hpos:(0:ℤ)≤(n:ℤ) ^ 5+14*(n:ℤ) ^ 4+79*(n:ℤ) ^ 3+222*(n:ℤ) ^ 2+318*(n:ℤ)+168:=by positivity
 linarith
lemma zil {q:ℕ} (hq:4≤q):Gq q+22≤(2*(q:ℤ)-1)*((q:ℤ)-1) ^ 4:=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hq
 have hId:(2*((4+n:ℕ):ℤ)-1)*(((4+n:ℕ):ℤ)-1) ^ 4-(Gq (4+n)+22)=2*(n:ℤ) ^ 5+28*(n:ℤ) ^ 4+156*(n:ℤ) ^ 3+429*(n:ℤ) ^ 2+588*(n:ℤ)+303:=by
   unfold Gq;push_cast;ring
 have hpos:(0:ℤ)≤2*(n:ℤ) ^ 5+28*(n:ℤ) ^ 4+156*(n:ℤ) ^ 3+429*(n:ℤ) ^ 2+588*(n:ℤ)+303:=by positivity
 linarith
lemma zim {x0 x1 x2:F} (h01:x0≠x1) (h02:x0≠x2)
   (h12:x1≠x2) {θ:P2} {u v:V4} {C:Finset (P2)}
   (hZu:Z θ u=C) (hZv:Z θ v=C) (hZd:Z θ (u-v)=C):#(zg2 x0 x1 x2 θ u v)+2*#(zds x0 x1 x2 C)=3*PC C C:=by
 have hAB:zhv x1 x2 C C ∩ zhv x0 x2 C C=zds x0 x1 x2 C:=by
   ext ℓ
   simp only [zhv,zds,mem_inter,mem_filter,mem_univ,true_and]
   tauto
 have hABD:(zhv x1 x2 C C ∪ zhv x0 x2 C C) ∩ zhv x0 x1 C C=zds x0 x1 x2 C:=by
   ext ℓ
   simp only [zhv,zds,mem_inter,mem_union,mem_filter,mem_univ,true_and]
   tauto
 have h1:=card_union_add_card_inter (zhv x1 x2 C C) (zhv x0 x2 C C)
 have h2:=card_union_add_card_inter (zhv x1 x2 C C ∪ zhv x0 x2 C C)
   (zhv x0 x1 C C)
 rw [hAB] at h1
 rw [hABD] at h2
 have hc1:#(zhv x1 x2 C C)=PC C C:=zh4 h12 C C
 have hc2:#(zhv x0 x2 C C)=PC C C:=zh4 h02 C C
 have hc3:#(zhv x0 x1 C C)=PC C C:=zh4 h01 C C
 rw [zh5,hZu,hZv,hZd]
 omega
lemma zin {x0 x1 x2:F} (hq:4≤qN):Gq (qN)+22≤(zg3 x0 x1 x2 0 0:ℤ):=by
 have h1:1≤qN:=by omega
 have hper:∀ θ:P2,(qN) ^ 2*(qN-1) ^ 2≤#(zg2 x0 x1 x2 θ 0 0):=by
   intro θ
   have hcard:#(zhw x2 (univ:Finset (P2)))=(qN) ^ 2*(qN-1) ^ 2:=by
     rw [zh6,card_univ,Fintype.card_prod];ring
   rw [← hcard]
   apply card_le_card
   intro ℓ hℓ
   simp only [zhw,mem_filter,mem_univ,true_and] at hℓ
   obtain ⟨hb1,hb2,-⟩:=hℓ
   simp only [zg2,mem_filter,mem_univ,true_and]
   refine ⟨hb1,hb2,Or.inl ⟨?_,?_⟩⟩ <;> rw [zh0] <;> exact mem_univ _
 have hnat:(qN) ^ 4*(qN-1) ^ 2≤zg3 x0 x1 x2 0 0:=by
   have hsum:(qN) ^ 2*((qN) ^ 2*(qN-1) ^ 2)≤zg3 x0 x1 x2 0 0:=by
     unfold zg3
     calc (qN) ^ 2*((qN) ^ 2*(qN-1) ^ 2)=∑ _θ:P2,(qN) ^ 2*(qN-1) ^ 2:=by
           rw [sum_const,card_univ,Fintype.card_prod,smul_eq_mul];ring
       _≤∑ θ,#(zg2 x0 x1 x2 θ 0 0):=sum_le_sum fun θ _ => hper θ
   have heq:(qN) ^ 4*(qN-1) ^ 2=(qN) ^ 2*((qN) ^ 2*(qN-1) ^ 2):=by ring
   rw [heq];exact hsum
 refine le_trans (zih hq) ?_
 have hcast:(((qN) ^ 4*(qN-1) ^ 2:ℕ):ℤ)=qZ ^ 4*(qZ-1) ^ 2:=by
   push_cast [Nat.cast_sub h1];ring
 rw [← hcast]
 exact_mod_cast hnat
lemma zio {x0 x1 x2:F} {α β:F} {e u v:V4}
   (hq:4≤qN) (hu:u=α•e) (hv:v=β•e)
   (hpattern:(α=0∧β≠0)∨(β=0∧α≠0)∨(α=β∧α≠0))
   (hZSum:(qN) ^ 2*(qN-1)≤∑ θ,#(Z θ e)∨(qN-1) ^ 2*(2*qN-1)≤∑ θ,#(Z θ e)):Gq (qN)+22≤(zg3 x0 x1 x2 u v:ℤ):=by
 have h1:1≤qN:=by omega
 have hfinish:(∀ θ:P2,#(Z θ e)*(qN-1) ^ 2≤#(zg2 x0 x1 x2 θ u v))→ Gq (qN)+22≤(zg3 x0 x1 x2 u v:ℤ):=by
   intro hper
   have hsum:(∑ θ,#(Z θ e))*(qN-1) ^ 2≤zg3 x0 x1 x2 u v:=by
     unfold zg3
     rw [sum_mul]
     exact sum_le_sum fun θ _ => hper θ
   rcases hZSum with hZ | hZ
   · have hnat:(qN) ^ 2*(qN-1) ^ 3≤zg3 x0 x1 x2 u v:=le_trans (by
         calc (qN) ^ 2*(qN-1) ^ 3=((qN) ^ 2*(qN-1))*(qN-1) ^ 2:=by ring
           _≤(∑ θ,#(Z θ e))*(qN-1) ^ 2:=Nat.mul_le_mul hZ le_rfl) hsum
     refine le_trans (zik hq) ?_
     have hcast:(((qN) ^ 2*(qN-1) ^ 3:ℕ):ℤ)=qZ ^ 2*(qZ-1) ^ 3:=by
       push_cast [Nat.cast_sub h1];ring
     rw [← hcast]
     exact_mod_cast hnat
   · have hnat:(2*qN-1)*(qN-1) ^ 4≤zg3 x0 x1 x2 u v:=le_trans (by
         calc (2*qN-1)*(qN-1) ^ 4=((qN-1) ^ 2*(2*qN-1))*(qN-1) ^ 2:=by ring
           _≤(∑ θ,#(Z θ e))*(qN-1) ^ 2:=Nat.mul_le_mul hZ le_rfl) hsum
     refine le_trans (zil hq) ?_
     have h21:1≤2*qN:=by omega
     have hcast:(((2*qN-1)*(qN-1) ^ 4:ℕ):ℤ)=(2*qZ-1)*(qZ-1) ^ 4:=by
       push_cast [Nat.cast_sub h1,Nat.cast_sub h21];ring
     rw [← hcast]
     exact_mod_cast hnat
 apply hfinish
 rcases hpattern with ⟨hα,hβ⟩ | ⟨hβ,hα⟩ | ⟨hαβ,hα⟩
 · intro θ
   rw [← zh6 x2 (Z θ e)]
   apply card_le_card
   intro ℓ hℓ
   simp only [zhw,mem_filter,mem_univ,true_and] at hℓ
   obtain ⟨hb1,hb2,hP⟩:=hℓ
   simp only [zg2,mem_filter,mem_univ,true_and]
   refine ⟨hb1,hb2,Or.inl ⟨?_,?_⟩⟩
   · have hu0:u=0:=by rw [hu,hα,zero_smul]
     rw [hu0,zh0];exact mem_univ _
   · have hZv:Z θ v=Z θ e:=by rw [hv];exact zhz hβ e
     rw [hZv];exact hP
 · intro θ
   rw [← zh6 x1 (Z θ e)]
   apply card_le_card
   intro ℓ hℓ
   simp only [zhw,mem_filter,mem_univ,true_and] at hℓ
   obtain ⟨hb1,hb2,hP⟩:=hℓ
   simp only [zg2,mem_filter,mem_univ,true_and]
   refine ⟨hb1,hb2,Or.inl ⟨?_,?_⟩⟩
   · have hZu:Z θ u=Z θ e:=by rw [hu];exact zhz hα e
     rw [hZu];exact hP
   · have hv0:v=0:=by rw [hv,hβ,zero_smul]
     rw [hv0,zh0];exact mem_univ _
 · intro θ
   rw [← zh6 x0 (Z θ e)]
   apply card_le_card
   intro ℓ hℓ
   simp only [zhw,mem_filter,mem_univ,true_and] at hℓ
   obtain ⟨hb1,hb2,hP⟩:=hℓ
   simp only [zg2,mem_filter,mem_univ,true_and]
   refine ⟨hb1,hb2,Or.inr (Or.inl ⟨?_,?_⟩)⟩
   · have hZu:Z θ u=Z θ e:=by rw [hu];exact zhz hα e
     rw [hZu];exact hP
   · have huv:u-v=0:=by rw [hu,hv,hαβ,sub_self]
     rw [huv,zh0];exact mem_univ _
lemma zip {x0 x1 x2:F} (h01:x0≠x1) (h02:x0≠x2)
   (h12:x1≠x2) {α β:F} {e u v:V4}
   (hq:4≤qN) (hu:u=α•e) (hv:v=β•e)
   (hα:α≠0) (hβ:β≠0) (hαβ:α≠β)
   (hPC_H:∀ θ:P2,rr θ e≠0→ PC (Z θ e) (Z θ e)=(qN-1)*(qN-2))
   (hPC_D:∀ θ:P2,rr θ e=0→ PC (Z θ e) (Z θ e)=qN*(qN-1))
   (hTriple_H:∀ θ:P2,rr θ e≠0→ #(zds x0 x1 x2 (Z θ e))=0)
   (hTriple_D:∀ θ:P2,rr θ e=0→ #(zds x0 x1 x2 (Z θ e))=qN*(qN-1))
   (hDiag:(e 3=0→ #(flt fun θ:P2 => rr θ e=0)=qN)∧(e 3≠0→ #(flt fun θ:P2 => rr θ e=0)=qN-1)):Gq (qN)+22≤(zg3 x0 x1 x2 u v:ℤ):=by
 have h1:1≤qN:=by omega
 have h2:2≤qN:=by omega
 have hgoodθ:∀ θ:P2,#(zg2 x0 x1 x2 θ u v)=if rr θ e=0 then qN*(qN-1)
     else 3*((qN-1)*(qN-2)):=by
   intro θ
   have hZu:Z θ u=Z θ e:=by rw [hu];exact zhz hα e
   have hZv:Z θ v=Z θ e:=by rw [hv];exact zhz hβ e
   have hZd:Z θ (u-v)=Z θ e:=by
     have huv:u-v=(α-β)•e:=by rw [hu,hv,sub_smul]
     rw [huv];exact zhz (sub_ne_zero.mpr hαβ) e
   have hcard:=zim h01 h02 h12 hZu hZv hZd
   by_cases h:rr θ e=0
   · rw [hPC_D θ h,hTriple_D θ h] at hcard
     rw [ite_eq_left h];omega
   · rw [hPC_H θ h,hTriple_H θ h] at hcard
     rw [ite_eq_right h];omega
 set D:=#(univ.filter fun θ:P2 => rr θ e=0) with hDdef
 have hDle:D≤qN:=by
   by_cases he3:e 3=0
   · rw [hDiag.1 he3]
   · rw [hDiag.2 he3];exact Nat.sub_le _ _
 have hcardnot:#(univ.filter fun θ:P2 => ¬rr θ e=0)=(qN) ^ 2-D:=by
   have h:=card_filter_add_card_filter_not (s:=(univ:Finset (P2))) (fun θ:P2 => rr θ e=0)
   rw [card_univ,Fintype.card_prod] at h
   have hsq:(qN) ^ 2=qN*qN:=pow_two _
   omega
 have hsum_eq:zg3 x0 x1 x2 u v=D*(qN*(qN-1))+((qN) ^ 2-D)*(3*((qN-1)*(qN-2))):=by
   unfold zg3
   rw [← sum_filter_add_sum_filter_not univ (fun θ:P2 => rr θ e=0)
     (fun θ => #(zg2 x0 x1 x2 θ u v))]
   congr 1
   · have hsum:∑ θ∈flt (fun θ:P2 => rr θ e=0),#(zg2 x0 x1 x2 θ u v)=∑ _θ∈flt (fun θ:P2 => rr θ e=0),qN*(qN-1):=sum_congr rfl fun θ hθ => by
         simp only [mem_filter,mem_univ,true_and] at hθ
         rw [hgoodθ θ,ite_eq_left hθ]
     rw [hsum,sum_const,smul_eq_mul,← hDdef]
   · have hsum:∑ θ∈univ.filter (fun θ:P2 => ¬rr θ e=0),#(zg2 x0 x1 x2 θ u v)=∑ _θ∈univ.filter (fun θ:P2 => ¬rr θ e=0),3*((qN-1)*(qN-2)):=sum_congr rfl fun θ hθ => by
         simp only [mem_filter,mem_univ,true_and] at hθ
         rw [hgoodθ θ,ite_eq_right hθ]
     rw [hsum,sum_const,hcardnot,smul_eq_mul]
 have hDq2:D≤(qN) ^ 2:=le_trans hDle (Nat.le_self_pow two_ne_zero _)
 have hcast:(zg3 x0 x1 x2 u v:ℤ)=(D:ℤ)*(qZ*(qZ-1))+(qZ ^ 2-(D:ℤ))*(3*((qZ-1)*(qZ-2))):=by
   rw [hsum_eq]
   push_cast [Nat.cast_sub hDq2,Nat.cast_sub h1,Nat.cast_sub h2]
   ring
 rw [hcast]
 refine le_trans (zii hq) ?_
 have hq':(4:ℤ)≤qZ:=by exact_mod_cast hq
 have hDle':(D:ℤ)≤qZ:=by exact_mod_cast hDle
 have hdiff:(D:ℤ)*(qZ*(qZ-1))+(qZ ^ 2-(D:ℤ))*(3*((qZ-1)*(qZ-2)))-(3*(qZ ^ 2-qZ)*(qZ-1)*(qZ-2)+qZ ^ 2*(qZ-1))=(qZ-(D:ℤ))*(2*(qZ-1)*(qZ-3)):=by ring
 have hpos:(0:ℤ)≤(qZ-(D:ℤ))*(2*(qZ-1)*(qZ-3)):=mul_nonneg (by linarith) (by nlinarith [hq'])
 linarith [hdiff,hpos]
lemma ziq {x0 x1 x2:F} (h01:x0≠x1) (h02:x0≠x2)
   (h12:x1≠x2) {α β:F} {e u v:V4}
   (hq:4≤qN) (hu:u=α•e) (hv:v=β•e)
   (hα:α≠0) (hβ:β≠0) (hαβ:α≠β)
   (hPC_X:∀ θ:P2,rr θ e≠0→ PC (Z θ e) (Z θ e)=2*(qN-1) ^ 2)
   (hPC_VHzE:∀ θ:P2,rr θ e=0→ PC (Z θ e) (Z θ e)=0)
   (hTriple_X:∀ θ:P2,rr θ e≠0→ #(zds x0 x1 x2 (Z θ e))=0)
   (hXCount:(qN-1) ^ 2≤#(flt fun θ:P2 => rr θ e≠0)):Gq (qN)+22≤(zg3 x0 x1 x2 u v:ℤ):=by
 have h1:1≤qN:=by omega
 have hgoodθ:∀ θ:P2,#(zg2 x0 x1 x2 θ u v)=if rr θ e≠0 then 6*(qN-1) ^ 2 else 0:=by
   intro θ
   have hZu:Z θ u=Z θ e:=by rw [hu];exact zhz hα e
   have hZv:Z θ v=Z θ e:=by rw [hv];exact zhz hβ e
   have hZd:Z θ (u-v)=Z θ e:=by
     have huv:u-v=(α-β)•e:=by rw [hu,hv,sub_smul]
     rw [huv];exact zhz (sub_ne_zero.mpr hαβ) e
   have hcard:=zim h01 h02 h12 hZu hZv hZd
   by_cases h:rr θ e≠0
   · rw [hPC_X θ h,hTriple_X θ h] at hcard
     rw [ite_eq_left h];omega
   · have h0:rr θ e=0:=not_not.mp h
     rw [hPC_VHzE θ h0] at hcard
     rw [ite_eq_right h];omega
 have hsum_ge:#(flt fun θ:P2 => rr θ e≠0)*(6*(qN-1) ^ 2)≤zg3 x0 x1 x2 u v:=by
   calc #(flt fun θ:P2 => rr θ e≠0)*(6*(qN-1) ^ 2)=∑ _θ∈flt (fun θ:P2 => rr θ e≠0),6*(qN-1) ^ 2:=by
         rw [sum_const,smul_eq_mul]
     _=∑ θ∈flt (fun θ:P2 => rr θ e≠0),#(zg2 x0 x1 x2 θ u v):=sum_congr rfl fun θ hθ => by
           simp only [mem_filter,mem_univ,true_and] at hθ
           rw [hgoodθ θ,ite_eq_left hθ]
     _≤∑ θ,#(zg2 x0 x1 x2 θ u v):=sum_le_sum_of_subset_of_nonneg (subset_univ _)
           fun θ _ _ => Nat.zero_le _
     _=zg3 x0 x1 x2 u v:=rfl
 have hnat:6*(qN-1) ^ 4≤zg3 x0 x1 x2 u v:=le_trans (by
     calc 6*(qN-1) ^ 4=(qN-1) ^ 2*(6*(qN-1) ^ 2):=by ring
       _≤#(flt fun θ:P2 => rr θ e≠0)*(6*(qN-1) ^ 2):=Nat.mul_le_mul hXCount le_rfl) hsum_ge
 refine le_trans (zij hq) ?_
 have hcast:((6*(qN-1) ^ 4:ℕ):ℤ)=6*(qZ-1) ^ 4:=by
   push_cast [Nat.cast_sub h1];ring
 rw [← hcast]
 exact_mod_cast hnat
lemma zir {x0 x1 x2:F} (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   {α β:F} {e u v:V4} (hq:4≤qN)
   (hu:u=α•e) (hv:v=β•e) (he:e≠0)
   (hPC_H:∀ (θ:P2) (e:V4),det e≠0→ rr θ e≠0→ PC (Z θ e) (Z θ e)=(qN-1)*(qN-2))
   (hPC_D:∀ (θ:P2) (e:V4),det e≠0→ rr θ e=0→ PC (Z θ e) (Z θ e)=qN*(qN-1))
   (hPC_X:∀ (θ:P2) (e:V4),det e=0→ e≠0→ rr θ e≠0→ PC (Z θ e) (Z θ e)=2*(qN-1) ^ 2)
   (hPC_VHzE:∀ (θ:P2) (e:V4),det e=0→ e≠0→ rr θ e=0→ PC (Z θ e) (Z θ e)=0)
   (hTriple_H:∀ (θ:P2) (e:V4),det e≠0→ rr θ e≠0→ #(zds x0 x1 x2 (Z θ e))=0)
   (hTriple_D:∀ (θ:P2) (e:V4),det e≠0→ rr θ e=0→ #(zds x0 x1 x2 (Z θ e))=qN*(qN-1))
   (hTriple_X:∀ (θ:P2) (e:V4),det e=0→ e≠0→ rr θ e≠0→ #(zds x0 x1 x2 (Z θ e))=0)
   (hDiag:∀ e:V4,det e≠0→ (e 3=0→ #(flt fun θ:P2 => rr θ e=0)=qN)∧(e 3≠0→ #(flt fun θ:P2 => rr θ e=0)=qN-1))
   (hXCount:∀ e:V4,det e=0→ e≠0→ (qN-1) ^ 2≤#(flt fun θ:P2 => rr θ e≠0))
   (hZSum_rank2:∀ e:V4,det e≠0→ (qN) ^ 2*(qN-1)≤∑ θ,#(Z θ e))
   (hZSum_rank1:∀ e:V4,det e=0→ e≠0→ (qN-1) ^ 2*(2*qN-1)≤∑ θ,#(Z θ e)):Gq (qN)+22≤(zg3 x0 x1 x2 u v:ℤ):=by
 have hZSum:(qN) ^ 2*(qN-1)≤∑ θ,#(Z θ e)∨(qN-1) ^ 2*(2*qN-1)≤∑ θ,#(Z θ e):=by
   by_cases hdet:det e=0
   · exact Or.inr (hZSum_rank1 e hdet he)
   · exact Or.inl (hZSum_rank2 e hdet)
 by_cases hα:α=0
 · by_cases hβ:β=0
   · have hu0:u=0:=by rw [hu,hα,zero_smul]
     have hv0:v=0:=by rw [hv,hβ,zero_smul]
     rw [hu0,hv0]
     exact zin hq
   · exact zio hq hu hv (Or.inl ⟨hα,hβ⟩) hZSum
 · by_cases hβ:β=0
   · exact zio hq hu hv (Or.inr (Or.inl ⟨hβ,hα⟩)) hZSum
   · by_cases hαβ:α=β
     · exact zio hq hu hv (Or.inr (Or.inr ⟨hαβ,hα⟩)) hZSum
     · by_cases hdet:det e=0
       · exact ziq h01 h02 h12 hq hu hv hα hβ hαβ
           (fun θ h => hPC_X θ e hdet he h) (fun θ h => hPC_VHzE θ e hdet he h)
           (fun θ h => hTriple_X θ e hdet he h) (hXCount e hdet he)
       · exact zip h01 h02 h12 hq hu hv hα hβ hαβ
           (fun θ h => hPC_H θ e hdet h) (fun θ h => hPC_D θ e hdet h)
           (fun θ h => hTriple_H θ e hdet h) (fun θ h => hTriple_D θ e hdet h)
           (hDiag e hdet)
lemma zis {e e':V4} {A A' B B':Finset F}
   (hq:4≤qN)
   (hA:#A≤1) (hA':#A'≤1) (hB:#B≤1) (hB':#B'≤1)
   (hnot:¬(A=A'∧B=B'))
   (hPC_XX:∀ θ:P2,θ.1∉A ∪ A'→ θ.2∉B ∪ B'→ 4*qZ ^ 2-10*qZ+5-(qZ-1) ^ 2*((if A=A' then (1:ℤ) else 0)+(if B=B' then (1:ℤ) else 0))≤(PC (Z θ e) (Z θ e'):ℤ)):Mq (qN)≤((∑ θ,PC (Z θ e) (Z θ e'):ℕ):ℤ):=by
 have h1:1≤qN:=by omega
 have h2:2≤qN:=by omega
 have hq':(4:ℤ)≤qZ:=by exact_mod_cast hq
 set S:=flt (fun θ:P2 => θ.1∉A ∪ A'∧θ.2∉B ∪ B') with hSdef
 have hSeq:S=(univ \ (A ∪ A')) ×ˢ (univ \ (B ∪ B')):=by
   ext θ
   simp only [hSdef,mem_filter,mem_univ,true_and,mem_product,mem_sdiff,mem_univ,true_and]
 have hScard:#S=(qN-#(A ∪ A'))*(qN-#(B ∪ B')):=by
   rw [hSeq,card_product,card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),card_univ]
 have ha2:#(A ∪ A')≤2:=le_trans (card_union_le A A') (by omega)
 have hb2:#(B ∪ B')≤2:=le_trans (card_union_le B B') (by omega)
 have hsumge:(#S:ℤ)*(4*qZ ^ 2-10*qZ+5-(qZ-1) ^ 2*((if A=A' then (1:ℤ) else 0)+(if B=B' then (1:ℤ) else 0)))≤((∑ θ,PC (Z θ e) (Z θ e'):ℕ):ℤ):=by
   rw [Nat.cast_sum]
   calc (#S:ℤ)*(4*qZ ^ 2-10*qZ+5-(qZ-1) ^ 2*((if A=A' then (1:ℤ) else 0)+(if B=B' then (1:ℤ) else 0)))=∑ _θ∈S,(4*qZ ^ 2-10*qZ+5-(qZ-1) ^ 2*((if A=A' then (1:ℤ) else 0)+(if B=B' then (1:ℤ) else 0))):=by
         rw [sum_const,nsmul_eq_mul]
     _≤∑ θ∈S,(PC (Z θ e) (Z θ e'):ℤ):=sum_le_sum fun θ hθ => by
           simp only [hSdef,mem_filter,mem_univ,true_and] at hθ
           exact hPC_XX θ hθ.1 hθ.2
     _≤∑ θ,(PC (Z θ e) (Z θ e'):ℤ):=sum_le_sum_of_subset_of_nonneg (subset_univ S)
           fun θ _ _ => Int.natCast_nonneg _
 have key:∀ (m P:ℤ),Mq (qN)≤m*P→ m≤(#S:ℤ)→ 0≤P→ 4*qZ ^ 2-10*qZ+5-(qZ-1) ^ 2*((if A=A' then (1:ℤ) else 0)+(if B=B' then (1:ℤ) else 0))=P→ Mq (qN)≤((∑ θ,PC (Z θ e) (Z θ e'):ℕ):ℤ):=by
   intro m P hMq hm hP hPeq
   refine le_trans (le_trans hMq (mul_le_mul hm le_rfl hP (Int.natCast_nonneg _))) ?_
   rw [← hPeq]
   exact hsumge
 by_cases hEqA:A=A'
 · by_cases hEqB:B=B'
   · exact absurd ⟨hEqA,hEqB⟩ hnot
   ·
     have ha1:#(A ∪ A')≤1:=by
       have:A ∪ A'=A:=by rw [← hEqA,union_idempotent]
       rw [this];exact hA
     have hSge:(qN-1)*(qN-2)≤#S:=by
       rw [hScard]
       exact Nat.mul_le_mul (Nat.sub_le_sub_left ha1 _) (Nat.sub_le_sub_left hb2 _)
     have hScast:(qZ-1)*(qZ-2)≤(#S:ℤ):=by
       have h:((((qN-1)*(qN-2):ℕ)):ℤ)≤(#S:ℤ):=by
         exact_mod_cast hSge
       push_cast [Nat.cast_sub h1,Nat.cast_sub h2] at h
       exact h
     refine key ((qZ-1)*(qZ-2))
       (3*qZ ^ 2-8*qZ+4) ?_ hScast ?_ ?_
     · have hMq:Mq (qN)≤(qZ-1)*(qZ-2)*(3*qZ ^ 2-8*qZ+4):=min_le_right _ _
       convert hMq using 1
     · nlinarith [hq',sq_nonneg (qZ-2)]
     · rw [ite_eq_left hEqA,ite_eq_right hEqB];ring
 · by_cases hEqB:B=B'
   ·
     have hb1:#(B ∪ B')≤1:=by
       have:B ∪ B'=B:=by rw [← hEqB,union_idempotent]
       rw [this];exact hB
     have hSge:(qN-2)*(qN-1)≤#S:=by
       rw [hScard]
       exact Nat.mul_le_mul (Nat.sub_le_sub_left ha2 _) (Nat.sub_le_sub_left hb1 _)
     have hScast:(qZ-1)*(qZ-2)≤(#S:ℤ):=by
       have h:((((qN-2)*(qN-1):ℕ)):ℤ)≤(#S:ℤ):=by
         exact_mod_cast hSge
       push_cast [Nat.cast_sub h1,Nat.cast_sub h2] at h
       have heq:(qZ-1)*(qZ-2)=(qZ-2)*(qZ-1):=by ring
       rw [heq];exact h
     refine key ((qZ-1)*(qZ-2))
       (3*qZ ^ 2-8*qZ+4) ?_ hScast ?_ ?_
     · have hMq:Mq (qN)≤(qZ-1)*(qZ-2)*(3*qZ ^ 2-8*qZ+4):=min_le_right _ _
       convert hMq using 1
     · nlinarith [hq',sq_nonneg (qZ-2)]
     · rw [ite_eq_right hEqA,ite_eq_left hEqB];ring
   ·
     have hSge:(qN-2)*(qN-2)≤#S:=by
       rw [hScard]
       exact Nat.mul_le_mul (Nat.sub_le_sub_left ha2 _) (Nat.sub_le_sub_left hb2 _)
     have hScast:(qZ-2) ^ 2≤(#S:ℤ):=by
       have h:((((qN-2)*(qN-2):ℕ)):ℤ)≤(#S:ℤ):=by
         exact_mod_cast hSge
       push_cast [Nat.cast_sub h2] at h
       have heq:(qZ-2) ^ 2=(qZ-2)*(qZ-2):=by ring
       rw [heq];exact h
     refine key ((qZ-2) ^ 2)
       (4*qZ ^ 2-10*qZ+5) ?_ hScast ?_ ?_
     · exact min_le_left _ _
     · nlinarith [hq',sq_nonneg (qZ-2)]
     · rw [ite_eq_right hEqA,ite_eq_right hEqB];ring
lemma zit {x0 x1 x2:F} {u v:V4} {singles S T:ℤ}
   (hq:4≤qN)
   (hSingles:2*((qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1))+qZ ^ 2*(qZ ^ 2-4*qZ+3)+3*S≤singles)
   (hGood:(zg3 x0 x1 x2 u v:ℤ)=singles-(qZ-1)*T)
   (hT1:T≤2*S) (hT2:T≤4*qZ):Gq (qN)+4≤(zg3 x0 x1 x2 u v:ℤ):=by
 have hq':(4:ℤ)≤qZ:=by exact_mod_cast hq
 have hcorr:=zif hq' hT1 hT2
 have hmarg:=zia hq
 linarith
lemma ziu {x0 x1 x2:F} {u v:V4} {singles S T:ℤ}
   (hq:4≤qN)
   (hSingles:2*((qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1))+Mq (qN)+2*S≤singles)
   (hGood:(zg3 x0 x1 x2 u v:ℤ)=singles-(qZ-1)*T)
   (hT1:T≤S) (hT2:T≤2*qZ):Gq (qN)+88≤(zg3 x0 x1 x2 u v:ℤ):=by
 have hq':(4:ℤ)≤qZ:=by exact_mod_cast hq
 have hcorr:=zig hq' hT1 hT2
 have hmarg:=zic hq
 linarith
lemma ziv {x0 x1 x2:F} {u v:V4} {singles:ℤ}
   (hq:4≤qN)
   (hSingles:3*Mq (qN)≤singles)
   (hGood:(zg3 x0 x1 x2 u v:ℤ)=singles):Gq (qN)+106≤(zg3 x0 x1 x2 u v:ℤ):=by
 have hmarg:=zie hq
 linarith
def ziw:(Fin 2→ F×P2) ≃ (P2)×((P2)×(P2)) where
 toFun c:=(((c 0).1,(c 1).1),(((c 0).2.1,(c 0).2.2),((c 1).2.1,(c 1).2.2)))
 invFun p:=![(p.1.1,p.2.1.1,p.2.1.2),(p.1.2,p.2.2.1,p.2.2.2)]
 left_inv c:=by funext i;fin_cases i <;> rfl
 right_inv p:=rfl
lemma zix [DecidableEq F] {ι:Type*} (domain:ι ↪ F) (c:Fin 2→ F×P2)
   (f:Fin (2 ^ 2)→ ι→ F) (i:ι):ReedSolomon.foldWords domain 2 c f i=gv (c 0).1 (c 1).1 (fun k => f k i) ((c 0).2.1+(c 0).2.2*domain i)
       ((c 1).2.1+(c 1).2.2*domain i):=by
 delta ReedSolomon.foldWords ReedSolomon.foldRoundWords
 simp only [ReedSolomon.foldRows_succ,ReedSolomon.foldRows_zero]
 simp [ReedSolomon.equalDegreeWord,Fin.evens,Fin.odds,Fin.tail,gv]
 ring
lemma ziy (c:Fin 2→ F×P2) (W:Fin (2 ^ 2)→ F[X]) (x:F):(ReedSolomon.foldPolynomials 2 c W).eval x=gv (c 0).1 (c 1).1 (fun k => (W k).eval x) ((c 0).2.1+(c 0).2.2*x)
       ((c 1).2.1+(c 1).2.2*x):=by
 delta ReedSolomon.foldPolynomials
 simp only [ReedSolomon.foldRows_succ,ReedSolomon.foldRows_zero]
 simp [ReedSolomon.foldRoundPolynomials,ReedSolomon.affineMultiplier,Fin.evens,Fin.odds,Fin.tail,gv]
 ring
lemma ziz (t1 t2:F) (A:V4) (p p':F):gv t1 t2 (-A) p p'=-gv t1 t2 A p p':=by
 unfold gv;simp only [Pi.neg_apply];ring
lemma zi0 (t1 t2:F) (E:V4) (p p':F):gv t1 t2 E p p'=E 3+(E 2+t1*E 3)*p+(E 1+t2*E 3)*p'+(E 0+t1*E 1+t2*E 2+t1*t2*E 3)*p*p':=by
 unfold gv;ring
lemma zi1 (c:Fin 2→ F×P2) (w:V4):ReedSolomon.foldPolynomials 2 c (fun k => C (w k))=C (w 3+(w 2+(c 0).1*w 3)*(c 0).2.1+(w 1+(c 1).1*w 3)*(c 1).2.1+(w 0+(c 0).1*w 1+(c 1).1*w 2+(c 0).1*(c 1).1*w 3)*(c 0).2.1*(c 1).2.1)+C ((w 2+(c 0).1*w 3)*(c 0).2.2+(w 1+(c 1).1*w 3)*(c 1).2.2+(w 0+(c 0).1*w 1+(c 1).1*w 2+(c 0).1*(c 1).1*w 3)*((c 0).2.1*(c 1).2.2+(c 1).2.1*(c 0).2.2))*X+C ((c 0).2.2*(c 1).2.2*(w 0+(c 0).1*w 1+(c 1).1*w 2+(c 0).1*(c 1).1*w 3))*X ^ 2:=by
 delta ReedSolomon.foldPolynomials
 simp only [ReedSolomon.foldRows_succ,ReedSolomon.foldRows_zero,ReedSolomon.foldRoundPolynomials,ReedSolomon.affineMultiplier,Fin.evens,Fin.odds,Fin.tail,Fin.isValue]
 ring_nf
 norm_num [Fin.isValue]
 ring
lemma zi2 (c:Fin 2→ F×P2) (w:V4):(ReedSolomon.foldPolynomials 2 c (fun k => C (w k))).degree≤2:=by
 rw [zi1]
 refine (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le ?_ ?_)) ?_)
 · exact degree_C_le.trans (by norm_num)
 · exact (degree_C_mul_X_le _).trans (by norm_num)
 · exact (degree_C_mul_X_pow_le _ _).trans (by norm_num)
lemma zi3 (c:Fin 2→ F×P2) (w:V4):(ReedSolomon.foldPolynomials 2 c (fun k => C (w k))).coeff 2=(c 0).2.2*(c 1).2.2*(w 0+(c 0).1*w 1+(c 1).1*w 2+(c 0).1*(c 1).1*w 3):=by
 rw [zi1]
 simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
 norm_num
lemma zi4 {P Q:F[X]} (hP:P.degree≤2) (hQ:Q.degree≤2)
   {x0 x1 x2:F} (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (h:∀ x∈({x0,x1,x2}:Finset F),P.eval x=Q.eval x):P=Q:=by
 have hdeg:(P-Q).degree<3:=by
   refine lt_of_le_of_lt ((degree_sub_le P Q).trans (max_le hP hQ)) (by norm_num)
 have hcard:#({x0,x1,x2}:Finset F)=3:=by
   rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton]
   · simp [h12]
   · simp [h01,h02]
 have hzero:P-Q=0:=by
   refine eq_zero_of_degree_lt_of_eval_finset_eq_zero {x0,x1,x2} ?_ fun x hx => ?_
   · rw [hcard];exact_mod_cast hdeg
   · rw [eval_sub,sub_eq_zero];exact h x hx
 exact sub_eq_zero.mp hzero
lemma zi5 {c:Fin 2→ F×P2} {x0 x1 x2:F}
   (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (hb1:(c 0).2.2≠0) (hb2:(c 1).2.2≠0) {P:F[X]} (hP:P.degree≤2):∃ w:V4,ReedSolomon.foldPolynomials 2 c (fun k => C (w k))=P:=by
 set r:F:=P.coeff 2 / ((c 0).2.2*(c 1).2.2) with hr
 set m:F:=(P.coeff 1-r*((c 0).2.1*(c 1).2.2+(c 1).2.1*(c 0).2.2)) / (c 0).2.2 with hm
 set k:F:=P.coeff 0-m*(c 0).2.1-r*(c 0).2.1*(c 1).2.1 with hk
 refine ⟨![r-(c 1).1*m+(c 0).1*(c 1).1*k,-(c 1).1*k,m-(c 0).1*k,k],?_⟩
 have hnd:P.natDegree≤2:=natDegree_le_of_degree_le (by exact_mod_cast hP)
 have hPform:P=C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X ^ 2:=by
   have h:=P.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
   rw [h];simp [sum_range_succ]
 refine zi4 (zi2 c _) hP h01 h02 h12 fun x _ => ?_
 rw [ziy,hPform]
 simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X]
 rw [zi0]
 simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.cons_val_two,Matrix.tail_cons,Matrix.cons_val_three]
 simp only [hk,hm,hr]
 field_simp
 ring
section Centre
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma zi6:Fintype.card (Fin 2→ F×P2)=qN ^ 6:=by
 simp [Fintype.card_prod];ring
lemma zi7 {A B:Type*} [Fintype A] [Fintype B] [DecidableEq B]
   (T:A→ Finset B):#(flt fun p:A×B => p.2∈T p.1)=∑ a,#(T a):=by
 rw [card_filter,Fintype.sum_prod_type]
 simp
lemma zi8 (domain:ι ↪ F) (e:Fin 3 ≃ ι) (f:Fin (2 ^ 2)→ ι→ F)
   (c:Fin 2→ F×P2) (hb:(c 0).2.2=0∨(c 1).2.2=0):ReedSolomon.IsFoldingExceptional domain 0 0 2 c f:=by
 classical
 have hx01:domain (e 0)≠domain (e 1):=domain.injective.ne (e.injective.ne (by decide))
 set h0:F:=ReedSolomon.foldWords domain 2 c f (e 0) with hh0
 set h1:F:=ReedSolomon.foldWords domain 2 c f (e 1) with hh1
 set B:F:=(h1-h0-(domain (e 1) ^ 2-domain (e 0) ^ 2)) /
   (domain (e 1)-domain (e 0)) with hB
 refine ⟨C (h0-B*domain (e 0)-domain (e 0) ^ 2)+C B*X+C 1*X ^ 2,?_,{e 0,e 1},?_,?_,?_⟩
 · refine (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le ?_ ?_)) ?_)
   · exact degree_C_le.trans (by norm_num)
   · exact (degree_C_mul_X_le _).trans (by norm_num)
   · exact (degree_C_mul_X_pow_le _ _).trans (by norm_num)
 · intro i hi
   simp only [mem_insert,mem_singleton] at hi
   rcases hi with rfl | rfl
   · simp;ring
   · simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,hB,hh0,hh1]
     field_simp
     ring
 · rw [card_pair (e.injective.ne (by decide))]
 · rintro ⟨W,hWdeg,hWP,-⟩
   have hW:W=fun k => C ((W k).coeff 0):=funext fun k => eq_C_of_degree_le_zero (hWdeg k)
   have hcoeff:(C (h0-B*domain (e 0)-domain (e 0) ^ 2)+C B*X+C 1*X ^ 2:F[X]).coeff 2=1:=by
     simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
     norm_num
   rw [← hWP,hW,zi3] at hcoeff
   rcases hb with hb | hb <;> rw [hb] at hcoeff <;> simp at hcoeff
lemma zi9 (domain:ι ↪ F) (e:Fin 3 ≃ ι) (f:Fin (2 ^ 2)→ ι→ F)
   (c:Fin 2→ F×P2)
   (hE0:¬ (gv (c 0).1 (c 1).1 ((fun k => f k (e 1))-(fun k => f k (e 0)))
       (pt (ziw c).2 (domain (e 1))).1 (pt (ziw c).2 (domain (e 1))).2=0∧gv (c 0).1 (c 1).1 ((fun k => f k (e 2))-(fun k => f k (e 0)))
       (pt (ziw c).2 (domain (e 2))).1 (pt (ziw c).2 (domain (e 2))).2=0))
   (hE1:¬ (gv (c 0).1 (c 1).1 ((fun k => f k (e 1))-(fun k => f k (e 0)))
       (pt (ziw c).2 (domain (e 0))).1 (pt (ziw c).2 (domain (e 0))).2=0∧gv (c 0).1 (c 1).1 ((fun k => f k (e 1))-(fun k => f k (e 2)))
       (pt (ziw c).2 (domain (e 2))).1 (pt (ziw c).2 (domain (e 2))).2=0))
   (hE2:¬ (gv (c 0).1 (c 1).1 ((fun k => f k (e 2))-(fun k => f k (e 0)))
       (pt (ziw c).2 (domain (e 0))).1 (pt (ziw c).2 (domain (e 0))).2=0∧gv (c 0).1 (c 1).1 ((fun k => f k (e 1))-(fun k => f k (e 2)))
       (pt (ziw c).2 (domain (e 1))).1 (pt (ziw c).2 (domain (e 1))).2=0)):ReedSolomon.IsFoldingExceptional domain 0 0 2 c f:=by
 classical
 have hcardι:Fintype.card ι=3:=by
   rw [← Fintype.card_congr e];simp
 have inj:Set.InjOn domain ↑(univ:Finset ι):=domain.injective.injOn
 set P:=Lagrange.interpolate univ domain (ReedSolomon.foldWords domain 2 c f) with hPdef
 have hPe:∀ i,P.eval (domain i)=ReedSolomon.foldWords domain 2 c f i:=fun i => Lagrange.eval_interpolate_at_node _ inj (mem_univ i)
 refine ⟨P,?_,univ,fun i _ => hPe i,by simp [hcardι],?_⟩
 · have hlt:=Lagrange.degree_interpolate_lt (ReedSolomon.foldWords domain 2 c f) inj
   rw [card_univ,hcardι] at hlt
   exact Order.le_of_lt_succ hlt
 rintro ⟨W,hWdeg,hWP,hloss⟩
 have hW:W=fun k => C ((W k).coeff 0):=funext fun k => eq_C_of_degree_le_zero (hWdeg k)
 set w:V4:=fun k => (W k).coeff 0 with hw
 have hgv:∀ j:Fin 3,gv (c 0).1 (c 1).1 (w-(fun k => f k (e j)))
     (pt (ziw c).2 (domain (e j))).1 (pt (ziw c).2 (domain (e j))).2=0:=by
   intro j
   have h1:(ReedSolomon.foldPolynomials 2 c W).eval (domain (e j))=ReedSolomon.foldWords domain 2 c f (e j):=by rw [hWP];exact hPe (e j)
   rw [hW,ziy,zix] at h1
   simp only [eval_C] at h1
   rw [zg8,sub_eq_zero]
   exact h1
 have hex:∃ i:Fin 3,w=(fun k => f k (e i)):=by
   by_contra hcon
   push_neg at hcon
   have hfilter:(univ.filter fun i => ∃ k,(W k).eval (domain i)≠f k i)=univ:=by
     apply eq_univ_of_forall
     intro i
     obtain ⟨j,rfl⟩:=e.surjective i
     rw [mem_filter]
     refine ⟨mem_univ _,?_⟩
     by_contra hall
     push_neg at hall
     apply hcon j
     funext k
     have hk:=hall k
     rw [hW] at hk
     simpa using hk
   rw [hfilter,card_univ,hcardι] at hloss
   omega
 obtain ⟨i,hi⟩:=hex
 have hi3:i=0∨i=1∨i=2:=by
   have h:=i.isLt
   rcases (by omega:i.val=0∨i.val=1∨i.val=2) with h | h | h
   · exact Or.inl (Fin.ext (by simpa using h))
   · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
   · exact Or.inr (Or.inr (Fin.ext (by simpa using h)))
 have hneg:∀ (A B:V4) (x:F),gv (c 0).1 (c 1).1 (A-B) (pt (ziw c).2 x).1 (pt (ziw c).2 x).2=0→ gv (c 0).1 (c 1).1 (B-A) (pt (ziw c).2 x).1 (pt (ziw c).2 x).2=0:=by
   intro A B x h
   have:B-A=-(A-B):=by funext k;simp
   rw [this,ziz,h,neg_zero]
 rcases hi3 with rfl | rfl | rfl
 · exact hE0 ⟨hneg _ _ _ (hi ▸ hgv 1),hneg _ _ _ (hi ▸ hgv 2)⟩
 · exact hE1 ⟨hi ▸ hgv 0,hi ▸ hgv 2⟩
 · exact hE2 ⟨hi ▸ hgv 0,hneg _ _ _ (hi ▸ hgv 1)⟩
lemma zja (domain:ι ↪ F) (e:Fin 3 ≃ ι) (f:Fin (2 ^ 2)→ ι→ F)
   (c:Fin 2→ F×P2):¬ ReedSolomon.IsFoldingExceptional domain 0 0 2 c f↔(c 0).2.2≠0∧(c 1).2.2≠0∧((gv (c 0).1 (c 1).1 ((fun k => f k (e 1))-(fun k => f k (e 0)))
         (pt (ziw c).2 (domain (e 1))).1 (pt (ziw c).2 (domain (e 1))).2=0∧gv (c 0).1 (c 1).1 ((fun k => f k (e 2))-(fun k => f k (e 0)))
         (pt (ziw c).2 (domain (e 2))).1 (pt (ziw c).2 (domain (e 2))).2=0)∨(gv (c 0).1 (c 1).1 ((fun k => f k (e 1))-(fun k => f k (e 0)))
         (pt (ziw c).2 (domain (e 0))).1 (pt (ziw c).2 (domain (e 0))).2=0∧gv (c 0).1 (c 1).1 ((fun k => f k (e 1))-(fun k => f k (e 2)))
         (pt (ziw c).2 (domain (e 2))).1 (pt (ziw c).2 (domain (e 2))).2=0)∨(gv (c 0).1 (c 1).1 ((fun k => f k (e 2))-(fun k => f k (e 0)))
         (pt (ziw c).2 (domain (e 0))).1 (pt (ziw c).2 (domain (e 0))).2=0∧gv (c 0).1 (c 1).1 ((fun k => f k (e 1))-(fun k => f k (e 2)))
         (pt (ziw c).2 (domain (e 1))).1 (pt (ziw c).2 (domain (e 1))).2=0)):=by
 classical
 have hcardι:Fintype.card ι=3:=by
   rw [← Fintype.card_congr e];simp
 have hx:∀ a b:Fin 3,a≠b→ domain (e a)≠domain (e b):=fun a b hab => domain.injective.ne (e.injective.ne hab)
 constructor
 · intro hnot
   have hb1:(c 0).2.2≠0:=fun h => hnot (zi8 domain e f c (Or.inl h))
   have hb2:(c 1).2.2≠0:=fun h => hnot (zi8 domain e f c (Or.inr h))
   refine ⟨hb1,hb2,?_⟩
   by_contra hE
   rw [not_or,not_or] at hE
   exact hnot (zi9 domain e f c hE.1 hE.2.1 hE.2.2)
 · rintro ⟨hb1,hb2,hE⟩ ⟨P,hP,S,hS,hcard,hno⟩
   have hP2:P.degree≤2:=by exact_mod_cast hP
   by_cases hScard:#S=2
   · obtain ⟨w,hw⟩:=zi5 (hx 0 1 (by decide)) (hx 0 2 (by decide))
       (hx 1 2 (by decide)) hb1 hb2 hP2
     refine hno ⟨fun k => C (w k),fun k => degree_C_le,hw,?_⟩
     exact (card_le_card (filter_subset _ _)).trans hScard.le
   · have hS3:#S=3:=by
       have hle:#S≤3:=by
         calc #S≤Fintype.card ι:=card_le_univ S
           _=3:=hcardι
       omega
     have hSuniv:S=univ:=eq_univ_of_card S (by rw [hS3,hcardι])
     have hwit:∀ i:Fin 3,(∀ j:Fin 3,gv (c 0).1 (c 1).1 ((fun k => f k (e i))-(fun k => f k (e j)))
           (pt (ziw c).2 (domain (e j))).1 (pt (ziw c).2 (domain (e j))).2=0)→ False:=by
       intro i hi
       refine hno ⟨fun k => C (f k (e i)),fun k => degree_C_le,?_,?_⟩
       · refine zi4 (zi2 c _) hP2
           (hx 0 1 (by decide)) (hx 0 2 (by decide)) (hx 1 2 (by decide)) fun x hxmem => ?_
         simp only [mem_insert,mem_singleton] at hxmem
         have key:∀ j:Fin 3,(ReedSolomon.foldPolynomials 2 c (fun k => C (f k (e i)))).eval (domain (e j))=P.eval (domain (e j)):=by
           intro j
           rw [ziy,hS (e j) (by rw [hSuniv];exact mem_univ _),zix]
           simp only [eval_C]
           have hdiff:=hi j
           rw [zg8,sub_eq_zero] at hdiff
           exact hdiff
         rcases hxmem with rfl | rfl | rfl
         · exact key 0
         · exact key 1
         · exact key 2
       · have hsub:(S.filter fun t => ∃ k,(C (f k (e i))).eval (domain t)≠f k t) ⊆
             univ.erase (e i):=by
           intro t ht
           rw [mem_filter] at ht
           rw [mem_erase]
           refine ⟨fun hte => ?_,mem_univ t⟩
           obtain ⟨k,hk⟩:=ht.2
           rw [← hte] at hk
           simp at hk
         calc #(S.filter fun t => ∃ k,(C (f k (e i))).eval (domain t)≠f k t)≤#(univ.erase (e i)):=card_le_card hsub
           _=2:=by rw [card_erase_of_mem (mem_univ _),card_univ,hcardι]
     have hself:∀ i:Fin 3,gv (c 0).1 (c 1).1
         ((fun k => f k (e i))-(fun k => f k (e i)))
         (pt (ziw c).2 (domain (e i))).1 (pt (ziw c).2 (domain (e i))).2=0:=by
       intro i;rw [sub_self];exact zhy _ _ _ _
     have hneg:∀ (A B:V4) (x:F),gv (c 0).1 (c 1).1 (A-B) (pt (ziw c).2 x).1 (pt (ziw c).2 x).2=0→ gv (c 0).1 (c 1).1 (B-A) (pt (ziw c).2 x).1 (pt (ziw c).2 x).2=0:=by
       intro A B x h
       have hBA:B-A=-(A-B):=by funext k;simp
       rw [hBA,ziz,h,neg_zero]
     have hcases:∀ j:Fin 3,j=0∨j=1∨j=2:=by
       intro j
       have h:=j.isLt
       rcases (by omega:j.val=0∨j.val=1∨j.val=2) with h | h | h
       · exact Or.inl (Fin.ext (by simpa using h))
       · exact Or.inr (Or.inl (Fin.ext (by simpa using h)))
       · exact Or.inr (Or.inr (Fin.ext (by simpa using h)))
     rcases hE with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
     · refine hwit 0 fun j => ?_
       rcases hcases j with rfl | rfl | rfl
       · exact hself 0
       · exact hneg _ _ _ h1
       · exact hneg _ _ _ h2
     · refine hwit 1 fun j => ?_
       rcases hcases j with rfl | rfl | rfl
       · exact h1
       · exact hself 1
       · exact h2
     · refine hwit 2 fun j => ?_
       rcases hcases j with rfl | rfl | rfl
       · exact h1
       · exact hneg _ _ _ h2
       · exact hself 2
lemma zjb (domain:ι ↪ F) (e:Fin 3 ≃ ι) (f:Fin (2 ^ 2)→ ι→ F)
   [DecidablePred fun c:Fin 2→ F×P2 =>
     ¬ ReedSolomon.IsFoldingExceptional domain 0 0 2 c f]:#{c:Fin 2→ F×P2 | ¬ ReedSolomon.IsFoldingExceptional domain 0 0 2 c f}=zg3 (domain (e 0)) (domain (e 1)) (domain (e 2))
       ((fun k => f k (e 1))-(fun k => f k (e 0)))
       ((fun k => f k (e 2))-(fun k => f k (e 0))):=by
 classical
 have huv:((fun k => f k (e 1))-(fun k => f k (e 0)))-((fun k => f k (e 2))-(fun k => f k (e 0)))=((fun k => f k (e 1))-(fun k => f k (e 2))):=by
   funext k;simp only [Pi.sub_apply];ring
 rw [zg3,← zi7]
 refine card_equiv ziw (t:=flt fun p:(P2)×((P2)×(P2)) =>
   p.2∈zg2 (domain (e 0)) (domain (e 1)) (domain (e 2)) p.1
     ((fun k => f k (e 1))-(fun k => f k (e 0)))
     ((fun k => f k (e 2))-(fun k => f k (e 0)))) fun c => ?_
 simp only [mem_filter,mem_univ,true_and,zg2,zac,huv,ziw]
 rw [zja domain e f c]
 tauto
end Centre
section Sandwich
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma zjc (q:ℕ):(Gq q:ℝ)=3*(q:ℝ) ^ 4-12*(q:ℝ) ^ 3+21*(q:ℝ) ^ 2-30*(q:ℝ)+26:=by
 unfold Gq;push_cast;ring
lemma zjd (domain:ι ↪ F) (e:Fin 3 ≃ ι) (hq:4≤qN)
   (hlower:∀ u v:V4,Gq (qN)≤(zg3 (domain (e 0)) (domain (e 1)) (domain (e 2)) u v:ℤ))
   (hattain:∃ u v:V4,(zg3 (domain (e 0)) (domain (e 1)) (domain (e 2)) u v:ℤ)=Gq (qN)):ReedSolomon.foldingMcaError domain 2 0 0=ENNReal.ofReal (1-(3*(qN:ℝ) ^ 4-12*(qN:ℝ) ^ 3+21*(qN:ℝ) ^ 2-30*(qN:ℝ)+26) /
       (qN:ℝ) ^ 6):=by
 classical
 set q:ℕ:=qN with hqdef
 have hq0:(0:ℝ)<(q:ℝ) ^ 6:=by positivity
 have hG:(Gq q:ℝ)=3*(q:ℝ) ^ 4-12*(q:ℝ) ^ 3+21*(q:ℝ) ^ 2-30*(q:ℝ)+26:=zjc q
 have hexc:∀ f:Fin (2 ^ 2)→ ι→ F,(#{c:Fin 2→ F×P2 | ReedSolomon.IsFoldingExceptional domain 0 0 2 c f}:ℝ)=(q:ℝ) ^ 6-(zg3 (domain (e 0)) (domain (e 1)) (domain (e 2))
           ((fun k => f k (e 1))-(fun k => f k (e 0)))
           ((fun k => f k (e 2))-(fun k => f k (e 0))):ℝ):=by
   intro f
   have htot:=card_filter_add_card_filter_not
     (s:=(univ:Finset (Fin 2→ F×P2)))
     fun c => ReedSolomon.IsFoldingExceptional domain 0 0 2 c f
   rw [card_univ,zi6,zjb domain e f] at htot
   have htot':(#{c:Fin 2→ F×P2 |
         ReedSolomon.IsFoldingExceptional domain 0 0 2 c f}:ℝ)+(zg3 (domain (e 0)) (domain (e 1)) (domain (e 2))
         ((fun k => f k (e 1))-(fun k => f k (e 0)))
         ((fun k => f k (e 2))-(fun k => f k (e 0))):ℝ)=(q:ℝ) ^ 6:=by
     exact_mod_cast htot
   linarith
 apply le_antisymm
 · unfold ReedSolomon.foldingMcaError
   refine iSup_le fun f => ?_
   refine ENNReal.ofReal_le_ofReal ?_
   rw [hexc f,← hG,div_le_iff₀ hq0]
   have hlow:=hlower ((fun k => f k (e 1))-(fun k => f k (e 0)))
     ((fun k => f k (e 2))-(fun k => f k (e 0)))
   have hlow':(Gq q:ℝ)≤(zg3 (domain (e 0)) (domain (e 1)) (domain (e 2))
       ((fun k => f k (e 1))-(fun k => f k (e 0)))
       ((fun k => f k (e 2))-(fun k => f k (e 0))):ℝ):=by exact_mod_cast hlow
   have hq6:(q:ℝ) ^ 6≠0:=hq0.ne'
   field_simp
   nlinarith [hlow']
 · obtain ⟨u,v,huv⟩:=hattain
   set f:Fin (2 ^ 2)→ ι→ F:=fun k i => (![(0:V4),u,v] (e.symm i)) k with hf
   have hcol:∀ j:Fin 3,(fun k => f k (e j))=![(0:V4),u,v] j:=by
     intro j
     funext k
     simp [hf]
   have hgood:zg3 (domain (e 0)) (domain (e 1)) (domain (e 2))
       ((fun k => f k (e 1))-(fun k => f k (e 0)))
       ((fun k => f k (e 2))-(fun k => f k (e 0)))=zg3 (domain (e 0)) (domain (e 1)) (domain (e 2)) u v:=by
     rw [hcol 1,hcol 0,hcol 2]
     simp
   refine le_trans (b:=ENNReal.ofReal
     ((#{c:Fin 2→ F×P2 | ReedSolomon.IsFoldingExceptional domain 0 0 2 c f}:ℝ) /
       (q:ℝ) ^ (3*2))) ?_
     (ReedSolomon.le_foldingMcaError domain 2 0 0 f)
   refine ENNReal.ofReal_le_ofReal ?_
   rw [hexc f,hgood,← hG]
   have huv':(zg3 (domain (e 0)) (domain (e 1)) (domain (e 2)) u v:ℝ)=(Gq q:ℝ):=by exact_mod_cast huv
   rw [huv']
   have hq6:(q:ℝ) ^ 6≠0:=hq0.ne'
   simp only [show (3*2:ℕ)=6 from rfl]
   field_simp
   exact le_rfl
end Sandwich
section Assembly
variable {u v:Fin 4→ F} {x0 x1 x2:F}
lemma zje {θ:P2} {e e':V4}:(zeh θ e e':ℤ)=if rr θ e≠0∧rr θ e'≠0∧ps θ e=ps θ e' then 1 else 0:=by
 unfold zeh;split_ifs <;> simp_all
lemma zjf {θ:P2} {e e':V4}:(zei θ e e':ℤ)=if rr θ e≠0∧rr θ e'≠0∧qs θ e=qs θ e' then 1 else 0:=by
 unfold zei;split_ifs <;> simp_all
lemma zjg (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0):(∑ θ,((PC (Z θ u) (Z θ v):ℤ)+(PC (Z θ u) (Z θ (u-v)):ℤ)+(PC (Z θ v) (Z θ (u-v)):ℤ)))=(3*qZ ^ 4-12*qZ ^ 3+21*qZ ^ 2-24*qZ+18+(2*qZ-6)*(zd7 u v:ℤ)+3*(#(zec u v):ℤ))-(zej u v:ℤ)+3*(zef u v:ℤ):=by
 have hper:∀ θ:P2,(PC (Z θ u) (Z θ v):ℤ)+(PC (Z θ u) (Z θ (u-v)):ℤ)+(PC (Z θ v) (Z θ (u-v)):ℤ)=(3*qZ ^ 2-12*qZ+15)+(2*qZ-6)*(zd5 θ u v:ℤ)+3*(if zd5 θ u v=3 then 1 else 0)-(((zeh θ u v+zeh θ u (u-v)+zeh θ v (u-v):ℕ):ℤ)+((zei θ u v+zei θ u (u-v)+zei θ v (u-v):ℕ):ℤ))+3*(zd6 θ u v:ℤ):=by
   intro θ
   have hI1:(#(Z θ u ∩ Z θ (u-v)):ℤ)=(zd6 θ u v:ℤ):=congrArg (fun s:Finset (P2) => (#s:ℤ))
       (zhh (θ:=θ) (u:=u) (v:=v)).symm
   have hI2:(#(Z θ v ∩ Z θ (u-v)):ℤ)=(zd6 θ u v:ℤ):=congrArg (fun s:Finset (P2) => (#s:ℤ))
       (zhi (θ:=θ) (u:=u) (v:=v)).symm
   have hI0:(#(Z θ u ∩ Z θ v):ℤ)=(zd6 θ u v:ℤ):=rfl
   have hrrd:rr θ (u-v)=rr θ u-rr θ v:=zem θ u v
   have hE:(((zeh θ u v+zeh θ u (u-v)+zeh θ v (u-v):ℕ):ℤ)+((zei θ u v+zei θ u (u-v)+zei θ v (u-v):ℕ):ℤ))=((if rr θ u≠0∧rr θ v≠0∧ps θ u=ps θ v then 1 else 0)+(if rr θ u≠0∧rr θ (u-v)≠0∧ps θ u=ps θ (u-v) then 1 else 0)+(if rr θ v≠0∧rr θ (u-v)≠0∧ps θ v=ps θ (u-v) then 1 else 0))+((if rr θ u≠0∧rr θ v≠0∧qs θ u=qs θ v then 1 else 0)+(if rr θ u≠0∧rr θ (u-v)≠0∧qs θ u=qs θ (u-v) then 1 else 0)+(if rr θ v≠0∧rr θ (u-v)≠0∧qs θ v=qs θ (u-v) then 1 else 0)):=by
     push_cast
     rw [zje,zje,zje,zjf,zjf,zjf]
   rw [hE]
   by_cases h1:rr θ u=0 <;> by_cases h2:rr θ v=0 <;> by_cases h3:rr θ (u-v)=0
   ·
     have ht:zd5 θ u v=3:=by
       have htZ:(zd5 θ u v:ℤ)=3:=by
         rw [zf5 hu hv hd];simp [h1,h2,h3]
       exact_mod_cast htZ
     rw [zce hu h1 hv h2,zce hu h1 hd h3,zce hv h2 hd h3,hI0,hI1,hI2]
     simp only [h1,h2,h3,ne_eq,not_true_eq_false,false_and,ite_false]
     rw [ht]
     simp
     ring
   ·
     exfalso;apply h3;rw [hrrd,h1,h2,sub_zero]
   ·
     exfalso;apply h2
     have:rr θ v=rr θ u-rr θ (u-v):=by rw [hrrd];ring
     rw [this,h1,h3,sub_zero]
   ·
     have ht:(zd5 θ u v:ℤ)=1:=by
       rw [zf5 hu hv hd];simp [h1,h2,h3]
     have ht3:zd5 θ u v≠3:=by
       intro h;rw [h] at ht;norm_num at ht
     have hPC1:(PC (Z θ u) (Z θ v):ℤ)=qZ ^ 2-3*qZ+2+(zd6 θ u v:ℤ):=by
       rw [zbg]
       have h:=zcd hv h2 hu h1
       rwa [inter_comm,hI0] at h
     have hPC2:(PC (Z θ u) (Z θ (u-v)):ℤ)=qZ ^ 2-3*qZ+2+(zd6 θ u v:ℤ):=by
       rw [zbg]
       have h:=zcd hd h3 hu h1
       rwa [inter_comm,hI1] at h
     rw [hPC1,hPC2,zcc hv h2 hd h3,hI2,ht]
     simp only [h1,h2,h3,ht3,ne_eq,not_true_eq_false,false_and,true_and,ite_false]
     norm_num
     ring
   ·
     exfalso;apply h1
     have:rr θ u=rr θ v+rr θ (u-v):=by rw [hrrd];ring
     rw [this,h2,h3,add_zero]
   ·
     have ht:(zd5 θ u v:ℤ)=1:=by
       rw [zf5 hu hv hd];simp [h1,h2,h3]
     have ht3:zd5 θ u v≠3:=by
       intro h;rw [h] at ht;norm_num at ht
     have hPC1:(PC (Z θ u) (Z θ v):ℤ)=qZ ^ 2-3*qZ+2+(zd6 θ u v:ℤ):=by
       have h:=zcd hu h1 hv h2
       rwa [hI0] at h
     have hPC3:(PC (Z θ v) (Z θ (u-v)):ℤ)=qZ ^ 2-3*qZ+2+(zd6 θ u v:ℤ):=by
       rw [zbg]
       have h:=zcd hd h3 hv h2
       rwa [inter_comm,hI2] at h
     rw [hPC1,zcc hu h1 hd h3,hI1,hPC3,ht]
     simp only [h1,h2,h3,ht3,ne_eq,not_true_eq_false,false_and,true_and,ite_false]
     norm_num
     ring
   ·
     have ht:(zd5 θ u v:ℤ)=1:=by
       rw [zf5 hu hv hd];simp [h1,h2,h3]
     have ht3:zd5 θ u v≠3:=by
       intro h;rw [h] at ht;norm_num at ht
     have hPC2:(PC (Z θ u) (Z θ (u-v)):ℤ)=qZ ^ 2-3*qZ+2+(zd6 θ u v:ℤ):=by
       have h:=zcd hu h1 hd h3
       rwa [hI1] at h
     have hPC3:(PC (Z θ v) (Z θ (u-v)):ℤ)=qZ ^ 2-3*qZ+2+(zd6 θ u v:ℤ):=by
       have h:=zcd hv h2 hd h3
       rwa [hI2] at h
     rw [zcc hu h1 hv h2,hI0,hPC2,hPC3,ht]
     simp only [h1,h2,h3,ht3,ne_eq,not_true_eq_false,false_and,true_and,ite_false]
     norm_num
     ring
   ·
     have ht:(zd5 θ u v:ℤ)=0:=by
       rw [zf5 hu hv hd];simp [h1,h2,h3]
     have ht3:zd5 θ u v≠3:=by
       intro h;rw [h] at ht;norm_num at ht
     rw [zcc hu h1 hv h2,zcc hu h1 hd h3,zcc hv h2 hd h3,hI0,hI1,hI2,ht]
     simp [h1,h2,h3,ht3]
     norm_num
     ring
 rw [sum_congr rfl (fun θ _ => hper θ)]
 simp only [sum_add_distrib,sum_sub_distrib]
 have hconst:∑ _θ:P2,(3*qZ ^ 2-12*qZ+15)=qZ ^ 2*(3*qZ ^ 2-12*qZ+15):=by
   rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul]
   push_cast
   ring
 have htcount:∑ θ:P2,(2*qZ-6)*(zd5 θ u v:ℤ)=(2*qZ-6)*(3*(qZ-1)+(zd7 u v:ℤ)):=by
   rw [← mul_sum,zgb hu hv hd]
 have hn3:∑ θ:P2,3*(if zd5 θ u v=3 then (1:ℤ) else 0)=3*(#(zec u v):ℤ):=by
   rw [← mul_sum]
   congr 1
   rw [← zex hu hv hd,card_filter]
   push_cast
   apply sum_congr rfl
   intro θ _
   split_ifs <;> simp_all
 have hEsum:∑ θ:P2,(((zeh θ u v+zeh θ u (u-v)+zeh θ v (u-v):ℕ):ℤ)+((zei θ u v+zei θ u (u-v)+zei θ v (u-v):ℕ):ℤ))=(zej u v:ℤ):=by
   unfold zej
   push_cast [Nat.cast_sum]
   apply sum_congr rfl
   intro θ _
   push_cast
   ring
 have hS0:∑ θ:P2,3*(zd6 θ u v:ℤ)=3*(zef u v:ℤ):=by
   unfold zef
   rw [← mul_sum]
   push_cast [Nat.cast_sum]
   ring
 have hEsum2:(∑ θ:P2,((zeh θ u v+zeh θ u (u-v)+zeh θ v (u-v):ℕ):ℤ))+(∑ θ:P2,((zei θ u v+zei θ u (u-v)+zei θ v (u-v):ℕ):ℤ))=(zej u v:ℤ):=by
   rw [← sum_add_distrib]
   exact hEsum
 rw [htcount,hn3,hEsum2,hS0]
 simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul]
 push_cast
 ring
lemma zjh (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (hind:zd8 u v) (hu:det u≠0) (hv:det v≠0) (hd:det (u-v)≠0)
   (hq:4≤qN):Gq (qN)≤(zg3 x0 x1 x2 u v:ℤ)∧((zg3 x0 x1 x2 u v:ℤ)=Gq (qN)↔zd7 u v=1∧zed u v=2):=by
 have hgood:(zg3 x0 x1 x2 u v:ℤ)=(3*qZ ^ 4-12*qZ ^ 3+21*qZ ^ 2-24*qZ+18+(2*qZ-6)*(zd7 u v:ℤ)+3*(#(zec u v):ℤ))-(zej u v:ℤ)+3*(zef u v:ℤ)-(qZ-1)*(zeg u v:ℤ):=by
   rw [zhr h01 h02 h12 hind,zjg hu hv hd]
   rfl
 have hsig:zed u v≤2:=by
   have h:=zfn hind hu hv hd
   unfold sig at h
   omega
 exact zht hq (zey) (by unfold zed;omega) hsig
   (fun hz => ze2 hu hv hd hz)
   (fun hz => zfo hind hu hv hd hz)
   rfl
   (by unfold zed;push_cast;ring)
   rfl
   (zg1 hu hv hd)
   (zf2)
   (zgm hu hv hd)
   (by rw [hgood])
def zji (u v:V4):ℤ :=
 ∑ θ,((PC (Z θ u) (Z θ v):ℤ)+(PC (Z θ u) (Z θ (u-v)):ℤ)+(PC (Z θ v) (Z θ (u-v)):ℤ))
lemma zjj:zji u v=(∑ θ,(PC (Z θ u) (Z θ v):ℤ))+(∑ θ,(PC (Z θ u) (Z θ (u-v)):ℤ))+(∑ θ,(PC (Z θ v) (Z θ (u-v)):ℤ)):=by
 unfold zji
 rw [sum_add_distrib,sum_add_distrib]
lemma zjk (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (hind:zd8 u v):(zg3 x0 x1 x2 u v:ℤ)=zji u v-(qZ-1)*(zhp u v:ℤ) :=
 zhr h01 h02 h12 hind
lemma zjl:(zef u v:ℤ)=∑ θ,(zd6 θ u v:ℤ):=by
 unfold zef
 push_cast [Nat.cast_sum]
 rfl
lemma zjm {e e':V4} (hq:4≤qN)
   (he:det e=0) (he0:e≠0) (he':det e'≠0):(qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1)+(∑ θ,(#(Z θ e ∩ Z θ e'):ℤ))≤∑ θ,(PC (Z θ e) (Z θ e'):ℤ):=by
 set q:ℤ:=qZ with hqdef
 have hq4:4≤q:=by rw [hqdef];exact_mod_cast hq
 have hper:∀ θ:P2,(if rr θ e≠0 then 2*q ^ 2-7*q+5
      else if e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0 then 0
      else q ^ 2-3*q+1)+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
   intro θ
   by_cases hr:rr θ e≠0
   · rw [ite_eq_left hr]
     by_cases hr':rr θ e'≠0
     · have h:=zcu he hr he' hr'
       linarith [h]
     · push Not at hr'
       have h:=zcv he hr he' hr'
       nlinarith [h,hq4]
   · push Not at hr
     by_cases hm:e 2+θ.1*e 3=0 <;> by_cases hn:e 1+θ.2*e 3=0
     · rw [ite_eq_right (not_not_intro hr),ite_eq_left ⟨hm,hn⟩]
       have hZ:Z θ e=∅:=zbf he0 hr hm hn
       rw [hZ]
       simp [zbh]
     · rw [ite_eq_right (not_not_intro hr),ite_eq_right (fun h => hn h.2)]
       by_cases hr':rr θ e'≠0
       · have h:=zcx hr hm hn he' hr'
         have hnn:(0:ℤ)≤q*(if -e 3 / (e 1+θ.2*e 3)=qs θ e'
             then 1 else 0):=by
           apply mul_nonneg (by linarith)
           split_ifs <;> norm_num
         linarith [h,hnn]
       · push Not at hr'
         have h:=zcz hr hm hn he' hr'
         nlinarith [h,hq4]
     · rw [ite_eq_right (not_not_intro hr),ite_eq_right (fun h => hm h.1)]
       by_cases hr':rr θ e'≠0
       · have h:=zcw hr hn hm he' hr'
         have hnn:(0:ℤ)≤q*(if -e 3 / (e 2+θ.1*e 3)=ps θ e'
             then 1 else 0):=by
           apply mul_nonneg (by linarith)
           split_ifs <;> norm_num
         linarith [h,hnn]
       · push Not at hr'
         have h:=zcy hr hn hm he' hr'
         nlinarith [h,hq4]
     · exfalso
       have hdet:=zha θ e
       rw [hr,he] at hdet
       simp only [mul_zero,zero_sub] at hdet
       have:(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=0:=by
         lc -hdet
       rcases mul_eq_zero.mp this with h | h
       · exact hm h
       · exact hn h
 have hsum_per:(∑ θ,((if rr θ e≠0 then 2*q ^ 2-7*q+5
       else if e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0 then 0
       else q ^ 2-3*q+1)+(#(Z θ e ∩ Z θ e'):ℤ)))≤∑ θ,(PC (Z θ e) (Z θ e'):ℤ):=sum_le_sum fun θ _ => hper θ
 rw [sum_add_distrib] at hsum_per
 have hX:(qN-1) ^ 2≤#(flt fun θ:P2 => rr θ e≠0):=zdc he he0
 have hE:#(flt fun θ:P2 =>
     rr θ e=0∧e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0)≤1:=by
   refine le_trans (card_le_card ?_) (zdd he he0)
   intro θ hθ
   simp only [mem_filter,mem_univ,true_and] at hθ ⊢
   exact zbf he0 hθ.1 hθ.2.1 hθ.2.2
 have hf:∀ θ:P2,(if rr θ e≠0 then 2*q ^ 2-7*q+5
      else if e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0 then 0
      else q ^ 2-3*q+1)=(q ^ 2-3*q+1)+((q-2) ^ 2)*(if rr θ e≠0 then 1 else 0)-(q ^ 2-3*q+1)*(if rr θ e=0∧e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0
           then 1 else 0):=by
   intro θ
   by_cases hr:rr θ e≠0
   · rw [ite_eq_left hr,ite_eq_left hr,ite_eq_right (fun h => hr h.1)]
     ring
   · push Not at hr
     by_cases hmn:e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0
     · rw [ite_eq_right (not_not_intro hr),ite_eq_left hmn,ite_eq_right (not_not_intro hr),ite_eq_left ⟨hr,hmn.1,hmn.2⟩]
       ring
     · rw [ite_eq_right (not_not_intro hr),ite_eq_right hmn,ite_eq_right (not_not_intro hr),ite_eq_right (fun h => hmn ⟨h.2.1,h.2.2⟩)]
       ring
 have hsum_f:∑ θ,(if rr θ e≠0 then 2*q ^ 2-7*q+5
       else if e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0 then 0
       else q ^ 2-3*q+1)=q ^ 2*(q ^ 2-3*q+1)+((q-2) ^ 2)*(#(flt fun θ:P2 => rr θ e≠0):ℤ)-(q ^ 2-3*q+1)*(#(flt fun θ:P2 =>
           rr θ e=0∧e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0):ℤ):=by
   rw [sum_congr rfl (fun θ _ => hf θ),sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum]
   have hconst:∑ _θ:P2,(q ^ 2-3*q+1)=q ^ 2*(q ^ 2-3*q+1):=by
     rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,hqdef]
     push_cast
     ring
   have hindX:∑ θ:P2,(if rr θ e≠0 then (1:ℤ) else 0)=(#(flt fun θ:P2 => rr θ e≠0):ℤ):=by
     rw [card_filter]
     push_cast
     apply sum_congr rfl
     intro θ _
     split_ifs <;> simp_all
   have hindE:∑ θ:P2,(if rr θ e=0∧e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0
           then (1:ℤ) else 0)=(#(flt fun θ:P2 =>
         rr θ e=0∧e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0):ℤ):=by
     rw [card_filter]
     push_cast
     apply sum_congr rfl
     intro θ _
     split_ifs <;> simp_all
   rw [hconst,hindX,hindE]
 rw [hsum_f] at hsum_per
 have hXz:((q-1) ^ 2:ℤ)≤(#(flt fun θ:P2 => rr θ e≠0):ℤ):=by
   have h:(((qN-1) ^ 2:ℕ):ℤ)≤(#(flt fun θ:P2 => rr θ e≠0):ℤ):=by
     exact_mod_cast hX
   have h1:1≤qN:=by omega
   push_cast [Nat.cast_sub h1] at h
   exact h
 have hEz:(#(flt fun θ:P2 =>
     rr θ e=0∧e 2+θ.1*e 3=0∧e 1+θ.2*e 3=0):ℤ)≤1:=by
   exact_mod_cast hE
 have hVb:(0:ℤ)≤q ^ 2-3*q+1:=by nlinarith [hq4]
 have hdiff:(0:ℤ)≤(q-2) ^ 2:=sq_nonneg _
 nlinarith [hsum_per,mul_le_mul_of_nonneg_left hXz hdiff,mul_le_mul_of_nonneg_left hEz hVb,hq4]
lemma zjn {e e':V4} (hq:4≤qN)
   (he:det e≠0) (he':det e'≠0):qZ ^ 2*(qZ ^ 2-4*qZ+3)+(∑ θ,(#(Z θ e ∩ Z θ e'):ℤ))≤∑ θ,(PC (Z θ e) (Z θ e'):ℤ):=by
 have hq4:(4:ℤ)≤qZ:=by exact_mod_cast hq
 have hper:∀ θ:P2,(qZ ^ 2-4*qZ+3)+(#(Z θ e ∩ Z θ e'):ℤ)≤(PC (Z θ e) (Z θ e'):ℤ):=by
   intro θ
   by_cases hr:rr θ e≠0 <;> by_cases hr':rr θ e'≠0
   · exact zcr he hr he' hr'
   · push Not at hr'
     have h:=zcs he hr he' hr'
     nlinarith [h,hq4]
   · push Not at hr
     rw [zbg]
     have h:=zcs he' hr' he hr
     rw [inter_comm] at h
     nlinarith [h,hq4]
   · push Not at hr hr'
     have h:=zct he hr he' hr'
     nlinarith [h,hq4]
 have h:=sum_le_sum (s:=univ) fun θ _ => hper θ
 rw [sum_add_distrib] at h
 have hconst:∑ _θ:P2,(qZ ^ 2-4*qZ+3)=qZ ^ 2*(qZ ^ 2-4*qZ+3):=by
   rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul]
   push_cast
   ring
 rwa [hconst] at h
lemma zjo {e e':V4} (hq:4≤qN)
   (he:det e=0) (he0:e≠0) (he':det e'=0) (he'0:e'≠0)
   (hnotprop:∀ s:F,e'≠s•e):Mq (qN)≤∑ θ,(PC (Z θ e) (Z θ e'):ℤ):=by
 have h:=zis hq (zdq (ae e))
   (zdq (ae e')) (zdq (be e))
   (zdq (be e'))
   (zd4 he he0 he' he'0 hnotprop)
   (e:=e) (e':=e') (A:=(ae e).toFinset) (A':=(ae e').toFinset)
   (B:=(be e).toFinset) (B':=(be e').toFinset) ?_
 · rwa [Nat.cast_sum] at h
 · intro θ hθ1 hθ2
   have hθ1':θ.1∉(ae e).toFinset:=fun h => hθ1 (mem_union_left _ h)
   have hθ1'':θ.1∉(ae e').toFinset:=fun h => hθ1 (mem_union_right _ h)
   have hθ2':θ.2∉(be e).toFinset:=fun h => hθ2 (mem_union_left _ h)
   have hθ2'':θ.2∉(be e').toFinset:=fun h => hθ2 (mem_union_right _ h)
   have hr:rr θ e≠0:=(zdr he he0 θ).mpr ⟨hθ1',hθ2'⟩
   have hr':rr θ e'≠0:=(zdr he' he'0 θ).mpr ⟨hθ1'',hθ2''⟩
   have hPC:=zc0 he hr he' hr'
   have hI:(0:ℤ)≤(#(Z θ e ∩ Z θ e'):ℤ):=by positivity
   have hps:(if ps θ e=ps θ e' then (1:ℤ) else 0)=(if (ae e).toFinset=(ae e').toFinset then 1 else 0):=by
     by_cases hps:ps θ e=ps θ e'
     · rw [ite_eq_left hps,ite_eq_left]
       exact zd3.mpr
         ((zdn he he0 hr he' he'0 hr').mp hps)
     · rw [ite_eq_right hps,ite_eq_right]
       intro hEq
       exact hps ((zdn he he0 hr he' he'0 hr').mpr
         (zd3.mp hEq))
   have hqs:(if qs θ e=qs θ e' then (1:ℤ) else 0)=(if (be e).toFinset=(be e').toFinset then 1 else 0):=by
     by_cases hqs:qs θ e=qs θ e'
     · rw [ite_eq_left hqs,ite_eq_left]
       exact zd3.mpr
         ((zdo he he0 hr he' he'0 hr').mp hqs)
     · rw [ite_eq_right hqs,ite_eq_right]
       intro hEq
       exact hqs ((zdo he he0 hr he' he'0 hr').mpr
         (zd3.mp hEq))
   rw [hps,hqs] at hPC
   linarith [hPC,hI]
lemma zjp (hind:zd8 u v) {k:ℕ}
   (hk:∀ θ:P2,zd5 θ u v≤k):(zhp u v:ℤ)≤(k:ℤ)*(zef u v:ℤ):=by
 rw [zjl,mul_sum]
 unfold zhp
 push_cast [Nat.cast_sum]
 apply sum_le_sum
 intro θ _
 have hI:(0:ℤ)≤(zd6 θ u v:ℤ):=by positivity
 have hk':(zd5 θ u v:ℤ)≤(k:ℤ):=by exact_mod_cast hk θ
 push_cast
 nlinarith [mul_le_mul_of_nonneg_right hk' hI]
lemma zjq {e:V4}
   (he:e=u∨e=v∨e=u-v) (hdet:det e=0) (θ:P2):zd5 θ u v≤2:=by
 unfold zd5
 rcases he with rfl | rfl | rfl <;> simp [hdet] <;> split_ifs <;> omega
lemma zjr
   (h1:det u=0∨det v=0∨det (u-v)=0)
   (h2:(det u=0∧det v=0)∨(det u=0∧det (u-v)=0)∨(det v=0∧det (u-v)=0)) (θ:P2):zd5 θ u v≤1:=by
 unfold zd5
 rcases h2 with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb] <;> split_ifs <;> omega
lemma zjs (hind:zd8 u v)
   (hdet:det u≠0∨det v≠0∨det (u-v)≠0):(zhp u v:ℤ)≤2*(((if det u≠0 then
       #(flt fun θ:P2 => rr θ u=0) else 0)+(if det v≠0 then #(flt fun θ:P2 => rr θ v=0) else 0)+(if det (u-v)≠0 then
       #(flt fun θ:P2 => rr θ (u-v)=0) else 0):ℕ):ℤ):=by
 have hper_e:∀ e:V4,∑ θ,(if det e≠0∧rr θ e=0 then (1:ℤ) else 0)*(zd6 θ u v:ℤ)≤2*((if det e≠0 then #(flt fun θ:P2 => rr θ e=0)
         else 0:ℕ):ℤ):=by
   intro e
   by_cases hde:det e≠0
   · rw [ite_eq_left hde]
     have h1:∑ θ,(if det e≠0∧rr θ e=0 then (1:ℤ) else 0)*(zd6 θ u v:ℤ)≤∑ θ,(if det e≠0∧rr θ e=0 then (1:ℤ) else 0)*2:=by
       apply sum_le_sum
       intro θ _
       by_cases hcond:det e≠0∧rr θ e=0
       · rw [ite_eq_left hcond,one_mul,one_mul]
         exact_mod_cast zhs hind hdet (θ:=θ)
       · simp [hcond]
     refine le_trans h1 ?_
     rw [← sum_mul,mul_comm]
     refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
     apply le_of_eq
     rw [card_filter]
     push_cast
     apply sum_congr rfl
     intro θ _
     by_cases hrr:rr θ e=0 <;> simp [hde,hrr]
   · rw [ite_eq_right hde]
     simp only [Nat.cast_zero,mul_zero]
     apply sum_nonpos
     intro θ _
     rw [ite_eq_right (fun h => hde h.1)]
     simp
 have hT:(zhp u v:ℤ)=(∑ θ,(if det u≠0∧rr θ u=0 then (1:ℤ) else 0)*(zd6 θ u v:ℤ))+(∑ θ,(if det v≠0∧rr θ v=0 then (1:ℤ) else 0)*(zd6 θ u v:ℤ))+(∑ θ,(if det (u-v)≠0∧rr θ (u-v)=0 then (1:ℤ) else 0)*(zd6 θ u v:ℤ)):=by
   unfold zhp zd5
   push_cast [Nat.cast_sum]
   trans ∑ θ,((if det u≠0∧rr θ u=0 then (1:ℤ) else 0)*(zd6 θ u v:ℤ)+(if det v≠0∧rr θ v=0 then (1:ℤ) else 0)*(zd6 θ u v:ℤ)+(if det (u-v)≠0∧rr θ (u-v)=0 then (1:ℤ) else 0)*(zd6 θ u v:ℤ))
   · apply sum_congr rfl
     intro θ _
     push_cast
     split_ifs <;> simp_all <;> ring
   · rw [sum_add_distrib,sum_add_distrib]
 rw [hT]
 refine le_trans (add_le_add (add_le_add (hper_e u) (hper_e v))
   (hper_e (u-v))) ?_
 push_cast
 ring_nf
 exact le_refl _
lemma zjt {e:V4}:(if det e≠0 then #(flt fun θ:P2 => rr θ e=0) else 0)≤qN:=by
 by_cases hde:det e≠0
 · rw [ite_eq_left hde,zda hde]
   split_ifs <;> omega
 · rw [ite_eq_right hde]
   exact Nat.zero_le _
lemma zju (hind:zd8 u v)
   (hdet:det u≠0∨det v≠0∨det (u-v)≠0)
   {m:ℕ} (hm:(if det u≠0 then 1 else 0)+(if det v≠0 then 1 else 0)+(if det (u-v)≠0 then 1 else 0)≤m):(zhp u v:ℤ)≤2*m*qZ:=by
 have h:=zjs hind hdet
 have h1:(if det u≠0 then #(flt fun θ:P2 => rr θ u=0)
       else 0)≤(if det u≠0 then 1 else 0)*qN:=by
   by_cases hde:det u≠0
   · rw [ite_eq_left hde,ite_eq_left hde,one_mul]
     have hdiag:=zjt (e:=u)
     rwa [ite_eq_left hde] at hdiag
   · rw [ite_eq_right hde,ite_eq_right hde,zero_mul]
 have h2:(if det v≠0 then #(flt fun θ:P2 => rr θ v=0)
       else 0)≤(if det v≠0 then 1 else 0)*qN:=by
   by_cases hde:det v≠0
   · rw [ite_eq_left hde,ite_eq_left hde,one_mul]
     have hdiag:=zjt (e:=v)
     rwa [ite_eq_left hde] at hdiag
   · rw [ite_eq_right hde,ite_eq_right hde,zero_mul]
 have h3:(if det (u-v)≠0 then
       #(flt fun θ:P2 => rr θ (u-v)=0) else 0)≤(if det (u-v)≠0 then 1 else 0)*qN:=by
   by_cases hde:det (u-v)≠0
   · rw [ite_eq_left hde,ite_eq_left hde,one_mul]
     have hdiag:=zjt (e:=(u-v))
     rwa [ite_eq_left hde] at hdiag
   · rw [ite_eq_right hde,ite_eq_right hde,zero_mul]
 have hsum:((if det u≠0 then
       #(flt fun θ:P2 => rr θ u=0) else 0)+(if det v≠0 then #(flt fun θ:P2 => rr θ v=0) else 0)+(if det (u-v)≠0 then
       #(flt fun θ:P2 => rr θ (u-v)=0) else 0))≤m*qN:=by
   calc _≤((if det u≠0 then 1 else 0)+(if det v≠0 then 1 else 0)+(if det (u-v)≠0 then 1 else 0))*qN:=by
         rw [add_mul,add_mul]
         omega
     _≤m*qN:=Nat.mul_le_mul_right _ hm
 have hcast:(((if det u≠0 then
       #(flt fun θ:P2 => rr θ u=0) else 0)+(if det v≠0 then #(flt fun θ:P2 => rr θ v=0) else 0)+(if det (u-v)≠0 then
       #(flt fun θ:P2 => rr θ (u-v)=0) else 0):ℕ):ℤ)≤(m:ℤ)*qZ:=by
   exact_mod_cast hsum
 linarith [h,hcast]
lemma zjv:(∑ θ,(#(Z θ u ∩ Z θ v):ℤ))=(zef u v:ℤ):=by
 rw [zjl]
 rfl
lemma zjw:(∑ θ,(#(Z θ u ∩ Z θ (u-v)):ℤ))=(zef u v:ℤ):=by
 rw [zjl]
 apply sum_congr rfl
 intro θ _
 show (#(Z θ u ∩ Z θ (u-v)):ℤ)=(#(Z θ u ∩ Z θ v):ℤ)
 congr 2
 exact (zhh (θ:=θ) (u:=u) (v:=v)).symm
lemma zjx:(∑ θ,(#(Z θ v ∩ Z θ (u-v)):ℤ))=(zef u v:ℤ):=by
 rw [zjl]
 apply sum_congr rfl
 intro θ _
 show (#(Z θ v ∩ Z θ (u-v)):ℤ)=(#(Z θ u ∩ Z θ v):ℤ)
 congr 2
 exact (zhi (θ:=θ) (u:=u) (v:=v)).symm
lemma zjy {e e':V4} (hq:4≤qN)
   (he:det e≠0) (he':det e'=0) (he'0:e'≠0):(qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1)+(∑ θ,(#(Z θ e ∩ Z θ e'):ℤ))≤∑ θ,(PC (Z θ e) (Z θ e'):ℤ):=by
 have h:=zjm hq he' he'0 he
 have hcomm:(∑ θ,(PC (Z θ e') (Z θ e):ℤ))=∑ θ,(PC (Z θ e) (Z θ e'):ℤ):=by
   apply sum_congr rfl
   intro θ _
   rw [zbg]
 have hinter:(∑ θ,(#(Z θ e' ∩ Z θ e):ℤ))=∑ θ,(#(Z θ e ∩ Z θ e'):ℤ):=by
   apply sum_congr rfl
   intro θ _
   rw [inter_comm]
 rwa [hinter,hcomm] at h
lemma zjz (hind:zd8 u v):∀ s:F,u-v≠s•u:=by
 intro s h
 apply zd8.not_smul hind (t:=1-s)
 calc v=u-(u-v):=by abel
   _=u-s•u:=by rw [h]
   _=(1-s)•u:=by module
lemma zj0 (hind:zd8 u v):∀ s:F,u-v≠s•v:=by
 intro s h
 apply zd8.not_smul' hind (t:=1+s)
 calc u=v+(u-v):=by abel
   _=v+s•v:=by rw [h]
   _=(1+s)•v:=by module
lemma zj1 (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (hind:zd8 u v) (hq:4≤qN):Gq (qN)≤(zg3 x0 x1 x2 u v:ℤ):=by
 have hgood:=zjk h01 h02 h12 hind
 have hsingles:=zjj (u:=u) (v:=v)
 by_cases hu:det u=0 <;> by_cases hv:det v=0 <;> by_cases hd:det (u-v)=0
 ·
   have hT0:zhp u v=0:=by
     unfold zhp zd5
     simp [hu,hv,hd]
   have hSingles:3*Mq (qN)≤zji u v:=by
     rw [hsingles]
     have h1:=zjo hq hu (zd8.ne_zero_left hind) hv (zd8.ne_zero_right hind) (fun s h => zd8.not_smul hind h)
     have h2:=zjo hq hu (zd8.ne_zero_left hind) hd (zd8.sub_ne_zero hind)
       (zjz hind)
     have h3:=zjo hq hv (zd8.ne_zero_right hind) hd (zd8.sub_ne_zero hind)
       (zj0 hind)
     linarith [h1,h2,h3]
   have h111:=ziv hq hSingles (by rw [hgood,hT0];simp)
   linarith [h111]
 ·
   push Not at hd
   have h1:=zjo hq hu (zd8.ne_zero_left hind) hv (zd8.ne_zero_right hind) (fun s h => zd8.not_smul hind h)
   have h2:=zjm hq hu (zd8.ne_zero_left hind) hd
   have h3:=zjm hq hv (zd8.ne_zero_right hind) hd
   rw [zjw] at h2
   rw [zjx] at h3
   have hSingles:2*((qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1))+Mq (qN)+2*(zef u v:ℤ)≤zji u v:=by
     rw [hsingles]
     linarith [h1,h2,h3]
   have hT1:(zhp u v:ℤ)≤(zef u v:ℤ):=by
     have h:=zjp hind (k:=1) fun θ =>
       zjr (Or.inl hu)
         (Or.inl ⟨hu,hv⟩) θ
     simpa using h
   have hT2:(zhp u v:ℤ)≤2*qZ:=by
     have h:=zju hind (Or.inr (Or.inr hd)) (m:=1) (by
       simp [hu,hv,hd])
     norm_num at h
     linarith [h]
   have hres:=ziu hq hSingles hgood hT1 hT2
   linarith [hres]
 ·
   push Not at hv
   have h1:=zjm hq hu (zd8.ne_zero_left hind) hv
   have h2:=zjo hq hu (zd8.ne_zero_left hind) hd (zd8.sub_ne_zero hind)
     (zjz hind)
   have h3:=zjy hq hv hd (zd8.sub_ne_zero hind)
   rw [zjv] at h1
   rw [zjx] at h3
   have hSingles:2*((qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1))+Mq (qN)+2*(zef u v:ℤ)≤zji u v:=by
     rw [hsingles]
     linarith [h1,h2,h3]
   have hT1:(zhp u v:ℤ)≤(zef u v:ℤ):=by
     have h:=zjp hind (k:=1) fun θ =>
       zjr (Or.inl hu)
         (Or.inr (Or.inl ⟨hu,hd⟩)) θ
     simpa using h
   have hT2:(zhp u v:ℤ)≤2*qZ:=by
     have h:=zju hind (Or.inr (Or.inl hv)) (m:=1) (by
       simp [hu,hv,hd])
     norm_num at h
     linarith [h]
   have hres:=ziu hq hSingles hgood hT1 hT2
   linarith [hres]
 ·
   push Not at hv hd
   have h1:=zjm hq hu (zd8.ne_zero_left hind) hv
   have h2:=zjm hq hu (zd8.ne_zero_left hind) hd
   have h3:=zjn hq hv hd
   rw [zjv] at h1
   rw [zjw] at h2
   rw [zjx] at h3
   have hSingles:2*((qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1))+qZ ^ 2*(qZ ^ 2-4*qZ+3)+3*(zef u v:ℤ)≤zji u v:=by
     rw [hsingles]
     linarith [h1,h2,h3]
   have hT1:(zhp u v:ℤ)≤2*(zef u v:ℤ):=zjp hind (k:=2) fun θ =>
       zjq (Or.inl rfl) hu θ
   have hT2:(zhp u v:ℤ)≤4*qZ:=by
     have h:=zju hind (Or.inr (Or.inl hv)) (m:=2) (by
       simp [hu,hv,hd])
     norm_num at h
     linarith [h]
   have hres:=zit hq hSingles hgood hT1 hT2
   linarith [hres]
 ·
   push Not at hu
   have h1:=zjy hq hu hv (zd8.ne_zero_right hind)
   have h2:=zjy hq hu hd (zd8.sub_ne_zero hind)
   have h3:=zjo hq hv (zd8.ne_zero_right hind) hd (zd8.sub_ne_zero hind)
     (zj0 hind)
   rw [zjv] at h1
   rw [zjw] at h2
   have hSingles:2*((qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1))+Mq (qN)+2*(zef u v:ℤ)≤zji u v:=by
     rw [hsingles]
     linarith [h1,h2,h3]
   have hT1:(zhp u v:ℤ)≤(zef u v:ℤ):=by
     have h:=zjp hind (k:=1) fun θ =>
       zjr (Or.inr (Or.inl hv))
         (Or.inr (Or.inr ⟨hv,hd⟩)) θ
     simpa using h
   have hT2:(zhp u v:ℤ)≤2*qZ:=by
     have h:=zju hind (Or.inl hu) (m:=1) (by
       simp [hu,hv,hd])
     norm_num at h
     linarith [h]
   have hres:=ziu hq hSingles hgood hT1 hT2
   linarith [hres]
 ·
   push Not at hu hd
   have h1:=zjy hq hu hv (zd8.ne_zero_right hind)
   have h2:=zjn hq hu hd
   have h3:=zjm hq hv (zd8.ne_zero_right hind) hd
   rw [zjv] at h1
   rw [zjw] at h2
   rw [zjx] at h3
   have hSingles:2*((qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1))+qZ ^ 2*(qZ ^ 2-4*qZ+3)+3*(zef u v:ℤ)≤zji u v:=by
     rw [hsingles]
     linarith [h1,h2,h3]
   have hT1:(zhp u v:ℤ)≤2*(zef u v:ℤ):=zjp hind (k:=2) fun θ =>
       zjq (Or.inr (Or.inl rfl)) hv θ
   have hT2:(zhp u v:ℤ)≤4*qZ:=by
     have h:=zju hind (Or.inl hu) (m:=2) (by
       simp [hu,hv,hd])
     norm_num at h
     linarith [h]
   have hres:=zit hq hSingles hgood hT1 hT2
   linarith [hres]
 ·
   push Not at hu hv
   have h1:=zjn hq hu hv
   have h2:=zjy hq hu hd (zd8.sub_ne_zero hind)
   have h3:=zjy hq hv hd (zd8.sub_ne_zero hind)
   rw [zjv] at h1
   rw [zjw] at h2
   rw [zjx] at h3
   have hSingles:2*((qZ-1) ^ 2*(2*qZ ^ 2-7*qZ+5)+(2*qZ-2)*(qZ ^ 2-3*qZ+1))+qZ ^ 2*(qZ ^ 2-4*qZ+3)+3*(zef u v:ℤ)≤zji u v:=by
     rw [hsingles]
     linarith [h1,h2,h3]
   have hT1:(zhp u v:ℤ)≤2*(zef u v:ℤ):=zjp hind (k:=2) fun θ =>
       zjq (Or.inr (Or.inr rfl)) hd θ
   have hT2:(zhp u v:ℤ)≤4*qZ:=by
     have h:=zju hind (Or.inl hu) (m:=2) (by
       simp [hu,hv,hd])
     norm_num at h
     linarith [h]
   have hres:=zit hq hSingles hgood hT1 hT2
   linarith [hres]
 ·
   push Not at hu hv hd
   exact (zjh h01 h02 h12 hind hu hv hd hq).1
lemma zj2 (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (hq:4≤qN) {α β:F} {e:V4}
   (hu:u=α•e) (hv:v=β•e) (he:e≠0):Gq (qN)+22≤(zg3 x0 x1 x2 u v:ℤ):=by
 have hq1:1≤qN:=by omega
 refine zir h01 h02 h12 hq hu hv he ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · intro θ e hd hr
   have h:=zc1 hd hr
   have hnat:PC (Z θ e) (Z θ e)=(qN-1)*(qN-2):=by
     apply Int.ofNat.inj
     show ((PC (Z θ e) (Z θ e):ℕ):ℤ)=(((qN-1)*(qN-2):ℕ):ℤ)
     push_cast [Nat.cast_sub hq1,Nat.cast_sub (by omega:2≤qN)]
     rw [h]
     ring
   exact hnat
 · intro θ e hd hr
   have h:=zc2 hd hr
   apply Int.ofNat.inj
   show ((PC (Z θ e) (Z θ e):ℕ):ℤ)=((_:ℕ):ℤ)
   push_cast [Nat.cast_sub hq1]
   rw [h]
 · intro θ e hd _ hr
   have h:=zc3 hd hr
   apply Int.ofNat.inj
   show ((PC (Z θ e) (Z θ e):ℕ):ℤ)=((_:ℕ):ℤ)
   push_cast [Nat.cast_sub hq1]
   rw [h]
 · intro θ e hd he0 hr
   by_cases hm:e 2+θ.1*e 3=0 <;> by_cases hn:e 1+θ.2*e 3=0
   · exact zc6 he0 hr hm hn
   · exact zc5 hr hm hn
   · exact zc4 hr hn hm
   · exfalso
     have hdet:=zha θ e
     rw [hr,hd] at hdet
     simp only [mul_zero,zero_sub] at hdet
     have hprod:(e 2+θ.1*e 3)*(e 1+θ.2*e 3)=0:=by
       lc -hdet
     rcases mul_eq_zero.mp hprod with h | h
     · exact hm h
     · exact hn h
 · intro θ e hd hr
   have he0:e≠0:=by
     rintro rfl
     simp [det] at hd
   exact zdt he0 h01 h02 h12 θ hr
 · intro θ e hd hr
   exact zdx hd h01 h02 h12 θ hr
 · intro θ e hd he0 _
   exact zdu he0 hd h01 h02 h12 θ
 · intro e hd
   rw [zda hd]
   constructor
   · intro h3
     rw [ite_eq_left h3]
   · intro h3
     rw [ite_eq_right h3]
 · intro e hd he0
   exact zdc hd he0
 · intro e hd
   exact zdy hd
 · intro e hd he0
   exact zdz hd he0
lemma zj3 (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (hq:4≤qN) (hnot:¬ zd8 u v):Gq (qN)≤(zg3 x0 x1 x2 u v:ℤ):=by
 by_cases hu0:u=0
 · by_cases hv0:v=0
   · subst hu0
     subst hv0
     have h:=zin hq (x0:=x0) (x1:=x1) (x2:=x2)
     linarith [h]
   · have h:=zj2 h01 h02 h12 hq (α:=0) (β:=1) (e:=v) (u:=u) (v:=v)
       (by rw [hu0];simp) (by simp) hv0
     linarith [h]
 · have hex:∃ a b:F,a•u+b•v=0∧¬ (a=0∧b=0):=by
     by_contra hcon
     push Not at hcon
     exact hnot hcon
   obtain ⟨a,b,hab,hne⟩:=hex
   have hb:b≠0:=by
     rintro rfl
     simp only [zero_smul,add_zero] at hab
     rcases smul_eq_zero.mp hab with ha | hu'
     · exact hne ⟨ha,rfl⟩
     · exact hu0 hu'
   have hv:v=(-a / b)•u:=by
     have h1:b•v=(-a)•u:=by
       have h2:b•v=-(a•u):=by
         calc b•v=(a•u+b•v)-a•u:=by module
           _=-(a•u):=by rw [hab,zero_sub]
       rw [h2,neg_smul]
     calc v=b⁻¹•(b•v):=by
           rw [smul_smul,inv_mul_cancel₀ hb,one_smul]
       _=b⁻¹•((-a)•u):=by rw [h1]
       _=(-a / b)•u:=by
           rw [smul_smul]
           congr 1
           field_simp
   have h:=zj2 h01 h02 h12 hq (α:=1) (β:=-a / b)
     (e:=u) (u:=u) (v:=v) (by simp) hv hu0
   linarith [h]
lemma zj4 (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (hq:4≤qN):Gq (qN)≤(zg3 x0 x1 x2 u v:ℤ):=by
 by_cases hind:zd8 u v
 · exact zj1 h01 h02 h12 hind hq
 · exact zj3 h01 h02 h12 hq hind
lemma zj5 (h01:x0≠x1) (h02:x0≠x2) (h12:x1≠x2)
   (hq:4≤qN):∃ u v:V4,(zg3 x0 x1 x2 u v:ℤ)=Gq (qN):=by
 have hex1:∃ lam:F,lam∉({0,1}:Finset F):=by
   obtain ⟨lam,_,hlam⟩:=exists_mem_notMem_of_card_lt_card
     (s:=({0,1}:Finset F)) (t:=univ) (by
       rw [card_univ]
       have hcard:#({0,1}:Finset F)≤2:=by
         have h:=card_insert_le (0:F) ({1}:Finset F)
         simp only [card_singleton] at h
         omega
       omega)
   exact ⟨lam,hlam⟩
 obtain ⟨lam,hlam⟩:=hex1
 have hlam0:lam≠0:=by
   intro h
   apply hlam
   rw [h]
   simp
 have hlam1:lam≠1:=by
   intro h
   apply hlam
   rw [h]
   simp
 have hex2:∃ mu:F,mu∉({0,1,lam}:Finset F):=by
   obtain ⟨mu,_,hmu⟩:=exists_mem_notMem_of_card_lt_card
     (s:=({0,1,lam}:Finset F)) (t:=univ) (by
       rw [card_univ]
       have hcard:#({0,1,lam}:Finset F)≤3:=by
         have h1:=card_insert_le (0:F) ({1,lam}:Finset F)
         have h2:=card_insert_le (1:F) ({lam}:Finset F)
         simp only [card_singleton] at h2
         omega
       omega)
   exact ⟨mu,hmu⟩
 obtain ⟨mu,hmu⟩:=hex2
 have hmu0:mu≠0:=by
   intro h
   apply hmu
   rw [h]
   simp
 have hmu1:mu≠1:=by
   intro h
   apply hmu
   rw [h]
   simp
 have hne:lam≠mu:=by
   intro h
   apply hmu
   rw [← h]
   simp
 refine ⟨![0,1,1,0],![-lam*mu,lam+mu,0,1],?_⟩
 obtain ⟨hdetu,hdetv,hdetd,hz,hind⟩:=zhu hlam0 hlam1 hmu0 hmu1 hne
 have hu:det (![0,1,1,0]:V4)≠0:=by
   rw [hdetu]
   exact neg_ne_zero.mpr one_ne_zero
 have hv:det (![-lam*mu,lam+mu,0,1]:V4)≠0:=by
   rw [hdetv]
   exact mul_ne_zero (neg_ne_zero.mpr hlam0) hmu0
 have hd:det ((![0,1,1,0]:V4)-![-lam*mu,lam+mu,0,1])≠0:=by
   rw [hdetd]
   exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hlam1)
     (sub_ne_zero.mpr hmu1))
 have hAp:Ap (![0,1,1,0]:V4)
     ![-lam*mu,lam+mu,0,1]=0:=ze2 hu hv hd (Or.inl hz)
 have hn3set:zec (![0,1,1,0]:V4)
       ![-lam*mu,lam+mu,0,1]={(lam,-lam),(mu,-mu)}:=by
   ext θ
   simp only [zev,mem_insert,mem_singleton]
   have hrr_u:rr θ (![0,1,1,0]:V4)=θ.1+θ.2:=by
     simp [rr]
   have hrr_v:rr θ (![-lam*mu,lam+mu,0,1]:V4)=-lam*mu+(lam+mu)*θ.1+θ.1*θ.2:=by
     simp [rr]
     ring
   rw [hrr_u,hrr_v]
   constructor
   · rintro ⟨h1,h2⟩
     have hθ2:θ.2=-θ.1:=by lc h1
     have hprod:(θ.1-lam)*(θ.1-mu)=0:=by
       lc -h2+θ.1*h1
     rcases mul_eq_zero.mp hprod with h | h
     · left
       have hθ1:θ.1=lam:=sub_eq_zero.mp h
       exact Prod.ext hθ1 (by rw [hθ2,hθ1])
     · right
       have hθ1:θ.1=mu:=sub_eq_zero.mp h
       exact Prod.ext hθ1 (by rw [hθ2,hθ1])
   · rintro (rfl | rfl)
     · constructor <;> simp <;> ring
     · constructor <;> simp <;> ring
 have hn3card:#(zec (![0,1,1,0]:V4)
     ![-lam*mu,lam+mu,0,1])=2:=by
   rw [hn3set]
   rw [card_insert_of_notMem,card_singleton]
   simp only [mem_singleton]
   intro h
   exact hne (congrArg Prod.fst h)
 have hsig:zed (![0,1,1,0]:V4)
     ![-lam*mu,lam+mu,0,1]=2:=by
   unfold zed
   rw [hn3card,hAp]
 exact (zjh h01 h02 h12 hind hu hv hd hq).2.mpr ⟨hz,hsig⟩
lemma result:∀ (F:Type) [Field F] [Fintype F] [DecidableEq F] (ι:Type) [Fintype ι]
     (domain:ι ↪ F),Fintype.card ι=3→ 4≤Fintype.card F→ ReedSolomon.foldingMcaError domain 2 0 0=ENNReal.ofReal (1-(3*(Fintype.card F:ℝ) ^ 4-12*(Fintype.card F:ℝ) ^ 3+21*(Fintype.card F:ℝ) ^ 2-30*(Fintype.card F:ℝ)+26) / (Fintype.card F:ℝ) ^ 6):=by
 intro F _ _ _ ι _ domain hn hq
 classical
 set e:Fin 3 ≃ ι:=(Fintype.equivFinOfCardEq hn).symm with hedef
 have hx:∀ a b:Fin 3,a≠b→ domain (e a)≠domain (e b):=fun a b hab => domain.injective.ne (e.injective.ne hab)
 exact zjd domain e hq
   (fun u v => zj4 (hx 0 1 (by decide)) (hx 0 2 (by decide))
     (hx 1 2 (by decide)) hq)
   (zj5 (hx 0 1 (by decide)) (hx 0 2 (by decide))
     (hx 1 2 (by decide)) hq)
end Assembly
end FoldD0
