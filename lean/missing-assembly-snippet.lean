private theorem iNd (h:¬((∃(E:Fin 4→F) (a b:F),E≠0∧α=a•E∧β=b•E)∨(α=0∧β=0))):Ind α β:=by
 intro a b hab
 by_cases ha:a=0
 ·subst ha;simp only[zero_smul,zero_add]at hab
  by_cases hb:b=0
  ·exact ⟨rfl,hb⟩
  ·have hβ:β=0:=(smul_eq_zero.mp hab).resolve_left hb
   by_cases hα:α=0
   ·exact (h (.inr ⟨hα,hβ⟩)).elim
   ·exact (h (.inl ⟨α,1,0,hα,by simp,by simp[hβ]⟩)).elim
 ·by_cases hβ:β=0
  ·subst hβ;simp only[smul_zero,add_zero]at hab
   exact (h (.inr ⟨(smul_eq_zero.mp hab).resolve_left ha,rfl⟩)).elim
  ·have hα:α=(-b/a)•β:=by
    have h1:a•α=(-b)•β:=by rw[neg_smul];exact eq_neg_of_add_eq_zero_left hab
    have h2:α=a⁻¹•(a•α):=by rw[smul_smul,inv_mul_cancel₀ ha,one_smul]
    rw[h2,h1,smul_smul];congr 1;field_simp
   exact (h (.inl ⟨β,-b/a,1,hβ,hα,by simp⟩)).elim
private abbrev cX (α β:Fin 4→F):F:=α 0*β 3+α 3*β 0-α 1*β 2-α 2*β 1
private theorem dtx (a b:F):dt (a•α+b•β)=a^2*dt α+a*b*cX α β+b^2*dt β:=by
 simp[dt,cX];ring
private theorem dtt (k:Fin 4):dt (tab x α β k)=dt α+cX α β*((x 0+x 1+x 2+x 3)-x k)+
 dt β*((x 0+x 1+x 2+x 3)-x k)^2:=by
 rw[tab,show α+((x 0+x 1+x 2+x 3)-x k)•β=(1:F)•α+((x 0+x 1+x 2+x 3)-x k)•β by simp,dtx]
 ring
private theorem n24 (hx:Function.Injective x):ndt0 x α β≤2∨ndt0 x α β=4:=by
 classical
 by_cases hc:dt α=0∧cX α β=0∧dt β=0
 ·right;unfold ndt0
  rw[Finset.eq_univ_of_forall fun k=>mem_filter.mpr ⟨mem_univ k,by
  rw[dtt,hc.1,hc.2.1,hc.2.2];ring⟩];simp
 ·left;unfold ndt0
  refine (Finset.card_le_card_of_injOn (fun k=>(x 0+x 1+x 2+x 3)-x k) ?_ ?_).trans
   (card_quad_roots_le (c0 := dt α) (c1 := cX α β) (c2 := dt β) hc)
  ·intro k hk
   simp only[mem_coe,mem_filter,mem_univ,true_and]at hk ⊢
   rw[←dtt];exact hk
  ·intro k _ l _ hkl
   by_contra hne;exact tau_ne hx hne hkl
private theorem dt4 (hx:Function.Injective x) (h4:ndt0 x α β=4):∀a b:F,dt (a•α+b•β)=0:=by
 classical
 have hf:(univ.filter fun k:Fin 4=>dt (tab x α β k)=0)=univ:=
  Finset.eq_univ_of_card _ (by unfold ndt0 at h4;rw[h4];simp)
 have hall:∀k:Fin 4,dt (tab x α β k)=0:=by
  intro k;have hk:=mem_univ k;rw[←hf]at hk;exact (mem_filter.mp hk).2
 obtain ⟨h2,h1,h0⟩:=three_roots (tau_ne hx (show (0:Fin 4)≠1 by decide))
  (tau_ne hx (show (0:Fin 4)≠2 by decide)) (tau_ne hx (show (1:Fin 4)≠2 by decide))
  ((dtt 0).symm.trans (hall 0)) ((dtt 1).symm.trans (hall 1)) ((dtt 2).symm.trans (hall 2))
 intro a b;rw[dtx,h0,h1,h2];ring
private theorem resA (hA:∀(F:Type)[Field F][Fintype F][DecidableEq F](x α β:Fin 4→F),
 Function.Injective x→(∀a b:F,a•α+b•β=0→a=0∧b=0)→4≤Fintype.card F→
 (∀a b:F,dt (a•α+b•β)=0)→(Gq (Fintype.card F):ℤ)+(4*(Fintype.card F:ℤ)^4-
 7*(Fintype.card F:ℤ)^2+5*(Fintype.card F:ℤ))≤∑θ:F×F,(#(goodUnion x α β θ):ℤ)):
 ∀(F:Type)[Field F][Fintype F][DecidableEq F](ι:Type)[Fintype ι](domain:ι↪F),
 Fintype.card ι=4→4≤Fintype.card F→ReedSolomon.foldingMcaError domain 2 1 2=
 ENNReal.ofReal (((Fintype.card F:ℝ)^6-((Fintype.card F:ℝ)^3+(Fintype.card F:ℝ)*
 ((Fintype.card F:ℝ)-1)^2+6*(Fintype.card F:ℝ)*((Fintype.card F:ℝ)-1)^2*
 ((Fintype.card F:ℝ)-2)))/(Fintype.card F:ℝ)^6):=
 result_of_h4 (by
  intro F _ _ _ x hx hq α β hdep
  have hI:Ind α β:=iNd hdep
  obtain hd|hd:=n24 (α := α) (β := β) hx
  ·exact assembly_BC hx hI hd hq (fun θ h4 h0=>q4C (θ := θ) hx hI h4 h0)
    (fun θ h4 _ hc _=>q4B (θ := θ) hx hI h4 hc)
    (fun θ h4 hd _ _ _ hr=>q4D (θ := θ) hx hI h4 hd hr)
  ·have h:=hA F x α β hx hI hq (dt4 hx hd)
   have hq':(4:ℤ)≤(Fintype.card F:ℤ):=by exact_mod_cast hq
   have hm:(0:ℤ)≤4*(Fintype.card F:ℤ)^4-7*(Fintype.card F:ℤ)^2+5*(Fintype.card F:ℤ):=by
    nlinarith[sq_nonneg ((Fintype.card F:ℤ)^2-16),sq_nonneg ((Fintype.card F:ℤ)-4),hq']
   have h':((Gq (Fintype.card F):ℕ):ℤ)≤((∑θ:F×F,#(goodUnion x α β θ):ℕ):ℤ):=by
    push_cast;linarith
   exact_mod_cast h')
