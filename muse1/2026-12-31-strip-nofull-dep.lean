import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.EqualDegree
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open Finset Polynomial Matrix
local notation "fc" => Fintype.card
local notation "nd" => natDegree
local notation "FS" => Finset
local notation "pas" => ReedSolomon.polynomialAgreementSet
macro "ex" t:term : tactic => `(tactic| exact $t)
macro "rf" t:term : tactic => `(tactic| refine $t)
macro "ap" t:term : tactic => `(tactic| apply $t)
macro "it" ids:(colGt ident)* : tactic => `(tactic| intro $ids*)
macro "om" : tactic => `(tactic| omega)
namespace StripDichotomy
variable {F:Type*} [Field F] [DecidableEq F]
def ML (D:FS F) (d e:ℕ) (f g:F→F):Prop:=
 (∀ T:F,∃ P:F[X],P.natDegree=d∧(D.filter (fun x => f x+T*g x≠P.eval x)).card≤e) ∧
  ∃ P:F[X],P.natDegree=d∧(D.filter (fun x => g x≠P.eval x)).card≤e
noncomputable def oM (D:FS F):F[X]:=∏ y∈D,(X-C y)
noncomputable def wT (D:FS F) (x:F):F:=((derivative (oM D)).eval x)⁻¹
noncomputable def mO (D:FS F) (w:F→F) (j:ℕ):F:=
 ∑ x∈D,wT D x*w x*x ^ j
lemma dO {D:FS F} {x:F} (hx:x∈D) :
  (derivative (oM D)).eval x=∏ y∈D.erase x,(x-y):=by
 rw [oM,derivative_prod_finset,eval_finsetSum]
 rw [sum_eq_single x]
 ·rw [eval_mul,derivative_X_sub_C,eval_one,mul_one,eval_prod]
  ap prod_congr rfl
  it y h_
  simp
 ·it y hy hyx
  rw [eval_mul,eval_prod]
  rf mul_eq_zero_of_left ?_ _
  rf prod_eq_zero (i:=x) ?_ ?_
  ·ex mem_erase.mpr ⟨Ne.symm hyx,hx⟩
  ·simp
 ·it h
  ex absurd hx h
lemma wP {D:FS F} {x:F} (hx:x∈D) :
  wT D x=(∏ y∈D.erase x,(x-y))⁻¹:=by
 rw [wT,dO hx]
lemma wN {D:FS F} {x:F} (hx:x∈D) :
  wT D x≠0:=by
 rw [wP hx]
 rf inv_ne_zero (prod_ne_zero_iff.mpr ?_)
 it y hy
 have hyx:y≠x:=(mem_erase.mp hy).1
 ex sub_ne_zero.mpr (Ne.symm hyx)
noncomputable def bA (D:FS F) (z:F):F[X]:=
 C (wT D z)*∏ y∈D.erase z,(X-C y)
lemma bS {D:FS F} {z:F} (hz:z∈D) :
  (bA D z).eval z=1:=by
 rw [bA,eval_mul,eval_C,eval_prod,wP hz]
 simp only [eval_sub,eval_X,eval_C]
 rw [inv_mul_cancel₀]
 rf prod_ne_zero_iff.mpr ?_
 it y hy
 have hyz:y≠z:=(mem_erase.mp hy).1
 ex sub_ne_zero.mpr (Ne.symm hyz)
lemma bN {D:FS F} {z x:F} (hx:x∈D)
  (hxz:x≠z):(bA D z).eval x=0:=by
 rw [bA,eval_mul,eval_prod]
 rf mul_eq_zero_of_right _ ?_
 rf prod_eq_zero (i:=x) ?_ ?_
 ·ex mem_erase.mpr ⟨hxz,hx⟩
 ·simp
lemma dB {D:FS F} {z:F} (hz:z∈D) :
  (bA D z).natDegree≤D.card-1:=by
 rf (natDegree_C_mul_le _ _).trans ?_
 rf (natDegree_prod_le _ _).trans ?_
 have hsum:∑ y∈D.erase z,(X-C y:F[X]).natDegree
  =(D.erase z).card:=by
  rw [sum_eq_card_nsmul (fun y _ => natDegree_X_sub_C y)]
  simp
 rw [hsum,card_erase_of_mem hz]
lemma cB {D:FS F} {z:F} (hz:z∈D) :
  (bA D z).coeff (D.card-1)=wT D z:=by
 have hmonic:(∏ y∈D.erase z,(X-C y:F[X])).Monic:=
  monic_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)
 have hdeg:(∏ y∈D.erase z,(X-C y:F[X])).natDegree
  =D.card-1:=by
  rw [natDegree_prod _ _ (fun y _ => (monic_X_sub_C y).ne_zero)]
  simp [card_erase_of_mem hz]
 rw [bA,coeff_C_mul,← hdeg,hmonic.coeff_natDegree,mul_one]
lemma eZ {p:F[X]} {S:FS F}
  (hS:∀ x∈S,p.eval x=0) (hdeg:p.natDegree<S.card) :
  p=0:=by
 by_contra hp
 have hsub:S ⊆ p.roots.toFinset:=by
  it x hx
  rw [Multiset.mem_toFinset,mem_roots hp]
  ex hS x hx
 have hcard:=(card_le_card hsub).trans
  ((Multiset.toFinset_card_le p.roots).trans (card_roots' p))
 om
lemma sW {D:FS F} (hD:0<D.card)
  {Q:F[X]} (hQ:Q.natDegree<D.card) :
  ∑ x∈D,wT D x*Q.eval x=Q.coeff (D.card-1):=by
 have hdecomp:Q=∑ z∈D,C (Q.eval z)*bA D z:=by
  have hroots:∀ x∈D,(Q-∑ z∈D,C (Q.eval z)*bA D z).eval x=0:=by
   it x hx
   rw [eval_sub,eval_finsetSum,sum_eq_single x]
   ·rw [eval_mul,eval_C,bS hx,mul_one,sub_self]
   ·it z hz hzx
    rw [eval_mul,bN hx (Ne.symm hzx),mul_zero]
   ·it h
    ex absurd hx h
  have hdeg:(Q-∑ z∈D,C (Q.eval z)*bA D z).natDegree
   <D.card:=by
   rf lt_of_le_of_lt (natDegree_sub_le _ _) ?_
   rf max_lt hQ ?_
   rf lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le _ _ (fun z hz =>
     (natDegree_C_mul_le _ _).trans (dB hz))) ?_
   om
  have hzero:=eZ hroots hdeg
  ex eq_of_sub_eq_zero hzero
 conv_rhs => rw [hdecomp]
 rw [finsetSum_coeff]
 ap sum_congr rfl
 it z hz
 rw [coeff_C_mul,cB hz,mul_comm]
lemma mZ {D:FS F} {d j:ℕ} {P:F[X]}
  (hP:P.natDegree≤d) (hj:d+j+1<D.card) :
  mO D (fun x => P.eval x) j=0:=by
 have hcard:0<D.card:=by om
 have hQdeg:(P*X ^ j).natDegree<D.card:=by
  rf lt_of_le_of_lt
   (natDegree_mul_le.trans (add_le_add hP (natDegree_X_pow_le j))) ?_
  om
 have hcoeff:(P*X ^ j).coeff (D.card-1)=0:=by
  rf coeff_eq_zero_of_natDegree_lt ?_
  rf lt_of_le_of_lt
   (natDegree_mul_le.trans (add_le_add hP (natDegree_X_pow_le j))) ?_
  om
 have hsum:mO D (fun x => P.eval x) j
  =(P*X ^ j).coeff (D.card-1):=by
  rw [mO,← sW hcard hQdeg]
  ap sum_congr rfl
  it x h_
  rw [eval_mul,eval_pow,eval_X]
  ring
 rw [hsum,hcoeff]
lemma mS {D E:FS F} {d j:ℕ} {P:F[X]}
  {w:F→F} (hP:P.natDegree≤d) (hj:d+j+1<D.card)
  (hED:E ⊆ D)
  (hE:∀ x∈D,x∉E→w x=P.eval x) :
  mO D w j
  =∑ x∈E,wT D x*(w x-P.eval x)*x ^ j:=by
 have hsplit:mO D w j
  =mO D (fun x => P.eval x) j
   +∑ x∈D,wT D x*(w x-P.eval x)*x ^ j:=by
  rw [mO,mO,← sum_add_distrib]
  ap sum_congr rfl
  it x h_
  ring
 rw [hsplit,mZ hP hj,zero_add]
 rf (sum_subset hED ?_).symm
 it x hxD hxE
 rw [hE x hxD hxE,sub_self,mul_zero,zero_mul]
noncomputable def hK (D:FS F) (e:ℕ) (w:F→F) :
  Matrix (Fin e) (Fin (e+1)) F:=of fun i j => mO D w (i.val+j.val)
noncomputable def mI (D:FS F) (e:ℕ) (w:F→F)
  (j:ℕ):F:=if h:j≤e then
  (-1) ^ j*(of fun i k =>
   hK D e w i (Fin.succAbove ⟨j,Nat.lt_succ_of_le h⟩ k)).det
 else 0
noncomputable def lP (D:FS F) (e:ℕ) (w:F→F) :
  F[X]:=∑ j∈range (e+1),C (mI D e w j)*X ^ j
omit [DecidableEq F] in
lemma cL {D:FS F} {e:ℕ} {w:F→F}
  {j:ℕ} (hj:j≤e) :
  (lP D e w).coeff j=mI D e w j:=by
 rw [lP,finsetSum_coeff,sum_eq_single j]
 ·simp
 ·it k h_ hkj
  simp [Ne.symm hkj]
 ·it h
  ex absurd (mem_range.mpr (Nat.lt_succ_of_le hj)) h
omit [DecidableEq F] in
lemma dL (D:FS F) (e:ℕ) (w:F→F) :
  (lP D e w).natDegree≤e:=by
 rf natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
 rf (natDegree_C_mul_le _ _).trans ?_
 ex (natDegree_X_pow_le j).trans
  (Nat.le_of_lt_succ (mem_range.mp hj))
omit [DecidableEq F] in
lemma eL (D:FS F) (e:ℕ) (w:F→F) (x:F) :
  (lP D e w).eval x
  =∑ j∈range (e+1),mI D e w j*x ^ j:=by
 rw [lP,eval_finsetSum]
 ap sum_congr rfl
 it j h_
 simp [eval_mul,eval_pow]
omit [DecidableEq F] in
lemma sM (D:FS F) (e:ℕ) (w:F→F)
  (i:Fin e) :
  ∑ j∈range (e+1),mO D w (i.val+j)*mI D e w j=0:=by
 classical
 set A:Matrix (Fin (e+1)) (Fin (e+1)) F:=
  of (Fin.cons (fun j => mO D w (i.val+j.val))
   (fun r j => mO D w (r.val+j.val))) with hA
 have hdet0:A.det=0:=by
  rf det_zero_of_row_eq
   (show (0:Fin (e+1))≠Fin.succ i from fun h => Fin.succ_ne_zero i h.symm) ?_
  funext j
  simp [hA]
 have hexp:=det_succ_row_zero A
 rw [hdet0] at hexp
 rw [← Fin.sum_univ_eq_sum_range
  (fun j => mO D w (i.val+j)*mI D e w j) (e+1)]
 conv_rhs => rw [hexp]
 ap sum_congr rfl
 it j h_
 have hj:j.val≤e:=Nat.le_of_lt_succ j.isLt
 have hminor:(A.submatrix Fin.succ j.succAbove)
  =of fun r k => hK D e w r (j.succAbove k):=by
  ext r k
  simp [hA,hK,submatrix]
 rw [hminor]
 simp only [hA,of_apply,Fin.cons_zero]
 rw [mI,dite_eq_left hj]
 ring
lemma lV
  {D E:FS F} {d e:ℕ} {P:F[X]} {w:F→F}
  (hde:d+2*e<D.card) (hP:P.natDegree≤d)
  (hED:E ⊆ D)
  (hEoff:∀ x∈D,x∉E→w x=P.eval x)
  (h10:E.card≤e)
  {z:F} (hzE:z∈E) (hzerr:w z≠P.eval z) :
  (lP D e w).eval z=0:=by
 classical
 have hmoment:∀ i:Fin e,∑ x∈E,(wT D x*(w x-P.eval x)
   *(lP D e w).eval x)*x ^ i.val=0:=by
  it i
  have hker:=sM D e w i
  have hterm:∀ j∈range (e+1),mO D w (i.val+j)*mI D e w j
    =∑ x∈E,(wT D x*(w x-P.eval x)
      *x ^ (i.val+j))*mI D e w j:=by
   it j hj
   have hjle:j≤e:=Nat.le_of_lt_succ (mem_range.mp hj)
   rw [mS hP (by
    have hi:i.val<e:=i.isLt
    omega) hED hEoff,sum_mul]
  rw [sum_congr rfl hterm,sum_comm] at hker
  rw [← hker]
  ap sum_congr rfl
  it x h_
  rw [eL,mul_sum,sum_mul]
  ap sum_congr rfl
  it j h_
  rw [pow_add]
  ring
 have hzD:z∈D:=hED hzE
 have hbasisdeg:(bA E z).natDegree<e:=by
  have h1:1≤E.card:=card_pos.mpr ⟨z,hzE⟩
  ex lt_of_le_of_lt (dB hzE) (by omega)
 have hν:wT D z*(w z-P.eval z)
  *(lP D e w).eval z=0:=by
  have h1:wT D z*(w z-P.eval z)
    *(lP D e w).eval z
   =∑ x∈E,(wT D x*(w x-P.eval x)
     *(lP D e w).eval x)*(bA E z).eval x:=by
   rw [sum_eq_single z]
   ·rw [bS hzE,mul_one]
   ·it x hxE hxz
    rw [bN hxE hxz,mul_zero]
   ·it h
    ex absurd hzE h
  rw [h1]
  have hexpand:∀ x:F,(bA E z).eval x
   =∑ i∈range e,(bA E z).coeff i*x ^ i:=
   fun x => eval_eq_sum_range' hbasisdeg x
  rw [sum_congr rfl (fun x _ => by rw [hexpand x])]
  simp_rw [mul_sum]
  rw [sum_comm]
  rf sum_eq_zero (fun i hi => ?_)
  have hi':i<e:=mem_range.mp hi
  have h2:=hmoment ⟨i,hi'⟩
  have hfactor:(∑ x∈E,(wT D x*(w x-P.eval x)
    *(lP D e w).eval x)
    *((bA E z).coeff i*x ^ i))
   =(bA E z).coeff i
    *∑ x∈E,(wT D x*(w x-P.eval x)
      *(lP D e w).eval x)*x ^ i:=by
   rw [mul_sum]
   ap sum_congr rfl
   it x h_
   ring
  rw [hfactor,h2,mul_zero]
 rcases mul_eq_zero.mp hν with h | h
 ·rcases mul_eq_zero.mp h with h | h
  ·ex absurd h (wN hzD)
  ·ex absurd (sub_eq_zero.mp h) hzerr
 ·ex h
lemma lZ
  {D E:FS F} {d e:ℕ} {P:F[X]} {w:F→F}
  (hde:d+2*e<D.card) (hP:P.natDegree≤d)
  (hED:E ⊆ D)
  (hEoff:∀ x∈D,x∉E→w x=P.eval x)
  (h10:E.card<e) :
  lP D e w=0:=by
 classical
 have hminor:∀ j:ℕ,mI D e w j=0:=by
  it j
  by_cases hj:j≤e
  ·
   set Amat:Matrix (Fin e) E F:=of fun i x => x.val ^ i.val with hAmat
   set Bmat:Matrix E (Fin e) F:=of fun x k => wT D x.val
    *(w x.val-P.eval x.val)
    *x.val ^ (Fin.succAbove ⟨j,Nat.lt_succ_of_le hj⟩ k).val with hBmat
   have hfact:(of fun i k =>
      hK D e w i (Fin.succAbove ⟨j,Nat.lt_succ_of_le hj⟩ k))
    =Amat*Bmat:=by
    ext i k
    have hsucc:(Fin.succAbove ⟨j,Nat.lt_succ_of_le hj⟩ k).val≤e:=
     Nat.le_of_lt_succ (Fin.succAbove ⟨j,Nat.lt_succ_of_le hj⟩ k).isLt
    have hi:i.val<e:=i.isLt
    simp only [of_apply,hK,Matrix.mul_apply,hAmat,hBmat]
    rw [mS hP (by omega) hED hEoff,← sum_coe_sort]
    ap sum_congr rfl
    it x h_
    rw [pow_add]
    ring
   have hker:LinearMap.ker Bmat.mulVecLin≠⊥:=by
    rf LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card,
     Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_coe]
    ex h10
   obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
   have hvB:Bmat *ᵥ v=0:=by
    have h:=LinearMap.mem_ker.mp hv
    simpa using h
   have hdet:(of fun i k =>
     hK D e w i (Fin.succAbove ⟨j,Nat.lt_succ_of_le hj⟩ k)).det=0:=by
    rf exists_mulVec_eq_zero_iff.mp ⟨v,hv0,?_⟩
    rw [hfact,← mulVec_mulVec,hvB,mulVec_zero]
   rw [mI,dite_eq_left hj,hdet,mul_zero]
  ·rw [mI,dite_eq_right hj]
 rw [lP]
 rf sum_eq_zero (fun j _ => ?_)
 rw [hminor j]
 simp
noncomputable def hS (D:FS F) (e:ℕ) (w:F→F) :
  Matrix (Fin e) (Fin e) F:=of fun i j => mO D w (i.val+j.val)
omit [DecidableEq F] in
lemma mE (D:FS F) (e:ℕ) (w:F→F) :
  mI D e w e=(-1) ^ e*(hS D e w).det:=by
 classical
 rw [mI,dite_eq_left le_rfl]
 congr 1
 ap congrArg det
 ext i k
 have hval:(Fin.succAbove (⟨e,Nat.lt_succ_self e⟩:Fin (e+1)) k).val
  =k.val:=by
  rw [Fin.succAbove_of_castSucc_lt _ _ (by ex k.isLt)]
  rfl
 simp [hK,hS,hval]
lemma dN
  {D E:FS F} {d e:ℕ} {P:F[X]} {w:F→F}
  (hde:d+2*e<D.card) (hP:P.natDegree≤d)
  (hED:E ⊆ D)
  (hEoff:∀ x∈D,x∉E→w x=P.eval x)
  (herr:∀ x∈E,w x≠P.eval x)
  (h10:E.card=e) :
  (hS D e w).det≠0:=by
 classical
 set φ:E ≃ Fin e:=E.equivFin.trans (finCongr h10) with hφ
 set enum:Fin e→F:=fun r => (φ.symm r).val with henum
 have henum_mem:∀ r,enum r∈E:=fun r => (φ.symm r).property
 have henum_inj:Function.Injective enum:=by
  it r s hrs
  have h:φ.symm r=φ.symm s:=Subtype.ext hrs
  ex φ.symm.injective h
 set μ:F→F:=fun x => wT D x*(w x-P.eval x) with hμ
 have hμne:∀ r,μ (enum r)≠0:=by
  it r
  rf mul_ne_zero (wN (hED (henum_mem r))) ?_
  ex sub_ne_zero.mpr (herr _ (henum_mem r))
 set V:Matrix (Fin e) (Fin e) F:=of fun r i => enum r ^ i.val with hV
 have hfact:hS D e w
  =Vᵀ*diagonal (fun r => μ (enum r))*V:=by
  ext i j
  have hi:i.val<e:=i.isLt
  have hj:j.val<e:=j.isLt
  simp only [hS,of_apply]
  rw [mS hP (by omega) hED hEoff]
  have hsum:∑ x∈E,wT D x*(w x-P.eval x)
    *x ^ (i.val+j.val)
   =∑ r:Fin e,μ (enum r)*enum r ^ (i.val+j.val):=by
   rw [← sum_coe_sort E
    (fun x => wT D x*(w x-P.eval x)*x ^ (i.val+j.val))]
   ex (Equiv.sum_comp φ.symm
    (fun x:E => wT D x.val*(w x.val-P.eval x.val)
    *x.val ^ (i.val+j.val))).symm
  rw [hsum]
  simp only [Matrix.mul_apply,transpose_apply,
   diagonal_apply,hV,of_apply]
  ap sum_congr rfl
  it r h_
  rw [sum_eq_single r]
  ·simp only [ite_true]
   rw [pow_add]
   ring
  ·it s h_ hsr
   simp [hsr]
  ·it h
   ex absurd (mem_univ r) h
 have hVdet:V.det≠0:=by
  it hdet
  obtain ⟨a,ha0,ha⟩:=exists_mulVec_eq_zero_iff.mpr hdet
  by_cases he:e=0
  ·subst he
   ex ha0 (funext fun i => (Nat.not_lt_zero i.val i.isLt).elim)
  set Q:F[X]:=∑ i:Fin e,C (a i)*X ^ i.val with hQ
  have hQdeg:Q.natDegree<e:=by
   rf lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le (n:=e-1) _ _ (fun i _ =>
     (natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le i.val).trans
       (Nat.le_pred_of_lt i.isLt)))) ?_
   om
  have h14:∀ r:Fin e,Q.eval (enum r)=0:=by
   it r
   have h:=congrFun ha r
   simp only [mulVec,dotProduct,hV,of_apply,Pi.zero_apply] at h
   rw [hQ,eval_finsetSum]
   rw [← h]
   ap sum_congr rfl
   it i h_
   simp only [eval_mul,eval_C,eval_pow,eval_X]
   ring
  have hQ0:Q=0:=by
   rf eZ
    (S:=univ.image enum) ?_ ?_
   ·it x hx
    obtain ⟨r,_,rfl⟩:=mem_image.mp hx
    ex h14 r
   ·rw [card_image_of_injective _ henum_inj,card_univ,Fintype.card_fin]
    ex hQdeg
  rf ha0 (funext fun i => ?_)
  have hcoeff:Q.coeff i.val=a i:=by
   rw [hQ,finsetSum_coeff,sum_eq_single i]
   ·simp
   ·it k h_ hki
    have hval:k.val≠i.val:=fun h => hki (Fin.ext h)
    rw [coeff_C_mul]
    simp [coeff_X_pow,Ne.symm hval]
   ·it h
    ex absurd (mem_univ i) h
  rw [hQ0] at hcoeff
  simpa using hcoeff.symm
 rw [hfact,det_mul,det_mul,det_transpose,det_diagonal]
 rf mul_ne_zero (mul_ne_zero hVdet ?_) hVdet
 ex prod_ne_zero_iff.mpr (fun r _ => hμne r)
lemma cD {p:F[X]} (hp:p≠0)
  {S:FS F} (hS:∀ x∈S,p.eval x=0) :
  S.card≤p.natDegree:=by
 have hsub:S ⊆ p.roots.toFinset:=by
  it x hx
  rw [Multiset.mem_toFinset,mem_roots hp]
  ex hS x hx
 ex (card_le_card hsub).trans
  ((Multiset.toFinset_card_le p.roots).trans (card_roots' p))
lemma lN
  {D E:FS F} {d e:ℕ} {P:F[X]} {w:F→F}
  (hde:d+2*e<D.card) (hP:P.natDegree≤d)
  (hED:E ⊆ D)
  (hEoff:∀ x∈D,x∉E→w x=P.eval x)
  (herr:∀ x∈E,w x≠P.eval x)
  (h10:E.card=e) :
  lP D e w≠0:=by
 it hzero
 have hcoeff:=cL (D:=D) (e:=e) (w:=w)
  (j:=e) le_rfl
 rw [hzero] at hcoeff
 simp only [coeff_zero] at hcoeff
 rw [mE] at hcoeff
 have hdet:=dN hde hP hED hEoff herr h10
 ex hdet (by
  rcases mul_eq_zero.mp hcoeff.symm with h | h
  ·ex absurd h (pow_ne_zero e (by norm_num))
  ·ex h)
lemma lR
  {D E:FS F} {d e:ℕ} {P:F[X]} {w:F→F}
  (hde:d+2*e<D.card) (hP:P.natDegree≤d)
  (hED:E ⊆ D)
  (hEoff:∀ x∈D,x∉E→w x=P.eval x)
  (herr:∀ x∈E,w x≠P.eval x)
  (h10:E.card=e)
  {x:F} (hxD:x∈D) :
  (lP D e w).eval x=0↔x∈E:=by
 constructor
 ·it hx0
  by_contra hxE
  have hroots:∀ y∈insert x E,(lP D e w).eval y=0:=by
   it y hy
   rcases mem_insert.mp hy with rfl | hyE
   ·ex hx0
   ·ex lV hde hP hED hEoff
     (le_of_eq h10) hyE (herr y hyE)
  have hcard:=cD
   (lN hde hP hED hEoff herr h10)
   hroots
  rw [card_insert_of_notMem hxE,h10] at hcard
  have hdeg:=dL D e w
  om
 ·it hxE
  ex lV hde hP hED hEoff
   (le_of_eq h10) hxE (herr x hxE)
noncomputable def eN (D:FS F) (f g:F→F) (k:ℕ) :
  F[X]:=C (mO D f k)+C (mO D g k)*X
omit [DecidableEq F] in
lemma dE (D:FS F) (f g:F→F) (k:ℕ) :
  (eN D f g k).natDegree≤1:=by
 rf (natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·ex by simp
 ·rf (natDegree_C_mul_le _ _).trans ?_
  simp
omit [DecidableEq F] in
lemma cE (D:FS F) (f g:F→F) (k:ℕ) :
  (eN D f g k).coeff 1=mO D g k:=by
 simp [eN]
omit [DecidableEq F] in
lemma mL (D:FS F) (f g:F→F) (T:F) (k:ℕ) :
  mO D (fun x => f x+T*g x) k
  =mO D f k+T*mO D g k:=by
 rw [mO,mO,mO,mul_sum,← sum_add_distrib]
 ap sum_congr rfl
 it x h_
 ring
omit [DecidableEq F] in
lemma eE (D:FS F) (f g:F→F) (T:F) (k:ℕ) :
  (eN D f g k).eval T
  =mO D (fun x => f x+T*g x) k:=by
 rw [mL]
 simp only [eN,eval_add,eval_mul,eval_C,eval_X]
 ring
noncomputable def mP (D:FS F) (e:ℕ) (f g:F→F)
  (j:ℕ):F[X]:=if h:j≤e then
  (-1) ^ j*(of fun i k =>
   eN D f g (i.val+(Fin.succAbove ⟨j,Nat.lt_succ_of_le h⟩ k).val)).det
 else 0
noncomputable def pO (D:FS F) (e:ℕ) (f g:F→F) (x:F) :
  F[X]:=∑ j∈range (e+1),C (x ^ j)*mP D e f g j
omit [DecidableEq F] in
lemma dD {ι:Type*} [Fintype ι]
  [DecidableEq ι] {A:Matrix ι ι F[X]}
  (hA:∀ i j,(A i j).natDegree≤1) :
  A.det.natDegree≤fc ι:=by
 rw [det_apply']
 rf natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
 rf (natDegree_mul_le).trans ?_
 rf (add_le_add ?_ ?_).trans_eq (zero_add _)
 ·simp
 ·rf (natDegree_prod_le _ _).trans ?_
  calc ∑ i:ι,(A (σ i) i).natDegree
   ≤∑ _i:ι,1:=sum_le_sum (fun i _ => hA (σ i) i)
   _=fc ι:=by simp
omit [DecidableEq F] in
lemma cT {ι:Type*} [Fintype ι] [DecidableEq ι]
  {A:Matrix ι ι F[X]}
  (hA:∀ i j,(A i j).natDegree≤1) :
  A.det.coeff (fc ι)
  =(of fun i j => (A i j).coeff 1).det:=by
 rw [det_apply',det_apply',finsetSum_coeff]
 ap sum_congr rfl
 it σ h_
 rw [coeff_intCast_mul]
 have hprod:=coeff_prod_of_natDegree_le univ
  (fun i => A (σ i) i) 1 (fun i _ => hA (σ i) i)
 simp only [card_univ,mul_one] at hprod
 rw [hprod]
 simp [of_apply]
omit [DecidableEq F] in
lemma dM (D:FS F) (e:ℕ) (f g:F→F)
  (j:ℕ):(mP D e f g j).natDegree≤e:=by
 by_cases hj:j≤e
 ·rw [mP,dite_eq_left hj]
  rf (natDegree_mul_le).trans ?_
  rf (add_le_add ?_ ?_).trans_eq (zero_add e)
  ·simp
  ·have h:=dD
    (A:=of fun i k =>
     eN D f g (i.val+(Fin.succAbove ⟨j,Nat.lt_succ_of_le hj⟩ k).val))
    (fun i k => dE D f g _)
   rwa [Fintype.card_fin] at h
 ·rw [mP,dite_eq_right hj]
  simp
omit [DecidableEq F] in
lemma dP (D:FS F) (e:ℕ) (f g:F→F) (x:F) :
  (pO D e f g x).natDegree≤e:=by
 rf natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
 ex (natDegree_C_mul_le _ _).trans
  (dM D e f g j)
omit [DecidableEq F] in
lemma eM (D:FS F) (e:ℕ) (f g:F→F)
  (T:F) (j:ℕ) :
  (mP D e f g j).eval T
  =mI D e (fun x => f x+T*g x) j:=by
 classical
 by_cases hj:j≤e
 ·rw [mP,dite_eq_left hj,mI,dite_eq_left hj,eval_mul,eval_pow,eval_neg,eval_one]
  congr 1
  have hmap:(of fun i k =>
     eN D f g (i.val+(Fin.succAbove ⟨j,Nat.lt_succ_of_le hj⟩ k).val)).map
     (evalRingHom T)
   =of fun i k =>
     hK D e (fun x => f x+T*g x) i
      (Fin.succAbove ⟨j,Nat.lt_succ_of_le hj⟩ k):=by
   ext i k
   simp only [map_apply,of_apply,hK]
   show (eN D f g _).eval T=_
   rw [eE]
  change (evalRingHom T) _=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hmap]
 ·rw [mP,dite_eq_right hj,mI,dite_eq_right hj]
  simp
omit [DecidableEq F] in
lemma cM (D:FS F) (e:ℕ) (f g:F→F)
  (j:ℕ) :
  (mP D e f g j).coeff e=mI D e g j:=by
 classical
 by_cases hj:j≤e
 ·rw [mP,dite_eq_left hj,mI,dite_eq_left hj]
  have hsign:((-1:F[X]) ^ j)=C ((-1:F) ^ j):=by
   rw [C_pow]
   simp
  rw [hsign,coeff_C_mul]
  congr 1
  have h:=cT
   (A:=of fun i k =>
    eN D f g (i.val+(Fin.succAbove ⟨j,Nat.lt_succ_of_le hj⟩ k).val))
   (fun i k => dE D f g _)
  rw [Fintype.card_fin] at h
  rw [h]
  ap congrArg det
  ext i k
  simp only [of_apply,hK]
  rw [cE]
 ·rw [mP,dite_eq_right hj,mI,dite_eq_right hj]
  simp
omit [DecidableEq F] in
lemma cP (D:FS F) (e:ℕ) (f g:F→F) (x:F)
  (m:ℕ) :
  (pO D e f g x).coeff m
  =∑ j∈range (e+1),x ^ j*(mP D e f g j).coeff m:=by
 rw [pO,finsetSum_coeff]
 ap sum_congr rfl
 it j h_
 rw [coeff_C_mul]
omit [DecidableEq F] in
lemma cQ (D:FS F) (e:ℕ) (f g:F→F) (x:F) :
  (pO D e f g x).coeff e=(lP D e g).eval x:=by
 rw [cP,eL]
 ap sum_congr rfl
 it j h_
 rw [cM]
 ring
omit [DecidableEq F] in
lemma eP (D:FS F) (e:ℕ) (f g:F→F) (x T:F) :
  (pO D e f g x).eval T
  =(lP D e (fun y => f y+T*g y)).eval x:=by
 rw [pO,eval_finsetSum,eL]
 ap sum_congr rfl
 it j h_
 rw [eval_mul,eval_C,eM]
 ring
theorem lE {D:FS F} {d e:ℕ} {f g:F→F}
  {E:F→FS F} {Eg:FS F}
  (hde:d+2*e<D.card)
  (hclose:∀ T:F,∃ P:F[X],P.natDegree=d ∧
   E T=D.filter (fun x => f x+T*g x≠P.eval x)∧(E T).card≤e)
  (hendpoint:∃ Pg:F[X],Pg.natDegree=d ∧
   Eg=D.filter (fun x => g x≠Pg.eval x)∧Eg.card=e) :
  ∃ p:F→F[X],(∀ x,(p x).natDegree≤e)∧(∀ x∈Eg,(p x).natDegree≤e-1) ∧
   (∀ z∈D,p z=0→z∈Eg)∧(∀ x∈D,x∉Eg→p x≠0) ∧
   (∀ T:F,(E T).card=e→∀ x∈D,(p x).eval T=0↔x∈E T) ∧
   (∀ T:F,∀ x∈E T,(p x).eval T=0) ∧
   (∀ T:F,(E T).card<e→∀ x,(p x).eval T=0):=by
 obtain ⟨Pg,h13,h12,h6⟩:=hendpoint
 have hsupp:∀ (w:F→F) (P:F[X]) (S:FS F),S=D.filter (fun x => w x≠P.eval x) →
   S ⊆ D∧(∀ x∈D,x∉S→w x=P.eval x)∧(∀ x∈S,w x≠P.eval x):=by
  it w P S hS
  rf ⟨?_,?_,?_⟩
  ·rw [hS]
   ex filter_subset _ _
  ·it x hxD hxS
   by_contra hne
   ex hxS (by rw [hS]; ex mem_filter.mpr ⟨hxD,hne⟩)
  ·it x hxS
   rw [hS] at hxS
   ex (mem_filter.mp hxS).2
 obtain ⟨hEgD,h17,h9⟩:=hsupp g Pg Eg h12
 have hPg:Pg.natDegree≤d:=le_of_eq h13
 have ha_roots:∀ x∈D,(lP D e g).eval x=0↔x∈Eg:=
  fun x hxD => lR hde hPg hEgD
   h17 h9 h6 hxD
 rf ⟨pO D e f g,fun x => dP D e f g x,?_,?_,?_,?_,?_,?_⟩
 ·
  it x hxEg
  have hxD:x∈D:=hEgD hxEg
  have hcoeff:(pO D e f g x).coeff e=0:=by
   rw [cQ]
   ex (ha_roots x hxD).mpr hxEg
  rw [natDegree_le_iff_coeff_eq_zero]
  it m hm
  rcases (by omega:m=e∨e<m) with rfl | hm'
  ·ex hcoeff
  ·ex coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (dP D e f g x) hm')
 ·
  it z hzD hz
  have hcoeff:(pO D e f g z).coeff e=0:=by
   rw [hz]
   simp
  rw [cQ] at hcoeff
  ex (ha_roots z hzD).mp hcoeff
 ·
  it x hxD hxEg hzero
  have hcoeff:(pO D e f g x).coeff e=0:=by
   rw [hzero]
   simp
  rw [cQ] at hcoeff
  ex hxEg ((ha_roots x hxD).mp hcoeff)
 ·
  it T hcard x hxD
  obtain ⟨P,hPdeg,hEdef,_⟩:=hclose T
  obtain ⟨hED,hEoff,herr⟩:=hsupp (fun y => f y+T*g y) P (E T) hEdef
  rw [eP]
  ex lR hde (le_of_eq hPdeg)
   hED hEoff herr hcard hxD
 ·
  it T x hxE
  obtain ⟨P,hPdeg,hEdef,hcard⟩:=hclose T
  obtain ⟨hED,hEoff,herr⟩:=hsupp (fun y => f y+T*g y) P (E T) hEdef
  rw [eP]
  ex lV hde (le_of_eq hPdeg)
   hED hEoff hcard hxE (herr x hxE)
 ·
  it T hcard x
  obtain ⟨P,hPdeg,hEdef,_⟩:=hclose T
  obtain ⟨hED,hEoff,_⟩:=hsupp (fun y => f y+T*g y) P (E T) hEdef
  rw [eP,lZ hde (le_of_eq hPdeg) hED hEoff
    hcard]
  simp
lemma mK {D:FS F} {d e:ℕ} {w:F→F}
  {c:F} (hc:c≠0)
  (h:∃ P:F[X],P.natDegree=d∧(D.filter (fun x => w x≠P.eval x)).card≤e) :
  ∃ P:F[X],P.natDegree=d∧(D.filter (fun x => c*w x≠P.eval x)).card≤e:=by
 obtain ⟨P,hPdeg,hcard⟩:=h
 rf ⟨C c*P,by rw [natDegree_C_mul hc,hPdeg],?_⟩
 ·have hfilter :
    D.filter (fun x => c*w x≠(C c*P).eval x)
    =D.filter (fun x => w x≠P.eval x):=by
   ap filter_congr
   it x h_
   simp only [eval_mul,eval_C]
   ex ⟨fun h hw => h (by rw [hw]),fun h he => h (mul_left_cancel₀ hc he)⟩
  rw [hfilter]
  ex hcard
omit [Field F] in
lemma fE (D:FS F) (z:F) (q:F→Prop)
  [DecidablePred q] :
  (D.erase z).filter q=(D.filter q).erase z:=by
 ext x
 simp only [mem_filter,mem_erase]
 tauto
lemma cO [Fintype F]
  {D:FS F} {d e:ℕ} {f g:F→F}
  (hd:1≤d) (hde:d+2*(e+1)<D.card)
  (hclose:∀ T:F,∃ P:F[X],P.natDegree=d ∧
   (D.filter (fun x => f x+T*g x≠P.eval x)).card≤e+1)
  (hendpoint:∃ P:F[X],P.natDegree=d ∧
   (D.filter (fun x => g x≠P.eval x)).card=e+1) :
  (∃ z∈D,ML (D.erase z) d e f g∧(D.erase z).card=D.card-1 ∧
   2*e<(D.erase z).card-d)∨(∃ p:F[X],p≠0∧p.natDegree≤e+1 ∧
   ∀ T:F,p.eval T=0)∨(∃ (Eg G B:FS F) (E:F→FS F) (p:F→F[X]),
   Eg ⊆ D∧Eg.card=e+1∧Disjoint G B∧G.card+B.card=fc F ∧
   (∀ T∈G,E T ⊆ D∧(E T).card=e+1)∧(∀ x∈D,p x≠0)∧(∀ x∈D,(p x).natDegree ≤
    if x∈Eg then (e+1)-1 else e+1)∧(∀ T∈G,∀ x∈D,x∈E T→(p x).eval T=0) ∧
   (∀ T∈B,∀ x∈D,(p x).eval T=0)):=by
 classical
 choose P0 h16 h7 using hclose
 set E:F→FS F:=fun T => D.filter (fun x => f x+T*g x≠(P0 T).eval x) with hEdef
 obtain ⟨Pg,h13,h6⟩:=hendpoint
 set Eg:FS F:=D.filter (fun x => g x≠Pg.eval x) with h12
 obtain ⟨p,hpdeg,hcapEg,hZ,hpne,hgood,hvanish,hbad⟩:=lE hde
   (fun T => ⟨P0 T,h16 T,rfl,h7 T⟩)
   ⟨Pg,h13,rfl,h6⟩
 have hEgD:Eg ⊆ D:=filter_subset _ _
 by_cases hZne:∃ z∈D,p z=0
 ·
  obtain ⟨z,hzD,hpz⟩:=hZne
  rf Or.inl ⟨z,hzD,⟨?_,?_⟩,card_erase_of_mem hzD,?_⟩
  ·it T
   rf ⟨P0 T,h16 T,?_⟩
   rw [fE]
   by_cases hcard:(E T).card≤e
   ·ex card_erase_le.trans hcard
   ·have hcardeq:(E T).card=e+1:=by
     have hle:(E T).card≤e+1:=h7 T
     om
    have hzE:z∈E T:=(hgood T hcardeq z hzD).mp (by rw [hpz]; simp)
    rw [card_erase_of_mem hzE,hcardeq]
    om
  ·rf ⟨Pg,h13,?_⟩
   rw [fE,card_erase_of_mem (hZ z hzD hpz),h6]
   om
  ·rw [card_erase_of_mem hzD]
   om
 ·
  push Not at hZne
  set G:FS F:=univ.filter (fun T => (E T).card=e+1) with hGdef
  set B:FS F:=univ.filter (fun T => (E T).card<e+1) with hBdef
  by_cases hG:G=∅
  ·
   rf Or.inr (Or.inl ?_)
   have hex:∃ x∈D,x∉Eg:=by
    by_contra h
    push Not at h
    have hsub:D ⊆ Eg:=fun x hx => h x hx
    have hle:=card_le_card hsub
    rw [h6] at hle
    om
   obtain ⟨x,hxD,hxEg⟩:=hex
   rf ⟨p x,hpne x hxD hxEg,hpdeg x,fun T => ?_⟩
   have hTnot:T∉G:=by rw [hG]; simp
   have hcardlt:(E T).card<e+1:=by
    by_contra hnot
    push Not at hnot
    have hcardeq:(E T).card=e+1:=by
     have hle:(E T).card≤e+1:=h7 T
     om
    ex hTnot (by simp [hGdef,hcardeq])
   ex hbad T hcardlt x
  ·
   rf Or.inr (Or.inr
    ⟨Eg,G,B,E,p,hEgD,h6,?_,?_,?_,hZne,?_,?_,?_⟩)
   ·rw [disjoint_left]
    it T hTG hTB
    simp only [hGdef,hBdef,mem_filter,mem_univ,true_and] at hTG hTB
    om
   ·have hB':B=univ.filter
      (fun T => ¬ (E T).card=e+1):=by
     ext T
     simp only [hBdef,mem_filter,mem_univ,true_and]
     constructor
     ·it hlt heq
      om
     ·it hne
      have hle:(E T).card≤e+1:=h7 T
      om
    rw [hB',card_filter_add_card_filter_not,card_univ]
   ·it T hTG
    simp only [hGdef,mem_filter,mem_univ,true_and] at hTG
    ex ⟨filter_subset _ _,hTG⟩
   ·it x hxD
    by_cases hx:x∈Eg
    ·simp only [hx,ite_true]
     ex hcapEg x hx
    ·simp only [hx,ite_false]
     ex hpdeg x
   ·it T _hTG x _hxD hxE
    ex hvanish T x hxE
   ·it T hTB x _hxD
    simp only [hBdef,mem_filter,mem_univ,true_and] at hTB
    ex hbad T hTB x
theorem lT [Fintype F]
  {D:FS F} {d e:ℕ} {f g:F→F}
  (hd:1≤d) (hde:d+2*(e+1)<D.card)
  (hline:ML D d (e+1) f g) :
  ML D d e f g∨(∃ z∈D,ML (D.erase z) d e f g ∧
   (D.erase z).card=D.card-1∧2*e<(D.erase z).card-d) ∨
  (∃ p:F[X],p≠0∧p.natDegree≤e+1∧∀ T:F,p.eval T=0) ∨
  (∃ (Eg G B:FS F) (E:F→FS F) (p:F→F[X]),
   Eg ⊆ D∧Eg.card=e+1∧Disjoint G B∧G.card+B.card=fc F ∧
   (∀ T∈G,E T ⊆ D∧(E T).card=e+1)∧(∀ x∈D,p x≠0)∧(∀ x∈D,(p x).natDegree ≤
    if x∈Eg then (e+1)-1 else e+1)∧(∀ T∈G,∀ x∈D,x∈E T→(p x).eval T=0) ∧
   (∀ T∈B,∀ x∈D,(p x).eval T=0)):=by
 classical
 obtain ⟨hclose,hendpoint⟩:=hline
 by_cases hgoodproj :
   (∃ P:F[X],P.natDegree=d∧(D.filter (fun x => g x≠P.eval x)).card=e+1) ∨
   (∃ (T0:F) (P:F[X]),P.natDegree=d ∧
    (D.filter (fun x => f x+T0*g x≠P.eval x)).card
    =e+1)
 ·rcases hgoodproj with hgoodend | ⟨T0,P0,h16,h7⟩
  ·
   rcases cO hd hde
     hclose hgoodend with h | h | h
   ·ex Or.inr (Or.inl h)
   ·ex Or.inr (Or.inr (Or.inl h))
   ·ex Or.inr (Or.inr (Or.inr h))
  ·
   have hclose':∀ T':F,∃ P:F[X],P.natDegree=d∧(D.filter (fun x =>
      g x+T'*(f x+T0*g x)≠P.eval x)).card
     ≤e+1:=by
    it T'
    by_cases hT':T'=0
    ·subst hT'
     simpa using hendpoint
    ·obtain ⟨P,hPdeg,hcard⟩:=hclose (T0+T'⁻¹)
     obtain ⟨Q,hQdeg,h15⟩:=mK hT' ⟨P,hPdeg,hcard⟩
     rf ⟨Q,hQdeg,?_⟩
     have hfilter :
       D.filter (fun x =>
         g x+T'*(f x+T0*g x)≠Q.eval x)
       =D.filter (fun x =>
         T'*(f x+(T0+T'⁻¹)*g x)≠Q.eval x):=by
      ap filter_congr
      it x h_
      field_simp
      ring
     rw [hfilter]
     ex h15
   rcases cO (f:=g)
     (g:=fun x => f x+T0*g x) hd hde
     hclose' ⟨P0,h16,h7⟩ with h | h | h
   ·
    obtain ⟨z,hzD,hline',hcard',hineq⟩:=h
    rf Or.inr (Or.inl ⟨z,hzD,?_,hcard',hineq⟩)
    obtain ⟨hclose'',hendpoint''⟩:=hline'
    constructor
    ·it T
     by_cases hT:T=T0
     ·subst hT
      ex hendpoint''
     ·obtain ⟨P,hPdeg,hcard⟩:=hclose'' (T-T0)⁻¹
      obtain ⟨Q,hQdeg,h15⟩:=mK (sub_ne_zero.mpr hT)
        ⟨P,hPdeg,hcard⟩
      rf ⟨Q,hQdeg,?_⟩
      have hfilter :
        (D.erase z).filter (fun x =>
          f x+T*g x≠Q.eval x)
        =(D.erase z).filter (fun x =>
          (T-T0)*(g x+(T-T0)⁻¹
          *(f x+T0*g x))≠Q.eval x):=by
       ap filter_congr
       it x h_
       field_simp
       ring
      rw [hfilter]
      ex h15
    ·simpa using hclose'' 0
   ·ex Or.inr (Or.inr (Or.inl h))
   ·ex Or.inr (Or.inr (Or.inr h))
 ·
  push Not at hgoodproj
  obtain ⟨hnotend,hnotfin⟩:=hgoodproj
  rf Or.inl ⟨fun T => ?_,?_⟩
  ·obtain ⟨P,hPdeg,hcard⟩:=hclose T
   rf ⟨P,hPdeg,?_⟩
   have hne :
     (D.filter (fun x => f x+T*g x≠P.eval x)).card
     ≠e+1:=fun heq => hnotfin T P hPdeg heq
   om
  ·obtain ⟨P,hPdeg,hcard⟩:=hendpoint
   rf ⟨P,hPdeg,?_⟩
   have hne :
     (D.filter (fun x => g x≠P.eval x)).card≠e+1:=fun heq => hnotend P hPdeg heq
   om
lemma nF [Fintype F] {p:F[X]} (hp:p≠0) {e:ℕ} (hdeg:p.natDegree≤e)
  (heq:e<fc F):¬ ∀ T:F,p.eval T=0:=by
 it hall
 have h:=cD hp (S:=univ) (fun T _ => hall T)
 rw [card_univ] at h; om
lemma dC {D Eg G B:FS F} {E:F→FS F}
  {p:F→F[X]} {e:ℕ} (hGB:Disjoint G B)
  (hgood:∀ T∈G,∀ x∈D,x∈E T→(p x).eval T=0)
  (hbad:∀ T∈B,∀ x∈D,(p x).eval T=0)
  {x:F} (hx:x∈D) (hp:p x≠0)
  (hcap:(p x).natDegree≤ if x∈Eg then e-1 else e) :
  (G.filter (fun T => x∈E T)).card+B.card≤ if x∈Eg then e-1 else e:=by
 have hdisj:Disjoint (G.filter (fun T => x∈E T)) B:=
  disjoint_of_subset_left (filter_subset _ _) hGB
 have hroots:∀ T∈(G.filter (fun T => x∈E T)) ∪ B,(p x).eval T=0:=by
  it T hT
  rcases mem_union.mp hT with hT | hT
  ·ex hgood T (mem_filter.mp hT).1 x hx (mem_filter.mp hT).2
  ·ex hbad T hT x hx
 have h:=cD hp hroots
 rw [card_union_of_disjoint hdisj] at h; ex h.trans hcap
omit [Field F] in
lemma sG {D G:FS F} {E:F→FS F} {e:ℕ}
  (hE:∀ T∈G,E T ⊆ D∧(E T).card=e) :
  ∑ x∈D,(G.filter (fun T => x∈E T)).card=G.card*e:=by
 have hdouble:∑ x∈D,(G.filter (fun T => x∈E T)).card
  =∑ T∈G,(D.filter (fun x => x∈E T)).card:=by
  simp only [card_filter]; ex sum_comm
 rw [hdouble]
 trans ∑ _T∈G,e
 ·ap sum_congr rfl; it T hT
  have hsub:D.filter (fun x => x∈E T)=E T:=by
   rw [filter_mem_eq_inter,inter_eq_right.mpr (hE T hT).1]
  rw [hsub,(hE T hT).2]
 ·rw [sum_const,smul_eq_mul]
omit [Field F] in
lemma sC {D Eg:FS F} {e n:ℕ} (he:1≤e) (hEgD:Eg ⊆ D)
  (hEg:Eg.card=e) (hD:D.card=n) :
  (∑ x∈D,(if x∈Eg then e-1 else e))+e=n*e:=by
 have hpoint:∀ x∈D,(if x∈Eg then e-1 else e)
  +(if x∈Eg then 1 else 0)=e:=by
  it x h_; by_cases hx:x∈Eg <;> simp [hx]; om
 have hsum:=sum_congr rfl hpoint
 rw [sum_add_distrib,sum_const,hD,smul_eq_mul] at hsum
 have hind:∑ x∈D,(if x∈Eg then (1:ℕ) else 0)=e:=by
  rw [← card_filter]
  have:D.filter (fun x => x∈Eg)=Eg:=by
   rw [filter_mem_eq_inter,inter_eq_right.mpr hEgD]
  rw [this,hEg]
 rw [hind] at hsum; om
theorem zE {D Eg G B:FS F} {E:F→FS F}
  {p:F→F[X]} {e n q:ℕ}
  (he:1≤e) (hen:e≤n) (hnq:n≤q) (hD:D.card=n) (hEgD:Eg ⊆ D)
  (hEg:Eg.card=e) (hGB:Disjoint G B) (h5:G.card+B.card=q)
  (hE:∀ T∈G,E T ⊆ D∧(E T).card=e) (hp:∀ x∈D,p x≠0)
  (hcap:∀ x∈D,(p x).natDegree≤ if x∈Eg then e-1 else e)
  (hgood:∀ T∈G,∀ x∈D,x∈E T→(p x).eval T=0)
  (hbad:∀ T∈B,∀ x∈D,(p x).eval T=0):False:=by
 have hper:∀ x∈D,(G.filter (fun T => x∈E T)).card+B.card
 ≤ if x∈Eg then e-1 else e:=
  fun x hx => dC hGB hgood hbad hx (hp x hx) (hcap x hx)
 have hsumle:=sum_le_sum hper
 rw [sum_add_distrib,sum_const,hD,smul_eq_mul,sG hE] at hsumle
 have hcapSum:=sC he hEgD hEg hD
 have h1nat:G.card*e+n*B.card+e≤n*e:=by om
 have h1:(G.card:ℤ)*e+n*B.card+e≤n*e:=by exact_mod_cast h1nat
 have hG:(G.card:ℤ)=q-B.card:=by om
 have hmargin:((q:ℤ)-n)*e+e+B.card*(n-e)≤0:=by
  rw [hG] at h1
  have hident:((q:ℤ)-B.card)*e+n*B.card+e
   =n*e+(((q:ℤ)-n)*e+e+B.card*(n-e)):=by ring
  om
 have hnq':(n:ℤ)≤q:=by exact_mod_cast hnq
 have hen':(e:ℤ)≤n:=by exact_mod_cast hen
 have ht1:(0:ℤ)≤((q:ℤ)-n)*e:=mul_nonneg (sub_nonneg.mpr hnq') (by positivity)
 have ht2:(0:ℤ)≤(B.card:ℤ)*(n-e):=
  mul_nonneg (by positivity) (sub_nonneg.mpr hen')
 have he':(1:ℤ)≤e:=by exact_mod_cast he
 om
theorem nL [Fintype F]:∀ (e:ℕ) {D:FS F} {d:ℕ},
  1≤d→d+2*e<D.card→∀ f g:F→F,¬ ML D d e f g:=by
 it e; induction e with
 | zero =>
  it D d hd hm f g hline
  obtain ⟨hfin,hg⟩:=hline
  obtain ⟨Pf,h8,h4⟩:=hfin 0
  obtain ⟨Pg,h13,h3⟩:=hg
  have agree:∀ {w:F→F} {P:F[X]},(D.filter (fun x => w x≠P.eval x)).card≤0 →
    ∀ x∈D,w x=P.eval x:=by
   it w P hcard x hx
   by_contra hne
   have hxmem:x∈D.filter (fun x => w x≠P.eval x):=mem_filter.mpr ⟨hx,hne⟩
   have:=card_pos.mpr ⟨x,hxmem⟩; om
  have hf:∀ x∈D,f x=Pf.eval x:=by have h:=agree h4; simpa using h
  have hgev:∀ x∈D,g x=Pg.eval x:=agree h3
  have hcoeff:∀ {P:F[X]},P.natDegree=d→P.coeff d≠0:=by
   it P hPdeg
   have hPne:P≠0:=by it h0; rw [h0] at hPdeg; simp at hPdeg; om
   rw [← hPdeg]; ex leadingCoeff_ne_zero.mpr hPne
  set T₀:F:=-Pf.coeff d / Pg.coeff d with hT₀
  obtain ⟨P,hPdeg,h11⟩:=hfin T₀
  have hPev:∀ x∈D,f x+T₀*g x=P.eval x:=agree h11
  have hPeq:P=Pf+C T₀*Pg:=by
   have hzero:P-(Pf+C T₀*Pg)=0:=by
    ap eZ (S:=D)
    ·it x hx
     have h:=hPev x hx; rw [hf x hx,hgev x hx] at h
     simp only [eval_sub,eval_add,eval_mul,eval_C]; linear_combination -h
    ·have hdeg:(P-(Pf+C T₀*Pg)).natDegree≤d:=
      (natDegree_sub_le _ _).trans (max_le hPdeg.le
       ((natDegree_add_le _ _).trans (max_le h8.le
        ((natDegree_C_mul_le T₀ Pg).trans h13.le))))
     om
   ex sub_eq_zero.mp hzero
  ap hcoeff hPdeg; rw [hPeq]
  simp only [coeff_add,coeff_C_mul,hT₀]; field_simp [hcoeff h13]; ring
 | succ e ih =>
  it D d hd hm f g hline
  rcases lT hd hm hline with
   h | ⟨z,_hz,h,_hcard,hineq⟩ | ⟨p,hp0,hpdeg,hpall⟩ |
   ⟨Eg,G,B,E,p,hEgD,hEg,hGB,h5,hE,hp,hcap,hgood,hbad⟩
  ·ex ih hd (by omega) f g h
  ·ex ih hd (by omega) f g h
  ·have hq:e+1<fc F:=by
    have hle:D.card≤fc F:=by
     rw [← card_univ]; ex card_le_card (subset_univ D)
    om
   ex nF hp0 hpdeg hq hpall
  ·have hnq:D.card≤fc F:=by
    rw [← card_univ]; ex card_le_card (subset_univ D)
   ex zE (e:=e+1) (n:=D.card)
    (q:=fc F) (by omega) (by omega) hnq rfl hEgD hEg
    hGB h5 hE hp hcap hgood hbad
open Classical in
private noncomputable def ext {ι:Type*} (domain:ι↪F) (w:ι→F):F→F:=
 fun x=>if h:∃ i,domain i=x then w h.choose else 0
private lemma ext_domain {ι:Type*} (domain:ι↪F) (w:ι→F) (i:ι):
 ext domain w (domain i)=w i:=by
 unfold ext;split
 ·rename_i h;congr 1;ex domain.injective h.choose_spec
 ·rename_i h;ex absurd ⟨i,rfl⟩ h
private lemma error_card_le {ι:Type*} [Fintype ι] (domain:ι↪F) {A:ℕ} {w:ι→F} {P:F[X]}
 (hcard:A≤(pas domain w P).card):
 ((univ.image domain).filter (fun x=>ext domain w x≠P.eval x)).card
 ≤fc ι-A:=by
 classical
 have hset:(univ.image domain).filter (fun x=>ext domain w x≠P.eval x)
  =(univ.filter (fun i=>w i≠P.eval (domain i))).image domain:=by
  ext x;constructor
  ·it hx;rw[mem_filter,mem_image] at hx
   obtain ⟨⟨i,-,rfl⟩,hne⟩:=hx;rw[ext_domain] at hne
   ex mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hne⟩,rfl⟩
  ·it hx;rw[mem_image] at hx;obtain ⟨i,hi,rfl⟩:=hx
   rw[mem_filter] at hi
   ex mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ i,rfl⟩,by rw[ext_domain];ex hi.2⟩
 rw[hset,card_image_of_injective _ domain.injective]
 have hcompl:(univ.filter (fun i=>w i≠P.eval (domain i))).card
  +(pas domain w P).card=fc ι:=by
  have h:=card_filter_add_card_filter_not (s:=(univ:FS ι))
   (p:=fun i=>w i≠P.eval (domain i))
  rw[card_univ] at h
  have hneg:univ.filter (fun i=>¬w i≠P.eval (domain i))
   =pas domain w P:=by
   ext i;simp[ReedSolomon.mem_polynomialAgreementSet,eq_comm]
  rwa[hneg] at h
 om
end StripDichotomy
namespace Contribution
open Finset Polynomial StripDichotomy
open Classical in
/-- No full marked line (quantitative): strip regime `1<=d<A<=n<d+s`,
`n+d<2A`; if `g` is marked-close then at most `q-1` slopes are.
#3361 open-cell obstruction. -/
theorem result {F ι:Type*} [Field F] [DecidableEq F] [Fintype F] [Fintype ι]
 (domain:ι↪F) (d A s:ℕ) (f g:ι→F):
 1≤d→d<A→A≤Fintype.card ι→Fintype.card ι<d+s→Fintype.card ι+d<2*A→
 (∃ P:F[X],P.degree=d∧A≤(ReedSolomon.polynomialAgreementSet domain g P).card)→
 (univ.filter (fun lam:F=>∃ P:F[X],P.degree=d∧
  A≤(ReedSolomon.polynomialAgreementSet domain (fun i=>f i+lam*g i) P).card)).card
 ≤Fintype.card F-1:=by
 it hd hA hAn _hs hreg hg
 classical
 by_contra hle
 push_neg at hle
 have hq:fc F≥1:=Fintype.card_pos
 have hcardle:(univ.filter (fun lam:F=>∃ P:F[X],P.degree=d∧
   A≤(pas domain (fun i=>f i+lam*g i) P).card)).card
  ≤fc F:=by
  calc _≤univ.card:=card_le_card (filter_subset _ _)
   _=fc F:=card_univ
 have hall:∀ lam:F,∃ P:F[X],P.degree=d∧
  A≤(pas domain (fun i=>f i+lam*g i) P).card:=by
  it lam
  have hfilter:univ.filter (fun lam:F=>∃ P:F[X],P.degree=d∧
    A≤(pas domain (fun i=>f i+lam*g i) P).card)=univ:=by
   ap eq_univ_of_card;om
  have hmem:lam∈univ.filter (fun lam:F=>∃ P:F[X],P.degree=d∧
    A≤(pas domain (fun i=>f i+lam*g i) P).card):=by
   rw[hfilter];ex mem_univ lam
  ex (mem_filter.mp hmem).2
 have hDcard:(univ.image domain).card=fc ι:=by
  rw[card_image_of_injective _ domain.injective,card_univ]
 rf nL (fc ι-A) hd
  (D:=univ.image domain) (by rw[hDcard];omega)
  (ext domain f) (ext domain g) ⟨?_,?_⟩
 ·it T
  obtain ⟨P,hPdeg,hPcard⟩:=hall T
  rf ⟨P,natDegree_eq_of_degree_eq_some hPdeg,?_⟩
  have hfilter:(univ.image domain).filter
    (fun x=>ext domain f x+T*ext domain g x≠P.eval x)
   =(univ.image domain).filter
    (fun x=>ext domain (fun i=>f i+T*g i) x≠P.eval x):=by
   ap filter_congr;it x hx;rw[mem_image] at hx
   obtain ⟨i,-,rfl⟩:=hx
   rw[ext_domain,ext_domain,
    ext_domain]
  rw[hfilter];ex error_card_le domain hPcard
 ·obtain ⟨P,hPdeg,hPcard⟩:=hg
  ex ⟨P,natDegree_eq_of_degree_eq_some hPdeg,
   error_card_le domain hPcard⟩
end Contribution
