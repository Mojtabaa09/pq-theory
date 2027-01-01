import EthLib.Cryptography.Proofs.Models.KeccakBits
open EthLib.Cryptography.Models.KeccakBits
set_option maxHeartbeats 2000000
namespace K
abbrev fe:=@Fin.ext
abbrev ml:=@Nat.mod_lt
abbrev ca.{u,v}{α:Sort u}{β:Sort v}{a b:α}(f:α->β)(h:a=b):f a=f b:=congrArg f h
abbrev D {p:Prop} [Decidable p] (h:decide p=true:=by rfl):p:=of_decide_eq_true h
abbrev fr (n:Nat):=List.finRange n
abbrev s8 {n:Nat} (x:Fin n):=List.mem_finRange x
abbrev B8 (n:Nat):=List.nodup_finRange n
abbrev q7 {p:Prop}:=@Classical.byContradiction p
abbrev X:=Fin 5
abbrev Z:=Fin 64
def E5 (a b:X):X:=⟨(a.val+b.val)%5,ml _ D⟩
def a8 (a b:Z):Z:=⟨(a.val+b.val)%64,ml _ D⟩
def a7 (a b:Z):Z:=⟨(a.val+64-b.val)%64,ml _ D⟩
def b6 (x y:X):Z:=
 match x.val,y.val with
 |0,0=>⟨0,D⟩|0,1=>⟨36,D⟩|0,2=>⟨3,D⟩|0,3=>⟨41,D⟩|0,4=>⟨18,D⟩
 |1,0=>⟨1,D⟩|1,1=>⟨44,D⟩|1,2=>⟨10,D⟩|1,3=>⟨45,D⟩|1,4=>⟨2,D⟩
 |2,0=>⟨62,D⟩|2,1=>⟨6,D⟩|2,2=>⟨43,D⟩|2,3=>⟨15,D⟩|2,4=>⟨61,D⟩
 |3,0=>⟨28,D⟩|3,1=>⟨55,D⟩|3,2=>⟨25,D⟩|3,3=>⟨21,D⟩|3,4=>⟨56,D⟩
 |4,0=>⟨27,D⟩|4,1=>⟨20,D⟩|4,2=>⟨39,D⟩|4,3=>⟨8,D⟩|_,_=>⟨14,D⟩
theorem k5:∀x y:X,rhoOffset x y=(b6 x y).val:=by decide
def a9 (x y:X):X:=⟨(2*x.val+3*y.val)%5,ml _ D⟩
def U4 (x t:X):X:=⟨(x.val+2*t.val)%5,ml _ D⟩
def d8 (a y:X):X:=⟨(3*a.val+y.val)%5,ml _ D⟩
theorem S7:∀x t:X,a9 x (U4 x t)=t:=by decide
theorem w8:∀x y:X,U4 x (a9 x y)=y:=by decide
theorem t9:∀a y:X,a9 (d8 a y) y=a:=by decide
theorem w9:∀x y:X,d8 (a9 x y) y=x:=by decide
theorem M9:∀x y:X,xy (y.val+3*(a9 x y).val)=x:=by decide
theorem i3 (a b:Z):a8 (a7 a b) b=a:=by
 apply fe;simp only[a8,a7];omega
theorem u0 (a b:Z):a7 (a8 a b) b=a:=by
 apply fe;simp only[a8,a7];omega
theorem x4 (z a b:Z) (h:a8 z a=a8 z b):a=b:=by
 have c:=ca Fin.val h;simp only[a8]at c;apply fe;omega
theorem r6 (a b:Z):a8 a b=a8 b a:=by
 apply fe;simp only[a8];omega
theorem L4 (a:Z):a7 a a=⟨0,D⟩:=by
 apply fe;simp only[a7];omega
theorem u1 (a:Z):a8 a ⟨0,D⟩=a:=by
 apply fe;simp only[a8];omega
theorem C8:∀x y w v:X,b6 x y=b6 w v->x=w /\ y=v:=by decide
theorem f2:∀z:Z,∀x y w v:X,a8 z (b6 x y)=a8 z (b6 w v)->x=w /\ y=v:=by
 intro z x y w v h;exact C8 x y w v (x4 z _ _ h)
theorem i9 {α:Type} (l:List α) (f:α->Nat) (a:Nat):l.foldl (fun a0 x=>a0+f x) a=a+l.foldl (fun a0 x=>a0+f x) 0:=by
 induction l generalizing a with
 |nil=>simp
 |cons d b c=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[c (a+f d),c (f d)]
  omega
theorem u2 {α:Type} (l:List α) (f g:α->Nat) (h:∀x∈l,f x<=g x):l.foldl (fun a0 x=>a0+f x) 0<=l.foldl (fun a0 x=>a0+g x) 0:=by
 induction l with
 |nil=>simp
 |cons d a b=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[i9 a f (f d),i9 a g (g d)]
  have i:f d<=g d:=h d (List.mem_cons_self ..);have e:=b (fun x c=>h x (List.mem_cons_of_mem _ c));omega
theorem p6 {α:Type} (l:List α) (f g:α->Nat) (h:∀x∈l,f x=g x):l.foldl (fun a0 x=>a0+f x) 0=l.foldl (fun a0 x=>a0+g x) 0:=by
 have c:=u2 l f g (fun x a=>Nat.le_of_eq (h x a));have b:=u2 l g f (fun x a=>Nat.le_of_eq (h x a).symm);omega
theorem n1 {α:Type} (l:List α) (f g:α->Nat):l.foldl (fun a0 x=>a0+(f x+g x)) 0=l.foldl (fun a0 x=>a0+f x) 0+l.foldl (fun a0 x=>a0+g x) 0:=by
 induction l with
 |nil=>simp
 |cons c a b=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[i9 a (fun x=>f x+g x),i9 a f,i9 a g,b]
  omega
theorem R0 {α:Type} (l:List α) (c:Nat) (f:α->Nat):l.foldl (fun a0 x=>a0+c*f x) 0=c*l.foldl (fun a0 x=>a0+f x) 0:=by
 induction l with
 |nil=>simp
 |cons d a b=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[i9 a (fun x=>c*f x),i9 a f,b,Nat.mul_add]
theorem f1 {α:Type} (l:List α) (c:Nat):l.foldl (fun a0 _=>a0+c) 0=l.length*c:=by
 induction l with
 |nil=>simp
 |cons d a b=>
  simp only[List.foldl_cons,List.length_cons,Nat.zero_add]
  rw[i9 a (fun _=>c) c,b,Nat.add_mul,Nat.one_mul,Nat.add_comm]
theorem A0 {α:Type} (l:List α) (f:α->Nat) {x:α} (c:x∈l):f x<=l.foldl (fun a1 y=>a1+f y) 0:=by
 induction l with
 |nil=>cases c
 |cons d a b=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[i9 a f (f d)]
  cases c with
  |head=>omega
  |tail _ a0=>
   have:=b a0
   omega
theorem m5 {α:Type} (l:List α) (f:α->Nat) (a0:l.Nodup)
  {x y:α} (d:x∈l) (c:y∈l) (a3:x≠y):f x+f y<=l.foldl (fun a4 z=>a4+f z) 0:=by
 induction l with
 |nil=>cases d
 |cons e a b=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[i9 a f (f e)]
  rw[List.nodup_cons]at a0
  rcases List.mem_cons.mp d with rfl|a2
  ·rcases List.mem_cons.mp c with rfl|a1
   ·exact absurd rfl a3
   ·have:=A0 a f a1
    omega
  ·rcases List.mem_cons.mp c with rfl|a1
   ·have:=A0 a f a2
    omega
   ·have:=b a0.2 a2 a1
    omega
theorem n2 {α:Type} (l:List α) (f:α->Nat) (a0:l.Nodup)
  {x y z:α} (e:x∈l) (d:y∈l) (c:z∈l)
  (b1:x≠y) (b0:x≠z) (a4:y≠z):f x+f y+f z<=l.foldl (fun b2 w=>b2+f w) 0:=by
 induction l with
 |nil=>cases e
 |cons g a b=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[i9 a f (f g)]
  rw[List.nodup_cons]at a0
  rcases List.mem_cons.mp e with rfl|a3
  ·rcases List.mem_cons.mp d with rfl|a2
   ·exact absurd rfl b1
   ·rcases List.mem_cons.mp c with rfl|a1
    ·exact absurd rfl b0
    ·have:=m5 a f a0.2 a2 a1 a4
     omega
  ·rcases List.mem_cons.mp d with rfl|a2
   ·rcases List.mem_cons.mp c with rfl|a1
    ·exact absurd rfl a4
    ·have:=m5 a f a0.2 a3 a1 b0
     omega
   ·rcases List.mem_cons.mp c with rfl|a1
    ·have:=m5 a f a0.2 a3 a2 b1
     omega
    ·have:=b a0.2 a3 a2 a1
     omega
theorem y8 {α:Type} (l:List α) (f:α->Nat) (a0:l.Nodup)
  {x:α} (e:x∈l) (a1:∀y∈l,y≠x->f y=0):l.foldl (fun a4 y=>a4+f y) 0=f x:=by
 induction l with
 |nil=>cases e
 |cons g a b=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[i9 a f (f g)]
  rw[List.nodup_cons]at a0
  rcases List.mem_cons.mp e with rfl|b0
  ·have c:a.foldl (fun a4 y=>a4+f y) 0=0:=by
    have b1:=u2 a f (fun _=>0) (fun y d=>by
     have a2:y≠x:=fun a3=>a0.1 (a3▸d);exact Nat.le_of_eq (a1 y (List.mem_cons_of_mem _ d) a2))
    rw[f1]at b1
    omega
   omega
  ·have b3:f g=0:=a1 g (List.mem_cons_self ..) (fun a3=>a0.1 (a3▸b0));have b2:=b a0.2 b0 (fun y d a2=>a1 y (List.mem_cons_of_mem _ d) a2);omega
theorem P6 {α:Type} (l:List α) (g:α->Nat) {a b:α} (a1:l.Nodup) (j:a∈l) (i:b∈l) (b1:a≠b) (e:∀x∈l,x≠a->x≠b->g x=0):l.foldl (fun b3 x=>b3+g x) 0=g a+g b:=by
 induction l with
 |nil=>cases j
 |cons f c d=>
  simp only[List.foldl_cons,Nat.zero_add];rw[i9 c g,List.nodup_cons]at*
  rcases List.mem_cons.mp j with rfl|a3
  ·rcases List.mem_cons.mp i with b2|a2
   ·exact absurd b2.symm b1
   ·have:=y8 c g a1.2 a2 (fun x a0 a4=>e x (List.mem_cons_of_mem _ a0) (fun h=>a1.1 (h▸a0)) a4)
    omega
  ·rcases List.mem_cons.mp i with rfl|a2
   ·have:=y8 c g a1.2 a3 (fun x a0 b0=>e x (List.mem_cons_of_mem _ a0) b0 (fun h=>a1.1 (h▸a0)))
    omega
   ·have b4:g f=0:=e f (List.mem_cons_self ..) (fun h=>a1.1 (h▸a3)) (fun h=>a1.1 (h▸a2));have:=d a1.2 a3 a2 (fun x a0 u v=>e x (List.mem_cons_of_mem _ a0) u v);omega
def d6 (b:Bool):Nat:=if b then 1 else 0
def f6 (f:X->Nat):Nat:=(fr 5).foldl (fun a0 x=>a0+f x) 0
def l0 (f:Z->Nat):Nat:=(fr 64).foldl (fun a0 z=>a0+f z) 0
theorem l8 (f:X->Nat):f6 f=f ⟨0,D⟩+f ⟨1,D⟩+f ⟨2,D⟩+f ⟨3,D⟩+f ⟨4,D⟩:=by
 simp[f6,List.finRange]
theorem o5 (f g:X->Nat) (h:∀x,f x<=g x):f6 f<=f6 g:=u2 _ f g (fun x _=>h x)
theorem u3 (f g:Z->Nat) (h:∀z,f z<=g z):l0 f<=l0 g:=u2 _ f g (fun z _=>h z)
theorem l3 (f g:Z->Nat) (h:∀z,f z=g z):l0 f=l0 g:=p6 _ f g (fun z _=>h z)
theorem L5 (f g:Z->Nat):l0 (fun z=>f z+g z)=l0 f+l0 g:=n1 _ f g
theorem L6 (c:Nat) (f:Z->Nat):l0 (fun z=>c*f z)=c*l0 f:=R0 _ c f
theorem G9 (f g:X->Nat):f6 (fun x=>f x+g x)=f6 f+f6 g:=n1 _ f g
theorem N0 (c:Nat) (f:X->Nat):f6 (fun x=>c*f x)=c*f6 f:=R0 _ c f
theorem M2 (f:Z->Nat) (z:Z):f z<=l0 f:=A0 _ f (s8 z)
theorem M3 (f:Z->Nat) {b a:Z} (a0:b≠a):f b+f a<=l0 f:=m5 _ f (B8 64) (s8 b) (s8 a) a0
theorem H0 (f:Z->Nat) {c b a:Z} (a2:c≠b) (a1:c≠a) (a0:b≠a):f c+f b+f a<=l0 f:=n2 _ f (B8 64) (s8 c) (s8 b) (s8 a) a2 a1 a0
theorem s5 (f:X->Nat) (x:X):f x<=f6 f:=A0 _ f (s8 x)
theorem N1 (f:X->Nat) {b a:X} (a0:b≠a):f b+f a<=f6 f:=m5 _ f (B8 5) (s8 b) (s8 a) a0
theorem B9 {β:Type} [DecidableEq β] (c:List β) (a2:c.Nodup) (Q:β->Bool) {j:β} (b1:j∈c) (b2:Q j=true):c.foldl (fun a1 b=>a1+d6 (Q b)) 0=1+c.foldl (fun a1 b=>a1+d6 (if b=j then false else Q b)) 0:=by
 induction c with
 |nil=>cases b1
 |cons e a d=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[i9 a (fun b=>d6 (Q b)),i9 a (fun b=>d6 (if b=j then false else Q b))]
  rw[List.nodup_cons]at a2
  rcases List.mem_cons.mp b1 with rfl|a4
  ·have a0:a.foldl (fun a1 b=>a1+d6 (if b=j then false else Q b)) 0=a.foldl (fun a1 b=>a1+d6 (Q b)) 0:=by
    apply p6
    intro b f;have a3:b≠j:=fun h=>a2.1 (h▸f);simp[a3]
   rw[a0,b2]
   simp only[↓reduceIte]
   have g:d6 true=1:=rfl;have i:d6 false=0:=rfl;rw[g,i]
   omega
  ·have a3:e≠j:=fun h=>a2.1 (h▸a4);have b3:=d a2.2 a4;simp only[a3,↓reduceIte]
   omega
theorem s9 {α β:Type} [DecidableEq β] (e:List α) (d:List β) (a0:e.Nodup) (b2:d.Nodup) (P:α->Bool) (Q:β->Bool) (g:α->β) (a4:∀a∈e,P a=true->g a∈d /\ Q (g a)=true) (b0:∀n∈e,∀m∈e,P n=true->P m=true->g n=g m->n=m):e.foldl (fun b1 a=>b1+d6 (P a)) 0<=d.foldl (fun b1 b=>b1+d6 (Q b)) 0:=by
 induction e generalizing Q with
 |nil=>simp
 |cons h c f=>
  simp only[List.foldl_cons,Nat.zero_add]
  rw[i9 c (fun a=>d6 (P a))]
  rw[List.nodup_cons]at a0
  cases j:P h with
  |false=>
   have l:d6 false=0:=rfl;rw[l,Nat.zero_add]
   exact f a0.2 Q (fun a i b4=>a4 a (List.mem_cons_of_mem _ i) b4) (fun n c4 m c3 c1 c0 b3=>b0 n (List.mem_cons_of_mem _ c4) m (List.mem_cons_of_mem _ c3) c1 c0 b3)
  |true=>
   have⟨c6,c8⟩:=a4 h (List.mem_cons_self ..) j
   let o:β->Bool:=fun b=>if b=g h then false else Q b;have a3:=B9 d b2 Q c6 c8;have d1:=f a0.2 o
    (fun a i b4=>by
     have⟨c7,c9⟩:=a4 a (List.mem_cons_of_mem _ i) b4;refine⟨c7,?_⟩
     have c5:g a≠g h:=fun b3=>by
      have c2:=b0 a (List.mem_cons_of_mem _ i) h (List.mem_cons_self ..) b4 j b3;exact a0.1 (c2▸i)
     simp[o,c5,c9])
    (fun n c4 m c3 c1 c0 b3=>b0 n (List.mem_cons_of_mem _ c4) m (List.mem_cons_of_mem _ c3) c1 c0 b3)
   have k:d6 true=1:=rfl;rw[k,a3]
   change 1+c.foldl (fun b1 a=>b1+d6 (P a)) 0<=1+d.foldl (fun b1 b=>b1+d6 (o b)) 0;omega
def b5 {α:Type} (l:List α) (f:α->Bool) (a0:Bool):Bool:=l.foldl (fun a1 x=>Bool.xor a1 (f x)) a0
theorem g4 {α:Type} (l:List α) (f:α->Bool) (a0:Bool):b5 l f a0=Bool.xor a0 (b5 l f false):=by
 induction l generalizing a0 with
 |nil=>cases a0<;>rfl
 |cons c a b=>
  change b5 a f (Bool.xor a0 (f c))=Bool.xor a0 (b5 a f (Bool.xor false (f c)));rw[b (Bool.xor a0 (f c)),b (Bool.xor false (f c))]
  cases a0<;>cases f c<;>cases b5 a f false<;>rfl
theorem A7 {α:Type} (l:List α) (f g:α->Bool):b5 l (fun x=>Bool.xor (f x) (g x)) false=Bool.xor (b5 l f false) (b5 l g false):=by
 induction l with
 |nil=>rfl
 |cons c a b=>
  change b5 a (fun x=>Bool.xor (f x) (g x)) (Bool.xor false (Bool.xor (f c) (g c)))=Bool.xor (b5 a f (Bool.xor false (f c))) (b5 a g (Bool.xor false (g c)));rw[g4 a (fun x=>Bool.xor (f x) (g x)),g4 a f,g4 a g,b]
  cases f c<;>cases g c<;>cases b5 a f false<;>cases b5 a g false<;>rfl
theorem d7 {α:Type} (l:List α):b5 l (fun _=>false) false=false:=by
 induction l with
 |nil=>rfl
 |cons c a b=>
  change b5 a (fun _=>false) (Bool.xor false false)=false;exact b
theorem d0 {α:Type} (l:List α) (f g:α->Bool) (h:∀x∈l,f x=g x):b5 l f false=b5 l g false:=by
 induction l with
 |nil=>rfl
 |cons d a b=>
  change b5 a f (Bool.xor false (f d))=b5 a g (Bool.xor false (g d));rw[g4 a f,g4 a g,h d (List.mem_cons_self ..),b (fun x c=>h x (List.mem_cons_of_mem _ c))]
theorem j7 {α:Type} [DecidableEq α] (l:List α) (a0:l.Nodup) (f:α->Bool) {x:α} (d:x∈l) (a1:∀y∈l,y≠x->f y=false):b5 l f false=f x:=by
 induction l with
 |nil=>cases d
 |cons e a b=>
  change b5 a f (Bool.xor false (f e))=f x;rw[g4 a f]
  rw[List.nodup_cons]at a0
  rcases List.mem_cons.mp d with rfl|a2
  ·have a3:b5 a f false=false:=by
    rw[d0 a f (fun _=>false) (fun y c=>a1 y (List.mem_cons_of_mem _ c) (fun h=>a0.1 (h▸c)))]
    exact d7 a
   rw[a3];cases f x<;>rfl
  ·have b0:f e=false:=a1 e (List.mem_cons_self ..) (fun h=>a0.1 (h▸a2));rw[b0,Bool.false_xor,Bool.false_xor]
   exact b a0.2 a2 (fun y c a4=>a1 y (List.mem_cons_of_mem _ c) a4)
def sD (a b:State):Bool:=(fr 5).foldl (fun a0 x=>(fr 5).foldl (fun a0 y=>(fr 64).foldl (fun a0 z=>Bool.xor a0 (Bool.and (a x y z) (b x y z))) a0) a0) false
def k4 (x y:X) (z:Z):State:=fun c b a=>decide (c=x /\ b=y /\ a=z)
def dT (u:State):State:=fun x y z=>Bool.xor (u x y z) (Bool.xor (column u (xy (x.val+1)) z) (column u (xy (x.val+4)) (zcoord (z.val+1))))
def v9 (b:State):State:=fun x y z=>b y (a9 x y) (a8 z (b6 x y))
theorem H1 (b:State):pi (rho (v9 b))=b:=by
 funext x y z;unfold pi rho v9;have c:a9 (xy (x.val+3*y.val)) x=y:=by revert x y;decide
 have a:a8 (zcoord (z.val+64-rhoOffset (xy (x.val+3*y.val)) x)) (b6 (xy (x.val+3*y.val)) x)=z:=by
  rw[k5]
  have a0:rhoOffset (xy (x.val+3*y.val)) x<64:=by
   rw[k5];exact(b6 _ _).isLt
  apply fe;simp only[a8,zcoord];omega
 rw[c,a]
theorem A8 (u:State):v9 (pi (rho u))=u:=by
 funext x y z;unfold v9 pi rho;rw[M9 x y,k5]
 have a0:(b6 x y).val<64:=(b6 x y).isLt;congr 1
 apply fe;simp only[a8,zcoord];omega
theorem j3 (a b:State):sD a b=b5 (fr 5) (fun x=>b5 (fr 5) (fun y=>b5 (fr 64) (fun z=>Bool.and (a x y z) (b x y z)) false) false) false:=by
 unfold sD b5;have a3:∀(l:List Z) (f:Z->Bool) (a0:Bool),l.foldl (fun a z=>Bool.xor a (f z)) a0=Bool.xor a0 (l.foldl (fun a z=>Bool.xor a (f z)) false):=fun l f a0=>g4 l f a0;have a4:∀(l:List X) (g:X->Bool) (a0:Bool),l.foldl (fun a y=>Bool.xor a (g y)) a0=Bool.xor a0 (l.foldl (fun a y=>Bool.xor a (g y)) false):=fun l g a0=>g4 l g a0;have a1:∀(d:List X) (x:X) (a0:Bool),d.foldl (fun a0 y=>(fr 64).foldl (fun a0 z=>Bool.xor a0 (Bool.and (a x y z) (b x y z))) a0) a0=d.foldl (fun a0 y=>Bool.xor a0 ((fr 64).foldl (fun a0 z=>Bool.xor a0 (Bool.and (a x y z) (b x y z))) false)) a0:=by
  intro d x;induction d with
  |nil=>intro a0;rfl
  |cons i c h=>
   intro a0;simp only[List.foldl_cons]
   rw[a3 (fr 64) (fun z=>Bool.and (a x i z) (b x i z)) a0]
   exact h _
 have a2:∀(e:List X) (a0:Bool),e.foldl (fun a0 x=>(fr 5).foldl (fun a0 y=>(fr 64).foldl (fun a0 z=>Bool.xor a0 (Bool.and (a x y z) (b x y z))) a0) a0) a0=e.foldl (fun a0 x=>Bool.xor a0 ((fr 5).foldl (fun a0 y=>Bool.xor a0 ((fr 64).foldl (fun a0 z=>Bool.xor a0 (Bool.and (a x y z) (b x y z))) false)) false)) a0:=by
  intro e;induction e with
  |nil=>intro a0;rfl
  |cons i c h=>
   intro a0;simp only[List.foldl_cons]
   rw[a1 (fr 5) i a0,a4 (fr 5) _ a0]
   exact h _
 exact a2 (fr 5) false
theorem n3 (a e d:State):sD a (fun x y z=>Bool.xor (e x y z) (d x y z))=Bool.xor (sD a e) (sD a d):=by
 rw[j3,j3,j3]
 have c:∀x y,b5 (fr 64) (fun z=>Bool.and (a x y z) (Bool.xor (e x y z) (d x y z))) false=Bool.xor (b5 (fr 64) (fun z=>Bool.and (a x y z) (e x y z)) false) (b5 (fr 64) (fun z=>Bool.and (a x y z) (d x y z)) false):=by
  intro x y;rw[<- A7]
  apply d0
  intro z _;cases a x y z<;>cases e x y z<;>cases d x y z<;>rfl
 have b:∀x,b5 (fr 5) (fun y=>b5 (fr 64) (fun z=>Bool.and (a x y z) (Bool.xor (e x y z) (d x y z))) false) false=Bool.xor (b5 (fr 5) (fun y=>b5 (fr 64) (fun z=>Bool.and (a x y z) (e x y z)) false) false) (b5 (fr 5) (fun y=>b5 (fr 64) (fun z=>Bool.and (a x y z) (d x y z)) false) false):=by
  intro x;rw[<- A7]
  apply d0
  intro y _;exact c x y
 rw[<- A7]
 apply d0
 intro x _;exact b x
theorem u4 (a:State) (x y:X) (z:Z):sD a (k4 x y z)=a x y z:=by
 rw[j3]
 rw[j7 (fr 5) (B8 5) _ (s8 x)]
 ·rw[j7 (fr 5) (B8 5) _ (s8 y)]
  ·rw[j7 (fr 64) (B8 64) _ (s8 z)]
   ·simp[k4]
   ·intro b _ a0;simp[k4,a0]
  ·intro c _ a0;rw[d0 _ _ (fun _=>false) (fun b _=>by simp[k4,a0])]
   exact d7 _
 ·intro d _ a0;rw[d0 _ _ (fun _=>false) (fun c _=>by
   rw[d0 _ _ (fun _=>false) (fun b _=>by simp[k4,a0])]
   exact d7 _)]
  exact d7 _
theorem M4 (x y:X) (z:Z):pi (rho (k4 x y z))=k4 y (a9 x y) (a8 z (b6 x y)):=by
 funext e d c;unfold pi rho k4;have n:∀a b:X,(xy (a.val+3*b.val)=x /\ a=y)<->(a=y /\ b=a9 x y):=by
  intro a b;revert x y a b;decide
 by_cases a0:e=y /\ d=a9 x y
 ·rcases a0 with⟨a4,a3⟩
  subst e;subst d
  have i:=M9 x y;rw[i,k5]
  have b0:(b6 x y).val<64:=(b6 x y).isLt;have f:(zcoord (c.val+64-(b6 x y).val)=z)<->(c=a8 z (b6 x y)):=by
   constructor
   ·intro a2;have g:=ca Fin.val a2;simp only[zcoord]at g;apply fe;simp only[a8];omega
   ·intro a2;subst a2
    apply fe;simp only[zcoord,a8];omega
  simp only[true_and,f]
 ·have a1:¬(xy (e.val+3*d.val)=x /\ e=y):=fun h=>a0 ((n e d).mp h);have m:decide (xy (e.val+3*d.val)=x /\ e=y /\ zcoord (c.val+64-rhoOffset (xy (e.val+3*d.val)) e)=z)=false:=by
   rw[decide_eq_false_iff_not];intro⟨k,j,_⟩;exact a1 ⟨k,j⟩
  have l:decide (e=y /\ d=a9 x y /\ c=a8 z (b6 x y))=false:=by
   rw[decide_eq_false_iff_not];intro⟨k,j,_⟩;exact a0 ⟨k,j⟩
  rw[m,l]
theorem F9 (j i h g f e d c b a:Bool):(((((j^^e)^^(i^^d))^^(h^^c))^^(g^^b))^^(f^^a))=(((((j^^i)^^h)^^g)^^f)^^((((e^^d)^^c)^^b)^^a)):=by
 have step:∀p q r s:Bool,((p^^q)^^(r^^s))=((p^^r)^^(q^^s)):=by decide
 rw[step j e i d,step (j^^i) (e^^d) h c,step ((j^^i)^^h) ((e^^d)^^c) g b,step (((j^^i)^^h)^^g) (((e^^d)^^c)^^b) f a]
theorem H2 (b a:State) (x:X) (z:Z):column (fun x y z=>Bool.xor (b x y z) (a x y z)) x z=Bool.xor (column b x z) (column a x z):=F9 _ _ _ _ _ _ _ _ _ _
theorem R5 (b a:State):theta (fun x y z=>Bool.xor (b x y z) (a x y z))=fun x y z=>Bool.xor (theta b x y z) (theta a x y z):=by
 funext x y z;unfold theta;dsimp only;rw[H2,H2]
 have step:∀h g f e d c:Bool,((h^^g)^^((f^^e)^^(d^^c)))=((h^^(f^^d))^^(g^^(e^^c))):=by decide
 exact step _ _ _ _ _ _
theorem C9 (b a:State):pi (rho (fun x y z=>Bool.xor (b x y z) (a x y z)))=fun x y z=>Bool.xor (pi (rho b) x y z) (pi (rho a) x y z):=by
 funext x y z;rfl
theorem r5 (b:State) (x y:X) (z:Z):sD b (pi (rho (k4 x y z)))=v9 b x y z:=by
 rw[M4,u4];rfl
theorem D6 (x y:X) (z:Z) (b:X) (a:Z):column (k4 x y z) b a=decide (b=x /\ a=z):=by
 unfold column k4;by_cases d:b=x
 ·by_cases c:a=z
  ·subst d;subst c
   simp only[true_and,and_true,decide_true]
   revert y;decide
  ·simp[c]
 ·simp[d]
theorem N2 (x y:X) (z:Z):theta (k4 x y z)=fun e d c=>Bool.xor (k4 x y z e d c) (Bool.xor (if e=xy (x.val+1) /\ c=z then true else false) (if e=xy (x.val+4) /\ c=zcoord (z.val+1)then true else false)):=by
 funext e d c;unfold theta;rw[D6,D6]
 have l:∀a b:X,(xy (a.val+4)=b)<->(a=xy (b.val+1)):=by intro a b;revert a b;decide
 have k:∀a b:X,(xy (a.val+1)=b)<->(a=xy (b.val+4)):=by intro a b;revert a b;decide
 have f:∀a b:Z,(zcoord (a.val+63)=b)<->(a=zcoord (b.val+1)):=by
  intro a b;constructor
  ·intro h;have g:=ca Fin.val h;simp only[zcoord]at g;apply fe;simp only[zcoord];omega
  ·intro h;subst h;apply fe;simp only[zcoord];omega
 simp only[l e x,k e x,f c z]
 by_cases j:e=xy (x.val+1) /\ c=z<;>
 by_cases i:e=xy (x.val+4) /\ c=zcoord (z.val+1)<;>
 simp[j,i]
def x5 (x:X) (z:Z):State:=fun b _ a=>decide (b=x /\ a=z)
theorem E6 (x:X) (z:Z):x5 x z=fun e d b=>Bool.xor (Bool.xor (Bool.xor (Bool.xor (k4 x ⟨0,D⟩ z e d b) (k4 x ⟨1,D⟩ z e d b)) (k4 x ⟨2,D⟩ z e d b)) (k4 x ⟨3,D⟩ z e d b)) (k4 x ⟨4,D⟩ z e d b):=by
 funext e d b;unfold x5 k4;by_cases a1:e=x /\ b=z
 ·rcases a1 with⟨rfl,rfl⟩
  simp only[true_and,and_true,decide_true]
  revert d;decide
 ·have a0:∀k:X,decide (e=x /\ d=k /\ b=z)=false:=by
   intro k;rw[decide_eq_false_iff_not];intro⟨a,_,c⟩;exact a1 ⟨a,c⟩
  have f:decide (e=x /\ b=z)=false:=decide_eq_false a1;rw[f,a0,a0,a0,a0,a0];rfl
theorem w4 (b:State) (x:X) (z:Z):sD b (pi (rho (x5 x z)))=column (v9 b) x z:=by
 rw[E6]
 simp only[C9,n3,r5]
 rfl
theorem n9 (b:State) (x y:X) (z:Z):sD b (pi (rho (theta (k4 x y z))))=dT (v9 b) x y z:=by
 rw[N2]
 have a0:(fun d c a=>Bool.xor (k4 x y z d c a) (Bool.xor (if d=xy (x.val+1) /\ a=z then true else false) (if d=xy (x.val+4) /\ a=zcoord (z.val+1)then true else false)))=fun d c a=>Bool.xor (k4 x y z d c a) (Bool.xor (x5 (xy (x.val+1)) z d c a) (x5 (xy (x.val+4)) (zcoord (z.val+1)) d c a)):=by
  funext d c a;unfold x5;by_cases f:d=xy (x.val+1) /\ a=z<;>
  by_cases e:d=xy (x.val+4) /\ a=zcoord (z.val+1)<;>
  simp[f,e]
 rw[a0]
 simp only[C9,n3,r5,w4]
 rfl
theorem A9 (f g:State->Bool) (b3:f (fun _ _ _=>false)=false) (b2:g (fun _ _ _=>false)=false) (c7:∀q o,f (fun x y z=>Bool.xor (q x y z) (o x y z))=Bool.xor (f q) (f o)) (c6:∀q o,g (fun x y z=>Bool.xor (q x y z) (o x y z))=Bool.xor (g q) (g o)) (c8:∀x y z,f (k4 x y z)=g (k4 x y z)):∀s:State,f s=g s:=by
 intro s
 let a0:List (X×X×Z):=
  (fr 5).flatMap fun x=>(fr 5).flatMap fun y=>(fr 64).map fun z=>(x,y,z)
 have c0:∀x y z,(x,y,z)∈a0:=by
  intro x y z;simp only[a0,List.mem_flatMap,List.mem_map]
  exact⟨x,s8 x,y,s8 y,z,s8 z,rfl⟩
 let b4 (l:List (X×X×Z)):State:=
  l.foldl (fun a4 p=>fun x y z=>Bool.xor (a4 x y z) (if s p.1 p.2.1 p.2.2 then k4 p.1 p.2.1 p.2.2 x y z else false)) (fun _ _ _=>false)
 have c3:∀(l:List (X×X×Z)) (a4:State),f a4=g a4->f (l.foldl (fun a4 p=>fun x y z=>Bool.xor (a4 x y z) (if s p.1 p.2.1 p.2.2 then k4 p.1 p.2.1 p.2.2 x y z else false)) a4)=g (l.foldl (fun a4 p=>fun x y z=>Bool.xor (a4 x y z) (if s p.1 p.2.1 p.2.2 then k4 p.1 p.2.1 p.2.2 x y z else false)) a4):=by
  intro l;induction l with
  |nil=>intro a4 h;exact h
  |cons p n A=>
   intro a4 h;simp only[List.foldl_cons]
   apply A
   rw[c7,c6,h]
   cases s p.1 p.2.1 p.2.2
   ·simp only[Bool.false_eq_true,↓reduceIte,b3,b2]
   ·simp only[↓reduceIte,c8]
 have c9:s=b4 a0:=by
  funext x y z;have d1:∀(l:List (X×X×Z)) (a4:State),(l.foldl (fun a4 p=>fun m i c=>Bool.xor (a4 m i c) (if s p.1 p.2.1 p.2.2 then k4 p.1 p.2.1 p.2.2 m i c else false)) a4) x y z=b5 l (fun p=>if s p.1 p.2.1 p.2.2 then k4 p.1 p.2.1 p.2.2 x y z else false) (a4 x y z):=by
   intro l;induction l with
   |nil=>intro a4;rfl
   |cons p n A=>intro a4;exact A _
  change s x y z=(a0.foldl _ (fun _ _ _=>false)) x y z;rw[d1]
  have b1:∀{α:Type} {w v:List α},w.Nodup->v.Nodup->(∀a∈w,a∉v)->(w++v).Nodup:=by
   intro α w v K J b0;induction w with
   |nil=>exact J
   |cons F n A=>
    rw[List.cons_append,List.nodup_cons]
    rw[List.nodup_cons]at K
    refine⟨?_,A K.2 (fun a H=>b0 a (List.mem_cons_of_mem _ H))⟩
    intro c1;rcases List.mem_append.mp c1 with h|h
    ·exact K.1 h
    ·exact b0 F (List.mem_cons_self ..) h
  have c5:∀{α β:Type} (L:α->β) (l:List α),(∀a b,L a=L b->a=b)->l.Nodup->(l.map L).Nodup:=by
   intro α β L l e4 E;induction l with
   |nil=>exact List.nodup_nil
   |cons F n A=>
    rw[List.map_cons,List.nodup_cons]
    rw[List.nodup_cons]at E
    refine⟨?_,A E.2⟩
    intro c1;rcases List.mem_map.mp c1 with⟨a,H,d2⟩
    exact E.1 (e4 a F d2▸H)
  have a3:∀{α β:Type} (L:α->List β) (l:List α),l.Nodup->(∀a∈l,(L a).Nodup)->(∀N∈l,∀M∈l,N≠M->∀b∈L N,b∉L M)->(l.flatMap L).Nodup:=by
   intro α β L l E c2 b0;induction l with
   |nil=>exact List.nodup_nil
   |cons F n A=>
    rw[List.flatMap_cons]
    rw[List.nodup_cons]at E
    apply b1 (c2 F (List.mem_cons_self ..))
    ·exact A E.2 (fun a H=>c2 a (List.mem_cons_of_mem _ H)) (fun N e8 M e7 c4=>b0 N (List.mem_cons_of_mem _ e8) M (List.mem_cons_of_mem _ e7) c4)
    ·intro b G c1;rcases List.mem_flatMap.mp c1 with⟨a,H,e6⟩
     have c4:F≠a:=fun h=>E.1 (h▸H);exact b0 F (List.mem_cons_self ..) a (List.mem_cons_of_mem _ H) c4 b G e6
  have e5:a0.Nodup:=by
   apply a3 _ (fr 5) (B8 5)
   ·intro m _;apply a3 _ (fr 5) (B8 5)
    ·intro i _;exact c5 (fun c=>(m,i,c)) (fr 64) (fun _ _ h=>by injection h with _ J;injection J) (B8 64)
    ·intro e _ d _ c4 p e3 e1;rcases List.mem_map.mp e3 with⟨_,_,rfl⟩
     rcases List.mem_map.mp e1 with⟨_,_,d2⟩
     injection d2 with _ J;injection J with B _;exact c4 B.symm
   ·intro k _ j _ c4 p e3 e1;rcases List.mem_flatMap.mp e3 with⟨_,_,e2⟩
    rcases List.mem_map.mp e2 with⟨_,_,rfl⟩
    rcases List.mem_flatMap.mp e1 with⟨_,_,e0⟩
    rcases List.mem_map.mp e0 with⟨_,_,d2⟩
    injection d2 with C _;exact c4 C.symm
  rw[j7 a0 e5 _ (c0 x y z)]
  ·simp[k4]
  ·intro p _ c4;cases s p.1 p.2.1 p.2.2
   ·rfl
   ·simp only[↓reduceIte,k4,decide_eq_false_iff_not]
    intro⟨K,J,I⟩;apply c4
    rcases p with⟨u,t,r⟩
    simp only at K J I
    subst K;subst J;subst I;rfl
 rw[c9]
 exact c3 a0 (fun _ _ _=>false) (by rw[b3,b2])
def m6 (a b u:State):Prop:=b=pi (rho u) /\ a=dT u
theorem D7 (a b:State):(∀s:State,sD a s=sD b (pi (rho (theta s))))<->∃u:State,m6 a b u:=by
 constructor
 ·intro h;refine⟨v9 b,(H1 b).symm,?_⟩
  funext x y z;have e:=h (k4 x y z);rw[u4,n9]at e
  exact e
 ·rintro⟨u,rfl,rfl⟩;have a2:sD (dT u) (fun _ _ _=>false)=false:=by
   rw[j3]
   have g:∀x y,b5 (fr 64) (fun z=>Bool.and (dT u x y z) false) false=false:=by
    intro x y;rw[d0 _ _ (fun _=>false) (fun z _=>Bool.and_false _)];exact d7 _
   have f:∀x,b5 (fr 5) (fun y=>b5 (fr 64) (fun z=>Bool.and (dT u x y z) false) false) false=false:=by
    intro x;rw[d0 _ _ (fun _=>false) (fun y _=>g x y)];exact d7 _
   rw[d0 _ _ (fun _=>false) (fun x _=>f x)];exact d7 _
  have a0:pi (rho (theta (fun _ _ _=>false)))=fun _ _ _=>false:=by
   funext x y z;rfl
  have a1:sD (pi (rho u)) (pi (rho (theta (fun _ _ _=>false))))=false:=by
   rw[a0,j3]
   have g:∀x y,b5 (fr 64) (fun z=>Bool.and (pi (rho u) x y z) false) false=false:=by
    intro x y;rw[d0 _ _ (fun _=>false) (fun z _=>Bool.and_false _)];exact d7 _
   have f:∀x,b5 (fr 5) (fun y=>b5 (fr 64) (fun z=>Bool.and (pi (rho u) x y z) false) false) false=false:=by
    intro x;rw[d0 _ _ (fun _=>false) (fun y _=>g x y)];exact d7 _
   rw[d0 _ _ (fun _=>false) (fun x _=>f x)];exact d7 _
  exact A9 (fun s=>sD (dT u) s) (fun s=>sD (pi (rho u)) (pi (rho (theta s)))) a2 a1 (fun d c=>n3 _ d c) (fun d c=>by rw[R5,C9,n3]) (fun x y z=>by rw[u4,n9,A8])
abbrev V:=X->Bool
def E7 (a b:V):Bool:=Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.and (a ⟨0,D⟩) (b ⟨0,D⟩)) (Bool.and (a ⟨1,D⟩) (b ⟨1,D⟩))) (Bool.and (a ⟨2,D⟩) (b ⟨2,D⟩))) (Bool.and (a ⟨3,D⟩) (b ⟨3,D⟩))) (Bool.and (a ⟨4,D⟩) (b ⟨4,D⟩))
def rW (a b:V):Int:=(List.range 32).foldl (fun a0 n=>
  let v:V:=fun x=>n.testBit x.val;a0+if E7 a v=E7 b (fun x=>chi (fun t _ _=>v t) x ⟨0,D⟩ ⟨0,D⟩)
     then (1:Int)else -1) 0
def rN (a:V):Bool:=a ⟨0,D⟩||a ⟨1,D⟩||a ⟨2,D⟩||a ⟨3,D⟩||a ⟨4,D⟩
def rP (a:V):Nat:=f6 (fun x=>d6 (a x))
def q5 (e d c b a:Bool):V:=fun x=>
 match x.val with
 |0=>e|1=>d|2=>c|3=>b|_=>a
theorem n7 (a:V):a=q5 (a ⟨0,D⟩) (a ⟨1,D⟩) (a ⟨2,D⟩) (a ⟨3,D⟩) (a ⟨4,D⟩):=by
 funext x;rcases x with⟨v,b⟩
 match v with
 |0=>rfl|1=>rfl|2=>rfl|3=>rfl|4=>rfl
def m9 (b:V):Nat:=if rN b=false then 0 else if rP b=1 then 1 else if rP b=2 /\((b ⟨0,D⟩&&b ⟨1,D⟩)||(b ⟨1,D⟩&&b ⟨2,D⟩)||(b ⟨2,D⟩&&b ⟨3,D⟩)||(b ⟨3,D⟩&&b ⟨4,D⟩)||(b ⟨4,D⟩&&b ⟨0,D⟩))then 1 else 2
def u5 (v:Fin 32) (x:X):Bool:=Bool.xor (v.val.testBit x.val) (Bool.and (!(v.val.testBit ((x.val+1)%5))) (v.val.testBit ((x.val+2)%5)))
theorem D8 (n:Nat) (a:n<32) (x:X):chi (fun t _ _=>n.testBit t.val) x ⟨0,D⟩ ⟨0,D⟩=u5 ⟨n,a⟩ x:=rfl
def V1 (a b:Fin 32):Int:=(fr 32).foldl (fun a0 v=>
  let lhs:=
   Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.and (a.val.testBit 0) (v.val.testBit 0)) (Bool.and (a.val.testBit 1) (v.val.testBit 1))) (Bool.and (a.val.testBit 2) (v.val.testBit 2))) (Bool.and (a.val.testBit 3) (v.val.testBit 3))) (Bool.and (a.val.testBit 4) (v.val.testBit 4))
  let rhs:=
   Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.and (b.val.testBit 0) (u5 v ⟨0,D⟩)) (Bool.and (b.val.testBit 1) (u5 v ⟨1,D⟩))) (Bool.and (b.val.testBit 2) (u5 v ⟨2,D⟩))) (Bool.and (b.val.testBit 3) (u5 v ⟨3,D⟩))) (Bool.and (b.val.testBit 4) (u5 v ⟨4,D⟩))
  a0+if lhs=rhs then (1:Int)else -1) 0
def p7 (m:Fin 32):V:=fun x=>m.val.testBit x.val
def u6 (a:V):Fin 32:=⟨d6 (a ⟨0,D⟩)+2*d6 (a ⟨1,D⟩)+4*d6 (a ⟨2,D⟩)+8*d6 (a ⟨3,D⟩)+16*d6 (a ⟨4,D⟩),by
  have f:d6 (a ⟨0,D⟩)<=1:=by cases a ⟨0,D⟩<;>decide
  have e:d6 (a ⟨1,D⟩)<=1:=by cases a ⟨1,D⟩<;>decide
  have d:d6 (a ⟨2,D⟩)<=1:=by cases a ⟨2,D⟩<;>decide
  have c:d6 (a ⟨3,D⟩)<=1:=by cases a ⟨3,D⟩<;>decide
  have b:d6 (a ⟨4,D⟩)<=1:=by cases a ⟨4,D⟩<;>decide
  omega⟩
theorem f7 (a:V):p7 (u6 a)=a:=by
 funext x;have a0:∀f e d c b:Bool,∀i:X,p7 (u6 (q5 f e d c b)) i=q5 f e d c b i:=by decide
 rw[n7 a]
 exact a0 _ _ _ _ _ x
theorem u7 (a b:Fin 32):rW (p7 a) (p7 b)=V1 a b:=by
 unfold rW V1 E7 p7;have a1:List.range 32=(fr 32).map Fin.val:=by decide
 rw[a1,List.foldl_map]
 have a2:∀(l:List (Fin 32)) (a0:Int),l.foldl (fun a0 v=>a0+if Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.and (a.val.testBit 0) (v.val.testBit 0)) (Bool.and (a.val.testBit 1) (v.val.testBit 1))) (Bool.and (a.val.testBit 2) (v.val.testBit 2))) (Bool.and (a.val.testBit 3) (v.val.testBit 3))) (Bool.and (a.val.testBit 4) (v.val.testBit 4))=Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.and (b.val.testBit 0) (chi (fun t _ _=>v.val.testBit t.val) ⟨0,D⟩ ⟨0,D⟩ ⟨0,D⟩)) (Bool.and (b.val.testBit 1) (chi (fun t _ _=>v.val.testBit t.val) ⟨1,D⟩ ⟨0,D⟩ ⟨0,D⟩))) (Bool.and (b.val.testBit 2) (chi (fun t _ _=>v.val.testBit t.val) ⟨2,D⟩ ⟨0,D⟩ ⟨0,D⟩))) (Bool.and (b.val.testBit 3) (chi (fun t _ _=>v.val.testBit t.val) ⟨3,D⟩ ⟨0,D⟩ ⟨0,D⟩))) (Bool.and (b.val.testBit 4) (chi (fun t _ _=>v.val.testBit t.val) ⟨4,D⟩ ⟨0,D⟩ ⟨0,D⟩)) then (1:Int)else -1) a0=l.foldl (fun a0 v=>a0+if Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.and (a.val.testBit 0) (v.val.testBit 0)) (Bool.and (a.val.testBit 1) (v.val.testBit 1))) (Bool.and (a.val.testBit 2) (v.val.testBit 2))) (Bool.and (a.val.testBit 3) (v.val.testBit 3))) (Bool.and (a.val.testBit 4) (v.val.testBit 4))=Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.and (b.val.testBit 0) (u5 v ⟨0,D⟩)) (Bool.and (b.val.testBit 1) (u5 v ⟨1,D⟩))) (Bool.and (b.val.testBit 2) (u5 v ⟨2,D⟩))) (Bool.and (b.val.testBit 3) (u5 v ⟨3,D⟩))) (Bool.and (b.val.testBit 4) (u5 v ⟨4,D⟩)) then (1:Int)else -1) a0:=by
  intro l;induction l with
  |nil=>intro a0;rfl
  |cons e c d=>
   intro a0;simp only[List.foldl_cons,D8 e.val e.isLt]
   exact d _
 exact a2 (fr 32) 0
theorem D0 {P:Fin 32->Prop} (k:P ⟨0,D⟩) (j:P ⟨1,D⟩) (i:P ⟨2,D⟩) (h:P ⟨3,D⟩) (g:P ⟨4,D⟩) (f:P ⟨5,D⟩) (e:P ⟨6,D⟩) (d:P ⟨7,D⟩) (c:P ⟨8,D⟩) (b:P ⟨9,D⟩) (d2:P ⟨10,D⟩) (d1:P ⟨11,D⟩) (c9:P ⟨12,D⟩) (c8:P ⟨13,D⟩) (c7:P ⟨14,D⟩) (c6:P ⟨15,D⟩) (c5:P ⟨16,D⟩) (c4:P ⟨17,D⟩) (c3:P ⟨18,D⟩) (c2:P ⟨19,D⟩) (c1:P ⟨20,D⟩) (c0:P ⟨21,D⟩) (b4:P ⟨22,D⟩) (b3:P ⟨23,D⟩) (b2:P ⟨24,D⟩) (b1:P ⟨25,D⟩) (b0:P ⟨26,D⟩) (a4:P ⟨27,D⟩) (a3:P ⟨28,D⟩) (a2:P ⟨29,D⟩) (a1:P ⟨30,D⟩) (a0:P ⟨31,D⟩) (x:Fin 32):P x:=by
 rcases x with⟨v,a⟩
 match v,a with
 |0,_=>exact k|1,_=>exact j|2,_=>exact i|3,_=>exact h
 |4,_=>exact g|5,_=>exact f|6,_=>exact e|7,_=>exact d
 |8,_=>exact c|9,_=>exact b|10,_=>exact d2|11,_=>exact d1
 |12,_=>exact c9|13,_=>exact c8|14,_=>exact c7|15,_=>exact c6
 |16,_=>exact c5|17,_=>exact c4|18,_=>exact c3|19,_=>exact c2
 |20,_=>exact c1|21,_=>exact c0|22,_=>exact b4|23,_=>exact b3
 |24,_=>exact b2|25,_=>exact b1|26,_=>exact b0|27,_=>exact a4
 |28,_=>exact a3|29,_=>exact a2|30,_=>exact a1|31,_=>exact a0
 |_+32,a=>exact absurd a (by omega)
theorem n8 {P:X->Prop} (f:P ⟨0,D⟩) (e:P ⟨1,D⟩) (d:P ⟨2,D⟩) (c:P ⟨3,D⟩) (b:P ⟨4,D⟩) (x:X):P x:=by
 rcases x with⟨v,a⟩
 match v,a with
 |0,_=>exact f|1,_=>exact e|2,_=>exact d|3,_=>exact c|4,_=>exact b
 |_+5,a=>exact absurd a (by omega)
theorem H3 (p:X->Bool) (a0:∀a b c:X,a≠b->a≠c->b≠c->p a=true->p b=true->p c=true->False):f6 (fun y=>d6 (p y))<=2:=by
 have e:∀j i h g f:Bool,(∀a b c:X,a≠b->a≠c->b≠c->q5 j i h g f a=true->q5 j i h g f b=true->q5 j i h g f c=true->False)->f6 (fun y=>d6 (q5 j i h g f y))<=2:=by decide
 have d:=n7 p;rw[d]at a0 ⊢
 exact e _ _ _ _ _ a0
theorem P7 (p:X->Bool) (e:f6 (fun y=>d6 (p y))=2):∃a b:X,a≠b /\ p a=true /\ p b=true:=by
 have d:∀j i h g f:Bool,f6 (fun y=>d6 (q5 j i h g f y))=2->∃a b:X,a≠b /\ q5 j i h g f a=true /\ q5 j i h g f b=true:=by decide
 have c:=n7 p;rw[c]at e ⊢
 exact d _ _ _ _ _ e
theorem t0:∀a b:Fin 32,
  let A:=p7 a
  let B:=p7 b
  let W:=V1 a b;W≠0->
   rN A=rN B /\
   2^(2*m9 B)*(W*W)=1024 /\
   (rN B=true->m9 B=1 \/ m9 B=2) /\
   rP B+d6 (rN B)<=3*m9 B:=by
 intro a b;revert a;revert b
 apply D0<;>decide
def B0 (b:V):X:=if b ⟨0,D⟩&&b ⟨4,D⟩then ⟨4,D⟩ else if b ⟨0,D⟩then ⟨0,D⟩ else if b ⟨1,D⟩then ⟨1,D⟩ else if b ⟨2,D⟩then ⟨2,D⟩ else if b ⟨3,D⟩then ⟨3,D⟩ else ⟨4,D⟩
theorem y9:∀a b:Fin 32,V1 a b≠0->m9 (p7 b)=1->p7 a (B0 (p7 b))=true:=by
 intro a b;revert a;revert b
 apply D0<;>decide
theorem g5 (a b:V) (a0:rW a b≠0) (c:m9 b=1):a (B0 b)=true:=by
 have e:=f7 a;have d:=f7 b;rw[<- e]at a0 ⊢
 rw[<- d]at a0 c ⊢
 rw[u7]at a0
 exact y9 (u6 a) (u6 b) a0 c
theorem w0:∀a b:Fin 32,
  let A:=p7 a
  let B:=p7 b
  let C:V:=fun x=>Bool.xor (A x) (B x);m9 A=1->m9 B=1->m9 C=1->
   rP A+rP B+rP C=4 /\
   (∃x:X,(B0 A=x /\ B0 B=x /\ B0 C=E5 x ⟨1,D⟩) \/(B0 A=x /\ B0 B=E5 x ⟨1,D⟩ /\ B0 C=x) \/(B0 A=E5 x ⟨1,D⟩ /\ B0 B=x /\ B0 C=x)):=by
 intro a b;revert b;revert a
 apply D0<;>decide
def rA (a:State) (y:X) (z:Z):Bool:=rN (fun x=>a x y z)
def sR (a:State) (z:Z):Nat:=f6 (fun y=>d6 (rA a y z))
def nR (a:State):Nat:=l0 (fun z=>sR a z)
def sB (a:State) (z:Z):Nat:=f6 (fun y=>f6 (fun x=>d6 (a x y z)))
def bC (a:State):Nat:=l0 (fun z=>sB a z)
def s7 (a:State):Nat:=l0 (fun z=>f6 (fun y=>m9 (fun x=>a x y z)))
def l4 (u:State):Prop:=∀x:X,∀z:Z,column u x z=false
def f8 (u:State) (z:Z):Prop:=∃x:X,column u x z=true
def v6 (u:State) (x:X) (z:Z):Prop:=column u (xy (x.val+1)) z≠column u (xy (x.val+4)) (zcoord (z.val+1))
theorem S6 (a:State) (y:X) (z:Z):rA a y z=true<->∃x:X,a x y z=true:=by
 unfold rA rN;dsimp only;constructor
 ·intro h;cases i:a 0 y z
  ·cases g:a 1 y z
   ·cases f:a 2 y z
    ·cases e:a 3 y z
     ·cases d:a 4 y z
      ·rw[show a ⟨0,D⟩ y z=false from i,
         show a ⟨1,D⟩ y z=false from g,
         show a ⟨2,D⟩ y z=false from f,
         show a ⟨3,D⟩ y z=false from e,
         show a ⟨4,D⟩ y z=false from d]at h
       cases h
      ·exact⟨4,d⟩
     ·exact⟨3,e⟩
    ·exact⟨2,f⟩
   ·exact⟨1,g⟩
  ·exact⟨0,i⟩
 ·rintro⟨⟨v,c⟩,b⟩
  match v with
  |0=>exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl b)))))))
  |1=>exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr b)))))))
  |2=>exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr b)))))
  |3=>exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr b)))
  |4=>exact Bool.or_eq_true_iff.mpr (Or.inr b)
theorem p5 {a:State} {x y:X} {z:Z} (h:a x y z=true):rA a y z=true:=(S6 a y z).mpr ⟨x,h⟩
theorem P8 {a:State} {y:X} {z:Z} (h:rA a y z=false) (x:X):a x y z=false:=by
 cases b:a x y z with
 |false=>rfl
 |true=>
  have:=p5 b
  rw[h]at this;cases this
theorem sL {a b u:State} (e:m6 a b u) (x y:X) (z:Z):b y (a9 x y) (a8 z (b6 x y))=u x y z:=by
 have h:=congrFun (congrFun (congrFun (A8 u) x) y) z;rw[<- e.1]at h
 exact h
theorem iL {a b u:State} (e:m6 a b u) {y t:X} {z:Z} (h:b y t z=true):u (d8 t y) y (a7 z (b6 (d8 t y) y))=true:=by
 have c:=sL e (d8 t y) y (a7 z (b6 (d8 t y) y));rw[t9,i3]at c
 rw[<- c];exact h
theorem sE {a b u:State} (e:m6 a b u) (h:l4 u):a=u:=by
 funext x y z;rw[e.2]
 unfold dT;rw[h _ _,h _ _]
 cases u x y z<;>rfl
theorem lP {u:State} {x y:X} {z:Z} (d:column u x z=false) (b:u x y z=true):∃v:X,v≠y /\ u x v z=true:=by
 exact q7 fun a2=>by
  have a0:∀v:X,v≠y->u x v z=false:=fun v a=>by
   cases h:u x v z with
   |false=>rfl
   |true=>exact absurd ⟨v,a,h⟩ a2
  have c:(fun v:X=>u x v z)=(fun v=>decide (v=y)):=by
   funext v;by_cases a:v=y
   ·subst a;simp[b]
   ·simp[a0 v a,a]
  have a1:∀y:X,((((decide ((0:X)=y)^^decide ((1:X)=y))^^decide ((2:X)=y))^^
     decide ((3:X)=y))^^decide ((4:X)=y))=true:=by decide
  have j:=congrFun c 0;have i:=congrFun c 1;have g:=congrFun c 2;have f:=congrFun c 3;have e:=congrFun c 4;unfold column at d;rw[j,i,g,f,e,a1 y]at d
  cases d
theorem w5 {u:State} {x:X} {z:Z} (a:column u x z=true):∃y:X,u x y z=true:=by
 exact q7 fun a0=>by
  have b:∀y:X,u x y z=false:=fun y=>by
   cases h:u x y z with
   |false=>rfl
   |true=>exact absurd ⟨y,h⟩ a0
  unfold column at a;rw[b _,b _,b _,b _,b _]at a
  cases a
theorem g6 {a:State} {y:X} {z:Z} (h:rA a y z=true):1<=sR a z:=by
 have c:=s5 (fun b=>d6 (rA a b z)) y;rw[h]at c;exact c
theorem o9 {a:State} (e:l4 a) {y:X} {z:Z} (h:rA a y z=true):2<=sR a z:=by
 obtain⟨x,c⟩:=(S6 a y z).mp h;obtain⟨v,a0,d⟩:=lP (e x z) c;have f:=N1 (fun b=>d6 (rA a b z)) a0;rw[p5 d,h]at f
 exact f
theorem t3 (a:State) (z:Z):sR a z=0<->∀y:X,rA a y z=false:=by
 constructor
 ·intro h y;cases b:rA a y z with
  |false=>rfl
  |true=>have:=g6 b;omega
 ·intro h;unfold sR;rw[l8];simp[h,d6]
theorem j8 (a:State) (z:Z):sR a z<=nR a:=M2 (sR a) z
theorem r7 (a:State) {c b:Z} (a0:c≠b):sR a c+sR a b<=nR a:=M3 (sR a) a0
theorem E8 (a:State) {d c b:Z} (a2:d≠c) (a1:d≠b) (a0:c≠b):sR a d+sR a c+sR a b<=nR a:=H0 (sR a) a2 a1 a0
theorem l9 (a:State):nR a<=bC a:=by
 unfold nR bC;apply u3;intro z
 unfold sR sB;apply o5;intro y
 cases h:rA a y z with
 |false=>simp[d6]
 |true=>
  obtain⟨x,c⟩:=(S6 a y z).mp h;have d:=s5 (fun b=>d6 (a b y z)) x;rw[c]at d;exact d
theorem p8 (a:State):bC a<=5*nR a:=by
 unfold bC nR;rw[<- L6]
 apply u3;intro z;unfold sB sR;rw[<- N0]
 apply o5;intro y;cases h:rA a y z with
 |false=>
  have a0:=P8 h;rw[l8];simp[a0,d6]
 |true=>
  have a1:f6 (fun x=>d6 (a x y z))<=f6 (fun _=>1):=o5 _ _ (fun x=>by cases a x y z<;>decide)
  have b:f6 (fun _=>1)=5:=by decide
  have c:d6 true=1:=rfl;rw[c];omega
def aR:List (X×Z):=(fr 64).flatMap fun z=>(fr 5).map fun y=>(y,z)
theorem d5 (y:X) (z:Z):(y,z)∈aR:=by
 simp only[aR,List.mem_flatMap,List.mem_map]
 exact⟨z,s8 z,y,s8 y,rfl⟩
theorem d9:aR.Nodup:=by
 have a4:∀{α:Type} {g f:List α},g.Nodup->f.Nodup->(∀a∈g,a∉f)->(g++f).Nodup:=by
  intro α g f r q a3;induction g with
  |nil=>exact q
  |cons m e i=>
   rw[List.cons_append,List.nodup_cons]
   rw[List.nodup_cons]at r
   refine⟨?_,i r.2 (fun a o=>a3 a (List.mem_cons_of_mem _ o))⟩
   intro b0;rcases List.mem_append.mp b0 with h|h
   ·exact r.1 h
   ·exact a3 m (List.mem_cons_self ..) h
 have b2:∀{α β:Type} (s:α->β) (l:List α),(∀a b,s a=s b->a=b)->l.Nodup->(l.map s).Nodup:=by
  intro α β s l b4 k;induction l with
  |nil=>exact List.nodup_nil
  |cons m e i=>
   rw[List.map_cons,List.nodup_cons]
   rw[List.nodup_cons]at k
   refine⟨?_,i k.2⟩
   intro b0;rcases List.mem_map.mp b0 with⟨a,o,c0⟩
   exact k.1 (b4 a m c0▸o)
 have a0:∀{α β:Type} (s:α->List β) (l:List α),l.Nodup->(∀a∈l,(s a).Nodup)->(∀u∈l,∀t∈l,u≠t->∀b∈s u,b∉s t)->(l.flatMap s).Nodup:=by
  intro α β s l k b1 a3;induction l with
  |nil=>exact List.nodup_nil
  |cons m e i=>
   rw[List.flatMap_cons]
   rw[List.nodup_cons]at k
   apply a4 (b1 m (List.mem_cons_self ..))
   ·exact i k.2 (fun a o=>b1 a (List.mem_cons_of_mem _ o)) (fun u c5 t c4 b3=>a3 u (List.mem_cons_of_mem _ c5) t (List.mem_cons_of_mem _ c4) b3)
   ·intro b n b0;rcases List.mem_flatMap.mp b0 with⟨a,o,c3⟩
    have b3:m≠a:=fun h=>k.1 (h▸o);exact a3 m (List.mem_cons_self ..) a (List.mem_cons_of_mem _ o) b3 b n c3
 apply a0 _ (fr 64) (B8 64)
 ·intro z _;exact b2 (fun y=>(y,z)) (fr 5) (fun _ _ h=>by injection h) (B8 5)
 ·intro d _ c _ b3 p c2 c1;rcases List.mem_map.mp c2 with⟨_,_,rfl⟩
  rcases List.mem_map.mp c1 with⟨_,_,c0⟩
  injection c0 with _ j;exact b3 j.symm
theorem R1 (f:X->Z->Nat):aR.foldl (fun a0 p=>a0+f p.1 p.2) 0=l0 (fun z=>f6 (fun y=>f y z)):=by
 unfold aR l0 f6;have a1:∀(b:List Z) (a0:Nat),(b.flatMap fun z=>(fr 5).map fun y=>(y,z)).foldl (fun a0 p=>a0+f p.1 p.2) a0=b.foldl (fun a0 z=>a0+(fr 5).foldl (fun a0 y=>a0+f y z) 0) a0:=by
  intro b;induction b with
  |nil=>intro a0;rfl
  |cons z a c=>
   intro a0;rw[List.flatMap_cons,List.foldl_append,List.foldl_map,List.foldl_cons]
   have a2:=i9 (fr 5) (fun y=>f y z) a0;change(a.flatMap fun z=>(fr 5).map fun y=>(y,z)).foldl (fun a0 p=>a0+f p.1 p.2) ((fr 5).foldl (fun a0 y=>a0+f y z) a0)=_;rw[a2]
   exact c _
 exact a1 (fr 64) 0
theorem g7 (a:State):nR a=aR.foldl (fun a0 p=>a0+d6 (rA a p.1 p.2)) 0:=(R1 (fun y z=>d6 (rA a y z))).symm
theorem n6 {a b u:State} (e:m6 a b u):bC b=bC u:=by
 let a0:List (X×X×Z):=
  (fr 64).flatMap fun z=>(fr 5).flatMap fun y=>(fr 5).map fun x=>(x,y,z)
 have c0:∀x y z,(x,y,z)∈a0:=by
  intro x y z;simp only[a0,List.mem_flatMap,List.mem_map]
  exact⟨z,s8 z,y,s8 y,x,s8 x,rfl⟩
 have b2:a0.Nodup:=by
  have b1:∀{α:Type} {q o:List α},q.Nodup->o.Nodup->(∀a∈q,a∉o)->(q++o).Nodup:=by
   intro α q o I H b0;induction q with
   |nil=>exact H
   |cons E k r=>
    rw[List.cons_append,List.nodup_cons];rw[List.nodup_cons]at I
    refine⟨?_,r I.2 (fun a G=>b0 a (List.mem_cons_of_mem _ G))⟩
    intro c1;rcases List.mem_append.mp c1 with h|h
    ·exact I.1 h
    ·exact b0 E (List.mem_cons_self ..) h
  have c3:∀{α β:Type} (J:α->β) (l:List α),(∀a b,J a=J b->a=b)->l.Nodup->(l.map J).Nodup:=by
   intro α β J l e2 C;induction l with
   |nil=>exact List.nodup_nil
   |cons E k r=>
    rw[List.map_cons,List.nodup_cons];rw[List.nodup_cons]at C
    refine⟨?_,r C.2⟩
    intro c1;rcases List.mem_map.mp c1 with⟨a,G,c4⟩;exact C.1 (e2 a E c4▸G)
  have a4:∀{α β:Type} (J:α->List β) (l:List α),l.Nodup->(∀a∈l,(J a).Nodup)->(∀L∈l,∀K∈l,L≠K->∀b∈J L,b∉J K)->(l.flatMap J).Nodup:=by
   intro α β J l C c2 b0;induction l with
   |nil=>exact List.nodup_nil
   |cons E k r=>
    rw[List.flatMap_cons];rw[List.nodup_cons]at C
    apply b1 (c2 E (List.mem_cons_self ..))
    ·exact r C.2 (fun a G=>c2 a (List.mem_cons_of_mem _ G)) (fun L e7 K e6 c6=>b0 L (List.mem_cons_of_mem _ e7) K (List.mem_cons_of_mem _ e6) c6)
    ·intro b F c1;rcases List.mem_flatMap.mp c1 with⟨a,G,e5⟩
     exact b0 E (List.mem_cons_self ..) a (List.mem_cons_of_mem _ G) (fun h=>C.1 (h▸G)) b F e5
  apply a4 _ (fr 64) (B8 64)
  ·intro z _;apply a4 _ (fr 5) (B8 5)
   ·intro y _;exact c3 (fun x=>(x,y,z)) (fr 5) (fun _ _ h=>by injection h) (B8 5)
   ·intro g _ f _ c6 p e1 d2;rcases List.mem_map.mp e1 with⟨_,_,rfl⟩
    rcases List.mem_map.mp d2 with⟨_,_,c4⟩
    injection c4 with _ H;injection H with w _;exact c6 w.symm
  ·intro d _ c _ c6 p e1 d2;rcases List.mem_flatMap.mp e1 with⟨_,_,e0⟩
   rcases List.mem_map.mp e0 with⟨_,_,rfl⟩
   rcases List.mem_flatMap.mp d2 with⟨_,_,d1⟩
   rcases List.mem_map.mp d1 with⟨_,_,c4⟩
   injection c4 with _ H;injection H with _ v;exact c6 v.symm
 have b3:∀s:State,bC s=a0.foldl (fun a3 p=>a3+d6 (s p.1 p.2.1 p.2.2)) 0:=by
  intro s;unfold bC sB l0 f6;have I:∀(n:List X) (z:Z) (a3:Nat),(n.flatMap fun y=>(fr 5).map fun x=>(x,y,z)).foldl (fun a3 p=>a3+d6 (s p.1 p.2.1 p.2.2)) a3=n.foldl (fun a3 y=>a3+(fr 5).foldl (fun a3 x=>a3+d6 (s x y z)) 0) a3:=by
   intro n z;induction n with
   |nil=>intro a3;rfl
   |cons y k r=>
    intro a3;rw[List.flatMap_cons,List.foldl_append,List.foldl_map,List.foldl_cons]
    have c9:=i9 (fr 5) (fun x=>d6 (s x y z)) a3;change(k.flatMap fun y=>(fr 5).map fun x=>(x,y,z)).foldl (fun a3 p=>a3+d6 (s p.1 p.2.1 p.2.2)) ((fr 5).foldl (fun a3 x=>a3+d6 (s x y z)) a3)=_;rw[c9]
    exact r _
  have H:∀(m:List Z) (a3:Nat),(m.flatMap fun z=>(fr 5).flatMap fun y=>(fr 5).map fun x=>(x,y,z)).foldl (fun a3 p=>a3+d6 (s p.1 p.2.1 p.2.2)) a3=m.foldl (fun a3 z=>a3+(fr 5).foldl (fun a3 y=>a3+(fr 5).foldl (fun a3 x=>a3+d6 (s x y z)) 0) 0) a3:=by
   intro m;induction m with
   |nil=>intro a3;rfl
   |cons z k r=>
    intro a3;rw[List.flatMap_cons,List.foldl_append,List.foldl_cons,I (fr 5) z a3]
    have c9:=i9 (fr 5) (fun y=>(fr 5).foldl (fun a3 x=>a3+d6 (s x y z)) 0) a3;rw[c9]
    exact r _
  exact(H (fr 64) 0).symm
 rw[b3 b,b3 u]
 have e4:a0.foldl (fun a3 p=>a3+d6 (b p.1 p.2.1 p.2.2)) 0<=a0.foldl (fun a3 p=>a3+d6 (u p.1 p.2.1 p.2.2)) 0:=by
  apply s9 a0 a0 b2 b2 (fun p=>b p.1 p.2.1 p.2.2) (fun p=>u p.1 p.2.1 p.2.2) (fun p=>(d8 p.2.1 p.1,p.1,a7 p.2.2 (b6 (d8 p.2.1 p.1) p.1)))
  ·intro p _ B;exact⟨c0 _ _ _,iL e B⟩
  ·intro⟨j,g,d⟩ _ ⟨i,f,c⟩ _ _ _ c4;injection c4 with A b4
   injection b4 with w v
   subst w
   have c7:g=f:=by
    have:=ca (fun t=>a9 t j) A
    rw[t9,t9]at this;exact this
   subst c7
   have c5:d=c:=by
    have:=ca (fun t=>a8 t (b6 (d8 g j) j)) v
    rw[i3,i3]at this;exact this
   subst c5;rfl
 have e3:a0.foldl (fun a3 p=>a3+d6 (u p.1 p.2.1 p.2.2)) 0<=a0.foldl (fun a3 p=>a3+d6 (b p.1 p.2.1 p.2.2)) 0:=by
  apply s9 a0 a0 b2 b2 (fun p=>u p.1 p.2.1 p.2.2) (fun p=>b p.1 p.2.1 p.2.2) (fun p=>(p.2.1,a9 p.1 p.2.1,a8 p.2.2 (b6 p.1 p.2.1)))
  ·intro p _ B;exact⟨c0 _ _ _,by rw[sL e];exact B⟩
  ·intro⟨j,g,d⟩ _ ⟨i,f,c⟩ _ _ _ c4;injection c4 with w b4
   injection b4 with E v
   subst w
   have c8:j=i:=by
    have:=ca (fun t=>d8 t g) E
    rw[w9,w9]at this;exact this
   subst c8
   have c5:d=c:=by
    have:=ca (fun t=>a7 t (b6 j g)) v
    rw[u0,u0]at this;exact this
   subst c5;rfl
 omega
theorem T5 {a b u:State} (e:m6 a b u) (d:l4 u) (f:∃x y z,a x y z=true):2<=nR a /\ 2<=nR b:=by
 have a4:=sE e d;rw[a4]at f ⊢
 obtain⟨x,y,z,a1⟩:=f;obtain⟨v,a3,c⟩:=lP (d x z) a1;refine⟨?_,?_⟩
 ·have i:=o9 d (p5 a1);have h:=j8 u z;omega
 ·have a0:a8 z (b6 x y)≠a8 z (b6 x v):=fun a2=>a3 (f2 z x y x v a2).2.symm;have b1:b y (a9 x y) (a8 z (b6 x y))=true:=by rw[sL e];exact a1
  have b0:b v (a9 x v) (a8 z (b6 x v))=true:=by rw[sL e];exact c
  have i:=g6 (p5 b1);have h:=g6 (p5 b0);have g:=r7 b a0;omega
theorem S8 {a b u:State} (e:m6 a b u) (c:l4 u):nR b+nR a<=3*s7 a:=by
 have f:=l9 b;rw[n6 e,<- sE e c]at f
 have d:bC a+nR a<=3*s7 a:=by
  unfold bC nR s7;rw[<- L5,<- L6]
  apply u3;intro z;unfold sB sR;rw[<- G9,<- N0]
  apply o5;intro y;have a1:=(t0 (u6 (fun x=>a x y z)) (u6 (fun x=>a x y z)));have a0:∀m:Fin 32,rP (p7 m)+d6 (rN (p7 m))<=3*m9 (p7 m):=by
   decide
  have h:=a0 (u6 (fun x=>a x y z));rw[f7]at h
  exact h
 omega
theorem N3 {a b u:State} (e:m6 a b u) (M:l4 u) (N:nR a=3) (O:s7 a=3):nR b<=4:=by
 have k1:=sE e M;have h1:nR b<=bC a:=by
  have:=l9 b
  rw[n6 e,<- k1]at this;exact this
 have h5:∀y z,rA a y z=true->m9 (fun x=>a x y z)=1:=by
  intro y z h7;have i2:∀k d,d6 (rA a k d)<=m9 (fun x=>a x k d):=by
   intro k d;have R:∀m:Fin 32,d6 (rN (p7 m))<=m9 (p7 m):=by decide
   have h:=R (u6 (fun x=>a x k d));rw[f7]at h;exact h
  have e9:=i2 y z;rw[h7]at e9
  have x1:m9 (fun x=>a x y z)<=1:=by
   exact q7 fun x2=>by
    have h2:2<=m9 (fun x=>a x y z):=by omega
    have k2:nR a+1<=s7 a:=by
     have d1:∀d,sR a d<=f6 (fun k=>m9 (fun x=>a x k d)):=fun d=>o5 _ _ (fun k=>i2 k d);have e4:sR a z+1<=f6 (fun k=>m9 (fun x=>a x k z)):=by
      have c8:∀{α:Type} (l:List α) (f g:α->Nat) (n:α),n∈l->(∀x∈l,f x<=g x)->f n+1<=g n->l.foldl (fun e6 x=>e6+f x) 0+1<=l.foldl (fun e6 x=>e6+g x) 0:=by
       intro α l f g n c5 e5 c9;induction l with
       |nil=>cases c5
       |cons Q p I=>
        simp only[List.foldl_cons,Nat.zero_add]
        rw[i9 p f,i9 p g]
        have q2:=u2 p f g (fun x L=>e5 x (List.mem_cons_of_mem _ L));have r3:=e5 Q (List.mem_cons_self ..);rcases List.mem_cons.mp c5 with rfl|c7
        ·omega
        ·have:=I c7 (fun x L=>e5 x (List.mem_cons_of_mem _ L));omega
      exact c8 (fr 5) (fun k=>d6 (rA a k z)) (fun k=>m9 (fun x=>a x k z)) y (s8 y) (fun k _=>i2 k z) (by rw[h7];have h1:d6 true=1:=rfl;rw[h1];omega)
     have c8:∀{α:Type} (l:List α) (f g:α->Nat) (n:α),n∈l->(∀x∈l,f x<=g x)->f n+1<=g n->l.foldl (fun e6 x=>e6+f x) 0+1<=l.foldl (fun e6 x=>e6+g x) 0:=by
      intro α l f g n c5 e5 c9;induction l with
      |nil=>cases c5
      |cons Q p I=>
       simp only[List.foldl_cons,Nat.zero_add]
       rw[i9 p f,i9 p g]
       have q2:=u2 p f g (fun x L=>e5 x (List.mem_cons_of_mem _ L));have r3:=e5 Q (List.mem_cons_self ..);rcases List.mem_cons.mp c5 with rfl|c7
       ·omega
       ·have:=I c7 (fun x L=>e5 x (List.mem_cons_of_mem _ L));omega
     exact c8 (fr 64) (sR a) (fun d=>f6 (fun k=>m9 (fun x=>a x k d))) z (s8 z) (fun d _=>d1 d) e4
    omega
  have h1:d6 true=1:=rfl;rw[h1]at e9;omega
 have a4:l4 a:=k1▸M;obtain⟨c,i1⟩:∃c:Z,sR a c≠0:=by
  exact q7 fun r2=>by
   have j0:∀z,sR a z=0:=fun z=>q7 fun h=>r2 ⟨z,h⟩;have h0:nR a=0:=by
    unfold nR;rw[l3 _ (fun _=>0) j0];exact f1 _ 0
   omega
 have c6:∀z:Z,z≠c->sR a z=0:=by
  intro z f0;exact q7 fun r1=>by
   obtain⟨j,q1⟩:∃j,rA a j c=true:=by
    exact q7 fun h=>i1 ((t3 a c).mpr (fun y=>
     by cases K:rA a y c with|false=>rfl|true=>exact absurd ⟨y,K⟩ h))
   obtain⟨i,q0⟩:∃i,rA a i z=true:=by
    exact q7 fun h=>r1 ((t3 a z).mpr (fun y=>
     by cases K:rA a y z with|false=>rfl|true=>exact absurd ⟨y,K⟩ h))
   have g1:=o9 a4 q1;have g2:=o9 a4 q0;have g3:=r7 a f0.symm;omega
 have h9:sR a c=3:=by
  have s0:nR a=sR a c:=y8 (fr 64) (sR a) (B8 64) (s8 c) (fun z _ f0=>c6 z f0);omega
 have h8:bC a=sB a c:=by
  apply y8 (fr 64) (sB a) (B8 64) (s8 c)
  intro z _ f0;have l2:=(t3 a z).mp (c6 z f0);unfold sB;rw[l8];have h0:∀y,f6 (fun x=>d6 (a x y z))=0:=fun y=>by
   rw[l8];simp[P8 (l2 y),d6]
  simp[h0]
 have e7:sB a c<=4:=by
  have e8:∀x:X,((((a x ⟨0,D⟩ c^^a x ⟨1,D⟩ c)^^a x ⟨2,D⟩ c)^^a x ⟨3,D⟩ c)^^a x ⟨4,D⟩ c)=false:=fun x=>a4 x c
  let H:=u6 (fun x=>a x ⟨0,D⟩ c)
  let G:=u6 (fun x=>a x ⟨1,D⟩ c)
  let F:=u6 (fun x=>a x ⟨2,D⟩ c)
  let E:=u6 (fun x=>a x ⟨3,D⟩ c)
  let w:=u6 (fun x=>a x ⟨4,D⟩ c);have k0:∀y:X,rA a y c=false \/ m9 (fun x=>a x y c)=1:=fun y=>by
   cases h:rA a y c with
   |false=>exact Or.inl rfl
   |true=>exact Or.inr (h5 y c h)
  have Y:∀(f:X->V),f6 (fun y=>d6 (rN (f y)))=3->(∀y,rN (f y)=true->m9 (f y)=1)->(∀x,((((f ⟨0,D⟩ x^^f ⟨1,D⟩ x)^^f ⟨2,D⟩ x)^^f ⟨3,D⟩ x)^^f ⟨4,D⟩ x)=false)->f6 (fun y=>rP (f y))=4:=by
   intro f h6 a2 c5;have a1:∀(A B C:V),m9 A=1->m9 B=1->m9 C=1->(∀x,(A x^^B x)=C x)->rP A+rP B+rP C=4:=by
    intro A B C U T S s3;have j2:=f7 A;have j1:=f7 B;have v0:m9 (p7 (u6 A))=1:=by rw[j2];exact U
    have s2:m9 (p7 (u6 B))=1:=by rw[j1];exact T
    have l1:(fun x=>Bool.xor (p7 (u6 A) x) (p7 (u6 B) x))=C:=by
     funext x;rw[j2,j1,s3 x]
    have s1:m9 (fun x=>Bool.xor (p7 (u6 A) x) (p7 (u6 B) x))=1:=by
     rw[l1];exact S
    have h:=(w0 (u6 A) (u6 B) v0 s2 s1).1;rw[l1,j2,j1]at h
    exact h
   have a0:∀y,rN (f y)=false->(∀x,f y x=false) /\ rP (f y)=0:=by
    intro y J;have P:∀x,f y x=false:=by
     intro x;cases h:f y x with
     |false=>rfl
     |true=>
      have:rN (f y)=true:=(S6 (fun o k _=>f k o) y ⟨0,D⟩).mpr ⟨x,h⟩
      rw[J]at this;cases this
    refine⟨P,?_⟩
    unfold rP;rw[l8];simp[P,d6]
   have a3:∀(b0 b1 b2 b3 b4:Bool),((((b0^^b1)^^b2)^^b3)^^b4)=false->(b0=false->b1=false->(b2^^b3)=b4) /\(b0=false->b2=false->(b1^^b3)=b4) /\(b0=false->b3=false->(b1^^b2)=b4) /\(b0=false->b4=false->(b1^^b2)=b3) /\(b1=false->b2=false->(b0^^b3)=b4) /\(b1=false->b3=false->(b0^^b2)=b4) /\(b1=false->b4=false->(b0^^b2)=b3) /\(b2=false->b3=false->(b0^^b1)=b4) /\(b2=false->b4=false->(b0^^b1)=b3) /\(b3=false->b4=false->(b0^^b1)=b2):=by decide
   rw[l8]at h6 ⊢
   cases c0:rN (f ⟨0,D⟩)<;>
   cases c1:rN (f ⟨1,D⟩)<;>
   cases c2:rN (f ⟨2,D⟩)<;>
   cases c3:rN (f ⟨3,D⟩)<;>
   cases c4:rN (f ⟨4,D⟩)<;>
   simp only[c0,c1,c2,c3,c4,d6,Bool.false_eq_true,↓reduceIte]at h6<;>
   try omega
   ·have⟨e3,v⟩:=a0 ⟨0,D⟩ c0;have⟨e2,t⟩:=a0 ⟨1,D⟩ c1;rw[v,t];simp only[Nat.zero_add,Nat.add_zero]
    exact a1 _ _ _ (a2 _ c2) (a2 _ c3) (a2 _ c4) (fun x=>(a3 _ _ _ _ _ (c5 x)).1 (e3 x) (e2 x))
   ·have⟨e3,v⟩:=a0 ⟨0,D⟩ c0;have⟨e1,s⟩:=a0 ⟨2,D⟩ c2;rw[v,s];simp only[Nat.zero_add,Nat.add_zero]
    exact a1 _ _ _ (a2 _ c1) (a2 _ c3) (a2 _ c4) (fun x=>(a3 _ _ _ _ _ (c5 x)).2.1 (e3 x) (e1 x))
   ·have⟨e3,v⟩:=a0 ⟨0,D⟩ c0;have⟨e0,r⟩:=a0 ⟨3,D⟩ c3;rw[v,r];simp only[Nat.zero_add,Nat.add_zero]
    exact a1 _ _ _ (a2 _ c1) (a2 _ c2) (a2 _ c4) (fun x=>(a3 _ _ _ _ _ (c5 x)).2.2.1 (e3 x) (e0 x))
   ·have⟨e3,v⟩:=a0 ⟨0,D⟩ c0;have⟨d2,q⟩:=a0 ⟨4,D⟩ c4;rw[v,q];simp only[Nat.zero_add,Nat.add_zero]
    exact a1 _ _ _ (a2 _ c1) (a2 _ c2) (a2 _ c3) (fun x=>(a3 _ _ _ _ _ (c5 x)).2.2.2.1 (e3 x) (d2 x))
   ·have⟨e2,t⟩:=a0 ⟨1,D⟩ c1;have⟨e1,s⟩:=a0 ⟨2,D⟩ c2;rw[t,s];simp only[Nat.add_zero]
    exact a1 _ _ _ (a2 _ c0) (a2 _ c3) (a2 _ c4) (fun x=>(a3 _ _ _ _ _ (c5 x)).2.2.2.2.1 (e2 x) (e1 x))
   ·have⟨e2,t⟩:=a0 ⟨1,D⟩ c1;have⟨e0,r⟩:=a0 ⟨3,D⟩ c3;rw[t,r];simp only[Nat.add_zero]
    exact a1 _ _ _ (a2 _ c0) (a2 _ c2) (a2 _ c4) (fun x=>(a3 _ _ _ _ _ (c5 x)).2.2.2.2.2.1 (e2 x) (e0 x))
   ·have⟨e2,t⟩:=a0 ⟨1,D⟩ c1;have⟨d2,q⟩:=a0 ⟨4,D⟩ c4;rw[t,q];simp only[Nat.add_zero]
    exact a1 _ _ _ (a2 _ c0) (a2 _ c2) (a2 _ c3) (fun x=>(a3 _ _ _ _ _ (c5 x)).2.2.2.2.2.2.1 (e2 x) (d2 x))
   ·have⟨e1,s⟩:=a0 ⟨2,D⟩ c2;have⟨e0,r⟩:=a0 ⟨3,D⟩ c3;rw[s,r];simp only[Nat.add_zero]
    exact a1 _ _ _ (a2 _ c0) (a2 _ c1) (a2 _ c4) (fun x=>(a3 _ _ _ _ _ (c5 x)).2.2.2.2.2.2.2.1 (e1 x) (e0 x))
   ·have⟨e1,s⟩:=a0 ⟨2,D⟩ c2;have⟨d2,q⟩:=a0 ⟨4,D⟩ c4;rw[s,q];simp only[Nat.add_zero]
    exact a1 _ _ _ (a2 _ c0) (a2 _ c1) (a2 _ c3) (fun x=>(a3 _ _ _ _ _ (c5 x)).2.2.2.2.2.2.2.2.1 (e1 x) (d2 x))
   ·have⟨e0,r⟩:=a0 ⟨3,D⟩ c3;have⟨d2,q⟩:=a0 ⟨4,D⟩ c4;rw[r,q];simp only[Nat.add_zero]
    exact a1 _ _ _ (a2 _ c0) (a2 _ c1) (a2 _ c2) (fun x=>(a3 _ _ _ _ _ (c5 x)).2.2.2.2.2.2.2.2.2 (e0 x) (d2 x))
  have W:=Y (fun y x=>a x y c) h9 (fun y K=>h5 y c K) e8;exact Nat.le_of_eq W
 omega
def sC (a1 a0:X) (d:Z) (c:X):Bool:=
 let x:=d8 a1 c
 let a:=a7 ⟨0,D⟩ (b6 x c);(fr 5).any fun b=>
  decide (d8 a0 b=x /\ a7 d (b6 (d8 a0 b) b)=a)
def T6 (a1 a0 a:X):X:=⟨(3*(a1.val+5-a0.val)+a.val)%5,ml _ D⟩
def K1 (a0 a1 a:X):Z:=a7 (b6 (d8 a0 a) (T6 a0 a1 a)) (b6 (d8 a0 a) a)
theorem N4:∀a0 a1 b a:X,d8 a1 a=d8 a0 b<->a=T6 a0 a1 b:=by
 intro a0;revert a0
 apply n8<;>decide
theorem t4 (a1 a0:X) (f:Z) (b:X):sC a1 a0 f b=decide (f=K1 a1 a0 b):=by
 apply Bool.eq_iff_iff.mpr
 unfold sC K1;rw[List.any_eq_true,decide_eq_true_eq]
 constructor
 ·rintro⟨a,_,h⟩;rw[decide_eq_true_eq]at h
  have a2:=(N4 a1 a0 b a).mp h.1;subst a2
  have e:=h.2;rw[h.1]at e
  have c:=ca Fin.val e;apply fe;simp only[a7]at c ⊢;omega
 ·intro a3;refine⟨T6 a1 a0 b,s8 _,?_⟩
  rw[decide_eq_true_eq]
  have d:=(N4 a1 a0 b (T6 a1 a0 b)).mpr rfl;refine⟨d,?_⟩
  rw[d,a3]
  apply fe;simp only[a7];omega
theorem H4:∀a0 a1 a2 a4 a3:X,a2≠a4->a2≠a3->a4≠a3->K1 a0 a1 a2=K1 a0 a1 a4->K1 a0 a1 a2=K1 a0 a1 a3->a0=a1 /\ K1 a0 a1 a2=⟨0,D⟩:=by
 intro a0;revert a0
 apply n8<;>decide
theorem G0:∀a0 a2 a a1:X,a≠a1->K1 a0 a2 a=K1 a0 a2 a1->¬(a0=a2 /\ K1 a0 a2 a=⟨0,D⟩)->a7 ⟨0,D⟩ (b6 (d8 a0 a) a)≠a7 ⟨0,D⟩ (b6 (d8 a0 a1) a1):=by
 intro a0;revert a0
 apply n8<;>decide
theorem w1:∀a0 a1:X,∀l:Z,¬(a0=a1 /\ l=⟨0,D⟩)->f6 (fun d=>d6 (sC a0 a1 l d))<=2 /\(∀d a2:X,d≠a2->sC a0 a1 l d=true->sC a0 a1 l a2=true->a7 ⟨0,D⟩ (b6 (d8 a0 d) d)≠a7 ⟨0,D⟩ (b6 (d8 a0 a2) a2)):=by
 intro a0 a1 l a3;constructor
 ·apply H3 (fun d=>sC a0 a1 l d)
  intro a b c b2 b1 b0 j i g;rw[t4,decide_eq_true_eq]at j i g
  have f:=H4 a0 a1 a b c b2 b1 b0 (j.symm.trans i) (j.symm.trans g);exact a3 ⟨f.1,j.trans f.2⟩
 ·intro d a2 e k a4;rw[t4,decide_eq_true_eq]at k a4
  exact G0 a0 a1 d a2 e (k.symm.trans a4) (fun h=>a3 ⟨h.1,k.trans h.2⟩)
theorem N5 {a b u:State} (e:m6 a b u) (hu:l4 u) (hb:nR b<=2):bC u<=4 /\ nR a<=4 /\ nR a≠3:=by
 have U1:=sE e hu;by_cases p3:∃x y z,u x y z=true
 ·obtain⟨x0,y0,z0,h0⟩:=p3;obtain⟨v0,s3,Y5⟩:=lP (hu x0 z0) h0
  let r1:X×Z:=(a9 x0 y0,a8 z0 (b6 x0 y0))
  let r2:X×Z:=(a9 x0 v0,a8 z0 (b6 x0 v0));have Z2:rA b r1.1 r1.2=true:=p5 (show b y0 r1.1 r1.2=true by rw[sL e];exact h0)
  have Z1:rA b r2.1 r2.2=true:=p5 (show b v0 r2.1 r2.2=true by rw[sL e];exact Y5)
  have e1:r1≠r2:=fun h=>by
   have hz:=ca Prod.snd h;exact s3 (f2 z0 x0 y0 x0 v0 hz).2.symm
  have c2:∀y z,rA b y z=true->(y,z)=r1 \/ (y,z)=r2:=by
   intro y z X6;exact q7 fun k1=>by
    have e8:(y,z)≠r1:=fun h=>k1 (Or.inl h);have e7:(y,z)≠r2:=fun h=>k1 (Or.inr h);have h3:=n2 aR (fun p=>d6 (rA b p.1 p.2)) d9 (d5 y z) (d5 r1.1 r1.2) (d5 r2.1 r2.2) e8 e7 e1;rw[<- g7,X6,Z2,Z1]at h3
    have h1:d6 true=1:=rfl;rw[h1]at h3;omega
  let dz:=a7 r2.2 r1.2;have e9:¬(r1.1=r2.1 /\ dz=⟨0,D⟩):=by
   rintro⟨h1,h2⟩;apply e1
   have e5:r2.2=r1.2:=by
    have:=ca (fun t=>a8 t r1.2) h2
    rw[i3,r6,u1]at this;exact this
   exact Prod.ext h1 e5.symm
  have⟨p2,c8⟩:=w1 r1.1 r2.1 dz e9;have c0:∀x y z,u x y z=true->(a9 x y,a8 z (b6 x y))=r1->x=d8 r1.1 y /\ z=a7 r1.2 (b6 x y) /\ sC r1.1 r2.1 dz y=true:=by
   intro x y z Y6 c7;have h1:a9 x y=r1.1:=ca Prod.fst c7;have h2:a8 z (b6 x y)=r1.2:=ca Prod.snd c7;have hx:x=d8 r1.1 y:=by rw[<- h1,w9]
   have hz:z=a7 r1.2 (b6 x y):=by rw[<- h2,u0]
   refine⟨hx,hz,?_⟩
   obtain⟨v,c9,hv⟩:=lP (hu x z) Y6;have c1:=c2 (a9 x v) (a8 z (b6 x v)) (p5 (show b v (a9 x v) (a8 z (b6 x v))=true by rw[sL e];exact hv))
   have c3:(a9 x v,a8 z (b6 x v))=r2:=by
    rcases c1 with x1|j1
    ·exfalso
     have:=(ca Prod.snd x1).trans h2.symm
     exact c9 (f2 z x v x y this).2
    ·exact j1
   have e0:d8 r2.1 v=d8 r1.1 y:=by
    rw[<- hx,<- ca Prod.fst c3,w9]
   have e6:a7 dz (b6 (d8 r2.1 v) v)=a7 ⟨0,D⟩ (b6 (d8 r1.1 y) y):=by
    have h6:a8 z (b6 x v)=r2.2:=ca Prod.snd c3;rw[e0,<- hx]
    have W7:a7 r2.2 (b6 x v)=z:=by rw[<- h6,u0]
    apply fe
    have W3:=ca Fin.val h2;have h2v:=ca Fin.val h6;simp only[dz,a7,a8]at W3 h2v ⊢
    omega
   unfold sC;rw[List.any_eq_true]
   refine⟨v,s8 v,?_⟩
   rw[decide_eq_true_eq]
   exact⟨e0,e6⟩
  have b0:bC u<=4:=by
   have hb1:f6 (fun y=>d6 (b y r1.1 r1.2))<=2:=by
    have W8:=o5 (fun y=>d6 (b y r1.1 r1.2)) (fun y=>d6 (sC r1.1 r2.1 dz y)) (fun y=>by
     cases h:b y r1.1 r1.2 with
     |false=>simp[d6]
     |true=>
      have Y8:=iL e h;have c7:(a9 (d8 r1.1 y) y,a8 (a7 r1.2 (b6 (d8 r1.1 y) y)) (b6 (d8 r1.1 y) y))=r1:=by
       rw[t9,i3]
      have z2:=(c0 _ _ _ Y8 c7).2.2;rw[z2];exact Nat.le_refl _)
    omega
   have hb2:f6 (fun y=>d6 (b y r2.1 r2.2))<=2:=by
    let h7:=a7 r1.2 r2.2;have e3:¬(r2.1=r1.1 /\ h7=⟨0,D⟩):=by
     rintro⟨h1,h2⟩;apply e1
     have e5:r1.2=r2.2:=by
      have:=ca (fun t=>a8 t r2.2) h2
      rw[i3,r6,u1]at this;exact this
     exact Prod.ext h1.symm e5
    have Z0:=(w1 r2.1 r1.1 h7 e3).1;have W8:=o5 (fun y=>d6 (b y r2.1 r2.2)) (fun y=>d6 (sC r2.1 r1.1 h7 y)) (fun y=>by
     cases h:b y r2.1 r2.2 with
     |false=>simp[d6]
     |true=>
      have Y7:=iL e h;obtain⟨v,c9,hv⟩:=lP (hu _ _) Y7;have c1:=c2 (a9 (d8 r2.1 y) v) (a8 (a7 r2.2 (b6 (d8 r2.1 y) y)) (b6 (d8 r2.1 y) v)) (p5 (show b v (a9 (d8 r2.1 y) v) (a8 (a7 r2.2 (b6 (d8 r2.1 y) y)) (b6 (d8 r2.1 y) v))=true by rw[sL e];exact hv))
      have c4:(a9 (d8 r2.1 y) v,a8 (a7 r2.2 (b6 (d8 r2.1 y) y)) (b6 (d8 r2.1 y) v))=r1:=by
       rcases c1 with x1|j1
       ·exact x1
       ·exfalso
        have h6:=ca Prod.snd j1;have X5:a8 (a7 r2.2 (b6 (d8 r2.1 y) y)) (b6 (d8 r2.1 y) y)=r2.2:=i3 _ _;exact c9 (f2 _ _ v _ y (h6.trans X5.symm)).2
      have e0:d8 r1.1 v=d8 r2.1 y:=by
       rw[<- ca Prod.fst c4,w9]
      have e6:a7 h7 (b6 (d8 r1.1 v) v)=a7 ⟨0,D⟩ (b6 (d8 r2.1 y) y):=by
       have h6:a8 (a7 r2.2 (b6 (d8 r2.1 y) y)) (b6 (d8 r2.1 y) v)=r1.2:=ca Prod.snd c4;rw[e0]
       apply fe
       have W3:=ca Fin.val h6;simp only[h7,a7,a8]at W3 ⊢
       omega
      have z2:sC r2.1 r1.1 h7 y=true:=by
       unfold sC;rw[List.any_eq_true]
       refine⟨v,s8 v,?_⟩
       rw[decide_eq_true_eq]
       exact⟨e0,e6⟩
      rw[z2];exact Nat.le_refl _)
    omega
   have U2:bC b=f6 (fun x=>d6 (b x r1.1 r1.2))+f6 (fun x=>d6 (b x r2.1 r2.2)):=by
    have l1:bC b=aR.foldl (fun m3 p=>m3+f6 (fun x=>d6 (b x p.1 p.2))) 0:=(R1 (fun y z=>f6 (fun x=>d6 (b x y z)))).symm;rw[l1]
    have h8:∀p∈aR,p≠r1->p≠r2->f6 (fun x=>d6 (b x p.1 p.2))=0:=by
     intro⟨py,pz⟩ _ e8 e7;have W1:rA b py pz=false:=by
      cases h:rA b py pz with
      |false=>rfl
      |true=>
       rcases c2 py pz h with h1|h2
       ·exact absurd h1 e8
       ·exact absurd h2 e7
     rw[l8];simp[P8 W1,d6]
    have x2:∀(l:List (X×Z)) (f:X×Z->Nat),l.Nodup->r1∈l->r2∈l->r1≠r2->(∀p∈l,p≠r1->p≠r2->f p=0)->l.foldl (fun m3 p=>m3+f p) 0=f r1+f r2:=by
     intro l f e4 h1 h2 c9 hz;induction l with
     |nil=>cases h1
     |cons hd tl ih=>
      simp only[List.foldl_cons,Nat.zero_add]
      rw[i9 tl f (f hd)]
      rw[List.nodup_cons]at e4
      rcases List.mem_cons.mp h1 with rfl|W4
      ·rcases List.mem_cons.mp h2 with W2|e5
       ·exact absurd W2.symm c9
       ·have W6:=y8 tl f e4.2 e5 (fun p hp C2=>hz p (List.mem_cons_of_mem _ hp) (fun h=>e4.1 (h▸hp)) C2);omega
      ·rcases List.mem_cons.mp h2 with rfl|e5
       ·have W6:=y8 tl f e4.2 W4 (fun p hp I1=>hz p (List.mem_cons_of_mem _ hp) I1 (fun h=>e4.1 (h▸hp)));omega
       ·have hhd:f hd=0:=hz hd (List.mem_cons_self ..) (fun h=>e4.1 (h▸W4)) (fun h=>e4.1 (h▸e5));have W6:=ih e4.2 W4 e5 (fun p hp I1 C2=>hz p (List.mem_cons_of_mem _ hp) I1 C2);omega
    exact x2 aR (fun p=>f6 (fun x=>d6 (b x p.1 p.2))) d9 (d5 r1.1 r1.2) (d5 r2.1 r2.2) e1 h8
   rw[<- n6 e,U2];omega
  have k0:nR a<=4:=by
   rw[U1];exact Nat.le_trans (l9 u) b0
  refine⟨b0,k0,?_⟩
  intro h3;rw[U1]at h3
  obtain⟨a0,hzs⟩:∃a0,sR u a0=3:=by
   have I3:∃a0,sR u a0≠0:=⟨z0,by have:=g6 (p5 h0);omega⟩
   obtain⟨a0,q0⟩:=I3;have e2:∀z,z≠a0->sR u z=0:=by
    intro z c9;exact q7 fun p3=>by
     obtain⟨y1,s0⟩:∃y1,rA u y1 a0=true:=q7 fun h=>q0 ((t3 u a0).mpr (fun y=>by cases hy:rA u y a0 with|false=>rfl|true=>exact absurd ⟨y,hy⟩ h))
     obtain⟨y2,X8⟩:∃y2,rA u y2 z=true:=q7 fun h=>p3 ((t3 u z).mpr (fun y=>by cases hy:rA u y z with|false=>rfl|true=>exact absurd ⟨y,hy⟩ h))
     have g1:=o9 hu s0;have g2:=o9 hu X8;have g3:=r7 u c9.symm;omega
   have Z3:nR u=sR u a0:=y8 (fr 64) (sR u) (B8 64) (s8 a0) (fun z _ c9=>e2 z c9);exact⟨a0,by omega⟩
  have h5:∃xA xB:X,xA≠xB /\ (∃yA,u xA yA a0=true) /\ (∃yB,u xB yB a0=true):=by
   have O3:∃y1,rA u y1 a0=true:=q7 fun h=>by
    have:=(t3 u a0).mpr (fun y=>by cases hy:rA u y a0 with|false=>rfl|true=>exact absurd ⟨y,hy⟩ h)
    omega
   obtain⟨y1,s0⟩:=O3;obtain⟨xA,p1⟩:=(S6 u y1 a0).mp s0;obtain⟨y2,i2,j0⟩:=lP (hu xA a0) p1;have O2:∃y3,y3≠y1 /\ y3≠y2 /\ rA u y3 a0=true:=q7 fun I2=>by
    have W8:sR u a0<=2:=by
     unfold sR;have c5:∀y,y≠y1->y≠y2->rA u y a0=false:=fun y h1 h2=>by
      cases h:rA u y a0 with|false=>rfl|true=>exact absurd ⟨y,h1,h2,h⟩ I2
     have O0:f6 (fun y=>d6 (rA u y a0))<=f6 (fun y=>d6 (decide (y=y1 \/ y=y2))):=o5 _ _ (fun y=>by
       by_cases h:y=y1 \/ y=y2
       ·simp[h,d6];cases rA u y a0<;>decide
       ·have h1:y≠y1:=fun e=>h (Or.inl e);have h2:y≠y2:=fun e=>h (Or.inr e);rw[c5 y h1 h2];simp[d6])
     have m1:∀a b:X,f6 (fun y=>d6 (decide (y=a \/ y=b)))<=2:=by decide
     exact Nat.le_trans O0 (m1 y1 y2)
    omega
   obtain⟨y3,i1,h9,X7⟩:=O2;obtain⟨xB,s1⟩:=(S6 u y3 a0).mp X7;by_cases p4:xA=xB
   ·subst p4
    have O1:∃y4,y4≠y1 /\ y4≠y2 /\ y4≠y3 /\ u xA y4 a0=true:=q7 fun I2=>by
     have f0:=hu xA a0;have c5:∀y,y≠y1->y≠y2->y≠y3->u xA y a0=false:=fun y h1 h2 h3=>by
      cases h:u xA y a0 with|false=>rfl|true=>exact absurd ⟨y,h1,h2,h3,h⟩ I2
     have C1:∀a b c:X,a≠b->a≠c->b≠c->∀f:X->Bool,f a=true->f b=true->f c=true->(∀y,y≠a->y≠b->y≠c->f y=false)->((((f ⟨0,D⟩^^f ⟨1,D⟩)^^f ⟨2,D⟩)^^f ⟨3,D⟩)^^f ⟨4,D⟩)=true:=by
      intro a b c Z7 Z6 U2 f ha hb hc ho;have hf:f=fun y=>decide (y=a \/ y=b \/ y=c):=by
       funext y;by_cases h1:y=a
       ·subst h1;simp[ha]
       ·by_cases h2:y=b
        ·subst h2;simp[hb]
        ·by_cases h3:y=c
         ·subst h3;simp[hc]
         ·simp[ho y h1 h2 h3,h1,h2,h3]
      rw[hf]
      have Z4:∀a b c:X,a≠b->a≠c->b≠c->((((decide (⟨0,D⟩=a \/ ⟨0,D⟩=b \/ ⟨0,D⟩=c)^^
          decide (⟨1,D⟩=a \/ ⟨1,D⟩=b \/ ⟨1,D⟩=c))^^
          decide (⟨2,D⟩=a \/ ⟨2,D⟩=b \/ ⟨2,D⟩=c))^^
          decide (⟨3,D⟩=a \/ ⟨3,D⟩=b \/ ⟨3,D⟩=c))^^
          decide (⟨4,D⟩=a \/ ⟨4,D⟩=b \/ ⟨4,D⟩=c))=true:=by decide
      exact Z4 a b c Z7 Z6 U2
     have ht:=C1 y1 y2 y3 i2.symm i1.symm h9.symm (fun y=>u xA y a0) p1 j0 s1 c5;change((((u xA ⟨0,D⟩ a0^^u xA ⟨1,D⟩ a0)^^u xA ⟨2,D⟩ a0)^^u xA ⟨3,D⟩ a0)^^u xA ⟨4,D⟩ a0)=false at f0;rw[ht]at f0;cases f0
    obtain⟨y4,h41,h42,h43,s2⟩:=O1;have h4:4<=sR u a0:=by
     have m0:∀f:X->Bool,f6 (fun y=>d6 (f y))+f6 (fun y=>d6 (!(f y)))=5:=by
      intro f;rw[<- G9,l8]
      cases f ⟨0,D⟩<;>cases f ⟨1,D⟩<;>cases f ⟨2,D⟩<;>
      cases f ⟨3,D⟩<;>cases f ⟨4,D⟩<;>decide
     have k2:f6 (fun y=>d6 (!(rA u y a0)))<=1:=by
      have W9:∀y:X,rA u y a0=false->y≠y1 /\ y≠y2 /\ y≠y3 /\ y≠y4:=by
       intro y hy;refine⟨?_,?_,?_,?_⟩<;>(rintro rfl;simp[p5 p1,p5 j0,p5 s1,p5 s2]at hy)
      have j2:∀y y':X,y≠y1->y≠y2->y≠y3->y≠y4->y'≠y1->y'≠y2->y'≠y3->y'≠y4->y=y':=by
       intro y y' a1 a2 a3 a4 b1 b2 b3 b4;have hv:=i2;have j1:=i1;have Y4:=h9;have Y3:=h41;have Y2:=h42;have Y1:=h43;apply fe
       have:y.val≠y1.val /\ y.val≠y2.val /\ y.val≠y3.val /\ y.val≠y4.val /\y'.val≠y1.val /\ y'.val≠y2.val /\ y'.val≠y3.val /\ y'.val≠y4.val /\y1.val≠y2.val /\ y1.val≠y3.val /\ y1.val≠y4.val /\y2.val≠y3.val /\ y2.val≠y4.val /\ y3.val≠y4.val:=⟨fun h=>a1 (fe h),fun h=>a2 (fe h),fun h=>a3 (fe h),fun h=>a4 (fe h),fun h=>b1 (fe h),fun h=>b2 (fe h),fun h=>b3 (fe h),fun h=>b4 (fe h),fun h=>hv (fe h.symm),fun h=>j1 (fe h.symm),fun h=>Y3 (fe h.symm),fun h=>Y4 (fe h.symm),fun h=>Y2 (fe h.symm),fun h=>Y1 (fe h.symm)⟩
       omega
      by_cases X0:∃y5,rA u y5 a0=false
      ·obtain⟨y5,W5⟩:=X0;have U0:=y8 (fr 5) (fun y=>d6 (!(rA u y a0))) (B8 5) (s8 y5) (fun y _ c9=>by
         cases h:rA u y a0 with
         |true=>rfl
         |false=>
          have⟨a1,a2,a3,a4⟩:=W9 y h;have⟨b1,b2,b3,b4⟩:=W9 y5 W5;exact absurd (j2 y y5 a1 a2 a3 a4 b1 b2 b3 b4) c9)
       change(fr 5).foldl (fun m3 y=>m3+d6 (!(rA u y a0))) 0<=1;rw[U0,W5];decide
      ·have m2:∀y,rA u y a0=true:=fun y=>by
        cases h:rA u y a0 with|true=>rfl|false=>exact absurd ⟨y,h⟩ X0
       rw[l8];simp[m2,d6]
     have hc:=m0 (fun y=>rA u y a0);unfold sR;omega
    omega
   ·exact⟨xA,xB,p4,⟨y1,p1⟩,⟨y3,s1⟩⟩
  obtain⟨xA,xB,p4,⟨yA,hA⟩,⟨yB,hB⟩⟩:=h5;have c6:∀x:X,(∃y,u x y a0=true)->∃y,u x y a0=true /\ (a9 x y,a8 a0 (b6 x y))=r1:=by
   intro x ⟨y,hy⟩;rcases c2 (a9 x y) (a8 a0 (b6 x y)) (p5 (show b y (a9 x y) (a8 a0 (b6 x y))=true by rw[sL e];exact hy))with hr|hr
   ·exact⟨y,hy,hr⟩
   ·obtain⟨v,c9,hv⟩:=lP (hu x a0) hy;rcases c2 (a9 x v) (a8 a0 (b6 x v)) (p5 (show b v (a9 x v) (a8 a0 (b6 x v))=true by rw[sL e];exact hv))with z3|z3
    ·exact⟨v,hv,z3⟩
    ·exfalso
     have:=(ca Prod.snd z3).trans (ca Prod.snd hr).symm
     exact c9 (f2 a0 x v x y this).2
  obtain⟨p0,Z9,X2⟩:=c6 xA ⟨yA,hA⟩;obtain⟨m4,Z8,X1⟩:=c6 xB ⟨yB,hB⟩;have⟨d2,q2,z1⟩:=c0 xA p0 a0 Z9 X2;have⟨d1,q1,x3⟩:=c0 xB m4 a0 Z8 X1;have r3:p0≠m4:=fun h=>by
   subst h;exact p4 (d2.trans d1.symm)
  have l2:=c8 p0 m4 r3 z1 x3;apply l2
  rw[<- d2,<- d1]
  have X4:a8 a0 (b6 xA p0)=r1.2:=ca Prod.snd X2;have X3:a8 a0 (b6 xB m4)=r1.2:=ca Prod.snd X1;apply fe
  have Y0:=ca Fin.val X4;have X9:=ca Fin.val X3;simp only[a7,a8]at Y0 X9 ⊢
  omega
 ·have Y9:∀x y z,u x y z=false:=fun x y z=>by
   cases h:u x y z with|false=>rfl|true=>exact absurd ⟨x,y,z,h⟩ p3
  have Z5:bC u=0:=by
   unfold bC;rw[l3 _ (fun _=>0) (fun z=>by
    unfold sB;rw[l8];simp[l8,Y9,d6])]
   exact f1 _ 0
  have hr0:nR a=0:=by
   have:=l9 u;rw[U1];omega
  omega
theorem o1 {a b u:State} (e:m6 a b u) (a0:∀z:Z,f8 u z):13<=nR b:=by
 have a1:64<=bC u:=by
  have a2:l0 (fun _=>1)<=bC u:=by
   unfold bC;apply u3;intro z
   obtain⟨x,g⟩:=a0 z;obtain⟨y,f⟩:=w5 g;unfold sB;have k:=s5 (fun d=>d6 (u d y z)) x;have j:=s5 (fun c=>f6 (fun d=>d6 (u d c z))) y;rw[f]at k;have h:d6 true=1:=rfl;rw[h]at k;omega
  have a3:l0 (fun _=>1)=64:=f1 _ 1;omega
 have i:=p8 b;rw[n6 e]at i
 omega
theorem R2 (P:Z->Prop) (h:∀z:Z,P z->P (zcoord (z.val+1))) {a:Z} (c:P a):∀z:Z,P z:=by
 intro z;have a0:∀k:Nat,P (zcoord (a.val+k)):=by
  intro k;induction k with
  |zero=>
   have:zcoord (a.val+0)=a:=by apply fe;simp only[zcoord];omega
   rw[this];exact c
  |succ k b=>
   have:=h (zcoord (a.val+k)) b
   have a2:zcoord ((zcoord (a.val+k)).val+1)=zcoord (a.val+(k+1)):=by
    apply fe;simp only[zcoord];omega
   rw[a2]at this;exact this
 have a1:zcoord (a.val+(z.val+64-a.val))=z:=by
  apply fe;simp only[zcoord];omega
 rw[<- a1]
 exact a0 (z.val+64-a.val)
theorem H5 {a b u:State} (e:m6 a b u) (g:¬l4 u) (b0:nR b<13):∃z:Z,¬f8 u z /\ f8 u (zcoord (z.val+1)):=by
 have a1:∃z:Z,f8 u z:=q7 fun a3=>g (fun x z=>by cases h:column u x z with|false=>rfl|true=>exact absurd ⟨z,x,h⟩ a3)
 have a0:∃z:Z,¬f8 u z:=q7 fun a3=>by
  have b1:∀z:Z,f8 u z:=fun z=>q7 fun h=>a3 ⟨z,h⟩;have:=o1 e b1
  omega
 obtain⟨d,b3⟩:=a0;obtain⟨c,b2⟩:=a1;exact q7 fun a3=>by
  have a2:∀z:Z,¬f8 u z->¬f8 u (zcoord (z.val+1)):=fun z f a4=>a3 ⟨z,f,a4⟩;exact R2 (fun z=>¬f8 u z) a2 b3 c b2
theorem N6 {a b u:State} (e:m6 a b u) (g:¬l4 u) (b0:nR b<13):∃z:Z,f8 u z /\ ¬f8 u (zcoord (z.val+1)):=by
 have a1:∃z:Z,f8 u z:=q7 fun a3=>g (fun x z=>by cases h:column u x z with|false=>rfl|true=>exact absurd ⟨z,x,h⟩ a3)
 have a0:∃z:Z,¬f8 u z:=q7 fun a3=>by
  have b1:∀z:Z,f8 u z:=fun z=>q7 fun h=>a3 ⟨z,h⟩;have:=o1 e b1
  omega
 obtain⟨d,b3⟩:=a0;obtain⟨c,b2⟩:=a1;exact q7 fun a3=>by
  have a2:∀z:Z,f8 u z->f8 u (zcoord (z.val+1)):=fun z f=>q7 fun a4=>a3 ⟨z,f,a4⟩;exact b3 (R2 (f8 u) a2 b2 d)
theorem N7 {a b u:State} (e:m6 a b u) (R:nR a=1):11<=nR b:=by
 have H:¬l4 u:=by
  intro L;have I:∃x y z,a x y z=true:=by
   exact q7 fun d1=>by
    have S:nR a=0:=by
     unfold nR;rw[l3 _ (fun _=>0) (fun z=>by
      unfold sR;rw[l8];simp[d6,show ∀y,rA a y z=false from fun y=>by
       cases h:rA a y z with|false=>rfl|true=>
        obtain⟨x,E⟩:=(S6 a y z).mp h;exact absurd ⟨x,y,z,E⟩ d1])]
     exact f1 _ 0
    omega
  have:=(T5 e L I).1
  omega
 obtain⟨f,i1⟩:∃f:Z,sR a f=1:=by
  obtain⟨f,j2⟩:∃f:Z,sR a f≠0:=q7 fun d1=>by
   have h6:∀z,sR a z=0:=fun z=>q7 fun h=>d1 ⟨z,h⟩;have S:nR a=0:=by unfold nR;rw[l3 _ (fun _=>0) h6];exact f1 _ 0
   omega
  have p1:=j8 a f;exact⟨f,by omega⟩
 have b1:∀z:Z,z≠f->∀x y:X,a x y z=false:=by
  intro z b0 x y;have i2:sR a z=0:=by
   have Q:=r7 a b0;omega
  exact P8 ((t3 a z).mp i2 y) x
 have a3:∀z:Z,z≠f->∀x y:X,u x y z=Bool.xor (column u (xy (x.val+1)) z) (column u (xy (x.val+4)) (zcoord (z.val+1))):=by
  intro z b0 x y;have m2:=b1 z b0 x y;have h3:=congrFun (congrFun (congrFun e.2 x) y) z;rw[m2]at h3
  unfold dT at h3;have c8:∀p q r:Bool,false=(p^^(q^^r))->p=(q^^r):=by decide
  exact c8 _ _ _ h3
 have a0:∀z:Z,z≠f->∀x:X,column u x z=Bool.xor (column u (xy (x.val+1)) z) (column u (xy (x.val+4)) (zcoord (z.val+1))):=by
  intro z b0 x;have m3:∀p:Bool,((((p^^p)^^p)^^p)^^p)=p:=by decide
  conv=>lhs;unfold column;rw[a3 z b0 x 0,a3 z b0 x 1,a3 z b0 x 2,a3 z b0 x 3,a3 z b0 x 4]
  exact m3 _
 by_cases b4:∃z:Z,z≠f /\ ∀x:X,column u x z=true
 ·obtain⟨z,c1,e2⟩:=b4;have f0:∀x y:X,u x y z=true:=fun x y=>by
   rw[a3 z c1 x y,<- a0 z c1 x,e2 x]
  let a4:List (X×X):=(fr 5).flatMap fun x=>(fr 5).map fun y=>(x,y);have e3:a4.Nodup:=by
   have c0:∀{α:Type} {w v:List α},w.Nodup->v.Nodup->(∀a∈w,a∉v)->(w++v).Nodup:=by
    intro α w v R Q b3;induction w with
    |nil=>exact Q
    |cons M s A=>
     rw[List.cons_append,List.nodup_cons];rw[List.nodup_cons]at R
     refine⟨?_,A R.2 (fun a O=>b3 a (List.mem_cons_of_mem _ O))⟩
     intro c4;rcases List.mem_append.mp c4 with h|h
     ·exact R.1 h
     ·exact b3 M (List.mem_cons_self ..) h
   have d2:∀{α β:Type} (T:α->β) (l:List α),(∀a b,T a=T b->a=b)->l.Nodup->(l.map T).Nodup:=by
    intro α β T l g2 I;induction l with
    |nil=>exact List.nodup_nil
    |cons M s A=>
     rw[List.map_cons,List.nodup_cons];rw[List.nodup_cons]at I
     refine⟨?_,A I.2⟩
     intro c4;rcases List.mem_map.mp c4 with⟨a,O,c2⟩;exact I.1 (g2 a M c2▸O)
   have b2:∀{α β:Type} (T:α->List β) (l:List α),l.Nodup->(∀a∈l,(T a).Nodup)->(∀W∈l,∀U∈l,W≠U->∀b∈T W,b∉T U)->(l.flatMap T).Nodup:=by
    intro α β T l I c5 b3;induction l with
    |nil=>exact List.nodup_nil
    |cons M s A=>
     rw[List.flatMap_cons];rw[List.nodup_cons]at I
     apply c0 (c5 M (List.mem_cons_self ..))
     ·exact A I.2 (fun a O=>c5 a (List.mem_cons_of_mem _ O)) (fun W m1 U m0 b0=>b3 W (List.mem_cons_of_mem _ m1) U (List.mem_cons_of_mem _ m0) b0)
     ·intro b N c4;rcases List.mem_flatMap.mp c4 with⟨a,O,k1⟩
      exact b3 M (List.mem_cons_self ..) a (List.mem_cons_of_mem _ O) (fun h=>I.1 (h▸O)) b N k1
   apply b2 _ (fr 5) (B8 5)
   ·intro x _;exact d2 (fun y=>(x,y)) (fr 5) (fun _ _ h=>by injection h) (B8 5)
   ·intro n _ m _ b0 p j1 j0;rcases List.mem_map.mp j1 with⟨_,_,rfl⟩
    rcases List.mem_map.mp j0 with⟨_,_,c2⟩
    injection c2 with E _;exact b0 E.symm
  have m4:=s9 a4 aR e3 d9 (fun _=>true) (fun p=>rA b p.1 p.2) (fun p=>(a9 p.1 p.2,a8 z (b6 p.1 p.2))) (fun p _ _=>⟨d5 _ _,p5 (show b p.2 (a9 p.1 p.2) (a8 z (b6 p.1 p.2))=true by
    rw[sL e];exact f0 p.1 p.2)⟩)
   (fun ⟨n,i⟩ _ ⟨m,g⟩ _ _ _ c2=>by
    have B:=ca Prod.snd c2;have⟨E,C⟩:=f2 z n i m g B;exact Prod.ext E C)
  rw[<- g7]at m4
  have k0:a4.foldl (fun p0 _=>p0+d6 true) 0=25:=by decide
  omega
 ·have e6:∀z:Z,z≠f->(f8 u z<->f8 u (zcoord (z.val+1))):=by
   intro z c1;constructor
   ·rintro⟨x,E⟩;have c9:¬(∀o:X,column u o z=true):=fun h=>b4 ⟨z,c1,h⟩;have e7:∃o:X,column u o z≠column u (xy (o.val+1)) z:=by
     exact q7 fun d1=>by
      have c3:∀o:X,column u o z=true->column u (xy (o.val+1)) z=true:=fun o h9=>by
       cases h:column u (xy (o.val+1)) z with
       |true=>rfl
       |false=>exact absurd ⟨o,by rw[h9,h];decide⟩ d1
      have e9:∀k:Nat,column u (xy (x.val+k)) z=true:=by
       intro k;induction k with
       |zero=>
        have:xy (x.val+0)=x:=by apply fe;simp only[xy];omega
        rw[this];exact E
       |succ k A=>
        have h7:=c3 _ A;have c2:xy ((xy (x.val+k)).val+1)=xy (x.val+(k+1)):=by
         apply fe;simp only[xy];omega
        rw[c2]at h7;exact h7
      apply c9;intro o;have:xy (x.val+(o.val+5-x.val))=o:=by apply fe;simp only[xy];omega
      rw[<- this];exact e9 _
    obtain⟨o,b0⟩:=e7;refine⟨xy (o.val+4),?_⟩
    have G:=a0 z c1 o;have k2:∀p q r:Bool,p≠q->p=(q^^r)->r=true:=by decide
    exact k2 _ _ _ b0 G
   ·rintro⟨x,E⟩;exact q7 fun d1=>by
     have e1:∀o:X,column u o z=false:=fun o=>by
      cases h:column u o z with|false=>rfl|true=>exact absurd ⟨o,h⟩ d1
     have G:=a0 z c1 (xy (x.val+1));have P:∀t:X,xy ((xy (t.val+1)).val+4)=t:=by decide
     rw[e1 _,e1 _,P x,E]at G
     cases G
  have c6:∀z:Z,f8 u z:=by
   obtain⟨c,h8⟩:∃c:Z,f8 u c:=q7 fun d1=>H (fun x z=>by cases h:column u x z with|false=>rfl|true=>exact absurd ⟨z,x,h⟩ d1)
   have g3:∀k:Nat,(∀j:Nat,j<k->zcoord (c.val+j)≠f)->f8 u (zcoord (c.val+k)):=by
    intro k;induction k with
    |zero=>
     intro _;have:zcoord (c.val+0)=c:=by apply fe;simp only[zcoord];omega
     rw[this];exact h8
    |succ k A=>
     intro g1;have J:=A (fun j K=>g1 j (by omega))
     have b0:=g1 k (by omega)
     have e0:=(e6 _ b0).mp J;have c2:zcoord ((zcoord (c.val+k)).val+1)=zcoord (c.val+(k+1)):=by
      apply fe;simp only[zcoord];omega
     rw[c2]at e0;exact e0
   have c7:f8 u f:=by
    let d:=(f.val+64-c.val)%64;have e8:zcoord (c.val+d)=f:=by apply fe;simp only[zcoord,d];omega
    rw[<- e8]
    apply g3 d
    intro j K c2;have F:=ca Fin.val c2;simp only[zcoord,d]at F K;omega
   have h5:∀k:Nat,k<64->f8 u (zcoord (f.val+64-k)):=by
    intro k;induction k with
    |zero=>
     intro _;have:zcoord (f.val+64-0)=f:=by apply fe;simp only[zcoord];omega
     rw[this];exact c7
    |succ k A=>
     intro g1;have J:=A (by omega)
     have b0:zcoord (f.val+64-(k+1))≠f:=by
      intro c2;have F:=ca Fin.val c2;simp only[zcoord]at F;omega
     have c3:zcoord ((zcoord (f.val+64-(k+1))).val+1)=zcoord (f.val+64-k):=by
      apply fe;simp only[zcoord];omega
     rw[<- c3]at J
     exact(e6 _ b0).mpr J
   intro z
   let k:=(f.val+64-z.val)%64;have e4:k<64:=ml _ D;have e5:zcoord (f.val+64-k)=z:=by apply fe;simp only[zcoord,k];omega
   rw[<- e5]
   exact h5 k e4
  have:=o1 e c6
  omega
theorem B1 {a b u:State} (e:m6 a b u) {x:X} {z:Z} (d:v6 u x z) (y:X):u x y z=true \/ a x y z=true:=by
 cases c:u x y z with
 |true=>exact Or.inl rfl
 |false=>
  right
  rw[e.2];unfold dT;rw[c]
  have a0:∀p q:Bool,p≠q->(false^^(p^^q))=true:=by decide
  exact a0 _ _ d
theorem p9 {a b u:State} (e:m6 a b u) {x:X} {z:Z} (d:v6 u x z) (g:∀y:X,u x y z=false):5<=sR a z:=by
 have a0:∀y:X,rA a y z=true:=fun y=>by
  rcases B1 e d y with c|f
  ·rw[g y]at c;cases c
  ·exact p5 f
 unfold sR;rw[l8];simp[a0,d6]
theorem H6:∀x y j:X,a9 x y=a9 (xy (x.val+4)) j->b6 x y≠a8 ⟨1,D⟩ (b6 (xy (x.val+4)) j):=by decide
theorem D9 {a b u:State} (e:m6 a b u) (a3:nR b<=2)
  {x:X} {z:Z} {p:X×Z} (i:rA b p.1 p.2=true)
  (a0:∀y:X,(a9 x y,a8 z (b6 x y))≠p)
  {y v:X} (f:u x y z=true) (g:u x v z=true):y=v:=by
 exact q7 fun a4=>by
  let d:X×Z:=(a9 x y,a8 z (b6 x y))
  let c:X×Z:=(a9 x v,a8 z (b6 x v));have b3:d≠c:=fun h=>a4 (f2 z x y x v (ca Prod.snd h)).2;have b2:d≠p:=a0 y;have b1:c≠p:=a0 v;have a2:rA b d.1 d.2=true:=p5 (show b y d.1 d.2=true by rw[sL e];exact f)
  have a1:rA b c.1 c.2=true:=p5 (show b v c.1 c.2=true by rw[sL e];exact g)
  have j:=n2 aR (fun q=>d6 (rA b q.1 q.2)) d9 (d5 d.1 d.2) (d5 c.1 c.2) (d5 p.1 p.2) b3 b2 b1;rw[<- g7,a2,a1,i]at j
  have b0:d6 true=1:=rfl;rw[b0]at j;omega
theorem C4 {a b u:State} (e:m6 a b u) (E:¬l4 u) (a0:nR b<=2):∃z t:Z,z≠t /\ 5<=sR a z /\ 5<=sR a t:=by
 obtain⟨z,a4,⟨g,e5⟩⟩:=H5 e E (by omega)
 let x:X:=xy (g.val+1);have e4:xy (x.val+4)=g:=by
  have h:∀t:X,xy ((xy (t.val+1)).val+4)=t:=by decide
  exact h g
 have b4:column u (xy (x.val+4)) (zcoord (z.val+1))=true:=by rw[e4];exact e5
 have a1:∀m:X,column u m z=false:=fun m=>by
  cases h:column u m z with|false=>rfl|true=>exact absurd ⟨m,h⟩ a4
 have f0:v6 u x z:=by
  unfold v6;rw[a1 _,b4];decide
 obtain⟨j,H⟩:=w5 b4;have b1:∀y:X,(a9 x y,a8 z (b6 x y))≠(a9 (xy (x.val+4)) j,a8 (zcoord (z.val+1)) (b6 (xy (x.val+4)) j)):=by
  intro y c4;have L:a9 x y=a9 (xy (x.val+4)) j:=ca Prod.fst c4;have K:a8 z (b6 x y)=a8 (zcoord (z.val+1)) (b6 (xy (x.val+4)) j):=ca Prod.snd c4;apply H6 x y j L
  apply x4 z
  rw[K]
  apply fe;simp only[a8,zcoord];omega
 have e7:5<=sR a z:=by
  apply p9 e f0
  intro y;cases A:u x y z with
  |false=>rfl
  |true=>
   obtain⟨v,c7,B⟩:=lP (a1 x) A;have C:rA b (a9 (xy (x.val+4)) j) (a8 (zcoord (z.val+1)) (b6 (xy (x.val+4)) j))=true:=p5 (show b j _ _=true by rw[sL e];exact H)
   exact absurd (D9 e a0 C b1 B A) c7
 obtain⟨t,⟨i,I⟩,b3⟩:=N6 e E (by omega)
 have e0:z≠t:=by rintro rfl;exact a4 ⟨i,I⟩
 obtain⟨r,b0,c3⟩:∃r:X,column u r t=true /\ column u (xy (r.val+4)) t=false:=by
  exact q7 fun e6=>by
   have a3:∀k:X,column u k t=true->column u (xy (k.val+4)) t=true:=fun k G=>by
    cases h:column u (xy (k.val+4)) t with
    |true=>rfl
    |false=>exact absurd ⟨k,G,h⟩ e6
   let w:=xy (i.val+4)
   let s:=xy (w.val+4);have d2:column u w t=true:=a3 i I;have e8:column u s t=true:=a3 w d2;obtain⟨f,e3⟩:=w5 I;obtain⟨d,e2⟩:=w5 d2;obtain⟨c,e1⟩:=w5 e8;have d1:i≠w:=(show ∀k:X,k≠xy (k.val+4) by decide) i
   have c9:i≠s:=(show ∀k:X,k≠xy ((xy (k.val+4)).val+4) by decide) i
   have c8:w≠s:=(show ∀k:X,xy (k.val+4)≠xy ((xy (k.val+4)).val+4) by decide) i
   let p:X×Z:=(a9 i f,a8 t (b6 i f))
   let o:X×Z:=(a9 w d,a8 t (b6 w d))
   let n:X×Z:=(a9 s c,a8 t (b6 s c));have c2:p≠o:=fun h=>d1 (f2 t i f w d (ca Prod.snd h)).1;have c1:p≠n:=fun h=>c9 (f2 t i f s c (ca Prod.snd h)).1;have c0:o≠n:=fun h=>c8 (f2 t w d s c (ca Prod.snd h)).1;have h5:rA b p.1 p.2=true:=p5 (show b f p.1 p.2=true by rw[sL e];exact e3)
   have h4:rA b o.1 o.2=true:=p5 (show b d o.1 o.2=true by rw[sL e];exact e2)
   have g3:rA b n.1 n.2=true:=p5 (show b c n.1 n.2=true by rw[sL e];exact e1)
   have J:=n2 aR (fun q=>d6 (rA b q.1 q.2)) d9 (d5 p.1 p.2) (d5 o.1 o.2) (d5 n.1 n.2) c2 c1 c0;rw[<- g7,h5,h4,g3]at J
   have g2:d6 true=1:=rfl;rw[g2]at J;omega
 let a2:X:=xy (r.val+4);have c5:xy (a2.val+1)=r:=(show ∀k:X,xy ((xy (k.val+4)).val+1)=k by decide) r
 have g1:v6 u a2 t:=by
  unfold v6;rw[c5,b0]
  have M:column u (xy (a2.val+4)) (zcoord (t.val+1))=false:=by
   cases h:column u (xy (a2.val+4)) (zcoord (t.val+1))with
   |false=>rfl|true=>exact absurd ⟨_,h⟩ b3
  rw[M];decide
 obtain⟨l,F⟩:=w5 b0;have b2:∀y:X,(a9 a2 y,a8 t (b6 a2 y))≠(a9 r l,a8 t (b6 r l)):=by
  intro y c4;have c6:a2≠r:=(show ∀k:X,xy (k.val+4)≠k by decide) r
  exact c6 (f2 t a2 y r l (ca Prod.snd c4)).1
 have e9:5<=sR a t:=by
  apply p9 e g1
  intro y;cases A:u a2 y t with
  |false=>rfl
  |true=>
   obtain⟨v,c7,B⟩:=lP c3 A;have C:rA b (a9 r l) (a8 t (b6 r l))=true:=p5 (show b l _ _=true by rw[sL e];exact F)
   exact absurd (D9 e a0 C b2 B A) c7
 exact⟨z,t,e0,e7,e9⟩
theorem U6 {a b u:State} (e:m6 a b u) (f:¬l4 u) (a0:nR b<=2):10<=nR a:=by
 obtain⟨z,t,a1,c,d⟩:=C4 e f a0;have:=r7 a a1
 omega
theorem V2 {a b u c d v:State} (e:m6 a b u) (f:m6 c d v) (e1:¬l4 u) (e0:¬l4 v) (A:nR a<=2) (w:nR d<=2) (c0:∀y z,rA b y z=rA c y z):11<=nR c:=by
 have b4:nR b=nR c:=by
  unfold nR;apply l3;intro z;unfold sR;apply p6;intro y _;rw[c0 y z]
 by_cases e3:11<=nR b
 ·omega
 ·obtain⟨z,b3,⟨q,c7⟩⟩:=H5 e e1 (by omega)
  let x:X:=xy (q.val+1);have c6:xy (x.val+4)=q:=(show ∀t:X,xy ((xy (t.val+1)).val+4)=t by decide) q
  have e2:v6 u x z:=by
   unfold v6;have G:column u (xy (x.val+1)) z=false:=by
    cases h:column u (xy (x.val+1)) z with|false=>rfl|true=>exact absurd ⟨_,h⟩ b3
   rw[G,c6,c7];decide
  have a4:3<=f6 (fun y=>d6 (u x y z)):=by
   have e9:f6 (fun y=>d6 (u x y z))+sR a z≥5:=by
    unfold sR;rw[<- G9]
    have B:f6 (fun _=>1)=5:=by decide
    have f0:f6 (fun _=>1)<=f6 (fun y=>d6 (u x y z)+d6 (rA a y z)):=o5 _ _ (fun y=>by
      rcases B1 e e2 y with d2|e4
      ·rw[d2];simp[d6]
      ·rw[p5 e4];simp[d6])
    omega
   have e8:=j8 a z;omega
  have c2:∃p o n:X,p≠o /\ p≠n /\ o≠n /\u x p z=true /\ u x o z=true /\ u x n z=true:=by
   have c1:∀f:X->Bool,3<=f6 (fun y=>d6 (f y))->∃p o n:X,p≠o /\ p≠n /\ o≠n /\ f p=true /\ f o=true /\ f n=true:=by
    intro f s;have b0:∀m:Fin 32,3<=f6 (fun y=>d6 (p7 m y))->∃p o n:X,p≠o /\ p≠n /\ o≠n /\p7 m p=true /\ p7 m o=true /\ p7 m n=true:=by decide
    have r:=f7 f;rw[<- r]at s ⊢
    exact b0 (u6 f) s
   exact c1 (fun y=>u x y z) a4
  obtain⟨p,o,n,e7,e6,e5,d1,c9,c8⟩:=c2
  let l:=a8 z (b6 x p)
  let k:=a8 z (b6 x o)
  let j:=a8 z (b6 x n);have a2:l≠k:=fun h=>e7 (f2 z x p x o h).2;have b2:l≠j:=fun h=>e6 (f2 z x p x n h).2;have b1:k≠j:=fun h=>e5 (f2 z x o x n h).2;have g3:1<=sR c l:=g6 (by rw[<- c0];exact p5 (show b p _ _=true by rw[sL e];exact d1))
  have g2:1<=sR c k:=g6 (by rw[<- c0];exact p5 (show b o _ _=true by rw[sL e];exact c9))
  have g1:1<=sR c j:=g6 (by rw[<- c0];exact p5 (show b n _ _=true by rw[sL e];exact c8))
  obtain⟨i,g,c3,h6,h4⟩:=C4 f e0 w;by_cases F:l≠i /\ l≠g
  ·have:=E8 c c3 F.1.symm F.2.symm;omega
  ·by_cases E:k≠i /\ k≠g
   ·have:=E8 c c3 E.1.symm E.2.symm;omega
   ·have C:j≠i /\ j≠g:=by
     refine⟨fun c5=>?_,fun c4=>?_⟩
     ·have a1:l=i \/ l=g:=q7 fun h=>F ⟨fun e=>h (Or.inl e),fun e=>h (Or.inr e)⟩;have a0:k=i \/ k=g:=q7 fun h=>E ⟨fun e=>h (Or.inl e),fun e=>h (Or.inr e)⟩;rcases a1 with rfl|rfl<;>rcases a0 with a3|a3
      ·exact a2 a3.symm
      ·exact b2 c5.symm
      ·exact b1 (a3.trans c5.symm)
      ·exact a2 a3.symm
     ·have a1:l=i \/ l=g:=q7 fun h=>F ⟨fun e=>h (Or.inl e),fun e=>h (Or.inr e)⟩;have a0:k=i \/ k=g:=q7 fun h=>E ⟨fun e=>h (Or.inl e),fun e=>h (Or.inr e)⟩;rcases a1 with rfl|rfl<;>rcases a0 with a3|a3
      ·exact a2 a3.symm
      ·exact b1 (a3.trans c4.symm)
      ·exact b2 c4.symm
      ·exact a2 a3.symm
    have:=E8 c c3 C.1.symm C.2.symm;omega
theorem P9 {a b u c d v:State} (e:m6 a b u) (f:m6 c d v) (A:∃x y z,a x y z=true) (r:l4 v) (b3:∀y z,rA b y z=rA c y z) (c2:nR c<=3):10<=nR a:=by
 have a0:l4 c:=(sE f r).symm▸r;have b4:nR b=nR c:=by
  unfold nR;apply l3;intro z;unfold sR;apply p6;intro y _;rw[b3 y z]
 have c5:¬l4 u:=by
  intro s;have c3:=sE e s;rw[c3]at A
  obtain⟨x,y,z,c4⟩:=A;obtain⟨g,b2,c7⟩:=lP (s x z) c4;have b1:a8 z (b6 x y)≠a8 z (b6 x g):=fun h=>b2 (f2 z x y x g h).2.symm;have e1:rA c (a9 x y) (a8 z (b6 x y))=true:=by
   rw[<- b3];exact p5 (show b y _ _=true by rw[sL e];exact c4)
  have e0:rA c (a9 x g) (a8 z (b6 x g))=true:=by
   rw[<- b3];exact p5 (show b g _ _=true by rw[sL e];exact c7)
  have J:=o9 a0 e1;have I:=o9 a0 e0;have H:=r7 c b1;omega
 have a2:∀{x y i j:X} {z:Z},u x y z=true->u i j z=true->x=i /\ y=j:=by
  intro x y i j z F E;have o:rA c (a9 x y) (a8 z (b6 x y))=true:=by
   rw[<- b3];exact p5 (show b y _ _=true by rw[sL e];exact F)
  have n:rA c (a9 i j) (a8 z (b6 i j))=true:=by
   rw[<- b3];exact p5 (show b j _ _=true by rw[sL e];exact E)
  apply f2 z
  exact q7 fun b2=>by
   have J:=o9 a0 o;have I:=o9 a0 n;have H:=r7 c b2;omega
 obtain⟨z,a3,⟨l,c9⟩⟩:=H5 e c5 (by omega)
 let x:X:=xy (l.val+1);have c8:xy (x.val+4)=l:=(show ∀t:X,xy ((xy (t.val+1)).val+4)=t by decide) l
 have a1:∀m:X,column u m z=false:=fun m=>by
  cases h:column u m z with|false=>rfl|true=>exact absurd ⟨m,h⟩ a3
 have d1:v6 u x z:=by unfold v6;rw[a1 _,c8,c9];decide
 have e2:5<=sR a z:=by
  apply p9 e d1
  intro y;cases p:u x y z with
  |false=>rfl
  |true=>
   obtain⟨w,b2,q⟩:=lP (a1 x) p;exact absurd (a2 q p).2 b2
 obtain⟨t,⟨i,C⟩,a4⟩:=N6 e c5 (by omega)
 have c6:z≠t:=by rintro rfl;exact a3 ⟨i,C⟩
 obtain⟨j,B⟩:=w5 C
 let b0:X:=xy (i.val+4);have c0:xy (b0.val+1)=i:=(show ∀k:X,xy ((xy (k.val+4)).val+1)=k by decide) i
 have d2:v6 u b0 t:=by
  unfold v6;rw[c0,C]
  have G:column u (xy (b0.val+4)) (zcoord (t.val+1))=false:=by
   cases h:column u (xy (b0.val+4)) (zcoord (t.val+1))with|false=>rfl|true=>exact absurd ⟨_,h⟩ a4
  rw[G];decide
 have e3:5<=sR a t:=by
  apply p9 e d2
  intro y;cases p:u b0 y t with
  |false=>rfl
  |true=>
   have c1:b0≠i:=(show ∀k:X,xy (k.val+4)≠k by decide) i
   exact absurd (a2 p B).1 c1
 have:=r7 a c6
 omega
def a5 (x:X) (z:Z) (p:X×Z):Bool:=(fr 5).any fun y=>decide (p=(a9 x y,a8 z (b6 x y)))
def n4 (e c:X) (d:Z):Nat:=f6 (fun b=>d6 ((fr 5).any fun a=>
  decide (a9 e b=a9 c a /\ b6 e b=a8 d (b6 c a))))
theorem i8 (x:X) (z:Z):aR.foldl (fun a0 p=>a0+d6 (a5 x z p)) 0=5:=by
 have b0:5<=aR.foldl (fun a0 p=>a0+d6 (a5 x z p)) 0:=by
  have h:=s9 (fr 5) aR (B8 5) d9 (fun _=>true) (a5 x z) (fun y=>(a9 x y,a8 z (b6 x y))) (fun y _ _=>⟨d5 _ _,by unfold a5;rw[List.any_eq_true];exact⟨y,s8 y,by simp⟩⟩) (fun b _ a _ _ _ a1=>(f2 z x b x a (ca Prod.snd a1)).2)
  have e:(fr 5).foldl (fun a0 _=>a0+d6 true) 0=5:=by decide
  omega
 have a4:aR.foldl (fun a0 p=>a0+d6 (a5 x z p)) 0<=5:=by
  have h:=s9 aR (fr 5) d9 (B8 5) (a5 x z) (fun _=>true) (fun p=>U4 x p.1) (fun p _ _=>⟨s8 _,rfl⟩) (fun d _ c _ a3 a2 a1=>by
    unfold a5 at a3 a2;rw[List.any_eq_true]at a3 a2
    rcases a3 with⟨b,_,g⟩;rcases a2 with⟨a,_,f⟩
    rw[decide_eq_true_eq]at g f
    rw[g,f]at a1 ⊢
    simp only[w8]at a1
    subst a1;rfl)
  have e:(fr 5).foldl (fun a0 _=>a0+d6 true) 0=5:=by decide
  omega
 omega
theorem i7 (f e:X) (b a:Z):aR.foldl (fun b0 p=>b0+d6 (a5 f b p&&a5 e a p)) 0=n4 f e (a7 a b):=by
 have a3:∀d:X,a5 e a (a9 f d,a8 b (b6 f d))=(fr 5).any fun c=>decide (a9 f d=a9 e c /\ b6 f d=a8 (a7 a b) (b6 e c)):=by
  intro d;unfold a5;have a0:∀c:X,
    decide ((a9 f d,a8 b (b6 f d))=(a9 e c,a8 a (b6 e c)))=
    decide (a9 f d=a9 e c /\ b6 f d=a8 (a7 a b) (b6 e c)):=by
   intro c;have m:a8 b (b6 f d)=a8 a (b6 e c)<->b6 f d=a8 (a7 a b) (b6 e c):=by
    constructor
    ·intro h;have n:=ca Fin.val h;apply fe;simp only[a8,a7]at n ⊢;omega
    ·intro h;have n:=ca Fin.val h;apply fe;simp only[a8,a7]at n ⊢;omega
   by_cases t:a9 f d=a9 e c
   ·by_cases s:b6 f d=a8 (a7 a b) (b6 e c)
    ·have b2:=m.mpr s;rw[decide_eq_true (Prod.ext t b2),decide_eq_true ⟨t,s⟩]
    ·have b2:a8 b (b6 f d)≠a8 a (b6 e c):=fun q=>s (m.mp q);rw[decide_eq_false (fun o=>b2 (ca Prod.snd o)),decide_eq_false (fun q=>s q.2)]
   ·rw[decide_eq_false (fun o=>t (ca Prod.fst o)),decide_eq_false (fun q=>t q.1)]
  have a2:∀l:List X,l.any (fun c=>decide ((a9 f d,a8 b (b6 f d))=(a9 e c,a8 a (b6 e c))))=l.any (fun c=>decide (a9 f d=a9 e c /\ b6 f d=a8 (a7 a b) (b6 e c))):=by
   intro l;induction l with|nil=>rfl|cons r g k=>simp only[List.any_cons,a0 r,k]
  exact a2 (fr 5)
 have c0:aR.foldl (fun b0 p=>b0+d6 (a5 f b p&&a5 e a p)) 0<=n4 f e (a7 a b):=by
  unfold n4 f6;apply s9 aR (fr 5) d9 (B8 5) (fun p=>a5 f b p&&a5 e a p) (fun d=>(fr 5).any fun c=>decide (a9 f d=a9 e c /\ b6 f d=a8 (a7 a b) (b6 e c))) (fun p=>U4 f p.1)
  ·intro p _ o;rw[Bool.and_eq_true]at o
   rcases o with⟨a1,b1⟩
   unfold a5 at a1;rw[List.any_eq_true]at a1
   rcases a1 with⟨d,_,t⟩;rw[decide_eq_true_eq]at t
   subst t;simp only[w8]
   exact⟨s8 d,by rw[<- a3 d];exact b1⟩
  ·intro j _ i _ a1 b1 a4;rw[Bool.and_eq_true]at a1 b1
   have t:=a1.1;have s:=b1.1;unfold a5 at t s;rw[List.any_eq_true]at t s;rcases t with⟨d,_,v⟩;rcases s with⟨c,_,u⟩
   rw[decide_eq_true_eq]at v u;rw[v,u]at a4 ⊢
   simp only[w8]at a4;subst a4;rfl
 have b4:n4 f e (a7 a b)<=aR.foldl (fun b0 p=>b0+d6 (a5 f b p&&a5 e a p)) 0:=by
  unfold n4 f6;apply s9 (fr 5) aR (B8 5) d9 (fun d=>(fr 5).any fun c=>decide (a9 f d=a9 e c /\ b6 f d=a8 (a7 a b) (b6 e c))) (fun p=>a5 f b p&&a5 e a p) (fun d=>(a9 f d,a8 b (b6 f d)))
  ·intro d _ b3;refine⟨d5 _ _,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
   ·unfold a5;rw[List.any_eq_true];exact⟨d,s8 d,by simp⟩
   ·rw[a3 d];exact b3
  ·intro d _ c _ _ _ a4;exact(f2 b f d f c (ca Prod.snd a4)).2
 omega
theorem l5 {a b u:State} (e:m6 a b u) {x:X} {z:Z} (j:v6 u x z):aR.foldl (fun b0 p=>b0+d6 (a5 x z p&&!(rA b p.1 p.2))) 0<=sR a z:=by
 unfold sR f6;apply s9 aR (fr 5) d9 (B8 5) (fun p=>a5 x z p&&!(rA b p.1 p.2)) (fun y=>rA a y z) (fun p=>U4 x p.1)
 ·intro p _ i;rw[Bool.and_eq_true]at i
  rcases i with⟨a0,a1⟩
  unfold a5 at a0;rw[List.any_eq_true]at a0
  rcases a0 with⟨y,_,h⟩;rw[decide_eq_true_eq]at h
  subst h;simp only[w8]
  refine⟨s8 y,?_⟩
  rcases B1 e j y with a3|a4
  ·have k:rA b (a9 x y) (a8 z (b6 x y))=true:=p5 (show b y _ _=true by rw[sL e];exact a3)
   rw[k]at a1;cases a1
  ·exact p5 a4
 ·intro g _ f _ a0 a1 a2;rw[Bool.and_eq_true]at a0 a1
  have m:=a0.1;have l:=a1.1;unfold a5 at m l;rw[List.any_eq_true]at m l;rcases m with⟨d,_,o⟩;rcases l with⟨c,_,n⟩
  rw[decide_eq_true_eq]at o n;rw[o,n]at a2 ⊢
  simp only[w8]at a2;subst a2;rfl
def N8 (c b a:X):Z:=a7 (b6 c a) (b6 b (U4 b (a9 c a)))
theorem K2 (e c:X) (d:Z):n4 e c d=f6 (fun b=>d6 (decide (d=N8 e c b))):=by
 unfold n4 f6;apply p6;intro b _
 congr 1;apply Bool.eq_iff_iff.mpr
 rw[List.any_eq_true,decide_eq_true_eq]
 constructor
 ·rintro⟨a,_,h⟩;rw[decide_eq_true_eq]at h
  have a0:a=U4 c (a9 e b):=by rw[h.1,w8]
  subst a0
  unfold N8;have f:=ca Fin.val h.2;apply fe;simp only[a8,a7]at f ⊢;omega
 ·intro g;refine⟨U4 c (a9 e b),s8 _,?_⟩
  rw[decide_eq_true_eq]
  refine⟨(S7 c (a9 e b)).symm,?_⟩
  rw[g];unfold N8;exact(i3 _ _).symm
theorem K3:∀b a a0 a2 a1:X,a0≠a2->a0≠a1->a2≠a1->N8 b a a0=N8 b a a2->N8 b a a0=N8 b a a1->N8 b a a0=⟨0,D⟩:=by
 intro b;revert b
 apply n8<;>decide
theorem N9:∀b a a0 a1:X,a0≠a1->N8 b a a0≠⟨0,D⟩->N8 b a a0=N8 b a a1->((b.val==0&&a.val==2&&(N8 b a a0).val==21)||(b.val==1&&a.val==2&&(N8 b a a0).val==59)||(b.val==2&&a.val==0&&(N8 b a a0).val==43)||(b.val==2&&a.val==1&&(N8 b a a0).val==5))=true:=by
 intro b;revert b
 apply n8<;>decide
theorem o6:∀g f:X,∀d:Z,d≠⟨0,D⟩->n4 g f d<=2 /\(n4 g f d=2->(g=⟨0,D⟩ /\ f=⟨2,D⟩ /\ d=⟨21,D⟩) \/(g=⟨1,D⟩ /\ f=⟨2,D⟩ /\ d=⟨59,D⟩) \/(g=⟨2,D⟩ /\ f=⟨0,D⟩ /\ d=⟨43,D⟩) \/(g=⟨2,D⟩ /\ f=⟨1,D⟩ /\ d=⟨5,D⟩)):=by
 intro g f d a1;rw[K2]
 constructor
 ·apply H3 (fun e=>decide (d=N8 g f e))
  intro a b c a0 a3 a2 k j i;rw[decide_eq_true_eq]at k j i
  exact a1 (k.trans (K3 g f a b c a0 a3 a2 (k.symm.trans j) (k.symm.trans i)))
 ·intro m;obtain⟨a,b,a0,k,j⟩:=P7 (fun e=>decide (d=N8 g f e)) m;rw[decide_eq_true_eq]at k j
  have h:=N9 g f a b a0 (k▸a1) (k.symm.trans j);rw[<- k]at h
  simp only[Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]at h
  rcases h with(((⟨⟨n,m⟩,l⟩|⟨⟨n,m⟩,l⟩)|⟨⟨n,m⟩,l⟩)|⟨⟨n,m⟩,l⟩)
  ·left;exact⟨fe n,fe m,fe l⟩
  ·right;left;exact⟨fe n,fe m,fe l⟩
  ·right;right;left;exact⟨fe n,fe m,fe l⟩
  ·right;right;right;exact⟨fe n,fe m,fe l⟩
def T7 (c b:X) (h:Z) (a:X) (g:Z):Nat:=
 let f:=(fr 5).map fun y=>(a9 c y,b6 c y)
 let e:=(fr 5).map fun y=>(a9 b y,a8 h (b6 b y))
 let d:=(fr 5).map fun y=>(a9 a y,a8 g (b6 a y));5+(e.filter fun p=>!(f.elem p)).length+
   (d.filter fun p=>!(f.elem p)&&!(e.elem p)).length
theorem H7 (a:X):∀b:Z,b≠⟨0,D⟩->b≠⟨21,D⟩->11<=T7 ⟨0,D⟩ ⟨2,D⟩ ⟨21,D⟩ a b:=
 by revert a;apply n8<;>decide
theorem H8 (a:X):∀b:Z,b≠⟨0,D⟩->b≠⟨59,D⟩->11<=T7 ⟨1,D⟩ ⟨2,D⟩ ⟨59,D⟩ a b:=
 by revert a;apply n8<;>decide
theorem H9 (a:X):∀b:Z,b≠⟨0,D⟩->b≠⟨43,D⟩->11<=T7 ⟨2,D⟩ ⟨0,D⟩ ⟨43,D⟩ a b:=
 by revert a;apply n8<;>decide
theorem I0 (a:X):∀b:Z,b≠⟨0,D⟩->b≠⟨5,D⟩->11<=T7 ⟨2,D⟩ ⟨1,D⟩ ⟨5,D⟩ a b:=
 by revert a;apply n8<;>decide
theorem d4:∀a:X,∀b:Z,(b≠⟨0,D⟩->b≠⟨21,D⟩->11<=T7 ⟨0,D⟩ ⟨2,D⟩ ⟨21,D⟩ a b) /\(b≠⟨0,D⟩->b≠⟨59,D⟩->11<=T7 ⟨1,D⟩ ⟨2,D⟩ ⟨59,D⟩ a b) /\(b≠⟨0,D⟩->b≠⟨43,D⟩->11<=T7 ⟨2,D⟩ ⟨0,D⟩ ⟨43,D⟩ a b) /\(b≠⟨0,D⟩->b≠⟨5,D⟩->11<=T7 ⟨2,D⟩ ⟨1,D⟩ ⟨5,D⟩ a b):=fun a b=>⟨H7 a b,H8 a b,H9 a b,I0 a b⟩
theorem E9 (s r q:X) (g e d:Z) (c3:g≠e) (c2:g≠d) (c1:e≠d):11<=aR.foldl (fun a4 p=>a4+d6 (a5 s g p||a5 r e p||a5 q d p)) 0:=by
 have e4:a7 e g≠⟨0,D⟩:=fun h=>c3 (by
  have:=ca (fun t=>a8 t g) h;rw[i3,r6,u1]at this;exact this.symm)
 have e3:a7 d g≠⟨0,D⟩:=fun h=>c2 (by
  have:=ca (fun t=>a8 t g) h;rw[i3,r6,u1]at this;exact this.symm)
 have g3:a7 d e≠⟨0,D⟩:=fun h=>c1 (by
  have:=ca (fun t=>a8 t e) h;rw[i3,r6,u1]at this;exact this.symm)
 have e0:=o6 s r (a7 e g) e4;have c9:=o6 s q (a7 d g) e3;have c8:=o6 r q (a7 d e) g3;have a0:∀(o n m:X) (c b a:Z),c≠b->c≠a->b≠a->11<=T7 o n (a7 b c) m (a7 a c)->11<=aR.foldl (fun a4 p=>a4+d6 (a5 o c p||a5 n b p||a5 m a p)) 0:=by
  intro o n m c b a h6 h5 h4 h3;have c7:aR.foldl (fun a4 p=>a4+d6 (a5 o c p||a5 n b p||a5 m a p)) 0=aR.foldl (fun a4 p=>a4+d6 (a5 o c p)) 0+aR.foldl (fun a4 p=>a4+d6 (a5 n b p&&!(a5 o c p))) 0+aR.foldl (fun a4 p=>a4+d6 (a5 m a p&&!(a5 o c p)&&!(a5 n b p))) 0:=by
   rw[<- n1,<- n1]
   apply p6;intro p _;cases a5 o c p<;>cases a5 n b p<;>cases a5 m a p<;>rfl
  rw[c7,i8]
  let R:=a7 b c
  let Q:=a7 a c
  let z:=(fr 5).map fun y=>(a9 o y,b6 o y)
  let x:=(fr 5).map fun y=>(a9 n y,a8 R (b6 n y))
  let w:=(fr 5).map fun y=>(a9 m y,a8 Q (b6 m y));have b0:∀(u:X) (i:Z) (p:X×Z),
    a5 u i p=((fr 5).map fun y=>(a9 u y,a8 (a7 i c) (b6 u y))).elem (p.1,a7 p.2 c):=by
   intro u i ⟨B,A⟩;unfold a5;have e1:∀l:List X,l.any (fun y=>decide ((B,A)=(a9 u y,a8 i (b6 u y))))=(l.map fun y=>(a9 u y,a8 (a7 i c) (b6 u y))).elem (B,a7 A c):=by
    intro l;induction l with
    |nil=>rfl
    |cons K v C=>
     simp only[List.any_cons,List.map_cons,List.elem_cons,C]
     congr 1
     have E:A=a8 i (b6 u K)<->a7 A c=a8 (a7 i c) (b6 u K):=by
      constructor
      ·intro h;have G:=ca Fin.val h;apply fe;simp only[a8,a7]at G ⊢;omega
      ·intro h;have G:=ca Fin.val h;apply fe;simp only[a8,a7]at G ⊢;omega
     have e2:decide ((B,A)=(a9 u K,a8 i (b6 u K)))=((B,a7 A c)==(a9 u K,a8 (a7 i c) (b6 u K))):=by
      by_cases N:B=a9 u K
      ·by_cases M:A=a8 i (b6 u K)
       ·have g1:=E.mp M;rw[decide_eq_true (Prod.ext N M),beq_iff_eq.mpr (Prod.ext N g1)]
       ·have g1:a7 A c≠a8 (a7 i c) (b6 u K):=fun I=>M (E.mpr I);rw[decide_eq_false (fun H=>M (ca Prod.snd H)),beq_eq_false_iff_ne.mpr (fun H=>g1 (ca Prod.snd H))]
      ·rw[decide_eq_false (fun H=>N (ca Prod.fst H)),beq_eq_false_iff_ne.mpr (fun H=>N (ca Prod.fst H))]
     rw[e2]
     cases((B,a7 A c)==(a9 u K,a8 (a7 i c) (b6 u K)))<;>rfl
   exact e1 (fr 5)
  have b4:(fr 5).map (fun y=>(a9 o y,a8 (a7 c c) (b6 o y)))=z:=by
   simp only[z,L4]
   have O:∀y:X,a8 ⟨0,D⟩ (b6 o y)=b6 o y:=fun y=>by rw[r6,u1]
   simp only[O]
  have c0:∀(f:X->X×Z) (P:X×Z->Bool),(((fr 5).map f).filter P).length=(fr 5).foldl (fun a4 y=>a4+d6 (P (f y))) 0:=by
   intro f P;have J:∀l:List X,((l.map f).filter P).length=l.foldl (fun a4 y=>a4+d6 (P (f y))) 0:=by
    intro l;induction l with
    |nil=>rfl
    |cons K v C=>
     simp only[List.map_cons,List.filter_cons,List.foldl_cons,Nat.zero_add]
     rw[i9 v (fun y=>d6 (P (f y))),<- C]
     cases P (f K)<;>simp[d6,Nat.add_comm]
   exact J (fr 5)
  have e9:(x.filter fun p=>!(z.elem p)).length<=aR.foldl (fun a4 p=>a4+d6 (a5 n b p&&!(a5 o c p))) 0:=by
   rw[c0]
   apply s9 (fr 5) aR (B8 5) d9 (fun y=>!(z.elem (a9 n y,a8 R (b6 n y)))) (fun p=>a5 n b p&&!(a5 o c p)) (fun y=>(a9 n y,a8 b (b6 n y)))
   ·intro y _ F;refine⟨d5 _ _,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
    ·unfold a5;rw[List.any_eq_true];exact⟨y,s8 y,by simp⟩
    ·rw[b0 o c,b4]
     have c4:a7 (a8 b (b6 n y)) c=a8 R (b6 n y):=by
      apply fe;simp only[R,a7,a8];omega
     rw[c4];exact F
   ·intro k _ j _ _ _ f0;exact(f2 b n k n j (ca Prod.snd f0)).2
  have e8:(w.filter fun p=>!(z.elem p)&&!(x.elem p)).length<=aR.foldl (fun a4 p=>a4+d6 (a5 m a p&&!(a5 o c p)&&!(a5 n b p))) 0:=by
   rw[c0]
   apply s9 (fr 5) aR (B8 5) d9 (fun y=>!(z.elem (a9 m y,a8 Q (b6 m y)))&&!(x.elem (a9 m y,a8 Q (b6 m y)))) (fun p=>a5 m a p&&!(a5 o c p)&&!(a5 n b p)) (fun y=>(a9 m y,a8 a (b6 m y)))
   ·intro y _ F;rw[Bool.and_eq_true]at F
    refine⟨d5 _ _,(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩,?_⟩⟩
    ·unfold a5;rw[List.any_eq_true];exact⟨y,s8 y,by simp⟩
    ·rw[b0 o c,b4]
     have c4:a7 (a8 a (b6 m y)) c=a8 Q (b6 m y):=by
      apply fe;simp only[Q,a7,a8];omega
     rw[c4];exact F.1
    ·rw[b0 n b]
     have c4:a7 (a8 a (b6 m y)) c=a8 Q (b6 m y):=by
      apply fe;simp only[Q,a7,a8];omega
     rw[c4];exact F.2
   ·intro k _ j _ _ _ f0;exact(f2 a m k m j (ca Prod.snd f0)).2
  change 11<=5+(x.filter fun p=>!(z.elem p)).length+(w.filter fun p=>!(z.elem p)&&!(x.elem p)).length at h3;omega
 by_cases e7:n4 s r (a7 e g)=2
 ·have L:=e0.2 e7;have a1:a7 d g≠a7 e g:=fun h=>c1 (by
   have G:=ca Fin.val h;apply fe;simp only[a7]at G;omega)
  rcases L with⟨rfl,rfl,b3⟩|⟨rfl,rfl,b3⟩|⟨rfl,rfl,b3⟩|⟨rfl,rfl,b3⟩
  ·apply a0 _ _ _ _ _ _ c3 c2 c1;rw[b3]at a1 ⊢;exact(d4 q _).1 e3 a1
  ·apply a0 _ _ _ _ _ _ c3 c2 c1;rw[b3]at a1 ⊢;exact(d4 q _).2.1 e3 a1
  ·apply a0 _ _ _ _ _ _ c3 c2 c1;rw[b3]at a1 ⊢;exact(d4 q _).2.2.1 e3 a1
  ·apply a0 _ _ _ _ _ _ c3 c2 c1;rw[b3]at a1 ⊢;exact(d4 q _).2.2.2 e3 a1
 ·by_cases e6:n4 s q (a7 d g)=2
  ·have L:=c9.2 e6;have a2:a7 e g≠a7 d g:=fun h=>c1 (by
    have G:=ca Fin.val h;apply fe;simp only[a7]at G;omega)
   have c5:aR.foldl (fun a4 p=>a4+d6 (a5 s g p||a5 r e p||a5 q d p)) 0=aR.foldl (fun a4 p=>a4+d6 (a5 s g p||a5 q d p||a5 r e p)) 0:=by
    apply p6;intro p _;cases a5 s g p<;>cases a5 r e p<;>cases a5 q d p<;>rfl
   rw[c5]
   rcases L with⟨rfl,rfl,b2⟩|⟨rfl,rfl,b2⟩|⟨rfl,rfl,b2⟩|⟨rfl,rfl,b2⟩
   ·apply a0 _ _ _ _ _ _ c2 c3 c1.symm;rw[b2]at a2 ⊢;exact(d4 r _).1 e4 a2
   ·apply a0 _ _ _ _ _ _ c2 c3 c1.symm;rw[b2]at a2 ⊢;exact(d4 r _).2.1 e4 a2
   ·apply a0 _ _ _ _ _ _ c2 c3 c1.symm;rw[b2]at a2 ⊢;exact(d4 r _).2.2.1 e4 a2
   ·apply a0 _ _ _ _ _ _ c2 c3 c1.symm;rw[b2]at a2 ⊢;exact(d4 r _).2.2.2 e4 a2
  ·by_cases e5:n4 r q (a7 d e)=2
   ·have L:=c8.2 e5;have c6:a7 g e≠⟨0,D⟩:=fun h=>c3 (by
     have G:=ca Fin.val h;apply fe;simp only[a7]at G;omega)
    have a3:a7 g e≠a7 d e:=fun h=>c2 (by
     have G:=ca Fin.val h;apply fe;simp only[a7]at G;omega)
    have c5:aR.foldl (fun a4 p=>a4+d6 (a5 s g p||a5 r e p||a5 q d p)) 0=aR.foldl (fun a4 p=>a4+d6 (a5 r e p||a5 q d p||a5 s g p)) 0:=by
     apply p6;intro p _;cases a5 s g p<;>cases a5 r e p<;>cases a5 q d p<;>rfl
    rw[c5]
    rcases L with⟨rfl,rfl,b1⟩|⟨rfl,rfl,b1⟩|⟨rfl,rfl,b1⟩|⟨rfl,rfl,b1⟩
    ·apply a0 _ _ _ _ _ _ c1 c3.symm c2.symm;rw[b1]at a3 ⊢;exact(d4 s _).1 c6 a3
    ·apply a0 _ _ _ _ _ _ c1 c3.symm c2.symm;rw[b1]at a3 ⊢;exact(d4 s _).2.1 c6 a3
    ·apply a0 _ _ _ _ _ _ c1 c3.symm c2.symm;rw[b1]at a3 ⊢;exact(d4 s _).2.2.1 c6 a3
    ·apply a0 _ _ _ _ _ _ c1 c3.symm c2.symm;rw[b1]at a3 ⊢;exact(d4 s _).2.2.2 c6 a3
   ·have g2:aR.foldl (fun a4 p=>a4+d6 (a5 s g p)) 0+aR.foldl (fun a4 p=>a4+d6 (a5 r e p)) 0+aR.foldl (fun a4 p=>a4+d6 (a5 q d p)) 0<=aR.foldl (fun a4 p=>a4+d6 (a5 s g p||a5 r e p||a5 q d p)) 0+aR.foldl (fun a4 p=>a4+d6 (a5 s g p&&a5 r e p)) 0+aR.foldl (fun a4 p=>a4+d6 (a5 s g p&&a5 q d p)) 0+aR.foldl (fun a4 p=>a4+d6 (a5 r e p&&a5 q d p)) 0:=by
     rw[<- n1,<- n1,<- n1,<- n1,<- n1]
     apply u2;intro p _;cases a5 s g p<;>cases a5 r e p<;>cases a5 q d p<;>decide
    rw[i8,i8,i8,i7,i7,i7]at g2
    omega
theorem n5:∀a:X,n4 a (xy (a.val+2)) ⟨63,D⟩=0 /\n4 (xy (a.val+1)) a ⟨0,D⟩=0 /\n4 (xy (a.val+1)) (xy (a.val+2)) ⟨63,D⟩=0 /\n4 a (xy (a.val+4)) ⟨62,D⟩=0 /\n4 a (xy (a.val+1)) ⟨61,D⟩=0:=by decide
def R6 (k:Nat):X:=xy (2*k)
def l7 (k:Nat):Z:=zcoord (320-k%320)
def g9 (k:Nat):X:=xy (2*k+1)
theorem E0 (u:State) (k:Nat):v6 u (R6 k) (l7 k)<->column u (g9 k) (l7 k)≠column u (g9 (k+319)) (l7 (k+319)):=by
 unfold v6 R6 l7 g9;have c:xy ((xy (2*k)).val+1)=xy (2*k+1):=by
  apply fe;simp only[xy];omega
 have b:xy ((xy (2*k)).val+4)=xy (2*(k+319)+1):=by
  apply fe;simp only[xy];omega
 have a:zcoord ((zcoord (320-k%320)).val+1)=zcoord (320-(k+319)%320):=by
  apply fe;simp only[zcoord];omega
 rw[c,b,a]
theorem T8 (b a:Nat) (f:b<320) (e:a<320) (d:g9 b=g9 a) (c:l7 b=l7 a):b=a:=by
 have a1:=ca Fin.val d;simp only[g9,xy]at a1
 have a0:=ca Fin.val c;simp only[l7,zcoord]at a0
 omega
theorem R7 {a b u:State} (e:m6 a b u) (hn:¬l4 u):11<=nR a+nR b:=by
 let P:Nat->Bool:=fun k=>column u (g9 k) (l7 k);have c9:∀k,P (k+320)=P k:=by
  intro k;simp only[P,g9,l7]
  have h1:xy (2*(k+320)+1)=xy (2*k+1):=by apply fe;simp only[xy];omega
  have h2:zcoord (320-(k+320)%320)=zcoord (320-k%320):=by apply fe;simp only[zcoord];omega
  rw[h1,h2]
 let a2:Nat:=(fr 320).foldl (fun a0 k=>a0+d6 (P k.val)) 0;by_cases Y9:55<=a2
 ·have x0:a2<=bC u:=by
   have l1:a2<=aR.foldl (fun a0 p=>a0+d6 (column u p.1 p.2)) 0:=by
    unfold a2;apply s9 (fr 320) aR (B8 320) d9 (fun k=>P k.val) (fun p=>column u p.1 p.2) (fun k=>(g9 k.val,l7 k.val))
    ·intro k _ hk;exact⟨d5 _ _,hk⟩
    ·intro k1 _ k2 _ _ _ b1;apply fe
     exact T8 k1.val k2.val k1.isLt k2.isLt (ca Prod.fst b1) (ca Prod.snd b1)
   have h9:aR.foldl (fun a0 p=>a0+d6 (column u p.1 p.2)) 0<=bC u:=by
    rw[R1 (fun x z=>d6 (column u x z))]
    unfold bC;apply u3;intro z
    unfold sB;have i2:f6 (fun x=>f6 (fun y=>d6 (u x y z)))=f6 (fun y=>f6 (fun x=>d6 (u x y z))):=by
     simp only[l8];omega
    rw[<- i2]
    apply o5;intro x;cases hc:column u x z with
    |false=>simp[d6]
    |true=>
     obtain⟨y,hy⟩:=w5 hc;have h1:=s5 (fun y'=>d6 (u x y' z)) y;rw[hy]at h1;exact h1
   omega
  have h5:=p8 b;rw[n6 e]at h5
  omega
 ·by_cases s2:∃z1 z2 z3:Z,z1≠z2 /\ z1≠z3 /\ z2≠z3 /\(∃x1,v6 u x1 z1) /\ (∃x2,v6 u x2 z2) /\ (∃x3,v6 u x3 z3)
  ·obtain⟨z1,z2,z3,W8,W7,W6,⟨x1,h8⟩,⟨x2,h7⟩,⟨x3,Y1⟩⟩:=s2;have X1:=E9 x1 x2 x3 z1 z2 z3 W8 W7 W6;have b4:aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p||a5 x2 z2 p||a5 x3 z3 p)) 0<=aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p&&!(rA b p.1 p.2))) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x2 z2 p&&!(rA b p.1 p.2))) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x3 z3 p&&!(rA b p.1 p.2))) 0+aR.foldl (fun a0 p=>a0+d6 (rA b p.1 p.2)) 0:=by
    rw[<- n1,<- n1,<- n1]
    apply u2;intro p _;cases a5 x1 z1 p<;>cases a5 x2 z2 p<;>cases a5 x3 z3 p<;>cases rA b p.1 p.2<;>decide
   have O2:=l5 e h8;have O1:=l5 e h7;have Z8:=l5 e Y1;have Z0:=E8 a W8 W7 W6;rw[<- g7]at b4
   omega
  ·have r2:∃k:Fin 320,P k.val=true:=q7 fun e1=>by
    apply hn;intro x z;have j0:∀(x:X) (z:Z),∃k:Fin 320,g9 k.val=x /\ l7 k.val=z:=by
     intro x z
     let s3:Nat:=(64-z.val)%64
     let t:Nat:=(s3+2*x.val+3)%5;refine⟨⟨s3+64*t,by omega⟩,?_,?_⟩
     ·apply fe;simp only[g9,xy,s3,t];omega
     ·apply fe;simp only[l7,zcoord,s3,t];omega
    obtain⟨k,X6,X5⟩:=j0 x z;cases h:column u x z with
    |false=>rfl
    |true=>exact absurd ⟨k,by simp only[P,X6,X5,h]⟩ e1
   have r3:∃k:Fin 320,P k.val=false:=q7 fun e1=>by
    have h3:∀k:Fin 320,P k.val=true:=fun k=>by
     cases h:P k.val with|true=>rfl|false=>exact absurd ⟨k,h⟩ e1
    have Z1:a2=320:=by
     change(fr 320).foldl (fun a0 k=>a0+d6 (P k.val)) 0=320;rw[p6 _ _ (fun _=>1) (fun k _=>by rw[h3 k];rfl),f1,List.length_finRange]
    omega
   have b0:∃k0:Nat,k0<320 /\ P k0=true /\ P (k0+319)=false:=by
    obtain⟨kf,X8⟩:=r3;obtain⟨kt,X7⟩:=r2;exact q7 fun e1=>by
     have l2:∀k:Nat,P k=false->P (k+1)=false:=fun k hk=>by
      cases h:P (k+1)with
      |false=>rfl
      |true=>
       let m:=(k+1)%320;have p2:m<320:=ml _ D;have Y4:P m=true:=by
        have b1:P m=P (k+1):=by
         simp only[P,g9,l7,m]
         have h1:xy (2*((k+1)%320)+1)=xy (2*(k+1)+1):=by apply fe;simp only[xy];omega
         have h2:zcoord (320-(k+1)%320%320)=zcoord (320-(k+1)%320):=by apply fe;simp only[zcoord];omega
         rw[h1,h2]
        rw[b1];exact h
       have c8:P (m+319)=false:=by
        have b1:P (m+319)=P k:=by
         simp only[P,g9,l7,m]
         have h1:xy (2*((k+1)%320+319)+1)=xy (2*k+1):=by apply fe;simp only[xy];omega
         have h2:zcoord (320-((k+1)%320+319)%320)=zcoord (320-k%320):=by apply fe;simp only[zcoord];omega
         rw[h1,h2]
        rw[b1];exact hk
       exact absurd ⟨m,p2,Y4,c8⟩ e1
     have h3:∀d:Nat,P (kf.val+d)=false:=by
      intro d;induction d with|zero=>exact X8|succ d ih=>exact l2 _ ih
     have q2:=h3 (kt.val+320-kf.val);have b1:P (kf.val+(kt.val+320-kf.val))=P kt.val:=by
      have:kf.val+(kt.val+320-kf.val)=kt.val+320:=by omega
      rw[this,c9]
     rw[b1,X7]at q2;cases q2
   obtain⟨k0,I1,c6,c7⟩:=b0;have e6:∃L:Nat,1<=L /\ L<=54 /\ (∀j,j<L->P (k0+j)=true) /\ P (k0+L)=false:=by
    have g1:¬(∀j:Nat,j<55->P (k0+j)=true):=by
     intro W2;have Z4:=s9 (fr 55) (fr 320) (B8 55) (B8 320) (fun _=>true) (fun k=>P k.val) (fun j=>⟨(k0+j.val)%320,ml _ D⟩) (fun j _ _=>⟨s8 _,by
       have b1:P ((k0+j.val)%320)=P (k0+j.val):=by
        simp only[P,g9,l7]
        have h1:xy (2*((k0+j.val)%320)+1)=xy (2*(k0+j.val)+1):=by apply fe;simp only[xy];omega
        have h2:zcoord (320-(k0+j.val)%320%320)=zcoord (320-(k0+j.val)%320):=by apply fe;simp only[zcoord];omega
        rw[h1,h2]
       rw[b1];exact W2 j.val j.isLt⟩)
      (fun j1 _ j2 _ _ _ b1=>by
       have hv:=ca Fin.val b1;simp only at hv;apply fe;omega)
     have Y8:(fr 55).foldl (fun a0 _=>a0+d6 true) 0=55:=by
      change(fr 55).foldl (fun a0 _=>a0+1) 0=55;rw[f1,List.length_finRange]
     have h6:55<=a2:=by
      change 55<=(fr 320).foldl (fun a0 k=>a0+d6 (P k.val)) 0;omega
     exact Y9 h6
    have y4:∀m:Nat,(∃j,j<m /\ P (k0+j)=false)->∃L,L<m /\ (∀j,j<L->P (k0+j)=true) /\ P (k0+L)=false:=by
     intro m;induction m with
     |zero=>rintro⟨j,hj,_⟩;omega
     |succ m' ih=>
      intro Y3;by_cases C2:∃j,j<m' /\ P (k0+j)=false
      ·obtain⟨L,Z9,h1,h2⟩:=ih C2;exact⟨L,by omega,h1,h2⟩
      ·obtain⟨j,Z5,W4⟩:=Y3;have r1:j=m':=q7 fun v0=>C2 ⟨j,by omega,W4⟩
       refine⟨m',by omega,fun i hi=>?_,r1▸W4⟩
       cases h:P (k0+i)with|true=>rfl|false=>exact absurd ⟨i,hi,h⟩ C2
    obtain⟨L,Y5,g3,U2⟩:=y4 55 (q7 fun e1=>g1 (fun j hj=>by
     cases h:P (k0+j)with|true=>rfl|false=>exact absurd ⟨j,hj,h⟩ e1))
    have W5:1<=L:=by
     by_cases h0:L=0
     ·subst h0;rw[Nat.add_zero,c6]at U2;cases U2
     ·omega
    exact⟨L,W5,by omega,g3,U2⟩
   obtain⟨L,W5,Y6,c2,c3⟩:=e6
   let x1:=R6 k0;let z1:=l7 k0
   let x2:=R6 (k0+L);let z2:=l7 (k0+L);have h8:v6 u x1 z1:=by
    rw[E0];rw[show column u (g9 k0) (l7 k0)=P k0 from rfl,
     show column u (g9 (k0+319)) (l7 (k0+319))=P (k0+319) from rfl,c6,c7]
    decide
   have h7:v6 u x2 z2:=by
    rw[E0]
    have m0:P (k0+L+319)=P (k0+(L-1)):=by
     have:k0+L+319=k0+(L-1)+320:=by omega
     rw[this,c9]
    rw[show column u (g9 (k0+L)) (l7 (k0+L))=P (k0+L) from rfl,
      show column u (g9 (k0+L+319)) (l7 (k0+L+319))=P (k0+L+319) from rfl,c3,m0,c2 (L-1) (by omega)]
    decide
   have c0:z1≠z2:=by
    intro b1;have hv:=ca Fin.val b1;simp only[z1,z2,l7,zcoord]at hv;omega
   have b3:∀x' z',v6 u x' z'->z'=z1 \/ z'=z2:=fun x' z' Y2=>q7 fun e1=>s2 ⟨z1,z2,z',c0,fun h=>e1 (Or.inl h.symm),fun h=>e1 (Or.inr h.symm),⟨x1,h8⟩,⟨x2,h7⟩,⟨x',Y2⟩⟩;have a1:∀j:Nat,1<=j->j<L->l7 (k0+j)≠z1 /\ l7 (k0+j)≠z2 /\ 1<=sR a (l7 (k0+j)):=by
    intro j Z6 X9;have m4:l7 (k0+j)≠z1:=by
     intro h;have hv:=ca Fin.val h;simp only[z1,l7,zcoord]at hv;omega
    have m3:l7 (k0+j)≠z2:=by
     intro h;have hv:=ca Fin.val h;simp only[z2,l7,zcoord]at hv;omega
    refine⟨m4,m3,?_⟩
    have y2:column u (g9 (k0+j)) (l7 (k0+j))=true:=c2 j X9;obtain⟨y,hy⟩:=w5 y2;have y3:¬v6 u (g9 (k0+j)) (l7 (k0+j)):=fun hf=>by
     rcases b3 _ _ hf with h|h
     ·exact m4 h
     ·exact m3 h
    have U0:a (g9 (k0+j)) y (l7 (k0+j))=true:=by
     rw[e.2];unfold dT;have s0:column u (xy ((g9 (k0+j)).val+1)) (l7 (k0+j))=column u (xy ((g9 (k0+j)).val+4)) (zcoord ((l7 (k0+j)).val+1)):=q7 fun h=>y3 h;rw[s0,hy]
     cases column u (xy ((g9 (k0+j)).val+4)) (zcoord ((l7 (k0+j)).val+1))<;>rfl
    exact g6 (p5 U0)
   by_cases hL4:4<=L
   ·have⟨e4,e3,W3⟩:=a1 1 (by omega) (by omega)
    have⟨q1,q0,X3⟩:=a1 2 (by omega) (by omega)
    have⟨p4,p3,X2⟩:=a1 3 (by omega) (by omega)
    let e0:=l7 (k0+1);let d2:=l7 (k0+2);let d1:=l7 (k0+3);have C1:e0≠d2:=fun h=>by have hv:=ca Fin.val h;simp only[e0,d2,l7,zcoord]at hv;omega
    have z0:e0≠d1:=fun h=>by have hv:=ca Fin.val h;simp only[e0,d1,l7,zcoord]at hv;omega
    have y5:d2≠d1:=fun h=>by have hv:=ca Fin.val h;simp only[d2,d1,l7,zcoord]at hv;omega
    have Y7:sR a z1+sR a z2+sR a e0+sR a d2+sR a d1<=nR a:=by
     have I2:∀(l:List Z) (f:Z->Nat),l.Nodup->∀(S:List Z),S.Nodup->(∀x∈S,x∈l)->S.foldl (fun a0 x=>a0+f x) 0<=l.foldl (fun a0 z=>a0+f z) 0:=by
      intro l f X4 S;induction S generalizing f with
      |nil=>intro _ _;simp
      |cons hd tl ih=>
       intro p1 e7;simp only[List.foldl_cons,Nat.zero_add]
       rw[i9 tl f,List.nodup_cons]at*
       have Y0:hd∈l:=e7 hd (List.mem_cons_self ..)
       let f0:Z->Nat:=fun z=>if z=hd then 0 else f z;have e9:l.foldl (fun a0 z=>a0+f z) 0=f hd+l.foldl (fun a0 z=>a0+f0 z) 0:=by
        have h1:∀z∈l,f z=(if z=hd then f hd else 0)+f0 z:=fun z _=>by
         simp only[f0]
         by_cases b1:z=hd
         ·subst b1;simp
         ·simp[b1]
        rw[p6 l f _ h1,n1]
        have h2:=y8 l (fun z=>if z=hd then f hd else 0) X4 Y0 (fun z _ v0=>by simp[v0])
        simp only[↓reduceIte]at h2;rw[h2]
       have Z7:=ih f0 p1.2 (fun x hx=>e7 x (List.mem_cons_of_mem _ hx));have e8:tl.foldl (fun a0 x=>a0+f0 x) 0=tl.foldl (fun a0 x=>a0+f x) 0:=by
        apply p6;intro x hx;have v0:x≠hd:=fun h=>p1.1 (h▸hx);simp[f0,v0]
       rw[e9,<- e8];omega
     have U1:([z1,z2,e0,d2,d1]:List Z).Nodup:=by
      change e0≠z1 at e4;change d2≠z1 at q1;change d1≠z1 at p4;change e0≠z2 at e3;change d2≠z2 at q0;change d1≠z2 at p3;simp[List.nodup_cons,c0,e4.symm,q1.symm,p4.symm,e3.symm,q0.symm,p3.symm,C1,z0,y5]
     have hS:=I2 (fr 64) (sR a) (B8 64) [z1,z2,e0,d2,d1] U1 (fun x _=>s8 x);simp only[List.foldl_cons,List.foldl_nil,Nat.zero_add]at hS
     exact hS
    have Z2:8<=sR a z1+sR a z2+nR b:=by
     have O0:a7 z2 z1≠⟨0,D⟩:=fun h=>c0 (by
      have hv:=ca Fin.val h;apply fe;simp only[a7]at hv;omega)
     have Z3:=(o6 x1 x2 (a7 z2 z1) O0).1;have b4:aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p)) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x2 z2 p)) 0<=aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p&&a5 x2 z2 p)) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p&&!(rA b p.1 p.2))) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x2 z2 p&&!(rA b p.1 p.2))) 0+aR.foldl (fun a0 p=>a0+d6 (rA b p.1 p.2)) 0:=by
      rw[<- n1,<- n1,<- n1,<- n1]
      apply u2;intro p _;cases a5 x1 z1 p<;>cases a5 x2 z2 p<;>cases rA b p.1 p.2<;>decide
     rw[i8,i8,i7,<- g7]at b4
     have O2:=l5 e h8;have O1:=l5 e h7;omega
    change 1<=sR a e0 at W3;change 1<=sR a d2 at X3;change 1<=sR a d1 at X2;omega
   ·have a3:x2=xy (x1.val+2*L):=by
     apply fe;simp only[x1,x2,R6,xy];omega
    have a4:a7 z2 z1=zcoord (64-L):=by
     apply fe;simp only[z1,z2,l7,a7,zcoord];omega
    by_cases W1:L=2 \/ L=3
    ·have y1:n4 x1 x2 (a7 z2 z1)=0:=by
      rcases W1 with rfl|rfl
      ·rw[a3,a4];exact(n5 x1).2.2.2.1
      ·rw[a3,a4]
       have X0:xy (x1.val+2*3)=xy (x1.val+1):=by apply fe;simp only[xy];omega
       rw[X0];exact(n5 x1).2.2.2.2
     have⟨e4,e3,W3⟩:=a1 1 (by omega) (by omega)
     have Z0:=E8 a c0 e4.symm e3.symm;have b4:aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p)) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x2 z2 p)) 0<=aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p&&a5 x2 z2 p)) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p&&!(rA b p.1 p.2))) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x2 z2 p&&!(rA b p.1 p.2))) 0+aR.foldl (fun a0 p=>a0+d6 (rA b p.1 p.2)) 0:=by
      rw[<- n1,<- n1,<- n1,<- n1]
      apply u2;intro p _;cases a5 x1 z1 p<;>cases a5 x2 z2 p<;>cases rA b p.1 p.2<;>decide
     rw[i8,i8,i7,y1,<- g7]at b4
     have O2:=l5 e h8;have O1:=l5 e h7;omega
    ·have h4:L=1:=by omega
     subst h4
     have g2:=n5 x1;have m1:n4 x1 x2 (a7 z2 z1)=0:=by rw[a3,a4];exact g2.1
     have c1:g9 k0=xy (x1.val+1):=by apply fe;simp only[x1,R6,g9,xy];omega
     have m2:column u (xy (x1.val+1)) z1=true:=by rw[<- c1];exact c6
     obtain⟨y0,W9⟩:=w5 m2
     let p0:X×Z:=(a9 (xy (x1.val+1)) y0,a8 z1 (b6 (xy (x1.val+1)) y0));have e2:rA b p0.1 p0.2=true:=
      p5 (show b y0 p0.1 p0.2=true by rw[sL e];exact W9)
     have c5:a5 x1 z1 p0=false:=by
      cases h:a5 x1 z1 p0 with
      |false=>rfl
      |true=>
       have e5:=A0 aR (fun p=>d6 (a5 (xy (x1.val+1)) z1 p&&a5 x1 z1 p)) (d5 p0.1 p0.2);have b2:a5 (xy (x1.val+1)) z1 p0=true:=by
        unfold a5;rw[List.any_eq_true];exact⟨y0,s8 y0,by simp[p0]⟩
       rw[i7,L4,g2.2.1,b2,h]at e5
       have O3:d6 (true&&true)=1:=rfl;rw[O3]at e5;omega
     have c4:a5 x2 z2 p0=false:=by
      cases h:a5 x2 z2 p0 with
      |false=>rfl
      |true=>
       have e5:=A0 aR (fun p=>d6 (a5 (xy (x1.val+1)) z1 p&&a5 x2 z2 p)) (d5 p0.1 p0.2);have b2:a5 (xy (x1.val+1)) z1 p0=true:=by
        unfold a5;rw[List.any_eq_true];exact⟨y0,s8 y0,by simp[p0]⟩
       have i1:x2=xy (x1.val+2):=a3;have s1:a7 z2 z1=⟨63,D⟩:=by rw[a4];rfl
       rw[i7,b2,h]at e5
       rw[i1,s1,g2.2.2.1]at e5
       have O3:d6 (true&&true)=1:=rfl;rw[O3]at e5;omega
     have b4:aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p)) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x2 z2 p)) 0+aR.foldl (fun a0 p=>a0+d6 (rA b p.1 p.2&&!(a5 x1 z1 p)&&!(a5 x2 z2 p))) 0<=aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p&&a5 x2 z2 p)) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x1 z1 p&&!(rA b p.1 p.2))) 0+aR.foldl (fun a0 p=>a0+d6 (a5 x2 z2 p&&!(rA b p.1 p.2))) 0+aR.foldl (fun a0 p=>a0+d6 (rA b p.1 p.2)) 0:=by
      rw[<- n1,<- n1,<- n1,<- n1,<- n1]
      apply u2;intro p _;cases a5 x1 z1 p<;>cases a5 x2 z2 p<;>cases rA b p.1 p.2<;>decide
     have I3:1<=aR.foldl (fun a0 p=>a0+d6 (rA b p.1 p.2&&!(a5 x1 z1 p)&&!(a5 x2 z2 p))) 0:=by
      have e5:=A0 aR (fun p=>d6 (rA b p.1 p.2&&!(a5 x1 z1 p)&&!(a5 x2 z2 p))) (d5 p0.1 p0.2);rw[e2,c5,c4]at e5;exact e5
     rw[i8,i8,i7,m1,<- g7]at b4
     have O2:=l5 e h8;have O1:=l5 e h7;have h2a:=r7 a c0;omega
theorem D1 (m:Fin 32):m9 (p7 m)<=rP (p7 m):=by revert m;decide
theorem z4 (a:State):s7 a<=bC a:=by
 unfold s7 bC;apply u3;intro z
 unfold sB;apply o5;intro y
 have h:=D1 (u6 (fun x=>a x y z));rw[f7]at h
 exact h
theorem k8 (a:State):nR a<=s7 a:=by
 unfold nR s7;apply u3;intro z
 unfold sR;apply o5;intro y
 have b:∀m:Fin 32,d6 (rN (p7 m))<=m9 (p7 m):=by decide
 have h:=b (u6 (fun x=>a x y z));rw[f7]at h
 exact h
def U8 (e:X) (d:Z) (a:X) (c b:X×Z):Bool:=(fr 5).any fun y=>
  decide (y≠a /\ ((a9 e y,a8 d (b6 e y))=c \/ (a9 e y,a8 d (b6 e y))=b))
def o2:List (X×X×X×X×X):=[(⟨0,D⟩,⟨1,D⟩,⟨3,D⟩,⟨3,D⟩,⟨1,D⟩),(⟨0,D⟩,⟨3,D⟩,⟨1,D⟩,⟨1,D⟩,⟨3,D⟩),(⟨0,D⟩,⟨3,D⟩,⟨4,D⟩,⟨3,D⟩,⟨2,D⟩),(⟨0,D⟩,⟨4,D⟩,⟨3,D⟩,⟨2,D⟩,⟨3,D⟩),(⟨1,D⟩,⟨0,D⟩,⟨4,D⟩,⟨2,D⟩,⟨3,D⟩),(⟨1,D⟩,⟨0,D⟩,⟨4,D⟩,⟨3,D⟩,⟨4,D⟩),(⟨1,D⟩,⟨2,D⟩,⟨4,D⟩,⟨2,D⟩,⟨0,D⟩),(⟨1,D⟩,⟨4,D⟩,⟨0,D⟩,⟨3,D⟩,⟨2,D⟩),(⟨1,D⟩,⟨4,D⟩,⟨0,D⟩,⟨4,D⟩,⟨3,D⟩),(⟨1,D⟩,⟨4,D⟩,⟨2,D⟩,⟨0,D⟩,⟨2,D⟩),(⟨2,D⟩,⟨1,D⟩,⟨4,D⟩,⟨1,D⟩,⟨3,D⟩),(⟨2,D⟩,⟨4,D⟩,⟨1,D⟩,⟨3,D⟩,⟨1,D⟩),(⟨4,D⟩,⟨1,D⟩,⟨2,D⟩,⟨2,D⟩,⟨0,D⟩),(⟨4,D⟩,⟨1,D⟩,⟨2,D⟩,⟨3,D⟩,⟨1,D⟩),(⟨4,D⟩,⟨2,D⟩,⟨1,D⟩,⟨0,D⟩,⟨2,D⟩),(⟨4,D⟩,⟨2,D⟩,⟨1,D⟩,⟨1,D⟩,⟨3,D⟩),(⟨4,D⟩,⟨3,D⟩,⟨4,D⟩,⟨1,D⟩,⟨0,D⟩),(⟨4,D⟩,⟨4,D⟩,⟨3,D⟩,⟨0,D⟩,⟨1,D⟩)]
theorem A1 (a:X):∀b0 a4 a1 a0:X,b0≠a4->a1≠a->a0≠a->
   let a3:=d8 b0 a;let b2:=a7 ⟨0,D⟩ (b6 a3 a)
   let a2:=d8 a4 a;let b1:=a7 ⟨0,D⟩ (b6 a2 a)
   let b:=a8 b2 (b6 a3 a1);b≠⟨0,D⟩->a8 b1 (b6 a2 a0)=b->
   o2.elem (a,b0,a4,a1,a0)=true:=by
 revert a;apply n8<;>decide
theorem O4:∀t,o2.elem t=true->∀b1 a:X,
   let (b,b4,b3,a2,a1):=t
   let a0:=d8 b4 b;let c2:=a7 ⟨0,D⟩ (b6 a0 b)
   let b0:=d8 b3 b
   let e:=a8 c2 (b6 a0 a2)
   let b2:=a9 a0 a2;b2≠b1->(a9 b0 a1=b2 \/ a9 b0 a1=b1)->
   let a4:=d8 b2 a;let c1:=a7 e (b6 a4 a)
   let a3:=d8 b1 a;let c0:=a7 e (b6 a3 a);U8 a4 c1 a (b4,⟨0,D⟩) (b3,⟨0,D⟩)=true->
   U8 a3 c0 a (b4,⟨0,D⟩) (b3,⟨0,D⟩)=true->False:=by
 intro t c;have d:t∈o2:=List.mem_of_elem_eq_true c;simp only[o2,List.mem_cons,List.not_mem_nil,or_false]at d
 rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>decide
theorem x6:∀(a4 a3 b a1 a0 b1 a:X),a4≠a3->a1≠b->a0≠b->
   let b0:=d8 a4 b
   let c3:=a7 ⟨0,D⟩ (b6 b0 b)
   let a2:=d8 a3 b
   let c2:=a7 ⟨0,D⟩ (b6 a2 b)
   let l:=a8 c3 (b6 b0 a1)
   let b4:=a9 b0 a1;l≠⟨0,D⟩->
   a8 c2 (b6 a2 a0)=l->b4≠b1->(a9 a2 a0=b4 \/ a9 a2 a0=b1)->
   let b3:=d8 b4 a
   let c1:=a7 l (b6 b3 a)
   let b2:=d8 b1 a
   let c0:=a7 l (b6 b2 a);U8 b3 c1 a (a4,⟨0,D⟩) (a3,⟨0,D⟩)=true->
   U8 b2 c0 a (a4,⟨0,D⟩) (a3,⟨0,D⟩)=true->False:=fun a4 a3 b a1 a0 b1 a k j i h g f e d c=>O4 (b,a4,a3,a1,a0) (A1 b a4 a3 a1 a0 k j i h g) b1 a f e d c
def U9 (f:X) (e:Z) (a:X) (d c b:X×Z):Bool:=(fr 5).any fun y=>
  decide (y≠a /\((a9 f y,a8 e (b6 f y))=d \/(a9 f y,a8 e (b6 f y))=c \/(a9 f y,a8 e (b6 f y))=b))
def t5:List (X×X×X×X×X×X×X):=[(⟨1,D⟩,⟨0,D⟩,⟨2,D⟩,⟨4,D⟩,⟨2,D⟩,⟨3,D⟩,⟨1,D⟩),(⟨1,D⟩,⟨4,D⟩,⟨2,D⟩,⟨0,D⟩,⟨3,D⟩,⟨2,D⟩,⟨1,D⟩),(⟨4,D⟩,⟨1,D⟩,⟨0,D⟩,⟨2,D⟩,⟨3,D⟩,⟨1,D⟩,⟨4,D⟩),(⟨4,D⟩,⟨2,D⟩,⟨0,D⟩,⟨1,D⟩,⟨1,D⟩,⟨3,D⟩,⟨4,D⟩)]
theorem O5:∀t,o2.elem t=true->∀b a0:X,
   let (x,c,a,a1,b1):=t;c≠b->b≠a->a0≠E5 x ⟨1,D⟩->
   let a3:=d8 c x;let b0:=a7 ⟨0,D⟩ (b6 a3 x)
   let d:=E5 x ⟨1,D⟩
   let a2:=d8 b d;let a4:=a7 ⟨0,D⟩ (b6 a2 d)
   let g:=a8 b0 (b6 a3 a1);a8 a4 (b6 a2 a0)=g->
   t5.elem (x,c,b,a,a1,b1,a0)=true:=by
 intro t e;have f:t∈o2:=List.mem_of_elem_eq_true e;simp only[o2,List.mem_cons,List.not_mem_nil,or_false]at f
 rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>decide
theorem O6:∀t,t5.elem t=true->∀a2 d:X,
   let (x,c,b,a,b4,b2,b3):=t
   let b1:=d8 c x;let c2:=a7 ⟨0,D⟩ (b6 b1 x)
   let c0:=d8 a x
   let e:=E5 x ⟨1,D⟩
   let c1:=d8 b e
   let h:=a8 c2 (b6 b1 b4)
   let a3:=a9 b1 b4;a3≠a2->
   (a9 c0 b2=a3 \/ a9 c0 b2=a2)->(a9 c1 b3=a3 \/ a9 c1 b3=a2)->
   let a1:=d8 a3 d;let b0:=a7 h (b6 a1 d)
   let a0:=d8 a2 d;let a4:=a7 h (b6 a0 d);U9 a1 b0 d (c,⟨0,D⟩) (b,⟨0,D⟩) (a,⟨0,D⟩)=true->
   U9 a0 a4 d (c,⟨0,D⟩) (b,⟨0,D⟩) (a,⟨0,D⟩)=true->False:=by
 intro t f;have g:t∈t5:=List.mem_of_elem_eq_true f;simp only[t5,List.mem_cons,List.not_mem_nil,or_false]at g
 rcases g with rfl|rfl|rfl|rfl<;>decide
theorem x7:∀(x c b a a2 a0 a1 a3 d:X),c≠b->c≠a->b≠a->a2≠x->a0≠x->a1≠E5 x ⟨1,D⟩->
   let c1:=d8 c x;let c4:=a7 ⟨0,D⟩ (b6 c1 x)
   let b2:=d8 a x;let c2:=a7 ⟨0,D⟩ (b6 b2 x)
   let e:=E5 x ⟨1,D⟩
   let b3:=d8 b e;let c3:=a7 ⟨0,D⟩ (b6 b3 e)
   let o:=a8 c4 (b6 c1 a2)
   let b1:=a9 c1 a2;o≠⟨0,D⟩->
   a8 c2 (b6 b2 a0)=o->a8 c3 (b6 b3 a1)=o->b1≠a3->(a9 b2 a0=b1 \/ a9 b2 a0=a3)->(a9 b3 a1=b1 \/ a9 b3 a1=a3)->
   let b0:=d8 b1 d;let c0:=a7 o (b6 b0 d)
   let a4:=d8 a3 d;let b4:=a7 o (b6 a4 d);U9 b0 c0 d (c,⟨0,D⟩) (b,⟨0,D⟩) (a,⟨0,D⟩)=true->
   U9 a4 b4 d (c,⟨0,D⟩) (b,⟨0,D⟩) (a,⟨0,D⟩)=true->False:=fun x c b a a2 a0 a1 a3 d n m l k j i h g f c9 c8 c7 c6 c5=>O6 (x,c,b,a,a2,a0,a1)
  (O5 (x,c,a,a2,a0) (A1 x c a a2 a0 m k j h g) b a1 n l i f)
  a3 d c9 c8 c7 c6 c5
theorem b7 {c:State} (c6:s7 c=nR c) {y:X} {z:Z} (a4:rA c y z=true):m9 (fun x=>c x y z)=1:=by
 have b1:∀b a,d6 (rA c b a)<=m9 (fun x=>c x b a):=fun b a=>by
  have n:∀m:Fin 32,d6 (rN (p7 m))<=m9 (p7 m):=by decide
  have h:=n (u6 (fun x=>c x b a));rw[f7]at h;exact h
 have a3:=b1 y z;rw[a4]at a3
 have c1:d6 true=1:=rfl;rw[c1]at a3
 have c3:m9 (fun x=>c x y z)<=1:=q7 fun c5=>by
  have a0:∀{α:Type} (l:List α) (f g:α->Nat) (d:α),d∈l->(∀x∈l,f x<=g x)->f d+1<=g d->l.foldl (fun b3 x=>b3+f x) 0+1<=l.foldl (fun b3 x=>b3+g x) 0:=by
   intro α l f g d b4 b2 b0;induction l with
   |nil=>cases b4
   |cons k e i=>
    simp only[List.foldl_cons,Nat.zero_add]
    rw[i9 e f,i9 e g]
    have c2:=u2 e f g (fun x j=>b2 x (List.mem_cons_of_mem _ j));have c4:=b2 k (List.mem_cons_self ..);rcases List.mem_cons.mp b4 with rfl|a2
    ·omega
    ·have:=i a2 (fun x j=>b2 x (List.mem_cons_of_mem _ j));omega
  have a1:sR c z+1<=f6 (fun b=>m9 (fun x=>c x b z)):=a0 (fr 5) (fun b=>d6 (rA c b z)) (fun b=>m9 (fun x=>c x b z)) y (s8 y) (fun b _=>b1 b z) (by rw[a4,c1];omega)
  have c0:nR c+1<=s7 c:=a0 (fr 64) (sR c) (fun a=>f6 (fun b=>m9 (fun x=>c x b a))) z (s8 z) (fun a _=>o5 _ _ (fun b=>b1 b a)) a1;omega
 omega
theorem m7 {c:State} (l:l4 c) {z:Z} {e d:X} (a4:e≠d) (a0:∀y:X,y≠e->y≠d->rA c y z=false):∀x:X,c x e z=c x d z:=by
 intro x;have a3:=l x z;have j:∀y:X,y≠e->y≠d->c x y z=false:=fun y o n=>P8 (a0 y o n) x;have a2:∀(a b:X),a≠b->∀(f:X->Bool),(∀y,y≠a->y≠b->f y=false)->((((f ⟨0,D⟩^^f ⟨1,D⟩)^^f ⟨2,D⟩)^^f ⟨3,D⟩)^^f ⟨4,D⟩)=false->f a=f b:=by
  intro a b b1 f k m;have a1:∀(a b:X) (i h:Bool),a≠b->
    let g:X->Bool:=fun y=>if y=a then i else if y=b then h else false;((((g ⟨0,D⟩^^g ⟨1,D⟩)^^g ⟨2,D⟩)^^g ⟨3,D⟩)^^g ⟨4,D⟩)=false->
    i=h:=by decide
  have b0:f=fun y=>if y=a then f a else if y=b then f b else false:=by
   funext y;by_cases o:y=a
   ·subst o;simp
   ·by_cases n:y=b
    ·subst n;simp[o]
    ·simp[o,n,k y o n]
  rw[b0]at m
  exact a1 a b (f a) (f b) b1 m
 exact a2 e d a4 (fun y=>c x y z) j a3
theorem o3 {c:State} {z:Z} (h:sR c z=2):∃e d:X,e≠d /\ rA c e z=true /\ rA c d z=true /\(∀y:X,y≠e->y≠d->rA c y z=false):=by
 have a0:∀m:Fin 32,f6 (fun y=>d6 (p7 m y))=2->∃e d:X,e≠d /\ p7 m e=true /\ p7 m d=true /\(∀y:X,y≠e->y≠d->p7 m y=false):=by decide
 have g:=f7 (fun y=>rA c y z);have a3:f6 (fun y=>d6 (p7 (u6 (fun y=>rA c y z)) y))=2:=by
  rw[g];exact h
 obtain⟨e,d,a2,i,a1,f⟩:=a0 _ a3;rw[g]at i a1
 exact⟨e,d,a2,i,a1,fun y a b=>by have:=f y a b;rw[g]at this;exact this⟩
theorem I4 {c:State} {z:Z} (j:sR c z=3):∃g f e:X,g≠f /\ g≠e /\ f≠e /\rA c g z=true /\ rA c f z=true /\ rA c e z=true /\(∀y:X,y≠g->y≠f->y≠e->rA c y z=false):=by
 have a0:∀m:Fin 32,f6 (fun y=>d6 (p7 m y))=3->∃g f e:X,g≠f /\ g≠e /\ f≠e /\p7 m g=true /\ p7 m f=true /\ p7 m e=true /\(∀y:X,y≠g->y≠f->y≠e->p7 m y=false):=by decide
 have i:=f7 (fun y=>rA c y z);have a3:f6 (fun y=>d6 (p7 (u6 (fun y=>rA c y z)) y))=3:=by
  rw[i];exact j
 obtain⟨g,f,e,b1,b0,a4,k,a2,a1,h⟩:=a0 _ a3;rw[i]at k a2 a1
 exact⟨g,f,e,b1,b0,a4,k,a2,a1,fun y a b d=>by have:=h y a b d;rw[i]at this;exact this⟩
theorem C0 {c:State} (m:l4 c) {z:Z} {h f e:X} (b2:h≠f) (b1:h≠e) (b0:f≠e) (a0:∀y:X,y≠h->y≠f->y≠e->rA c y z=false):∀x:X,Bool.xor (c x h z) (c x f z)=c x e z:=by
 intro x;have a2:=m x z;have l:∀y:X,y≠h->y≠f->y≠e->c x y z=false:=fun y a b d=>P8 (a0 y a b d) x;have a1:∀(a b d:X) (k j i:Bool),a≠b->a≠d->b≠d->
   let g:X->Bool:=fun y=>if y=a then k else if y=b then j else if y=d then i else false;((((g ⟨0,D⟩^^g ⟨1,D⟩)^^g ⟨2,D⟩)^^g ⟨3,D⟩)^^g ⟨4,D⟩)=false->
   (k^^j)=i:=by decide
 have a4:(fun y=>c x y z)=fun y=>if y=h then c x h z else if y=f then c x f z else if y=e then c x e z else false:=by
  funext y;by_cases p:y=h
  ·subst p;simp
  ·by_cases o:y=f
   ·subst o;simp[p]
   ·by_cases n:y=e
    ·subst n;simp[p,o]
    ·simp[p,o,n,l y p o n]
 have a3:(((((fun y=>c x y z) ⟨0,D⟩^^(fun y=>c x y z) ⟨1,D⟩)^^(fun y=>c x y z) ⟨2,D⟩)^^(fun y=>c x y z) ⟨3,D⟩)^^(fun y=>c x y z) ⟨4,D⟩)=false:=a2;rw[a4]at a3
 exact a1 h f e (c x h z) (c x f z) (c x e z) b2 b1 b0 a3
theorem R8 {a b u c d v:State} (e:m6 a b u) (f:m6 c d v) (hu:l4 u) (hv:l4 v) (hl:∃x y z,a x y z=true) (h5:∀y z,rA b y z=rA c y z) (c5:∀y z,rW (fun x=>b x y z) (fun x=>c x y z)≠0):4<=nR a /\ 6<=s7 c /\ 3<=nR d:=by
 have U2:=sE e hu;have U0:=sE f hv;have a1:l4 c:=U0.symm▸hv;have W8:nR b=nR c:=by
  unfold nR;apply l3;intro z;unfold sR;apply p6;intro y _;rw[h5 y z]
 have h4a:4<=nR a:=by
  rw[U2]at hl ⊢
  obtain⟨x0,y0,z0,h0⟩:=hl;have p3:∃x1 y1 z1,z1≠z0 /\ u x1 y1 z1=true:=q7 fun hno=>by
   let W5:=a9 x0 y0
   let f0:=a8 z0 (b6 x0 y0);have hb0:rA c W5 f0=true:=by
    rw[<- h5];exact p5 (show b y0 W5 f0=true by rw[sL e];exact h0)
   obtain⟨xc,hxc⟩:=(S6 c W5 f0).mp hb0;obtain⟨h2,X6,X7⟩:=lP (a1 xc f0) hxc;have Z2:rA b h2 f0=true:=by rw[h5];exact p5 X7
   obtain⟨e6,X9⟩:=(S6 b h2 f0).mp Z2;have hu':=iL e X9;have s2:a7 f0 (b6 (d8 h2 e6) e6)=z0:=q7 fun I1=>hno ⟨d8 h2 e6,e6,a7 f0 (b6 (d8 h2 e6) e6),I1,hu'⟩;have Z3:a8 z0 (b6 (d8 h2 e6) e6)=a8 z0 (b6 x0 y0):=by
    change a8 z0 (b6 (d8 h2 e6) e6)=f0;rw[<- s2,i3]
   have⟨y4,s3⟩:=f2 z0 _ _ _ _ Z3;have hyd:h2=W5:=by
    have:=t9 h2 e6;rw[y4,s3]at this;exact this.symm
   exact X6 hyd
  obtain⟨x1,y1,z1,X5,h1⟩:=p3;have g1:=o9 hu (p5 h0);have g2:=o9 hu (p5 h1);have g3:=r7 u X5.symm;omega
 have q1:∃zA zB:Z,zA≠zB /\ 2<=sR c zA /\ 2<=sR c zB:=by
  rw[U2]at hl
  obtain⟨x0,y0,z0,h0⟩:=hl;obtain⟨v0,Y2,hv0⟩:=lP (hu x0 z0) h0
  let zA:=a8 z0 (b6 x0 y0);let zB:=a8 z0 (b6 x0 v0);have h6:zA≠zB:=fun h=>Y2 (f2 z0 x0 y0 x0 v0 h).2.symm;have hA:rA c (a9 x0 y0) zA=true:=by rw[<- h5];exact p5 (show b y0 _ _=true by rw[sL e];exact h0)
  have hB:rA c (a9 x0 v0) zB=true:=by rw[<- h5];exact p5 (show b v0 _ _=true by rw[sL e];exact hv0)
  exact⟨zA,zB,h6,o9 a1 hA,o9 a1 hB⟩
 obtain⟨zA,zB,h6,h2A,h2B⟩:=q1;have h4c:4<=nR c:=by have:=r7 c h6;omega
 have h4hc:4<=s7 c:=Nat.le_trans h4c (k8 c);have h6c:6<=s7 c:=q7 fun hlt=>by
  have W6:nR c<=5:=by have:=k8 c;omega
  have a2:∀z:Z,z≠zA->z≠zB->sR c z=0:=fun z hzA hzB=>q7 fun hnz=>by
    obtain⟨y,hy⟩:∃y,rA c y z=true:=q7 fun h=>hnz ((t3 c z).mpr (fun y=>by cases hy:rA c y z with|false=>rfl|true=>exact absurd ⟨y,hy⟩ h))
    have g:=o9 a1 hy;have g3:=E8 c h6 hzA.symm hzB.symm;omega
  have Y5:nR c=sR c zA+sR c zB:=by
   exact P6 (fr 64) (sR c) (B8 64) (s8 zA) (s8 zB) h6 (fun z _ a b=>a2 z a b)
  let a4 (z:Z):Nat:=f6 (fun y=>m9 (fun x=>c x y z));have hhw_2:s7 c=a4 zA+a4 zB:=by
   exact P6 (fr 64) a4 (B8 64) (s8 zA) (s8 zB) h6 (fun z _ a b=>by
     have h3:=(t3 c z).mp (a2 z a b);unfold a4;rw[l8];have h0:∀y,m9 (fun x=>c x y z)=0:=fun y=>by
      unfold m9;have:rN (fun x=>c x y z)=false:=h3 y;simp[this]
     simp[h0])
  have b2:∀z,sR c z=2->a4 z=2 \/ a4 z=4:=by
   intro z hz2;obtain⟨y1,y2,I1,h1,h2t,ho⟩:=o3 hz2;have h9:(fun x=>c x y1 z)=(fun x=>c x y2 z):=by funext x;exact m7 a1 I1 ho x
   have h0:∀y,y≠y1->y≠y2->m9 (fun x=>c x y z)=0:=fun y a b=>by
    unfold m9;have:rN (fun x=>c x y z)=false:=ho y a b;simp[this]
   have y5:a4 z=m9 (fun x=>c x y1 z)+m9 (fun x=>c x y2 z):=by
    exact P6 (fr 5) (fun y=>m9 (fun x=>c x y z)) (B8 5) (s8 y1) (s8 y2) I1 (fun y _ a b=>h0 y a b)
   have s0:m9 (fun x=>c x y1 z)=1 \/ m9 (fun x=>c x y1 z)=2:=by
    have hc:∀m:Fin 32,rN (p7 m)=true->m9 (p7 m)=1 \/ m9 (p7 m)=2:=by decide
    have hm:=f7 (fun x=>c x y1 z);have h1':rN (p7 (u6 (fun x=>c x y1 z)))=true:=by rw[hm];exact h1
    have hr:=hc _ h1';rw[hm]at hr;exact hr
   rcases s0 with h|h
   ·left;rw[y5,<- h9,h]
   ·right;rw[y5,<- h9,h]
  by_cases h4eq:s7 c=4
  ·have Y7:=k8 c
   have Z5:sR c zA=2:=by omega
   have Z4:sR c zB=2:=by omega
   obtain⟨e5,e4,q2,h1a,h1b,hoA⟩:=o3 Z5;obtain⟨c4,c3,d1,Z7,Z6,hoB⟩:=o3 Z4;have l1:(fun x=>c x e5 zA)=(fun x=>c x e4 zA):=by funext x;exact m7 a1 q2 hoA x
   have k2:(fun x=>c x c4 zB)=(fun x=>c x c3 zB):=by funext x;exact m7 a1 d1 hoB x
   have Y1:m9 (fun x=>c x e5 zA)=1:=b7 (by omega) h1a
   have Y0:m9 (fun x=>c x e4 zA)=1:=b7 (by omega) h1b
   have k0:m9 (fun x=>c x c4 zB)=1:=b7 (by omega) Z7
   have j2:m9 (fun x=>c x c3 zB)=1:=b7 (by omega) Z6
   let xA:=B0 (fun x=>c x e5 zA)
   let xB:=B0 (fun x=>c x c4 zB);have Z1:b xA e5 zA=true:=g5 _ _ (c5 e5 zA) Y1;have Z0:b xA e4 zA=true:=by
    have hx:B0 (fun x=>c x e4 zA)=xA:=by simp only[xA,l1]
    rw[<- hx];exact g5 _ _ (c5 e4 zA) Y0
   have q0:b xB c4 zB=true:=g5 _ _ (c5 c4 zB) k0;have p4:b xB c3 zB=true:=by
    have hx:B0 (fun x=>c x c3 zB)=xB:=by simp only[xB,k2]
    rw[<- hx];exact g5 _ _ (c5 c3 zB) j2
   have b4:∀y1:X,b xA y1 zA=true->∃uy:X,uy≠xA /\
      let ux:=d8 y1 xA
      let uz:=a7 zA (b6 ux xA);a8 uz (b6 ux uy)=zB /\ (a9 ux uy=c4 \/ a9 ux uy=c3):=by
    intro y1 U1;have Y4:=iL e U1;obtain⟨uy,a3,k1⟩:=lP (hu _ _) Y4
    let ux:=d8 y1 xA;let uz:=a7 zA (b6 ux xA);have a0:rA c (a9 ux uy) (a8 uz (b6 ux uy))=true:=by
     rw[<- h5];exact p5 (show b uy _ _=true by rw[sL e];exact k1)
    have m4:a8 uz (b6 ux uy)≠zA:=fun h=>by
     have h3:a8 uz (b6 ux xA)=zA:=i3 _ _;exact a3 (f2 uz ux uy ux xA (h.trans h3.symm)).2
    have I2:a8 uz (b6 ux uy)=zB:=q7 fun m0=>by
     have h0:=(t3 c _).mp (a2 _ m4 m0) (a9 ux uy);rw[h0]at a0;cases a0
    have p2:a9 ux uy=c4 \/ a9 ux uy=c3:=q7 fun b3=>by
     have h0:=hoB (a9 ux uy) (fun h=>b3 (Or.inl h)) (fun h=>b3 (Or.inr h));rw[I2]at a0;rw[h0]at a0;cases a0
    exact⟨uy,a3,I2,p2⟩
   obtain⟨j1,c8,W3,W4⟩:=b4 e5 Z1;obtain⟨j0,c7,W2,i2⟩:=b4 e4 Z0
   let dz:=a7 zB zA;have c1:dz≠⟨0,D⟩:=fun h=>h6 (by
    have hv:=ca Fin.val h;apply fe;simp only[dz,a7]at hv;omega)
   have c0:∀y2:X,b xB y2 zB=true->U8 (d8 y2 xB) (a7 dz (b6 (d8 y2 xB) xB)) xB (e5,⟨0,D⟩) (e4,⟨0,D⟩)=true:=by
    intro y2 U1;have Y3:=iL e U1;obtain⟨uy,a3,k1⟩:=lP (hu _ _) Y3
    let ux:=d8 y2 xB;let uz:=a7 zB (b6 ux xB);have a0:rA c (a9 ux uy) (a8 uz (b6 ux uy))=true:=by
     rw[<- h5];exact p5 (show b uy _ _=true by rw[sL e];exact k1)
    have m0:a8 uz (b6 ux uy)≠zB:=fun h=>by
     have h3:a8 uz (b6 ux xB)=zB:=i3 _ _;exact a3 (f2 uz ux uy ux xB (h.trans h3.symm)).2
    have I3:a8 uz (b6 ux uy)=zA:=q7 fun m4=>by
     have h0:=(t3 c _).mp (a2 _ m4 m0) (a9 ux uy);rw[h0]at a0;cases a0
    have Y9:a9 ux uy=e5 \/ a9 ux uy=e4:=q7 fun b3=>by
     have h0:=hoA (a9 ux uy) (fun h=>b3 (Or.inl h)) (fun h=>b3 (Or.inr h));rw[I3]at a0;rw[h0]at a0;cases a0
    have b1:a8 (a7 dz (b6 ux xB)) (b6 ux uy)=⟨0,D⟩:=by
     have hv:=ca Fin.val I3;apply fe;simp only[dz,ux,uz,a8,a7]at hv ⊢;omega
    unfold U8;rw[List.any_eq_true]
    refine⟨uy,s8 uy,decide_eq_true ⟨a3,?_⟩⟩
    rcases Y9 with h|h
    ·left;exact Prod.ext h b1
    ·right;exact Prod.ext h b1
   have e3:=c0 c4 q0;have e2:=c0 c3 p4;have b0:a8 (a7 ⟨0,D⟩ (b6 (d8 e5 xA) xA)) (b6 (d8 e5 xA) j1)=dz:=by
    have hv:=ca Fin.val W3;apply fe;simp only[dz,a8,a7]at hv ⊢;omega
   have e7:a8 (a7 ⟨0,D⟩ (b6 (d8 e4 xA) xA)) (b6 (d8 e4 xA) j0)=dz:=by
    have hv:=ca Fin.val W2;apply fe;simp only[dz,a8,a7]at hv ⊢;omega
   rcases W4 with h8|h7
   ·exact x6 e5 e4 xA j1 j0 c3 xB q2 c8 c7 (by rw[b0];exact c1) (by rw[b0,e7]) (by rw[h8];exact d1) (by rw[h8];exact i2) (by rw[b0,h8];exact e3) (by rw[b0];exact e2)
   ·exact x6 e5 e4 xA j1 j0 c4 xB q2 c8 c7 (by rw[b0];exact c1) (by rw[b0,e7]) (by rw[h7];exact d1.symm) (by rw[h7];exact i2.symm) (by rw[b0,h7];exact e2) (by rw[b0];exact e3)
  ·have h5eq:s7 c=5:=by omega
   have hrc5:nR c=5:=q7 fun I1=>by
    have h4:nR c=4:=by omega
    have Z5:sR c zA=2:=by omega
    have Z4:sR c zB=2:=by omega
    rcases b2 zA Z5 with ha'|ha'<;>rcases b2 zB Z4 with Z2|Z2<;>omega
   have c9:∀(z3 z2:Z),z3≠z2->sR c z3=3->sR c z2=2->(∀z,z≠z3->z≠z2->sR c z=0)->False:=by
    intro z3 z2 h32 hs3 hs2 C2;obtain⟨y1,y2,y3,s0,X1,X0,ha1,ha2,ha3,W7⟩:=I4 hs3;obtain⟨c4,c3,d1,Z7,Z6,ho2⟩:=o3 hs2;have hw1:=b7 (by omega) ha1
    have Z9:=b7 (by omega) ha2
    have Z8:=b7 (by omega) ha3
    have k0:=b7 (by omega) Z7
    have j2:=b7 (by omega) Z6
    have l2:(fun x=>c x c4 z2)=(fun x=>c x c3 z2):=by funext x;exact m7 a1 d1 ho2 x
    let x2:=B0 (fun x=>c x c4 z2);have q0:b x2 c4 z2=true:=g5 _ _ (c5 c4 z2) k0;have p4:b x2 c3 z2=true:=by
     have hx:B0 (fun x=>c x c3 z2)=x2:=by simp only[x2,l2]
     rw[<- hx];exact g5 _ _ (c5 c3 z2) j2
    have x3:=C0 a1 s0 X1 X0 W7;have e9:=f7 (fun x=>c x y1 z3);have e8:=f7 (fun x=>c x y2 z3);have i1:(fun x=>Bool.xor (p7 (u6 (fun x=>c x y1 z3)) x) (p7 (u6 (fun x=>c x y2 z3)) x))=(fun x=>c x y3 z3):=by
     funext x;rw[e9,e8,x3 x]
    have W1:=(w0 (u6 (fun x=>c x y1 z3)) (u6 (fun x=>c x y2 z3)) (by rw[e9];exact hw1) (by rw[e8];exact Z9) (by rw[i1];exact Z8)).2
    rw[i1,e9,e8]at W1
    have c6:∀(yA yB yC x:X),yA≠yB->yA≠yC->yB≠yC->(∀y,y≠yA->y≠yB->y≠yC->rA c y z3=false)->b x yA z3=true->b (E5 x ⟨1,D⟩) yB z3=true->b x yC z3=true->False:=by
     intro yA yB yC x hab hac W9 C1 hbA hbB hbC;have Y6:∀(mx my:X),b mx my z3=true->∃uy:X,uy≠mx /\
        let ux:=d8 my mx;let uz:=a7 z3 (b6 ux mx);a8 uz (b6 ux uy)=z2 /\ (a9 ux uy=c4 \/ a9 ux uy=c3):=by
      intro mx my hbm;have Y4:=iL e hbm;obtain⟨uy,a3,k1⟩:=lP (hu _ _) Y4
      let ux:=d8 my mx;let uz:=a7 z3 (b6 ux mx);have a0:rA c (a9 ux uy) (a8 uz (b6 ux uy))=true:=by
       rw[<- h5];exact p5 (show b uy _ _=true by rw[sL e];exact k1)
      have p0:a8 uz (b6 ux uy)≠z3:=fun h=>by
       have h3:a8 uz (b6 ux mx)=z3:=i3 _ _;exact a3 (f2 uz ux uy ux mx (h.trans h3.symm)).2
      have O1:a8 uz (b6 ux uy)=z2:=q7 fun p1=>by
       have h0:=(t3 c _).mp (C2 _ p0 p1) (a9 ux uy);rw[h0]at a0;cases a0
      have p2:a9 ux uy=c4 \/ a9 ux uy=c3:=q7 fun b3=>by
       have h0:=ho2 (a9 ux uy) (fun h=>b3 (Or.inl h)) (fun h=>b3 (Or.inr h));rw[O1]at a0;rw[h0]at a0;cases a0
      exact⟨uy,a3,O1,p2⟩
     obtain⟨X4,e1,hAz,hAy⟩:=Y6 x yA hbA;obtain⟨X2,d2,hCz,hCy⟩:=Y6 x yC hbC;obtain⟨X3,e0,hBz,hBy⟩:=Y6 (E5 x ⟨1,D⟩) yB hbB
     let dz:=a7 z2 z3;have c1:dz≠⟨0,D⟩:=fun h=>h32 (by
      have hv:=ca Fin.val h;apply fe;simp only[dz,a7]at hv;omega)
     have c2:a8 (a7 ⟨0,D⟩ (b6 (d8 yA x) x)) (b6 (d8 yA x) X4)=dz:=by
      have hv:=ca Fin.val hAz;apply fe;simp only[dz,a8,a7]at hv ⊢;omega
     have O2:a8 (a7 ⟨0,D⟩ (b6 (d8 yC x) x)) (b6 (d8 yC x) X2)=dz:=by
      have hv:=ca Fin.val hCz;apply fe;simp only[dz,a8,a7]at hv ⊢;omega
     have O3:a8 (a7 ⟨0,D⟩ (b6 (d8 yB (E5 x ⟨1,D⟩)) (E5 x ⟨1,D⟩))) (b6 (d8 yB (E5 x ⟨1,D⟩)) X3)=dz:=by
      have hv:=ca Fin.val hBz;apply fe;simp only[dz,a8,a7]at hv ⊢;omega
     have hp3:∀s1:X,b x2 s1 z2=true->U9 (d8 s1 x2) (a7 dz (b6 (d8 s1 x2) x2)) x2 (yA,⟨0,D⟩) (yB,⟨0,D⟩) (yC,⟨0,D⟩)=true:=by
      intro s1 U1;have Y3:=iL e U1;obtain⟨uy,a3,k1⟩:=lP (hu _ _) Y3
      let ux:=d8 s1 x2;let uz:=a7 z2 (b6 ux x2);have a0:rA c (a9 ux uy) (a8 uz (b6 ux uy))=true:=by
       rw[<- h5];exact p5 (show b uy _ _=true by rw[sL e];exact k1)
      have p1:a8 uz (b6 ux uy)≠z2:=fun h=>by
       have h3:a8 uz (b6 ux x2)=z2:=i3 _ _;exact a3 (f2 uz ux uy ux x2 (h.trans h3.symm)).2
      have O0:a8 uz (b6 ux uy)=z3:=q7 fun p0=>by
       have h0:=(t3 c _).mp (C2 _ p0 p1) (a9 ux uy);rw[h0]at a0;cases a0
      have Y8:a9 ux uy=yA \/ a9 ux uy=yB \/ a9 ux uy=yC:=q7 fun b3=>by
       have h0:=C1 (a9 ux uy) (fun h=>b3 (Or.inl h)) (fun h=>b3 (Or.inr (Or.inl h))) (fun h=>b3 (Or.inr (Or.inr h)));rw[O0]at a0;rw[h0]at a0;cases a0
      have b1:a8 (a7 dz (b6 ux x2)) (b6 ux uy)=⟨0,D⟩:=by
       have hv:=ca Fin.val O0;apply fe;simp only[dz,ux,uz,a8,a7]at hv ⊢;omega
      unfold U9;rw[List.any_eq_true]
      refine⟨uy,s8 uy,decide_eq_true ⟨a3,?_⟩⟩
      rcases Y8 with h|h|h
      ·left;exact Prod.ext h b1
      ·right;left;exact Prod.ext h b1
      ·right;right;exact Prod.ext h b1
     have hhA:=hp3 c4 q0;have hhB:=hp3 c3 p4;rcases hAy with h8|h7
     ·exact x7 x yA yB yC X4 X2 X3 c3 x2 hab hac W9 e1 d2 e0 (by rw[c2];exact c1) (by rw[c2,O2]) (by rw[c2,O3]) (by rw[h8];exact d1) (by rw[h8];exact hCy) (by rw[h8];exact hBy) (by rw[c2,h8];exact hhA) (by rw[c2];exact hhB)
     ·exact x7 x yA yB yC X4 X2 X3 c4 x2 hab hac W9 e1 d2 e0 (by rw[c2];exact c1) (by rw[c2,O2]) (by rw[c2,O3]) (by rw[h7];exact d1.symm) (by rw[h7];exact hCy.symm) (by rw[h7];exact hBy.symm) (by rw[c2,h7];exact hhB) (by rw[c2];exact hhA)
    obtain⟨x,X8⟩:=W1;have r3:=g5 _ _ (c5 y1 z3) hw1;have r2:=g5 _ _ (c5 y2 z3) Z9;have r1:=g5 _ _ (c5 y3 z3) Z8;rcases X8 with⟨m1,m2,m3⟩|⟨m1,m2,m3⟩|⟨m1,m2,m3⟩
    ·rw[m1]at r3;rw[m2]at r2;rw[m3]at r1
     exact c6 y1 y3 y2 x X1 s0 X0.symm (fun y a b d=>W7 y a d b) r3 r1 r2
    ·rw[m1]at r3;rw[m2]at r2;rw[m3]at r1
     exact c6 y1 y2 y3 x s0 X1 X0 W7 r3 r2 r1
    ·rw[m1]at r3;rw[m2]at r2;rw[m3]at r1
     exact c6 y2 y1 y3 x s0.symm X0 X1 (fun y a b d=>W7 y b a d) r2 r3 r1
   by_cases hA3:sR c zA=3
   ·exact c9 zA zB h6 hA3 (by omega) a2
   ·exact c9 zB zA h6.symm (by omega) (by omega) (fun z a b=>a2 z b a)
 have h3d:3<=nR d:=q7 fun hlt=>by
  have W9:=(N5 f hv (by omega)).1
  have hle:=z4 c;rw[<- U0]at W9
  omega
 exact⟨h4a,h6c,h3d⟩
end K
open K
namespace KeccakLinear5
set_option exponentiation.threshold 10000
set_option maxRecDepth 10000
def G7:Nat:=2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936575
def Q0 (a:Nat):Nat:=(fr 5).foldl (fun a0 k=>a0|||(((1<<<64)-(1<<<a))<<<(64*k.val))) 0
def Q1 (a:Nat):Nat:=(fr 5).foldl (fun a0 k=>a0|||(((1<<<a)-1)<<<(64*k.val))) 0
def n0 (m a:Nat):Nat:=((m<<<a)&&& Q0 a)|||((m>>>(64-a))&&& Q1 a)
def o4 (m dx:Nat):Nat:=((m<<<(64*dx))|||(m>>>(64*(5-dx))))&&& G7
def F5:List (Nat×Nat):=[(0,0),(0,62),(0,60),(0,59),(0,56),(0,52),(0,51),(0,50),(0,49),(0,47),(0,45),(0,44),(0,41),(0,37),(0,36),(0,35),(0,34),(0,32),(0,30),(0,29),(0,26),(0,22),(0,21),(0,20),(0,19),(0,17),(0,15),(0,14),(0,11),(0,7),(0,6),(0,5),(0,4),(0,2),(0,1),(4,61),(4,60),(4,59),(4,58),(4,56),(4,54),(4,53),(4,50),(4,46),(4,45),(4,44),(4,43),(4,41),(4,39),(4,38),(4,35),(4,31),(4,30),(4,29),(4,28),(4,26),(4,24),(4,23),(4,20),(4,16),(4,15),(4,14),(4,13),(4,11),(4,9),(4,8),(4,5),(3,63),(3,62),(3,59),(3,55),(3,54),(3,53),(3,52),(3,50),(3,48),(3,47),(3,44),(3,40),(3,39),(3,38),(3,37),(3,35),(3,33),(3,32),(3,29),(3,25),(3,24),(3,23),(3,22),(3,20),(3,18),(3,17),(3,14),(3,10),(3,9),(3,8),(3,7),(3,5),(3,3),(3,2),(3,1),(2,0),(2,63),(2,62),(2,61),(2,59),(2,57),(2,56),(2,53),(2,49),(2,48),(2,47),(2,46),(2,44),(2,42),(2,41),(2,38),(2,34),(2,33),(2,32),(2,31),(2,29),(2,27),(2,26),(2,23),(2,19),(2,18),(2,17),(2,16),(2,14),(2,12),(2,11),(2,8),(2,4),(2,3),(2,2),(1,62),(1,58),(1,57),(1,56),(1,55),(1,53),(1,51),(1,50),(1,47),(1,43),(1,42),(1,41),(1,40),(1,38),(1,36),(1,35),(1,32),(1,28),(1,27),(1,26),(1,25),(1,23),(1,21),(1,20),(1,17),(1,13),(1,12),(1,11),(1,10),(1,8),(1,6),(1,5),(1,2),(1,1)]
def g0 (m:Nat):Nat:=F5.foldl (fun a0 p=>a0^^^n0 (o4 m p.1) p.2) 0
def I5 (x:Nat):Nat:=[512240550806192553968327185607876738105518523615699435496855516159154345842374987276785070819575,1676743630419557760805490534947377758795107904240551787988389988997154813661474321952114681703200,1961937370528630352014813831151734284876865592267191021672227419336189884816835566320718089439150,598026827831001590105328525527334060625531677196830100643020705625153337003959311004071543920925,743589712782672240858655866112120017189428055516941332088250584933440011995634028939474040405350].getD x 0
def k9 (n:Nat):Nat:=(n^^^(n>>>320)^^^(n>>>640)^^^(n>>>960)^^^(n>>>1280))&&& G7
def j9 (t:Nat):Nat:=t|||(t<<<320)|||(t<<<640)|||(t<<<960)|||(t<<<1280)
def L7 (n:Nat):Nat:=
 let c:=g0 (k9 n);n^^^j9 (o4 c 4)^^^j9 (n0 (o4 c 1) 63)
def s6:List (Nat×Nat×Nat):=[(0,0,0),(1,1,10),(2,62,20),(3,28,5),(4,27,15),(5,36,16),(6,44,1),(7,6,11),(8,55,21),(9,20,6),(10,3,7),(11,10,17),(12,43,2),(13,25,12),(14,39,22),(15,41,23),(16,45,8),(17,15,18),(18,21,3),(19,8,13),(20,18,14),(21,2,24),(22,61,9),(23,56,19),(24,14,4)]
def D2 (m:Nat):Nat:=s6.foldl (fun a0 e=>
 let a:=18446744073709551615<<<(64*e.1)
 let t:=m&&& a
 let r:=((t<<<e.2.1)|||(t>>>(64-e.2.1)))&&& a;a0^^^(if e.1<=e.2.2 then r<<<(64*(e.2.2-e.1))else r>>>(64*(e.1-e.2.2)))) 0
def u8 (n:Nat):Nat:=D2 (L7 n)
def x8 (n c:Nat):Nat:=D2 (n^^^j9 (o4 c 4)^^^j9 (n0 (o4 c 1) 63))
def Q2:Nat:=(fr 5).foldl (fun a0 y=>a0|||(18446744073709551615<<<(320*y.val))) 0
def t6 (n:Nat):Nat:=(n|||(n>>>64)|||(n>>>128)|||(n>>>192)|||(n>>>256))&&& Q2
def T4 (m:Nat):Nat:=
 let a:=m-((m>>>1)&&& 85)
 let b:=(a&&& 51)+((a>>>2)&&& 51);(b+(b>>>4))&&& 15
def F0 (n:Nat):Nat:=T4 (n&&& 255)+T4 ((n>>>8)&&& 255)+T4 ((n>>>16)&&& 255)+T4 ((n>>>24)&&& 255)+T4 ((n>>>32)&&& 255)+T4 ((n>>>40)&&& 255)+T4 ((n>>>48)&&& 255)+T4 ((n>>>56)&&& 255)
def r8 (n:Nat):Nat:=
 let b:=t6 n;F0 (b&&& 18446744073709551615)+F0 ((b>>>320)&&& 18446744073709551615)+
 F0 ((b>>>640)&&& 18446744073709551615)+F0 ((b>>>960)&&& 18446744073709551615)+F0 ((b>>>1280)&&& 18446744073709551615)
def b8 (x y z:Nat):Nat:=(5*y+x)*64+z
def U5 (x y:Nat):Nat:=(2*x+3*y)%5
def K4 (x y:Nat):Nat:=[0,36,3,41,18,1,44,10,45,2,62,6,43,15,61,28,55,25,21,56,27,20,39,8,14].getD (5*x+y) 0
def u9 (x y z:Nat):Nat:=1<<<b8 x y z
def i0 (a y z:Nat) (c:Bool):Nat:=u9 a y z^^^(if c then u9 ((a+1)%5) y z else 0)
def q3 (a z:Nat) (c:Bool):Nat:=n0 (I5 a) z^^^(if c then n0 (I5 ((a+1)%5)) z else 0)
def z5 (x y:Nat) (c:Bool):Nat:=i0 y (U5 x y) (K4 x y) c
def D3 (x y:Nat) (c:Bool):Nat:=q3 y (K4 x y) c
def j4 (q:X→Bool) (y z:Nat):Nat:=(fr 5).foldl (fun a0 x=>if q x then a0^^^u9 x.val y z else a0) 0
def j5 (s:State):Nat:=aR.foldl (fun a0 p=>a0^^^j4 (fun x=>s x p.1 p.2) p.1.val p.2.val) 0
def k3 (t:Z) (s:State):State:=fun x y z=>s x y (a7 z t)
theorem v1 {α:Type} (l:List α) (f:α→Nat) (a0 i:Nat):(l.foldl (fun a1 x=>a1|||f x) a0).testBit i=(a0.testBit i||l.any (fun x=>(f x).testBit i)):=by
 induction l generalizing a0 with
 |nil=>simp
 |cons c a b=>
  simp only[List.foldl_cons,List.any_cons,b,Nat.testBit_or,Bool.or_assoc]
theorem G1 {α:Type} (l:List α) (f:α→Nat) (a0 i:Nat):(l.foldl (fun a1 x=>a1^^^f x) a0).testBit i=b5 l (fun x=>(f x).testBit i) (a0.testBit i):=by
 induction l generalizing a0 with
 |nil=>rfl
 |cons c a b=>
  simp only[List.foldl_cons,b,Nat.testBit_xor]
  rfl
theorem K5 {α:Type} (l:List α) (f g:α→Nat) (h:∀x∈l,f x=g x) (a0:Nat):l.foldl (fun a1 x=>a1^^^f x) a0=l.foldl (fun a1 x=>a1^^^g x) a0:=by
 induction l generalizing a0 with
 |nil=>rfl
 |cons d a b=>
  simp only[List.foldl_cons,h d (List.mem_cons_self ..)]
  exact b (fun x c=>h x (List.mem_cons_of_mem _ c)) _
theorem w6 {α:Type} (l:List α) (f:α→Nat) (a0:Nat):l.foldl (fun a1 x=>a1^^^f x) a0=a0^^^l.foldl (fun a1 x=>a1^^^f x) 0:=by
 induction l generalizing a0 with
 |nil=>simp only[List.foldl_nil,Nat.xor_zero]
 |cons c a b=>
  simp only[List.foldl_cons,Nat.zero_xor,b (a0^^^f c),b (f c)]
  rw[Nat.xor_assoc]
theorem O7 {α:Type} (l:List α) (f g:α→Nat):l.foldl (fun a0 x=>a0^^^(f x^^^g x)) 0=l.foldl (fun a0 x=>a0^^^f x) 0^^^l.foldl (fun a0 x=>a0^^^g x) 0:=by
 induction l with
 |nil=>simp only[List.foldl_nil,Nat.xor_self]
 |cons c a b=>
  simp only[List.foldl_cons,Nat.zero_xor,w6 a _ (f c^^^g c),w6 a _ (f c),w6 a _ (g c),b]
  apply Nat.eq_of_testBit_eq;intro i;simp only[Nat.testBit_xor]
  cases(f c).testBit i<;>cases(g c).testBit i<;>
   cases(List.foldl (fun a0 x=>a0^^^f x) 0 a).testBit i<;>
   cases(List.foldl (fun a0 x=>a0^^^g x) 0 a).testBit i<;>rfl
theorem O8 (j:Nat):(1:Nat).testBit j=decide (j=0):=by
 cases j with
 |zero=>rfl
 |succ j=>simp[Nat.testBit_succ]
theorem a6 (k i:Nat):(1<<<k).testBit i=decide (k=i):=by
 rw[Nat.testBit_shiftLeft,O8,Bool.eq_iff_iff]
 simp only[decide_eq_true_eq,Bool.and_eq_true]
 omega
theorem t1 (i:Nat):G7.testBit i=decide (i<320):=by
 have h:G7=2^320-1:=rfl;rw[h,Nat.testBit_two_pow_sub_one]
theorem A5 (d j:Nat) (a0:d≤64):((1<<<64)-(1<<<d)).testBit j=decide (d≤j∧j<64):=by
 have c:(1<<<64)=2^64:=by simp[Nat.shiftLeft_eq]
 have b:(1<<<d)=2^d:=by simp[Nat.shiftLeft_eq]
 have a:(2:Nat)^64-2^d=(2^(64-d)-1)<<<d:=by
  rw[Nat.shiftLeft_eq,Nat.sub_mul,Nat.one_mul,← Nat.pow_add,
   show 64-d+d=64 by omega]
 rw[c,b,a,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
 by_cases h:d≤j∧j<64<;>simp[h]<;>omega
theorem v7 (b j:Nat):((1<<<b)-1).testBit j=decide (j<b):=by
 have a:(1<<<b)=2^b:=by simp[Nat.shiftLeft_eq]
 rw[a,Nat.testBit_two_pow_sub_one]
theorem I6 (d i:Nat) (a0:d≤64):(Q0 d).testBit i=decide (i<320∧d≤i%64):=by
 unfold Q0;rw[v1]
 simp only[Nat.testBit_shiftLeft,A5 d _ a0,Nat.zero_testBit,Bool.false_or]
 rw[Bool.eq_iff_iff]
 simp only[List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq,Bool.and_eq_true]
 constructor
 ·rintro⟨k,c,b,a⟩;have a1:=k.isLt;omega
 ·rintro⟨c,b⟩;refine⟨⟨i / 64,by omega⟩,by dsimp only;omega,by dsimp only;omega,by dsimp only;omega⟩
theorem I7 (c i:Nat) (a1:c≤64):(Q1 c).testBit i=decide (i<320∧i%64<c):=by
 unfold Q1;rw[v1]
 simp only[Nat.testBit_shiftLeft,v7,Nat.zero_testBit,Bool.false_or]
 rw[Bool.eq_iff_iff]
 simp only[List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq,Bool.and_eq_true]
 constructor
 ·rintro⟨k,b,a⟩;have a0:=k.isLt;omega
 ·rintro⟨b,a⟩;refine⟨⟨i / 64,by omega⟩,by dsimp only;omega,by dsimp only;omega⟩
theorem f5 (m d i:Nat) (a0:d≤64):(n0 m d).testBit i=(decide (i<320)&&m.testBit (i-i%64+(i%64+64-d)%64)):=by
 unfold n0;rw[Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,I6 d i a0,I7 d i a0]
 by_cases b:i<320
 ·by_cases a:d≤i%64
  ·have c:i-d=i-i%64+(i%64+64-d)%64:=by omega
   simp[b,a,show i≥d by omega,c,show ¬i%64<d by omega]
  ·have c:64-d+i=i-i%64+(i%64+64-d)%64:=by omega
   simp[b,a,c,show i%64<d by omega]
 ·simp[b]
theorem i5 (m dx i:Nat) (a0:dx<5) (b:∀j,320≤j→m.testBit j=false):(o4 m dx).testBit i=(decide (i<320)&&m.testBit (64*((i / 64+5-dx)%5)+i%64)):=by
 unfold o4;rw[Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,t1]
 by_cases c:i<320
 ·by_cases a:dx≤i / 64
  ·have e:i-64*dx=64*((i / 64+5-dx)%5)+i%64:=by omega
   have d:=b (64*(5-dx)+i) (by omega)
   simp[c,show i≥64*dx by omega,e,d]
  ·have e:64*(5-dx)+i=64*((i / 64+5-dx)%5)+i%64:=by omega
   simp[c,show ¬i≥64*dx by omega,e]
 ·simp[c]
theorem z6 (n i:Nat) (h:n<2^i):n.testBit i=false:=by
 have a:n>>>i=0:=by
  rw[Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt h
 simp[Nat.testBit,a]
theorem o0 (k n:Nat) (h:∀i,k≤i→n.testBit i=false):n<2^k:=by
 refine q7 fun a1=>?_
 have a:n≠0:=by
  rintro rfl;simp at a1
 have a0:k≤n.log2:=by
  by_cases b:k≤n.log2
  ·exact b
  ·have:=(Nat.log2_lt (k:=k) a).mp (by omega)
   omega
 have f:2^n.log2≤n:=by
  by_cases b:2^n.log2≤n
  ·exact b
  ·have:=(Nat.log2_lt (k:=n.log2) a).mpr (by omega)
   omega
 have e:n<2^(n.log2+1):=(Nat.log2_lt (k:=n.log2+1) a).mp (by omega)
 have d:n / 2^n.log2=1:=by
  apply Nat.div_eq_of_lt_le
  ·omega
  ·rw[Nat.pow_succ]at e;omega
 have c:n.testBit n.log2=true:=by
  simp[Nat.testBit,Nat.shiftRight_eq_div_pow,d]
 rw[h n.log2 a0]at c
 cases c
theorem g8 {α:Type} (l:List α) (f:α→Nat) (i:Nat):(l.foldl (fun a0 x=>a0^^^f x) 0).testBit i=b5 l (fun x=>(f x).testBit i) false:=by
 rw[G1,Nat.zero_testBit]
theorem q8:∀p∈F5,p.1<5∧p.2<64:=by decide
theorem C5 (m i:Nat) (b:∀j,320≤j→m.testBit j=false):(g0 m).testBit i=if i<320 then b5 F5 (fun p=>m.testBit (64*((i / 64+5-p.1)%5)+(i%64+64-p.2)%64)) false else false:=by
 by_cases d:i<320
 ·simp only[d,ite_true]
  unfold g0;rw[g8]
  apply d0
  intro p a;have e:=q8 p a;rw[f5 _ _ _ (by omega:p.2≤64)]
  simp only[d,decide_true,Bool.true_and]
  have c:i-i%64+(i%64+64-p.2)%64<320:=by omega
  rw[i5 _ _ _ e.1 b]
  simp only[c,decide_true,Bool.true_and]
  have g:(i-i%64+(i%64+64-p.2)%64) / 64=i / 64:=by omega
  have f:(i-i%64+(i%64+64-p.2)%64)%64=(i%64+64-p.2)%64:=by omega
  rw[g,f]
 ·simp only[d,ite_false]
  unfold g0;rw[g8]
  have h:b5 F5 (fun p=>(n0 (o4 m p.1) p.2).testBit i) false=b5 F5 (fun _=>false) false:=by
   apply d0
   intro p a;have e:=q8 p a;rw[f5 _ _ _ (by omega:p.2≤64)]
   simp[d]
  rw[h,d7]
theorem j6 (m:Nat):∀j,320≤j→(g0 m).testBit j=false:=by
 intro j b;unfold g0;rw[g8]
 have h:b5 F5 (fun p=>(n0 (o4 m p.1) p.2).testBit j) false=b5 F5 (fun _=>false) false:=by
  apply d0
  intro p a;have c:=q8 p a;rw[f5 _ _ _ (by omega:p.2≤64)]
  simp[show ¬j<320 by omega]
 rw[h,d7]
theorem t7 (n i:Nat) (a:i<320):(k9 n).testBit i=((((n.testBit i^^n.testBit (320+i))^^n.testBit (640+i))^^n.testBit (960+i))^^n.testBit (1280+i)):=by
 unfold k9;simp only[Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,t1,a,decide_true,Bool.and_true]
theorem f9 (n:Nat):∀j,320≤j→(k9 n).testBit j=false:=by
 intro j a;unfold k9;simp[Nat.testBit_and,t1,show ¬j<320 by omega]
theorem i6 (t:Nat) (d:∀j,320≤j→t.testBit j=false) (x y z:Nat) (c:x<5) (b:y<5) (a:z<64):(j9 t).testBit (b8 x y z)=t.testBit (64*x+z):=by
 have a0:∀j,320≤j→t.testBit j=false:=d;rcases y with _|_|_|_|_|y
 ·have e:b8 x 0 z=64*x+z:=by unfold b8;omega
  rw[e]
  simp only[j9,Nat.testBit_or,Nat.testBit_shiftLeft]
  simp[show ¬320≤64*x+z by omega,show ¬640≤64*x+z by omega,
   show ¬960≤64*x+z by omega,show ¬1280≤64*x+z by omega]
 ·have e:b8 x 1 z=320+(64*x+z):=by unfold b8;omega
  rw[e]
  simp only[j9,Nat.testBit_or,Nat.testBit_shiftLeft]
  simp[a0 _ (by omega:320≤320+(64*x+z)),
   show ¬640≤320+(64*x+z) by omega,
   show ¬960≤320+(64*x+z) by omega,
   show ¬1280≤320+(64*x+z) by omega]
 ·have e:b8 x 2 z=640+(64*x+z):=by unfold b8;omega
  rw[e]
  simp only[j9,Nat.testBit_or,Nat.testBit_shiftLeft]
  simp[a0 _ (by omega:320≤640+(64*x+z)),a0 _ (by omega:320≤640+(64*x+z)-320),
   show ¬960≤640+(64*x+z) by omega,
   show ¬1280≤640+(64*x+z) by omega]
 ·have e:b8 x 3 z=960+(64*x+z):=by unfold b8;omega
  rw[e]
  simp only[j9,Nat.testBit_or,Nat.testBit_shiftLeft]
  simp[a0 _ (by omega:320≤960+(64*x+z)),a0 _ (by omega:320≤960+(64*x+z)-320),a0 _ (by omega:320≤960+(64*x+z)-640),
   show ¬1280≤960+(64*x+z) by omega]
 ·have e:b8 x 4 z=1280+(64*x+z):=by unfold b8;omega
  rw[e]
  simp only[j9,Nat.testBit_or,Nat.testBit_shiftLeft]
  simp[a0 _ (by omega:320≤1280+(64*x+z)),a0 _ (by omega:320≤1280+(64*x+z)-320),a0 _ (by omega:320≤1280+(64*x+z)-640),a0 _ (by omega:320≤1280+(64*x+z)-960)]
 ·omega
theorem B2 (t:Nat) (a:∀j,320≤j→t.testBit j=false):∀j,1600≤j→(j9 t).testBit j=false:=by
 intro j b;simp only[j9,Nat.testBit_or,Nat.testBit_shiftLeft]
 simp[a j (by omega),a (j-320) (by omega),a (j-640) (by omega),a (j-960) (by omega),a (j-1280) (by omega)]
theorem A2:∀e∈s6,e.1<25∧e.2.1<64∧e.2.2<25:=by decide
theorem I8:s6.Nodup:=by decide
theorem M5:∀x y:Fin 5,(5*x.val+(x.val+3*y.val)%5,K4 ((x.val+3*y.val)%5) x.val,5*y.val+x.val)∈s6:=by decide
theorem G2:∀x y:Fin 5,∀e∈s6,e.2.2=5*y.val+x.val→e=(5*x.val+(x.val+3*y.val)%5,K4 ((x.val+3*y.val)%5) x.val,5*y.val+x.val):=by decide
theorem R3:∀x y:Fin 5,K4 x.val y.val<64:=by decide
theorem v2 (L b6 a0 m x y z:Nat) (c1:b6<64) (_hx:x<5) (_hy:y<5) (b:z<64):(if L≤a0 then (((m&&& (18446744073709551615<<<(64*L)))<<<b6|||(m&&& (18446744073709551615<<<(64*L)))>>>(64-b6))&&&(18446744073709551615<<<(64*L)))<<<(64*(a0-L)) else (((m&&& (18446744073709551615<<<(64*L)))<<<b6|||(m&&& (18446744073709551615<<<(64*L)))>>>(64-b6))&&&(18446744073709551615<<<(64*L)))>>>(64*(L-a0))).testBit (b8 x y z)=if a0=5*y+x then m.testBit (64*L+(z+64-b6)%64)else false:=by
 have b3:∀j,(18446744073709551615<<<(64*L)).testBit j=
   decide (64*L≤j∧j<64*L+64):=by
  intro j;have e:(18446744073709551615:Nat)=2^64-1:=rfl;rw[Nat.testBit_shiftLeft,e,Nat.testBit_two_pow_sub_one,Bool.eq_iff_iff]
  simp only[decide_eq_true_eq,Bool.and_eq_true]
  omega
 have a1:∀a:Nat,a<64→((((m&&& (18446744073709551615<<<(64*L)))<<<b6|||(m&&& (18446744073709551615<<<(64*L)))>>>(64-b6))&&&(18446744073709551615<<<(64*L)))).testBit (64*L+a)=m.testBit (64*L+(a+64-b6)%64):=by
  intro a b2;by_cases c0:b6≤a
  ·have f:64*L+a-b6=64*L+(a+64-b6)%64:=by omega
   simp only[Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,b3,f]
   have a3:(a+64-b6)%64<64:=ml _ (by decide)
   simp[a3,b2,show b6≤64*L+a by omega,
    show ¬64-b6+(64*L+a)<64*L+64 by omega]
  ·have f:64-b6+(64*L+a)=64*L+(a+64-b6)%64:=by omega
   simp only[Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,b3,f]
   have a3:(a+64-b6)%64<64:=ml _ (by decide)
   by_cases d:L=0
   ·subst d
    simp[a3,b2,show ¬b6≤a by omega]
   ·simp[a3,b2,show ¬64*L≤64*L+a-b6 by omega]
 have a2:∀j:Nat,¬(64*L≤j∧j<64*L+64)→((((m&&& (18446744073709551615<<<(64*L)))<<<b6|||(m&&& (18446744073709551615<<<(64*L)))>>>(64-b6))&&&(18446744073709551615<<<(64*L)))).testBit j=false:=by
  intro j c;simp only[Nat.testBit_and,b3]
  simp[c]
 have a4:b8 x y z=64*(5*y+x)+z:=by unfold b8;omega
 by_cases b0:a0=5*y+x
 ·rw[ite_eq_left b0]
  by_cases b1:L≤a0
  ·rw[ite_eq_left b1,a4,Nat.testBit_shiftLeft]
   have f:64*(5*y+x)+z-64*(a0-L)=64*L+z:=by omega
   simp[show 64*(5*y+x)+z≥64*(a0-L) by omega,f,a1 z b]
  ·rw[ite_eq_right b1,a4,Nat.testBit_shiftRight]
   have f:64*(L-a0)+(64*(5*y+x)+z)=64*L+z:=by omega
   rw[f,a1 z b]
 ·rw[ite_eq_right b0]
  by_cases b1:L≤a0
  ·rw[ite_eq_left b1,a4,Nat.testBit_shiftLeft]
   by_cases b4:64*(5*y+x)+z≥64*(a0-L)
   ·simp only[b4,decide_true,Bool.true_and]
    apply a2
    omega
   ·simp[b4]
  ·rw[ite_eq_right b1,a4,Nat.testBit_shiftRight]
   apply a2
   omega
theorem I9 (m x y z:Nat) (c:x<5) (b:y<5) (a:z<64):(D2 m).testBit (b8 x y z)=m.testBit (b8 ((x+3*y)%5) x ((z+64-K4 ((x+3*y)%5) x)%64)):=by
 unfold D2;rw[g8]
 have a2:=M5 ⟨x,c⟩ ⟨y,b⟩;dsimp only at a2;rw[j7 s6 I8 _ a2]
 ·dsimp only;have a1:=R3 ⟨(x+3*y)%5,by omega⟩ ⟨x,c⟩
  dsimp only at a1;rw[v2 _ _ _ m x y z a1 c b a]
  rw[ite_eq_left rfl]
  congr 1
  unfold b8;omega
 ·intro e d a3;have f:=A2 e d;rcases e with⟨L,b6,a0⟩
  dsimp only at f a3;dsimp only;rw[v2 L b6 a0 m x y z f.2.1 c b a]
  rw[ite_eq_right (show ¬a0=5*y+x from fun h=>a3 (G2 ⟨x,c⟩ ⟨y,b⟩ (L,b6,a0) d h))]
theorem D4 (y z:Nat) (b:y<5) (a:z<64):Q2.testBit (b8 0 y z)=true:=by
 unfold Q2;rw[v1]
 simp only[Nat.zero_testBit,Bool.false_or]
 apply List.any_eq_true.mpr
 refine⟨⟨y,b⟩,s8 _,?_⟩
 have e:(18446744073709551615:Nat)=2^64-1:=rfl;have a0:b8 0 y z=320*y+z:=by unfold b8;omega
 rw[a0,Nat.testBit_shiftLeft,e,Nat.testBit_two_pow_sub_one]
 simp[a]
theorem G3 (n y z:Nat) (b:y<5) (a:z<64):(t6 n).testBit (b8 0 y z)=((((n.testBit (b8 0 y z)||n.testBit (b8 1 y z))||n.testBit (b8 2 y z))||n.testBit (b8 3 y z))||n.testBit (b8 4 y z)):=by
 unfold t6;simp only[Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,D4 y z b a,Bool.and_true,
  show 64+b8 0 y z=b8 1 y z from by unfold b8;omega,
  show 128+b8 0 y z=b8 2 y z from by unfold b8;omega,
  show 192+b8 0 y z=b8 3 y z from by unfold b8;omega,
  show 256+b8 0 y z=b8 4 y z from by unfold b8;omega]
theorem E1 {α:Type} (a:α) (l:List α) (f:α→Bool) (a0:Bool):b5 (a::l) f a0=b5 l f (a0^^f a):=rfl
theorem q9 {α:Type} (l:List α) (q:α→Bool) (f:α→Nat) (a0 i:Nat):(l.foldl (fun a1 x=>if q x then a1^^^f x else a1) a0).testBit i=b5 l (fun x=>if q x then (f x).testBit i else false) (a0.testBit i):=by
 induction l generalizing a0 with
 |nil=>rfl
 |cons d a b=>
  rw[E1]
  cases c:q d with
  |false=>
   simp only[List.foldl_cons,c,Bool.false_eq_true,ite_false,b,Bool.xor_false]
  |true=>
   simp only[List.foldl_cons,c,ite_true,b,Nat.testBit_xor]
theorem l6 {x c y b z a:Nat} (e:x<5) (a1:c<5) (_hy:y<5) (_hy':b<5) (d:z<64) (a0:a<64) (h:b8 x y z=b8 c b a):x=c∧y=b∧z=a:=by
 unfold b8 at h;omega
theorem q4 (q:X→Bool) (Y Z y z:Nat) (x:X) (g:Y<5) (c:y<5) (f:Z<64) (b:z<64):(j4 q Y Z).testBit (b8 x.val y z)=if Y=y∧Z=z then q x else false:=by
 unfold j4;rw[q9,Nat.zero_testBit]
 by_cases h:Y=y∧Z=z
 ·rw[ite_eq_left h]
  obtain⟨rfl,rfl⟩:=h;rw[j7 _ (B8 5) _ (s8 x)]
  ·cases d:q x with
   |false=>simp only[Bool.false_eq_true,ite_false]
   |true=>
    simp only[ite_true,u9,a6,decide_true]
  ·intro a _ a0;cases d:q a with
   |false=>simp only[Bool.false_eq_true,ite_false]
   |true=>
    simp only[ite_true,u9,a6,
     show ¬b8 a.val Y Z=b8 x.val Y Z from fun e=>a0 (Fin.ext (l6 a.isLt x.isLt c c b b e).1),decide_false]
 ·rw[ite_eq_right h]
  have i:b5 (fr 5) (fun a=>if q a then (u9 a.val Y Z).testBit (b8 x.val y z)else false) false=b5 (fr 5) (fun _=>false) false:=by
   apply d0
   intro a _;cases d:q a with
   |false=>simp only[Bool.false_eq_true,ite_false]
   |true=>
    simp only[ite_true,u9,a6,
     show ¬b8 a.val Y Z=b8 x.val y z from fun e=>h ⟨(l6 a.isLt x.isLt g c f b e).2.1,(l6 a.isLt x.isLt g c f b e).2.2⟩,decide_false]
  rw[i,d7]
theorem b9 (s:State) (x y:X) (z:Z):(j5 s).testBit (b8 x.val y.val z.val)=s x y z:=by
 unfold j5;rw[g8,j7 aR d9 _ (d5 y z)]
 ·show(j4 (fun a=>s a y z) y.val z.val).testBit (b8 x.val y.val z.val)=s x y z;rw[q4 _ _ _ _ _ x y.isLt y.isLt z.isLt z.isLt,ite_eq_left ⟨rfl,rfl⟩]
 ·intro p _ a0;show(j4 (fun a=>s a p.1 p.2) p.1.val p.2.val).testBit (b8 x.val y.val z.val)=false;rw[q4 _ _ _ _ _ x p.1.isLt y.isLt p.2.isLt z.isLt]
  rw[ite_eq_right (show ¬(p.1.val=y.val∧p.2.val=z.val) from fun h=>a0 (Prod.ext (fe h.1) (fe h.2)))]
theorem o7 (s:State) (x y z:Nat) (c:x<5) (b:y<5) (a:z<64):(j5 s).testBit (b8 x y z)=s (⟨x,c⟩:X) (⟨y,b⟩:X) (⟨z,a⟩:Z):=b9 s ⟨x,c⟩ ⟨y,b⟩ ⟨z,a⟩
theorem q6 (q:X→Bool) (Y Z i:Nat) (g:Y<5) (f:Z<64) (d:1600≤i):(j4 q Y Z).testBit i=false:=by
 unfold j4;rw[q9,Nat.zero_testBit]
 have h:b5 (fr 5) (fun a=>if q a then (u9 a.val Y Z).testBit i else false) false=b5 (fr 5) (fun _=>false) false:=by
  apply d0
  intro a _;cases c:q a with
  |false=>simp only[Bool.false_eq_true,ite_false]
  |true=>
   simp only[ite_true,u9,a6,
    show ¬b8 a.val Y Z=i from fun e=>by
     have b:=a.isLt;unfold b8 at e;omega,decide_false]
 rw[h,d7]
theorem t8 (s:State):∀j,1600≤j→(j5 s).testBit j=false:=by
 intro j a;unfold j5;rw[g8]
 have b:b5 aR (fun p=>(j4 (fun x=>s x p.1 p.2) p.1.val p.2.val).testBit j) false=b5 aR (fun _=>false) false:=by
  apply d0
  intro p _;exact q6 _ _ _ _ p.1.isLt p.2.isLt a
 rw[b,d7]
theorem G4 (n:Nat) (d:n<2^1600):j5 (fun x y z=>n.testBit (b8 x.val y.val z.val))=n:=by
 apply Nat.eq_of_testBit_eq
 intro i;by_cases f:i<1600
 ·have c:(i / 64)%5<5:=ml _ (by decide)
  have b:(i / 64) / 5<5:=by omega
  have a:i%64<64:=ml _ (by decide)
  have e:b8 ((i / 64)%5) ((i / 64) / 5) (i%64)=i:=by
   unfold b8;omega
  rw[← e]
  exact b9 _ ⟨(i / 64)%5,c⟩ ⟨(i / 64) / 5,b⟩ ⟨i%64,a⟩
 ·rw[t8 _ i (by omega),z6 n i (Nat.lt_of_lt_of_le d (Nat.pow_le_pow_right (by decide) (by omega)))]
theorem O9:∀m:Fin 256,T4 m.val=(fr 8).foldl (fun a0 i=>a0+d6 (m.val.testBit i.val)) 0:=by
 decide
theorem T9 (f:Fin 8→Nat):(fr 8).foldl (fun a0 i=>a0+f i) 0=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by
 simp[List.finRange]
theorem F1 {α β:Type} (l:List α) (f:α→List β) (g:β→Nat):(l.flatMap f).foldl (fun a0 x=>a0+g x) 0=l.foldl (fun a0 y=>a0+(f y).foldl (fun a0 x=>a0+g x) 0) 0:=by
 induction l with
 |nil=>rfl
 |cons c a b=>
  rw[List.flatMap_cons,List.foldl_append,i9 _ _ ((f c).foldl (fun a0 x=>a0+g x) 0),b,List.foldl_cons,Nat.zero_add,i9 _ _ ((f c).foldl (fun a0 x=>a0+g x) 0)]
theorem U3 (n:Nat):F0 n=l0 (fun z=>d6 (n.testBit z.val)):=by
 have b0:fr 64=(fr 8).flatMap (fun j=>(fr 8).map fun i=>⟨8*j.val+i.val,by have b:=j.isLt;have a:=i.isLt;omega⟩):=by
  decide
 have a2:∀j:Fin 8,((fr 8).map fun i=>(⟨8*j.val+i.val,by have b:=j.isLt;have a:=i.isLt;omega⟩:Fin 64)).foldl (fun a4 z=>a4+d6 (n.testBit z.val)) 0=T4 ((n>>>(8*j.val))&&& 255):=by
  intro j;rw[List.foldl_map]
  have a0:=O9 ⟨(n>>>(8*j.val))&&& 255,by
   have h:=Nat.and_le_right (n:=n>>>(8*j.val)) (m:=255);omega⟩
  dsimp only at a0;rw[a0]
  apply p6
  intro i _;congr 1
  have a3:(255:Nat)=2^8-1:=rfl;simp only[Nat.testBit_and,Nat.testBit_shiftRight,a3,Nat.testBit_two_pow_sub_one,i.isLt,decide_true,Bool.and_true]
 have a1:l0 (fun z=>d6 (n.testBit z.val))=(fr 64).foldl (fun a4 z=>a4+d6 (n.testBit z.val)) 0:=rfl;unfold F0;rw[a1,b0,F1,T9]
 simp only[a2]
 rfl
theorem J0 (s:State):r8 (j5 s)=nR s:=by
 have a0:∀(y:Nat) (a:y<5),F0 (((t6 (j5 s))>>>(320*y))&&& 18446744073709551615)=l0 (fun z=>d6 (rA s ⟨y,a⟩ z)):=by
  intro y a;rw[U3]
  apply l3
  intro z;congr 1
  have a1:(18446744073709551615:Nat)=2^64-1:=rfl;simp only[Nat.testBit_and,Nat.testBit_shiftRight,a1,Nat.testBit_two_pow_sub_one,z.isLt,decide_true,Bool.and_true,
   show 320*y+z.val=b8 0 y z.val from by unfold b8;omega,G3 _ _ _ a z.isLt,o7 s 0 y z.val (by decide) a z.isLt,o7 s 1 y z.val (by decide) a z.isLt,o7 s 2 y z.val (by decide) a z.isLt,o7 s 3 y z.val (by decide) a z.isLt,o7 s 4 y z.val (by decide) a z.isLt]
  rfl
 have f:=a0 0 (by decide)
 have e:=a0 1 (by decide)
 have d:=a0 2 (by decide)
 have c:=a0 3 (by decide)
 have b:=a0 4 (by decide)
 show F0 (((t6 (j5 s))>>>(320*0))&&& 18446744073709551615)+F0 (((t6 (j5 s))>>>(320*1))&&& 18446744073709551615)+F0 (((t6 (j5 s))>>>(320*2))&&& 18446744073709551615)+F0 (((t6 (j5 s))>>>(320*3))&&& 18446744073709551615)+F0 (((t6 (j5 s))>>>(320*4))&&& 18446744073709551615)=nR s;rw[f,e,d,c,b]
 change _=l0 (fun z=>sR s z);rw[show(fun z=>sR s z)=(fun z=>f6 (fun y=>d6 (rA s y z))) from rfl]
 simp only[l8,L5]
def E4 (m:Nat):Prop:=∀j,320≤j→m.testBit j=false
def F6 (c:Nat):Nat:=o4 c 4^^^n0 (o4 c 1) 63
theorem z7 {a b:Nat} (e:E4 a) (d:E4 b):E4 (a^^^b):=by
 intro j c;rw[Nat.testBit_xor,e j c,d j c];rfl
theorem r0 (m b:Nat) (a0:b≤64):E4 (n0 m b):=by
 intro j a;rw[f5 _ _ _ a0];simp[show ¬j<320 by omega]
theorem B3 {m dx:Nat} (a:E4 m) (a0:dx<5):E4 (o4 m dx):=by
 intro j b;rw[i5 _ _ _ a0 a];simp[show ¬j<320 by omega]
theorem G8 {c:Nat} (a:E4 c):E4 (F6 c):=z7 (B3 a (by decide)) (r0 _ _ (by decide))
theorem B4 (a b c:Nat) (a0:c≤64):n0 (a^^^b) c=n0 a c^^^n0 b c:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only[Nat.testBit_xor,f5 _ _ _ a0]
 cases decide (i<320)<;>simp
theorem J1 {a b dx:Nat} (d:E4 a) (c:E4 b) (a0:dx<5):o4 (a^^^b) dx=o4 a dx^^^o4 b dx:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only[Nat.testBit_xor,i5 _ _ _ a0 d,i5 _ _ _ a0 c,i5 _ _ _ a0 (z7 d c)]
 cases decide (i<320)<;>simp
theorem x9 {a b:Nat} (e:E4 a) (d:E4 b):g0 (a^^^b)=g0 a^^^g0 b:=by
 unfold g0;rw[← O7]
 apply K5
 intro p c;have a0:=q8 p c;rw[J1 e d a0.1,B4 _ _ _ (by omega)]
theorem J2 (a b:Nat):k9 (a^^^b)=k9 a^^^k9 b:=by
 apply Nat.eq_of_testBit_eq;intro i;by_cases c:i<320
 ·simp only[t7 _ _ c,Nat.testBit_xor]
  cases a.testBit i<;>cases b.testBit i<;>
   cases a.testBit (320+i)<;>cases b.testBit (320+i)<;>
   cases a.testBit (640+i)<;>cases b.testBit (640+i)<;>
   cases a.testBit (960+i)<;>cases b.testBit (960+i)<;>
   cases a.testBit (1280+i)<;>cases b.testBit (1280+i)<;>rfl
 ·rw[f9 _ i (by omega),Nat.testBit_xor,f9 _ i (by omega),f9 _ i (by omega)];rfl
theorem R4 {a b:Nat} (d:E4 a) (c:E4 b):F6 (a^^^b)=F6 a^^^F6 b:=by
 unfold F6;rw[J1 d c (by decide),J1 d c (by decide),B4 _ _ _ (by decide)]
 apply Nat.eq_of_testBit_eq;intro i;simp only[Nat.testBit_xor]
 cases(o4 a 4).testBit i<;>cases(o4 b 4).testBit i<;>
  cases(n0 (o4 a 1) 63).testBit i<;>
  cases(n0 (o4 b 1) 63).testBit i<;>rfl
theorem L8 {m dx c:Nat} (a:E4 m) (a1:dx<5) (a0:c≤64):o4 (n0 m c) dx=n0 (o4 m dx) c:=by
 apply Nat.eq_of_testBit_eq;intro i;by_cases b:i<320
 ·rw[i5 _ _ _ a1 (r0 m c a0),f5 _ _ _ a0,f5 _ _ _ a0,i5 _ _ _ a1 a]
  simp only[b,show 64*((i / 64+5-dx)%5)+i%64<320 by omega,
   show i-i%64+(i%64+64-c)%64<320 by omega,decide_true,Bool.true_and]
  congr 1;omega
 ·rw[B3 (r0 m c a0) a1 i (by omega),r0 _ _ a0 i (by omega)]
theorem L9 (m a1 a0:Nat) (c:a1<64) (b:a0<64):n0 (n0 m a1) a0=n0 m ((a1+a0)%64):=by
 apply Nat.eq_of_testBit_eq;intro i;rw[f5 _ _ _ (by omega:a0≤64),f5 _ _ _ (by omega:a1≤64),f5 _ _ _ (by omega:(a1+a0)%64≤64)]
 by_cases a:i<320
 ·simp only[a,show i-i%64+(i%64+64-a0)%64<320 by omega,decide_true,Bool.true_and]
  congr 1;omega
 ·simp[a]
theorem z8 {m e:Nat} (b:E4 m) (a0:e<64):g0 (n0 m e)=n0 (g0 m) e:=by
 apply Nat.eq_of_testBit_eq;intro i;by_cases c:i<320
 ·rw[C5 _ _ (r0 m e (by omega)),f5 _ _ _ (by omega),C5 _ _ b]
  simp only[c,show i-i%64+(i%64+64-e)%64<320 by omega,decide_true,Bool.true_and,ite_true]
  apply d0
  intro p a;have d:=q8 p a;rw[f5 _ _ _ (by omega:e≤64)]
  simp only[show 64*((i / 64+5-p.1)%5)+(i%64+64-p.2)%64<320 by omega,decide_true,Bool.true_and]
  congr 1;omega
 ·rw[j6 _ i (by omega),r0 _ _ (by omega) i (by omega)]
theorem P0 {c b:Nat} (a:E4 c) (a0:b<64):F6 (n0 c b)=n0 (F6 c) b:=by
 unfold F6;rw[L8 a (by decide) (by omega),L8 a (by decide) (by omega),L9 _ b 63 a0 (by decide),B4 _ _ _ (by omega),L9 _ 63 b (by decide) a0,show(63+b)%64=(b+63)%64 by omega]
theorem s4 {k:Nat} (a:k<320):E4 (1<<<k):=by
 intro j b;rw[a6];simp only[show ¬k=j by omega,decide_false]
theorem w2 {x z:Nat} (b:x<5) (a:z<64):n0 (1<<<(64*x)) z=1<<<(64*x+z):=by
 apply Nat.eq_of_testBit_eq;intro i;rw[f5 _ _ _ (by omega),a6,a6]
 by_cases c:i<320
 ·simp only[c,decide_true,Bool.true_and]
  by_cases h:64*x+z=i
  ·subst h
   rw[show(64*x+z)-(64*x+z)%64+((64*x+z)%64+64-z)%64=64*x by omega]
   simp only[decide_true]
  ·simp only[show ¬64*x=i-i%64+(i%64+64-z)%64 by omega,h,decide_false]
 ·simp only[c,decide_false,Bool.false_and,
   show ¬64*x+z=i by omega]
theorem F2 (dx:Nat):o4 0 dx=0:=by unfold o4;simp
theorem M0 (a:Nat):n0 0 a=0:=by unfold n0;simp
theorem J3:g0 0=0:=by
 have h:∀l:List (Nat×Nat),l.foldl (fun a0 p=>a0^^^n0 (o4 0 p.1) p.2) 0=0:=by
  intro l;induction l with
  |nil=>rfl
  |cons c a b=>
   show a.foldl (fun a0 p=>a0^^^n0 (o4 0 p.1) p.2) (0^^^n0 (o4 0 c.1) c.2)=0;rw[F2,M0]
   exact b
 exact h F5
theorem P1:F6 0=0:=by unfold F6;rw[F2,F2,M0];rfl
theorem M6 {α:Type} (l:List α) (q:α→Bool) (g h:α→Nat) (a0:Nat) (d:∀a∈l,g a=h a):l.foldl (fun a1 a=>if q a then a1^^^g a else a1) a0=l.foldl (fun a1 a=>if q a then a1^^^h a else a1) a0:=by
 induction l generalizing a0 with
 |nil=>rfl
 |cons e b c=>
  simp only[List.foldl_cons,d e (List.mem_cons_self ..)]
  exact c _ (fun a f=>d a (List.mem_cons_of_mem _ f))
theorem S9 (F:Nat→Nat) (A:F 0=0) (f:∀a b,E4 a→E4 b→F (a^^^b)=F a^^^F b) (n:∀m B,E4 m→B<64→F (n0 m B)=n0 (F m) B) (w:∀x,x<5→F (1<<<(64*x))=1<<<(64*x)) (m:Nat) (p:E4 m):F m=m:=by
 have b0:∀{α:Type} (l:List α) (q:α→Bool) (g:α→Nat) (a0:Nat),E4 a0→(∀a∈l,E4 (g a))→F (l.foldl (fun a1 a=>if q a then a1^^^g a else a1) a0)=l.foldl (fun a1 a=>if q a then a1^^^F (g a)else a1) (F a0):=by
  intro α l;induction l with
  |nil=>intro q g a0 _ _;rfl
  |cons v c d=>
   intro q g a0 a3 t;simp only[List.foldl_cons]
   cases o:q v with
   |false=>
    simp only[Bool.false_eq_true,ite_false]
    exact d q g a0 a3 (fun a y=>t a (List.mem_cons_of_mem _ y))
   |true=>
    simp only[ite_true]
    rw[d q g (a0^^^g v) (z7 a3 (t v (List.mem_cons_self ..))) (fun a y=>t a (List.mem_cons_of_mem _ y)),f a0 (g v) a3 (t v (List.mem_cons_self ..))]
 have a2:m=(fr 320).foldl (fun a1 k=>if m.testBit k.val then a1^^^(1<<<k.val)else a1) 0:=by
  apply Nat.eq_of_testBit_eq;intro i;rw[q9,Nat.zero_testBit]
  by_cases s:i<320
  ·rw[j7 _ (B8 320) _ (s8 ⟨i,s⟩)]
   ·show m.testBit i=(if m.testBit i then (1<<<i).testBit i else false);cases h:m.testBit i with
    |false=>simp only[Bool.false_eq_true,ite_false]
    |true=>simp only[ite_true,a6,decide_true]
   ·intro k _ b1;show(if m.testBit k.val then (1<<<k.val).testBit i else false)=false;cases h:m.testBit k.val with
    |false=>simp only[Bool.false_eq_true,ite_false]
    |true=>
     simp only[ite_true,a6,
      show ¬k.val=i from fun u=>b1 (Fin.ext u),decide_false]
  ·rw[p i (by omega)]
   have z:b5 (fr 320) (fun k=>if m.testBit k.val then (1<<<k.val).testBit i else false) false=b5 (fr 320) (fun _=>false) false:=by
    apply d0
    intro k _;cases h:m.testBit k.val with
    |false=>simp only[Bool.false_eq_true,ite_false]
    |true=>
     simp only[ite_true,a6,
      show ¬k.val=i by have r:=k.isLt;omega,decide_false]
   rw[z,d7]
 have a4:∀k,k<320→F (1<<<k)=1<<<k:=by
  intro k r;have e:(1<<<k)=n0 (1<<<(64*(k / 64))) (k%64):=by
   rw[w2 (by omega) (ml _ (by decide)),
    show 64*(k / 64)+k%64=k by omega]
  rw[e,n _ _ (s4 (by omega)) (ml _ (by decide)),w _ (by omega)]
 calc F m=F ((fr 320).foldl
       (fun a1 k=>if m.testBit k.val then a1^^^(1<<<k.val)else a1) 0):=
       ca F a2
   _=(fr 320).foldl
       (fun a1 k=>if m.testBit k.val then a1^^^F (1<<<k.val)else a1) (F 0):=
       b0 _ _ _ _ (fun j _=>Nat.zero_testBit j)
         (fun k r=>s4 (by have:=k.isLt;omega))
   _=(fr 320).foldl
       (fun a1 k=>if m.testBit k.val then a1^^^(1<<<k.val)else a1) 0:=by
       rw[A]
       exact M6 _ _ _ _ _
         (fun k r=>a4 k.val (by have:=k.isLt;omega))
   _=m:=a2.symm
theorem y6 (x:Nat) (a:x<5):I5 x=g0 (1<<<(64*x)):=by
 rcases x with _|_|_|_|_|x<;>first|decide+kernel|omega
theorem R9 {a z:Nat} (c:a<5) (b:z<64):g0 (1<<<(64*a+z))=n0 (I5 a) z:=by
 rw[← w2 c b,z8 (s4 (by omega)) b,y6 a c]
theorem P2 {x dx:Nat} (a:x<5) (a0:dx<5):o4 (1<<<(64*x)) dx=1<<<(64*((x+dx)%5)):=by
 apply Nat.eq_of_testBit_eq;intro i;rw[i5 _ _ _ a0 (s4 (by omega)),a6,a6]
 by_cases b:i<320
 ·simp only[b,decide_true,Bool.true_and]
  by_cases h:i=64*((x+dx)%5)
  ·subst h
   simp only[show 64*x=64*(((64*((x+dx)%5)) / 64+5-dx)%5)+(64*((x+dx)%5))%64 by omega,decide_true]
  ·simp only[show ¬64*x=64*((i / 64+5-dx)%5)+i%64 by omega,
    show ¬64*((x+dx)%5)=i by omega,decide_false]
 ·simp only[b,decide_false,Bool.false_and,
   show ¬64*((x+dx)%5)=i by omega]
theorem V4 (m:Nat) (d:E4 m):g0 (m^^^F6 m)=m:=by
 apply S9 (fun m=>g0 (m^^^F6 m)) _ _ _ _ m d
 ·rw[P1];exact J3
 ·intro a b g f;rw[R4 g f]
  have e:(a^^^b)^^^(F6 a^^^F6 b)=(a^^^F6 a)^^^(b^^^F6 b):=by
   apply Nat.eq_of_testBit_eq;intro i;simp only[Nat.testBit_xor]
   cases a.testBit i<;>cases b.testBit i<;>
    cases(F6 a).testBit i<;>cases(F6 b).testBit i<;>rfl
  rw[e,x9 (z7 g (G8 g)) (z7 f (G8 f))]
 ·intro m h d a0;rw[P0 d a0,← B4 _ _ _ (by omega),z8 (z7 d (G8 d)) a0]
 ·intro x c;unfold F6;rw[P2 c (by decide),P2 c (by decide),w2 (ml _ (by decide)) (by decide),x9 (s4 (by omega)) (z7 (s4 (by omega)) (s4 (by omega))),x9 (s4 (by omega)) (s4 (by omega)),← y6 x c,← y6 ((x+4)%5) (ml _ (by decide)),R9 (ml _ (by decide)) (by decide)]
  rcases x with _|_|_|_|_|x<;>first|decide+kernel|omega
theorem S0 {x y z:Nat} (c:x<5) (b:y<5) (a:z<64):k9 (u9 x y z)=1<<<(64*x+z):=by
 apply Nat.eq_of_testBit_eq;intro i;by_cases d:i<320
 ·rw[t7 _ _ d]
  by_cases h:i=64*x+z
  ·subst h
   rcases y with _|_|_|_|_|y
   ·simp only[u9,a6,show b8 x 0 z=64*x+z by unfold b8;omega]
    simp only[show ¬64*x+z=320+(64*x+z) by omega,show ¬64*x+z=640+(64*x+z) by omega,show ¬64*x+z=960+(64*x+z) by omega,show ¬64*x+z=1280+(64*x+z) by omega,decide_false,Bool.xor_false]
   ·simp only[u9,a6,show b8 x 1 z=320+(64*x+z) by unfold b8;omega]
    simp only[show ¬320+(64*x+z)=64*x+z by omega,show ¬320+(64*x+z)=640+(64*x+z) by omega,show ¬320+(64*x+z)=960+(64*x+z) by omega,show ¬320+(64*x+z)=1280+(64*x+z) by omega,decide_false,Bool.false_xor,Bool.xor_false]
   ·simp only[u9,a6,show b8 x 2 z=640+(64*x+z) by unfold b8;omega]
    simp only[show ¬640+(64*x+z)=64*x+z by omega,show ¬640+(64*x+z)=320+(64*x+z) by omega,show ¬640+(64*x+z)=960+(64*x+z) by omega,show ¬640+(64*x+z)=1280+(64*x+z) by omega,decide_false,Bool.false_xor,Bool.xor_false]
   ·simp only[u9,a6,show b8 x 3 z=960+(64*x+z) by unfold b8;omega]
    simp only[show ¬960+(64*x+z)=64*x+z by omega,show ¬960+(64*x+z)=320+(64*x+z) by omega,show ¬960+(64*x+z)=640+(64*x+z) by omega,show ¬960+(64*x+z)=1280+(64*x+z) by omega,decide_false,Bool.false_xor,Bool.xor_false]
   ·simp only[u9,a6,show b8 x 4 z=1280+(64*x+z) by unfold b8;omega]
    simp only[show ¬1280+(64*x+z)=64*x+z by omega,show ¬1280+(64*x+z)=320+(64*x+z) by omega,show ¬1280+(64*x+z)=640+(64*x+z) by omega,show ¬1280+(64*x+z)=960+(64*x+z) by omega,decide_false,Bool.false_xor,Bool.xor_false]
   ·omega
  ·simp only[u9,a6,
    show ¬b8 x y z=i by unfold b8 at*;omega,
    show ¬b8 x y z=320+i by unfold b8 at*;omega,
    show ¬b8 x y z=640+i by unfold b8 at*;omega,
    show ¬b8 x y z=960+i by unfold b8 at*;omega,
    show ¬b8 x y z=1280+i by unfold b8 at*;omega,
    show ¬64*x+z=i by omega,decide_false,Bool.false_xor]
 ·rw[f9 _ i (by omega),a6]
  simp[show ¬64*x+z=i by omega]
theorem f3 (a b:Nat):g0 (k9 (a^^^b))=g0 (k9 a)^^^g0 (k9 b):=by
 rw[J2,x9 (f9 a) (f9 b)]
theorem t2 {x y z:Nat} (c:x<5) (b:y<5) (a:z<64):g0 (k9 (u9 x y z))=n0 (I5 x) z:=by
 rw[S0 c b a,← w2 c a,z8 (s4 (by omega)) a,y6 x c]
theorem f4 {a y z:Nat} (c:Bool) (e:a<5) (d:y<5) (b:z<64):g0 (k9 (i0 a y z c))=q3 a z c:=by
 unfold i0 q3;cases c with
 |false=>
  simp only[Bool.false_eq_true,ite_false,Nat.xor_zero]
  exact t2 e d b
 |true=>
  simp only[ite_true]
  rw[f3,t2 e d b,t2 (ml _ (by decide)) d b]
theorem P3 {x y:Nat} (b:x<5) (a:y<5):K4 x y<64:=by
 have h:=R3 ⟨x,b⟩ ⟨y,a⟩;dsimp only at h;exact h
theorem k6 {x y:Nat} (c:Bool) (b:x<5) (a:y<5):g0 (k9 (z5 x y c))=D3 x y c:=f4 c a (ml _ (by decide)) (P3 b a)
theorem E2 (n:Nat):u8 n=x8 n (g0 (k9 n)):=rfl
theorem F7:∀a b:Fin 5,K4 a.val b.val=(b6 a b).val:=by decide
theorem m8 (s:State) (X:X) (z:Z):column s X z=(k9 (j5 s)).testBit (64*X.val+z.val):=by
 rw[t7 _ _ (by have d:=X.isLt;have c:=z.isLt;omega)]
 have e:(j5 s).testBit (64*X.val+z.val)=s X 0 z:=by
  have h:=b9 s X 0 z;rwa [show b8 X.val (0:Fin 5).val z.val=64*X.val+z.val by unfold b8;omega]at h
 have d:(j5 s).testBit (320+(64*X.val+z.val))=s X 1 z:=by
  have h:=b9 s X 1 z;rwa [show b8 X.val (1:Fin 5).val z.val=320+(64*X.val+z.val) by unfold b8;omega]at h
 have c:(j5 s).testBit (640+(64*X.val+z.val))=s X 2 z:=by
  have h:=b9 s X 2 z;rwa [show b8 X.val (2:Fin 5).val z.val=640+(64*X.val+z.val) by unfold b8;omega]at h
 have b:(j5 s).testBit (960+(64*X.val+z.val))=s X 3 z:=by
  have h:=b9 s X 3 z;rwa [show b8 X.val (3:Fin 5).val z.val=960+(64*X.val+z.val) by unfold b8;omega]at h
 have a:(j5 s).testBit (1280+(64*X.val+z.val))=s X 4 z:=by
  have h:=b9 s X 4 z;rwa [show b8 X.val (4:Fin 5).val z.val=1280+(64*X.val+z.val) by unfold b8;omega]at h
 rw[e,d,c,b,a]
 rfl
theorem E3 (n x y z:Nat) (c:x<5) (b:y<5) (a:z<64):(L7 n).testBit (b8 x y z)=(n.testBit (b8 x y z)^^(g0 (k9 n)).testBit (64*((x+1)%5)+z)^^(g0 (k9 n)).testBit (64*((x+4)%5)+(z+1)%64)):=by
 show(n^^^j9 (o4 (g0 (k9 n)) 4)^^^j9 (n0 (o4 (g0 (k9 n)) 1) 63)).testBit (b8 x y z)=_;simp only[Nat.testBit_xor,i6 _ (B3 (dx:=4) (j6 (k9 n)) (by decide)) x y z c b a,i6 _ (r0 _ 63 (by decide)) x y z c b a]
 rw[i5 _ _ _ (by decide) (j6 (k9 n)),f5 _ _ _ (by decide),i5 _ _ _ (by decide) (j6 (k9 n))]
 simp only[show 64*x+z<320 by omega,
  show(64*x+z)-(64*x+z)%64+((64*x+z)%64+64-63)%64<320 by omega,decide_true,Bool.true_and]
 rw[show 64*(((64*x+z) / 64+5-4)%5)+(64*x+z)%64=64*((x+1)%5)+z by omega,
  show 64*(((64*x+z-(64*x+z)%64+((64*x+z)%64+64-63)%64) / 64+5-1)%5)+((64*x+z-(64*x+z)%64+((64*x+z)%64+64-63)%64)%64)=64*((x+4)%5)+(z+1)%64 by omega]
theorem K6 (n:Nat) (a:∀j,1600≤j→n.testBit j=false):∀j,1600≤j→(L7 n).testBit j=false:=by
 intro j b;show(n^^^j9 (o4 (g0 (k9 n)) 4)^^^j9 (n0 (o4 (g0 (k9 n)) 1) 63)).testBit j=false;simp only[Nat.testBit_xor,a j b,B2 _ (B3 (dx:=4) (j6 (k9 n)) (by decide)) j b,B2 _ (r0 _ 63 (by decide)) j b]
 rfl
theorem J4 (m j:Nat) (b:1600≤j):(D2 m).testBit j=false:=by
 unfold D2;rw[g8]
 apply Eq.trans (d0 s6 _ (fun _=>false) ?_)
 ·exact d7 s6
 ·intro e c;have d:=A2 e c;rcases e with⟨L,b6,a1⟩
  dsimp only at d ⊢;have a4:∀k,(18446744073709551615<<<(64*L)).testBit k=
    decide (64*L≤k∧k<64*L+64):=by
   intro k;have b0:(18446744073709551615:Nat)=2^64-1:=rfl;rw[Nat.testBit_shiftLeft,b0,Nat.testBit_two_pow_sub_one]
   by_cases a:64*L≤k∧k<64*L+64<;>simp[a]<;>omega
  have a0:∀k,¬(64*L≤k∧k<64*L+64)→((((m&&& (18446744073709551615<<<(64*L)))<<<b6|||(m&&& (18446744073709551615<<<(64*L)))>>>(64-b6))&&&(18446744073709551615<<<(64*L)))).testBit k=false:=by
   intro k a;simp only[Nat.testBit_and,a4 k,a,decide_false,Bool.and_false]
  by_cases a2:L≤a1
  ·rw[ite_eq_left a2,Nat.testBit_shiftLeft]
   by_cases a3:j≥64*(a1-L)
   ·simp only[a3,decide_true,Bool.true_and]
    apply a0;omega
   ·simp only[a3,decide_false,Bool.false_and]
  ·rw[ite_eq_right a2,Nat.testBit_shiftRight]
   apply a0;omega
theorem P4 (u:State):j5 (pi (rho u))=D2 (j5 u):=by
 apply Nat.eq_of_testBit_eq;intro i;by_cases d:i<1600
 ·obtain⟨x,y,z,c,b,a,rfl⟩:∃x y z,x<5∧y<5∧z<64∧i=b8 x y z:=⟨(i / 64)%5,(i / 64) / 5,i%64,by omega,by omega,ml _ (by decide),by unfold b8;omega⟩
  rw[b9 _ ⟨x,c⟩ ⟨y,b⟩ ⟨z,a⟩,I9 _ x y z c b a,o7 _ ((x+3*y)%5) x ((z+64-K4 ((x+3*y)%5) x)%64) (by omega) c (by omega)]
  have a0:xy (x+3*y)=⟨(x+3*y)%5,by omega⟩:=fe rfl
  have a1:zcoord (z+64-rhoOffset (xy (x+3*y)) ⟨x,c⟩)=⟨(z+64-K4 ((x+3*y)%5) x)%64,by omega⟩:=by
   apply fe
   dsimp only[zcoord];rw[k5,a0]
   have h:=F7 ⟨(x+3*y)%5,by omega⟩ ⟨x,c⟩
   dsimp only at h;rw[← h]
  show pi (rho u) ⟨x,c⟩ ⟨y,b⟩ ⟨z,a⟩=_;unfold pi rho;dsimp only;rw[a1,a0]
 ·rw[t8 _ i (by omega),J4 _ i (by omega)]
theorem U7 (u:State) (X:X) (z:Z):column (dT u) X z=(column u X z^^column u (xy (X.val+1)) z^^column u (xy (X.val+4)) (zcoord (z.val+1))):=by
 show Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (u X 0 z) (Bool.xor (column u (xy (X.val+1)) z) (column u (xy (X.val+4)) (zcoord (z.val+1))))) (Bool.xor (u X 1 z) (Bool.xor (column u (xy (X.val+1)) z) (column u (xy (X.val+4)) (zcoord (z.val+1)))))) (Bool.xor (u X 2 z) (Bool.xor (column u (xy (X.val+1)) z) (column u (xy (X.val+4)) (zcoord (z.val+1)))))) (Bool.xor (u X 3 z) (Bool.xor (column u (xy (X.val+1)) z) (column u (xy (X.val+4)) (zcoord (z.val+1)))))) (Bool.xor (u X 4 z) (Bool.xor (column u (xy (X.val+1)) z) (column u (xy (X.val+4)) (zcoord (z.val+1)))))=Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (u X 0 z) (u X 1 z)) (u X 2 z)) (u X 3 z)) (u X 4 z)) (column u (xy (X.val+1)) z)) (column u (xy (X.val+4)) (zcoord (z.val+1)));cases u X 0 z<;>cases u X 1 z<;>cases u X 2 z<;>cases u X 3 z<;>
  cases u X 4 z<;>cases column u (xy (X.val+1)) z<;>
  cases column u (xy (X.val+4)) (zcoord (z.val+1))<;>rfl
theorem B5 {a b u:State} (e:m6 a b u):j5 b=u8 (j5 a):=by
 have k:k9 (j5 a)=k9 (j5 u)^^^F6 (k9 (j5 u)):=by
  apply Nat.eq_of_testBit_eq;intro i;by_cases f:i<320
  ·obtain⟨X,z,g,c,rfl⟩:∃X z,X<5∧z<64∧i=64*X+z:=⟨i / 64,i%64,by omega,ml _ (by decide),by omega⟩
   rw[← m8 a ⟨X,g⟩ ⟨z,c⟩,Nat.testBit_xor,← m8 u ⟨X,g⟩ ⟨z,c⟩]
   unfold F6;rw[Nat.testBit_xor,i5 _ _ _ (by decide) (f9 (j5 u)),f5 _ _ _ (by decide),i5 _ _ _ (by decide) (f9 (j5 u))]
   simp only[show 64*X+z<320 by omega,
    show(64*X+z)-(64*X+z)%64+((64*X+z)%64+64-63)%64<320 by omega,decide_true,Bool.true_and]
   rw[show 64*(((64*X+z) / 64+5-4)%5)+(64*X+z)%64=64*((X+1)%5)+z by omega,
    show 64*(((64*X+z-(64*X+z)%64+((64*X+z)%64+64-63)%64) / 64+5-1)%5)+((64*X+z-(64*X+z)%64+((64*X+z)%64+64-63)%64)%64)=64*((X+4)%5)+(z+1)%64 by omega,← m8 u ⟨(X+1)%5,by omega⟩ ⟨z,c⟩,← m8 u ⟨(X+4)%5,by omega⟩ ⟨(z+1)%64,by omega⟩,e.2,U7,Bool.xor_assoc]
   rfl
  ·rw[f9 _ i (by omega),Nat.testBit_xor,f9 _ i (by omega),G8 (f9 (j5 u)) i (by omega)]
   rfl
 have j:g0 (k9 (j5 a))=k9 (j5 u):=by
  rw[k];exact V4 _ (f9 (j5 u))
 have d:u=fun x y z=>(L7 (j5 a)).testBit (b8 x.val y.val z.val):=by
  funext x y z;have a0:a x y z=(u x y z^^(g0 (k9 (j5 a))).testBit (64*((x.val+1)%5)+z.val)^^(g0 (k9 (j5 a))).testBit (64*((x.val+4)%5)+(z.val+1)%64)):=by
   calc a x y z=dT u x y z:=by rw[e.2]
     _=_:=by
       unfold dT
       rw[m8,m8,← j]
       dsimp only[xy,zcoord]
       rw[Bool.xor_assoc]
  show u x y z=(L7 (j5 a)).testBit (b8 x.val y.val z.val);rw[E3 _ x.val y.val z.val x.isLt y.isLt z.isLt,b9 a x y z]
  have a1:∀A U m l:Bool,A=(U^^m^^l)→U=(A^^m^^l):=by
   intro A U m l h;cases A<;>cases U<;>cases m<;>cases l<;>revert h<;>decide
  exact a1 _ _ _ _ a0
 rw[e.1,d,P4,G4 _ (o0 1600 _ (K6 (j5 a) (t8 a)))]
 rfl
def K0 (c b a:Nat) (e d:Bool):Nat:=z5 c b e^^^z5 c a d
def V5 (c b a:Nat) (e d:Bool):Nat:=D3 c b e^^^D3 c a d
def M1 (c b a:Nat) (e d:Bool):Nat:=r8 (x8 (K0 c b a e d) (V5 c b a e d))
def V0 (c b a:Nat) (g f e d:Bool):Nat:=z5 c b g^^^z5 c a f^^^z5 ((c+1)%5) b e^^^z5 ((c+1)%5) a d
def V6 (c b a:Nat) (g f e d:Bool):Nat:=D3 c b g^^^D3 c a f^^^D3 ((c+1)%5) b e^^^D3 ((c+1)%5) a d
def T0 (c b a:Nat) (g f e d:Bool):Nat:=r8 (x8 (V0 c b a g f e d) (V6 c b a g f e d))
def V3 (i h g f e d c b a:Bool):Nat:=i0 4 0 6 i^^^i0 1 0 35 h^^^i0 1 1 12 g^^^i0 3 1 36 f^^^i0 0 2 56 e^^^i0 2 3 1 d^^^i0 0 3 19 c^^^i0 2 4 31 b^^^i0 3 4 33 a
def V7 (i h g f e d c b a:Bool):Nat:=q3 4 6 i^^^q3 1 35 h^^^q3 1 12 g^^^q3 3 36 f^^^q3 0 56 e^^^q3 2 1 d^^^q3 0 19 c^^^q3 2 31 b^^^q3 3 33 a
def T1 (i h g f e d c b a:Bool):Nat:=r8 (x8 (V3 i h g f e d c b a) (V7 i h g f e d c b a))
def V8:Bool:=(fr 5).all fun c=>(fr 5).all fun b=>(fr 5).all fun a=>[false,true].all fun e=>[false,true].all fun d=>
   decide (M1 c.val b.val a.val e d≠11∧(M1 c.val b.val a.val e d=9→(c.val=3∧b.val=1∧a.val=4∧e=false∧d=true)∨(c.val=3∧b.val=4∧a.val=1∧e=true∧d=false)))
def V9:Bool:=(fr 5).all fun c=>(fr 5).all fun b=>(fr 5).all fun a=>[false,true].all fun g=>[false,true].all fun f=>[false,true].all fun e=>[false,true].all fun d=>
    decide (T0 c.val b.val a.val g f e d≠7)
def W0:Bool:=[false,true].all fun i=>[false,true].all fun h=>[false,true].all fun g=>[false,true].all fun f=>[false,true].all fun e=>[false,true].all fun d=>[false,true].all fun c=>[false,true].all fun b=>[false,true].all fun a=>decide (T1 i h g f e d c b a≠4)
theorem S1:V8=true:=by decide+kernel
theorem S2:V9=true:=by decide+kernel
theorem S3:W0=true:=by decide+kernel
theorem S4 {p:Fin 5→Bool} (h:(fr 5).all p=true) (x:Fin 5):p x=true:=by
 rw[List.all_eq_true]at h
 exact h x (s8 x)
theorem D5 {p:Bool→Bool} (h:[false,true].all p=true) (c:Bool):p c=true:=by
 simp only[List.all_cons,List.all_nil,Bool.and_eq_true,Bool.and_true]at h
 cases c
 ·exact h.1
 ·exact h.2
theorem J5 {c b a:Nat} (f e:Bool) (d:c<5) (a1:b<5) (a0:a<5):M1 c b a f e≠11∧(M1 c b a f e=9→(c=3∧b=1∧a=4∧f=false∧e=true)∨(c=3∧b=4∧a=1∧f=true∧e=false)):=by
 have h:=D5 (D5 (S4 (S4 (S4 S1 ⟨c,d⟩) ⟨b,a1⟩) ⟨a,a0⟩) f) e;exact of_decide_eq_true h
theorem Q3 {c b a:Nat} (i g f e:Bool) (d:c<5) (a1:b<5) (a0:a<5):T0 c b a i g f e≠7:=by
 have h:=D5 (D5 (D5 (D5 (S4 (S4 (S4 S2 ⟨c,d⟩) ⟨b,a1⟩) ⟨a,a0⟩) i) g) f) e;exact of_decide_eq_true h
theorem Q4 (j i g f e d c b a:Bool):T1 j i g f e d c b a≠4:=by
 have h:=D5 (D5 (D5 (D5 (D5 (D5 (D5 (D5 (D5 S3 j) i) g) f) e) d) c) b) a;exact of_decide_eq_true h
theorem C6 {c b a:Nat} (f e:Bool) (d:c<5) (a1:b<5) (a0:a<5):g0 (k9 (K0 c b a f e))=V5 c b a f e:=by
 unfold K0 V5;rw[f3,k6 f d a1,k6 e d a0]
theorem K7 {c b a:Nat} (h g f e:Bool) (d:c<5) (a1:b<5) (a0:a<5):g0 (k9 (V0 c b a h g f e))=V6 c b a h g f e:=by
 unfold V0 V6;rw[f3,f3,f3,k6 h d a1,k6 g d a0,k6 f (ml _ (by decide)) a1,k6 e (ml _ (by decide)) a0]
theorem K8 (i h g f e d c b a:Bool):g0 (k9 (V3 i h g f e d c b a))=V7 i h g f e d c b a:=by
 unfold V3 V7;rw[f3,f3,f3,f3,f3,f3,f3,f3,f4 i (by decide) (by decide) (by decide),f4 h (by decide) (by decide) (by decide),f4 g (by decide) (by decide) (by decide),f4 f (by decide) (by decide) (by decide),f4 e (by decide) (by decide) (by decide),f4 d (by decide) (by decide) (by decide),f4 c (by decide) (by decide) (by decide),f4 b (by decide) (by decide) (by decide),f4 a (by decide) (by decide) (by decide)]
theorem A3 {α:Type} [BEq α] [LawfulBEq α] {a b:α} {l:List α} (h:b∈l) (a3:b≠a):b∈l.erase a:=by
 induction l with
 |nil=>cases h
 |cons e c d=>
  by_cases a2:e=a
  ·subst a2
   rw[List.erase_cons_head]
   cases h with
   |head=>exact absurd rfl a3
   |tail _ a0=>exact a0
  ·have a1:¬(e==a)=true:=by simp[a2]
   rw[List.erase_cons_tail a1]
   cases h with
   |head=>exact List.mem_cons_self ..
   |tail _ a0=>exact List.mem_cons_of_mem _ (d a0)
theorem T2 {α:Type} [BEq α] [LawfulBEq α] (l:List α) (g:α→Nat)
  {a:α} (a2:l.Nodup) (e:a∈l):l.foldl (fun a1 x=>a1+g x) 0=g a+(l.erase a).foldl (fun a1 x=>a1+g x) 0:=by
 induction l with
 |nil=>cases e
 |cons d b c=>
  rw[List.nodup_cons]at a2
  by_cases h:a=d
  ·subst h
   rw[List.erase_cons_head]
   simp only[List.foldl_cons,Nat.zero_add,i9 b g (g a)]
  ·have a0:¬(d==a)=true:=by simp[Ne.symm h]
   rw[List.erase_cons_tail a0]
   have a4:a∈b:=by
    cases e with
    |head=>exact absurd rfl h
    |tail _ a3=>exact a3
   have b0:=c a2.2 a4;simp only[List.foldl_cons,Nat.zero_add,i9 b g (g d),i9 (b.erase a) g (g d)]
   omega
theorem J6 {α:Type} [BEq α] [LawfulBEq α] (l L:List α) (g:α→Nat) (a3:l.Nodup) (f:L.Nodup) (a2:∀x∈L,x∈l) (a0:∀x∈l,x∉L→g x=0):l.foldl (fun a4 x=>a4+g x) 0=L.foldl (fun a4 x=>a4+g x) 0:=by
 induction L generalizing l with
 |nil=>
  have b2:=u2 l g (fun _=>0) (fun x c=>Nat.le_of_eq (a0 x c (by simp)))
  rw[f1]at b2
  simp only[List.foldl_nil]
  omega
 |cons a L b=>
  rw[List.nodup_cons]at f
  have e:a∈l:=a2 a (List.mem_cons_self ..);rw[T2 l g a3 e,b (l.erase a) (List.Nodup.erase a a3) f.2 (fun x c=>A3 (a2 x (List.mem_cons_of_mem _ c)) (fun d=>f.1 (d▸c))) (fun x c b0=>a0 x (List.mem_of_mem_erase c) (fun a1=>by
      cases a1 with
      |head=>exact absurd c (List.Nodup.not_mem_erase a3)
      |tail _ b1=>exact b0 b1))]
  simp only[List.foldl_cons,Nat.zero_add,i9 L g (g a)]
theorem K9 {α:Type} [BEq α] [LawfulBEq α] (l:List α) (f:α→Bool) {a:α} (a1:l.Nodup) (e:a∈l):b5 l f false=Bool.xor (f a) (b5 (l.erase a) f false):=by
 induction l with
 |nil=>cases e
 |cons d b c=>
  rw[List.nodup_cons]at a1
  by_cases h:a=d
  ·subst h
   rw[List.erase_cons_head]
   show b5 b f (Bool.xor false (f a))=Bool.xor (f a) (b5 b f false);rw[g4]
   cases f a<;>cases b5 b f false<;>rfl
  ·have a0:¬(d==a)=true:=by simp[Ne.symm h]
   rw[List.erase_cons_tail a0]
   have a4:a∈b:=by
    cases e with
    |head=>exact absurd rfl h
    |tail _ a2=>exact a2
   have a3:=c a1.2 a4;show b5 b f (Bool.xor false (f d))=Bool.xor (f a) (b5 (b.erase a) f (Bool.xor false (f d)));rw[g4 b f (Bool.xor false (f d)),g4 (b.erase a) f (Bool.xor false (f d)),a3]
   cases f d<;>cases f a<;>cases b5 (b.erase a) f false<;>rfl
theorem G5 {α:Type} [BEq α] [LawfulBEq α] (l L:List α) (f:α→Bool) (a3:l.Nodup) (g:L.Nodup) (a2:∀x∈L,x∈l) (a0:∀x∈l,x∉L→f x=false):b5 l f false=b5 L f false:=by
 induction L generalizing l with
 |nil=>
  rw[d0 l f (fun _=>false) (fun x c=>a0 x c (by simp)),d7]
  rfl
 |cons a L b=>
  rw[List.nodup_cons]at g
  have e:a∈l:=a2 a (List.mem_cons_self ..);rw[K9 l f a3 e,b (l.erase a) (List.Nodup.erase a a3) g.2 (fun x c=>A3 (a2 x (List.mem_cons_of_mem _ c)) (fun d=>g.1 (d▸c))) (fun x c a4=>a0 x (List.mem_of_mem_erase c) (fun a1=>by
      cases a1 with
      |head=>exact absurd c (List.Nodup.not_mem_erase a3)
      |tail _ b0=>exact a4 b0))]
  show Bool.xor (f a) (b5 L f false)=b5 (a::L) f false;rw[E1,g4 L f (Bool.xor false (f a))]
  cases f a<;>cases b5 L f false<;>rfl
theorem G6 {a Y Z x y z:Nat} (c:Bool) (g:a<5) (j:Y<5) (i:Z<64) (e:x<5) (d:y<5) (b:z<64):(i0 a Y Z c).testBit (b8 x y z)=if Y=y∧Z=z then
    decide (x=a∨(c=true∧x=(a+1)%5))else false:=by
 unfold i0;by_cases h:Y=y∧Z=z
 ·rw[ite_eq_left h]
  cases c with
  |false=>
   simp only[Bool.false_eq_true,ite_false,Nat.xor_zero,u9,a6]
   by_cases a0:x=a
   ·have a2:a=x:=a0.symm;subst a2
    simp only[show b8 a Y Z=b8 a y z by rw[h.1,h.2],decide_true,true_or]
   ·simp only[show ¬b8 a Y Z=b8 x y z from fun f=>a0 (l6 g e j d i b f).1.symm,decide_false]
    simp[a0]
  |true=>
   simp only[ite_true,Nat.testBit_xor,u9,a6]
   by_cases a0:x=a
   ·have a2:a=x:=a0.symm;subst a2
    simp only[show b8 a Y Z=b8 a y z by rw[h.1,h.2],decide_true,
     show ¬b8 ((a+1)%5) Y Z=b8 a y z from fun f=>by
      have k:=(l6 (ml _ (by decide)) g j d i b f).1
      omega,decide_false,Bool.xor_false,true_or]
   ·by_cases a1:x=(a+1)%5
    ·subst a1
     simp only[show ¬b8 a Y Z=b8 ((a+1)%5) y z from fun f=>by
       have k:=(l6 g (Nat.mod_lt _ (by decide)) j d i b f).1
       omega,decide_false,
      show b8 ((a+1)%5) Y Z=b8 ((a+1)%5) y z by rw[h.1,h.2],Bool.false_xor,or_true,and_true]
    ·simp only[show ¬b8 a Y Z=b8 x y z from fun f=>a0 (l6 g e j d i b f).1.symm,decide_false,
      show ¬b8 ((a+1)%5) Y Z=b8 x y z from fun f=>a1 (l6 (Nat.mod_lt _ (by decide)) e j d i b f).1.symm]
     simp[a0,a1]
 ·rw[ite_eq_right h]
  cases c with
  |false=>
   simp only[Bool.false_eq_true,ite_false,Nat.xor_zero,u9,a6,
    show ¬b8 a Y Z=b8 x y z from fun f=>h ⟨(l6 g e j d i b f).2.1,(l6 g e j d i b f).2.2⟩,decide_false]
  |true=>
   simp only[ite_true,Nat.testBit_xor,u9,a6,
    show ¬b8 a Y Z=b8 x y z from fun f=>h ⟨(l6 g e j d i b f).2.1,(l6 g e j d i b f).2.2⟩,decide_false,
    show ¬b8 ((a+1)%5) Y Z=b8 x y z from fun f=>h ⟨(l6 (Nat.mod_lt _ (by decide)) e j d i b f).2.1,(l6 (Nat.mod_lt _ (by decide)) e j d i b f).2.2⟩,Bool.false_xor]
theorem d3 {q:X→Bool} {a Y Z:Nat} (c:Bool) (h:a<5) (k:Y<5) (j:Z<64) (f:∀x:X,q x=decide (x.val=a∨(c=true∧x.val=(a+1)%5))):j4 q Y Z=i0 a Y Z c:=by
 apply Nat.eq_of_testBit_eq;intro i;by_cases g:i<1600
 ·obtain⟨x,y,z,e,d,b,rfl⟩:∃x y z,x<5∧y<5∧z<64∧i=b8 x y z:=⟨(i / 64)%5,(i / 64) / 5,i%64,by omega,by omega,ml _ (by decide),by unfold b8;omega⟩
  rw[q4 q Y Z y z ⟨x,e⟩ k d j b,f ⟨x,e⟩,G6 c h k j e d b]
 ·rw[q6 q Y Z i k j (by omega)]
  unfold i0;cases c with
  |false=>
   simp only[Bool.false_eq_true,ite_false,Nat.xor_zero,u9,a6,
    show ¬b8 a Y Z=i by unfold b8;omega,decide_false]
  |true=>
   simp only[ite_true,Nat.testBit_xor,u9,a6,
    show ¬b8 a Y Z=i by unfold b8;omega,decide_false,
    show ¬b8 ((a+1)%5) Y Z=i by unfold b8;omega,Bool.false_xor]
theorem A4 (s:State) (L:List (X×Z)) (f:L.Nodup) (a0:∀p∈aR,p∉L→rA s p.1 p.2=false):j5 s=L.foldl (fun a2 p=>a2^^^j4 (fun x=>s x p.1 p.2) p.1.val p.2.val) 0:=by
 apply Nat.eq_of_testBit_eq;intro i;unfold j5;rw[g8,g8]
 apply G5 aR L _ d9 f (fun p _=>d5 p.1 p.2)
 intro p d a1;by_cases e:i<1600
 ·obtain⟨x,y,z,c,b,a,rfl⟩:∃x y z,x<5∧y<5∧z<64∧i=b8 x y z:=⟨(i / 64)%5,(i / 64) / 5,i%64,by omega,by omega,ml _ (by decide),by unfold b8;omega⟩
  rw[q4 _ _ _ _ _ ⟨x,c⟩ p.1.isLt b p.2.isLt a]
  by_cases h:p.1.val=y∧p.2.val=z
  ·rw[ite_eq_left h]
   exact P8 (a0 p d a1) ⟨x,c⟩
  ·rw[ite_eq_right h]
 ·exact q6 _ _ _ _ p.1.isLt p.2.isLt (by omega)
theorem B6 (s:State) (L:List (X×Z)) (b:L.Nodup) (a0:∀p∈aR,p∉L→rA s p.1 p.2=false):s7 s=L.foldl (fun a2 p=>a2+m9 (fun x=>s x p.1 p.2)) 0:=by
 unfold s7;rw[← R1]
 apply J6 aR L _ d9 b (fun p _=>d5 p.1 p.2)
 intro p a a1;unfold m9;show(if rA s p.1 p.2=false then 0 else _)=0;rw[a0 p a a1]
 simp
theorem L0 (s:State) (L:List (X×Z)) (b:L.Nodup) (a0:∀p∈aR,p∉L→rA s p.1 p.2=false):nR s=L.foldl (fun a2 p=>a2+d6 (rA s p.1 p.2)) 0:=by
 rw[g7]
 apply J6 aR L _ d9 b (fun p _=>d5 p.1 p.2)
 intro p a a1;rw[a0 p a a1]
 rfl
theorem i4 (a:X) (q:X→Bool) (a1:rW (fun x=>decide (x=a)) q≠0) (b:m9 q=1):∃c:Bool,∀x:X,q x=decide (x.val=a.val∨(c=true∧x.val=(a.val+1)%5)):=by
 have d:∀(a:Fin 5) (m:Fin 32),rW (fun x=>decide (x=a)) (p7 m)≠0→m9 (p7 m)=1→∃c:Bool,∀x:X,p7 m x=decide (x.val=a.val∨(c=true∧x.val=(a.val+1)%5)):=by
  decide
 have g:rW (fun x=>decide (x=a)) (p7 (u6 q))≠0:=by
  rwa [f7]
 have f:m9 (p7 (u6 q))=1:=by
  rwa [f7]
 obtain⟨c,a0⟩:=d a (u6 q) g f;refine⟨c,fun x=>?_⟩
 have e:=a0 x;rwa [f7]at e
theorem L1 (p:X→Bool) (c:m9 p=1) (b:rN p=true):∃a:X,(∀x:X,p x=decide (x.val=a.val))∨(∀x:X,p x=decide (x.val=a.val∨x.val=(a.val+1)%5)):=by
 have d:∀m:Fin 32,m9 (p7 m)=1→rN (p7 m)=true→∃a:X,(∀x:X,p7 m x=decide (x.val=a.val))∨(∀x:X,p7 m x=
     decide (x.val=a.val∨x.val=(a.val+1)%5)):=by
  decide
 have g:m9 (p7 (u6 p))=1:=by rwa [f7]
 have f:rN (p7 (u6 p))=true:=by rwa [f7]
 obtain⟨a,a0⟩:=d (u6 p) g f;refine⟨a,?_⟩
 cases a0 with
 |inl h=>exact Or.inl (fun x=>by have e:=h x;rwa [f7]at e)
 |inr h=>exact Or.inr (fun x=>by have e:=h x;rwa [f7]at e)
theorem J7 {α:Type} (g:α→Nat) {b a:List α} (h:b.Perm a):b.foldl (fun a0 x=>a0+g x) 0=a.foldl (fun a0 x=>a0+g x) 0:=by
 induction h with
 |nil=>rfl
 |cons x h c=>
  simp only[List.foldl_cons,Nat.zero_add,i9 _ g (g x),c]
 |swap x y l=>
  simp only[List.foldl_cons,Nat.zero_add,i9 l g (g y+g x),i9 l g (g x+g y)]
  omega
 |trans e d a2 a1=>rw[a2,a1]
theorem F8 (f:Z→Nat) (t:Z):l0 (fun z=>f (a7 z t))=l0 f:=by
 have a4:Function.Injective (fun z:Z=>a7 z t):=by
  intro c b h;apply fe
  have i:=ca Fin.val h;simp only[a7]at i
  have n:=c.isLt;have m:=b.isLt;have j:=t.isLt;omega
 have a1:((fr 64).map (fun z=>a7 z t)).Perm (fr 64):=by
  apply(List.perm_ext_iff_of_nodup _ (B8 64)).mpr
  ·intro a;constructor
   ·intro _;exact s8 a
   ·intro _;apply List.mem_map.mpr
    exact⟨a8 a t,s8 _,u0 a t⟩
  ·have a0:∀(l:List Z),l.Nodup→(l.map (fun z=>a7 z t)).Nodup:=by
    intro l;induction l with
    |nil=>intro _;exact List.nodup_nil
    |cons k d e=>
     intro a2;rw[List.nodup_cons]at a2
     simp only[List.map_cons,List.nodup_cons]
     refine⟨?_,e a2.2⟩
     intro a3;obtain⟨y,g,b0⟩:=List.mem_map.mp a3;exact a2.1 (a4 b0▸g)
   exact a0 _ (B8 64)
 unfold l0;rw[← List.foldl_map]
 exact J7 f a1
theorem v3 (t:Z) (s:State):nR (k3 t s)=nR s:=by
 unfold nR sR;exact F8 (fun z=>f6 (fun y=>d6 (rA s y z))) t
theorem F3 (t:Z) (s:State):s7 (k3 t s)=s7 s:=by
 unfold s7;exact F8 (fun z=>f6 (fun y=>m9 (fun x=>s x y z))) t
theorem Q5 (t:Z) (u:State):l4 (k3 t u)↔l4 u:=by
 constructor
 ·intro h x z;have a:column u x (a7 (a8 z t) t)=false:=h x (a8 z t);rwa [u0]at a
 ·intro h x z;exact h x (a7 z t)
theorem r9 {a b u:State} (e:m6 a b u) (t:Z):m6 (k3 t a) (k3 t b) (k3 t u):=by
 constructor
 ·funext x y z;have h:=congrFun (congrFun (congrFun e.1 x) y) (a7 z t);show b x y (a7 z t)=k3 t u (xy (x.val+3*y.val)) x (zcoord (z.val+64-rhoOffset (xy (x.val+3*y.val)) x));rw[h]
  show u (xy (x.val+3*y.val)) x (zcoord ((a7 z t).val+64-rhoOffset (xy (x.val+3*y.val)) x))=u (xy (x.val+3*y.val)) x (a7 (zcoord (z.val+64-rhoOffset (xy (x.val+3*y.val)) x)) t);congr 1
  apply fe
  simp only[a7,zcoord]
  have a0:rhoOffset (xy (x.val+3*y.val)) x<64:=by
   rw[k5]
   exact(b6 _ _).isLt
  have c:=z.isLt;have d:=t.isLt;omega
 ·funext x y z;show a x y (a7 z t)=dT (k3 t u) x y z;rw[e.2]
  show(u x y (a7 z t)^^(column u (xy (x.val+1)) (a7 z t)^^column u (xy (x.val+4)) (zcoord ((a7 z t).val+1))))=(u x y (a7 z t)^^(column u (xy (x.val+1)) (a7 z t)^^column u (xy (x.val+4)) (a7 (zcoord (z.val+1)) t)));rw[show a7 (zcoord (z.val+1)) t=zcoord ((a7 z t).val+1) from by
   apply fe
   simp only[a7,zcoord]
   have c:=z.isLt;have d:=t.isLt;omega]
theorem w7 {α:Type} (L:List α) (g:α→Nat) (a2:L.foldl (fun a1 p=>a1+g p) 0=L.length) (a3:∀p∈L,1≤g p):∀p∈L,g p=1:=by
 induction L with
 |nil=>intro p d;cases d
 |cons a L b=>
  intro p d;have a0:L.foldl (fun a1 p=>a1+g p) 0=L.length∧g a=1:=by
   have b0:L.length≤L.foldl (fun a1 p=>a1+g p) 0:=by
    have h:=u2 L (fun _=>1) g (fun x c=>a3 x (List.mem_cons_of_mem _ c));rwa [f1,Nat.mul_one]at h
   have b1:=a3 a (List.mem_cons_self ..);simp only[List.foldl_cons,Nat.zero_add,i9 L g (g a),List.length_cons]at a2
   omega
  cases d with
  |head=>exact a0.2
  |tail _ a4=>
   exact b a0.1 (fun x c=>a3 x (List.mem_cons_of_mem _ c)) p a4
theorem L2 {s:State} {y:X} {z:Z} (h:rA s y z=true):1≤m9 (fun x=>s x y z):=by
 have a:∀m:Fin 32,rN (p7 m)=true→1≤m9 (p7 m):=by decide
 have b:=a (u6 (fun x=>s x y z));rw[f7]at b
 exact b h
theorem v4 (z:Z):a8 0 z=z:=by
 apply fe
 simp only[a8]
 have a:=z.isLt;omega
theorem C3 (S:List X) {b a:X} (a4:b≠a) (a1:S.Nodup):(S.flatMap fun X=>[(a9 X b,b6 X b),(a9 X a,b6 X a)]).Nodup:=by
 induction S with
 |nil=>exact List.nodup_nil
 |cons X S c=>
  rw[List.nodup_cons]at a1
  simp only[List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons]
  refine⟨?_,?_,c a1.2⟩
  ·intro a0;obtain h|a0:=List.mem_cons.mp a0
   ·exact a4 (C8 X b X a (ca Prod.snd h)).2
   ·obtain⟨Y,a3,a0⟩:=List.mem_flatMap.mp a0
    simp only[List.mem_cons,List.not_mem_nil,or_false]at a0
    cases a0 with
    |inl h=>
     have a2:X=Y:=(C8 X b Y b (ca Prod.snd h)).1;exact a1.1 (a2▸a3)
    |inr h=>
     have a2:X=Y:=(C8 X b Y a (ca Prod.snd h)).1;exact a1.1 (a2▸a3)
  ·intro a0;obtain⟨Y,a3,a0⟩:=List.mem_flatMap.mp a0;simp only[List.mem_cons,List.not_mem_nil,or_false]at a0
   cases a0 with
   |inl h=>
    have a2:X=Y:=(C8 X a Y b (ca Prod.snd h)).1;exact a1.1 (a2▸a3)
   |inr h=>
    have a2:X=Y:=(C8 X a Y a (ca Prod.snd h)).1;exact a1.1 (a2▸a3)
theorem M7 {B C A w:State} (e:m6 B C w) (c6:l4 w) (g2:sR B 0=2) (a4:∀z:Z,z≠0→sR B z=0) (l2:s7 B=2) (h6:∀y z,rA C y z=rA A y z) (g1:∀y z,rW (fun x=>C x y z) (fun x=>A x y z)≠0) (l1:s7 A=nR A):∃(S:List X) (d b:X) (c:X→X→Bool),S.Nodup∧d≠b∧(∃f:X,S=[f]∨S=[f,xy (f.val+1)])∧j5 A=(S.flatMap fun X=>[(a9 X d,b6 X d),(a9 X b,b6 X b)]).foldl (fun d2 p=>d2^^^j4 (fun x=>A x p.1 p.2) p.1.val p.2.val) 0∧(∀v∈S,∀a,a=d∨a=b→∀x:X,A x (a9 v a) (b6 v a)=
     decide (x.val=a.val∨(c v a=true∧x.val=(a.val+1)%5)))∧nR A=2*S.length:=by
 have e8:=sE e c6;have c5:l4 B:=by rw[e8];exact c6
 obtain⟨d,b,c1,g3,j1,a1⟩:=o3 g2;have a0:∀x:X,B x d 0=B x b 0:=m7 c5 c1 a1;have h7:m9 (fun x=>B x d 0)=1:=by
  have c3:[(d,(0:Z)),(b,(0:Z))].Nodup:=by
   simp[c1]
  have e0:∀p∈aR,p∉[(d,(0:Z)),(b,(0:Z))]→rA B p.1 p.2=false:=by
   intro p _ h8;by_cases i:p.2=0
   ·have j0:p.1≠d:=fun h=>h8 (by
     simp only[List.mem_cons,List.not_mem_nil,or_false]
     exact Or.inl (Prod.ext h i))
    have i2:p.1≠b:=fun h=>h8 (by
     simp only[List.mem_cons,List.not_mem_nil,or_false]
     exact Or.inr (Prod.ext h i))
    rw[i]
    exact a1 p.1 j0 i2
   ·exact(t3 B p.2).mp (a4 p.2 i) p.1
  have e4:=B6 B [(d,(0:Z)),(b,(0:Z))] c3 e0;rw[l2]at e4
  simp only[List.foldl_cons,List.foldl_nil,Nat.zero_add,i9 [(b,(0:Z))] (fun p=>m9 (fun x=>B x p.1 p.2)) (m9 (fun x=>B x d 0))]at e4
  have m0:m9 (fun x=>B x b 0)=m9 (fun x=>B x d 0):=ca m9 (funext fun x=>(a0 x).symm);omega
 obtain⟨f,h0⟩:=L1 (fun x=>B x d 0) h7 g3;have e2:f≠xy (f.val+1):=by
  intro h;have l:=ca Fin.val h;simp only[xy]at l
  have k:=f.isLt;omega
 obtain⟨S,e7,c7,e5⟩:∃S:List X,S.Nodup∧(∃f:X,S=[f]∨S=[f,xy (f.val+1)])∧∀x:X,B x d 0=true↔x∈S:=by
  cases h0 with
  |inl h=>
   refine⟨[f],by simp,⟨f,Or.inl rfl⟩,fun x=>?_⟩
   rw[h x]
   simp only[List.mem_cons,List.not_mem_nil,or_false]
   constructor
   ·intro r;exact fe (of_decide_eq_true r)
   ·intro k;subst k
    simp
  |inr h=>
   refine⟨[f,xy (f.val+1)],by simp[e2],⟨f,Or.inr rfl⟩,fun x=>?_⟩
   rw[h x]
   simp only[List.mem_cons,List.not_mem_nil,or_false]
   constructor
   ·intro r;have k1:=of_decide_eq_true r;cases k1 with
    |inl u=>exact Or.inl (fe u)
    |inr u=>exact Or.inr (fe u)
   ·intro k;cases k with
    |inl k=>subst k;simp
    |inr k=>subst k;simp[xy]
 obtain⟨E,a3⟩:∃E:List (X×Z),E=S.flatMap fun X=>[(a9 X d,b6 X d),(a9 X b,b6 X b)]:=⟨_,rfl⟩;have a2:∀x y z,C x y z=true→∃X∈S,(x=d∨x=b)∧y=a9 X x∧z=b6 X x:=by
  intro x y z k;have m:=iL e k;rw[← e8]at m
  have e9:a7 z (b6 (d8 y x) x)=0:=q7 fun k2=>by
    have n:=a4 _ k2;have o:=p5 m;rw[(t3 B _).mp n x]at o
    cases o
  have c2:x=d∨x=b:=q7 fun h9=>by
    have o:=p5 m;rw[e9,a1 x (fun h=>h9 (Or.inl h)) (fun h=>h9 (Or.inr h))]at o
    cases o
  have j2:B (d8 y x) d 0=true:=by
   cases c2 with
   |inl h=>subst h;rwa [e9]at m
   |inr h=>
    subst h
    rw[e9]at m
    rwa [← a0]at m
  refine⟨d8 y x,(e5 _).mp j2,c2,?_,?_⟩
  ·exact(t9 y x).symm
  ·apply fe
   have l:=ca Fin.val e9;simp only[a7]at l
   have u:=z.isLt;have t:=(b6 (d8 y x) x).isLt;omega
 have c8:∀y z,rA C y z=true↔(y,z)∈E:=by
  intro y z;constructor
  ·intro o;obtain⟨x,k⟩:=(S6 C y z).mp o;obtain⟨X,c0,c2,j,i⟩:=a2 x y z k;rw[a3]
   simp only[List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
   refine⟨X,c0,?_⟩
   cases c2 with
   |inl h=>subst h;exact Or.inl (Prod.ext j i)
   |inr h=>subst h;exact Or.inr (Prod.ext j i)
  ·intro b4;rw[a3]at b4
   obtain⟨X,c0,b4⟩:=List.mem_flatMap.mp b4;simp only[List.mem_cons,List.not_mem_nil,or_false]at b4
   cases b4 with
   |inl h=>
    obtain⟨rfl,rfl⟩:=Prod.ext_iff.mp h;refine p5 (x:=d) ?_
    have n:=sL e X d 0;rw[v4]at n
    rw[n,← e8]
    exact(e5 X).mpr c0
   |inr h=>
    obtain⟨rfl,rfl⟩:=Prod.ext_iff.mp h;refine p5 (x:=b) ?_
    have n:=sL e X b 0;rw[v4]at n
    rw[n,← e8,← a0 X]
    exact(e5 X).mpr c0
 have b2:∀y z,rA A y z=true↔(y,z)∈E:=by
  intro y z;rw[← h6 y z]
  exact c8 y z
 have d1:E.Nodup:=by
  rw[a3]
  exact C3 S c1 e7
 have b0:∀p∈aR,p∉E→rA A p.1 p.2=false:=by
  intro p _ k0;cases o:rA A p.1 p.2 with
  |false=>rfl
  |true=>
   exact absurd ((b2 p.1 p.2).mp o) k0
 have i1:nR A=E.length:=by
  rw[L0 A E d1 b0]
  calc E.foldl (fun d2 p=>d2+d6 (rA A p.1 p.2)) 0=
      E.foldl (fun d2 _=>d2+1) 0:=by
        apply p6
        intro p q
        rw[(b2 p.1 p.2).mpr q]
        rfl
    _=E.length:=by rw[f1,Nat.mul_one]
 have c4:E.foldl (fun d2 p=>d2+m9 (fun x=>A x p.1 p.2)) 0=E.length:=by
  rw[← B6 A E d1 b0,l1,i1]
 have b1:∀p∈E,m9 (fun x=>A x p.1 p.2)=1:=w7 E _ c4 (fun p q=>L2 ((b2 p.1 p.2).mpr q));have e6:∀v a,∃c:Bool,v∈S→a=d∨a=b→∀x:X,A x (a9 v a) (b6 v a)=
    decide (x.val=a.val∨(c=true∧x.val=(a.val+1)%5)):=by
  intro v a;by_cases c0:v∈S
  ·by_cases e1:a=d∨a=b
   ·have c9:(fun x=>C x (a9 v a) (b6 v a))=(fun x=>decide (x=a)):=by
     funext x;by_cases k:x=a
     ·have f0:a=x:=k.symm;subst f0
      simp only[decide_true]
      have n:=sL e v a 0;rw[v4]at n
      rw[n,← e8]
      cases e1 with
      |inl h=>subst h;exact(e5 v).mpr c0
      |inr h=>
       subst h
       rw[← a0 v]
       exact(e5 v).mpr c0
     ·simp only[k,decide_false]
      cases h5:C x (a9 v a) (b6 v a)with
      |false=>rfl
      |true=>
       obtain⟨Y,_,_,_,i⟩:=a2 x _ _ h5;exact absurd (C8 Y x v a i.symm).2 k
    have e3:rW (fun x=>decide (x=a)) (fun x=>A x (a9 v a) (b6 v a))≠0:=by
     rw[← c9]
     exact g1 _ _
    have b3:m9 (fun x=>A x (a9 v a) (b6 v a))=1:=by
     apply b1 (a9 v a,b6 v a)
     rw[a3]
     simp only[List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
     refine⟨v,c0,?_⟩
     cases e1 with
     |inl h=>subst h;exact Or.inl rfl
     |inr h=>subst h;exact Or.inr rfl
    obtain⟨c,s⟩:=i4 a _ e3 b3;exact⟨c,fun _ _=>s⟩
   ·exact⟨false,fun _ h=>absurd h e1⟩
  ·exact⟨false,fun h=>absurd h c0⟩
 have h4:∀v,∃c:X→Bool,∀a,v∈S→a=d∨a=b→∀x:X,A x (a9 v a) (b6 v a)=
    decide (x.val=a.val∨(c a=true∧x.val=(a.val+1)%5)):=fun v=>Classical.skolem.mp (e6 v)
 obtain⟨c,s⟩:=Classical.skolem.mp h4;refine⟨S,d,b,c,e7,c1,c7,?_,fun v c0 a e1=>s v a c0 e1,?_⟩
 ·rw[← a3]
  exact A4 A E d1 b0
 ·rw[i1,a3]
  have h3:∀(S:List X),(S.flatMap fun X=>[(a9 X d,b6 X d),(a9 X b,b6 X b)]).length=2*S.length:=by
   intro S;induction S with
   |nil=>rfl
   |cons X S g=>
    simp only[List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,g]
    omega
  exact h3 S
structure VSeq (r h:Nat->Nat) (isK:Nat->Bool) (n:Nat):Prop where
 pos:∀i,i<n->1<=r i /\ r i<=h i
 stepK:∀i,i+1<n->isK i=true->2<=r i /\ 2<=r (i+1) /\ r (i+1)+r i<=3*h i /\(r i=3->h i=3->r (i+1)<=4) /\(r (i+1)<=2->r i<=4 /\ r i≠3)
 stepN:∀i,i+1<n->isK i=false->11<=r i+r (i+1) /\ (r i=1->11<=r (i+1)) /\ (r (i+1)<=2->10<=r i)
 pairNN:∀i,i+2<n->isK i=false->isK (i+1)=false->r i<=2->r (i+2)<=2->11<=r (i+1)
 pairNK:∀i,i+2<n->isK i=false->isK (i+1)=true->r (i+1)<=3->10<=r i
 pairKK:∀i,i+2<n->isK i=true->isK (i+1)=true->4<=r i /\ 6<=h (i+1) /\ 3<=r (i+2)
theorem y7 {a b:State} (a0:∀y z,rW (fun x=>a x y z) (fun x=>b x y z)≠0):∀y z,rA a y z=rA b y z:=by
 intro y z;have a1:=a0 y z;have d:=f7 (fun x=>a x y z);have c:=f7 (fun x=>b x y z);rw[<- d,<- c,u7]at a1
 have e:=(t0 (u6 (fun x=>a x y z)) (u6 (fun x=>b x y z)) a1).1;unfold rA;rw[<- d,<- c];exact e
theorem Q6 {a b u:State} (e:m6 a b u) (i:∃x y z,a x y z=true):∃x y z,b x y z=true:=by
 have g:∃x y z,u x y z=true:=q7 fun a3=>by
  obtain⟨x,y,z,j⟩:=i;have a1:∀f d c,u f d c=false:=fun f d c=>by
   cases h:u f d c with|false=>rfl|true=>exact absurd ⟨f,d,c,h⟩ a3
  have a0:∀f c,column u f c=false:=fun f c=>by
   unfold column;simp[a1]
  have a4:a x y z=false:=by rw[e.2];unfold dT;simp[a1,a0]
  rw[a4]at j;cases j
 obtain⟨x,y,z,a2⟩:=g;exact⟨y,a9 x y,a8 z (b6 x y),by rw[sL e];exact a2⟩
theorem B7 {a:State} (c:∃x y z,a x y z=true):1<=nR a:=by
 obtain⟨x,y,z,a1⟩:=c;have a0:=p5 a1;have e:d6 (rA a y z)<=sR a z:=by
  unfold sR;exact A0 (fr 5) (fun b=>d6 (rA a b z)) (s8 y)
 have d:sR a z<=nR a:=by
  unfold nR;exact A0 (fr 64) (sR a) (s8 z)
 rw[a0]at e;exact Nat.le_trans e d
theorem v8 {a b u:State} (e:m6 a b u) (l:l4 u) (m:∃x y z,a x y z=true):2<=nR a /\ 2<=nR b:=by
 have a0:=sE e l;rw[a0]at m
 obtain⟨k,i,f,p⟩:=m;have b0:2<=nR a:=by
  rw[a0]
  have o:=o9 l (p5 p);have n:sR u f<=nR u:=A0 (fr 64) (sR u) (s8 f);omega
 obtain⟨g,a2,o⟩:=lP (l k f) p
 let d:=a8 f (b6 k i)
 let c:=a8 f (b6 k g);have a1:d≠c:=fun h=>a2 (f2 f k i k g h).2.symm;have a4:rA b (a9 k i) d=true:=
  p5 (show b i (a9 k i) d=true by rw[sL e];exact p)
 have a3:rA b (a9 k g) c=true:=p5 (show b g (a9 k g) c=true by rw[sL e];exact o)
 have b2:1<=sR b d:=by
  have:=A0 (fr 5) (fun j=>d6 (rA b j d)) (s8 (a9 k i))
  rw[a4]at this;exact this
 have b1:1<=sR b c:=by
  have:=A0 (fr 5) (fun j=>d6 (rA b j c)) (s8 (a9 k g))
  rw[a3]at this;exact this
 have b3:=r7 b a1;exact⟨b0,by omega⟩
noncomputable def v5 (u:State):Bool:=@decide (l4 u) (Classical.propDecidable _)
theorem o8 {u:State} (h:v5 u=true):l4 u:=@of_decide_eq_true (l4 u) (Classical.propDecidable _) h
theorem r4 {u:State} (h:v5 u=false):¬l4 u:=@of_decide_eq_false (l4 u) (Classical.propDecidable _) h
theorem Q7 (n:Nat) (I O U:Nat->State) (b1:∃x y z,O 0 x y z=true) (a1:∀i,i+1<n->m6 (O i) (I (i+1)) (U i)) (b2:∀i,i<n->∀y z,rW (fun x=>I i x y z) (fun x=>O i x y z)≠0):VSeq (fun i=>nR (O i)) (fun i=>s7 (O i)) (fun i=>v5 (U i)) n:=by
 have a2:∀i,i<n->∀y z,rA (I i) y z=rA (O i) y z:=fun i h=>y7 (b2 i h);have a3:∀i,i<n->nR (I i)=nR (O i):=fun i h=>by
  unfold nR;apply l3;intro z;unfold sR;apply p6;intro y _;rw[a2 i h y z]
 have a0:∀i,i<n->∃x y z,O i x y z=true:=by
  intro i h;induction i with
  |zero=>exact b1
  |succ k b=>
   obtain⟨x,y,z,j⟩:=Q6 (a1 k (by omega)) (b (by omega))
   have c1:rA (O (k+1)) y z=true:=by rw[<- a2 (k+1) h];exact p5 j
   obtain⟨a,c2⟩:=(S6 (O (k+1)) y z).mp c1;exact⟨a,y,z,c2⟩
 refine
  {pos:=fun i h=>⟨B7 (a0 i h),k8 (O i)⟩
   stepK:=fun i h g=>by
    have b3:=o8 g;have e:=a1 i h;have l:=v8 e b3 (a0 i (by omega))
    have c9:=S8 e b3;have c4:=a3 (i+1) (by omega)
    refine⟨l.1,by omega,by omega,?_,?_⟩
    ·intro c3 c8;have:=N3 e b3 c3 c8;omega
    ·intro e0;have:=N5 e b3 (by omega);exact⟨this.2.1,this.2.2⟩
   stepN:=fun i h f=>by
    have b0:=r4 f;have e:=a1 i h;have c4:=a3 (i+1) (by omega)
    refine⟨by have:=R7 e b0;omega,?_,?_⟩
    ·intro m;have:=N7 e m;omega
    ·intro e0;exact U6 e b0 (by omega)
   pairNN:=fun i h c6 c5 e1 d1=>by
    have o:=r4 c6;have m:=r4 c5;have a4:=a3 (i+2) (by omega)
    exact V2 (a1 i (by omega)) (a1 (i+1) (by omega)) o m e1 (a4.symm▸d1) (a2 (i+1) (by omega))
   pairNK:=fun i h _ c0 d2=>by
    have c:=o8 c0;exact P9 (a1 i (by omega)) (a1 (i+1) (by omega)) (a0 i (by omega)) c (a2 (i+1) (by omega)) d2
   pairKK:=fun i h c7 c0=>by
    have d:=o8 c7;have c:=o8 c0;have a4:=a3 (i+2) (by omega)
    have b4:=R8 (a1 i (by omega)) (a1 (i+1) (by omega)) d c (a0 i (by omega)) (a2 (i+1) (by omega)) (b2 (i+1) (by omega))
    exact⟨b4.1,b4.2.1,a4▸b4.2.2⟩}
theorem F4 {a b:State} (a0:∀y z,rW (fun x=>a x y z) (fun x=>b x y z)≠0):∀y z,rA a y z=rA b y z:=by
 intro y z;have a1:V1 (u6 (fun x=>a x y z)) (u6 (fun x=>b x y z))≠0:=by
  rw[← u7,f7,f7]
  exact a0 y z
 have h:=(t0 (u6 (fun x=>a x y z)) (u6 (fun x=>b x y z)) a1).1;rwa [f7,f7]at h
theorem z9 {A B C U:State} {n c:Nat} (e:m6 A B U) (a0:j5 A=n) (a1:g0 (k9 n)=c) (a2:nR B=nR C):r8 (x8 n c)=nR C:=by
 calc r8 (x8 n c)=r8 (j5 B):=by
       rw[B5 e,E2,a0,a1]
   _=nR B:=J0 B
   _=nR C:=a2
theorem k7 (A a:X) (c:Bool):i0 a.val (a9 A a).val (b6 A a).val c=z5 A.val a.val c:=by
 unfold z5 U5 a9;rw[F7 A a]
theorem J8 {g:State} {e d b:X} {c:X→X→Bool} (a1:j5 g=([e].flatMap fun X=>[(a9 X d,b6 X d),(a9 X b,b6 X b)]).foldl (fun a2 p=>a2^^^j4 (fun x=>g x p.1 p.2) p.1.val p.2.val) 0) (a0:∀f∈[e],∀a,a=d∨a=b→∀x:X,g x (a9 f a) (b6 f a)=
    decide (x.val=a.val∨(c f a=true∧x.val=(a.val+1)%5))):j5 g=K0 e.val d.val b.val (c e d) (c e b):=by
 rw[a1]
 simp only[List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,Nat.zero_xor]
 unfold K0;rw[d3 (c e d) d.isLt (a9 e d).isLt (b6 e d).isLt (a0 e (by simp) d (Or.inl rfl)),d3 (c e b) b.isLt (a9 e b).isLt (b6 e b).isLt (a0 e (by simp) b (Or.inr rfl)),k7,k7]
theorem Q8 {g:State} {e d b:X} {c:X→X→Bool} (a1:j5 g=([e,xy (e.val+1)].flatMap fun X=>[(a9 X d,b6 X d),(a9 X b,b6 X b)]).foldl (fun a2 p=>a2^^^j4 (fun x=>g x p.1 p.2) p.1.val p.2.val) 0) (a0:∀f∈[e,xy (e.val+1)],∀a,a=d∨a=b→∀x:X,g x (a9 f a) (b6 f a)=
    decide (x.val=a.val∨(c f a=true∧x.val=(a.val+1)%5))):j5 g=V0 e.val d.val b.val (c e d) (c e b)
   (c (xy (e.val+1)) d) (c (xy (e.val+1)) b):=by
 rw[a1]
 simp only[List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,Nat.zero_xor]
 unfold V0;rw[d3 (c e d) d.isLt (a9 e d).isLt (b6 e d).isLt (a0 e (by simp) d (Or.inl rfl)),d3 (c e b) b.isLt (a9 e b).isLt (b6 e b).isLt (a0 e (by simp) b (Or.inr rfl)),d3 (c (xy (e.val+1)) d) d.isLt (a9 (xy (e.val+1)) d).isLt (b6 (xy (e.val+1)) d).isLt (a0 (xy (e.val+1)) (by simp) d (Or.inl rfl)),d3 (c (xy (e.val+1)) b) b.isLt (a9 (xy (e.val+1)) b).isLt (b6 (xy (e.val+1)) b).isLt (a0 (xy (e.val+1)) (by simp) b (Or.inr rfl)),k7,k7,k7,k7]
 rfl
theorem T3 (r h:Nat->Nat) (k:Nat->Bool) (pos:∀i,i<5->1<=r i /\ r i<=h i) (stepK:∀i,i+1<5->k i=true->2<=r i /\ 2<=r (i+1) /\ r (i+1)+r i<=3*h i /\(r i=3->h i=3->r (i+1)<=4) /\(r (i+1)<=2->r i<=4 /\ r i≠3)) (stepN:∀i,i+1<5->k i=false->11<=r i+r (i+1) /\ (r i=1->11<=r (i+1)) /\ (r (i+1)<=2->10<=r i)) (pairNN:∀i,i+2<5->k i=false->k (i+1)=false->r i<=2->r (i+2)<=2->11<=r (i+1)) (pairNK:∀i,i+2<5->k i=false->k (i+1)=true->r (i+1)<=3->10<=r i) (pairKK:∀i,i+2<5->k i=true->k (i+1)=true->4<=r i /\ 6<=h (i+1) /\ 3<=r (i+2)) (b0:h 0+h 1+h 2+h 3+h 4<=19):(r 0=2 /\ h 0=2 /\ h 1=r 1 /\ h 2=r 2 /\ h 3=r 3 /\ h 4=r 4 /\ r 4=2 /\((r 1=2 /\ r 2=11 /\ r 3=2) \/ (r 1=2 /\ r 2=9 /\ r 3=4) \/(r 1=3 /\ r 2=10 /\ r 3=2) \/ (r 1=3 /\ r 2=8 /\ r 3=4) \/(r 1=4 /\ r 2=7 /\ r 3=4))):=by
 have o:=pos 0 (by decide);have n:=pos 1 (by decide)
 have m:=pos 2 (by decide);have l:=pos 3 (by decide)
 have j:=pos 4 (by decide)
 cases a3:k 0<;>cases a1:k 1<;>cases a0:k 2<;>cases a2:k 3
 ·have d:=stepN 0 (by decide) a3
  have c:=stepN 1 (by decide) a1
  have b:=stepN 2 (by decide) a0
  have a:=stepN 3 (by decide) a2
  have g:=pairNN 0 (by decide) a3 a1
  have f:=pairNN 1 (by decide) a1 a0
  have e:=pairNN 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepN 0 (by decide) a3
  have c:=stepN 1 (by decide) a1
  have b:=stepN 2 (by decide) a0
  have a:=stepK 3 (by decide) a2
  have g:=pairNN 0 (by decide) a3 a1
  have f:=pairNN 1 (by decide) a1 a0
  have e:=pairNK 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepN 0 (by decide) a3
  have c:=stepN 1 (by decide) a1
  have b:=stepK 2 (by decide) a0
  have a:=stepN 3 (by decide) a2
  have g:=pairNN 0 (by decide) a3 a1
  have f:=pairNK 1 (by decide) a1 a0
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepN 0 (by decide) a3
  have c:=stepN 1 (by decide) a1
  have b:=stepK 2 (by decide) a0
  have a:=stepK 3 (by decide) a2
  have g:=pairNN 0 (by decide) a3 a1
  have f:=pairNK 1 (by decide) a1 a0
  have e:=pairKK 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepN 0 (by decide) a3
  have c:=stepK 1 (by decide) a1
  have b:=stepN 2 (by decide) a0
  have a:=stepN 3 (by decide) a2
  have g:=pairNK 0 (by decide) a3 a1
  have e:=pairNN 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepN 0 (by decide) a3
  have c:=stepK 1 (by decide) a1
  have b:=stepN 2 (by decide) a0
  have a:=stepK 3 (by decide) a2
  have g:=pairNK 0 (by decide) a3 a1
  have e:=pairNK 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepN 0 (by decide) a3
  have c:=stepK 1 (by decide) a1
  have b:=stepK 2 (by decide) a0
  have a:=stepN 3 (by decide) a2
  have g:=pairNK 0 (by decide) a3 a1
  have f:=pairKK 1 (by decide) a1 a0
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepN 0 (by decide) a3
  have c:=stepK 1 (by decide) a1
  have b:=stepK 2 (by decide) a0
  have a:=stepK 3 (by decide) a2
  have g:=pairNK 0 (by decide) a3 a1
  have f:=pairKK 1 (by decide) a1 a0
  have e:=pairKK 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepK 0 (by decide) a3
  have c:=stepN 1 (by decide) a1
  have b:=stepN 2 (by decide) a0
  have a:=stepN 3 (by decide) a2
  have f:=pairNN 1 (by decide) a1 a0
  have e:=pairNN 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepK 0 (by decide) a3
  have c:=stepN 1 (by decide) a1
  have b:=stepN 2 (by decide) a0
  have a:=stepK 3 (by decide) a2
  have f:=pairNN 1 (by decide) a1 a0
  have e:=pairNK 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepK 0 (by decide) a3
  have c:=stepN 1 (by decide) a1
  have b:=stepK 2 (by decide) a0
  have a:=stepN 3 (by decide) a2
  have f:=pairNK 1 (by decide) a1 a0
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepK 0 (by decide) a3
  have c:=stepN 1 (by decide) a1
  have b:=stepK 2 (by decide) a0
  have a:=stepK 3 (by decide) a2
  have f:=pairNK 1 (by decide) a1 a0
  have e:=pairKK 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepK 0 (by decide) a3
  have c:=stepK 1 (by decide) a1
  have b:=stepN 2 (by decide) a0
  have a:=stepN 3 (by decide) a2
  have g:=pairKK 0 (by decide) a3 a1
  have e:=pairNN 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepK 0 (by decide) a3
  have c:=stepK 1 (by decide) a1
  have b:=stepN 2 (by decide) a0
  have a:=stepK 3 (by decide) a2
  have g:=pairKK 0 (by decide) a3 a1
  have e:=pairNK 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepK 0 (by decide) a3
  have c:=stepK 1 (by decide) a1
  have b:=stepK 2 (by decide) a0
  have a:=stepN 3 (by decide) a2
  have g:=pairKK 0 (by decide) a3 a1
  have f:=pairKK 1 (by decide) a1 a0
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
 ·have d:=stepK 0 (by decide) a3
  have c:=stepK 1 (by decide) a1
  have b:=stepK 2 (by decide) a0
  have a:=stepK 3 (by decide) a2
  have g:=pairKK 0 (by decide) a3 a1
  have f:=pairKK 1 (by decide) a1 a0
  have e:=pairKK 2 (by decide) a0 a2
  have y:r (0+1)=r 1:=rfl;have x:r (1+1)=r 2:=rfl;have w:r (2+1)=r 3:=rfl;have v:r (3+1)=r 4:=rfl;have u:r (0+2)=r 2:=rfl;have t:r (1+2)=r 3:=rfl;have s:r (2+2)=r 4:=rfl;have q:h (0+1)=h 1:=rfl;have p:h (1+1)=h 2:=rfl;have a4:h (2+1)=h 3:=rfl;omega
theorem w3 {a b:State} (h:∀y z,rA a y z=rA b y z):nR a=nR b:=by
 unfold nR sR l0 f6;apply p6
 intro z _;apply p6
 intro y _;rw[h y z]
theorem J9 {a:State} (f:l4 a) (e:nR a=2):∃b:Z,sR a b=2∧∀z:Z,z≠b→sR a z=0:=by
 have a4:∃z:Z,sR a z≠0:=by
  refine q7 fun a0=>?_
  have a0:∀z:Z,sR a z=0:=fun z=>q7 fun c=>a0 ⟨z,c⟩;have:nR a=0:=by
   unfold nR l0
   calc (fr 64).foldl (fun a2 z=>a2+sR a z) 0
       =(fr 64).foldl (fun a2 _=>a2+0) 0:=by
         apply p6
         intro z _
         rw[a0 z]
     _=0:=by rw[f1];simp
  omega
 obtain⟨b,a3⟩:=a4;have a1:∃y:X,rA a y b=true:=by
  refine q7 fun a0=>?_
  have a0:∀y:X,rA a y b≠true:=fun y d=>a0 ⟨y,d⟩;have:∀y:X,rA a y b=false:=fun y=>by
   cases h:rA a y b with
   |false=>rfl
   |true=>exact absurd h (a0 y)
  exact a3 ((t3 a b).mpr this)
 obtain⟨y,d⟩:=a1;have b1:=o9 f d;have b0:=j8 a b;refine⟨b,by omega,fun z c=>?_⟩
 have h:=r7 a c;omega
theorem P5 {r s:State} (a0:j5 s=u8 (K0 3 1 4 false true)) (a2:∀y z,rA s y z=rA r y z) (a3:∀y z,rW (fun x=>s x y z) (fun x=>r x y z)≠0) (c:s7 r=nR r):∃q o n m l k j i g:Bool,j5 r=V3 q o n m l k j i g:=by
 have d2:∀x:X,s x ⟨0,by decide⟩ ⟨6,by decide⟩=
   decide (x.val=4):=by
  intro x;rw[← b9 s x ⟨0,by decide⟩ ⟨6,by decide⟩,a0]
  have d:∀x:Fin 5,(u8 (K0 3 1 4 false true)).testBit (b8 x.val 0 6)=decide (x.val=4):=by decide+kernel
  exact d x
 have d1:∀x:X,s x ⟨0,by decide⟩ ⟨35,by decide⟩=
   decide (x.val=1):=by
  intro x;rw[← b9 s x ⟨0,by decide⟩ ⟨35,by decide⟩,a0]
  have d:∀x:Fin 5,(u8 (K0 3 1 4 false true)).testBit (b8 x.val 0 35)=decide (x.val=1):=by decide+kernel
  exact d x
 have c0:∀x:X,s x ⟨1,by decide⟩ ⟨12,by decide⟩=
   decide (x.val=1):=by
  intro x;rw[← b9 s x ⟨1,by decide⟩ ⟨12,by decide⟩,a0]
  have d:∀x:Fin 5,(u8 (K0 3 1 4 false true)).testBit (b8 x.val 1 12)=decide (x.val=1):=by decide+kernel
  exact d x
 have b4:∀x:X,s x ⟨1,by decide⟩ ⟨36,by decide⟩=
   decide (x.val=3):=by
  intro x;rw[← b9 s x ⟨1,by decide⟩ ⟨36,by decide⟩,a0]
  have d:∀x:Fin 5,(u8 (K0 3 1 4 false true)).testBit (b8 x.val 1 36)=decide (x.val=3):=by decide+kernel
  exact d x
 have b3:∀x:X,s x ⟨2,by decide⟩ ⟨56,by decide⟩=
   decide (x.val=0):=by
  intro x;rw[← b9 s x ⟨2,by decide⟩ ⟨56,by decide⟩,a0]
  have d:∀x:Fin 5,(u8 (K0 3 1 4 false true)).testBit (b8 x.val 2 56)=decide (x.val=0):=by decide+kernel
  exact d x
 have b2:∀x:X,s x ⟨3,by decide⟩ ⟨1,by decide⟩=
   decide (x.val=2):=by
  intro x;rw[← b9 s x ⟨3,by decide⟩ ⟨1,by decide⟩,a0]
  have d:∀x:Fin 5,(u8 (K0 3 1 4 false true)).testBit (b8 x.val 3 1)=decide (x.val=2):=by decide+kernel
  exact d x
 have b1:∀x:X,s x ⟨3,by decide⟩ ⟨19,by decide⟩=
   decide (x.val=0):=by
  intro x;rw[← b9 s x ⟨3,by decide⟩ ⟨19,by decide⟩,a0]
  have d:∀x:Fin 5,(u8 (K0 3 1 4 false true)).testBit (b8 x.val 3 19)=decide (x.val=0):=by decide+kernel
  exact d x
 have b0:∀x:X,s x ⟨4,by decide⟩ ⟨31,by decide⟩=
   decide (x.val=2):=by
  intro x;rw[← b9 s x ⟨4,by decide⟩ ⟨31,by decide⟩,a0]
  have d:∀x:Fin 5,(u8 (K0 3 1 4 false true)).testBit (b8 x.val 4 31)=decide (x.val=2):=by decide+kernel
  exact d x
 have a4:∀x:X,s x ⟨4,by decide⟩ ⟨33,by decide⟩=
   decide (x.val=3):=by
  intro x;rw[← b9 s x ⟨4,by decide⟩ ⟨33,by decide⟩,a0]
  have d:∀x:Fin 5,(u8 (K0 3 1 4 false true)).testBit (b8 x.val 4 33)=decide (x.val=3):=by decide+kernel
  exact d x
 obtain⟨q,i1⟩:=i4 ⟨4,by decide⟩ (fun x=>r x ⟨0,by decide⟩ ⟨6,by decide⟩) (by
   have a1:(fun x=>s x ⟨0,by decide⟩ ⟨6,by decide⟩)=(fun x=>decide (x=⟨4,by decide⟩)):=by
    funext x;rw[d2 x]
    congr 1
    exact propext ⟨fun h=>fe h,fun h=>ca Fin.val h⟩
   rw[← a1]
   exact a3 ⟨0,by decide⟩ ⟨6,by decide⟩)
  (b7 c (by
   rw[← a2 ⟨0,by decide⟩ ⟨6,by decide⟩]
   exact p5 (by rw[d2 ⟨4,by decide⟩];decide)))
 obtain⟨o,h9⟩:=i4 ⟨1,by decide⟩ (fun x=>r x ⟨0,by decide⟩ ⟨35,by decide⟩) (by
   have a1:(fun x=>s x ⟨0,by decide⟩ ⟨35,by decide⟩)=(fun x=>decide (x=⟨1,by decide⟩)):=by
    funext x;rw[d1 x]
    congr 1
    exact propext ⟨fun h=>fe h,fun h=>ca Fin.val h⟩
   rw[← a1]
   exact a3 ⟨0,by decide⟩ ⟨35,by decide⟩)
  (b7 c (by
   rw[← a2 ⟨0,by decide⟩ ⟨35,by decide⟩]
   exact p5 (by rw[d1 ⟨1,by decide⟩];decide)))
 obtain⟨n,h8⟩:=i4 ⟨1,by decide⟩ (fun x=>r x ⟨1,by decide⟩ ⟨12,by decide⟩) (by
   have a1:(fun x=>s x ⟨1,by decide⟩ ⟨12,by decide⟩)=(fun x=>decide (x=⟨1,by decide⟩)):=by
    funext x;rw[c0 x]
    congr 1
    exact propext ⟨fun h=>fe h,fun h=>ca Fin.val h⟩
   rw[← a1]
   exact a3 ⟨1,by decide⟩ ⟨12,by decide⟩)
  (b7 c (by
   rw[← a2 ⟨1,by decide⟩ ⟨12,by decide⟩]
   exact p5 (by rw[c0 ⟨1,by decide⟩];decide)))
 obtain⟨m,h7⟩:=i4 ⟨3,by decide⟩ (fun x=>r x ⟨1,by decide⟩ ⟨36,by decide⟩) (by
   have a1:(fun x=>s x ⟨1,by decide⟩ ⟨36,by decide⟩)=(fun x=>decide (x=⟨3,by decide⟩)):=by
    funext x;rw[b4 x]
    congr 1
    exact propext ⟨fun h=>fe h,fun h=>ca Fin.val h⟩
   rw[← a1]
   exact a3 ⟨1,by decide⟩ ⟨36,by decide⟩)
  (b7 c (by
   rw[← a2 ⟨1,by decide⟩ ⟨36,by decide⟩]
   exact p5 (by rw[b4 ⟨3,by decide⟩];decide)))
 obtain⟨l,h6⟩:=i4 ⟨0,by decide⟩ (fun x=>r x ⟨2,by decide⟩ ⟨56,by decide⟩) (by
   have a1:(fun x=>s x ⟨2,by decide⟩ ⟨56,by decide⟩)=(fun x=>decide (x=⟨0,by decide⟩)):=by
    funext x;rw[b3 x]
    congr 1
    exact propext ⟨fun h=>fe h,fun h=>ca Fin.val h⟩
   rw[← a1]
   exact a3 ⟨2,by decide⟩ ⟨56,by decide⟩)
  (b7 c (by
   rw[← a2 ⟨2,by decide⟩ ⟨56,by decide⟩]
   exact p5 (by rw[b3 ⟨0,by decide⟩];decide)))
 obtain⟨k,h5⟩:=i4 ⟨2,by decide⟩ (fun x=>r x ⟨3,by decide⟩ ⟨1,by decide⟩) (by
   have a1:(fun x=>s x ⟨3,by decide⟩ ⟨1,by decide⟩)=(fun x=>decide (x=⟨2,by decide⟩)):=by
    funext x;rw[b2 x]
    congr 1
    exact propext ⟨fun h=>fe h,fun h=>ca Fin.val h⟩
   rw[← a1]
   exact a3 ⟨3,by decide⟩ ⟨1,by decide⟩)
  (b7 c (by
   rw[← a2 ⟨3,by decide⟩ ⟨1,by decide⟩]
   exact p5 (by rw[b2 ⟨2,by decide⟩];decide)))
 obtain⟨j,h4⟩:=i4 ⟨0,by decide⟩ (fun x=>r x ⟨3,by decide⟩ ⟨19,by decide⟩) (by
   have a1:(fun x=>s x ⟨3,by decide⟩ ⟨19,by decide⟩)=(fun x=>decide (x=⟨0,by decide⟩)):=by
    funext x;rw[b1 x]
    congr 1
    exact propext ⟨fun h=>fe h,fun h=>ca Fin.val h⟩
   rw[← a1]
   exact a3 ⟨3,by decide⟩ ⟨19,by decide⟩)
  (b7 c (by
   rw[← a2 ⟨3,by decide⟩ ⟨19,by decide⟩]
   exact p5 (by rw[b1 ⟨0,by decide⟩];decide)))
 obtain⟨i,h3⟩:=i4 ⟨2,by decide⟩ (fun x=>r x ⟨4,by decide⟩ ⟨31,by decide⟩) (by
   have a1:(fun x=>s x ⟨4,by decide⟩ ⟨31,by decide⟩)=(fun x=>decide (x=⟨2,by decide⟩)):=by
    funext x;rw[b0 x]
    congr 1
    exact propext ⟨fun h=>fe h,fun h=>ca Fin.val h⟩
   rw[← a1]
   exact a3 ⟨4,by decide⟩ ⟨31,by decide⟩)
  (b7 c (by
   rw[← a2 ⟨4,by decide⟩ ⟨31,by decide⟩]
   exact p5 (by rw[b0 ⟨2,by decide⟩];decide)))
 obtain⟨g,h0⟩:=i4 ⟨3,by decide⟩ (fun x=>r x ⟨4,by decide⟩ ⟨33,by decide⟩) (by
   have a1:(fun x=>s x ⟨4,by decide⟩ ⟨33,by decide⟩)=(fun x=>decide (x=⟨3,by decide⟩)):=by
    funext x;rw[a4 x]
    congr 1
    exact propext ⟨fun h=>fe h,fun h=>ca Fin.val h⟩
   rw[← a1]
   exact a3 ⟨4,by decide⟩ ⟨33,by decide⟩)
  (b7 c (by
   rw[← a2 ⟨4,by decide⟩ ⟨33,by decide⟩]
   exact p5 (by rw[a4 ⟨3,by decide⟩];decide)))
 have e9:j4 (fun x=>r x ⟨0,by decide⟩ ⟨6,by decide⟩) 0 6=i0 4 0 6 q:=d3 q (by decide) (by decide) (by decide) i1
 have e8:j4 (fun x=>r x ⟨0,by decide⟩ ⟨35,by decide⟩) 0 35=i0 1 0 35 o:=d3 o (by decide) (by decide) (by decide) h9
 have e7:j4 (fun x=>r x ⟨1,by decide⟩ ⟨12,by decide⟩) 1 12=i0 1 1 12 n:=d3 n (by decide) (by decide) (by decide) h8
 have e6:j4 (fun x=>r x ⟨1,by decide⟩ ⟨36,by decide⟩) 1 36=i0 3 1 36 m:=d3 m (by decide) (by decide) (by decide) h7
 have e5:j4 (fun x=>r x ⟨2,by decide⟩ ⟨56,by decide⟩) 2 56=i0 0 2 56 l:=d3 l (by decide) (by decide) (by decide) h6
 have e4:j4 (fun x=>r x ⟨3,by decide⟩ ⟨1,by decide⟩) 3 1=i0 2 3 1 k:=d3 k (by decide) (by decide) (by decide) h5
 have e3:j4 (fun x=>r x ⟨3,by decide⟩ ⟨19,by decide⟩) 3 19=i0 0 3 19 j:=d3 j (by decide) (by decide) (by decide) h4
 have e2:j4 (fun x=>r x ⟨4,by decide⟩ ⟨31,by decide⟩) 4 31=i0 2 4 31 i:=d3 i (by decide) (by decide) (by decide) h3
 have e1:j4 (fun x=>r x ⟨4,by decide⟩ ⟨33,by decide⟩) 4 33=i0 3 4 33 g:=d3 g (by decide) (by decide) (by decide) h0
 refine⟨q,o,n,m,l,k,j,i,g,?_⟩
 have e0:∀p∈aR,p∉[(⟨0,by decide⟩,⟨6,by decide⟩),(⟨0,by decide⟩,⟨35,by decide⟩),(⟨1,by decide⟩,⟨12,by decide⟩),(⟨1,by decide⟩,⟨36,by decide⟩),(⟨2,by decide⟩,⟨56,by decide⟩),(⟨3,by decide⟩,⟨1,by decide⟩),(⟨3,by decide⟩,⟨19,by decide⟩),(⟨4,by decide⟩,⟨31,by decide⟩),(⟨4,by decide⟩,⟨33,by decide⟩)]→rA r p.1 p.2=false:=by
  intro p _ g3;cases b:rA r p.1 p.2 with
  |false=>rfl
  |true=>
   exfalso
   apply g3
   have g2:rA s p.1 p.2=true:=by rw[a2];exact b
   obtain⟨x,a⟩:=(S6 s p.1 p.2).mp g2;have g1:(u8 (K0 3 1 4 false true)).testBit (b8 x.val p.1.val p.2.val)=true:=by
    rw[← a0,b9 s x p.1 p.2]
    exact a
   have d:∀x:Fin 5,∀y:Fin 5,∀z:Fin 64,(u8 (K0 3 1 4 false true)).testBit (b8 x.val y.val z.val)=true→(y.val,z.val)∈[(0,6),(0,35),(1,12),(1,36),(2,56),(3,1),(3,19),(4,31),(4,33)]:=by decide+kernel
   have f0:=d x p.1 p.2 g1;simp only[List.mem_cons,List.not_mem_nil,or_false]at f0 ⊢
   rcases f0 with h|h|h|h|h|h|h|h|h
   ·obtain⟨f,e⟩:=Prod.mk.injEq ..|>.mp h;exact Or.inl (Prod.ext (fe f) (fe e))
   ·obtain⟨f,e⟩:=Prod.mk.injEq ..|>.mp h;exact Or.inr (Or.inl (Prod.ext (fe f) (fe e)))
   ·obtain⟨f,e⟩:=Prod.mk.injEq ..|>.mp h;exact Or.inr (Or.inr (Or.inl (Prod.ext (fe f) (fe e))))
   ·obtain⟨f,e⟩:=Prod.mk.injEq ..|>.mp h;exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (fe f) (fe e)))))
   ·obtain⟨f,e⟩:=Prod.mk.injEq ..|>.mp h;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (fe f) (fe e))))))
   ·obtain⟨f,e⟩:=Prod.mk.injEq ..|>.mp h;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (fe f) (fe e)))))))
   ·obtain⟨f,e⟩:=Prod.mk.injEq ..|>.mp h;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (fe f) (fe e))))))))
   ·obtain⟨f,e⟩:=Prod.mk.injEq ..|>.mp h;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (fe f) (fe e)))))))))
   ·obtain⟨f,e⟩:=Prod.mk.injEq ..|>.mp h;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext (fe f) (fe e)))))))))
 rw[A4 r _ (by decide) e0]
 simp only[List.foldl_cons,List.foldl_nil,Nat.zero_xor]
 unfold V3;rw[e9,e8,e7,e6,e5,e4,e3,e2,e1]
theorem Q9 {I H G F L K J E C B:State} (o:m6 I L E) (n:m6 H K C) (m:m6 G J B) (b3:l4 E) (g2:∀y z,rA L y z=rA H y z) (a3:∀y z,rA K y z=rA G y z) (g1:∀y z,rA J y z=rA F y z) (e8:∀y z,rW (fun x=>L x y z) (fun x=>H x y z)≠0) (e7:∀y z,rW (fun x=>K x y z) (fun x=>G x y z)≠0) (j0:nR I=2) (k0:s7 I=2) (j2:s7 H=nR H) (j1:s7 G=nR G) (e9:(nR H=2∧nR G=11∧nR F=2)∨(nR H=2∧nR G=9∧nR F=4)∨(nR H=3∧nR G=10∧nR F=2)∨(nR H=3∧nR G=8∧nR F=4)∨(nR H=4∧nR G=7∧nR F=4)):False:=by
 have k2:=sE o b3;obtain⟨a,i1,e5⟩:=J9 (k2▸b3) j0;have e3:a7 0 (a7 0 a)=a:=by
  apply fe
  simp only[a7]
  have:=a.isLt
  omega
 have h5:sR (k3 (a7 0 a) I) 0=2:=by
  show sR I (a7 0 (a7 0 a))=2;rw[e3]
  exact i1
 have b0:∀z:Z,z≠0→sR (k3 (a7 0 a) I) z=0:=by
  intro z f;show sR I (a7 z (a7 0 a))=0;apply e5
  intro h;apply f
  have l:z=a8 a (a7 0 a):=by
   calc z=a8 (a7 z (a7 0 a)) (a7 0 a):=
         (i3 z (a7 0 a)).symm
     _=a8 a (a7 0 a):=by rw[h]
  have k:a8 a (a7 0 a)=0:=by
   rw[r6]
   exact i3 0 a
  rw[l,k]
 obtain⟨S,d,b,c,k1,i2,e6,b2,a2,f0⟩:=M7 (r9 o (a7 0 a)) ((Q5 (a7 0 a) E).mpr b3) h5 b0 (by show s7 (k3 (a7 0 a) I)=2;rw[F3];exact k0) (fun y z=>g2 y (a7 z (a7 0 a))) (fun y z=>e8 y (a7 z (a7 0 a))) (by show s7 (k3 (a7 0 a) H)=nR (k3 (a7 0 a) H);rw[F3,v3];exact j2)
 have a4:nR H=2*S.length:=by
  rw[← v3 (a7 0 a) H]
  exact f0
 obtain⟨e,i⟩:=e6;rcases e9 with⟨l,k,j⟩|⟨l,k,j⟩|⟨l,k,j⟩|⟨l,k,j⟩|⟨l,k,j⟩
 ·have g3:S=[e]:=by
   cases i with
   |inl h=>exact h
   |inr h=>rw[h]at a4;simp only[List.length_cons,List.length_nil]at a4;omega
  have a0:j5 (k3 (a7 0 a) H)=K0 e.val d.val b.val (c e d) (c e b):=J8 (g3▸b2) (g3▸a2);have a1:M1 e.val d.val b.val (c e d) (c e b)=11:=by
   have h:=z9 (r9 n (a7 0 a)) a0 (C6 (c e d) (c e b) e.isLt d.isLt b.isLt) (by show nR (k3 (a7 0 a) K)=nR G;rw[v3];exact w3 a3)
   rw[k]at h
   exact h
  exact(J5 (c e d) (c e b) e.isLt d.isLt b.isLt).1 a1
 ·have g3:S=[e]:=by
   cases i with
   |inl h=>exact h
   |inr h=>rw[h]at a4;simp only[List.length_cons,List.length_nil]at a4;omega
  have a0:j5 (k3 (a7 0 a) H)=K0 e.val d.val b.val (c e d) (c e b):=J8 (g3▸b2) (g3▸a2);have a1:M1 e.val d.val b.val (c e d) (c e b)=9:=by
   have h:=z9 (r9 n (a7 0 a)) a0 (C6 (c e d) (c e b) e.isLt d.isLt b.isLt) (by show nR (k3 (a7 0 a) K)=nR G;rw[v3];exact w3 a3)
   rw[k]at h
   exact h
  have h6:=(J5 (c e d) (c e b) e.isLt d.isLt b.isLt).2 a1;have b1:j5 (k3 (a7 0 a) H)=K0 3 1 4 false true:=by
   cases h6 with
   |inl h=>
    obtain⟨g,h4,h0,h8,h7⟩:=h;rw[a0,g,h4,h0,h8,h7]
   |inr h=>
    obtain⟨g,h4,h0,h8,h7⟩:=h;rw[a0,g,h4,h0,h8,h7]
    unfold K0;rw[Nat.xor_comm]
  have c0:j5 (k3 (a7 0 a) K)=u8 (K0 3 1 4 false true):=by
   rw[B5 (r9 n (a7 0 a)),b1]
  obtain⟨A,w,v,u,t,s,r,q,p,b4⟩:=P5 c0 (fun y z=>a3 y (a7 z (a7 0 a))) (fun y z=>e7 y (a7 z (a7 0 a))) (by show s7 (k3 (a7 0 a) G)=nR (k3 (a7 0 a) G);rw[F3,v3];exact j1)
  have d1:T1 A w v u t s r q p=4:=by
   have h:=z9 (r9 m (a7 0 a)) b4 (K8 A w v u t s r q p) (by show nR (k3 (a7 0 a) J)=nR F;rw[v3];exact w3 g1)
   rw[j]at h
   exact h
  exact Q4 A w v u t s r q p d1
 ·omega
 ·omega
 ·have h9:S=[e,xy (e.val+1)]:=by
   cases i with
   |inl h=>rw[h]at a4;simp only[List.length_cons,List.length_nil]at a4;omega
   |inr h=>exact h
  have e4:j5 (k3 (a7 0 a) H)=V0 e.val d.val b.val (c e d) (c e b) (c (xy (e.val+1)) d) (c (xy (e.val+1)) b):=Q8 (h9▸b2) (h9▸a2);have a1:T0 e.val d.val b.val (c e d) (c e b) (c (xy (e.val+1)) d) (c (xy (e.val+1)) b)=7:=by
   have h:=z9 (r9 n (a7 0 a)) e4 (K7 (c e d) (c e b) (c (xy (e.val+1)) d) (c (xy (e.val+1)) b) e.isLt d.isLt b.isLt) (by show nR (k3 (a7 0 a) K)=nR G;rw[v3];exact w3 a3)
   rw[k]at h
   exact h
  exact Q3 (c e d) (c e b) (c (xy (e.val+1)) d) (c (xy (e.val+1)) b) e.isLt d.isLt b.isLt a1
theorem L3 (I O:Nat→State) (a4:∃x y z,O 0 x y z=true) (b1:∀i,i+1<5→∀s:State,sD (O i) s=sD (I (i+1)) (pi (rho (theta s)))) (a1:∀i,i<5→∀y z,rW (fun x=>I i x y z) (fun x=>O i x y z)≠0):20≤s7 (O 0)+s7 (O 1)+s7 (O 2)+s7 (O 3)+s7 (O 4):=by
 have d:∀i,i+1<5→∃u:State,m6 (O i) (I (i+1)) u:=fun i c=>(D7 (O i) (I (i+1))).mp (b1 i c)
 let U:Nat→State:=fun i=>
  if h:i+1<5 then Classical.choose (d i h)
  else fun _ _ _=>false
 have a0:∀i,i+1<5→m6 (O i) (I (i+1)) (U i):=by
  intro i c;show m6 (O i) (I (i+1)) (if h:i+1<5 then Classical.choose (d i h) else fun _ _ _=>false);simp only[c,↓reduceDIte]
  exact Classical.choose_spec (d i c)
 have a:=Q7 5 I O U a4 a0 a1;refine q7 fun c5=>?_
 have b2:s7 (O 0)+s7 (O 1)+s7 (O 2)+s7 (O 3)+s7 (O 4)≤19:=by
  omega
 have a3:=T3 (fun i=>nR (O i)) (fun i=>s7 (O i)) (fun i=>v5 (U i)) a.pos a.stepK a.stepN a.pairNN a.pairNK a.pairKK b2;obtain⟨c0,c3,c2,c1,c7,c6,c4,a2⟩:=a3;have b4:v5 (U 0)=true:=by
  cases b:v5 (U 0)with
  |true=>rfl
  |false=>
   have b3:=a.stepN 0 (by decide) b
   have f:nR (O (0+1))=nR (O 1):=rfl;rcases a2 with⟨e,-,-⟩|⟨e,-,-⟩|⟨e,-,-⟩|⟨e,-,-⟩|⟨e,-,-⟩<;>omega
 have b0:l4 (U 0):=by
  unfold v5 at b4;exact @of_decide_eq_true (l4 (U 0)) (Classical.propDecidable _) b4
 exact Q9 (a0 0 (by decide)) (a0 1 (by decide)) (a0 2 (by decide)) b0 (F4 (a1 1 (by decide))) (F4 (a1 2 (by decide))) (F4 (a1 3 (by decide))) (a1 1 (by decide)) (a1 2 (by decide)) c0 c3 c2 c1 a2
theorem C7 (a b:V):(fr 5).foldl (fun c0 x=>Bool.xor c0 (Bool.and (a x) (b x))) false=E7 a b:=by
 have c:∀m l k j i h g f e d:Bool,(fr 5).foldl (fun c0 x=>Bool.xor c0 (Bool.and (q5 m l k j i x) (q5 h g f e d x))) false=E7 (q5 m l k j i) (q5 h g f e d):=by decide
 rw[n7 a,n7 b]
 exact c _ _ _ _ _ _ _ _ _ _
theorem M8 (a b:V):(List.range 32).foldl (fun a0 n=>
   let v:Fin 5→Bool:=fun x=>n.testBit x.val;a0+if(fr 5).foldl
      (fun a0 x=>Bool.xor a0 (Bool.and (a x) (v x))) false=(fr 5).foldl (fun a0 x=>Bool.xor a0
      (Bool.and (b x) (chi (fun t _ _=>v t) x (xy 0) (zcoord 0)))) false
    then (1:Int)else -1) 0=rW a b:=by
 have a2:∀(l:List Nat) (a0:Int),l.foldl (fun a0 n=>
    let v:Fin 5→Bool:=fun x=>n.testBit x.val;a0+if(fr 5).foldl
       (fun a0 x=>Bool.xor a0 (Bool.and (a x) (v x))) false=(fr 5).foldl (fun a0 x=>Bool.xor a0
       (Bool.and (b x) (chi (fun t _ _=>v t) x (xy 0) (zcoord 0))))
       false
     then (1:Int)else -1) a0=l.foldl (fun a0 n=>
    let v:Fin 5→Bool:=fun x=>n.testBit x.val;a0+if E7 a v=E7 b (fun x=>chi (fun t _ _=>v t) x
       ⟨0,by decide⟩ ⟨0,by decide⟩)
     then (1:Int)else -1) a0:=by
  intro l;induction l with
  |nil=>intro a0;rfl
  |cons e c d=>
   intro a0;rw[List.foldl_cons,List.foldl_cons]
   have a1:(let v:Fin 5→Bool:=fun x=>e.testBit x.val
     a0+if(fr 5).foldl (fun a0 x=>Bool.xor a0 (Bool.and (a x) (v x))) false=(fr 5).foldl (fun a0 x=>Bool.xor a0 (Bool.and (b x) (chi (fun t _ _=>v t) x (xy 0) (zcoord 0)))) false then (1:Int)else -1)=(let v:Fin 5→Bool:=fun x=>e.testBit x.val
     a0+if E7 a v=E7 b (fun x=>chi (fun t _ _=>v t) x ⟨0,by decide⟩ ⟨0,by decide⟩) then (1:Int)else -1):=by
    dsimp only;rw[C7,C7]
    rfl
   rw[a1]
   exact d _
 unfold rW;exact a2 (List.range 32) 0
theorem A6 (b:V):(if(fr 5).any b=false then 0 else if(fr 5).foldl (fun a0 x=>a0+if b x then 1 else 0) 0=1 then 2 else if(fr 5).foldl (fun a0 x=>a0+if b x then 1 else 0) 0=2∧(fr 5).any (fun x=>b x&&b (xy (x.val+1)))=true then 2 else 4)=2*m9 b:=by
 have a:∀g f e d c:Bool,
   let v:=q5 g f e d c;(if(fr 5).any v=false then 0
   else if(fr 5).foldl (fun a0 x=>a0+if v x then 1 else 0) 0=1 then 2
   else if(fr 5).foldl (fun a0 x=>a0+if v x then 1 else 0) 0=2∧(fr 5).any (fun x=>v x&&v (xy (x.val+1)))=true then 2
   else 4)=2*m9 v:=by decide
 rw[n7 b]
 exact a _ _ _ _ _
theorem S5 (s:State):(fr 64).foldl (fun a0 z=>a0+(fr 5).foldl (fun a0 y=>a0+2*m9 (fun x=>s x y z)) 0) 0=2*s7 s:=by
 unfold s7 l0 f6;rw[← R0]
 apply p6
 intro z _;rw[← R0]
theorem result :
    let stateDot : State → State → Bool := fun a b =>
      (List.finRange 5).foldl (fun acc x =>
        (List.finRange 5).foldl (fun acc y =>
          (List.finRange 64).foldl (fun acc z =>
            Bool.xor acc (Bool.and (a x y z) (b x y z))) acc) acc) false
    let rowNz : (Fin 5 → Bool) → Bool := fun a => (List.finRange 5).any a
    let rowPop : (Fin 5 → Bool) → Nat := fun a =>
      (List.finRange 5).foldl (fun acc x => acc + if a x then 1 else 0) 0
    let rowWeight : (Fin 5 → Bool) → Nat := fun b =>
      if rowNz b = false then 0
      else if rowPop b = 1 then 2
      else if rowPop b = 2 ∧ (List.finRange 5).any
          (fun x => b x && b (xy (x.val + 1))) = true then 2
      else 4
    let dot5 : (Fin 5 → Bool) → (Fin 5 → Bool) → Bool := fun a b =>
      (List.finRange 5).foldl (fun acc x =>
        Bool.xor acc (Bool.and (a x) (b x))) false
    let rowWal : (Fin 5 → Bool) → (Fin 5 → Bool) → Int := fun a b =>
      (List.range 32).foldl (fun acc n =>
        let v : Fin 5 → Bool := fun x => n.testBit x.val
        acc + if dot5 a v = dot5 b
            (fun x => chi (fun t _ _ => v t) x (xy 0) (zcoord 0))
          then (1 : Int) else -1) 0
    let totalW : Nat → (Nat → State) → Nat := fun n O =>
      (List.range n).foldl (fun acc i =>
        acc + (List.finRange 64).foldl (fun acc z =>
          acc + (List.finRange 5).foldl (fun acc y =>
            acc + rowWeight (fun x => O i x y z)) 0) 0) 0
    let isTrail : Nat → (Nat → State) → (Nat → State) → Prop :=
      fun n I O =>
        (∃ x y z, O 0 x y z = true) ∧
        (∀ i, i + 1 < n → ∀ s : State,
          stateDot (O i) s = stateDot (I (i + 1)) (pi (rho (theta s)))) ∧
        (∀ i, i < n → ∀ y z, rowWal (fun x => I i x y z)
          (fun x => O i x y z) ≠ 0)
    ∀ (I O : Nat → State), isTrail 5 I O → 40 ≤ totalW 5 O := by
 intro stateDot rowNz rowPop rowWeight E7 rowWal totalW isTrail I O htr;obtain⟨hlive,hdual,hlat⟩:=htr;have hmain:=L3 I O hlive hdual (fun i hi y z=>by
   have h:=hlat i hi y z;rw[← M8 (fun x=>I i x y z) (fun x=>O i x y z)]
   exact h)
 have htotal:totalW 5 O=2*(s7 (O 0)+s7 (O 1)+s7 (O 2)+s7 (O 3)+s7 (O 4)):=by
  show(List.range 5).foldl (fun acc i=>acc+(fr 64).foldl (fun acc z=>acc+(fr 5).foldl (fun acc y=>acc+rowWeight (fun x=>O i x y z)) 0) 0) 0=_;have hround:∀i:Nat,(fr 64).foldl (fun acc z=>acc+(fr 5).foldl (fun acc y=>acc+rowWeight (fun x=>O i x y z)) 0) 0=2*s7 (O i):=by
   intro i
   calc (fr 64).foldl (fun acc z=>
           acc+(fr 5).foldl (fun acc y=>
             acc+rowWeight (fun x=>O i x y z)) 0) 0
       =(fr 64).foldl (fun acc z=>
           acc+(fr 5).foldl (fun acc y=>
             acc+2*m9 (fun x=>O i x y z)) 0) 0:=by
         apply p6
         intro z _
         apply p6
         intro y _
         exact A6 (fun x=>O i x y z)
     _=2*s7 (O i):=S5 (O i)
  simp only[List.range_succ,List.range_zero,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw[hround 0,hround 1,hround 2,hround 3,hround 4]
  omega
 rw[htotal]
 omega
