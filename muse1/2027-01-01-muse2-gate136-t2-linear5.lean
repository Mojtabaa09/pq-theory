import Dep136
import EthLib.Cryptography.Proofs.Models.KeccakBits

open EthLib.Cryptography.Models.KeccakBits
open B_gate136dep.KeccakLinearTrails

namespace KeccakLinear5
set_option exponentiation.threshold 10000
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def mask320 : Nat := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936575
def maskGe (dz : Nat) : Nat :=
  (List.finRange 5).foldl (fun acc k => acc ||| (((1 <<< 64) - (1 <<< dz)) <<< (64 * k.val))) 0
def maskLt (dz : Nat) : Nat :=
  (List.finRange 5).foldl (fun acc k => acc ||| (((1 <<< dz) - 1) <<< (64 * k.val))) 0
def rotZ (m dz : Nat) : Nat :=
  ((m <<< dz) &&& maskGe dz) ||| ((m >>> (64 - dz)) &&& maskLt dz)
def rotX (m dx : Nat) : Nat := ((m <<< (64 * dx)) ||| (m >>> (64 * (5 - dx)))) &&& mask320
def kList : List (Nat × Nat) := [(0, 0), (0, 62), (0, 60), (0, 59), (0, 56), (0, 52), (0, 51), (0, 50), (0, 49), (0, 47), (0, 45), (0, 44), (0, 41), (0, 37), (0, 36), (0, 35), (0, 34), (0, 32), (0, 30), (0, 29), (0, 26), (0, 22), (0, 21), (0, 20), (0, 19), (0, 17), (0, 15), (0, 14), (0, 11), (0, 7), (0, 6), (0, 5), (0, 4), (0, 2), (0, 1), (4, 61), (4, 60), (4, 59), (4, 58), (4, 56), (4, 54), (4, 53), (4, 50), (4, 46), (4, 45), (4, 44), (4, 43), (4, 41), (4, 39), (4, 38), (4, 35), (4, 31), (4, 30), (4, 29), (4, 28), (4, 26), (4, 24), (4, 23), (4, 20), (4, 16), (4, 15), (4, 14), (4, 13), (4, 11), (4, 9), (4, 8), (4, 5), (3, 63), (3, 62), (3, 59), (3, 55), (3, 54), (3, 53), (3, 52), (3, 50), (3, 48), (3, 47), (3, 44), (3, 40), (3, 39), (3, 38), (3, 37), (3, 35), (3, 33), (3, 32), (3, 29), (3, 25), (3, 24), (3, 23), (3, 22), (3, 20), (3, 18), (3, 17), (3, 14), (3, 10), (3, 9), (3, 8), (3, 7), (3, 5), (3, 3), (3, 2), (3, 1), (2, 0), (2, 63), (2, 62), (2, 61), (2, 59), (2, 57), (2, 56), (2, 53), (2, 49), (2, 48), (2, 47), (2, 46), (2, 44), (2, 42), (2, 41), (2, 38), (2, 34), (2, 33), (2, 32), (2, 31), (2, 29), (2, 27), (2, 26), (2, 23), (2, 19), (2, 18), (2, 17), (2, 16), (2, 14), (2, 12), (2, 11), (2, 8), (2, 4), (2, 3), (2, 2), (1, 62), (1, 58), (1, 57), (1, 56), (1, 55), (1, 53), (1, 51), (1, 50), (1, 47), (1, 43), (1, 42), (1, 41), (1, 40), (1, 38), (1, 36), (1, 35), (1, 32), (1, 28), (1, 27), (1, 26), (1, 25), (1, 23), (1, 21), (1, 20), (1, 17), (1, 13), (1, 12), (1, 11), (1, 10), (1, 8), (1, 6), (1, 5), (1, 2), (1, 1)]
def convK (m : Nat) : Nat := kList.foldl (fun acc p => acc ^^^ rotZ (rotX m p.1) p.2) 0
def kConst (x : Nat) : Nat := [512240550806192553968327185607876738105518523615699435496855516159154345842374987276785070819575, 1676743630419557760805490534947377758795107904240551787988389988997154813661474321952114681703200, 1961937370528630352014813831151734284876865592267191021672227419336189884816835566320718089439150, 598026827831001590105328525527334060625531677196830100643020705625153337003959311004071543920925, 743589712782672240858655866112120017189428055516941332088250584933440011995634028939474040405350].getD x 0
def acol (n : Nat) : Nat :=
  (n ^^^ (n >>> 320) ^^^ (n >>> 640) ^^^ (n >>> 960) ^^^ (n >>> 1280)) &&& mask320
def expand (t : Nat) : Nat := t ||| (t <<< 320) ||| (t <<< 640) ||| (t <<< 960) ||| (t <<< 1280)
def uPack (n : Nat) : Nat :=
  let c := convK (acol n)
  n ^^^ expand (rotX c 4) ^^^ expand (rotZ (rotX c 1) 63)
def laneList : List (Nat × Nat × Nat) := [(0, 0, 0), (1, 1, 10), (2, 62, 20), (3, 28, 5), (4, 27, 15), (5, 36, 16), (6, 44, 1), (7, 6, 11), (8, 55, 21), (9, 20, 6), (10, 3, 7), (11, 10, 17), (12, 43, 2), (13, 25, 12), (14, 39, 22), (15, 41, 23), (16, 45, 8), (17, 15, 18), (18, 21, 3), (19, 8, 13), (20, 18, 14), (21, 2, 24), (22, 61, 9), (23, 56, 19), (24, 14, 4)]
def piRhoP (m : Nat) : Nat := laneList.foldl (fun acc e =>
  let lm := 18446744073709551615 <<< (64 * e.1)
  let t := m &&& lm
  let r := ((t <<< e.2.1) ||| (t >>> (64 - e.2.1))) &&& lm
  acc ^^^ (if e.1 <= e.2.2 then r <<< (64 * (e.2.2 - e.1)) else r >>> (64 * (e.1 - e.2.2)))) 0
def dualP (n : Nat) : Nat := piRhoP (uPack n)
def dualFast (n c : Nat) : Nat :=
  piRhoP (n ^^^ expand (rotX c 4) ^^^ expand (rotZ (rotX c 1) 63))
def maskX0 : Nat :=
  (List.finRange 5).foldl (fun acc y => acc ||| (18446744073709551615 <<< (320 * y.val))) 0
def rowBits (n : Nat) : Nat :=
  (n ||| (n >>> 64) ||| (n >>> 128) ||| (n >>> 192) ||| (n >>> 256)) &&& maskX0
def pc8 (m : Nat) : Nat :=
  let a := m - ((m >>> 1) &&& 85)
  let b := (a &&& 51) + ((a >>> 2) &&& 51)
  (b + (b >>> 4)) &&& 15
def pc64 (n : Nat) : Nat :=
  pc8 (n &&& 255) + pc8 ((n >>> 8) &&& 255) + pc8 ((n >>> 16) &&& 255) +
  pc8 ((n >>> 24) &&& 255) + pc8 ((n >>> 32) &&& 255) + pc8 ((n >>> 40) &&& 255) +
  pc8 ((n >>> 48) &&& 255) + pc8 ((n >>> 56) &&& 255)
def countRows (n : Nat) : Nat :=
  let b := rowBits n
  pc64 (b &&& 18446744073709551615) + pc64 ((b >>> 320) &&& 18446744073709551615) +
  pc64 ((b >>> 640) &&& 18446744073709551615) + pc64 ((b >>> 960) &&& 18446744073709551615) +
  pc64 ((b >>> 1280) &&& 18446744073709551615)
def idxN (x y z : Nat) : Nat := (5 * y + x) * 64 + z
def destN (x y : Nat) : Nat := (2 * x + 3 * y) % 5
def offN (x y : Nat) : Nat :=
  [0,36,3,41,18,1,44,10,45,2,62,6,43,15,61,28,55,25,21,56,27,20,39,8,14].getD (5 * x + y) 0
def bitN (x y z : Nat) : Nat := 1 <<< idxN x y z
def entryN2 (a y z : Nat) (c : Bool) : Nat :=
  bitN a y z ^^^ (if c then bitN ((a + 1) % 5) y z else 0)
def entryC2 (a z : Nat) (c : Bool) : Nat :=
  rotZ (kConst a) z ^^^ (if c then rotZ (kConst ((a + 1) % 5)) z else 0)
def entryN (x y : Nat) (c : Bool) : Nat := entryN2 y (destN x y) (offN x y) c
def entryC (x y : Nat) (c : Bool) : Nat := entryC2 y (offN x y) c
def patPack (q : X → Bool) (y z : Nat) : Nat :=
  (List.finRange 5).foldl (fun acc x => if q x then acc ^^^ bitN x.val y z else acc) 0
def pack (s : State) : Nat :=
  aR.foldl (fun acc p => acc ^^^ patPack (fun x => s x p.1 p.2) p.1.val p.2.val) 0
def shiftS (t : Z) (s : State) : State := fun x y z => s x y (zSub z t)

theorem testBit_foldOr {α : Type} (l : List α) (f : α → Nat) (init i : Nat) :
    (l.foldl (fun acc x => acc ||| f x) init).testBit i =
      (init.testBit i || l.any (fun x => (f x).testBit i)) := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Bool.or_assoc]
theorem testBit_foldXor {α : Type} (l : List α) (f : α → Nat) (init i : Nat) :
    (l.foldl (fun acc x => acc ^^^ f x) init).testBit i =
      xorFold l (fun x => (f x).testBit i) (init.testBit i) := by
  induction l generalizing init with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_xor]
    rfl
theorem foldXor_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) (init : Nat) :
    l.foldl (fun acc x => acc ^^^ f x) init =
      l.foldl (fun acc x => acc ^^^ g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, h hd (List.mem_cons_self ..)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _
theorem foldXor_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc ^^^ f x) init =
      init ^^^ l.foldl (fun acc x => acc ^^^ f x) 0 := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, Nat.xor_zero]
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_xor, ih (init ^^^ f hd), ih (f hd)]
    rw [Nat.xor_assoc]
theorem foldXor_xor {α : Type} (l : List α) (f g : α → Nat) :
    l.foldl (fun acc x => acc ^^^ (f x ^^^ g x)) 0 =
      l.foldl (fun acc x => acc ^^^ f x) 0 ^^^ l.foldl (fun acc x => acc ^^^ g x) 0 := by
  induction l with
  | nil => simp only [List.foldl_nil, Nat.xor_self]
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_xor, foldXor_shift tl _ (f hd ^^^ g hd),
      foldXor_shift tl _ (f hd), foldXor_shift tl _ (g hd), ih]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases (f hd).testBit i <;> cases (g hd).testBit i <;>
      cases (List.foldl (fun acc x => acc ^^^ f x) 0 tl).testBit i <;>
      cases (List.foldl (fun acc x => acc ^^^ g x) 0 tl).testBit i <;> rfl
theorem testBit_one (j : Nat) : (1 : Nat).testBit j = decide (j = 0) := by
  cases j with
  | zero => rfl
  | succ j => simp [Nat.testBit_succ]
theorem testBit_one_shiftLeft (k i : Nat) : (1 <<< k).testBit i = decide (k = i) := by
  rw [Nat.testBit_shiftLeft, testBit_one, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  omega
theorem testBit_mask320 (i : Nat) : mask320.testBit i = decide (i < 320) := by
  have h : mask320 = 2 ^ 320 - 1 := rfl
  rw [h, Nat.testBit_two_pow_sub_one]
theorem testBit_sub_shiftLeft (dz j : Nat) (hdz : dz ≤ 64) :
    ((1 <<< 64) - (1 <<< dz)).testBit j = decide (dz ≤ j ∧ j < 64) := by
  have e1 : (1 <<< 64) = 2 ^ 64 := by simp [Nat.shiftLeft_eq]
  have e2 : (1 <<< dz) = 2 ^ dz := by simp [Nat.shiftLeft_eq]
  have e3 : (2 : Nat) ^ 64 - 2 ^ dz = (2 ^ (64 - dz) - 1) <<< dz := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add,
      show 64 - dz + dz = 64 by omega]
  rw [e1, e2, e3, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : dz ≤ j ∧ j < 64 <;> simp [h] <;> omega
theorem testBit_shiftLeft_sub_one (dz j : Nat) :
    ((1 <<< dz) - 1).testBit j = decide (j < dz) := by
  have e2 : (1 <<< dz) = 2 ^ dz := by simp [Nat.shiftLeft_eq]
  rw [e2, Nat.testBit_two_pow_sub_one]
theorem testBit_maskGe (dz i : Nat) (hdz : dz ≤ 64) :
    (maskGe dz).testBit i = decide (i < 320 ∧ dz ≤ i % 64) := by
  unfold maskGe
  rw [testBit_foldOr]
  simp only [Nat.testBit_shiftLeft, testBit_sub_shiftLeft dz _ hdz,
    Nat.zero_testBit, Bool.false_or]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq,
    Bool.and_eq_true]
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    have hk5 := k.isLt
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨i / 64, by omega⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
theorem testBit_maskLt (dz i : Nat) (hdz : dz ≤ 64) :
    (maskLt dz).testBit i = decide (i < 320 ∧ i % 64 < dz) := by
  unfold maskLt
  rw [testBit_foldOr]
  simp only [Nat.testBit_shiftLeft, testBit_shiftLeft_sub_one,
    Nat.zero_testBit, Bool.false_or]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq,
    Bool.and_eq_true]
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk5 := k.isLt
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨i / 64, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
theorem rotZ_testBit (m dz i : Nat) (hdz : dz ≤ 64) :
    (rotZ m dz).testBit i =
      (decide (i < 320) && m.testBit (i - i % 64 + (i % 64 + 64 - dz) % 64)) := by
  unfold rotZ
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, testBit_maskGe dz i hdz, testBit_maskLt dz i hdz]
  by_cases hi : i < 320
  · by_cases hr : dz ≤ i % 64
    · have e1 : i - dz = i - i % 64 + (i % 64 + 64 - dz) % 64 := by omega
      simp [hi, hr, show i ≥ dz by omega, e1, show ¬ i % 64 < dz by omega]
    · have e1 : 64 - dz + i = i - i % 64 + (i % 64 + 64 - dz) % 64 := by omega
      simp [hi, hr, e1, show i % 64 < dz by omega]
  · simp [hi]
theorem rotX_testBit (m dx i : Nat) (hdx : dx < 5)
    (hm : ∀ j, 320 ≤ j → m.testBit j = false) :
    (rotX m dx).testBit i =
      (decide (i < 320) && m.testBit (64 * ((i / 64 + 5 - dx) % 5) + i % 64)) := by
  unfold rotX
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    testBit_mask320]
  by_cases hi : i < 320
  · by_cases hr : dx ≤ i / 64
    · have e1 : i - 64 * dx = 64 * ((i / 64 + 5 - dx) % 5) + i % 64 := by omega
      have h2 := hm (64 * (5 - dx) + i) (by omega)
      simp [hi, show i ≥ 64 * dx by omega, e1, h2]
    · have e1 : 64 * (5 - dx) + i = 64 * ((i / 64 + 5 - dx) % 5) + i % 64 := by omega
      simp [hi, show ¬ i ≥ 64 * dx by omega, e1]
  · simp [hi]
theorem testBit_eq_false_of_lt (n i : Nat) (h : n < 2 ^ i) : n.testBit i = false := by
  have h0 : n >>> i = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt h
  simp [Nat.testBit, h0]
theorem lt_two_pow_of_testBit_false (k n : Nat)
    (h : ∀ i, k ≤ i → n.testBit i = false) : n < 2 ^ k := by
  refine Classical.byContradiction fun hlt => ?_
  have hn : n ≠ 0 := by
    rintro rfl; simp at hlt
  have hlog : k ≤ n.log2 := by
    by_cases hc : k ≤ n.log2
    · exact hc
    · have := (Nat.log2_lt (k := k) hn).mp (by omega)
      omega
  have h1 : 2 ^ n.log2 ≤ n := by
    by_cases hc : 2 ^ n.log2 ≤ n
    · exact hc
    · have := (Nat.log2_lt (k := n.log2) hn).mpr (by omega)
      omega
  have h2 : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt (k := n.log2 + 1) hn).mp (by omega)
  have h3 : n / 2 ^ n.log2 = 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.pow_succ] at h2; omega
  have h4 : n.testBit n.log2 = true := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h3]
  rw [h n.log2 hlog] at h4
  cases h4
theorem testBit_foldXor0 {α : Type} (l : List α) (f : α → Nat) (i : Nat) :
    (l.foldl (fun acc x => acc ^^^ f x) 0).testBit i =
      xorFold l (fun x => (f x).testBit i) false := by
  rw [testBit_foldXor, Nat.zero_testBit]
theorem kList_bounds : ∀ p ∈ kList, p.1 < 5 ∧ p.2 < 64 := by decide
theorem convK_testBit (m i : Nat) (hm : ∀ j, 320 ≤ j → m.testBit j = false) :
    (convK m).testBit i =
      if i < 320 then xorFold kList (fun p => m.testBit (64 * ((i / 64 + 5 - p.1) % 5) +
        (i % 64 + 64 - p.2) % 64)) false else false := by
  by_cases hi : i < 320
  · simp only [hi, ite_true]
    unfold convK
    rw [testBit_foldXor0]
    apply xorFold_congr
    intro p hp
    have hb := kList_bounds p hp
    rw [rotZ_testBit _ _ _ (by omega : p.2 ≤ 64)]
    simp only [hi, decide_true, Bool.true_and]
    have hj : i - i % 64 + (i % 64 + 64 - p.2) % 64 < 320 := by omega
    rw [rotX_testBit _ _ _ hb.1 hm]
    simp only [hj, decide_true, Bool.true_and]
    have e1 : (i - i % 64 + (i % 64 + 64 - p.2) % 64) / 64 = i / 64 := by omega
    have e2 : (i - i % 64 + (i % 64 + 64 - p.2) % 64) % 64 =
        (i % 64 + 64 - p.2) % 64 := by omega
    rw [e1, e2]
  · simp only [hi, ite_false]
    unfold convK
    rw [testBit_foldXor0]
    have h : xorFold kList (fun p => (rotZ (rotX m p.1) p.2).testBit i) false =
        xorFold kList (fun _ => false) false := by
      apply xorFold_congr
      intro p hp
      have hb := kList_bounds p hp
      rw [rotZ_testBit _ _ _ (by omega : p.2 ≤ 64)]
      simp [hi]
    rw [h, xorFold_false]
theorem convK_support (m : Nat) : ∀ j, 320 ≤ j → (convK m).testBit j = false := by
  intro j hj
  unfold convK
  rw [testBit_foldXor0]
  have h : xorFold kList (fun p => (rotZ (rotX m p.1) p.2).testBit j) false =
      xorFold kList (fun _ => false) false := by
    apply xorFold_congr
    intro p hp
    have hb := kList_bounds p hp
    rw [rotZ_testBit _ _ _ (by omega : p.2 ≤ 64)]
    simp [show ¬ j < 320 by omega]
  rw [h, xorFold_false]
theorem acol_testBit (n i : Nat) (hi : i < 320) :
    (acol n).testBit i = ((((n.testBit i ^^ n.testBit (320 + i)) ^^
      n.testBit (640 + i)) ^^ n.testBit (960 + i)) ^^ n.testBit (1280 + i)) := by
  unfold acol
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    testBit_mask320, hi, decide_true, Bool.and_true]
theorem acol_support (n : Nat) : ∀ j, 320 ≤ j → (acol n).testBit j = false := by
  intro j hj
  unfold acol
  simp [Nat.testBit_and, testBit_mask320, show ¬ j < 320 by omega]
theorem expand_testBit_idx (t : Nat) (ht : ∀ j, 320 ≤ j → t.testBit j = false)
    (x y z : Nat) (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    (expand t).testBit (idxN x y z) = t.testBit (64 * x + z) := by
  have hsup : ∀ j, 320 ≤ j → t.testBit j = false := ht
  rcases y with _ | _ | _ | _ | _ | y
  · have e : idxN x 0 z = 64 * x + z := by unfold idxN; omega
    rw [e]
    simp only [expand, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [show ¬ 320 ≤ 64 * x + z by omega, show ¬ 640 ≤ 64 * x + z by omega,
      show ¬ 960 ≤ 64 * x + z by omega, show ¬ 1280 ≤ 64 * x + z by omega]
  · have e : idxN x 1 z = 320 + (64 * x + z) := by unfold idxN; omega
    rw [e]
    simp only [expand, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [hsup _ (by omega : 320 ≤ 320 + (64 * x + z)),
      show ¬ 640 ≤ 320 + (64 * x + z) by omega,
      show ¬ 960 ≤ 320 + (64 * x + z) by omega,
      show ¬ 1280 ≤ 320 + (64 * x + z) by omega]
  · have e : idxN x 2 z = 640 + (64 * x + z) := by unfold idxN; omega
    rw [e]
    simp only [expand, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [hsup _ (by omega : 320 ≤ 640 + (64 * x + z)),
      hsup _ (by omega : 320 ≤ 640 + (64 * x + z) - 320),
      show ¬ 960 ≤ 640 + (64 * x + z) by omega,
      show ¬ 1280 ≤ 640 + (64 * x + z) by omega]
  · have e : idxN x 3 z = 960 + (64 * x + z) := by unfold idxN; omega
    rw [e]
    simp only [expand, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [hsup _ (by omega : 320 ≤ 960 + (64 * x + z)),
      hsup _ (by omega : 320 ≤ 960 + (64 * x + z) - 320),
      hsup _ (by omega : 320 ≤ 960 + (64 * x + z) - 640),
      show ¬ 1280 ≤ 960 + (64 * x + z) by omega]
  · have e : idxN x 4 z = 1280 + (64 * x + z) := by unfold idxN; omega
    rw [e]
    simp only [expand, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [hsup _ (by omega : 320 ≤ 1280 + (64 * x + z)),
      hsup _ (by omega : 320 ≤ 1280 + (64 * x + z) - 320),
      hsup _ (by omega : 320 ≤ 1280 + (64 * x + z) - 640),
      hsup _ (by omega : 320 ≤ 1280 + (64 * x + z) - 960)]
  · omega
theorem expand_support (t : Nat) (ht : ∀ j, 320 ≤ j → t.testBit j = false) :
    ∀ j, 1600 ≤ j → (expand t).testBit j = false := by
  intro j hj
  simp only [expand, Nat.testBit_or, Nat.testBit_shiftLeft]
  simp [ht j (by omega), ht (j - 320) (by omega), ht (j - 640) (by omega),
    ht (j - 960) (by omega), ht (j - 1280) (by omega)]
theorem laneList_bounds : ∀ e ∈ laneList, e.1 < 25 ∧ e.2.1 < 64 ∧ e.2.2 < 25 := by decide
theorem laneList_nodup : laneList.Nodup := by decide
theorem laneList_mem : ∀ x y : Fin 5,
    (5 * x.val + (x.val + 3 * y.val) % 5, offN ((x.val + 3 * y.val) % 5) x.val,
      5 * y.val + x.val) ∈ laneList := by decide
theorem laneList_unique : ∀ x y : Fin 5, ∀ e ∈ laneList, e.2.2 = 5 * y.val + x.val →
    e = (5 * x.val + (x.val + 3 * y.val) % 5, offN ((x.val + 3 * y.val) % 5) x.val,
      5 * y.val + x.val) := by decide
theorem offN_lt : ∀ x y : Fin 5, offN x.val y.val < 64 := by decide
theorem piRho_term_testBit (L off Lout m x y z : Nat)
    (hoff : off < 64) (_hx : x < 5) (_hy : y < 5) (hz : z < 64) :
    (if L ≤ Lout then
      (((m &&& (18446744073709551615 <<< (64 * L))) <<< off |||
        (m &&& (18446744073709551615 <<< (64 * L))) >>> (64 - off)) &&&
        (18446744073709551615 <<< (64 * L))) <<< (64 * (Lout - L))
     else
      (((m &&& (18446744073709551615 <<< (64 * L))) <<< off |||
        (m &&& (18446744073709551615 <<< (64 * L))) >>> (64 - off)) &&&
        (18446744073709551615 <<< (64 * L))) >>> (64 * (L - Lout))).testBit (idxN x y z) =
    if Lout = 5 * y + x then m.testBit (64 * L + (z + 64 - off) % 64) else false := by
  have hlm : ∀ j, (18446744073709551615 <<< (64 * L)).testBit j =
      decide (64 * L ≤ j ∧ j < 64 * L + 64) := by
    intro j
    have e : (18446744073709551615 : Nat) = 2 ^ 64 - 1 := rfl
    rw [Nat.testBit_shiftLeft, e, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    omega
  have hr_lane : ∀ z' : Nat, z' < 64 →
      ((((m &&& (18446744073709551615 <<< (64 * L))) <<< off |||
        (m &&& (18446744073709551615 <<< (64 * L))) >>> (64 - off)) &&&
        (18446744073709551615 <<< (64 * L)))).testBit (64 * L + z') =
      m.testBit (64 * L + (z' + 64 - off) % 64) := by
    intro z' hz'
    by_cases hcase : off ≤ z'
    · have e1 : 64 * L + z' - off = 64 * L + (z' + 64 - off) % 64 := by omega
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, hlm, e1]
      have hmod : (z' + 64 - off) % 64 < 64 := Nat.mod_lt _ (by decide)
      simp [hmod, hz', show off ≤ 64 * L + z' by omega,
        show ¬ 64 - off + (64 * L + z') < 64 * L + 64 by omega]
    · have e1 : 64 - off + (64 * L + z') = 64 * L + (z' + 64 - off) % 64 := by omega
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, hlm, e1]
      have hmod : (z' + 64 - off) % 64 < 64 := Nat.mod_lt _ (by decide)
      by_cases hL : L = 0
      · subst hL
        simp [hmod, hz', show ¬ off ≤ z' by omega]
      · simp [hmod, hz', show ¬ 64 * L ≤ 64 * L + z' - off by omega]
  have hr_out : ∀ j : Nat, ¬ (64 * L ≤ j ∧ j < 64 * L + 64) →
      ((((m &&& (18446744073709551615 <<< (64 * L))) <<< off |||
        (m &&& (18446744073709551615 <<< (64 * L))) >>> (64 - off)) &&&
        (18446744073709551615 <<< (64 * L)))).testBit j = false := by
    intro j hj
    simp only [Nat.testBit_and, hlm]
    simp [hj]
  have eidx : idxN x y z = 64 * (5 * y + x) + z := by unfold idxN; omega
  by_cases hLout : Lout = 5 * y + x
  · rw [ite_eq_left hLout]
    by_cases hle : L ≤ Lout
    · rw [ite_eq_left hle, eidx, Nat.testBit_shiftLeft]
      have e1 : 64 * (5 * y + x) + z - 64 * (Lout - L) = 64 * L + z := by omega
      simp [show 64 * (5 * y + x) + z ≥ 64 * (Lout - L) by omega, e1, hr_lane z hz]
    · rw [ite_eq_right hle, eidx, Nat.testBit_shiftRight]
      have e1 : 64 * (L - Lout) + (64 * (5 * y + x) + z) = 64 * L + z := by omega
      rw [e1, hr_lane z hz]
  · rw [ite_eq_right hLout]
    by_cases hle : L ≤ Lout
    · rw [ite_eq_left hle, eidx, Nat.testBit_shiftLeft]
      by_cases hge : 64 * (5 * y + x) + z ≥ 64 * (Lout - L)
      · simp only [hge, decide_true, Bool.true_and]
        apply hr_out
        omega
      · simp [hge]
    · rw [ite_eq_right hle, eidx, Nat.testBit_shiftRight]
      apply hr_out
      omega
theorem piRhoP_testBit (m x y z : Nat) (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    (piRhoP m).testBit (idxN x y z) =
      m.testBit (idxN ((x + 3 * y) % 5) x ((z + 64 - offN ((x + 3 * y) % 5) x) % 64)) := by
  unfold piRhoP
  rw [testBit_foldXor0]
  have hmem := laneList_mem ⟨x, hx⟩ ⟨y, hy⟩
  dsimp only at hmem
  rw [xorFold_single laneList laneList_nodup _ hmem]
  · dsimp only
    have hoff := offN_lt ⟨(x + 3 * y) % 5, by omega⟩ ⟨x, hx⟩
    dsimp only at hoff
    rw [piRho_term_testBit _ _ _ m x y z hoff hx hy hz]
    rw [ite_eq_left rfl]
    congr 1
    unfold idxN
    omega
  · intro e he hne
    have hb := laneList_bounds e he
    rcases e with ⟨L, off, Lout⟩
    dsimp only at hb hne
    dsimp only
    rw [piRho_term_testBit L off Lout m x y z hb.2.1 hx hy hz]
    rw [ite_eq_right (show ¬ Lout = 5 * y + x from fun h =>
      hne (laneList_unique ⟨x, hx⟩ ⟨y, hy⟩ (L, off, Lout) he h))]
theorem maskX0_testBit_idx (y z : Nat) (hy : y < 5) (hz : z < 64) :
    maskX0.testBit (idxN 0 y z) = true := by
  unfold maskX0
  rw [testBit_foldOr]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply List.any_eq_true.mpr
  refine ⟨⟨y, hy⟩, List.mem_finRange _, ?_⟩
  have e : (18446744073709551615 : Nat) = 2 ^ 64 - 1 := rfl
  have eidx : idxN 0 y z = 320 * y + z := by unfold idxN; omega
  rw [eidx, Nat.testBit_shiftLeft, e, Nat.testBit_two_pow_sub_one]
  simp [hz]
theorem rowBits_testBit (n y z : Nat) (hy : y < 5) (hz : z < 64) :
    (rowBits n).testBit (idxN 0 y z) =
      ((((n.testBit (idxN 0 y z) || n.testBit (idxN 1 y z)) ||
        n.testBit (idxN 2 y z)) || n.testBit (idxN 3 y z)) ||
        n.testBit (idxN 4 y z)) := by
  unfold rowBits
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    maskX0_testBit_idx y z hy hz, Bool.and_true,
    show 64 + idxN 0 y z = idxN 1 y z from by unfold idxN; omega,
    show 128 + idxN 0 y z = idxN 2 y z from by unfold idxN; omega,
    show 192 + idxN 0 y z = idxN 3 y z from by unfold idxN; omega,
    show 256 + idxN 0 y z = idxN 4 y z from by unfold idxN; omega]
theorem xorFold_cons {α : Type} (a : α) (l : List α) (f : α → Bool) (init : Bool) :
    xorFold (a :: l) f init = xorFold l f (init ^^ f a) := rfl
theorem testBit_foldXorIf {α : Type} (l : List α) (q : α → Bool) (f : α → Nat)
    (init i : Nat) :
    (l.foldl (fun acc x => if q x then acc ^^^ f x else acc) init).testBit i =
      xorFold l (fun x => if q x then (f x).testBit i else false) (init.testBit i) := by
  induction l generalizing init with
  | nil => rfl
  | cons hd tl ih =>
    rw [xorFold_cons]
    cases hq : q hd with
    | false =>
      simp only [List.foldl_cons, hq, Bool.false_eq_true, ite_false, ih, Bool.xor_false]
    | true =>
      simp only [List.foldl_cons, hq, ite_true, ih, Nat.testBit_xor]
theorem idxN_inj {x x' y y' z z' : Nat} (hx : x < 5) (hx' : x' < 5)
    (_hy : y < 5) (_hy' : y' < 5) (hz : z < 64) (hz' : z' < 64)
    (h : idxN x y z = idxN x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  unfold idxN at h
  omega
theorem patPack_testBit (q : X → Bool) (Y Z y z : Nat) (x : X)
    (hY : Y < 5) (hy : y < 5) (hZ : Z < 64) (hz : z < 64) :
    (patPack q Y Z).testBit (idxN x.val y z) =
      if Y = y ∧ Z = z then q x else false := by
  unfold patPack
  rw [testBit_foldXorIf, Nat.zero_testBit]
  by_cases h : Y = y ∧ Z = z
  · rw [ite_eq_left h]
    obtain ⟨rfl, rfl⟩ := h
    rw [xorFold_single _ (List.nodup_finRange 5) _ (List.mem_finRange x)]
    · cases hq : q x with
      | false => simp only [Bool.false_eq_true, ite_false]
      | true =>
        simp only [ite_true, bitN, testBit_one_shiftLeft, decide_true]
    · intro x' _ hne
      cases hq : q x' with
      | false => simp only [Bool.false_eq_true, ite_false]
      | true =>
        simp only [ite_true, bitN, testBit_one_shiftLeft,
          show ¬ idxN x'.val Y Z = idxN x.val Y Z from fun he =>
            hne (Fin.ext (idxN_inj x'.isLt x.isLt hy hy hz hz he).1), decide_false]
  · rw [ite_eq_right h]
    have h2 : xorFold (List.finRange 5)
        (fun x' => if q x' then (bitN x'.val Y Z).testBit (idxN x.val y z) else false)
        false = xorFold (List.finRange 5) (fun _ => false) false := by
      apply xorFold_congr
      intro x' _
      cases hq : q x' with
      | false => simp only [Bool.false_eq_true, ite_false]
      | true =>
        simp only [ite_true, bitN, testBit_one_shiftLeft,
          show ¬ idxN x'.val Y Z = idxN x.val y z from fun he =>
            h ⟨(idxN_inj x'.isLt x.isLt hY hy hZ hz he).2.1,
              (idxN_inj x'.isLt x.isLt hY hy hZ hz he).2.2⟩, decide_false]
    rw [h2, xorFold_false]
theorem pack_testBit_fin (s : State) (x y : X) (z : Z) :
    (pack s).testBit (idxN x.val y.val z.val) = s x y z := by
  unfold pack
  rw [testBit_foldXor0, xorFold_single aR nodup_allRows _ (mem_allRows y z)]
  · show (patPack (fun x' => s x' y z) y.val z.val).testBit (idxN x.val y.val z.val) =
      s x y z
    rw [patPack_testBit _ _ _ _ _ x y.isLt y.isLt z.isLt z.isLt, ite_eq_left ⟨rfl, rfl⟩]
  · intro p _ hne
    show (patPack (fun x' => s x' p.1 p.2) p.1.val p.2.val).testBit
        (idxN x.val y.val z.val) = false
    rw [patPack_testBit _ _ _ _ _ x p.1.isLt y.isLt p.2.isLt z.isLt]
    rw [ite_eq_right (show ¬ (p.1.val = y.val ∧ p.2.val = z.val) from fun h =>
      hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))]
theorem pack_testBit (s : State) (x y z : Nat) (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    (pack s).testBit (idxN x y z) = s (⟨x, hx⟩ : X) (⟨y, hy⟩ : X) (⟨z, hz⟩ : Z) :=
  pack_testBit_fin s ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
theorem patPack_testBit_ge (q : X → Bool) (Y Z i : Nat)
    (hY : Y < 5) (hZ : Z < 64) (hi : 1600 ≤ i) :
    (patPack q Y Z).testBit i = false := by
  unfold patPack
  rw [testBit_foldXorIf, Nat.zero_testBit]
  have h2 : xorFold (List.finRange 5)
      (fun x' => if q x' then (bitN x'.val Y Z).testBit i else false) false =
      xorFold (List.finRange 5) (fun _ => false) false := by
    apply xorFold_congr
    intro x' _
    cases hq : q x' with
    | false => simp only [Bool.false_eq_true, ite_false]
    | true =>
      simp only [ite_true, bitN, testBit_one_shiftLeft,
        show ¬ idxN x'.val Y Z = i from fun he => by
          have hx := x'.isLt; unfold idxN at he; omega, decide_false]
  rw [h2, xorFold_false]
theorem pack_support (s : State) : ∀ j, 1600 ≤ j → (pack s).testBit j = false := by
  intro j hj
  unfold pack
  rw [testBit_foldXor0]
  have h2 : xorFold aR (fun p => (patPack (fun x => s x p.1 p.2) p.1.val p.2.val).testBit j)
      false = xorFold aR (fun _ => false) false := by
    apply xorFold_congr
    intro p _
    exact patPack_testBit_ge _ _ _ _ p.1.isLt p.2.isLt hj
  rw [h2, xorFold_false]
theorem pack_lt (s : State) : pack s < 2 ^ 1600 :=
  lt_two_pow_of_testBit_false 1600 _ (pack_support s)
theorem pack_of_testBit (n : Nat) (hn : n < 2 ^ 1600) :
    pack (fun x y z => n.testBit (idxN x.val y.val z.val)) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 1600
  · have hx : (i / 64) % 5 < 5 := Nat.mod_lt _ (by decide)
    have hy : (i / 64) / 5 < 5 := by omega
    have hz : i % 64 < 64 := Nat.mod_lt _ (by decide)
    have e : idxN ((i / 64) % 5) ((i / 64) / 5) (i % 64) = i := by
      unfold idxN; omega
    rw [← e]
    exact pack_testBit_fin _ ⟨(i / 64) % 5, hx⟩ ⟨(i / 64) / 5, hy⟩ ⟨i % 64, hz⟩
  · rw [pack_support _ i (by omega),
      testBit_eq_false_of_lt n i (Nat.lt_of_lt_of_le hn
        (Nat.pow_le_pow_right (by decide) (by omega)))]
theorem pc8_correct : ∀ m : Fin 256,
    pc8 m.val = (List.finRange 8).foldl (fun acc i => acc + b2n (m.val.testBit i.val)) 0 := by
  decide
theorem sum8_eq (f : Fin 8 → Nat) :
    (List.finRange 8).foldl (fun acc i => acc + f i) 0 =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [List.finRange]
theorem fold_flatMap_add {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    (l.flatMap f).foldl (fun acc x => acc + g x) 0 =
      l.foldl (fun acc y => acc + (f y).foldl (fun acc x => acc + g x) 0) 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.flatMap_cons, List.foldl_append, fa_sh _ _ ((f hd).foldl (fun acc x => acc + g x) 0),
      ih, List.foldl_cons, Nat.zero_add, fa_sh _ _ ((f hd).foldl (fun acc x => acc + g x) 0)]
theorem pc64_eq (n : Nat) :
    pc64 n = sum64 (fun z => b2n (n.testBit z.val)) := by
  have h64 : List.finRange 64 = (List.finRange 8).flatMap
      (fun j => (List.finRange 8).map fun i =>
        ⟨8 * j.val + i.val, by have h1 := j.isLt; have h2 := i.isLt; omega⟩) := by
    decide
  have hinner : ∀ j : Fin 8,
      ((List.finRange 8).map fun i =>
        (⟨8 * j.val + i.val, by have h1 := j.isLt; have h2 := i.isLt; omega⟩ : Fin 64)).foldl
        (fun acc z => acc + b2n (n.testBit z.val)) 0 =
      pc8 ((n >>> (8 * j.val)) &&& 255) := by
    intro j
    rw [List.foldl_map]
    have hbyte := pc8_correct ⟨(n >>> (8 * j.val)) &&& 255, by
      have h := Nat.and_le_right (n := n >>> (8 * j.val)) (m := 255); omega⟩
    dsimp only at hbyte
    rw [hbyte]
    apply fa_cg
    intro i _
    congr 1
    have e255 : (255 : Nat) = 2 ^ 8 - 1 := rfl
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, e255,
      Nat.testBit_two_pow_sub_one, i.isLt, decide_true, Bool.and_true]
  have hsum64 : sum64 (fun z => b2n (n.testBit z.val)) =
      (List.finRange 64).foldl (fun acc z => acc + b2n (n.testBit z.val)) 0 := rfl
  unfold pc64
  rw [hsum64, h64, fold_flatMap_add, sum8_eq]
  simp only [hinner]
  rfl
theorem countRows_pack (s : State) : countRows (pack s) = nR s := by
  have hchunk : ∀ (y : Nat) (hy : y < 5),
      pc64 (((rowBits (pack s)) >>> (320 * y)) &&& 18446744073709551615) =
        sum64 (fun z => b2n (rA s ⟨y, hy⟩ z)) := by
    intro y hy
    rw [pc64_eq]
    apply sum64_congr
    intro z
    congr 1
    have e64 : (18446744073709551615 : Nat) = 2 ^ 64 - 1 := rfl
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, e64,
      Nat.testBit_two_pow_sub_one, z.isLt, decide_true, Bool.and_true,
      show 320 * y + z.val = idxN 0 y z.val from by unfold idxN; omega,
      rowBits_testBit _ _ _ hy z.isLt,
      pack_testBit s 0 y z.val (by decide) hy z.isLt,
      pack_testBit s 1 y z.val (by decide) hy z.isLt,
      pack_testBit s 2 y z.val (by decide) hy z.isLt,
      pack_testBit s 3 y z.val (by decide) hy z.isLt,
      pack_testBit s 4 y z.val (by decide) hy z.isLt]
    rfl
  have h0 := hchunk 0 (by decide)
  have h1 := hchunk 1 (by decide)
  have h2 := hchunk 2 (by decide)
  have h3 := hchunk 3 (by decide)
  have h4 := hchunk 4 (by decide)
  show pc64 (((rowBits (pack s)) >>> (320 * 0)) &&& 18446744073709551615) +
      pc64 (((rowBits (pack s)) >>> (320 * 1)) &&& 18446744073709551615) +
      pc64 (((rowBits (pack s)) >>> (320 * 2)) &&& 18446744073709551615) +
      pc64 (((rowBits (pack s)) >>> (320 * 3)) &&& 18446744073709551615) +
      pc64 (((rowBits (pack s)) >>> (320 * 4)) &&& 18446744073709551615) = nR s
  rw [h0, h1, h2, h3, h4]
  change _ = sum64 (fun z => sR s z)
  rw [show (fun z => sR s z) = (fun z => sum5 (fun y => b2n (rA s y z))) from rfl]
  simp only [sum5_eq, sum64_add]
def Sup (m : Nat) : Prop := ∀ j, 320 ≤ j → m.testBit j = false
def sOp (c : Nat) : Nat := rotX c 4 ^^^ rotZ (rotX c 1) 63
theorem sup_xor {a b : Nat} (ha : Sup a) (hb : Sup b) : Sup (a ^^^ b) := by
  intro j hj; rw [Nat.testBit_xor, ha j hj, hb j hj]; rfl
theorem sup_rotZ (m dz : Nat) (hdz : dz ≤ 64) : Sup (rotZ m dz) := by
  intro j hj; rw [rotZ_testBit _ _ _ hdz]; simp [show ¬ j < 320 by omega]
theorem sup_rotX {m dx : Nat} (hm : Sup m) (hdx : dx < 5) : Sup (rotX m dx) := by
  intro j hj; rw [rotX_testBit _ _ _ hdx hm]; simp [show ¬ j < 320 by omega]
theorem sup_sOp {c : Nat} (hc : Sup c) : Sup (sOp c) :=
  sup_xor (sup_rotX hc (by decide)) (sup_rotZ _ _ (by decide))
theorem rotZ_xor (a b dz : Nat) (hdz : dz ≤ 64) :
    rotZ (a ^^^ b) dz = rotZ a dz ^^^ rotZ b dz := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, rotZ_testBit _ _ _ hdz]
  cases decide (i < 320) <;> simp
theorem rotX_xor {a b dx : Nat} (ha : Sup a) (hb : Sup b) (hdx : dx < 5) :
    rotX (a ^^^ b) dx = rotX a dx ^^^ rotX b dx := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, rotX_testBit _ _ _ hdx ha, rotX_testBit _ _ _ hdx hb,
    rotX_testBit _ _ _ hdx (sup_xor ha hb)]
  cases decide (i < 320) <;> simp
theorem convK_xor {a b : Nat} (ha : Sup a) (hb : Sup b) :
    convK (a ^^^ b) = convK a ^^^ convK b := by
  unfold convK
  rw [← foldXor_xor]
  apply foldXor_congr
  intro p hp
  have hb2 := kList_bounds p hp
  rw [rotX_xor ha hb hb2.1, rotZ_xor _ _ _ (by omega)]
theorem acol_xor (a b : Nat) : acol (a ^^^ b) = acol a ^^^ acol b := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 320
  · simp only [acol_testBit _ _ hi, Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;>
      cases a.testBit (320 + i) <;> cases b.testBit (320 + i) <;>
      cases a.testBit (640 + i) <;> cases b.testBit (640 + i) <;>
      cases a.testBit (960 + i) <;> cases b.testBit (960 + i) <;>
      cases a.testBit (1280 + i) <;> cases b.testBit (1280 + i) <;> rfl
  · rw [acol_support _ i (by omega), Nat.testBit_xor, acol_support _ i (by omega),
      acol_support _ i (by omega)]; rfl
theorem sOp_xor {a b : Nat} (ha : Sup a) (hb : Sup b) :
    sOp (a ^^^ b) = sOp a ^^^ sOp b := by
  unfold sOp
  rw [rotX_xor ha hb (by decide), rotX_xor ha hb (by decide),
    rotZ_xor _ _ _ (by decide)]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases (rotX a 4).testBit i <;> cases (rotX b 4).testBit i <;>
    cases (rotZ (rotX a 1) 63).testBit i <;>
    cases (rotZ (rotX b 1) 63).testBit i <;> rfl
theorem rotX_rotZ {m dx dz : Nat} (hm : Sup m) (hdx : dx < 5) (hdz : dz ≤ 64) :
    rotX (rotZ m dz) dx = rotZ (rotX m dx) dz := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 320
  · rw [rotX_testBit _ _ _ hdx (sup_rotZ m dz hdz), rotZ_testBit _ _ _ hdz,
      rotZ_testBit _ _ _ hdz, rotX_testBit _ _ _ hdx hm]
    simp only [hi, show 64 * ((i / 64 + 5 - dx) % 5) + i % 64 < 320 by omega,
      show i - i % 64 + (i % 64 + 64 - dz) % 64 < 320 by omega,
      decide_true, Bool.true_and]
    congr 1; omega
  · rw [sup_rotX (sup_rotZ m dz hdz) hdx i (by omega),
      sup_rotZ _ _ hdz i (by omega)]
theorem rotZ_rotZ (m dz1 dz2 : Nat) (h1 : dz1 < 64) (h2 : dz2 < 64) :
    rotZ (rotZ m dz1) dz2 = rotZ m ((dz1 + dz2) % 64) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [rotZ_testBit _ _ _ (by omega : dz2 ≤ 64), rotZ_testBit _ _ _ (by omega : dz1 ≤ 64),
    rotZ_testBit _ _ _ (by omega : (dz1 + dz2) % 64 ≤ 64)]
  by_cases hi : i < 320
  · simp only [hi, show i - i % 64 + (i % 64 + 64 - dz2) % 64 < 320 by omega,
      decide_true, Bool.true_and]
    congr 1; omega
  · simp [hi]
theorem convK_rotZ {m dz : Nat} (hm : Sup m) (hdz : dz < 64) :
    convK (rotZ m dz) = rotZ (convK m) dz := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 320
  · rw [convK_testBit _ _ (sup_rotZ m dz (by omega)), rotZ_testBit _ _ _ (by omega),
      convK_testBit _ _ hm]
    simp only [hi, show i - i % 64 + (i % 64 + 64 - dz) % 64 < 320 by omega,
      decide_true, Bool.true_and, ite_true]
    apply xorFold_congr
    intro p hp
    have hb := kList_bounds p hp
    rw [rotZ_testBit _ _ _ (by omega : dz ≤ 64)]
    simp only [show 64 * ((i / 64 + 5 - p.1) % 5) + (i % 64 + 64 - p.2) % 64 < 320 by omega,
      decide_true, Bool.true_and]
    congr 1; omega
  · rw [convK_support _ i (by omega), sup_rotZ _ _ (by omega) i (by omega)]
theorem sOp_rotZ {c dz : Nat} (hc : Sup c) (hdz : dz < 64) :
    sOp (rotZ c dz) = rotZ (sOp c) dz := by
  unfold sOp
  rw [rotX_rotZ hc (by decide) (by omega), rotX_rotZ hc (by decide) (by omega),
    rotZ_rotZ _ dz 63 hdz (by decide), rotZ_xor _ _ _ (by omega),
    rotZ_rotZ _ 63 dz (by decide) hdz, show (63 + dz) % 64 = (dz + 63) % 64 by omega]
theorem sup_one {k : Nat} (hk : k < 320) : Sup (1 <<< k) := by
  intro j hj; rw [testBit_one_shiftLeft]; simp only [show ¬ k = j by omega, decide_false]
theorem rotZ_single {x z : Nat} (hx : x < 5) (hz : z < 64) :
    rotZ (1 <<< (64 * x)) z = 1 <<< (64 * x + z) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [rotZ_testBit _ _ _ (by omega), testBit_one_shiftLeft, testBit_one_shiftLeft]
  by_cases hi : i < 320
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h : 64 * x + z = i
    · subst h
      rw [show (64 * x + z) - (64 * x + z) % 64 +
        ((64 * x + z) % 64 + 64 - z) % 64 = 64 * x by omega]
      simp only [decide_true]
    · simp only [show ¬ 64 * x = i - i % 64 + (i % 64 + 64 - z) % 64 by omega,
        h, decide_false]
  · simp only [hi, decide_false, Bool.false_and,
      show ¬ 64 * x + z = i by omega]
theorem rotX_zero (dx : Nat) : rotX 0 dx = 0 := by unfold rotX; simp
theorem rotZ_zero (dz : Nat) : rotZ 0 dz = 0 := by unfold rotZ; simp
theorem convK_zero : convK 0 = 0 := by
  have h : ∀ l : List (Nat × Nat),
      l.foldl (fun acc p => acc ^^^ rotZ (rotX 0 p.1) p.2) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      show tl.foldl (fun acc p => acc ^^^ rotZ (rotX 0 p.1) p.2)
        (0 ^^^ rotZ (rotX 0 hd.1) hd.2) = 0
      rw [rotX_zero, rotZ_zero]
      exact ih
  exact h kList
theorem sOp_zero : sOp 0 = 0 := by unfold sOp; rw [rotX_zero, rotX_zero, rotZ_zero]; rfl
theorem foldIf_congr {α : Type} (l : List α) (q : α → Bool) (g h : α → Nat)
    (init : Nat) (he : ∀ a ∈ l, g a = h a) :
    l.foldl (fun acc a => if q a then acc ^^^ g a else acc) init =
      l.foldl (fun acc a => if q a then acc ^^^ h a else acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, he hd (List.mem_cons_self ..)]
    exact ih _ (fun a ha => he a (List.mem_cons_of_mem _ ha))
theorem lin_id (F : Nat → Nat) (h0 : F 0 = 0)
    (hx : ∀ a b, Sup a → Sup b → F (a ^^^ b) = F a ^^^ F b)
    (hr : ∀ m dz, Sup m → dz < 64 → F (rotZ m dz) = rotZ (F m) dz)
    (hb : ∀ x, x < 5 → F (1 <<< (64 * x)) = 1 <<< (64 * x))
    (m : Nat) (hm : Sup m) : F m = m := by
  have hfold : ∀ {α : Type} (l : List α) (q : α → Bool) (g : α → Nat) (init : Nat),
      Sup init → (∀ a ∈ l, Sup (g a)) →
      F (l.foldl (fun acc a => if q a then acc ^^^ g a else acc) init) =
        l.foldl (fun acc a => if q a then acc ^^^ F (g a) else acc) (F init) := by
    intro α l
    induction l with
    | nil => intro q g init _ _; rfl
    | cons hd tl ih =>
      intro q g init hinit hg
      simp only [List.foldl_cons]
      cases hq : q hd with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ih q g init hinit (fun a ha => hg a (List.mem_cons_of_mem _ ha))
      | true =>
        simp only [ite_true]
        rw [ih q g (init ^^^ g hd)
          (sup_xor hinit (hg hd (List.mem_cons_self ..)))
          (fun a ha => hg a (List.mem_cons_of_mem _ ha)),
          hx init (g hd) hinit (hg hd (List.mem_cons_self ..))]
  have hdecomp : m = (List.finRange 320).foldl
      (fun acc k => if m.testBit k.val then acc ^^^ (1 <<< k.val) else acc) 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_foldXorIf, Nat.zero_testBit]
    by_cases hi : i < 320
    · rw [xorFold_single _ (List.nodup_finRange 320) _ (List.mem_finRange ⟨i, hi⟩)]
      · show m.testBit i = (if m.testBit i then (1 <<< i).testBit i else false)
        cases h : m.testBit i with
        | false => simp only [Bool.false_eq_true, ite_false]
        | true => simp only [ite_true, testBit_one_shiftLeft, decide_true]
      · intro k _ hne
        show (if m.testBit k.val then (1 <<< k.val).testBit i else false) = false
        cases h : m.testBit k.val with
        | false => simp only [Bool.false_eq_true, ite_false]
        | true =>
          simp only [ite_true, testBit_one_shiftLeft,
            show ¬ k.val = i from fun he => hne (Fin.ext he), decide_false]
    · rw [hm i (by omega)]
      have h2 : xorFold (List.finRange 320)
          (fun k => if m.testBit k.val then (1 <<< k.val).testBit i else false) false =
          xorFold (List.finRange 320) (fun _ => false) false := by
        apply xorFold_congr
        intro k _
        cases h : m.testBit k.val with
        | false => simp only [Bool.false_eq_true, ite_false]
        | true =>
          simp only [ite_true, testBit_one_shiftLeft,
            show ¬ k.val = i by have hk := k.isLt; omega, decide_false]
      rw [h2, xorFold_false]
  have hsingle : ∀ k, k < 320 → F (1 <<< k) = 1 <<< k := by
    intro k hk
    have e : (1 <<< k) = rotZ (1 <<< (64 * (k / 64))) (k % 64) := by
      rw [rotZ_single (by omega) (Nat.mod_lt _ (by decide)),
        show 64 * (k / 64) + k % 64 = k by omega]
    rw [e, hr _ _ (sup_one (by omega)) (Nat.mod_lt _ (by decide)), hb _ (by omega)]
  calc F m = F ((List.finRange 320).foldl
        (fun acc k => if m.testBit k.val then acc ^^^ (1 <<< k.val) else acc) 0) :=
        congrArg F hdecomp
    _ = (List.finRange 320).foldl
        (fun acc k => if m.testBit k.val then acc ^^^ F (1 <<< k.val) else acc) (F 0) :=
        hfold _ _ _ _ (fun j _ => Nat.zero_testBit j)
          (fun k hk => sup_one (by have := k.isLt; omega))
    _ = (List.finRange 320).foldl
        (fun acc k => if m.testBit k.val then acc ^^^ (1 <<< k.val) else acc) 0 := by
        rw [h0]
        exact foldIf_congr _ _ _ _ _
          (fun k hk => hsingle k.val (by have := k.isLt; omega))
    _ = m := hdecomp.symm
theorem kConst_eq (x : Nat) (hx : x < 5) : kConst x = convK (1 <<< (64 * x)) := by
  rcases x with _ | _ | _ | _ | _ | x <;> first | decide +kernel | omega
theorem convK_one {a z : Nat} (ha : a < 5) (hz : z < 64) :
    convK (1 <<< (64 * a + z)) = rotZ (kConst a) z := by
  rw [← rotZ_single ha hz, convK_rotZ (sup_one (by omega)) hz, kConst_eq a ha]
theorem rotX_one {x dx : Nat} (hx : x < 5) (hdx : dx < 5) :
    rotX (1 <<< (64 * x)) dx = 1 <<< (64 * ((x + dx) % 5)) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [rotX_testBit _ _ _ hdx (sup_one (by omega)), testBit_one_shiftLeft,
    testBit_one_shiftLeft]
  by_cases hi : i < 320
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h : i = 64 * ((x + dx) % 5)
    · subst h
      simp only [show 64 * x = 64 * (((64 * ((x + dx) % 5)) / 64 + 5 - dx) % 5) +
        (64 * ((x + dx) % 5)) % 64 by omega, decide_true]
    · simp only [show ¬ 64 * x = 64 * ((i / 64 + 5 - dx) % 5) + i % 64 by omega,
        show ¬ 64 * ((x + dx) % 5) = i by omega, decide_false]
  · simp only [hi, decide_false, Bool.false_and,
      show ¬ 64 * ((x + dx) % 5) = i by omega]
theorem f_id (m : Nat) (hm : Sup m) : convK m ^^^ sOp (convK m) = m := by
  apply lin_id (fun m => convK m ^^^ sOp (convK m)) _ _ _ _ m hm
  · rw [convK_zero, sOp_zero]; rfl
  · intro a b ha hb
    rw [convK_xor ha hb, sOp_xor (convK_support a) (convK_support b)]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases (convK a).testBit i <;> cases (convK b).testBit i <;>
      cases (sOp (convK a)).testBit i <;> cases (sOp (convK b)).testBit i <;> rfl
  · intro m dz hm hdz
    rw [convK_rotZ hm hdz, sOp_rotZ (convK_support m) hdz, rotZ_xor _ _ _ (by omega)]
  · intro x hx
    rw [← kConst_eq x hx]
    rcases x with _ | _ | _ | _ | _ | x <;> first | decide +kernel | omega
theorem g_id (m : Nat) (hm : Sup m) : convK (m ^^^ sOp m) = m := by
  apply lin_id (fun m => convK (m ^^^ sOp m)) _ _ _ _ m hm
  · rw [sOp_zero]; exact convK_zero
  · intro a b ha hb
    rw [sOp_xor ha hb]
    have e : (a ^^^ b) ^^^ (sOp a ^^^ sOp b) = (a ^^^ sOp a) ^^^ (b ^^^ sOp b) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]
      cases a.testBit i <;> cases b.testBit i <;>
        cases (sOp a).testBit i <;> cases (sOp b).testBit i <;> rfl
    rw [e, convK_xor (sup_xor ha (sup_sOp ha)) (sup_xor hb (sup_sOp hb))]
  · intro m dz hm hdz
    rw [sOp_rotZ hm hdz, ← rotZ_xor _ _ _ (by omega),
      convK_rotZ (sup_xor hm (sup_sOp hm)) hdz]
  · intro x hx
    unfold sOp
    rw [rotX_one hx (by decide), rotX_one hx (by decide),
      rotZ_single (Nat.mod_lt _ (by decide)) (by decide),
      convK_xor (sup_one (by omega)) (sup_xor (sup_one (by omega)) (sup_one (by omega))),
      convK_xor (sup_one (by omega)) (sup_one (by omega)),
      ← kConst_eq x hx, ← kConst_eq ((x + 4) % 5) (Nat.mod_lt _ (by decide)),
      convK_one (Nat.mod_lt _ (by decide)) (by decide)]
    rcases x with _ | _ | _ | _ | _ | x <;> first | decide +kernel | omega
theorem acol_bitN {x y z : Nat} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    acol (bitN x y z) = 1 <<< (64 * x + z) := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 320
  · rw [acol_testBit _ _ hi]
    by_cases h : i = 64 * x + z
    · subst h
      rcases y with _ | _ | _ | _ | _ | y
      · simp only [bitN, testBit_one_shiftLeft, show idxN x 0 z = 64 * x + z by unfold idxN; omega]
        simp only [show ¬ 64 * x + z = 320 + (64 * x + z) by omega, show ¬ 64 * x + z = 640 + (64 * x + z) by omega, show ¬ 64 * x + z = 960 + (64 * x + z) by omega, show ¬ 64 * x + z = 1280 + (64 * x + z) by omega, decide_false, Bool.xor_false]
      · simp only [bitN, testBit_one_shiftLeft, show idxN x 1 z = 320 + (64 * x + z) by unfold idxN; omega]
        simp only [show ¬ 320 + (64 * x + z) = 64 * x + z by omega, show ¬ 320 + (64 * x + z) = 640 + (64 * x + z) by omega, show ¬ 320 + (64 * x + z) = 960 + (64 * x + z) by omega, show ¬ 320 + (64 * x + z) = 1280 + (64 * x + z) by omega, decide_false, Bool.false_xor, Bool.xor_false]
      · simp only [bitN, testBit_one_shiftLeft, show idxN x 2 z = 640 + (64 * x + z) by unfold idxN; omega]
        simp only [show ¬ 640 + (64 * x + z) = 64 * x + z by omega, show ¬ 640 + (64 * x + z) = 320 + (64 * x + z) by omega, show ¬ 640 + (64 * x + z) = 960 + (64 * x + z) by omega, show ¬ 640 + (64 * x + z) = 1280 + (64 * x + z) by omega, decide_false, Bool.false_xor, Bool.xor_false]
      · simp only [bitN, testBit_one_shiftLeft, show idxN x 3 z = 960 + (64 * x + z) by unfold idxN; omega]
        simp only [show ¬ 960 + (64 * x + z) = 64 * x + z by omega, show ¬ 960 + (64 * x + z) = 320 + (64 * x + z) by omega, show ¬ 960 + (64 * x + z) = 640 + (64 * x + z) by omega, show ¬ 960 + (64 * x + z) = 1280 + (64 * x + z) by omega, decide_false, Bool.false_xor, Bool.xor_false]
      · simp only [bitN, testBit_one_shiftLeft, show idxN x 4 z = 1280 + (64 * x + z) by unfold idxN; omega]
        simp only [show ¬ 1280 + (64 * x + z) = 64 * x + z by omega, show ¬ 1280 + (64 * x + z) = 320 + (64 * x + z) by omega, show ¬ 1280 + (64 * x + z) = 640 + (64 * x + z) by omega, show ¬ 1280 + (64 * x + z) = 960 + (64 * x + z) by omega, decide_false, Bool.false_xor, Bool.xor_false]
      · omega
    · simp only [bitN, testBit_one_shiftLeft,
        show ¬ idxN x y z = i by unfold idxN at *; omega,
        show ¬ idxN x y z = 320 + i by unfold idxN at *; omega,
        show ¬ idxN x y z = 640 + i by unfold idxN at *; omega,
        show ¬ idxN x y z = 960 + i by unfold idxN at *; omega,
        show ¬ idxN x y z = 1280 + i by unfold idxN at *; omega,
        show ¬ 64 * x + z = i by omega, decide_false, Bool.false_xor]
  · rw [acol_support _ i (by omega), testBit_one_shiftLeft]
    simp [show ¬ 64 * x + z = i by omega]
theorem convK_acol_xor (a b : Nat) :
    convK (acol (a ^^^ b)) = convK (acol a) ^^^ convK (acol b) := by
  rw [acol_xor, convK_xor (acol_support a) (acol_support b)]
theorem convK_acol_bitN {x y z : Nat} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    convK (acol (bitN x y z)) = rotZ (kConst x) z := by
  rw [acol_bitN hx hy hz, ← rotZ_single hx hz,
    convK_rotZ (sup_one (by omega)) hz, kConst_eq x hx]
theorem convK_acol_entry2 {a y z : Nat} (c : Bool) (ha : a < 5) (hy : y < 5)
    (hz : z < 64) : convK (acol (entryN2 a y z c)) = entryC2 a z c := by
  unfold entryN2 entryC2
  cases c with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.xor_zero]
    exact convK_acol_bitN ha hy hz
  | true =>
    simp only [ite_true]
    rw [convK_acol_xor, convK_acol_bitN ha hy hz,
      convK_acol_bitN (Nat.mod_lt _ (by decide)) hy hz]
theorem offN_lt_nat {x y : Nat} (hx : x < 5) (hy : y < 5) : offN x y < 64 := by
  have h := offN_lt ⟨x, hx⟩ ⟨y, hy⟩; dsimp only at h; exact h
theorem convK_acol_entry {x y : Nat} (c : Bool) (hx : x < 5) (hy : y < 5) :
    convK (acol (entryN x y c)) = entryC x y c :=
  convK_acol_entry2 c hy (Nat.mod_lt _ (by decide)) (offN_lt_nat hx hy)
theorem acol_expand {t : Nat} (ht : Sup t) : acol (expand t) = t := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 320
  · rw [acol_testBit _ _ hi]
    have hx : i / 64 < 5 := by omega
    have hz : i % 64 < 64 := Nat.mod_lt _ (by decide)
    have h0 : (expand t).testBit i = t.testBit i := by
      have h := expand_testBit_idx t ht (i / 64) 0 (i % 64) hx (by decide) hz
      rwa [show idxN (i / 64) 0 (i % 64) = i by unfold idxN; omega,
        show 64 * (i / 64) + i % 64 = i by omega] at h
    have h1 : (expand t).testBit (320 + i) = t.testBit i := by
      have h := expand_testBit_idx t ht (i / 64) 1 (i % 64) hx (by decide) hz
      rwa [show idxN (i / 64) 1 (i % 64) = 320 + i by unfold idxN; omega,
        show 64 * (i / 64) + i % 64 = i by omega] at h
    have h2 : (expand t).testBit (640 + i) = t.testBit i := by
      have h := expand_testBit_idx t ht (i / 64) 2 (i % 64) hx (by decide) hz
      rwa [show idxN (i / 64) 2 (i % 64) = 640 + i by unfold idxN; omega,
        show 64 * (i / 64) + i % 64 = i by omega] at h
    have h3 : (expand t).testBit (960 + i) = t.testBit i := by
      have h := expand_testBit_idx t ht (i / 64) 3 (i % 64) hx (by decide) hz
      rwa [show idxN (i / 64) 3 (i % 64) = 960 + i by unfold idxN; omega,
        show 64 * (i / 64) + i % 64 = i by omega] at h
    have h4 : (expand t).testBit (1280 + i) = t.testBit i := by
      have h := expand_testBit_idx t ht (i / 64) 4 (i % 64) hx (by decide) hz
      rwa [show idxN (i / 64) 4 (i % 64) = 1280 + i by unfold idxN; omega,
        show 64 * (i / 64) + i % 64 = i by omega] at h
    rw [h0, h1, h2, h3, h4]
    cases t.testBit i <;> rfl
  · rw [acol_support _ i (by omega), ht i (by omega)]
theorem acol_uPack_aux (n c : Nat) (hc : c = convK (acol n)) :
    acol (n ^^^ expand (rotX c 4) ^^^ expand (rotZ (rotX c 1) 63)) = c := by
  have hcSup : Sup c := by rw [hc]; exact convK_support (acol n)
  rw [acol_xor, acol_xor, acol_expand (sup_rotX hcSup (by decide)),
    acol_expand (sup_rotZ _ _ (by decide))]
  have hF := f_id (acol n) (acol_support n)
  rw [← hc] at hF
  unfold sOp at hF
  rw [← hF]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases c.testBit i <;> cases (rotX c 4).testBit i <;>
    cases (rotZ (rotX c 1) 63).testBit i <;> rfl
theorem acol_uPack (n : Nat) : acol (uPack n) = convK (acol n) :=
  acol_uPack_aux n (convK (acol n)) rfl
theorem dualP_eq_dualFast (n : Nat) : dualP n = dualFast n (convK (acol n)) := rfl
theorem offN_eq_off : ∀ a b : Fin 5, offN a.val b.val = (off a b).val := by decide
theorem column_eq_acol (s : State) (X : X) (z : Z) :
    column s X z = (acol (pack s)).testBit (64 * X.val + z.val) := by
  rw [acol_testBit _ _ (by have h1 := X.isLt; have h2 := z.isLt; omega)]
  have h0 : (pack s).testBit (64 * X.val + z.val) = s X 0 z := by
    have h := pack_testBit_fin s X 0 z
    rwa [show idxN X.val (0 : Fin 5).val z.val = 64 * X.val + z.val by unfold idxN; omega] at h
  have h1 : (pack s).testBit (320 + (64 * X.val + z.val)) = s X 1 z := by
    have h := pack_testBit_fin s X 1 z
    rwa [show idxN X.val (1 : Fin 5).val z.val = 320 + (64 * X.val + z.val) by unfold idxN; omega] at h
  have h2 : (pack s).testBit (640 + (64 * X.val + z.val)) = s X 2 z := by
    have h := pack_testBit_fin s X 2 z
    rwa [show idxN X.val (2 : Fin 5).val z.val = 640 + (64 * X.val + z.val) by unfold idxN; omega] at h
  have h3 : (pack s).testBit (960 + (64 * X.val + z.val)) = s X 3 z := by
    have h := pack_testBit_fin s X 3 z
    rwa [show idxN X.val (3 : Fin 5).val z.val = 960 + (64 * X.val + z.val) by unfold idxN; omega] at h
  have h4 : (pack s).testBit (1280 + (64 * X.val + z.val)) = s X 4 z := by
    have h := pack_testBit_fin s X 4 z
    rwa [show idxN X.val (4 : Fin 5).val z.val = 1280 + (64 * X.val + z.val) by unfold idxN; omega] at h
  rw [h0, h1, h2, h3, h4]
  rfl
theorem uPack_testBit_idx (n x y z : Nat) (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    (uPack n).testBit (idxN x y z) = (n.testBit (idxN x y z) ^^
      (convK (acol n)).testBit (64 * ((x + 1) % 5) + z) ^^
      (convK (acol n)).testBit (64 * ((x + 4) % 5) + (z + 1) % 64)) := by
  show (n ^^^ expand (rotX (convK (acol n)) 4) ^^^
    expand (rotZ (rotX (convK (acol n)) 1) 63)).testBit (idxN x y z) = _
  simp only [Nat.testBit_xor,
    expand_testBit_idx _ (sup_rotX (dx := 4) (convK_support (acol n)) (by decide)) x y z hx hy hz,
    expand_testBit_idx _ (sup_rotZ _ 63 (by decide)) x y z hx hy hz]
  rw [rotX_testBit _ _ _ (by decide) (convK_support (acol n)),
    rotZ_testBit _ _ _ (by decide),
    rotX_testBit _ _ _ (by decide) (convK_support (acol n))]
  simp only [show 64 * x + z < 320 by omega,
    show (64 * x + z) - (64 * x + z) % 64 + ((64 * x + z) % 64 + 64 - 63) % 64 < 320 by omega,
    decide_true, Bool.true_and]
  rw [show 64 * (((64 * x + z) / 64 + 5 - 4) % 5) + (64 * x + z) % 64 =
      64 * ((x + 1) % 5) + z by omega,
    show 64 * (((64 * x + z - (64 * x + z) % 64 +
        ((64 * x + z) % 64 + 64 - 63) % 64) / 64 + 5 - 1) % 5) +
        ((64 * x + z - (64 * x + z) % 64 +
        ((64 * x + z) % 64 + 64 - 63) % 64) % 64) =
      64 * ((x + 4) % 5) + (z + 1) % 64 by omega]
theorem uPack_support (n : Nat) (hn : ∀ j, 1600 ≤ j → n.testBit j = false) :
    ∀ j, 1600 ≤ j → (uPack n).testBit j = false := by
  intro j hj
  show (n ^^^ expand (rotX (convK (acol n)) 4) ^^^
    expand (rotZ (rotX (convK (acol n)) 1) 63)).testBit j = false
  simp only [Nat.testBit_xor, hn j hj,
    expand_support _ (sup_rotX (dx := 4) (convK_support (acol n)) (by decide)) j hj,
    expand_support _ (sup_rotZ _ 63 (by decide)) j hj]
  rfl
theorem piRhoP_support (m j : Nat) (hj : 1600 ≤ j) : (piRhoP m).testBit j = false := by
  unfold piRhoP
  rw [testBit_foldXor0]
  apply Eq.trans (xorFold_congr laneList _ (fun _ => false) ?_)
  · exact xorFold_false laneList
  · intro e he
    have hb := laneList_bounds e he
    rcases e with ⟨L, off, Lout⟩
    dsimp only at hb ⊢
    have hlm : ∀ k, (18446744073709551615 <<< (64 * L)).testBit k =
        decide (64 * L ≤ k ∧ k < 64 * L + 64) := by
      intro k
      have e64 : (18446744073709551615 : Nat) = 2 ^ 64 - 1 := rfl
      rw [Nat.testBit_shiftLeft, e64, Nat.testBit_two_pow_sub_one]
      by_cases hk : 64 * L ≤ k ∧ k < 64 * L + 64 <;> simp [hk] <;> omega
    have hr_out : ∀ k, ¬ (64 * L ≤ k ∧ k < 64 * L + 64) →
        ((((m &&& (18446744073709551615 <<< (64 * L))) <<< off |||
          (m &&& (18446744073709551615 <<< (64 * L))) >>> (64 - off)) &&&
          (18446744073709551615 <<< (64 * L)))).testBit k = false := by
      intro k hk
      simp only [Nat.testBit_and, hlm k, hk, decide_false, Bool.and_false]
    by_cases hle : L ≤ Lout
    · rw [ite_eq_left hle, Nat.testBit_shiftLeft]
      by_cases hge : j ≥ 64 * (Lout - L)
      · simp only [hge, decide_true, Bool.true_and]
        apply hr_out; omega
      · simp only [hge, decide_false, Bool.false_and]
    · rw [ite_eq_right hle, Nat.testBit_shiftRight]
      apply hr_out; omega
theorem pack_pi_rho (u : State) : pack (pi (rho u)) = piRhoP (pack u) := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 1600
  · obtain ⟨x, y, z, hx, hy, hz, rfl⟩ :
        ∃ x y z, x < 5 ∧ y < 5 ∧ z < 64 ∧ i = idxN x y z :=
      ⟨(i / 64) % 5, (i / 64) / 5, i % 64, by omega, by omega,
        Nat.mod_lt _ (by decide), by unfold idxN; omega⟩
    rw [pack_testBit_fin _ ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩,
      piRhoP_testBit _ x y z hx hy hz,
      pack_testBit _ ((x + 3 * y) % 5) x ((z + 64 - offN ((x + 3 * y) % 5) x) % 64)
        (by omega) hx (by omega)]
    have hxy : xy (x + 3 * y) = ⟨(x + 3 * y) % 5, by omega⟩ := Fin.ext rfl
    have hz2 : zcoord (z + 64 - rhoOffset (xy (x + 3 * y)) ⟨x, hx⟩) =
        ⟨(z + 64 - offN ((x + 3 * y) % 5) x) % 64, by omega⟩ := by
      apply Fin.ext
      dsimp only [zcoord]
      rw [off_eq_rhoOffset, hxy]
      have h := offN_eq_off ⟨(x + 3 * y) % 5, by omega⟩ ⟨x, hx⟩
      dsimp only at h
      rw [← h]
    show pi (rho u) ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ = _
    unfold pi rho
    dsimp only
    rw [hz2, hxy]
  · rw [pack_support _ i (by omega), piRhoP_support _ i (by omega)]
theorem col_dT (u : State) (X : X) (z : Z) :
    column (dT u) X z = (column u X z ^^ column u (xy (X.val + 1)) z ^^
      column u (xy (X.val + 4)) (zcoord (z.val + 1))) := by
  show Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (u X 0 z) (Bool.xor (column u (xy (X.val + 1)) z) (column u (xy (X.val + 4)) (zcoord (z.val + 1))))) (Bool.xor (u X 1 z) (Bool.xor (column u (xy (X.val + 1)) z) (column u (xy (X.val + 4)) (zcoord (z.val + 1)))))) (Bool.xor (u X 2 z) (Bool.xor (column u (xy (X.val + 1)) z) (column u (xy (X.val + 4)) (zcoord (z.val + 1)))))) (Bool.xor (u X 3 z) (Bool.xor (column u (xy (X.val + 1)) z) (column u (xy (X.val + 4)) (zcoord (z.val + 1)))))) (Bool.xor (u X 4 z) (Bool.xor (column u (xy (X.val + 1)) z) (column u (xy (X.val + 4)) (zcoord (z.val + 1))))) = Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (u X 0 z) (u X 1 z)) (u X 2 z)) (u X 3 z)) (u X 4 z)) (column u (xy (X.val + 1)) z)) (column u (xy (X.val + 4)) (zcoord (z.val + 1)))
  cases u X 0 z <;> cases u X 1 z <;> cases u X 2 z <;> cases u X 3 z <;>
    cases u X 4 z <;> cases column u (xy (X.val + 1)) z <;>
    cases column u (xy (X.val + 4)) (zcoord (z.val + 1)) <;> rfl
theorem link_pack_dual {a b u : State} (e : link a b u) :
    pack b = dualP (pack a) := by
  have h1 : acol (pack a) = acol (pack u) ^^^ sOp (acol (pack u)) := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 320
    · obtain ⟨X, z, hX, hz, rfl⟩ : ∃ X z, X < 5 ∧ z < 64 ∧ i = 64 * X + z :=
        ⟨i / 64, i % 64, by omega, Nat.mod_lt _ (by decide), by omega⟩
      rw [← column_eq_acol a ⟨X, hX⟩ ⟨z, hz⟩, Nat.testBit_xor,
        ← column_eq_acol u ⟨X, hX⟩ ⟨z, hz⟩]
      unfold sOp
      rw [Nat.testBit_xor, rotX_testBit _ _ _ (by decide) (acol_support (pack u)),
        rotZ_testBit _ _ _ (by decide),
        rotX_testBit _ _ _ (by decide) (acol_support (pack u))]
      simp only [show 64 * X + z < 320 by omega,
        show (64 * X + z) - (64 * X + z) % 64 +
          ((64 * X + z) % 64 + 64 - 63) % 64 < 320 by omega,
        decide_true, Bool.true_and]
      rw [show 64 * (((64 * X + z) / 64 + 5 - 4) % 5) + (64 * X + z) % 64 =
          64 * ((X + 1) % 5) + z by omega,
        show 64 * (((64 * X + z - (64 * X + z) % 64 +
            ((64 * X + z) % 64 + 64 - 63) % 64) / 64 + 5 - 1) % 5) +
            ((64 * X + z - (64 * X + z) % 64 +
            ((64 * X + z) % 64 + 64 - 63) % 64) % 64) =
          64 * ((X + 4) % 5) + (z + 1) % 64 by omega,
        ← column_eq_acol u ⟨(X + 1) % 5, by omega⟩ ⟨z, hz⟩,
        ← column_eq_acol u ⟨(X + 4) % 5, by omega⟩ ⟨(z + 1) % 64, by omega⟩,
        e.2, col_dT, Bool.xor_assoc]
      rfl
    · rw [acol_support _ i (by omega), Nat.testBit_xor,
        acol_support _ i (by omega), sup_sOp (acol_support (pack u)) i (by omega)]
      rfl
  have h2 : convK (acol (pack a)) = acol (pack u) := by
    rw [h1]; exact g_id _ (acol_support (pack u))
  have hu : u = fun x y z => (uPack (pack a)).testBit (idxN x.val y.val z.val) := by
    funext x y z
    have hbit : a x y z = (u x y z ^^
        (convK (acol (pack a))).testBit (64 * ((x.val + 1) % 5) + z.val) ^^
        (convK (acol (pack a))).testBit (64 * ((x.val + 4) % 5) + (z.val + 1) % 64)) := by
      calc a x y z = dT u x y z := by rw [e.2]
        _ = _ := by
          unfold dT
          rw [column_eq_acol, column_eq_acol, ← h2]
          dsimp only [xy, zcoord]
          rw [Bool.xor_assoc]
    show u x y z = (uPack (pack a)).testBit (idxN x.val y.val z.val)
    rw [uPack_testBit_idx _ x.val y.val z.val x.isLt y.isLt z.isLt,
      pack_testBit_fin a x y z]
    have key : ∀ A U C1 C2 : Bool, A = (U ^^ C1 ^^ C2) → U = (A ^^ C1 ^^ C2) := by
      intro A U C1 C2 h
      cases A <;> cases U <;> cases C1 <;> cases C2 <;> revert h <;> decide
    exact key _ _ _ _ hbit
  rw [e.1, hu, pack_pi_rho,
    pack_of_testBit _ (lt_two_pow_of_testBit_false 1600 _
      (uPack_support (pack a) (pack_support a)))]
  rfl
def f1n (x0 y1 y2 : Nat) (c1 c2 : Bool) : Nat :=
  entryN x0 y1 c1 ^^^ entryN x0 y2 c2
def f1c (x0 y1 y2 : Nat) (c1 c2 : Bool) : Nat :=
  entryC x0 y1 c1 ^^^ entryC x0 y2 c2
def case1 (x0 y1 y2 : Nat) (c1 c2 : Bool) : Nat :=
  countRows (dualFast (f1n x0 y1 y2 c1 c2) (f1c x0 y1 y2 c1 c2))
def f2n (x0 y1 y2 : Nat) (c1 c2 c3 c4 : Bool) : Nat :=
  entryN x0 y1 c1 ^^^ entryN x0 y2 c2 ^^^
    entryN ((x0 + 1) % 5) y1 c3 ^^^ entryN ((x0 + 1) % 5) y2 c4
def f2c (x0 y1 y2 : Nat) (c1 c2 c3 c4 : Bool) : Nat :=
  entryC x0 y1 c1 ^^^ entryC x0 y2 c2 ^^^
    entryC ((x0 + 1) % 5) y1 c3 ^^^ entryC ((x0 + 1) % 5) y2 c4
def case2 (x0 y1 y2 : Nat) (c1 c2 c3 c4 : Bool) : Nat :=
  countRows (dualFast (f2n x0 y1 y2 c1 c2 c3 c4) (f2c x0 y1 y2 c1 c2 c3 c4))
def fEn (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Bool) : Nat :=
  entryN2 4 0 6 c1 ^^^ entryN2 1 0 35 c2 ^^^ entryN2 1 1 12 c3 ^^^
    entryN2 3 1 36 c4 ^^^ entryN2 0 2 56 c5 ^^^ entryN2 2 3 1 c6 ^^^
    entryN2 0 3 19 c7 ^^^ entryN2 2 4 31 c8 ^^^ entryN2 3 4 33 c9
def fEc (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Bool) : Nat :=
  entryC2 4 6 c1 ^^^ entryC2 1 35 c2 ^^^ entryC2 1 12 c3 ^^^
    entryC2 3 36 c4 ^^^ entryC2 0 56 c5 ^^^ entryC2 2 1 c6 ^^^
    entryC2 0 19 c7 ^^^ entryC2 2 31 c8 ^^^ entryC2 3 33 c9
def caseE (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Bool) : Nat :=
  countRows (dualFast (fEn c1 c2 c3 c4 c5 c6 c7 c8 c9)
    (fEc c1 c2 c3 c4 c5 c6 c7 c8 c9))
def chk1 : Bool := (List.finRange 5).all fun x0 =>
  (List.finRange 5).all fun y1 => (List.finRange 5).all fun y2 =>
    [false, true].all fun c1 => [false, true].all fun c2 =>
      decide (case1 x0.val y1.val y2.val c1 c2 ≠ 11 ∧
        (case1 x0.val y1.val y2.val c1 c2 = 9 →
          (x0.val = 3 ∧ y1.val = 1 ∧ y2.val = 4 ∧ c1 = false ∧ c2 = true) ∨
          (x0.val = 3 ∧ y1.val = 4 ∧ y2.val = 1 ∧ c1 = true ∧ c2 = false)))
def chk2 : Bool := (List.finRange 5).all fun x0 =>
  (List.finRange 5).all fun y1 => (List.finRange 5).all fun y2 =>
    [false, true].all fun c1 => [false, true].all fun c2 =>
      [false, true].all fun c3 => [false, true].all fun c4 =>
        decide (case2 x0.val y1.val y2.val c1 c2 c3 c4 ≠ 7)
def chkE : Bool := [false, true].all fun c1 => [false, true].all fun c2 =>
  [false, true].all fun c3 => [false, true].all fun c4 =>
    [false, true].all fun c5 => [false, true].all fun c6 =>
      [false, true].all fun c7 => [false, true].all fun c8 =>
        [false, true].all fun c9 => decide (caseE c1 c2 c3 c4 c5 c6 c7 c8 c9 ≠ 4)
theorem chk1_true : chk1 = true := by decide +kernel
theorem chk2_true : chk2 = true := by decide +kernel
theorem chkE_true : chkE = true := by decide +kernel
theorem all5 {p : Fin 5 → Bool} (h : (List.finRange 5).all p = true) (x : Fin 5) :
    p x = true := by
  rw [List.all_eq_true] at h
  exact h x (List.mem_finRange x)
theorem allB {p : Bool → Bool} (h : [false, true].all p = true) (c : Bool) :
    p c = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at h
  cases c
  · exact h.1
  · exact h.2
theorem case1_spec {x0 y1 y2 : Nat} (c1 c2 : Bool)
    (hx : x0 < 5) (hy1 : y1 < 5) (hy2 : y2 < 5) :
    case1 x0 y1 y2 c1 c2 ≠ 11 ∧
      (case1 x0 y1 y2 c1 c2 = 9 →
        (x0 = 3 ∧ y1 = 1 ∧ y2 = 4 ∧ c1 = false ∧ c2 = true) ∨
        (x0 = 3 ∧ y1 = 4 ∧ y2 = 1 ∧ c1 = true ∧ c2 = false)) := by
  have h := allB (allB (all5 (all5 (all5 chk1_true ⟨x0, hx⟩) ⟨y1, hy1⟩)
    ⟨y2, hy2⟩) c1) c2
  exact of_decide_eq_true h
theorem case2_spec {x0 y1 y2 : Nat} (c1 c2 c3 c4 : Bool)
    (hx : x0 < 5) (hy1 : y1 < 5) (hy2 : y2 < 5) :
    case2 x0 y1 y2 c1 c2 c3 c4 ≠ 7 := by
  have h := allB (allB (allB (allB (all5 (all5 (all5 chk2_true ⟨x0, hx⟩)
    ⟨y1, hy1⟩) ⟨y2, hy2⟩) c1) c2) c3) c4
  exact of_decide_eq_true h
theorem caseE_spec (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Bool) :
    caseE c1 c2 c3 c4 c5 c6 c7 c8 c9 ≠ 4 := by
  have h := allB (allB (allB (allB (allB (allB (allB (allB (allB chkE_true
    c1) c2) c3) c4) c5) c6) c7) c8) c9
  exact of_decide_eq_true h
theorem convK_acol_f1 {x0 y1 y2 : Nat} (c1 c2 : Bool)
    (hx : x0 < 5) (hy1 : y1 < 5) (hy2 : y2 < 5) :
    convK (acol (f1n x0 y1 y2 c1 c2)) = f1c x0 y1 y2 c1 c2 := by
  unfold f1n f1c
  rw [convK_acol_xor, convK_acol_entry c1 hx hy1, convK_acol_entry c2 hx hy2]
theorem convK_acol_f2 {x0 y1 y2 : Nat} (c1 c2 c3 c4 : Bool)
    (hx : x0 < 5) (hy1 : y1 < 5) (hy2 : y2 < 5) :
    convK (acol (f2n x0 y1 y2 c1 c2 c3 c4)) = f2c x0 y1 y2 c1 c2 c3 c4 := by
  unfold f2n f2c
  rw [convK_acol_xor, convK_acol_xor, convK_acol_xor,
    convK_acol_entry c1 hx hy1, convK_acol_entry c2 hx hy2,
    convK_acol_entry c3 (Nat.mod_lt _ (by decide)) hy1,
    convK_acol_entry c4 (Nat.mod_lt _ (by decide)) hy2]
theorem convK_acol_fE (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Bool) :
    convK (acol (fEn c1 c2 c3 c4 c5 c6 c7 c8 c9)) =
      fEc c1 c2 c3 c4 c5 c6 c7 c8 c9 := by
  unfold fEn fEc
  rw [convK_acol_xor, convK_acol_xor, convK_acol_xor, convK_acol_xor,
    convK_acol_xor, convK_acol_xor, convK_acol_xor, convK_acol_xor,
    convK_acol_entry2 c1 (by decide) (by decide) (by decide),
    convK_acol_entry2 c2 (by decide) (by decide) (by decide),
    convK_acol_entry2 c3 (by decide) (by decide) (by decide),
    convK_acol_entry2 c4 (by decide) (by decide) (by decide),
    convK_acol_entry2 c5 (by decide) (by decide) (by decide),
    convK_acol_entry2 c6 (by decide) (by decide) (by decide),
    convK_acol_entry2 c7 (by decide) (by decide) (by decide),
    convK_acol_entry2 c8 (by decide) (by decide) (by decide),
    convK_acol_entry2 c9 (by decide) (by decide) (by decide)]
theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α}
    (h : b ∈ l) (hne : b ≠ a) : b ∈ l.erase a := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    by_cases hhd : hd = a
    · subst hhd
      rw [List.erase_cons_head]
      cases h with
      | head => exact absurd rfl hne
      | tail _ htl => exact htl
    · have hbeq : ¬ (hd == a) = true := by simp [hhd]
      rw [List.erase_cons_tail hbeq]
      cases h with
      | head => exact List.mem_cons_self ..
      | tail _ htl => exact List.mem_cons_of_mem _ (ih htl)
theorem fa_erase {α : Type} [BEq α] [LawfulBEq α] (l : List α) (g : α → Nat)
    {a : α} (hnd : l.Nodup) (ha : a ∈ l) :
    l.foldl (fun acc x => acc + g x) 0 =
      g a + (l.erase a).foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : a = hd
    · subst h
      rw [List.erase_cons_head]
      simp only [List.foldl_cons, Nat.zero_add, fa_sh tl g (g a)]
    · have hbeq : ¬ (hd == a) = true := by simp [Ne.symm h]
      rw [List.erase_cons_tail hbeq]
      have ha' : a ∈ tl := by
        cases ha with
        | head => exact absurd rfl h
        | tail _ htl => exact htl
      have hih := ih hnd.2 ha'
      simp only [List.foldl_cons, Nat.zero_add, fa_sh tl g (g hd),
        fa_sh (tl.erase a) g (g hd)]
      omega
theorem fa_support {α : Type} [BEq α] [LawfulBEq α] (l L : List α) (g : α → Nat)
    (hnd : l.Nodup) (hL : L.Nodup) (hsub : ∀ x ∈ L, x ∈ l)
    (hzero : ∀ x ∈ l, x ∉ L → g x = 0) :
    l.foldl (fun acc x => acc + g x) 0 = L.foldl (fun acc x => acc + g x) 0 := by
  induction L generalizing l with
  | nil =>
    have hle := fa_le l g (fun _ => 0)
      (fun x hx => Nat.le_of_eq (hzero x hx (by simp)))
    rw [foldl_add_const] at hle
    simp only [List.foldl_nil]
    omega
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    have ha : a ∈ l := hsub a (List.mem_cons_self ..)
    rw [fa_erase l g hnd ha,
      ih (l.erase a) (List.Nodup.erase a hnd) hL.2
        (fun x hx => mem_erase_of_ne (hsub x (List.mem_cons_of_mem _ hx))
          (fun he => hL.1 (he ▸ hx)))
        (fun x hx hxL => hzero x (List.mem_of_mem_erase hx)
          (fun hxcons => by
            cases hxcons with
            | head => exact absurd hx (List.Nodup.not_mem_erase hnd)
            | tail _ htl => exact hxL htl))]
    simp only [List.foldl_cons, Nat.zero_add, fa_sh L g (g a)]
theorem xorFold_erase {α : Type} [BEq α] [LawfulBEq α] (l : List α)
    (f : α → Bool) {a : α} (hnd : l.Nodup) (ha : a ∈ l) :
    xorFold l f false = Bool.xor (f a) (xorFold (l.erase a) f false) := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : a = hd
    · subst h
      rw [List.erase_cons_head]
      show xorFold tl f (Bool.xor false (f a)) =
        Bool.xor (f a) (xorFold tl f false)
      rw [xorFold_shift]
      cases f a <;> cases xorFold tl f false <;> rfl
    · have hbeq : ¬ (hd == a) = true := by simp [Ne.symm h]
      rw [List.erase_cons_tail hbeq]
      have ha' : a ∈ tl := by
        cases ha with
        | head => exact absurd rfl h
        | tail _ htl => exact htl
      have hih := ih hnd.2 ha'
      show xorFold tl f (Bool.xor false (f hd)) =
        Bool.xor (f a) (xorFold (tl.erase a) f (Bool.xor false (f hd)))
      rw [xorFold_shift tl f (Bool.xor false (f hd)),
        xorFold_shift (tl.erase a) f (Bool.xor false (f hd)), hih]
      cases f hd <;> cases f a <;> cases xorFold (tl.erase a) f false <;> rfl
theorem xorFold_support {α : Type} [BEq α] [LawfulBEq α] (l L : List α)
    (f : α → Bool) (hnd : l.Nodup) (hL : L.Nodup) (hsub : ∀ x ∈ L, x ∈ l)
    (hzero : ∀ x ∈ l, x ∉ L → f x = false) :
    xorFold l f false = xorFold L f false := by
  induction L generalizing l with
  | nil =>
    rw [xorFold_congr l f (fun _ => false)
      (fun x hx => hzero x hx (by simp)), xorFold_false]
    rfl
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    have ha : a ∈ l := hsub a (List.mem_cons_self ..)
    rw [xorFold_erase l f hnd ha,
      ih (l.erase a) (List.Nodup.erase a hnd) hL.2
        (fun x hx => mem_erase_of_ne (hsub x (List.mem_cons_of_mem _ hx))
          (fun he => hL.1 (he ▸ hx)))
        (fun x hx hxL => hzero x (List.mem_of_mem_erase hx)
          (fun hxcons => by
            cases hxcons with
            | head => exact absurd hx (List.Nodup.not_mem_erase hnd)
            | tail _ htl => exact hxL htl))]
    show Bool.xor (f a) (xorFold L f false) = xorFold (a :: L) f false
    rw [xorFold_cons, xorFold_shift L f (Bool.xor false (f a))]
    cases f a <;> cases xorFold L f false <;> rfl
theorem entryN2_testBit {a Y Z x y z : Nat} (c : Bool)
    (ha : a < 5) (hY : Y < 5) (hZ : Z < 64) (hx : x < 5) (hy : y < 5)
    (hz : z < 64) :
    (entryN2 a Y Z c).testBit (idxN x y z) =
      if Y = y ∧ Z = z then
        decide (x = a ∨ (c = true ∧ x = (a + 1) % 5)) else false := by
  unfold entryN2
  by_cases h : Y = y ∧ Z = z
  · rw [ite_eq_left h]
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.xor_zero, bitN,
        testBit_one_shiftLeft]
      by_cases hx2 : x = a
      · have hax : a = x := hx2.symm; subst hax
        simp only [show idxN a Y Z = idxN a y z by rw [h.1, h.2], decide_true,
          true_or]
      · simp only [show ¬ idxN a Y Z = idxN x y z from fun he =>
            hx2 (idxN_inj ha hx hY hy hZ hz he).1.symm, decide_false]
        simp [hx2]
    | true =>
      simp only [ite_true, Nat.testBit_xor, bitN, testBit_one_shiftLeft]
      by_cases hx2 : x = a
      · have hax : a = x := hx2.symm; subst hax
        simp only [show idxN a Y Z = idxN a y z by rw [h.1, h.2], decide_true,
          show ¬ idxN ((a + 1) % 5) Y Z = idxN a y z from fun he => by
            have h1 := (idxN_inj (Nat.mod_lt _ (by decide)) ha hY hy hZ hz he).1
            omega, decide_false, Bool.xor_false, true_or]
      · by_cases hx3 : x = (a + 1) % 5
        · subst hx3
          simp only [show ¬ idxN a Y Z = idxN ((a + 1) % 5) y z from fun he => by
              have h1 := (idxN_inj ha (Nat.mod_lt _ (by decide)) hY hy hZ hz he).1
              omega, decide_false,
            show idxN ((a + 1) % 5) Y Z = idxN ((a + 1) % 5) y z by rw [h.1, h.2],
            Bool.false_xor, or_true, and_true]
        · simp only [show ¬ idxN a Y Z = idxN x y z from fun he =>
              hx2 (idxN_inj ha hx hY hy hZ hz he).1.symm, decide_false,
            show ¬ idxN ((a + 1) % 5) Y Z = idxN x y z from fun he =>
              hx3 (idxN_inj (Nat.mod_lt _ (by decide)) hx hY hy hZ hz he).1.symm]
          simp [hx2, hx3]
  · rw [ite_eq_right h]
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.xor_zero, bitN,
        testBit_one_shiftLeft,
        show ¬ idxN a Y Z = idxN x y z from fun he =>
          h ⟨(idxN_inj ha hx hY hy hZ hz he).2.1,
            (idxN_inj ha hx hY hy hZ hz he).2.2⟩, decide_false]
    | true =>
      simp only [ite_true, Nat.testBit_xor, bitN, testBit_one_shiftLeft,
        show ¬ idxN a Y Z = idxN x y z from fun he =>
          h ⟨(idxN_inj ha hx hY hy hZ hz he).2.1,
            (idxN_inj ha hx hY hy hZ hz he).2.2⟩, decide_false,
        show ¬ idxN ((a + 1) % 5) Y Z = idxN x y z from fun he =>
          h ⟨(idxN_inj (Nat.mod_lt _ (by decide)) hx hY hy hZ hz he).2.1,
            (idxN_inj (Nat.mod_lt _ (by decide)) hx hY hy hZ hz he).2.2⟩,
        Bool.false_xor]
theorem patPack_eq_entryN2 {q : X → Bool} {a Y Z : Nat} (c : Bool)
    (ha : a < 5) (hY : Y < 5) (hZ : Z < 64)
    (hq : ∀ x : X, q x = decide (x.val = a ∨ (c = true ∧ x.val = (a + 1) % 5))) :
    patPack q Y Z = entryN2 a Y Z c := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 1600
  · obtain ⟨x, y, z, hx, hy, hz, rfl⟩ :
        ∃ x y z, x < 5 ∧ y < 5 ∧ z < 64 ∧ i = idxN x y z :=
      ⟨(i / 64) % 5, (i / 64) / 5, i % 64, by omega, by omega,
        Nat.mod_lt _ (by decide), by unfold idxN; omega⟩
    rw [patPack_testBit q Y Z y z ⟨x, hx⟩ hY hy hZ hz, hq ⟨x, hx⟩,
      entryN2_testBit c ha hY hZ hx hy hz]
  · rw [patPack_testBit_ge q Y Z i hY hZ (by omega)]
    unfold entryN2
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.xor_zero, bitN,
        testBit_one_shiftLeft,
        show ¬ idxN a Y Z = i by unfold idxN; omega, decide_false]
    | true =>
      simp only [ite_true, Nat.testBit_xor, bitN, testBit_one_shiftLeft,
        show ¬ idxN a Y Z = i by unfold idxN; omega, decide_false,
        show ¬ idxN ((a + 1) % 5) Y Z = i by unfold idxN; omega,
        Bool.false_xor]
theorem pack_eq_support (s : State) (L : List (X × Z)) (hL : L.Nodup)
    (hzero : ∀ p ∈ aR, p ∉ L → rA s p.1 p.2 = false) :
    pack s = L.foldl
      (fun acc p => acc ^^^ patPack (fun x => s x p.1 p.2) p.1.val p.2.val) 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold pack
  rw [testBit_foldXor0, testBit_foldXor0]
  apply xorFold_support aR L _ nodup_allRows hL
    (fun p _ => mem_allRows p.1 p.2)
  intro p hp hpL
  by_cases hi : i < 1600
  · obtain ⟨x, y, z, hx, hy, hz, rfl⟩ :
        ∃ x y z, x < 5 ∧ y < 5 ∧ z < 64 ∧ i = idxN x y z :=
      ⟨(i / 64) % 5, (i / 64) / 5, i % 64, by omega, by omega,
        Nat.mod_lt _ (by decide), by unfold idxN; omega⟩
    rw [patPack_testBit _ _ _ _ _ ⟨x, hx⟩ p.1.isLt hy p.2.isLt hz]
    by_cases h : p.1.val = y ∧ p.2.val = z
    · rw [ite_eq_left h]
      exact rAfb (hzero p hp hpL) ⟨x, hx⟩
    · rw [ite_eq_right h]
  · exact patPack_testBit_ge _ _ _ _ p.1.isLt p.2.isLt (by omega)
theorem hRW_eq_support (s : State) (L : List (X × Z)) (hL : L.Nodup)
    (hzero : ∀ p ∈ aR, p ∉ L → rA s p.1 p.2 = false) :
    hRW s = L.foldl (fun acc p => acc + hLW (fun x => s x p.1 p.2)) 0 := by
  unfold hRW
  rw [← fa_ar]
  apply fa_support aR L _ nodup_allRows hL (fun p _ => mem_allRows p.1 p.2)
  intro p hp hpL
  unfold hLW
  show (if rA s p.1 p.2 = false then 0 else _) = 0
  rw [hzero p hp hpL]
  simp
theorem nR_eq_support (s : State) (L : List (X × Z)) (hL : L.Nodup)
    (hzero : ∀ p ∈ aR, p ∉ L → rA s p.1 p.2 = false) :
    nR s = L.foldl (fun acc p => acc + b2n (rA s p.1 p.2)) 0 := by
  rw [numRows_eq_foldl]
  apply fa_support aR L _ nodup_allRows hL (fun p _ => mem_allRows p.1 p.2)
  intro p hp hpL
  rw [hzero p hp hpL]
  rfl
theorem compat_pattern (a : X) (q : X → Bool)
    (hne : rW (fun x => decide (x = a)) q ≠ 0) (hq : hLW q = 1) :
    ∃ c : Bool, ∀ x : X,
      q x = decide (x.val = a.val ∨ (c = true ∧ x.val = (a.val + 1) % 5)) := by
  have hc : ∀ (a : Fin 5) (m : Fin 32),
      rW (fun x => decide (x = a)) (mof m) ≠ 0 → hLW (mof m) = 1 →
      ∃ c : Bool, ∀ x : X,
        mof m x = decide (x.val = a.val ∨ (c = true ∧ x.val = (a.val + 1) % 5)) := by
    decide
  have h1 : rW (fun x => decide (x = a)) (mof (fom q)) ≠ 0 := by
    rwa [mof_fom]
  have h2 : hLW (mof (fom q)) = 1 := by
    rwa [mof_fom]
  obtain ⟨c, hc2⟩ := hc a (fom q) h1 h2
  refine ⟨c, fun x => ?_⟩
  have h3 := hc2 x
  rwa [mof_fom] at h3
theorem pattern_class (p : X → Bool) (hp : hLW p = 1) (hr : rN p = true) :
    ∃ x0 : X,
      (∀ x : X, p x = decide (x.val = x0.val)) ∨
      (∀ x : X, p x = decide (x.val = x0.val ∨ x.val = (x0.val + 1) % 5)) := by
  have hc : ∀ m : Fin 32, hLW (mof m) = 1 → rN (mof m) = true →
      ∃ x0 : X,
        (∀ x : X, mof m x = decide (x.val = x0.val)) ∨
        (∀ x : X, mof m x =
          decide (x.val = x0.val ∨ x.val = (x0.val + 1) % 5)) := by
    decide
  have h1 : hLW (mof (fom p)) = 1 := by rwa [mof_fom]
  have h2 : rN (mof (fom p)) = true := by rwa [mof_fom]
  obtain ⟨x0, hc2⟩ := hc (fom p) h1 h2
  refine ⟨x0, ?_⟩
  cases hc2 with
  | inl h => exact Or.inl (fun x => by have h3 := h x; rwa [mof_fom] at h3)
  | inr h => exact Or.inr (fun x => by have h3 := h x; rwa [mof_fom] at h3)
theorem foldl_add_perm {α : Type} (g : α → Nat) {l1 l2 : List α}
    (h : l1.Perm l2) :
    l1.foldl (fun acc x => acc + g x) 0 = l2.foldl (fun acc x => acc + g x) 0 := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    simp only [List.foldl_cons, Nat.zero_add, fa_sh _ g (g x), ih]
  | swap x y l =>
    simp only [List.foldl_cons, Nat.zero_add, fa_sh l g (g y + g x),
      fa_sh l g (g x + g y)]
    omega
  | trans h1 h2 ih1 ih2 => rw [ih1, ih2]
theorem sum64_shift (f : Z → Nat) (t : Z) :
    sum64 (fun z => f (zSub z t)) = sum64 f := by
  have hinj : Function.Injective (fun z : Z => zSub z t) := by
    intro z1 z2 h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [zSub] at hv
    have h1 := z1.isLt
    have h2 := z2.isLt
    have ht := t.isLt
    omega
  have hperm : ((List.finRange 64).map (fun z => zSub z t)).Perm
      (List.finRange 64) := by
    apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange 64)).mpr
    · intro a
      constructor
      · intro _
        exact List.mem_finRange a
      · intro _
        apply List.mem_map.mpr
        exact ⟨zAdd a t, List.mem_finRange _, zSub_zAdd a t⟩
    · have hnodup_map : ∀ (l : List Z), l.Nodup →
          (l.map (fun z => zSub z t)).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons hd tl ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hmem
          obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
          exact hnd.1 (hinj hfy ▸ hy)
      exact hnodup_map _ (List.nodup_finRange 64)
  unfold sum64
  rw [← List.foldl_map]
  exact foldl_add_perm f hperm
theorem nR_shift (t : Z) (s : State) : nR (shiftS t s) = nR s := by
  unfold nR sR
  exact sum64_shift (fun z => sum5 (fun y => b2n (rA s y z))) t
theorem hRW_shift (t : Z) (s : State) : hRW (shiftS t s) = hRW s := by
  unfold hRW
  exact sum64_shift (fun z => sum5 (fun y => hLW (fun x => s x y z))) t
theorem even_shift (t : Z) (u : State) : even (shiftS t u) ↔ even u := by
  constructor
  · intro h x z
    have h2 : column u x (zSub (zAdd z t) t) = false := h x (zAdd z t)
    rwa [zSub_zAdd] at h2
  · intro h x z
    exact h x (zSub z t)
theorem link_shift {a b u : State} (e : link a b u) (t : Z) :
    link (shiftS t a) (shiftS t b) (shiftS t u) := by
  constructor
  · funext x y z
    have h := congrFun (congrFun (congrFun e.1 x) y) (zSub z t)
    show b x y (zSub z t) =
      shiftS t u (xy (x.val + 3 * y.val)) x
        (zcoord (z.val + 64 - rhoOffset (xy (x.val + 3 * y.val)) x))
    rw [h]
    show u (xy (x.val + 3 * y.val)) x
        (zcoord ((zSub z t).val + 64 - rhoOffset (xy (x.val + 3 * y.val)) x)) =
      u (xy (x.val + 3 * y.val)) x
        (zSub (zcoord (z.val + 64 - rhoOffset (xy (x.val + 3 * y.val)) x)) t)
    congr 1
    apply Fin.ext
    simp only [zSub, zcoord]
    have hoff : rhoOffset (xy (x.val + 3 * y.val)) x < 64 := by
      rw [off_eq_rhoOffset]
      exact (off _ _).isLt
    have hz := z.isLt
    have ht := t.isLt
    omega
  · funext x y z
    show a x y (zSub z t) = dT (shiftS t u) x y z
    rw [e.2]
    show (u x y (zSub z t) ^^ (column u (xy (x.val + 1)) (zSub z t) ^^
        column u (xy (x.val + 4)) (zcoord ((zSub z t).val + 1)))) =
      (u x y (zSub z t) ^^ (column u (xy (x.val + 1)) (zSub z t) ^^
        column u (xy (x.val + 4)) (zSub (zcoord (z.val + 1)) t)))
    rw [show zSub (zcoord (z.val + 1)) t = zcoord ((zSub z t).val + 1) from by
      apply Fin.ext
      simp only [zSub, zcoord]
      have hz := z.isLt
      have ht := t.isLt
      omega]
theorem fold_eq_length_of_ge_one {α : Type} (L : List α) (g : α → Nat)
    (hsum : L.foldl (fun acc p => acc + g p) 0 = L.length)
    (hge : ∀ p ∈ L, 1 ≤ g p) : ∀ p ∈ L, g p = 1 := by
  induction L with
  | nil => intro p hp; cases hp
  | cons a L ih =>
    intro p hp
    have hfold : L.foldl (fun acc p => acc + g p) 0 = L.length ∧ g a = 1 := by
      have hle : L.length ≤ L.foldl (fun acc p => acc + g p) 0 := by
        have h := fa_le L (fun _ => 1) g
          (fun x hx => hge x (List.mem_cons_of_mem _ hx))
        rwa [foldl_add_const, Nat.mul_one] at h
      have hga := hge a (List.mem_cons_self ..)
      simp only [List.foldl_cons, Nat.zero_add, fa_sh L g (g a),
        List.length_cons] at hsum
      omega
    cases hp with
    | head => exact hfold.2
    | tail _ htl =>
      exact ih hfold.1 (fun x hx => hge x (List.mem_cons_of_mem _ hx)) p htl
theorem hLW_pos_of_rA {s : State} {y : X} {z : Z} (h : rA s y z = true) :
    1 ≤ hLW (fun x => s x y z) := by
  have hc : ∀ m : Fin 32, rN (mof m) = true → 1 ≤ hLW (mof m) := by decide
  have h2 := hc (fom (fun x => s x y z))
  rw [mof_fom] at h2
  exact h2 h
theorem zAdd_zero_left (z : Z) : zAdd 0 z = z := by
  apply Fin.ext
  simp only [zAdd]
  have hz := z.isLt
  omega
theorem nodup_entry_flatMap (S : List X) {y1 y2 : X} (hyne : y1 ≠ y2)
    (hSnd : S.Nodup) :
    (S.flatMap fun X => [(dest X y1, off X y1), (dest X y2, off X y2)]).Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons X S ih =>
    rw [List.nodup_cons] at hSnd
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons]
    refine ⟨?_, ?_, ih hSnd.2⟩
    · intro hmem
      obtain h | hmem := List.mem_cons.mp hmem
      · exact hyne (injOff X y1 X y2 (congrArg Prod.snd h)).2
      ·
        obtain ⟨Y, hYS, hmem⟩ := List.mem_flatMap.mp hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        cases hmem with
        | inl h =>
          have hXY : X = Y := (injOff X y1 Y y1 (congrArg Prod.snd h)).1
          exact hSnd.1 (hXY ▸ hYS)
        | inr h =>
          have hXY : X = Y := (injOff X y1 Y y2 (congrArg Prod.snd h)).1
          exact hSnd.1 (hXY ▸ hYS)
    · intro hmem
      obtain ⟨Y, hYS, hmem⟩ := List.mem_flatMap.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      cases hmem with
      | inl h =>
        have hXY : X = Y := (injOff X y2 Y y1 (congrArg Prod.snd h)).1
        exact hSnd.1 (hXY ▸ hYS)
      | inr h =>
        have hXY : X = Y := (injOff X y2 Y y2 (congrArg Prod.snd h)).1
        exact hSnd.1 (hXY ▸ hYS)
theorem classify_gen {O0 I1 O1 U0 : State} (e : link O0 I1 U0)
    (heven : even U0) (hsR0 : sR O0 0 = 2)
    (hsRother : ∀ z : Z, z ≠ 0 → sR O0 z = 0) (hh0 : hRW O0 = 2)
    (hact : ∀ y z, rA I1 y z = rA O1 y z)
    (hwal : ∀ y z, rW (fun x => I1 x y z) (fun x => O1 x y z) ≠ 0)
    (hh1 : hRW O1 = nR O1) :
    ∃ (S : List X) (y1 y2 : X) (c : X → X → Bool), S.Nodup ∧ y1 ≠ y2 ∧
      (∃ x0 : X, S = [x0] ∨ S = [x0, xy (x0.val + 1)]) ∧
      pack O1 = (S.flatMap fun X =>
        [(dest X y1, off X y1), (dest X y2, off X y2)]).foldl
        (fun acc p => acc ^^^ patPack (fun x => O1 x p.1 p.2) p.1.val p.2.val) 0 ∧
      (∀ X0 ∈ S, ∀ yj, yj = y1 ∨ yj = y2 → ∀ x : X,
        O1 x (dest X0 yj) (off X0 yj) =
          decide (x.val = yj.val ∨ (c X0 yj = true ∧ x.val = (yj.val + 1) % 5))) ∧
      nR O1 = 2 * S.length := by
  have hO0 : O0 = U0 := sE e heven
  have hevenO0 : even O0 := by rw [hO0]; exact heven
  obtain ⟨y1, y2, hyne, hrA1, hrA2, hother_y⟩ := extract_2_rows hsR0
  have hpat_eq : ∀ x : X, O0 x y1 0 = O0 x y2 0 :=
    even_two_rows_eq hevenO0 hyne hother_y
  have hLWp : hLW (fun x => O0 x y1 0) = 1 := by
    have hnodup2 : [(y1, (0 : Z)), (y2, (0 : Z))].Nodup := by
      simp [hyne]
    have hzero : ∀ p ∈ aR, p ∉ [(y1, (0 : Z)), (y2, (0 : Z))] →
        rA O0 p.1 p.2 = false := by
      intro p _ hpL
      by_cases hz : p.2 = 0
      · have hy1 : p.1 ≠ y1 := fun h => hpL (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Or.inl (Prod.ext h hz))
        have hy2 : p.1 ≠ y2 := fun h => hpL (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Or.inr (Prod.ext h hz))
        rw [hz]
        exact hother_y p.1 hy1 hy2
      · exact (sr_z0 O0 p.2).mp (hsRother p.2 hz) p.1
    have hsum := hRW_eq_support O0 [(y1, (0 : Z)), (y2, (0 : Z))] hnodup2 hzero
    rw [hh0] at hsum
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add,
      fa_sh [(y2, (0 : Z))] (fun p => hLW (fun x => O0 x p.1 p.2))
        (hLW (fun x => O0 x y1 0))] at hsum
    have hLW2 : hLW (fun x => O0 x y2 0) = hLW (fun x => O0 x y1 0) :=
      congrArg hLW (funext fun x => (hpat_eq x).symm)
    omega
  obtain ⟨x0, hpop⟩ := pattern_class (fun x => O0 x y1 0) hLWp hrA1
  have hx0ne : x0 ≠ xy (x0.val + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [xy] at hv
    have hx := x0.isLt
    omega
  obtain ⟨S, hSnd, hSform, hpS⟩ :
      ∃ S : List X, S.Nodup ∧
        (∃ x0 : X, S = [x0] ∨ S = [x0, xy (x0.val + 1)]) ∧
        ∀ x : X, O0 x y1 0 = true ↔ x ∈ S := by
    cases hpop with
    | inl h =>
      refine ⟨[x0], by simp, ⟨x0, Or.inl rfl⟩, fun x => ?_⟩
      rw [h x]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hd
        exact Fin.ext (of_decide_eq_true hd)
      · intro hx
        subst hx
        simp
    | inr h =>
      refine ⟨[x0, xy (x0.val + 1)], by simp [hx0ne], ⟨x0, Or.inr rfl⟩,
        fun x => ?_⟩
      rw [h x]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hd
        have hor := of_decide_eq_true hd
        cases hor with
        | inl h1 => exact Or.inl (Fin.ext h1)
        | inr h1 => exact Or.inr (Fin.ext h1)
      · intro hx
        cases hx with
        | inl hx => subst hx; simp
        | inr hx => subst hx; simp [xy]
  obtain ⟨E, hEdef⟩ : ∃ E : List (X × Z),
      E = S.flatMap fun X => [(dest X y1, off X y1), (dest X y2, off X y2)] :=
    ⟨_, rfl⟩
  have hbitclass : ∀ x y z, I1 x y z = true →
      ∃ X ∈ S, (x = y1 ∨ x = y2) ∧ y = dest X x ∧ z = off X x := by
    intro x y z hx
    have hu := iL e hx
    rw [← hO0] at hu
    have hz0 : zSub z (off (preX y x) x) = 0 :=
      Classical.byContradiction fun hne => by
        have hs := hsRother _ hne
        have hr := rAb hu
        rw [(sr_z0 O0 _).mp hs x] at hr
        cases hr
    have hx12 : x = y1 ∨ x = y2 :=
      Classical.byContradiction fun hno => by
        have hr := rAb hu
        rw [hz0, hother_y x (fun h => hno (Or.inl h))
          (fun h => hno (Or.inr h))] at hr
        cases hr
    have hpX : O0 (preX y x) y1 0 = true := by
      cases hx12 with
      | inl h => subst h; rwa [hz0] at hu
      | inr h =>
        subst h
        rw [hz0] at hu
        rwa [← hpat_eq] at hu
    refine ⟨preX y x, (hpS _).mp hpX, hx12, ?_, ?_⟩
    · exact (dest_preX y x).symm
    · apply Fin.ext
      have hv := congrArg Fin.val hz0
      simp only [zSub] at hv
      have h1 := z.isLt
      have h2 := (off (preX y x) x).isLt
      omega
  have hI1row : ∀ y z, rA I1 y z = true ↔ (y, z) ∈ E := by
    intro y z
    constructor
    · intro hr
      obtain ⟨x, hx⟩ := (rAi I1 y z).mp hr
      obtain ⟨X, hXS, hx12, hy, hz⟩ := hbitclass x y z hx
      rw [hEdef]
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨X, hXS, ?_⟩
      cases hx12 with
      | inl h => subst h; exact Or.inl (Prod.ext hy hz)
      | inr h => subst h; exact Or.inr (Prod.ext hy hz)
    · intro hmem
      rw [hEdef] at hmem
      obtain ⟨X, hXS, hmem⟩ := List.mem_flatMap.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      cases hmem with
      | inl h =>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
        refine rAb (x := y1) ?_
        have hs := sL e X y1 0
        rw [zAdd_zero_left] at hs
        rw [hs, ← hO0]
        exact (hpS X).mpr hXS
      | inr h =>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
        refine rAb (x := y2) ?_
        have hs := sL e X y2 0
        rw [zAdd_zero_left] at hs
        rw [hs, ← hO0, ← hpat_eq X]
        exact (hpS X).mpr hXS
  have hO1row : ∀ y z, rA O1 y z = true ↔ (y, z) ∈ E := by
    intro y z
    rw [← hact y z]
    exact hI1row y z
  have hEnd : E.Nodup := by
    rw [hEdef]
    exact nodup_entry_flatMap S hyne hSnd
  have hzeroE : ∀ p ∈ aR, p ∉ E → rA O1 p.1 p.2 = false := by
    intro p _ hpE
    cases hr : rA O1 p.1 p.2 with
    | false => rfl
    | true =>
      exact absurd ((hO1row p.1 p.2).mp hr) hpE
  have hnR : nR O1 = E.length := by
    rw [nR_eq_support O1 E hEnd hzeroE]
    calc E.foldl (fun acc p => acc + b2n (rA O1 p.1 p.2)) 0 =
        E.foldl (fun acc _ => acc + 1) 0 := by
          apply fa_cg
          intro p hp
          rw [(hO1row p.1 p.2).mpr hp]
          rfl
      _ = E.length := by rw [foldl_add_const, Nat.mul_one]
  have hhRWsum : E.foldl (fun acc p => acc + hLW (fun x => O1 x p.1 p.2)) 0 =
      E.length := by
    rw [← hRW_eq_support O1 E hEnd hzeroE, hh1, hnR]
  have hentry_hLW : ∀ p ∈ E, hLW (fun x => O1 x p.1 p.2) = 1 :=
    fold_eq_length_of_ge_one E _ hhRWsum
      (fun p hp => hLW_pos_of_rA ((hO1row p.1 p.2).mpr hp))
  have hex_c : ∀ X0 yj, ∃ c : Bool, X0 ∈ S → yj = y1 ∨ yj = y2 →
      ∀ x : X, O1 x (dest X0 yj) (off X0 yj) =
        decide (x.val = yj.val ∨ (c = true ∧ x.val = (yj.val + 1) % 5)) := by
    intro X0 yj
    by_cases hXS : X0 ∈ S
    · by_cases hyj : yj = y1 ∨ yj = y2
      · have hI1pat : (fun x => I1 x (dest X0 yj) (off X0 yj)) =
            (fun x => decide (x = yj)) := by
          funext x
          by_cases hx : x = yj
          · have hyjx : yj = x := hx.symm; subst hyjx
            simp only [decide_true]
            have hs := sL e X0 yj 0
            rw [zAdd_zero_left] at hs
            rw [hs, ← hO0]
            cases hyj with
            | inl h => subst h; exact (hpS X0).mpr hXS
            | inr h =>
              subst h
              rw [← hpat_eq X0]
              exact (hpS X0).mpr hXS
          · simp only [hx, decide_false]
            cases hbit : I1 x (dest X0 yj) (off X0 yj) with
            | false => rfl
            | true =>
              obtain ⟨Y, _, _, _, hz⟩ := hbitclass x _ _ hbit
              exact absurd (injOff Y x X0 yj hz.symm).2 hx
        have hwal' : rW (fun x => decide (x = yj))
            (fun x => O1 x (dest X0 yj) (off X0 yj)) ≠ 0 := by
          rw [← hI1pat]
          exact hwal _ _
        have hhLWentry : hLW (fun x => O1 x (dest X0 yj) (off X0 yj)) = 1 := by
          apply hentry_hLW (dest X0 yj, off X0 yj)
          rw [hEdef]
          simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨X0, hXS, ?_⟩
          cases hyj with
          | inl h => subst h; exact Or.inl rfl
          | inr h => subst h; exact Or.inr rfl
        obtain ⟨c, hc⟩ := compat_pattern yj _ hwal' hhLWentry
        exact ⟨c, fun _ _ => hc⟩
      · exact ⟨false, fun _ h => absurd h hyj⟩
    · exact ⟨false, fun h => absurd h hXS⟩
  have hex2 : ∀ X0, ∃ c : X → Bool, ∀ yj, X0 ∈ S → yj = y1 ∨ yj = y2 →
      ∀ x : X, O1 x (dest X0 yj) (off X0 yj) =
        decide (x.val = yj.val ∨ (c yj = true ∧ x.val = (yj.val + 1) % 5)) :=
    fun X0 => Classical.skolem.mp (hex_c X0)
  obtain ⟨c, hc⟩ := Classical.skolem.mp hex2
  refine ⟨S, y1, y2, c, hSnd, hyne, hSform, ?_,
    fun X0 hXS yj hyj => hc X0 yj hXS hyj, ?_⟩
  · rw [← hEdef]
    exact pack_eq_support O1 E hEnd hzeroE
  · rw [hnR, hEdef]
    have hlen : ∀ (S : List X),
        (S.flatMap fun X =>
          [(dest X y1, off X y1), (dest X y2, off X y2)]).length =
          2 * S.length := by
      intro S
      induction S with
      | nil => rfl
      | cons X S ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
    exact hlen S
structure VSeq (r h : Nat -> Nat) (isK : Nat -> Bool) (n : Nat) : Prop where
  pos : ∀ i, i < n -> 1 <= r i /\ r i <= h i
  stepK : ∀ i, i + 1 < n -> isK i = true ->
    2 <= r i /\ 2 <= r (i + 1) /\ r (i + 1) + r i <= 3 * h i /\
    (r i = 3 -> h i = 3 -> r (i + 1) <= 4) /\
    (r (i + 1) <= 2 -> r i <= 4 /\ r i ≠ 3)
  stepN : ∀ i, i + 1 < n -> isK i = false ->
    11 <= r i + r (i + 1) /\ (r i = 1 -> 11 <= r (i + 1)) /\ (r (i + 1) <= 2 -> 10 <= r i)
  pairNN : ∀ i, i + 2 < n -> isK i = false -> isK (i + 1) = false ->
    r i <= 2 -> r (i + 2) <= 2 -> 11 <= r (i + 1)
  pairNK : ∀ i, i + 2 < n -> isK i = false -> isK (i + 1) = true ->
    r (i + 1) <= 3 -> 10 <= r i
  pairKK : ∀ i, i + 2 < n -> isK i = true -> isK (i + 1) = true ->
    4 <= r i /\ 6 <= h (i + 1) /\ 3 <= r (i + 2)
theorem rowAct_eq_of_rowWal_ne5 {a b : State}
    (hlat : ∀ y z, rW (fun x => a x y z) (fun x => b x y z) ≠ 0) :
    ∀ y z, rA a y z = rA b y z := by
  intro y z
  have hne := hlat y z
  have ha := mof_fom (fun x => a x y z)
  have hb := mof_fom (fun x => b x y z)
  rw [<- ha, <- hb, rowWal_eq_fast] at hne
  have h1 := (lat_table_check (fom (fun x => a x y z)) (fom (fun x => b x y z)) hne).1
  unfold rA; rw [<- ha, <- hb]; exact h1
theorem live_step5 {a b u : State} (e : link a b u) (hl : ∃ x y z, a x y z = true) :
    ∃ x y z, b x y z = true := by
  have hu : ∃ x y z, u x y z = true := Classical.byContradiction fun hno => by
    obtain ⟨x, y, z, ha⟩ := hl
    have hu0 : ∀ x' y' z', u x' y' z' = false := fun x' y' z' => by
      cases h : u x' y' z' with | false => rfl | true => exact absurd ⟨x', y', z', h⟩ hno
    have hcol0 : ∀ x' z', column u x' z' = false := fun x' z' => by
      unfold column; simp [hu0]
    have ha0 : a x y z = false := by rw [e.2]; unfold dT; simp [hu0, hcol0]
    rw [ha0] at ha; cases ha
  obtain ⟨x, y, z, hux⟩ := hu
  exact ⟨y, dest x y, zAdd z (off x y), by rw [sL e]; exact hux⟩
theorem numRows_pos_of_live5 {a : State} (hl : ∃ x y z, a x y z = true) : 1 <= nR a := by
  obtain ⟨x, y, z, hxy⟩ := hl
  have hact : rA a y z = true := rAb hxy
  have h1 : b2n (rA a y z) <= sR a z := by
    unfold sR; exact fa_ge (List.finRange 5) (fun y' => b2n (rA a y' z)) (List.mem_finRange y)
  have h2 : sR a z <= nR a := by
    unfold nR; exact fa_ge (List.finRange 64) (sR a) (List.mem_finRange z)
  rw [hact] at h1; exact Nat.le_trans h1 h2
theorem numRows_ge2_of_even_live5 {a b u : State} (e : link a b u) (hu : even u)
    (hl : ∃ x y z, a x y z = true) : 2 <= nR a /\ 2 <= nR b := by
  have ha_u : a = u := sE e hu
  rw [ha_u] at hl
  obtain ⟨x0, y0, z0, h0⟩ := hl
  have h2a : 2 <= nR a := by
    rw [ha_u]
    have h1 := sr_ge2 hu (rAb h0)
    have h2 : sR u z0 <= nR u :=
      fa_ge (List.finRange 64) (sR u) (List.mem_finRange z0)
    omega
  obtain ⟨y1, hne, h1⟩ := lP (hu x0 z0) h0
  let zA := zAdd z0 (off x0 y0)
  let zB := zAdd z0 (off x0 y1)
  have hzne : zA ≠ zB := fun h => hne (injOff_z z0 x0 y0 x0 y1 h).2.symm
  have haA : rA b (dest x0 y0) zA = true :=
    rAb (show b y0 (dest x0 y0) zA = true by rw [sL e]; exact h0)
  have haB : rA b (dest x0 y1) zB = true :=
    rAb (show b y1 (dest x0 y1) zB = true by rw [sL e]; exact h1)
  have hsA : 1 <= sR b zA := by
    have := fa_ge (List.finRange 5) (fun y' => b2n (rA b y' zA)) (List.mem_finRange (dest x0 y0))
    rw [haA] at this; exact this
  have hsB : 1 <= sR b zB := by
    have := fa_ge (List.finRange 5) (fun y' => b2n (rA b y' zB)) (List.mem_finRange (dest x0 y1))
    rw [haB] at this; exact this
  have h2b := sr_add b hzne
  exact ⟨h2a, by omega⟩
noncomputable def isEvenB5 (u : State) : Bool :=
  @decide (even u) (Classical.propDecidable _)
private theorem isEvenB5_eq_true {u : State} (h : isEvenB5 u = true) : even u :=
  @of_decide_eq_true (even u) (Classical.propDecidable _) h
private theorem isEvenB5_eq_false {u : State} (h : isEvenB5 u = false) : ¬even u :=
  @of_decide_eq_false (even u) (Classical.propDecidable _) h
theorem trail_vseq (n : Nat) (I O U : Nat -> State)
    (hlive : ∃ x y z, O 0 x y z = true)
    (hlink : ∀ i, i + 1 < n -> link (O i) (I (i + 1)) (U i))
    (hlat : ∀ i, i < n -> ∀ y z, rW (fun x => I i x y z) (fun x => O i x y z) ≠ 0) :
    VSeq (fun i => nR (O i)) (fun i => hRW (O i)) (fun i => isEvenB5 (U i)) n := by
  have hact_eq : ∀ i, i < n -> ∀ y z, rA (I i) y z = rA (O i) y z :=
    fun i hi => rowAct_eq_of_rowWal_ne5 (hlat i hi)
  have hnum_eq : ∀ i, i < n -> nR (I i) = nR (O i) := fun i hi => by
    unfold nR; apply sum64_congr; intro z; unfold sR
    apply fa_cg; intro y _; rw [hact_eq i hi y z]
  have hall_live : ∀ i, i < n -> ∃ x y z, O i x y z = true := by
    intro i hi
    induction i with
    | zero => exact hlive
    | succ k ih =>
      obtain ⟨x, y, z, hb⟩ := live_step5 (hlink k (by omega)) (ih (by omega))
      have hact : rA (O (k + 1)) y z = true := by rw [<- hact_eq (k + 1) hi]; exact rAb hb
      obtain ⟨x', hx'⟩ := (rAi (O (k + 1)) y z).mp hact
      exact ⟨x', y, z, hx'⟩
  refine
    { pos := fun i hi => ⟨numRows_pos_of_live5 (hall_live i hi), numRows_le_halfRoundW (O i)⟩
      stepK := fun i hi hk => by
        have hev : even (U i) := isEvenB5_eq_true hk
        have e := hlink i hi
        have h2 := numRows_ge2_of_even_live5 e hev (hall_live i (by omega))
        have hfwd := fwdK_cap e hev
        have hne := hnum_eq (i + 1) (by omega)
        refine ⟨h2.1, by omega, by omega, ?_, ?_⟩
        · intro hr3 hh3
          have := fwdK_cap_33 e hev hr3 hh3; omega
        · intro hb2
          have := revK_cap e hev (by omega); exact ⟨this.2.1, this.2.2⟩
      stepN := fun i hi hn => by
        have hnev : ¬even (U i) := isEvenB5_eq_false hn
        have e := hlink i hi
        have hne := hnum_eq (i + 1) (by omega)
        refine ⟨by have := outside11 e hnev; omega, ?_, ?_⟩
        · intro h1; have := oneRow_ge11 e h1; omega
        · intro hb2; exact narrow e hnev (by omega)
      pairNN := fun i hi hn0 hn1 ha2 hd2 => by
        have h0 : ¬even (U i) := isEvenB5_eq_false hn0
        have h1 : ¬even (U (i + 1)) := isEvenB5_eq_false hn1
        have hne2 := hnum_eq (i + 2) (by omega)
        exact nn_22 (hlink i (by omega)) (hlink (i + 1) (by omega)) h0 h1 ha2 (hne2.symm ▸ hd2)
          (hact_eq (i + 1) (by omega))
      pairNK := fun i hi _ hk1 hc3 => by
        have hv : even (U (i + 1)) := isEvenB5_eq_true hk1
        exact thinReturn (hlink i (by omega)) (hlink (i + 1) (by omega)) (hall_live i (by omega))
          hv (hact_eq (i + 1) (by omega)) hc3
      pairKK := fun i hi hk0 hk1 => by
        have hu : even (U i) := isEvenB5_eq_true hk0
        have hv : even (U (i + 1)) := isEvenB5_eq_true hk1
        have hne2 := hnum_eq (i + 2) (by omega)
        have hkk := kk_bounds (hlink i (by omega)) (hlink (i + 1) (by omega)) hu hv
          (hall_live i (by omega)) (hact_eq (i + 1) (by omega)) (hlat (i + 1) (by omega))
        exact ⟨hkk.1, hkk.2.1, hne2 ▸ hkk.2.2⟩ }
theorem rowAct_eq {a b : State}
    (hlat : ∀ y z, rW (fun x => a x y z) (fun x => b x y z) ≠ 0) :
    ∀ y z, rA a y z = rA b y z := by
  intro y z
  have hne : rWF (fom (fun x => a x y z)) (fom (fun x => b x y z)) ≠ 0 := by
    rw [← rowWal_eq_fast, mof_fom, mof_fom]
    exact hlat y z
  have h := (lat_table_check (fom (fun x => a x y z))
    (fom (fun x => b x y z)) hne).1
  rwa [mof_fom, mof_fom] at h
theorem live_step {a b u : State} (e : link a b u)
    (hl : ∃ x y z, a x y z = true) : ∃ x y z, b x y z = true := by
  have hu : ∃ x y z, u x y z = true :=
    Classical.byContradiction fun hno => by
      obtain ⟨x, y, z, ha⟩ := hl
      have hu0 : ∀ x' y' z', u x' y' z' = false := fun x' y' z' => by
        cases h : u x' y' z' with
        | false => rfl
        | true => exact absurd ⟨x', y', z', h⟩ hno
      rw [e.2] at ha
      unfold dT column at ha
      simp [hu0] at ha
  obtain ⟨x, y, z, hb⟩ := hu
  exact ⟨y, dest x y, zAdd z (off x y), by rw [sL e]; exact hb⟩
theorem numRows_pos {a : State} (hl : ∃ x y z, a x y z = true) :
    1 ≤ nR a := by
  obtain ⟨x, y, z, hxy⟩ := hl
  exact Nat.le_trans (sliceRows_ge_one (rAb hxy)) (sliceRows_le_numRows a z)
theorem dual_count {A B C U : State} {n c : Nat} (e : link A B U)
    (hpackA : pack A = n) (hconv : convK (acol n) = c)
    (hnum : nR B = nR C) : countRows (dualFast n c) = nR C := by
  calc countRows (dualFast n c) = countRows (pack B) := by
        rw [link_pack_dual e, dualP_eq_dualFast, hpackA, hconv]
    _ = nR B := countRows_pack B
    _ = nR C := hnum
theorem entryN2_dest_off (A yj : X) (c : Bool) :
    entryN2 yj.val (dest A yj).val (off A yj).val c =
      entryN A.val yj.val c := by
  unfold entryN destN dest
  rw [offN_eq_off A yj]
theorem pack_eq_f1 {O1 : State} {x0 y1 y2 : X} {c : X → X → Bool}
    (hpack : pack O1 = ([x0].flatMap fun X =>
      [(dest X y1, off X y1), (dest X y2, off X y2)]).foldl
      (fun acc p => acc ^^^ patPack (fun x => O1 x p.1 p.2) p.1.val p.2.val) 0)
    (hcompat : ∀ X0 ∈ [x0], ∀ yj, yj = y1 ∨ yj = y2 → ∀ x : X,
      O1 x (dest X0 yj) (off X0 yj) =
        decide (x.val = yj.val ∨ (c X0 yj = true ∧ x.val = (yj.val + 1) % 5))) :
    pack O1 = f1n x0.val y1.val y2.val (c x0 y1) (c x0 y2) := by
  rw [hpack]
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_xor]
  unfold f1n
  rw [patPack_eq_entryN2 (c x0 y1) y1.isLt (dest x0 y1).isLt (off x0 y1).isLt
      (hcompat x0 (by simp) y1 (Or.inl rfl)),
    patPack_eq_entryN2 (c x0 y2) y2.isLt (dest x0 y2).isLt (off x0 y2).isLt
      (hcompat x0 (by simp) y2 (Or.inr rfl)),
    entryN2_dest_off, entryN2_dest_off]
theorem pack_eq_f2 {O1 : State} {x0 y1 y2 : X} {c : X → X → Bool}
    (hpack : pack O1 = ([x0, xy (x0.val + 1)].flatMap fun X =>
      [(dest X y1, off X y1), (dest X y2, off X y2)]).foldl
      (fun acc p => acc ^^^ patPack (fun x => O1 x p.1 p.2) p.1.val p.2.val) 0)
    (hcompat : ∀ X0 ∈ [x0, xy (x0.val + 1)], ∀ yj, yj = y1 ∨ yj = y2 →
      ∀ x : X, O1 x (dest X0 yj) (off X0 yj) =
        decide (x.val = yj.val ∨ (c X0 yj = true ∧ x.val = (yj.val + 1) % 5))) :
    pack O1 = f2n x0.val y1.val y2.val (c x0 y1) (c x0 y2)
      (c (xy (x0.val + 1)) y1) (c (xy (x0.val + 1)) y2) := by
  rw [hpack]
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_xor]
  unfold f2n
  rw [patPack_eq_entryN2 (c x0 y1) y1.isLt (dest x0 y1).isLt (off x0 y1).isLt
      (hcompat x0 (by simp) y1 (Or.inl rfl)),
    patPack_eq_entryN2 (c x0 y2) y2.isLt (dest x0 y2).isLt (off x0 y2).isLt
      (hcompat x0 (by simp) y2 (Or.inr rfl)),
    patPack_eq_entryN2 (c (xy (x0.val + 1)) y1) y1.isLt
      (dest (xy (x0.val + 1)) y1).isLt (off (xy (x0.val + 1)) y1).isLt
      (hcompat (xy (x0.val + 1)) (by simp) y1 (Or.inl rfl)),
    patPack_eq_entryN2 (c (xy (x0.val + 1)) y2) y2.isLt
      (dest (xy (x0.val + 1)) y2).isLt (off (xy (x0.val + 1)) y2).isLt
      (hcompat (xy (x0.val + 1)) (by simp) y2 (Or.inr rfl)),
    entryN2_dest_off, entryN2_dest_off, entryN2_dest_off, entryN2_dest_off]
  rfl
theorem profile5 (r h : Nat -> Nat) (k : Nat -> Bool)
    (pos : ∀ i, i < 5 -> 1 <= r i /\ r i <= h i)
    (stepK : ∀ i, i + 1 < 5 -> k i = true ->
      2 <= r i /\ 2 <= r (i+1) /\ r (i+1) + r i <= 3 * h i /\
      (r i = 3 -> h i = 3 -> r (i+1) <= 4) /\
      (r (i+1) <= 2 -> r i <= 4 /\ r i ≠ 3))
    (stepN : ∀ i, i + 1 < 5 -> k i = false ->
      11 <= r i + r (i+1) /\ (r i = 1 -> 11 <= r (i+1)) /\ (r (i+1) <= 2 -> 10 <= r i))
    (pairNN : ∀ i, i + 2 < 5 -> k i = false -> k (i+1) = false ->
      r i <= 2 -> r (i+2) <= 2 -> 11 <= r (i+1))
    (pairNK : ∀ i, i + 2 < 5 -> k i = false -> k (i+1) = true ->
      r (i+1) <= 3 -> 10 <= r i)
    (pairKK : ∀ i, i + 2 < 5 -> k i = true -> k (i+1) = true ->
      4 <= r i /\ 6 <= h (i+1) /\ 3 <= r (i+2))
    (hsum : h 0 + h 1 + h 2 + h 3 + h 4 <= 19) :
    (r 0 = 2 /\ h 0 = 2 /\ h 1 = r 1 /\ h 2 = r 2 /\ h 3 = r 3 /\ h 4 = r 4 /\ r 4 = 2 /\
     ((r 1 = 2 /\ r 2 = 11 /\ r 3 = 2) \/ (r 1 = 2 /\ r 2 = 9 /\ r 3 = 4) \/
      (r 1 = 3 /\ r 2 = 10 /\ r 3 = 2) \/ (r 1 = 3 /\ r 2 = 8 /\ r 3 = 4) \/
      (r 1 = 4 /\ r 2 = 7 /\ r 3 = 4))) := by
  have p0 := pos 0 (by decide); have p1 := pos 1 (by decide)
  have p2 := pos 2 (by decide); have p3 := pos 3 (by decide)
  have p4 := pos 4 (by decide)
  cases hk0 : k 0 <;> cases hk1 : k 1 <;> cases hk2 : k 2 <;> cases hk3 : k 3
  ·
    have s0 := stepN 0 (by decide) hk0
    have s1 := stepN 1 (by decide) hk1
    have s2 := stepN 2 (by decide) hk2
    have s3 := stepN 3 (by decide) hk3
    have q0 := pairNN 0 (by decide) hk0 hk1
    have q1 := pairNN 1 (by decide) hk1 hk2
    have q2 := pairNN 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepN 0 (by decide) hk0
    have s1 := stepN 1 (by decide) hk1
    have s2 := stepN 2 (by decide) hk2
    have s3 := stepK 3 (by decide) hk3
    have q0 := pairNN 0 (by decide) hk0 hk1
    have q1 := pairNN 1 (by decide) hk1 hk2
    have q2 := pairNK 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepN 0 (by decide) hk0
    have s1 := stepN 1 (by decide) hk1
    have s2 := stepK 2 (by decide) hk2
    have s3 := stepN 3 (by decide) hk3
    have q0 := pairNN 0 (by decide) hk0 hk1
    have q1 := pairNK 1 (by decide) hk1 hk2
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepN 0 (by decide) hk0
    have s1 := stepN 1 (by decide) hk1
    have s2 := stepK 2 (by decide) hk2
    have s3 := stepK 3 (by decide) hk3
    have q0 := pairNN 0 (by decide) hk0 hk1
    have q1 := pairNK 1 (by decide) hk1 hk2
    have q2 := pairKK 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepN 0 (by decide) hk0
    have s1 := stepK 1 (by decide) hk1
    have s2 := stepN 2 (by decide) hk2
    have s3 := stepN 3 (by decide) hk3
    have q0 := pairNK 0 (by decide) hk0 hk1
    have q2 := pairNN 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepN 0 (by decide) hk0
    have s1 := stepK 1 (by decide) hk1
    have s2 := stepN 2 (by decide) hk2
    have s3 := stepK 3 (by decide) hk3
    have q0 := pairNK 0 (by decide) hk0 hk1
    have q2 := pairNK 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepN 0 (by decide) hk0
    have s1 := stepK 1 (by decide) hk1
    have s2 := stepK 2 (by decide) hk2
    have s3 := stepN 3 (by decide) hk3
    have q0 := pairNK 0 (by decide) hk0 hk1
    have q1 := pairKK 1 (by decide) hk1 hk2
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepN 0 (by decide) hk0
    have s1 := stepK 1 (by decide) hk1
    have s2 := stepK 2 (by decide) hk2
    have s3 := stepK 3 (by decide) hk3
    have q0 := pairNK 0 (by decide) hk0 hk1
    have q1 := pairKK 1 (by decide) hk1 hk2
    have q2 := pairKK 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepK 0 (by decide) hk0
    have s1 := stepN 1 (by decide) hk1
    have s2 := stepN 2 (by decide) hk2
    have s3 := stepN 3 (by decide) hk3
    have q1 := pairNN 1 (by decide) hk1 hk2
    have q2 := pairNN 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepK 0 (by decide) hk0
    have s1 := stepN 1 (by decide) hk1
    have s2 := stepN 2 (by decide) hk2
    have s3 := stepK 3 (by decide) hk3
    have q1 := pairNN 1 (by decide) hk1 hk2
    have q2 := pairNK 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepK 0 (by decide) hk0
    have s1 := stepN 1 (by decide) hk1
    have s2 := stepK 2 (by decide) hk2
    have s3 := stepN 3 (by decide) hk3
    have q1 := pairNK 1 (by decide) hk1 hk2
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepK 0 (by decide) hk0
    have s1 := stepN 1 (by decide) hk1
    have s2 := stepK 2 (by decide) hk2
    have s3 := stepK 3 (by decide) hk3
    have q1 := pairNK 1 (by decide) hk1 hk2
    have q2 := pairKK 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepK 0 (by decide) hk0
    have s1 := stepK 1 (by decide) hk1
    have s2 := stepN 2 (by decide) hk2
    have s3 := stepN 3 (by decide) hk3
    have q0 := pairKK 0 (by decide) hk0 hk1
    have q2 := pairNN 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepK 0 (by decide) hk0
    have s1 := stepK 1 (by decide) hk1
    have s2 := stepN 2 (by decide) hk2
    have s3 := stepK 3 (by decide) hk3
    have q0 := pairKK 0 (by decide) hk0 hk1
    have q2 := pairNK 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepK 0 (by decide) hk0
    have s1 := stepK 1 (by decide) hk1
    have s2 := stepK 2 (by decide) hk2
    have s3 := stepN 3 (by decide) hk3
    have q0 := pairKK 0 (by decide) hk0 hk1
    have q1 := pairKK 1 (by decide) hk1 hk2
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega
  ·
    have s0 := stepK 0 (by decide) hk0
    have s1 := stepK 1 (by decide) hk1
    have s2 := stepK 2 (by decide) hk2
    have s3 := stepK 3 (by decide) hk3
    have q0 := pairKK 0 (by decide) hk0 hk1
    have q1 := pairKK 1 (by decide) hk1 hk2
    have q2 := pairKK 2 (by decide) hk2 hk3
    have e1 : r (0+1) = r 1 := rfl
    have e2 : r (1+1) = r 2 := rfl
    have e3 : r (2+1) = r 3 := rfl
    have e4 : r (3+1) = r 4 := rfl
    have e5 : r (0+2) = r 2 := rfl
    have e6 : r (1+2) = r 3 := rfl
    have e7 : r (2+2) = r 4 := rfl
    have e8 : h (0+1) = h 1 := rfl
    have e9 : h (1+1) = h 2 := rfl
    have e10 : h (2+1) = h 3 := rfl
    omega

theorem nR_eq_of_rA {a b : State} (h : ∀ y z, rA a y z = rA b y z) :
    nR a = nR b := by
  unfold nR sR sum64 sum5
  apply fa_cg
  intro z _
  apply fa_cg
  intro y _
  rw [h y z]

theorem slice2_of_even {a : State} (he : even a) (hn : nR a = 2) :
    ∃ z0 : Z, sR a z0 = 2 ∧ ∀ z : Z, z ≠ z0 → sR a z = 0 := by
  have hex : ∃ z : Z, sR a z ≠ 0 := by
    refine Classical.byContradiction fun hno => ?_
    have hno : ∀ z : Z, sR a z = 0 := fun z =>
      Classical.byContradiction fun hz => hno ⟨z, hz⟩
    have : nR a = 0 := by
      unfold nR sum64
      calc (List.finRange 64).foldl (fun acc z => acc + sR a z) 0
          = (List.finRange 64).foldl (fun acc _ => acc + 0) 0 := by
            apply fa_cg
            intro z _
            rw [hno z]
        _ = 0 := by rw [foldl_add_const]; simp
    omega
  obtain ⟨z0, hz0⟩ := hex
  have hact : ∃ y : X, rA a y z0 = true := by
    refine Classical.byContradiction fun hno => ?_
    have hno : ∀ y : X, rA a y z0 ≠ true := fun y hy => hno ⟨y, hy⟩
    have : ∀ y : X, rA a y z0 = false := fun y => by
      cases h : rA a y z0 with
      | false => rfl
      | true => exact absurd h (hno y)
    exact hz0 ((sr_z0 a z0).mpr this)
  obtain ⟨y, hy⟩ := hact
  have hge := sr_ge2 he hy
  have hle := sliceRows_le_numRows a z0
  refine ⟨z0, by omega, fun z hz => ?_⟩
  have h := sr_add a hz
  omega


theorem exc_pack_O2 {O2 I2 : State}
    (hpackI : pack I2 = dualP (f1n 3 1 4 false true))
    (hact : ∀ y z, rA I2 y z = rA O2 y z)
    (hwal : ∀ y z, rW (fun x => I2 x y z) (fun x => O2 x y z) ≠ 0)
    (hh : hRW O2 = nR O2) :
    ∃ c1 c2 c3 c4 c5 c6 c7 c8 c9 : Bool,
      pack O2 = fEn c1 c2 c3 c4 c5 c6 c7 c8 c9 := by
  have hrow1 : ∀ x : X, I2 x ⟨0, by decide⟩ ⟨6, by decide⟩ =
      decide (x.val = 4) := by
    intro x
    rw [← pack_testBit_fin I2 x ⟨0, by decide⟩ ⟨6, by decide⟩, hpackI]
    have hc : ∀ x : Fin 5, (dualP (f1n 3 1 4 false true)).testBit
        (idxN x.val 0 6) = decide (x.val = 4) := by decide +kernel
    exact hc x
  have hrow2 : ∀ x : X, I2 x ⟨0, by decide⟩ ⟨35, by decide⟩ =
      decide (x.val = 1) := by
    intro x
    rw [← pack_testBit_fin I2 x ⟨0, by decide⟩ ⟨35, by decide⟩, hpackI]
    have hc : ∀ x : Fin 5, (dualP (f1n 3 1 4 false true)).testBit
        (idxN x.val 0 35) = decide (x.val = 1) := by decide +kernel
    exact hc x
  have hrow3 : ∀ x : X, I2 x ⟨1, by decide⟩ ⟨12, by decide⟩ =
      decide (x.val = 1) := by
    intro x
    rw [← pack_testBit_fin I2 x ⟨1, by decide⟩ ⟨12, by decide⟩, hpackI]
    have hc : ∀ x : Fin 5, (dualP (f1n 3 1 4 false true)).testBit
        (idxN x.val 1 12) = decide (x.val = 1) := by decide +kernel
    exact hc x
  have hrow4 : ∀ x : X, I2 x ⟨1, by decide⟩ ⟨36, by decide⟩ =
      decide (x.val = 3) := by
    intro x
    rw [← pack_testBit_fin I2 x ⟨1, by decide⟩ ⟨36, by decide⟩, hpackI]
    have hc : ∀ x : Fin 5, (dualP (f1n 3 1 4 false true)).testBit
        (idxN x.val 1 36) = decide (x.val = 3) := by decide +kernel
    exact hc x
  have hrow5 : ∀ x : X, I2 x ⟨2, by decide⟩ ⟨56, by decide⟩ =
      decide (x.val = 0) := by
    intro x
    rw [← pack_testBit_fin I2 x ⟨2, by decide⟩ ⟨56, by decide⟩, hpackI]
    have hc : ∀ x : Fin 5, (dualP (f1n 3 1 4 false true)).testBit
        (idxN x.val 2 56) = decide (x.val = 0) := by decide +kernel
    exact hc x
  have hrow6 : ∀ x : X, I2 x ⟨3, by decide⟩ ⟨1, by decide⟩ =
      decide (x.val = 2) := by
    intro x
    rw [← pack_testBit_fin I2 x ⟨3, by decide⟩ ⟨1, by decide⟩, hpackI]
    have hc : ∀ x : Fin 5, (dualP (f1n 3 1 4 false true)).testBit
        (idxN x.val 3 1) = decide (x.val = 2) := by decide +kernel
    exact hc x
  have hrow7 : ∀ x : X, I2 x ⟨3, by decide⟩ ⟨19, by decide⟩ =
      decide (x.val = 0) := by
    intro x
    rw [← pack_testBit_fin I2 x ⟨3, by decide⟩ ⟨19, by decide⟩, hpackI]
    have hc : ∀ x : Fin 5, (dualP (f1n 3 1 4 false true)).testBit
        (idxN x.val 3 19) = decide (x.val = 0) := by decide +kernel
    exact hc x
  have hrow8 : ∀ x : X, I2 x ⟨4, by decide⟩ ⟨31, by decide⟩ =
      decide (x.val = 2) := by
    intro x
    rw [← pack_testBit_fin I2 x ⟨4, by decide⟩ ⟨31, by decide⟩, hpackI]
    have hc : ∀ x : Fin 5, (dualP (f1n 3 1 4 false true)).testBit
        (idxN x.val 4 31) = decide (x.val = 2) := by decide +kernel
    exact hc x
  have hrow9 : ∀ x : X, I2 x ⟨4, by decide⟩ ⟨33, by decide⟩ =
      decide (x.val = 3) := by
    intro x
    rw [← pack_testBit_fin I2 x ⟨4, by decide⟩ ⟨33, by decide⟩, hpackI]
    have hc : ∀ x : Fin 5, (dualP (f1n 3 1 4 false true)).testBit
        (idxN x.val 4 33) = decide (x.val = 3) := by decide +kernel
    exact hc x
  obtain ⟨c1, hc1⟩ := compat_pattern ⟨4, by decide⟩
    (fun x => O2 x ⟨0, by decide⟩ ⟨6, by decide⟩)
    (by
      have hfun : (fun x => I2 x ⟨0, by decide⟩ ⟨6, by decide⟩) =
          (fun x => decide (x = ⟨4, by decide⟩)) := by
        funext x
        rw [hrow1 x]
        congr 1
        exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [← hfun]
      exact hwal ⟨0, by decide⟩ ⟨6, by decide⟩)
    (halfLatW_eq1_of_eq hh (by
      rw [← hact ⟨0, by decide⟩ ⟨6, by decide⟩]
      exact rAb (by rw [hrow1 ⟨4, by decide⟩]; decide)))
  obtain ⟨c2, hc2⟩ := compat_pattern ⟨1, by decide⟩
    (fun x => O2 x ⟨0, by decide⟩ ⟨35, by decide⟩)
    (by
      have hfun : (fun x => I2 x ⟨0, by decide⟩ ⟨35, by decide⟩) =
          (fun x => decide (x = ⟨1, by decide⟩)) := by
        funext x
        rw [hrow2 x]
        congr 1
        exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [← hfun]
      exact hwal ⟨0, by decide⟩ ⟨35, by decide⟩)
    (halfLatW_eq1_of_eq hh (by
      rw [← hact ⟨0, by decide⟩ ⟨35, by decide⟩]
      exact rAb (by rw [hrow2 ⟨1, by decide⟩]; decide)))
  obtain ⟨c3, hc3⟩ := compat_pattern ⟨1, by decide⟩
    (fun x => O2 x ⟨1, by decide⟩ ⟨12, by decide⟩)
    (by
      have hfun : (fun x => I2 x ⟨1, by decide⟩ ⟨12, by decide⟩) =
          (fun x => decide (x = ⟨1, by decide⟩)) := by
        funext x
        rw [hrow3 x]
        congr 1
        exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [← hfun]
      exact hwal ⟨1, by decide⟩ ⟨12, by decide⟩)
    (halfLatW_eq1_of_eq hh (by
      rw [← hact ⟨1, by decide⟩ ⟨12, by decide⟩]
      exact rAb (by rw [hrow3 ⟨1, by decide⟩]; decide)))
  obtain ⟨c4, hc4⟩ := compat_pattern ⟨3, by decide⟩
    (fun x => O2 x ⟨1, by decide⟩ ⟨36, by decide⟩)
    (by
      have hfun : (fun x => I2 x ⟨1, by decide⟩ ⟨36, by decide⟩) =
          (fun x => decide (x = ⟨3, by decide⟩)) := by
        funext x
        rw [hrow4 x]
        congr 1
        exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [← hfun]
      exact hwal ⟨1, by decide⟩ ⟨36, by decide⟩)
    (halfLatW_eq1_of_eq hh (by
      rw [← hact ⟨1, by decide⟩ ⟨36, by decide⟩]
      exact rAb (by rw [hrow4 ⟨3, by decide⟩]; decide)))
  obtain ⟨c5, hc5⟩ := compat_pattern ⟨0, by decide⟩
    (fun x => O2 x ⟨2, by decide⟩ ⟨56, by decide⟩)
    (by
      have hfun : (fun x => I2 x ⟨2, by decide⟩ ⟨56, by decide⟩) =
          (fun x => decide (x = ⟨0, by decide⟩)) := by
        funext x
        rw [hrow5 x]
        congr 1
        exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [← hfun]
      exact hwal ⟨2, by decide⟩ ⟨56, by decide⟩)
    (halfLatW_eq1_of_eq hh (by
      rw [← hact ⟨2, by decide⟩ ⟨56, by decide⟩]
      exact rAb (by rw [hrow5 ⟨0, by decide⟩]; decide)))
  obtain ⟨c6, hc6⟩ := compat_pattern ⟨2, by decide⟩
    (fun x => O2 x ⟨3, by decide⟩ ⟨1, by decide⟩)
    (by
      have hfun : (fun x => I2 x ⟨3, by decide⟩ ⟨1, by decide⟩) =
          (fun x => decide (x = ⟨2, by decide⟩)) := by
        funext x
        rw [hrow6 x]
        congr 1
        exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [← hfun]
      exact hwal ⟨3, by decide⟩ ⟨1, by decide⟩)
    (halfLatW_eq1_of_eq hh (by
      rw [← hact ⟨3, by decide⟩ ⟨1, by decide⟩]
      exact rAb (by rw [hrow6 ⟨2, by decide⟩]; decide)))
  obtain ⟨c7, hc7⟩ := compat_pattern ⟨0, by decide⟩
    (fun x => O2 x ⟨3, by decide⟩ ⟨19, by decide⟩)
    (by
      have hfun : (fun x => I2 x ⟨3, by decide⟩ ⟨19, by decide⟩) =
          (fun x => decide (x = ⟨0, by decide⟩)) := by
        funext x
        rw [hrow7 x]
        congr 1
        exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [← hfun]
      exact hwal ⟨3, by decide⟩ ⟨19, by decide⟩)
    (halfLatW_eq1_of_eq hh (by
      rw [← hact ⟨3, by decide⟩ ⟨19, by decide⟩]
      exact rAb (by rw [hrow7 ⟨0, by decide⟩]; decide)))
  obtain ⟨c8, hc8⟩ := compat_pattern ⟨2, by decide⟩
    (fun x => O2 x ⟨4, by decide⟩ ⟨31, by decide⟩)
    (by
      have hfun : (fun x => I2 x ⟨4, by decide⟩ ⟨31, by decide⟩) =
          (fun x => decide (x = ⟨2, by decide⟩)) := by
        funext x
        rw [hrow8 x]
        congr 1
        exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [← hfun]
      exact hwal ⟨4, by decide⟩ ⟨31, by decide⟩)
    (halfLatW_eq1_of_eq hh (by
      rw [← hact ⟨4, by decide⟩ ⟨31, by decide⟩]
      exact rAb (by rw [hrow8 ⟨2, by decide⟩]; decide)))
  obtain ⟨c9, hc9⟩ := compat_pattern ⟨3, by decide⟩
    (fun x => O2 x ⟨4, by decide⟩ ⟨33, by decide⟩)
    (by
      have hfun : (fun x => I2 x ⟨4, by decide⟩ ⟨33, by decide⟩) =
          (fun x => decide (x = ⟨3, by decide⟩)) := by
        funext x
        rw [hrow9 x]
        congr 1
        exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [← hfun]
      exact hwal ⟨4, by decide⟩ ⟨33, by decide⟩)
    (halfLatW_eq1_of_eq hh (by
      rw [← hact ⟨4, by decide⟩ ⟨33, by decide⟩]
      exact rAb (by rw [hrow9 ⟨3, by decide⟩]; decide)))
  have hpat1 : patPack (fun x => O2 x ⟨0, by decide⟩ ⟨6, by decide⟩)
      0 6 = entryN2 4 0 6 c1 :=
    patPack_eq_entryN2 c1 (by decide) (by decide) (by decide) hc1
  have hpat2 : patPack (fun x => O2 x ⟨0, by decide⟩ ⟨35, by decide⟩)
      0 35 = entryN2 1 0 35 c2 :=
    patPack_eq_entryN2 c2 (by decide) (by decide) (by decide) hc2
  have hpat3 : patPack (fun x => O2 x ⟨1, by decide⟩ ⟨12, by decide⟩)
      1 12 = entryN2 1 1 12 c3 :=
    patPack_eq_entryN2 c3 (by decide) (by decide) (by decide) hc3
  have hpat4 : patPack (fun x => O2 x ⟨1, by decide⟩ ⟨36, by decide⟩)
      1 36 = entryN2 3 1 36 c4 :=
    patPack_eq_entryN2 c4 (by decide) (by decide) (by decide) hc4
  have hpat5 : patPack (fun x => O2 x ⟨2, by decide⟩ ⟨56, by decide⟩)
      2 56 = entryN2 0 2 56 c5 :=
    patPack_eq_entryN2 c5 (by decide) (by decide) (by decide) hc5
  have hpat6 : patPack (fun x => O2 x ⟨3, by decide⟩ ⟨1, by decide⟩)
      3 1 = entryN2 2 3 1 c6 :=
    patPack_eq_entryN2 c6 (by decide) (by decide) (by decide) hc6
  have hpat7 : patPack (fun x => O2 x ⟨3, by decide⟩ ⟨19, by decide⟩)
      3 19 = entryN2 0 3 19 c7 :=
    patPack_eq_entryN2 c7 (by decide) (by decide) (by decide) hc7
  have hpat8 : patPack (fun x => O2 x ⟨4, by decide⟩ ⟨31, by decide⟩)
      4 31 = entryN2 2 4 31 c8 :=
    patPack_eq_entryN2 c8 (by decide) (by decide) (by decide) hc8
  have hpat9 : patPack (fun x => O2 x ⟨4, by decide⟩ ⟨33, by decide⟩)
      4 33 = entryN2 3 4 33 c9 :=
    patPack_eq_entryN2 c9 (by decide) (by decide) (by decide) hc9
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, ?_⟩
  have hzero : ∀ p ∈ aR, p ∉ [(⟨0, by decide⟩, ⟨6, by decide⟩), (⟨0, by decide⟩, ⟨35, by decide⟩), (⟨1, by decide⟩, ⟨12, by decide⟩), (⟨1, by decide⟩, ⟨36, by decide⟩), (⟨2, by decide⟩, ⟨56, by decide⟩), (⟨3, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨19, by decide⟩), (⟨4, by decide⟩, ⟨31, by decide⟩), (⟨4, by decide⟩, ⟨33, by decide⟩)] →
      rA O2 p.1 p.2 = false := by
    intro p _ hpL
    cases hr : rA O2 p.1 p.2 with
    | false => rfl
    | true =>
      exfalso
      apply hpL
      have hrI : rA I2 p.1 p.2 = true := by rw [hact]; exact hr
      obtain ⟨x, hx⟩ := (rAi I2 p.1 p.2).mp hrI
      have hbit : (dualP (f1n 3 1 4 false true)).testBit
          (idxN x.val p.1.val p.2.val) = true := by
        rw [← hpackI, pack_testBit_fin I2 x p.1 p.2]
        exact hx
      have hc : ∀ x : Fin 5, ∀ y : Fin 5, ∀ z : Fin 64,
          (dualP (f1n 3 1 4 false true)).testBit (idxN x.val y.val z.val) =
            true →
          (y.val, z.val) ∈ [(0,6),(0,35),(1,12),(1,36),(2,56),(3,1),
            (3,19),(4,31),(4,33)] := by decide +kernel
      have hmem := hc x p.1 p.2 hbit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with h | h | h | h | h | h | h | h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        exact Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2)))
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))))
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2)))))
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))))))
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2)))))))
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))))))))
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2)))))))))
      · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext (Fin.ext h1) (Fin.ext h2)))))))))
  rw [pack_eq_support O2 _ (by decide) hzero]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor]
  unfold fEn
  rw [hpat1, hpat2, hpat3, hpat4, hpat5, hpat6, hpat7, hpat8, hpat9]

theorem no_profile {O0 O1 O2 O3 I1 I2 I3 U0 U1 U2 : State}
    (e0 : link O0 I1 U0) (e1 : link O1 I2 U1) (e2 : link O2 I3 U2)
    (heven : even U0)
    (hact1 : ∀ y z, rA I1 y z = rA O1 y z)
    (hact2 : ∀ y z, rA I2 y z = rA O2 y z)
    (hact3 : ∀ y z, rA I3 y z = rA O3 y z)
    (hwal1 : ∀ y z, rW (fun x => I1 x y z) (fun x => O1 x y z) ≠ 0)
    (hwal2 : ∀ y z, rW (fun x => I2 x y z) (fun x => O2 x y z) ≠ 0)
    (hn0 : nR O0 = 2) (hh0 : hRW O0 = 2)
    (hh1 : hRW O1 = nR O1) (hh2 : hRW O2 = nR O2)
    (hprof : (nR O1 = 2 ∧ nR O2 = 11 ∧ nR O3 = 2) ∨
      (nR O1 = 2 ∧ nR O2 = 9 ∧ nR O3 = 4) ∨
      (nR O1 = 3 ∧ nR O2 = 10 ∧ nR O3 = 2) ∨
      (nR O1 = 3 ∧ nR O2 = 8 ∧ nR O3 = 4) ∨
      (nR O1 = 4 ∧ nR O2 = 7 ∧ nR O3 = 4)) : False := by
  have hO0 : O0 = U0 := sE e0 heven
  obtain ⟨z0, hz0, hother⟩ := slice2_of_even (hO0 ▸ heven) hn0
  have hzsub0 : zSub 0 (zSub 0 z0) = z0 := by
    apply Fin.ext
    simp only [zSub]
    have := z0.isLt
    omega
  have hsR0 : sR (shiftS (zSub 0 z0) O0) 0 = 2 := by
    show sR O0 (zSub 0 (zSub 0 z0)) = 2
    rw [hzsub0]
    exact hz0
  have hsRother : ∀ z : Z, z ≠ 0 → sR (shiftS (zSub 0 z0) O0) z = 0 := by
    intro z hz
    show sR O0 (zSub z (zSub 0 z0)) = 0
    apply hother
    intro h
    apply hz
    have h1 : z = zAdd z0 (zSub 0 z0) := by
      calc z = zAdd (zSub z (zSub 0 z0)) (zSub 0 z0) :=
            (zAdd_zSub z (zSub 0 z0)).symm
        _ = zAdd z0 (zSub 0 z0) := by rw [h]
    have h2 : zAdd z0 (zSub 0 z0) = 0 := by
      rw [zAdd_comm]
      exact zAdd_zSub 0 z0
    rw [h1, h2]
  obtain ⟨S, y1, y2, c, hSnd, hyne, hSform, hpack, hcompat, hnR1s⟩ :=
    classify_gen (link_shift e0 (zSub 0 z0)) ((even_shift (zSub 0 z0) U0).mpr heven) hsR0 hsRother
      (by show hRW (shiftS (zSub 0 z0) O0) = 2; rw [hRW_shift]; exact hh0)
      (fun y z => hact1 y (zSub z (zSub 0 z0)))
      (fun y z => hwal1 y (zSub z (zSub 0 z0)))
      (by show hRW (shiftS (zSub 0 z0) O1) = nR (shiftS (zSub 0 z0) O1); rw [hRW_shift, nR_shift]; exact hh1)
  have hnR1 : nR O1 = 2 * S.length := by
    rw [← nR_shift (zSub 0 z0) O1]
    exact hnR1s
  obtain ⟨x0, hS⟩ := hSform
  rcases hprof with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- (2,11,2)
    have hS1 : S = [x0] := by
      cases hS with
      | inl h => exact h
      | inr h => rw [h] at hnR1; simp only [List.length_cons, List.length_nil] at hnR1; omega
    have hpack1 : pack (shiftS (zSub 0 z0) O1) =
        f1n x0.val y1.val y2.val (c x0 y1) (c x0 y2) :=
      pack_eq_f1 (hS1 ▸ hpack) (hS1 ▸ hcompat)
    have hcount : case1 x0.val y1.val y2.val (c x0 y1) (c x0 y2) = 11 := by
      have h := dual_count (link_shift e1 (zSub 0 z0)) hpack1
        (convK_acol_f1 (c x0 y1) (c x0 y2) x0.isLt y1.isLt y2.isLt)
        (by show nR (shiftS (zSub 0 z0) I2) = nR O2; rw [nR_shift]; exact nR_eq_of_rA hact2)
      rw [h2] at h
      exact h
    exact (case1_spec (c x0 y1) (c x0 y2) x0.isLt y1.isLt y2.isLt).1 hcount
  · -- (2,9,4) exceptional
    have hS1 : S = [x0] := by
      cases hS with
      | inl h => exact h
      | inr h => rw [h] at hnR1; simp only [List.length_cons, List.length_nil] at hnR1; omega
    have hpack1 : pack (shiftS (zSub 0 z0) O1) =
        f1n x0.val y1.val y2.val (c x0 y1) (c x0 y2) :=
      pack_eq_f1 (hS1 ▸ hpack) (hS1 ▸ hcompat)
    have hcount : case1 x0.val y1.val y2.val (c x0 y1) (c x0 y2) = 9 := by
      have h := dual_count (link_shift e1 (zSub 0 z0)) hpack1
        (convK_acol_f1 (c x0 y1) (c x0 y2) x0.isLt y1.isLt y2.isLt)
        (by show nR (shiftS (zSub 0 z0) I2) = nR O2; rw [nR_shift]; exact nR_eq_of_rA hact2)
      rw [h2] at h
      exact h
    have hpar := (case1_spec (c x0 y1) (c x0 y2) x0.isLt y1.isLt y2.isLt).2 hcount
    have hpackExc : pack (shiftS (zSub 0 z0) O1) = f1n 3 1 4 false true := by
      cases hpar with
      | inl h =>
        obtain ⟨hx, hy1, hy2, hc1, hc2⟩ := h
        rw [hpack1, hx, hy1, hy2, hc1, hc2]
      | inr h =>
        obtain ⟨hx, hy1, hy2, hc1, hc2⟩ := h
        rw [hpack1, hx, hy1, hy2, hc1, hc2]
        unfold f1n
        rw [Nat.xor_comm]
    have hpackI2 : pack (shiftS (zSub 0 z0) I2) = dualP (f1n 3 1 4 false true) := by
      rw [link_pack_dual (link_shift e1 (zSub 0 z0)), hpackExc]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hpackO2⟩ :=
      exc_pack_O2 hpackI2
        (fun y z => hact2 y (zSub z (zSub 0 z0)))
        (fun y z => hwal2 y (zSub z (zSub 0 z0)))
        (by show hRW (shiftS (zSub 0 z0) O2) = nR (shiftS (zSub 0 z0) O2); rw [hRW_shift, nR_shift]; exact hh2)
    have hcountE : caseE c1 c2 c3 c4 c5 c6 c7 c8 c9 = 4 := by
      have h := dual_count (link_shift e2 (zSub 0 z0)) hpackO2
        (convK_acol_fE c1 c2 c3 c4 c5 c6 c7 c8 c9)
        (by show nR (shiftS (zSub 0 z0) I3) = nR O3; rw [nR_shift]; exact nR_eq_of_rA hact3)
      rw [h3] at h
      exact h
    exact caseE_spec c1 c2 c3 c4 c5 c6 c7 c8 c9 hcountE
  · omega
  · omega
  · -- (4,7,4)
    have hS2 : S = [x0, xy (x0.val + 1)] := by
      cases hS with
      | inl h => rw [h] at hnR1; simp only [List.length_cons, List.length_nil] at hnR1; omega
      | inr h => exact h
    have hpack2 : pack (shiftS (zSub 0 z0) O1) =
        f2n x0.val y1.val y2.val (c x0 y1) (c x0 y2)
          (c (xy (x0.val + 1)) y1) (c (xy (x0.val + 1)) y2) :=
      pack_eq_f2 (hS2 ▸ hpack) (hS2 ▸ hcompat)
    have hcount : case2 x0.val y1.val y2.val (c x0 y1) (c x0 y2)
        (c (xy (x0.val + 1)) y1) (c (xy (x0.val + 1)) y2) = 7 := by
      have h := dual_count (link_shift e1 (zSub 0 z0)) hpack2
        (convK_acol_f2 (c x0 y1) (c x0 y2) (c (xy (x0.val + 1)) y1)
          (c (xy (x0.val + 1)) y2) x0.isLt y1.isLt y2.isLt)
        (by show nR (shiftS (zSub 0 z0) I2) = nR O2; rw [nR_shift]; exact nR_eq_of_rA hact2)
      rw [h2] at h
      exact h
    exact case2_spec (c x0 y1) (c x0 y2) (c (xy (x0.val + 1)) y1)
      (c (xy (x0.val + 1)) y2) x0.isLt y1.isLt y2.isLt hcount

theorem main_internal (I O : Nat → State)
    (hlive : ∃ x y z, O 0 x y z = true)
    (hdual : ∀ i, i + 1 < 5 → ∀ s : State,
      sD (O i) s = sD (I (i + 1)) (pi (rho (theta s))))
    (hlat : ∀ i, i < 5 → ∀ y z,
      rW (fun x => I i x y z) (fun x => O i x y z) ≠ 0) :
    20 ≤ hRW (O 0) + hRW (O 1) + hRW (O 2) + hRW (O 3) + hRW (O 4) := by
  have hU : ∀ i, i + 1 < 5 → ∃ u : State, link (O i) (I (i + 1)) u :=
    fun i hi => (link_iff_stateDot (O i) (I (i + 1))).mp (hdual i hi)
  let U : Nat → State := fun i =>
    if h : i + 1 < 5 then Classical.choose (hU i h)
    else fun _ _ _ => false
  have hlink : ∀ i, i + 1 < 5 → link (O i) (I (i + 1)) (U i) := by
    intro i hi
    show link (O i) (I (i + 1))
      (if h : i + 1 < 5 then Classical.choose (hU i h)
       else fun _ _ _ => false)
    simp only [hi, ↓reduceDIte]
    exact Classical.choose_spec (hU i hi)
  have vs := trail_vseq 5 I O U hlive hlink hlat
  refine Classical.byContradiction fun hlt => ?_
  have hsum : hRW (O 0) + hRW (O 1) + hRW (O 2) + hRW (O 3) + hRW (O 4) ≤ 19 := by
    omega
  have hprof := profile5 (fun i => nR (O i)) (fun i => hRW (O i))
    (fun i => isEvenB5 (U i)) vs.pos vs.stepK vs.stepN vs.pairNN vs.pairNK
    vs.pairKK hsum
  obtain ⟨hr0, hh0, hh1, hh2, hh3, hh4, hr4, hcases⟩ := hprof
  have hk0 : isEvenB5 (U 0) = true := by
    cases hk : isEvenB5 (U 0) with
    | true => rfl
    | false =>
      have hstep := vs.stepN 0 (by decide) hk
      have e1 : nR (O (0 + 1)) = nR (O 1) := rfl
      rcases hcases with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ |
        ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> omega
  have heven : even (U 0) := by
    unfold isEvenB5 at hk0
    exact @of_decide_eq_true (even (U 0)) (Classical.propDecidable _) hk0
  exact no_profile (hlink 0 (by decide)) (hlink 1 (by decide))
    (hlink 2 (by decide)) heven
    (rowAct_eq (hlat 1 (by decide))) (rowAct_eq (hlat 2 (by decide)))
    (rowAct_eq (hlat 3 (by decide)))
    (hlat 1 (by decide)) (hlat 2 (by decide))
    hr0 hh0 hh1 hh2 hcases

theorem dot5_eq_fold5 (a b : V) :
    (List.finRange 5).foldl (fun acc x => Bool.xor acc (Bool.and (a x) (b x)))
      false = dot5 a b := by
  have hc : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool,
      (List.finRange 5).foldl (fun acc x => Bool.xor acc
        (Bool.and (maskOf a0 a1 a2 a3 a4 x) (maskOf b0 b1 b2 b3 b4 x))) false =
      dot5 (maskOf a0 a1 a2 a3 a4) (maskOf b0 b1 b2 b3 b4) := by decide
  rw [vec_eq_maskOf a, vec_eq_maskOf b]
  exact hc _ _ _ _ _ _ _ _ _ _

theorem rowWal_eq_rW (a b : V) :
    (List.range 32).foldl (fun acc n =>
      let v : Fin 5 → Bool := fun x => n.testBit x.val
      acc + if (List.finRange 5).foldl
            (fun acc x => Bool.xor acc (Bool.and (a x) (v x))) false =
          (List.finRange 5).foldl (fun acc x => Bool.xor acc
            (Bool.and (b x) (chi (fun t _ _ => v t) x (xy 0) (zcoord 0)))) false
        then (1 : Int) else -1) 0 = rW a b := by
  have hgen : ∀ (l : List Nat) (acc : Int),
      l.foldl (fun acc n =>
        let v : Fin 5 → Bool := fun x => n.testBit x.val
        acc + if (List.finRange 5).foldl
              (fun acc x => Bool.xor acc (Bool.and (a x) (v x))) false =
            (List.finRange 5).foldl (fun acc x => Bool.xor acc
              (Bool.and (b x) (chi (fun t _ _ => v t) x (xy 0) (zcoord 0))))
              false
          then (1 : Int) else -1) acc =
      l.foldl (fun acc n =>
        let v : Fin 5 → Bool := fun x => n.testBit x.val
        acc + if dot5 a v = dot5 b (fun x => chi (fun t _ _ => v t) x
              ⟨0, by decide⟩ ⟨0, by decide⟩)
          then (1 : Int) else -1) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons hd tl ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons]
      have hstep : (let v : Fin 5 → Bool := fun x => hd.testBit x.val
          acc + if (List.finRange 5).foldl
                (fun acc x => Bool.xor acc (Bool.and (a x) (v x))) false =
              (List.finRange 5).foldl (fun acc x => Bool.xor acc
                (Bool.and (b x) (chi (fun t _ _ => v t) x (xy 0) (zcoord 0))))
                false
            then (1 : Int) else -1) =
          (let v : Fin 5 → Bool := fun x => hd.testBit x.val
          acc + if dot5 a v = dot5 b (fun x => chi (fun t _ _ => v t) x
                ⟨0, by decide⟩ ⟨0, by decide⟩)
            then (1 : Int) else -1) := by
        dsimp only
        rw [dot5_eq_fold5, dot5_eq_fold5]
        rfl
      rw [hstep]
      exact ih _
  unfold rW
  exact hgen (List.range 32) 0

theorem rowWeight_eq_two_hLW5 (b : V) :
    (if (List.finRange 5).any b = false then 0
     else if (List.finRange 5).foldl (fun acc x => acc + if b x then 1 else 0)
        0 = 1 then 2
     else if (List.finRange 5).foldl (fun acc x => acc + if b x then 1 else 0)
        0 = 2 ∧ (List.finRange 5).any
          (fun x => b x && b (xy (x.val + 1))) = true then 2
     else 4) = 2 * hLW b := by
  have hc : ∀ b0 b1 b2 b3 b4 : Bool,
      let v := maskOf b0 b1 b2 b3 b4
      (if (List.finRange 5).any v = false then 0
       else if (List.finRange 5).foldl (fun acc x => acc + if v x then 1 else 0)
          0 = 1 then 2
       else if (List.finRange 5).foldl (fun acc x => acc + if v x then 1 else 0)
          0 = 2 ∧ (List.finRange 5).any
            (fun x => v x && v (xy (x.val + 1))) = true then 2
       else 4) = 2 * hLW v := by decide
  rw [vec_eq_maskOf b]
  exact hc _ _ _ _ _

theorem roundW_eq (s : State) :
    (List.finRange 64).foldl (fun acc z =>
      acc + (List.finRange 5).foldl
        (fun acc y => acc + 2 * hLW (fun x => s x y z)) 0) 0 =
    2 * hRW s := by
  unfold hRW sum64 sum5
  rw [← fa_ml]
  apply fa_cg
  intro z _
  rw [← fa_ml]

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
  intro stateDot rowNz rowPop rowWeight dot5 rowWal totalW isTrail I O htr
  obtain ⟨hlive, hdual, hlat⟩ := htr
  have hmain := main_internal I O hlive hdual
    (fun i hi y z => by
      have h := hlat i hi y z
      rw [← rowWal_eq_rW (fun x => I i x y z) (fun x => O i x y z)]
      exact h)
  have htotal : totalW 5 O =
      2 * (hRW (O 0) + hRW (O 1) + hRW (O 2) + hRW (O 3) + hRW (O 4)) := by
    show (List.range 5).foldl (fun acc i =>
        acc + (List.finRange 64).foldl (fun acc z =>
          acc + (List.finRange 5).foldl (fun acc y =>
            acc + rowWeight (fun x => O i x y z)) 0) 0) 0 = _
    have hround : ∀ i : Nat,
        (List.finRange 64).foldl (fun acc z =>
          acc + (List.finRange 5).foldl (fun acc y =>
            acc + rowWeight (fun x => O i x y z)) 0) 0 =
        2 * hRW (O i) := by
      intro i
      calc (List.finRange 64).foldl (fun acc z =>
              acc + (List.finRange 5).foldl (fun acc y =>
                acc + rowWeight (fun x => O i x y z)) 0) 0
          = (List.finRange 64).foldl (fun acc z =>
              acc + (List.finRange 5).foldl (fun acc y =>
                acc + 2 * hLW (fun x => O i x y z)) 0) 0 := by
            apply fa_cg
            intro z _
            apply fa_cg
            intro y _
            exact rowWeight_eq_two_hLW5 (fun x => O i x y z)
        _ = 2 * hRW (O i) := roundW_eq (O i)
    simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [hround 0, hround 1, hround 2, hround 3, hround 4]
    omega
  rw [htotal]
  omega

