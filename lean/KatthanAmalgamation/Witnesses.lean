/-
  Explicit counterexample data, structural verification theorems,
  exact HVZ interval partitions, and the pure logical obstruction proofs
  for LA_ab (6-line, 5-face MUS) and LA_base (3-line proof).
  Pure-Init Lean 4.36.0; zero native_decide, zero sorry.
-/
import KatthanAmalgamation.Core

namespace KatthanAmalgamation

def L1_abElems : List Nat := [0, 3, 5, 7, 9, 11, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 47, 64, 94, 127]
def L1_abMirr : List Nat := [23, 27, 29, 32, 47, 64, 94]
def L1_abAtoms : List Nat := [3, 5, 9, 18, 20, 24, 32, 64]
def L1_abGens : List Nat := [108, 106, 105, 60, 58, 57, 103, 31]
def L1_abPart : List (Nat × Nat) := [(7, 15), (23, 23), (3, 27), (26, 30), (33, 43), (36, 45), (10, 46), (39, 47), (49, 51), (52, 53), (55, 55), (74, 78), (67, 79), (87, 87), (91, 91), (4, 92), (1, 93), (90, 94), (97, 99), (100, 101), (113, 113), (83, 115), (116, 116), (117, 117), (2, 118), (0, 120)]

def L2_abElems : List Nat := [0, 13, 28, 29, 32, 47, 64, 94, 127]
def L2_abMirr : List Nat := [29, 32, 47, 64, 94]
def L2_abAtoms : List Nat := [13, 28, 32, 64]
def L2_abGens : List Nat := [26, 14, 25, 7]
def L2_abPart : List (Nat × Nat) := [(10, 11), (9, 13), (1, 19), (5, 21), (2, 22), (0, 28)]

def LA_abElems : List Nat := [0, 3, 5, 7, 9, 11, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 47, 64, 94, 127, 128, 141, 156, 157, 160, 175, 192, 222, 255]
def LA_abMirr : List Nat := [23, 27, 127, 157, 160, 175, 192, 222]
def LA_abAtoms : List Nat := [3, 5, 9, 18, 20, 24, 32, 64, 128]
def LA_abGens : List Nat := [216, 210, 209, 120, 114, 113, 203, 59, 7]
def LA_abPart : List (Nat × Nat) := [(27, 27), (22, 30), (18, 51), (54, 54), (26, 58), (62, 62), (65, 83), (69, 85), (91, 91), (88, 93), (82, 94), (97, 99), (101, 101), (11, 107), (139, 139), (147, 147), (150, 150), (155, 155), (158, 158), (1, 163), (5, 165), (171, 171), (179, 179), (182, 182), (146, 186), (24, 188), (17, 189), (190, 190), (193, 195), (197, 197), (225, 225), (227, 227), (229, 229), (8, 237), (2, 238), (0, 244)]

def L1_baseElems : List Nat := [0, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
def L1_baseMirr : List Nat := [15, 23, 27, 29, 30]
def L1_baseAtoms : List Nat := [3, 5, 9, 18, 20, 24]
def L1_baseGens : List Nat := [24, 20, 18, 9, 5, 3]
def L1_basePart : List (Nat × Nat) := [(2, 6), (8, 10), (4, 12), (14, 14), (0, 17)]

def L2_baseElems : List Nat := [0, 13, 15, 28, 29, 30, 31]
def L2_baseMirr : List Nat := [15, 29, 30]
def L2_baseAtoms : List Nat := [13, 28]
def L2_baseGens : List Nat := [4, 1]
def L2_basePart : List (Nat × Nat) := [(0, 2)]

def LA_baseElems : List Nat := [0, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 45, 47, 60, 61, 62, 63]
def LA_baseMirr : List Nat := [23, 27, 31, 47, 61, 62]
def LA_baseAtoms : List Nat := [3, 5, 9, 18, 20, 24, 32]
def LA_baseGens : List Nat := [48, 34, 33, 24, 10, 9, 7]
def LA_basePart : List (Nat × Nat) := [(1, 5), (3, 19), (16, 21), (2, 22), (0, 44)]

def memB (xs : List Nat) (x : Nat) : Bool := xs.any (fun y => y == x)

def checkLatticeBool (L : List Nat) (bot top : Nat) : Bool :=
  memB L bot && memB L top &&
  L.all (fun x => isSub bot x && isSub x top) &&
  L.all (fun x => L.all (fun y =>
    let lbs := L.filter (fun z => isSub z x && isSub z y)
    let mxs := lbs.filter (fun z => lbs.all (fun w => (w == z) || !isSub z w))
    let ubs := L.filter (fun z => isSub x z && isSub y z)
    let mns := ubs.filter (fun z => ubs.all (fun w => (w == z) || !isSub w z))
    mxs.length == 1 && mns.length == 1))

def checkAtomisticBool (L A : List Nat) (bot : Nat) : Bool :=
  L.all (fun x =>
    if x == bot then true
    else
      let subA := A.filter (fun a => isSub a x)
      let ubs := L.filter (fun y => subA.all (fun a => isSub a y))
      let mns := ubs.filter (fun y => ubs.all (fun z => (z == y) || !isSub z y))
      !subA.isEmpty && mns == [x])

def checkBoundedSublatticeBool (L1 L2 : List Nat) (bot top : Nat) : Bool :=
  memB L2 bot && memB L2 top &&
  L2.all (fun x => memB L1 x) &&
  L2.all (fun x => L2.all (fun y =>
    let lbs := L1.filter (fun z => isSub z x && isSub z y)
    let mxs := lbs.filter (fun z => lbs.all (fun w => (w == z) || !isSub z w))
    let ubs := L1.filter (fun z => isSub x z && isSub y z)
    let mns := ubs.filter (fun z => ubs.all (fun w => (w == z) || !isSub w z))
    mxs.all (fun m => memB L2 m) && mns.all (fun j => memB L2 j)))

def checkAmalSetBool (L1 L2 LA : List Nat) (shiftBit : Nat) : Bool :=
  L1.all (fun x => (x &&& shiftBit) == 0) &&
  (LA.length == L1.length + L2.length) &&
  L1.all (fun x => memB LA x) &&
  L2.all (fun x => memB LA (x ||| shiftBit)) &&
  LA.all (fun z => memB L1 z || memB L2 (z &&& (z ^^^ shiftBit)))

def checkHVZPartBool (gens : List Nat) (n s : Nat) (part : List (Nat × Nat)) : Bool :=
  part.all (fun p => isSub p.1 p.2 && (p.2 < 2 ^ n) && inDelta gens p.2 && (s ≤ popCount n p.2)) &&
  (List.range (2 ^ n)).all (fun f =>
    if inDelta gens f then
      (part.filter (fun p => inIv p.1 p.2 f)).length == 1
    else true)


private theorem testBit_one_of_pos {n : Nat} (hn : n ≠ 0) : (1 : Nat).testBit n = false := by
  apply Nat.testBit_lt_two_pow
  match n with
  | 0 => exact absurd rfl hn
  | k + 1 =>
    have h1 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

def allRange (p : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, k + 1 => p lo && allRange p (lo + 1) k

theorem allRange_sound (p : Nat → Bool) (lo len : Nat)
    (h : allRange p lo len = true) (x : Nat) (hlo : lo ≤ x) (hhi : x < lo + len) :
    p x = true := by
  induction len generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hx : x = lo
    · subst hx; exact h.1
    · exact ih (lo + 1) h.2 (by omega) (by omega)

def all256 (p : Nat → Bool) : Bool :=
  allRange p 0 32 && allRange p 32 32 && allRange p 64 32 && allRange p 96 32 &&
  allRange p 128 32 && allRange p 160 32 && allRange p 192 32 && allRange p 224 32

theorem all256_sound (p : Nat → Bool) (h : all256 p = true) (x : Nat) (hx : x < 2 ^ 8) :
    p x = true := by
  simp only [all256, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  by_cases c0 : x < 32
  · exact allRange_sound p 0 32 h0 x (by omega) (by omega)
  · by_cases c1 : x < 64
    · exact allRange_sound p 32 32 h1 x (by omega) (by omega)
    · by_cases c2 : x < 96
      · exact allRange_sound p 64 32 h2 x (by omega) (by omega)
      · by_cases c3 : x < 128
        · exact allRange_sound p 96 32 h3 x (by omega) (by omega)
        · by_cases c4 : x < 160
          · exact allRange_sound p 128 32 h4 x (by omega) (by omega)
          · by_cases c5 : x < 192
            · exact allRange_sound p 160 32 h5 x (by omega) (by omega)
            · by_cases c6 : x < 224
              · exact allRange_sound p 192 32 h6 x (by omega) (by omega)
              · exact allRange_sound p 224 32 h7 x (by omega) (by omega)

def checkHVZPart256 (gens : List Nat) (s : Nat) (part : List (Nat × Nat)) : Bool :=
  part.all (fun p => isSub p.1 p.2 && (p.2 < 2 ^ 8) && inDelta gens p.2 && (s ≤ popCount 8 p.2)) &&
  all256 (fun f =>
    if inDelta gens f then
      (part.filter (fun p => inIv p.1 p.2 f)).length == 1
    else true)

def checkCanonicalGens (M A gens : List Nat) : Bool :=
  let compute (a : Nat) : Nat :=
    (List.range M.length).foldl (fun acc i =>
      match M[i]? with
      | some e => if isSub a e then acc else acc ||| (1 <<< i)
      | none => acc) 0
  (A.map compute) == gens

theorem card_L1_ab : L1_abElems.length = 24 := rfl
theorem card_L2_ab : L2_abElems.length = 9 := rfl
theorem card_LA_ab : LA_abElems.length = 33 := rfl
theorem card_L1_base : L1_baseElems.length = 22 := rfl
theorem card_L2_base : L2_baseElems.length = 7 := rfl
theorem card_LA_base : LA_baseElems.length = 29 := rfl

theorem L1_ab_is_lattice : checkLatticeBool L1_abElems 0 127 = true := by decide
theorem L2_ab_is_lattice : checkLatticeBool L2_abElems 0 127 = true := by decide
theorem LA_ab_is_lattice : checkLatticeBool LA_abElems 0 255 = true := by decide
theorem L1_ab_is_atomistic : checkAtomisticBool L1_abElems L1_abAtoms 0 = true := by decide
theorem L2_ab_is_atomistic : checkAtomisticBool L2_abElems L2_abAtoms 0 = true := by decide
theorem LA_ab_is_atomistic : checkAtomisticBool LA_abElems LA_abAtoms 0 = true := by decide
theorem L2_ab_bounded_sublattice : checkBoundedSublatticeBool L1_abElems L2_abElems 0 127 = true := by decide
theorem LA_ab_is_amalgamation : checkAmalSetBool L1_abElems L2_abElems LA_abElems 128 = true := by decide

theorem L1_base_is_lattice : checkLatticeBool L1_baseElems 0 31 = true := by decide
theorem L2_base_is_lattice : checkLatticeBool L2_baseElems 0 31 = true := by decide
theorem LA_base_is_lattice : checkLatticeBool LA_baseElems 0 63 = true := by decide
theorem L1_base_is_atomistic : checkAtomisticBool L1_baseElems L1_baseAtoms 0 = true := by decide
theorem L2_base_not_atomistic : checkAtomisticBool L2_baseElems L2_baseAtoms 0 = false := by decide
theorem LA_base_is_atomistic : checkAtomisticBool LA_baseElems LA_baseAtoms 0 = true := by decide
theorem L2_base_bounded_sublattice : checkBoundedSublatticeBool L1_baseElems L2_baseElems 0 31 = true := by decide
theorem LA_base_is_amalgamation : checkAmalSetBool L1_baseElems L2_baseElems LA_baseElems 32 = true := by decide

theorem L1_ab_canonical_gens : checkCanonicalGens L1_abMirr L1_abAtoms L1_abGens = true := by decide
theorem L2_ab_canonical_gens : checkCanonicalGens L2_abMirr L2_abAtoms L2_abGens = true := by decide
theorem LA_ab_canonical_gens : checkCanonicalGens LA_abMirr LA_abAtoms LA_abGens = true := by decide
theorem L1_base_canonical_gens : checkCanonicalGens L1_baseMirr L1_baseAtoms L1_baseGens = true := by decide
theorem L2_base_canonical_gens : checkCanonicalGens L2_baseMirr L2_baseAtoms L2_baseGens = true := by decide
theorem LA_base_canonical_gens : checkCanonicalGens LA_baseMirr LA_baseAtoms LA_baseGens = true := by decide

theorem L2_ab_sdepth_ge_3 : checkHVZPartBool L2_abGens 5 3 L2_abPart = true := by decide
theorem L1_ab_sdepth_ge_4 : checkHVZPartBool L1_abGens 7 4 L1_abPart = true := by decide
theorem LA_ab_sdepth_ge_4 : checkHVZPart256 LA_abGens 4 LA_abPart = true := by decide
theorem L2_base_sdepth_ge_1 : checkHVZPartBool L2_baseGens 3 1 L2_basePart = true := by decide
theorem L1_base_sdepth_ge_2 : checkHVZPartBool L1_baseGens 5 2 L1_basePart = true := by decide
theorem LA_base_sdepth_ge_2 : checkHVZPartBool LA_baseGens 6 2 LA_basePart = true := by decide

theorem L2_ab_no_sdepth_4 (P : HVZPartition L2_abGens 5 4) : False :=
  not_hvz_of_no_large_superset L2_abGens 5 4 0 (by decide) (by decide) (by
    have h : (List.range (2 ^ 5)).all (fun b =>
      !inDelta L2_abGens b || !isSub 0 b || decide (popCount 5 b < 4)) = true := by decide
    intro b hb hin hsub
    have hm := (List.all_eq_true.mp h) b (List.mem_range.mpr hb)
    simp [hin, hsub] at hm
    exact hm) P

theorem L1_ab_no_sdepth_5 (P : HVZPartition L1_abGens 7 5) : False :=
  not_hvz_of_no_large_superset L1_abGens 7 5 56 (by decide) (by decide) (by
    have h : (List.range (2 ^ 7)).all (fun b =>
      !inDelta L1_abGens b || !isSub 56 b || decide (popCount 7 b < 5)) = true := by decide
    intro b hb hin hsub
    have hm := (List.all_eq_true.mp h) b (List.mem_range.mpr hb)
    simp [hin, hsub] at hm
    exact hm) P

def f_456 : Nat := 112
def f_467 : Nat := 208
def f_4567 : Nat := 240
def f_46 : Nat := 80
def f_246 : Nat := 84
def f_0246 : Nat := 85
def f_146 : Nat := 82
def f_346 : Nat := 88
def f_1346 : Nat := 90
def facB : Nat := 244
def facG0 : Nat := 91
def facG1 : Nat := 93
def facG2 : Nat := 94

private theorem la_ab_sup_f456_all :
    all256 (fun b =>
      !inDelta LA_abGens b || !isSub f_456 b || !decide (5 ≤ popCount 8 b) || (b == facB)) = true := by decide

private theorem la_ab_sup_f467_all :
    all256 (fun b =>
      !inDelta LA_abGens b || !isSub f_467 b || !decide (5 ≤ popCount 8 b) || (b == facB)) = true := by decide

private theorem la_ab_sup_f0246_all :
    all256 (fun b =>
      !inDelta LA_abGens b || !isSub f_0246 b || !decide (5 ≤ popCount 8 b) || (b == facG1)) = true := by decide

private theorem la_ab_sup_f146_all :
    all256 (fun b =>
      !inDelta LA_abGens b || !isSub f_146 b || !decide (5 ≤ popCount 8 b) || (b == facG0 || b == facG2)) = true := by decide

private theorem la_ab_sup_f346_all :
    all256 (fun b =>
      !inDelta LA_abGens b || !isSub f_346 b || !decide (5 ≤ popCount 8 b) || (b == facG0 || b == facG1 || b == facG2)) = true := by decide

theorem la_ab_sup_f456 {b : Nat} (hb_lt : b < 2 ^ 8) (hb : inDelta LA_abGens b = true)
    (hsub : f_456 &&& b = f_456) (hsz : 5 ≤ popCount 8 b) : b = facB := by
  have h := all256_sound _ la_ab_sup_f456_all b hb_lt
  have hs : isSub f_456 b = true := by simp [isSub, hsub]
  simp [hb, hs, hsz] at h
  exact h

theorem la_ab_sup_f467 {b : Nat} (hb_lt : b < 2 ^ 8) (hb : inDelta LA_abGens b = true)
    (hsub : f_467 &&& b = f_467) (hsz : 5 ≤ popCount 8 b) : b = facB := by
  have h := all256_sound _ la_ab_sup_f467_all b hb_lt
  have hs : isSub f_467 b = true := by simp [isSub, hsub]
  simp [hb, hs, hsz] at h
  exact h

theorem la_ab_sup_f0246 {b : Nat} (hb_lt : b < 2 ^ 8) (hb : inDelta LA_abGens b = true)
    (hsub : f_0246 &&& b = f_0246) (hsz : 5 ≤ popCount 8 b) : b = facG1 := by
  have h := all256_sound _ la_ab_sup_f0246_all b hb_lt
  have hs : isSub f_0246 b = true := by simp [isSub, hsub]
  simp [hb, hs, hsz] at h
  exact h

theorem la_ab_sup_f146 {b : Nat} (hb_lt : b < 2 ^ 8) (hb : inDelta LA_abGens b = true)
    (hsub : f_146 &&& b = f_146) (hsz : 5 ≤ popCount 8 b) : b = facG0 ∨ b = facG2 := by
  have h := all256_sound _ la_ab_sup_f146_all b hb_lt
  have hs : isSub f_146 b = true := by simp [isSub, hsub]
  simp [hb, hs, hsz] at h
  exact h

theorem la_ab_sup_f346 {b : Nat} (hb_lt : b < 2 ^ 8) (hb : inDelta LA_abGens b = true)
    (hsub : f_346 &&& b = f_346) (hsz : 5 ≤ popCount 8 b) : b = facG0 ∨ b = facG1 ∨ b = facG2 := by
  have h := all256_sound _ la_ab_sup_f346_all b hb_lt
  have hs : isSub f_346 b = true := by simp [isSub, hsub]
  simp [hb, hs, hsz] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem and_sub_trans_right {a f g : Nat} (h1 : a &&& f = a) (h2 : f &&& g = f) :
    a &&& g = a := by
  rw [and_eq_left_iff_testBit] at h1 h2 ⊢
  intro k hk; exact h2 k (h1 k hk)

private theorem sub_drop_bit_of_false {a f i : Nat} (hsub : a &&& f = a) (hbit : a.testBit i = false) :
    a &&& (f &&& (f ^^^ (1 <<< i))) = a := by
  rw [and_eq_left_iff_testBit] at hsub ⊢
  intro k hk
  have hfk := hsub k hk
  have hne : k ≠ i := by intro heq; subst heq; rw [hbit] at hk; exact Bool.noConfusion hk
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, hfk, Bool.true_and]
  by_cases hle : i ≤ k
  · have hpos : k - i ≠ 0 := by omega
    simp [hle, testBit_one_of_pos hpos]
  · simp [hle]

/-- Pure 6-line 5-face MUS proof: no HVZ partition of `Delta(LA_ab)` has all tops of size >= 5. -/
theorem LA_ab_no_sdepth_5 (P : HVZPartition LA_abGens 8 5) : False := by
  have mk_mem : ∀ f, f < 2 ^ 8 → inDelta LA_abGens f = true →
      ∃ idx : Fin P.ivs.length, (P.ivs[idx]).1 &&& f = (P.ivs[idx]).1 ∧ f &&& (P.ivs[idx]).2 = f := by
    intro f hlt hin; obtain ⟨idx, h, _⟩ := P.covers_unique f hlt hin; exact ⟨idx, h⟩
  have uniq : ∀ f (hlt : f < 2 ^ 8) (hin : inDelta LA_abGens f = true) (i j : Fin P.ivs.length),
      ((P.ivs[i]).1 &&& f = (P.ivs[i]).1 ∧ f &&& (P.ivs[i]).2 = f) →
      ((P.ivs[j]).1 &&& f = (P.ivs[j]).1 ∧ f &&& (P.ivs[j]).2 = f) → i = j := by
    intro f hlt hin i j hi hj; obtain ⟨k, _, hu⟩ := P.covers_unique f hlt hin; exact (hu i hi).trans (hu j hj).symm
  -- Steps 1-2: {4,5,6} and {4,6,7} both force top = facB and overlap at {4,5,6,7}
  obtain ⟨i0, hi0_lo, hi0_hi⟩ := mk_mem f_456 (by decide) (by decide)
  have hm0 := P.valid_iv P.ivs[i0] (List.getElem_mem i0.isLt)
  have hb0 : (P.ivs[i0]).2 = facB := la_ab_sup_f456 hm0.2.1 hm0.2.2.1 hi0_hi hm0.2.2.2
  obtain ⟨i0', hi0'_lo, hi0'_hi⟩ := mk_mem f_467 (by decide) (by decide)
  have hm0' := P.valid_iv P.ivs[i0'] (List.getElem_mem i0'.isLt)
  have hb0' : (P.ivs[i0']).2 = facB := la_ab_sup_f467 hm0'.2.1 hm0'.2.2.1 hi0'_hi hm0'.2.2.2
  have hc4567_0 : (P.ivs[i0]).1 &&& f_4567 = (P.ivs[i0]).1 ∧ f_4567 &&& (P.ivs[i0]).2 = f_4567 :=
    ⟨and_sub_trans_right hi0_lo (by decide), by rw [hb0]; decide⟩
  have hc4567_0' : (P.ivs[i0']).1 &&& f_4567 = (P.ivs[i0']).1 ∧ f_4567 &&& (P.ivs[i0']).2 = f_4567 :=
    ⟨and_sub_trans_right hi0'_lo (by decide), by rw [hb0']; decide⟩
  have heq0 : i0 = i0' := uniq f_4567 (by decide) (by decide) i0 i0' hc4567_0 hc4567_0'
  -- Step 3: A0 ⊆ {4,5,6} ∩ {4,6,7} = {4,6}, so i0 covers {4,6} and {2,4,6}
  have ha0_46 : (P.ivs[i0]).1 &&& f_46 = (P.ivs[i0]).1 := by
    rw [and_eq_left_iff_testBit]; intro k hk
    have h1 := (and_eq_left_iff_testBit _ _).mp hi0_lo k hk
    have h2 := (and_eq_left_iff_testBit _ _).mp (heq0 ▸ hi0'_lo) k hk
    rw [show f_46 = f_456 &&& f_467 by decide, Nat.testBit_and, h1, h2]; rfl
  have hc46_0 : (P.ivs[i0]).1 &&& f_46 = (P.ivs[i0]).1 ∧ f_46 &&& (P.ivs[i0]).2 = f_46 :=
    ⟨ha0_46, by rw [hb0]; decide⟩
  have hc246_0 : (P.ivs[i0]).1 &&& f_246 = (P.ivs[i0]).1 ∧ f_246 &&& (P.ivs[i0]).2 = f_246 :=
    ⟨and_sub_trans_right ha0_46 (by decide), by rw [hb0]; decide⟩
  -- Step 4: {1,4,6} forces bit 1 in A1 and covers {1,3,4,6}
  obtain ⟨i1, hi1_lo, hi1_hi⟩ := mk_mem f_146 (by decide) (by decide)
  have hm1 := P.valid_iv P.ivs[i1] (List.getElem_mem i1.isLt)
  have hb1 : (P.ivs[i1]).2 = facG0 ∨ (P.ivs[i1]).2 = facG2 := la_ab_sup_f146 hm1.2.1 hm1.2.2.1 hi1_hi hm1.2.2.2
  have hne10 : i1 ≠ i0 := by intro heq; rw [heq, hb0] at hi1_hi; revert hi1_hi; decide
  have ha1_1 : (P.ivs[i1]).1.testBit 1 = true := by
    cases hb : (P.ivs[i1]).1.testBit 1 with
    | true => rfl
    | false =>
      have hs := sub_drop_bit_of_false hi1_lo hb
      rw [show f_146 &&& (f_146 ^^^ (1 <<< 1)) = f_46 by decide] at hs
      have hc : (P.ivs[i1]).1 &&& f_46 = (P.ivs[i1]).1 ∧ f_46 &&& (P.ivs[i1]).2 = f_46 :=
        ⟨hs, by rcases hb1 with h | h <;> rw [h] <;> decide⟩
      exact absurd (uniq f_46 (by decide) (by decide) i1 i0 hc hc46_0) hne10
  have hc1346_1 : (P.ivs[i1]).1 &&& f_1346 = (P.ivs[i1]).1 ∧ f_1346 &&& (P.ivs[i1]).2 = f_1346 :=
    ⟨and_sub_trans_right hi1_lo (by decide), by rcases hb1 with h | h <;> rw [h] <;> decide⟩
  -- Step 5: {0,2,4,6} forces bit 0 in A2, top = facG1, and covers facG1 = {0,2,3,4,6}
  obtain ⟨i2, hi2_lo, hi2_hi⟩ := mk_mem f_0246 (by decide) (by decide)
  have hm2 := P.valid_iv P.ivs[i2] (List.getElem_mem i2.isLt)
  have hb2 : (P.ivs[i2]).2 = facG1 := la_ab_sup_f0246 hm2.2.1 hm2.2.2.1 hi2_hi hm2.2.2.2
  have hne20 : i2 ≠ i0 := by intro heq; rw [heq, hb0] at hi2_hi; revert hi2_hi; decide
  have ha2_0 : (P.ivs[i2]).1.testBit 0 = true := by
    cases hb : (P.ivs[i2]).1.testBit 0 with
    | true => rfl
    | false =>
      have hs := sub_drop_bit_of_false hi2_lo hb
      rw [show f_0246 &&& (f_0246 ^^^ (1 <<< 0)) = f_246 by decide] at hs
      have hc : (P.ivs[i2]).1 &&& f_246 = (P.ivs[i2]).1 ∧ f_246 &&& (P.ivs[i2]).2 = f_246 :=
        ⟨hs, by rw [hb2]; decide⟩
      exact absurd (uniq f_246 (by decide) (by decide) i2 i0 hc hc246_0) hne20
  have hcG1_2 : (P.ivs[i2]).1 &&& facG1 = (P.ivs[i2]).1 ∧ facG1 &&& (P.ivs[i2]).2 = facG1 :=
    ⟨and_sub_trans_right hi2_lo (by decide), by rw [hb2]; decide⟩
  -- Step 6: {3,4,6} forces bit 3 in A3 (so i3 ≠ i1, i3 ≠ i2), colliding with i1 or i2!
  obtain ⟨i3, hi3_lo, hi3_hi⟩ := mk_mem f_346 (by decide) (by decide)
  have hm3 := P.valid_iv P.ivs[i3] (List.getElem_mem i3.isLt)
  have hb3 : (P.ivs[i3]).2 = facG0 ∨ (P.ivs[i3]).2 = facG1 ∨ (P.ivs[i3]).2 = facG2 :=
    la_ab_sup_f346 hm3.2.1 hm3.2.2.1 hi3_hi hm3.2.2.2
  have hne30 : i3 ≠ i0 := by intro heq; rw [heq, hb0] at hi3_hi; revert hi3_hi; decide
  have ha3_3 : (P.ivs[i3]).1.testBit 3 = true := by
    cases hb : (P.ivs[i3]).1.testBit 3 with
    | true => rfl
    | false =>
      have hs := sub_drop_bit_of_false hi3_lo hb
      rw [show f_346 &&& (f_346 ^^^ (1 <<< 3)) = f_46 by decide] at hs
      have hc : (P.ivs[i3]).1 &&& f_46 = (P.ivs[i3]).1 ∧ f_46 &&& (P.ivs[i3]).2 = f_46 :=
        ⟨hs, by rcases hb3 with h | h | h <;> rw [h] <;> decide⟩
      exact absurd (uniq f_46 (by decide) (by decide) i3 i0 hc hc46_0) hne30
  have hne31 : i3 ≠ i1 := by
    intro heq
    have h3 := (and_eq_left_iff_testBit _ _).mp hi1_lo 3 (heq ▸ ha3_3)
    revert h3; decide
  have hne32 : i3 ≠ i2 := by
    intro heq
    have h3 := (and_eq_left_iff_testBit _ _).mp hi2_lo 3 (heq ▸ ha3_3)
    revert h3; decide
  rcases hb3 with hG0 | hG1 | hG2
  · have hc : (P.ivs[i3]).1 &&& f_1346 = (P.ivs[i3]).1 ∧ f_1346 &&& (P.ivs[i3]).2 = f_1346 :=
      ⟨and_sub_trans_right hi3_lo (by decide), by rw [hG0]; decide⟩
    exact hne31 (uniq f_1346 (by decide) (by decide) i3 i1 hc hc1346_1)
  · have hc : (P.ivs[i3]).1 &&& facG1 = (P.ivs[i3]).1 ∧ facG1 &&& (P.ivs[i3]).2 = facG1 :=
      ⟨and_sub_trans_right hi3_lo (by decide), by rw [hG1]; decide⟩
    exact hne32 (uniq facG1 (by decide) (by decide) i3 i2 hc hcG1_2)
  · have hc : (P.ivs[i3]).1 &&& f_1346 = (P.ivs[i3]).1 ∧ f_1346 &&& (P.ivs[i3]).2 = f_1346 :=
      ⟨and_sub_trans_right hi3_lo (by decide), by rw [hG2]; decide⟩
    exact hne31 (uniq f_1346 (by decide) (by decide) i3 i1 hc hc1346_1)

private theorem la_base_facets_all :
    (List.range (2 ^ 6)).all (fun b =>
      !inDelta LA_baseGens b || !decide (3 ≤ popCount 6 b) ||
      (b == 19 || b == 21 || b == 22 || b == 44)) = true := by decide

/-- Pure 3-line proof for the 6-variable non-atomistic witness LA_base (sdepth <= 2, spdim = 4). -/
theorem LA_base_no_sdepth_3 (P : HVZPartition LA_baseGens 6 3) : False := by
  have hfac_eq : ∀ b, b < 2 ^ 6 → inDelta LA_baseGens b = true → 3 ≤ popCount 6 b →
      b = 19 ∨ b = 21 ∨ b = 22 ∨ b = 44 := by
    intro b hb hin hsz
    have h := (List.all_eq_true.mp la_base_facets_all) b (List.mem_range.mpr hb)
    simp [hin, hsz] at h
    rcases h with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have mk_mem : ∀ f, f < 2 ^ 6 → inDelta LA_baseGens f = true →
      ∃ idx : Fin P.ivs.length, (P.ivs[idx]).1 &&& f = (P.ivs[idx]).1 ∧ f &&& (P.ivs[idx]).2 = f := by
    intro f hlt hin; obtain ⟨idx, h, _⟩ := P.covers_unique f hlt hin; exact ⟨idx, h⟩
  have uniq : ∀ f (hlt : f < 2 ^ 6) (hin : inDelta LA_baseGens f = true) (i j : Fin P.ivs.length),
      ((P.ivs[i]).1 &&& f = (P.ivs[i]).1 ∧ f &&& (P.ivs[i]).2 = f) →
      ((P.ivs[j]).1 &&& f = (P.ivs[j]).1 ∧ f &&& (P.ivs[j]).2 = f) → i = j := by
    intro f hlt hin i j hi hj; obtain ⟨k, _, hu⟩ := P.covers_unique f hlt hin; exact (hu i hi).trans (hu j hj).symm
  obtain ⟨i3, hi3_lo, hi3_hi⟩ := mk_mem 8 (by decide) (by decide)
  have hm3 := P.valid_iv P.ivs[i3] (List.getElem_mem i3.isLt)
  have hb3 : (P.ivs[i3]).2 = 44 := by
    rcases hfac_eq _ hm3.2.1 hm3.2.2.1 hm3.2.2.2 with h | h | h | h <;>
      (rw [h] at hi3_hi; first | exact h | (exact absurd hi3_hi (by decide)))
  obtain ⟨i5, hi5_lo, hi5_hi⟩ := mk_mem 32 (by decide) (by decide)
  have hm5 := P.valid_iv P.ivs[i5] (List.getElem_mem i5.isLt)
  have hb5 : (P.ivs[i5]).2 = 44 := by
    rcases hfac_eq _ hm5.2.1 hm5.2.2.1 hm5.2.2.2 with h | h | h | h <;>
      (rw [h] at hi5_hi; first | exact h | (exact absurd hi5_hi (by decide)))
  have heq35 : i3 = i5 := uniq 40 (by decide) (by decide) i3 i5
    ⟨and_sub_trans_right hi3_lo (by decide), by rw [hb3]; decide⟩
    ⟨and_sub_trans_right hi5_lo (by decide), by rw [hb5]; decide⟩
  have ha3_zero : (P.ivs[i3]).1 = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    cases h : (P.ivs[i3]).1.testBit k with
    | false => simp
    | true =>
      have h1 := (and_eq_left_iff_testBit _ _).mp hi3_lo k h
      have h2 := (and_eq_left_iff_testBit _ _).mp (heq35 ▸ hi5_lo) k h
      have hb : (8 &&& 32 : Nat).testBit k = true := by rw [Nat.testBit_and, h1, h2]; rfl
      simp at hb
  have hc0_3 : (P.ivs[i3]).1 &&& 0 = (P.ivs[i3]).1 ∧ 0 &&& (P.ivs[i3]).2 = 0 := by
    rw [ha3_zero]; exact ⟨Nat.and_zero 0, Nat.zero_and _⟩
  obtain ⟨i4, hi4_lo, hi4_hi⟩ := mk_mem 16 (by decide) (by decide)
  have hm4 := P.valid_iv P.ivs[i4] (List.getElem_mem i4.isLt)
  have hne43 : i4 ≠ i3 := by intro heq; rw [heq, hb3] at hi4_hi; revert hi4_hi; decide
  have ha4_16 : (P.ivs[i4]).1 = 16 := by
    have hbit4 : (P.ivs[i4]).1.testBit 4 = true := by
      cases hb : (P.ivs[i4]).1.testBit 4 with
      | true => rfl
      | false =>
        have hs := sub_drop_bit_of_false hi4_lo hb
        rw [show (16 : Nat) &&& (16 ^^^ (1 <<< 4)) = 0 by decide] at hs
        have hc : (P.ivs[i4]).1 &&& 0 = (P.ivs[i4]).1 ∧ 0 &&& (P.ivs[i4]).2 = 0 := ⟨hs, Nat.zero_and _⟩
        exact absurd (uniq 0 (by decide) (by decide) i4 i3 hc hc0_3) hne43
    apply Nat.eq_of_testBit_eq; intro k
    cases hk : (P.ivs[i4]).1.testBit k with
    | true =>
      have := (and_eq_left_iff_testBit _ _).mp hi4_lo k hk
      exact this.symm
    | false =>
      have hne : k ≠ 4 := by intro heq; subst heq; rw [hbit4] at hk; exact Bool.noConfusion hk
      have h16f : (16 : Nat).testBit k = false := by
        have hlt16 : (16 : Nat) = 1 <<< 4 := by decide
        rw [hlt16, Nat.testBit_shiftLeft]
        by_cases hle : 4 ≤ k
        · have hp : k - 4 ≠ 0 := by omega
          simp [hle, testBit_one_of_pos hp]
        · simp [hle]
      exact h16f.symm
  have hcol : ∀ (b4 pair : Nat), pair < 2 ^ 6 → inDelta LA_baseGens pair = true →
      (pair.testBit 4 = false) → (16 &&& b4 = 16) → (pair &&& b4 = pair) →
      (∀ c, c = 19 ∨ c = 21 ∨ c = 22 ∨ c = 44 → pair &&& c = pair → c = b4) →
      (P.ivs[i4]).2 = b4 → False := by
    intro b4 pair hp_lt hp_in hp4 h16b hpb huf hb4
    obtain ⟨ip, hip_lo, hip_hi⟩ := mk_mem pair hp_lt hp_in
    have hmp := P.valid_iv P.ivs[ip] (List.getElem_mem ip.isLt)
    have hbp : (P.ivs[ip]).2 = b4 := huf _ (hfac_eq _ hmp.2.1 hmp.2.2.1 hmp.2.2.2) hip_hi
    have hne : ip ≠ i4 := by
      intro heq
      have := (and_eq_left_iff_testBit _ _).mp hip_lo 4 (heq ▸ (by rw [ha4_16]; decide))
      rw [hp4] at this; exact Bool.noConfusion this
    have hcb_4 : (P.ivs[i4]).1 &&& b4 = (P.ivs[i4]).1 ∧ b4 &&& (P.ivs[i4]).2 = b4 := by
      rw [ha4_16, hb4]; exact ⟨h16b, Nat.and_self b4⟩
    have hcb_p : (P.ivs[ip]).1 &&& b4 = (P.ivs[ip]).1 ∧ b4 &&& (P.ivs[ip]).2 = b4 :=
      ⟨and_sub_trans_right hip_lo hpb, by rw [hbp]; exact Nat.and_self b4⟩
    exact hne (uniq b4 (by rw [← hb4]; exact hm4.2.1) (by rw [← hb4]; exact hm4.2.2.1) ip i4 hcb_p hcb_4)
  rcases hfac_eq _ hm4.2.1 hm4.2.2.1 hm4.2.2.2 with h19 | h21 | h22 | h44
  · exact hcol 19 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rintro c (rfl | rfl | rfl | rfl) h <;> first | rfl | (revert h; decide)) h19
  · exact hcol 21 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rintro c (rfl | rfl | rfl | rfl) h <;> first | rfl | (revert h; decide)) h21
  · exact hcol 22 6 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rintro c (rfl | rfl | rfl | rfl) h <;> first | rfl | (revert h; decide)) h22
  · rw [h44] at hi4_hi; revert hi4_hi; decide

end KatthanAmalgamation
