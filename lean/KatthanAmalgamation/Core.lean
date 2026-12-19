/-
  Pure-Init Lean 4.36.0 core definitions and universal theorems for
  the complete resolution of Katthan's Amalgamation Conjecture
  (J. Algebraic Combin. 42 (2015), 507-536; arXiv:1410.3666v2, Conjecture 8.3).
-/

namespace KatthanAmalgamation

/-- Subset relation on bitmask-encoded finite sets. -/
def isSub (a b : Nat) : Bool := (a &&& b) == a

/-- Membership of bitmask `f` in the Boolean interval `[a, b]`. -/
def inIv (a b f : Nat) : Bool := isSub a f && isSub f b

/-- Cardinality of a subset of `{0, ..., n-1}` encoded as a bitmask. -/
def popCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, f => (if f.testBit n then 1 else 0) + popCount n f

/-- Check whether `f` lies in the Stanley-Reisner complex defined by `gens`. -/
def inDelta (gens : List Nat) (f : Nat) : Bool :=
  gens.all (fun g => !isSub g f)

/-- A valid HVZ interval partition of `Delta(gens) ⊆ 2^[n]` with minimum top size `s`. -/
structure HVZPartition (gens : List Nat) (n s : Nat) where
  ivs : List (Nat × Nat)
  valid_iv : ∀ p ∈ ivs,
    p.1 &&& p.2 = p.1 ∧
    p.2 < 2 ^ n ∧
    inDelta gens p.2 = true ∧
    s ≤ popCount n p.2
  covers_unique : ∀ f, f < 2 ^ n → inDelta gens f = true →
    ∃ idx : Fin ivs.length,
      ((ivs[idx]).1 &&& f = (ivs[idx]).1 ∧ f &&& (ivs[idx]).2 = f) ∧
      ∀ j : Fin ivs.length, ((ivs[j]).1 &&& f = (ivs[j]).1 ∧ f &&& (ivs[j]).2 = f) → j = idx

theorem and_eq_left_iff_testBit (a b : Nat) :
    a &&& b = a ↔ ∀ i : Nat, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i ha
    have hbit := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_and, ha, Bool.true_and] at hbit
    exact hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases ha : a.testBit i with
    | false => simp
    | true => simp [h i ha]

theorem isSub_eq_true_iff (a b : Nat) :
    isSub a b = true ↔ ∀ i : Nat, a.testBit i = true → b.testBit i = true := by
  simp only [isSub, beq_iff_eq]
  exact and_eq_left_iff_testBit a b

def isFacet (gens : List Nat) (n b : Nat) : Bool :=
  inDelta gens b && (List.range n).all (fun i =>
    b.testBit i || !inDelta gens (b ||| (1 <<< i)))

structure Poset (α : Type) where
  le : α → α → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y

structure BoundedPoset (α : Type) extends Poset α where
  bot : α
  top : α
  bot_le : ∀ x, le bot x
  le_top : ∀ x, le x top

structure LatticeData (α : Type) extends BoundedPoset α where
  meet : α → α → α
  join : α → α → α
  meet_le_left : ∀ x y, le (meet x y) x
  meet_le_right : ∀ x y, le (meet x y) y
  le_meet : ∀ z x y, le z x → le z y → le z (meet x y)
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ z x y, le x z → le y z → le (join x y) z

/-- Amalgamation poset `L1 # L2 = (L1 × {false}) ∪ (L2 × {true})`. -/
def Amal (α : Type) (sub : α → Prop) := Sum α { x : α // sub x }

def amalLe {α : Type} (P : Poset α) (sub : α → Prop) :
    Amal α sub → Amal α sub → Prop
  | Sum.inl a, Sum.inl b => P.le a b
  | Sum.inl a, Sum.inr b => P.le a b.1
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr a, Sum.inr b => P.le a.1 b.1

theorem amalPoset_refl {α : Type} (P : Poset α) (sub : α → Prop) (x : Amal α sub) :
    amalLe P sub x x := by
  cases x with
  | inl a => exact P.le_refl a
  | inr b => exact P.le_refl b.1

theorem amalPoset_trans {α : Type} (P : Poset α) (sub : α → Prop)
    (x y z : Amal α sub) (hxy : amalLe P sub x y) (hyz : amalLe P sub y z) :
    amalLe P sub x z := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      cases z with
      | inl c => exact P.le_trans _ _ _ hxy hyz
      | inr c => exact P.le_trans _ _ _ hxy hyz
    | inr b =>
      cases z with
      | inl c => exact False.elim hyz
      | inr c => exact P.le_trans _ _ _ hxy hyz
  | inr a =>
    cases y with
    | inl b => exact False.elim hxy
    | inr b =>
      cases z with
      | inl c => exact False.elim hyz
      | inr c => exact P.le_trans _ _ _ hxy hyz

theorem amalPoset_antisymm {α : Type} (P : Poset α) (sub : α → Prop)
    (x y : Amal α sub) (hxy : amalLe P sub x y) (hyx : amalLe P sub y x) :
    x = y := by
  cases x <;> cases y
  · exact congrArg Sum.inl (P.le_antisymm _ _ hxy hyx)
  · exact False.elim hyx
  · exact False.elim hxy
  · exact congrArg Sum.inr (Subtype.ext (P.le_antisymm _ _ hxy hyx))

def prodPoset {α β : Type} (P : Poset α) (Q : Poset β) : Poset (α × β) where
  le x y := P.le x.1 y.1 ∧ Q.le x.2 y.2
  le_refl x := ⟨P.le_refl x.1, Q.le_refl x.2⟩
  le_trans _ _ _ h1 h2 := ⟨P.le_trans _ _ _ h1.1 h2.1, Q.le_trans _ _ _ h1.2 h2.2⟩
  le_antisymm _ _ h1 h2 := Prod.ext (P.le_antisymm _ _ h1.1 h2.1) (Q.le_antisymm _ _ h1.2 h2.2)

def prodLattice {α β : Type} (L : LatticeData α) (M : LatticeData β) : LatticeData (α × β) where
  toPoset := prodPoset L.toPoset M.toPoset
  bot := (L.bot, M.bot)
  top := (L.top, M.top)
  bot_le x := ⟨L.bot_le x.1, M.bot_le x.2⟩
  le_top x := ⟨L.le_top x.1, M.le_top x.2⟩
  meet x y := (L.meet x.1 y.1, M.meet x.2 y.2)
  join x y := (L.join x.1 y.1, M.join x.2 y.2)
  meet_le_left x y := ⟨L.meet_le_left x.1 y.1, M.meet_le_left x.2 y.2⟩
  meet_le_right x y := ⟨L.meet_le_right x.1 y.1, M.meet_le_right x.2 y.2⟩
  le_meet _ _ _ h1 h2 := ⟨L.le_meet _ _ _ h1.1 h2.1, M.le_meet _ _ _ h1.2 h2.2⟩
  le_join_left x y := ⟨L.le_join_left x.1 y.1, M.le_join_left x.2 y.2⟩
  le_join_right x y := ⟨L.le_join_right x.1 y.1, M.le_join_right x.2 y.2⟩
  join_le _ _ _ h1 h2 := ⟨L.join_le _ _ _ h1.1 h2.1, M.join_le _ _ _ h1.2 h2.2⟩

/-- Exact order isomorphism `(L1 × B) # (L2 × B) ≃ (L1 # L2) × B`. -/
def amalProdTo {α β : Type} (sub : α → Prop) :
    Amal (α × β) (fun p => sub p.1) → Amal α sub × β
  | Sum.inl (a, b) => (Sum.inl a, b)
  | Sum.inr ⟨(a, b), ha⟩ => (Sum.inr ⟨a, ha⟩, b)

def amalProdFrom {α β : Type} (sub : α → Prop) :
    Amal α sub × β → Amal (α × β) (fun p => sub p.1)
  | (Sum.inl a, b) => Sum.inl (a, b)
  | (Sum.inr ⟨a, ha⟩, b) => Sum.inr ⟨(a, b), ha⟩

theorem amalProd_left_inv {α β : Type} (sub : α → Prop) (x : Amal (α × β) (fun p => sub p.1)) :
    amalProdFrom sub (amalProdTo sub x) = x := by
  cases x <;> rfl

theorem amalProd_right_inv {α β : Type} (sub : α → Prop) (y : Amal α sub × β) :
    amalProdTo sub (amalProdFrom sub y) = y := by
  cases y with
  | mk x b => cases x <;> rfl

theorem amalProd_order_iff {α β : Type} (P : Poset α) (Q : Poset β) (sub : α → Prop)
    (x y : Amal (α × β) (fun p => sub p.1)) :
    amalLe (prodPoset P Q) (fun p => sub p.1) x y ↔
    (prodPoset ⟨amalLe P sub, amalPoset_refl P sub, amalPoset_trans P sub, amalPoset_antisymm P sub⟩ Q).le
      (amalProdTo sub x) (amalProdTo sub y) := by
  cases x with
  | inl p => cases y <;> rfl
  | inr p => cases y with
    | inl q => simp [amalLe, prodPoset, amalProdTo]
    | inr q => rfl

theorem prod_preserves_bounded_sublattice {α β : Type}
    (L : LatticeData α) (M : LatticeData β) (sub : α → Prop)
    (hbot : sub L.bot) (htop : sub L.top)
    (hmeet : ∀ x y, sub x → sub y → sub (L.meet x y))
    (hjoin : ∀ x y, sub x → sub y → sub (L.join x y)) :
    sub (prodLattice L M).bot.1 ∧
    sub (prodLattice L M).top.1 ∧
    (∀ x y, sub x.1 → sub y.1 → sub ((prodLattice L M).meet x y).1) ∧
    (∀ x y, sub x.1 → sub y.1 → sub ((prodLattice L M).join x y).1) :=
  ⟨hbot, htop, fun x y hx hy => hmeet x.1 y.1 hx hy, fun x y hx hy => hjoin x.1 y.1 hx hy⟩

def firstZeroBit : Nat → Nat → Option Nat
  | 0, _ => none
  | m + 1, f =>
    match firstZeroBit m f with
    | some i => some i
    | none => if f.testBit m then none else some m

theorem all_true_below_imp_ge_pow_sub_one : ∀ (m f : Nat),
    (∀ i, i < m → f.testBit i = true) → 2 ^ m - 1 ≤ f := by
  intro m f h
  have hrem : f % 2 ^ m = 2 ^ m - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < m
    · rw [decide_eq_true hi, Bool.true_and, h i hi]
    · rw [decide_eq_false hi, Bool.false_and]
  have hle : f % 2 ^ m ≤ f := Nat.mod_le f (2 ^ m)
  omega

theorem firstZeroBit_none_imp_all_true : ∀ (m f : Nat),
    firstZeroBit m f = none → ∀ i, i < m → f.testBit i = true := by
  intro m
  induction m with
  | zero => intro f _ i hi; omega
  | succ m ih =>
    intro f h i hi
    simp only [firstZeroBit] at h
    cases hfz : firstZeroBit m f with
    | some j => simp [hfz] at h
    | none =>
      simp [hfz] at h
      by_cases him : i < m
      · exact ih f hfz i him
      · have heq : i = m := by omega
        rw [heq]
        cases hbm : f.testBit m with
        | false => simp [hbm] at h
        | true => rfl

theorem firstZeroBit_some_spec : ∀ (m f i : Nat),
    firstZeroBit m f = some i →
    i < m ∧ f.testBit i = false ∧ (∀ j, j < i → f.testBit j = true) := by
  intro m
  induction m with
  | zero => intro f i h; simp [firstZeroBit] at h
  | succ m ih =>
    intro f i h
    simp only [firstZeroBit] at h
    cases hfz : firstZeroBit m f with
    | some k =>
      simp [hfz] at h; subst h
      have ⟨hk, hf, hprev⟩ := ih f k hfz
      exact ⟨Nat.lt_succ_of_lt hk, hf, hprev⟩
    | none =>
      simp [hfz] at h
      cases hbm : f.testBit m with
      | true => simp [hbm] at h
      | false =>
        simp [hbm] at h; subst h
        exact ⟨Nat.lt_succ_self m, hbm, firstZeroBit_none_imp_all_true m f hfz⟩

/-- Exact partition of `K[Z] / (x_0 ... x_{m-1})` into `m` Stanley spaces of dimension `m - 1`. -/
theorem b1_complement_unique_partition (m f : Nat) (hf : f < 2 ^ m - 1) :
    ∃ i : Nat,
      (i < m ∧ f.testBit i = false ∧ (∀ j, j < i → f.testBit j = true)) ∧
      ∀ k : Nat, (k < m ∧ f.testBit k = false ∧ (∀ j, j < k → f.testBit j = true)) → k = i := by
  cases hfz : firstZeroBit m f with
  | none =>
    have hall := firstZeroBit_none_imp_all_true m f hfz
    have hge := all_true_below_imp_ge_pow_sub_one m f hall
    omega
  | some i =>
    have hspec := firstZeroBit_some_spec m f i hfz
    refine ⟨i, hspec, ?_⟩
    intro k hk
    by_cases hlt : k < i
    · have := hspec.2.2 k hlt
      rw [hk.2.1] at this; exact Bool.noConfusion this
    · by_cases hgt : i < k
      · have := hk.2.2 i hgt
        rw [hspec.2.1] at this; exact Bool.noConfusion this
      · omega

theorem not_hvz_of_no_large_superset (gens : List Nat) (n s f : Nat)
    (hf_lt : f < 2 ^ n) (hf_in : inDelta gens f = true)
    (hno : ∀ b, b < 2 ^ n → inDelta gens b = true → isSub f b = true → popCount n b < s) :
    HVZPartition gens n s → False := by
  intro P
  obtain ⟨idx, hcov, _⟩ := P.covers_unique f hf_lt hf_in
  have hmem := P.valid_iv P.ivs[idx] (List.getElem_mem idx.isLt)
  have hsub : isSub f (P.ivs[idx]).2 = true := by
    simp only [isSub, beq_iff_eq]; exact hcov.2
  have hlt := hno (P.ivs[idx]).2 hmem.2.1 hmem.2.2.1 hsub
  omega

end KatthanAmalgamation
