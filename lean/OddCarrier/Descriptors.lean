/-
Series #15 (odd-carrier-all-strata-assembly) — Stage 2.2:
Canonical descriptors `EvenDesc n k` and `GapDesc n k` (`g = (B, π)` with `Fin b`,
`1 ≤ b ≤ min k |J|`), `extractProfile`, and necessity of the 4 `Spec` constraints:
(1) origin-confined locality, (2) `Γ`-equivariance, (3) A-band owner-forcing,
and (4) general covering one-hot (`B ∪ C = [n]`).
-/
import OddCarrier.Terms

set_option autoImplicit false

namespace OddCarrier

open M

/-! ### List indexing & update helpers (axiom-free, core-only) -/

def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, i + 1 => listGetNat xs i

def listSetNat : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listSetNat xs i v

def listGetBool : List Bool → Nat → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: xs, i + 1 => listGetBool xs i

def listSetBool : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listSetBool xs i v

theorem listSetNat_length (l : List Nat) (i v : Nat) :
    (listSetNat l i v).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i' => simp [listSetNat, ih]

theorem listSetBool_length (l : List Bool) (i : Nat) (v : Bool) :
    (listSetBool l i v).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i' => simp [listSetBool, ih]

theorem listGetNat_set_eq (l : List Nat) (i v : Nat) (h : i < l.length) :
    listGetNat (listSetNat l i v) i = v := by
  induction l generalizing i with
  | nil => contradiction
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [listSetNat, listGetNat]
      exact ih i' (Nat.lt_of_succ_lt_succ h)

theorem listGetNat_set_ne (l : List Nat) (i j v : Nat) (hne : i ≠ j) :
    listGetNat (listSetNat l i v) j = listGetNat l j := by
  induction l generalizing i j with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [listSetNat, listGetNat]
        exact ih i' j' (fun h => hne (congrArg Nat.succ h))

theorem listGetBool_set_eq (l : List Bool) (i : Nat) (v : Bool) (h : i < l.length) :
    listGetBool (listSetBool l i v) i = v := by
  induction l generalizing i with
  | nil => contradiction
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [listSetBool, listGetBool]
      exact ih i' (Nat.lt_of_succ_lt_succ h)

theorem listGetBool_set_ne (l : List Bool) (i j : Nat) (v : Bool) (hne : i ≠ j) :
    listGetBool (listSetBool l i v) j = listGetBool l j := by
  induction l generalizing i j with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [listSetBool, listGetBool]
        exact ih i' j' (fun h => hne (congrArg Nat.succ h))

theorem listGetNat_replicate_zero (n i : Nat) :
    listGetNat (List.replicate n 0) i = 0 := by
  induction n generalizing i with
  | zero => simp [List.replicate, listGetNat]
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i' => simp [List.replicate, listGetNat, ih]

theorem listGetBool_replicate_false (n i : Nat) :
    listGetBool (List.replicate n false) i = false := by
  induction n generalizing i with
  | zero => simp [List.replicate, listGetBool]
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i' => simp [List.replicate, listGetBool, ih]

theorem listGetNat_append_left (l : List Nat) (x i : Nat) (h : i < l.length) :
    listGetNat (l ++ [x]) i = listGetNat l i := by
  induction l generalizing i with
  | nil => contradiction
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ h)

theorem listGetNat_append_right (l : List Nat) (x : Nat) :
    listGetNat (l ++ [x]) l.length = x := by
  induction l with
  | nil => rfl
  | cons _ xs ih => exact ih

/-! ### Zero-axiom `Fin` and `Bool` boolean equality helpers -/

def finBeq {k : Nat} (a b : Fin k) : Bool := Nat.beq a.val b.val

theorem nat_beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ _ => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | succ a ih =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
    | succ b => exact Iff.trans (ih b) ⟨congrArg Nat.succ, Nat.succ.inj⟩

theorem finBeq_true_iff {k : Nat} (a b : Fin k) : finBeq a b = true ↔ a = b :=
  ⟨fun h => Fin.ext ((nat_beq_true_iff a.val b.val).mp h),
   fun h => h ▸ (nat_beq_true_iff a.val a.val).mpr rfl⟩

theorem finBeq_false_iff {k : Nat} (a b : Fin k) : finBeq a b = false ↔ a ≠ b :=
  ⟨fun h heq => Bool.noConfusion (h ▸ ((finBeq_true_iff a b).mpr heq)),
   fun h => by
     cases hb : finBeq a b
     · rfl
     · exact absurd ((finBeq_true_iff a b).mp hb) h⟩

theorem finBeq_comm {k : Nat} (a b : Fin k) : finBeq a b = finBeq b a := by
  by_cases h : a = b
  · subst h; rfl
  · exact ((finBeq_false_iff a b).mpr h).trans ((finBeq_false_iff b a).mpr (Ne.symm h)).symm

theorem bool_beq_true_iff (a b : Bool) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> exact ⟨fun h => by first | rfl | exact Bool.noConfusion h,
    fun h => by first | rfl | exact Bool.noConfusion h⟩

theorem bool_bne_true_iff (a b : Bool) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> exact ⟨fun h => by first | exact Bool.noConfusion h | exact Bool.noConfusion,
    fun h => by first | exact absurd rfl h | rfl⟩

/-! ### Pair relations (S / C / X) -/

inductive PairType where
  | S : PairType
  | C : PairType
  | X : PairType
  deriving DecidableEq, Repr

def matchPair {k : Nat} (pt : PairType) (u v : M k) : Bool :=
  match u, v with
  | .atom i s, .atom j t =>
    match pt with
    | .S => finBeq i j && (s == t)
    | .C => finBeq i j && (s != t)
    | .X => !(finBeq i j)
  | _, _ => false

theorem matchPair_symm {k : Nat} (pt : PairType) (u v : M k) :
    matchPair pt u v = matchPair pt v u := by
  cases u with
  | bot | top | e => cases v <;> cases pt <;> rfl
  | atom i s =>
    cases v with
    | bot | top | e => cases pt <;> rfl
    | atom j t =>
      cases pt with
      | S | C =>
        simp only [matchPair]
        rw [finBeq_comm i j]
        cases s <;> cases t <;> rfl
      | X =>
        simp only [matchPair]
        rw [finBeq_comm i j]

/-! ### Canonical Signed Orbit Partitions -/

structure RawPart where
  b        : Nat
  blk      : List Nat
  sgn      : List Bool
  repCoord : List Nat
  deriving DecidableEq, Repr

def ValidPartial (n k : Nat) (inJ : Fin n → Bool) (upto : Nat) (r : RawPart) : Prop :=
  r.blk.length = n ∧
  r.sgn.length = n ∧
  r.repCoord.length = r.b ∧
  r.b ≤ k ∧
  (∀ i : Fin n, inJ i = true → i.val < upto → listGetNat r.blk i.val < r.b) ∧
  (∀ i : Fin n, (inJ i = false ∨ upto ≤ i.val) →
    listGetNat r.blk i.val = 0 ∧ listGetBool r.sgn i.val = false) ∧
  (∀ c : Nat, c < r.b →
    ∃ h : listGetNat r.repCoord c < n,
      inJ ⟨listGetNat r.repCoord c, h⟩ = true ∧
      listGetNat r.repCoord c < upto ∧
      listGetNat r.blk (listGetNat r.repCoord c) = c ∧
      listGetBool r.sgn (listGetNat r.repCoord c) = false) ∧
  (∀ i : Fin n, inJ i = true → i.val < upto →
    listGetNat r.repCoord (listGetNat r.blk i.val) ≤ i.val) ∧
  (∀ c1 c2 : Nat, c1 < c2 → c2 < r.b →
    listGetNat r.repCoord c1 < listGetNat r.repCoord c2)

theorem validPartial_b_pos_of_mem {n k : Nat} {inJ : Fin n → Bool} {upto : Nat} {r : RawPart}
    (hv : ValidPartial n k inJ upto r) (i : Fin n) (hiJ : inJ i = true) (hiu : i.val < upto) :
    0 < r.b :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (hv.2.2.2.2.1 i hiJ hiu)

structure CanonPart (n k : Nat) (inJ : Fin n → Bool) where
  raw    : RawPart
  hb_pos : 0 < raw.b
  valid  : ValidPartial n k inJ n raw

namespace CanonPart

def b {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) : Nat := p.raw.b
theorem hb_k {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) : p.b ≤ k := p.valid.2.2.2.1

def blk {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (i : Fin n) : Nat :=
  listGetNat p.raw.blk i.val

def blkFin {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (i : Fin n) : Fin p.b :=
  ⟨p.blk i, by
    by_cases hi : inJ i = true
    · exact p.valid.2.2.2.2.1 i hi i.isLt
    · have hout : inJ i = false := Bool.eq_false_iff.mpr hi
      have h0 : p.blk i = 0 := (p.valid.2.2.2.2.2.1 i (Or.inl hout)).1
      rw [h0]
      exact p.hb_pos⟩

def sgn {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (i : Fin n) : Bool :=
  listGetBool p.raw.sgn i.val

def repCoord {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (c : Fin p.b) : Fin n :=
  ⟨listGetNat p.raw.repCoord c.val, (p.valid.2.2.2.2.2.2.1 c.val c.isLt).1⟩

theorem rep_inJ {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (c : Fin p.b) :
    inJ (p.repCoord c) = true :=
  (p.valid.2.2.2.2.2.2.1 c.val c.isLt).2.1

theorem rep_blk {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (c : Fin p.b) :
    p.blk (p.repCoord c) = c.val :=
  (p.valid.2.2.2.2.2.2.1 c.val c.isLt).2.2.2.1

theorem rep_blkFin {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (c : Fin p.b) :
    p.blkFin (p.repCoord c) = c :=
  Fin.ext (p.rep_blk c)

theorem rep_sgn {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (c : Fin p.b) :
    p.sgn (p.repCoord c) = false :=
  (p.valid.2.2.2.2.2.2.1 c.val c.isLt).2.2.2.2

theorem rep_min {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (i : Fin n)
    (hi : inJ i = true) : (p.repCoord (p.blkFin i)).val ≤ i.val :=
  p.valid.2.2.2.2.2.2.2.1 i hi i.isLt

theorem rep_mono {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (c1 c2 : Fin p.b)
    (h : c1.val < c2.val) : (p.repCoord c1).val < (p.repCoord c2).val :=
  p.valid.2.2.2.2.2.2.2.2 c1.val c2.val h c2.isLt

def repTuple {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) : Fin n → M k :=
  fun i => if inJ i then .atom ⟨p.blk i, Nat.lt_of_lt_of_le (p.blkFin i).isLt p.hb_k⟩ (p.sgn i) else .e

theorem repTuple_isR {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) :
    Term.isRVec p.repTuple := by
  intro i
  simp only [repTuple]
  split <;> rfl

theorem repTuple_e_iff {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (i : Fin n) :
    p.repTuple i = .e ↔ inJ i = false := by
  simp only [repTuple]
  cases inJ i <;> simp

def pairType {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (i j : Fin n) : PairType :=
  if p.blk i = p.blk j then
    if p.sgn i = p.sgn j then .S else .C
  else .X

end CanonPart

abbrev EvenDesc (n k : Nat) := CanonPart n k (fun _ => true)

structure GapDesc (n k : Nat) where
  mask     : List Bool
  mask_len : mask.length = n
  hasB     : ∃ i : Fin n, listGetBool mask i.val = true
  hasJ     : ∃ j : Fin n, listGetBool mask j.val = false
  part     : CanonPart n k (fun i => !(listGetBool mask i.val))

namespace GapDesc

def inB {n k : Nat} (g : GapDesc n k) (i : Fin n) : Bool := listGetBool g.mask i.val
def b {n k : Nat} (g : GapDesc n k) : Nat := g.part.b
def repCoord {n k : Nat} (g : GapDesc n k) (c : Fin g.part.b) : Fin n := g.part.repCoord c
def repTuple {n k : Nat} (g : GapDesc n k) : Fin n → M k := g.part.repTuple

theorem repTuple_e_iff {n k : Nat} (g : GapDesc n k) (i : Fin n) :
    g.repTuple i = .e ↔ g.inB i = true := by
  rw [repTuple, CanonPart.repTuple_e_iff]
  simp only [inB]
  cases listGetBool g.mask i.val <;> simp

theorem repTuple_isR {n k : Nat} (g : GapDesc n k) : Term.isRVec g.repTuple :=
  g.part.repTuple_isR

end GapDesc

/-! ### Membership `InPart`, `InEven`, `InGap`, and `Γ`-Orbit Transport -/

def InPart {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) (x : Fin n → M k) : Prop :=
  Term.isRVec x ∧
  (∀ i, inJ i = true ↔ isAnf (x i) = true) ∧
  (∀ i j : Fin n, inJ i = true → inJ j = true →
    ∀ oi oj si sj, x i = .atom oi si → x j = .atom oj sj →
      (p.blk i = p.blk j ↔ oi = oj) ∧
      (p.blk i = p.blk j → xor (p.sgn i) (p.sgn j) = xor si sj))

def InEven {n k : Nat} (σ : EvenDesc n k) (x : Fin n → M k) : Prop := InPart σ x
def InGap {n k : Nat} (g : GapDesc n k) (x : Fin n → M k) : Prop := InPart g.part x

theorem inPart_repTuple {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) :
    InPart p p.repTuple := by
  refine ⟨p.repTuple_isR, ?_, ?_⟩
  · intro i
    simp only [CanonPart.repTuple]
    cases inJ i <;> simp [isAnf]
  · intro i j hi hj oi oj si sj hxi hxj
    simp only [CanonPart.repTuple, hi, hj, ite_true] at hxi hxj
    cases hxi
    cases hxj
    constructor
    · constructor
      · intro h; simp [h]
      · intro h; exact congrArg Fin.val h
    · intro _; rfl

private theorem bool_xor_eq_of_eq (a b c d : Bool) (h1 : a = b) (h2 : c = d) :
    xor a b = xor c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem bool_xor_eq_of_ne (a b c d : Bool) (h1 : a ≠ b) (h2 : c ≠ d) :
    xor a b = xor c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_self_eq (a b : Bool) : xor a a = xor b b := by
  cases a <;> cases b <;> rfl

private theorem bool_eq_xor_of_xor_false (a b c : Bool) (h : xor a false = xor b c) :
    b = xor a c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem bool_xor_step_match (a b c d : Bool) (h : xor a false = xor b c) :
    xor a (xor d c) = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem bool_xor_step_symm (a s sj su : Bool) (h : xor a s = xor sj su) :
    xor s a = xor su sj := by
  cases a <;> cases s <;> cases sj <;> cases su <;> simp_all

theorem inPart_of_matchPair {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ)
    (x : Fin n → M k) (hxR : Term.isRVec x)
    (hJ : ∀ i, inJ i = true ↔ isAnf (x i) = true)
    (hm : ∀ i j : Fin n, i.val < j.val → inJ i = true → inJ j = true →
      matchPair (p.pairType i j) (x i) (x j) = true) :
    InPart p x := by
  refine ⟨hxR, hJ, ?_⟩
  intro i j hi hj oi oj si sj hxi hxj
  have check_ordered : ∀ a b : Fin n, a.val < b.val → inJ a = true → inJ b = true →
      ∀ oa ob sa sb, x a = .atom oa sa → x b = .atom ob sb →
        (p.blk a = p.blk b ↔ oa = ob) ∧
        (p.blk a = p.blk b → xor (p.sgn a) (p.sgn b) = xor sa sb) := by
    intro a b hab ha hb oa ob sa sb hxa hxb
    have hmp := hm a b hab ha hb
    simp only [CanonPart.pairType, hxa, hxb, matchPair] at hmp
    by_cases hblk : p.blk a = p.blk b
    · by_cases hsgn : p.sgn a = p.sgn b
      · simp only [hblk, hsgn, ite_true, Bool.and_eq_true, finBeq_true_iff, bool_beq_true_iff] at hmp
        exact ⟨⟨fun _ => hmp.1, fun _ => hblk⟩, fun _ => bool_xor_eq_of_eq _ _ _ _ hsgn hmp.2⟩
      · simp only [hblk, hsgn, ite_false, ite_true, Bool.and_eq_true, finBeq_true_iff,
          bool_bne_true_iff] at hmp
        exact ⟨⟨fun _ => hmp.1, fun _ => hblk⟩, fun _ => bool_xor_eq_of_ne _ _ _ _ hsgn hmp.2⟩
    · simp only [hblk, ite_false, Bool.not_eq_true', finBeq_false_iff] at hmp
      exact ⟨⟨fun h => absurd h hblk, fun h => absurd h hmp⟩, fun h => absurd h hblk⟩
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact check_ordered i j hlt hi hj oi oj si sj hxi hxj
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [hxi] at hxj
    cases hxj
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => bool_xor_self_eq _ _⟩
  · have hco := check_ordered j i hgt hj hi oj oi sj si hxj hxi
    refine ⟨⟨fun h => (hco.1.mp h.symm).symm, fun h => (hco.1.mpr h.symm).symm⟩, fun h => ?_⟩
    exact (bool_xor_comm (p.sgn i) (p.sgn j)).trans ((hco.2 h.symm).trans (bool_xor_comm sj si))

theorem inPart_iso_of_rep {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ)
    {x : Fin n → M k} (hx : InPart p x) :
    ∃ γ : Iso k, ∀ i, γ.apply (p.repTuple i) = x i := by
  rcases hx with ⟨hxR, hJ, hrel⟩
  -- For each block `c : Fin p.b`, extract the atom at `x (p.repCoord c)`.
  let getOrb : Fin p.b → Fin k := fun c =>
    match x (p.repCoord c) with
    | .atom o _ => o
    | _ => ⟨0, Nat.lt_of_lt_of_le p.hb_pos p.hb_k⟩
  let getFlip : Fin p.b → Bool := fun c =>
    match x (p.repCoord c) with
    | .atom _ s => s
    | _ => false
  have hrep_atom : ∀ c : Fin p.b, x (p.repCoord c) = .atom (getOrb c) (getFlip c) := by
    intro c
    have hanf : isAnf (x (p.repCoord c)) = true := (hJ _).mp (p.rep_inJ c)
    cases hxc : x (p.repCoord c) <;> simp_all [isAnf, getOrb, getFlip]
  have hinj : ∀ c1 c2 : Fin p.b, getOrb c1 = getOrb c2 → c1 = c2 := by
    intro c1 c2 ho
    have hrel_c := hrel (p.repCoord c1) (p.repCoord c2) (p.rep_inJ c1) (p.rep_inJ c2)
      (getOrb c1) (getOrb c2) (getFlip c1) (getFlip c2) (hrep_atom c1) (hrep_atom c2)
    have hblkeq := hrel_c.1.mpr ho
    rw [p.rep_blk c1, p.rep_blk c2] at hblkeq
    exact Fin.ext hblkeq
  obtain ⟨γ, hγ⟩ := Iso.extendInj p.hb_k getOrb hinj getFlip
  refine ⟨γ, fun i => ?_⟩
  by_cases hi : inJ i = true
  · have hanf : isAnf (x i) = true := (hJ i).mp hi
    cases hxi : x i with
    | bot | top | e => simp [hxi, isAnf] at hanf
    | atom oi si =>
      let c := p.blkFin i
      have hrel_i := hrel i (p.repCoord c) hi (p.rep_inJ c)
        oi (getOrb c) si (getFlip c) hxi (hrep_atom c)
      have hblkeq : p.blk i = p.blk (p.repCoord c) := by
        simp [c, p.rep_blk, CanonPart.blkFin]
      have hoi : oi = getOrb c := hrel_i.1.mp hblkeq
      have hsgn : xor (p.sgn i) (p.sgn (p.repCoord c)) = xor si (getFlip c) := hrel_i.2 hblkeq
      rw [p.rep_sgn c] at hsgn
      have hsi : si = xor (p.sgn i) (getFlip c) := bool_eq_xor_of_xor_false _ _ _ hsgn
      have hperm := (hγ c).1
      have hflip := (hγ c).2
      simp only [CanonPart.repTuple, hi, ite_true, Iso.apply]
      have hcval : (⟨p.blk i, Nat.lt_of_lt_of_le (p.blkFin i).isLt p.hb_k⟩ : Fin k) =
          ⟨c.val, Nat.lt_of_lt_of_le c.isLt p.hb_k⟩ := rfl
      rw [hcval, hperm, hflip, ← hoi, ← hsi]
  · have hif : inJ i = false := Bool.eq_false_iff.mpr hi
    have hnotanf : isAnf (x i) = false := by
      cases hanf : isAnf (x i)
      · rfl
      · exact absurd ((hJ i).mpr hanf) hi
    have hxe : x i = .e := by
      rcases (M.isR_iff (x i)).mp (hxR i) with he | ha
      · exact he
      · simp [ha] at hnotanf
    simp [CanonPart.repTuple, hif, Iso.apply, hxe]

/-! ### Constructive Enumeration of All `EvenDesc` and `GapDesc` -/

def stepRaw (n k u : Nat) (inJ : Fin n → Bool) (cur : List RawPart) : List RawPart :=
  if hu : u < n then
    if inJ ⟨u, hu⟩ = true then
      cur.flatMap fun r =>
        ((List.range r.b).flatMap fun c =>
          [false, true].map fun s =>
            { b := r.b
              blk := listSetNat r.blk u c
              sgn := listSetBool r.sgn u s
              repCoord := r.repCoord }) ++
        (if r.b < k then
          [{ b := r.b + 1
             blk := listSetNat r.blk u r.b
             sgn := listSetBool r.sgn u false
             repCoord := r.repCoord ++ [u] }]
        else [])
    else cur
  else cur

def enumPartialRaw (n k : Nat) (inJ : Fin n → Bool) : Nat → List RawPart
  | 0 => [{ b := 0, blk := List.replicate n 0, sgn := List.replicate n false, repCoord := [] }]
  | u + 1 => stepRaw n k u inJ (enumPartialRaw n k inJ u)

def InPartialRaw {n k : Nat} (inJ : Fin n → Bool) (r : RawPart) (upto : Nat) (x : Fin n → M k) : Prop :=
  (∀ i : Fin n, inJ i = true → i.val < upto → listGetNat r.blk i.val < r.b) ∧
  (∀ i j : Fin n, inJ i = true → inJ j = true → i.val < upto → j.val < upto →
    ∀ oi oj si sj, x i = .atom oi si → x j = .atom oj sj →
      (listGetNat r.blk i.val = listGetNat r.blk j.val ↔ oi = oj) ∧
      (listGetNat r.blk i.val = listGetNat r.blk j.val →
        xor (listGetBool r.sgn i.val) (listGetBool r.sgn j.val) = xor si sj))

theorem enumPartialRaw_valid (n k : Nat) (inJ : Fin n → Bool) (upto : Nat) :
    ∀ r ∈ enumPartialRaw n k inJ upto, ValidPartial n k inJ upto r := by
  induction upto with
  | zero =>
    intro r hr
    simp only [enumPartialRaw, List.mem_singleton] at hr
    subst hr
    refine ⟨List.length_replicate, List.length_replicate, rfl, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _ h0; exact absurd h0 (Nat.not_lt_zero _)
    · intro i _; exact ⟨listGetNat_replicate_zero n i.val, listGetBool_replicate_false n i.val⟩
    · intro c hc; exact absurd hc (Nat.not_lt_zero _)
    · intro i _ h0; exact absurd h0 (Nat.not_lt_zero _)
    · intro _ _ _ hc2; exact absurd hc2 (Nat.not_lt_zero _)
  | succ u ih =>
    intro r hr
    simp only [enumPartialRaw, stepRaw] at hr
    by_cases hu : u < n
    · simp only [hu, dite_true] at hr
      by_cases hJu : inJ ⟨u, hu⟩ = true
      · simp only [hJu, ite_true, List.mem_flatMap, List.mem_append] at hr
        rcases hr with ⟨r0, hr0, hbranch⟩
        have hv0 := ih r0 hr0
        rcases hv0 with ⟨hlb0, hls0, hlr0, hbk0, hlt0, hout0, hrep0, hmin0, hmono0⟩
        rcases hbranch with hsame | hnew
        · simp only [List.mem_range, List.mem_map, List.mem_cons,
            List.not_mem_nil, or_false] at hsame
          rcases hsame with ⟨c, hc, s, _, rfl⟩
          refine ⟨by rw [listSetNat_length]; exact hlb0,
                  by rw [listSetBool_length]; exact hls0,
                  hlr0, hbk0, ?_, ?_, ?_, ?_, hmono0⟩
          · intro i hi hiu
            by_cases hiu_eq : i.val = u
            · rw [hiu_eq, listGetNat_set_eq r0.blk u c (hlb0 ▸ hu)]
              exact hc
            · have hlt_u : i.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq
              rw [listGetNat_set_ne r0.blk u i.val c (Ne.symm hiu_eq)]
              exact hlt0 i hi hlt_u
          · intro i hor
            have hiu_ne : u ≠ i.val := by
              intro heq
              rcases hor with hif | hle
              · have : ⟨u, hu⟩ = i := Fin.ext heq
                rw [this] at hJu
                rw [hJu] at hif; contradiction
              · exact Nat.not_lt_of_ge hle (heq ▸ Nat.lt_succ_self u)
            have hor' : inJ i = false ∨ u ≤ i.val := by
              rcases hor with hif | hle
              · exact Or.inl hif
              · exact Or.inr (Nat.le_of_lt hle)
            rw [listGetNat_set_ne r0.blk u i.val c hiu_ne,
                listGetBool_set_ne r0.sgn u i.val s hiu_ne]
            exact hout0 i hor'
          · intro c' hc'
            obtain ⟨hn, hJrep, hltrep, hblkrep, hsgnrep⟩ := hrep0 c' hc'
            have hne_u : u ≠ listGetNat r0.repCoord c' :=
              Ne.symm (Nat.ne_of_lt hltrep)
            refine ⟨hn, hJrep, Nat.lt_succ_of_lt hltrep, ?_, ?_⟩
            · rw [listGetNat_set_ne r0.blk u _ c hne_u]; exact hblkrep
            · rw [listGetBool_set_ne r0.sgn u _ s hne_u]; exact hsgnrep
          · intro i hi hiu
            by_cases hiu_eq : i.val = u
            · rw [hiu_eq, listGetNat_set_eq r0.blk u c (hlb0 ▸ hu)]
              obtain ⟨_, _, hltrep, _, _⟩ := hrep0 c hc
              exact Nat.le_of_lt hltrep
            · have hlt_u : i.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq
              rw [listGetNat_set_ne r0.blk u i.val c (Ne.symm hiu_eq)]
              exact hmin0 i hi hlt_u
        · by_cases hbk_lt : r0.b < k
          · simp only [hbk_lt, ite_true, List.mem_singleton] at hnew
            subst hnew
            refine ⟨by rw [listSetNat_length]; exact hlb0,
                    by rw [listSetBool_length]; exact hls0,
                    by simp [hlr0],
                    hbk_lt, ?_, ?_, ?_, ?_, ?_⟩
            · intro i hi hiu
              by_cases hiu_eq : i.val = u
              · rw [hiu_eq, listGetNat_set_eq r0.blk u r0.b (hlb0 ▸ hu)]
                exact Nat.lt_succ_self r0.b
              · have hlt_u : i.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq
                rw [listGetNat_set_ne r0.blk u i.val r0.b (Ne.symm hiu_eq)]
                exact Nat.lt_succ_of_lt (hlt0 i hi hlt_u)
            · intro i hor
              have hiu_ne : u ≠ i.val := by
                intro heq
                rcases hor with hif | hle
                · have : ⟨u, hu⟩ = i := Fin.ext heq
                  rw [this] at hJu
                  rw [hJu] at hif; contradiction
                · exact Nat.not_lt_of_ge hle (heq ▸ Nat.lt_succ_self u)
              have hor' : inJ i = false ∨ u ≤ i.val := by
                rcases hor with hif | hle
                · exact Or.inl hif
                · exact Or.inr (Nat.le_of_lt hle)
              rw [listGetNat_set_ne r0.blk u i.val r0.b hiu_ne,
                  listGetBool_set_ne r0.sgn u i.val false hiu_ne]
              exact hout0 i hor'
            · intro c' hc'
              by_cases hcb : c' = r0.b
              · subst hcb
                have har := listGetNat_append_right r0.repCoord u
                rw [hlr0] at har
                rw [har]
                refine ⟨hu, hJu, Nat.lt_succ_self u, ?_, ?_⟩
                · exact listGetNat_set_eq r0.blk u r0.b (hlb0 ▸ hu)
                · exact listGetBool_set_eq r0.sgn u false (hls0 ▸ hu)
              · have hc_lt : c' < r0.b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc') hcb
                rw [listGetNat_append_left r0.repCoord u c' (hlr0 ▸ hc_lt)]
                obtain ⟨hn, hJrep, hltrep, hblkrep, hsgnrep⟩ := hrep0 c' hc_lt
                have hne_u : u ≠ listGetNat r0.repCoord c' := Ne.symm (Nat.ne_of_lt hltrep)
                refine ⟨hn, hJrep, Nat.lt_succ_of_lt hltrep, ?_, ?_⟩
                · rw [listGetNat_set_ne r0.blk u _ r0.b hne_u]; exact hblkrep
                · rw [listGetBool_set_ne r0.sgn u _ false hne_u]; exact hsgnrep
            · intro i hi hiu
              by_cases hiu_eq : i.val = u
              · rw [hiu_eq, listGetNat_set_eq r0.blk u r0.b (hlb0 ▸ hu)]
                have har := listGetNat_append_right r0.repCoord u
                rw [hlr0] at har
                rw [har]
                exact Nat.le_refl _
              · have hlt_u : i.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq
                rw [listGetNat_set_ne r0.blk u i.val r0.b (Ne.symm hiu_eq)]
                have hlt_b : listGetNat r0.blk i.val < r0.b := hlt0 i hi hlt_u
                rw [listGetNat_append_left r0.repCoord u _ (hlr0 ▸ hlt_b)]
                exact hmin0 i hi hlt_u
            · intro c1 c2 h12 hc2
              by_cases hc2b : c2 = r0.b
              · subst hc2b
                have har := listGetNat_append_right r0.repCoord u
                rw [hlr0] at har
                rw [har]
                rw [listGetNat_append_left r0.repCoord u c1 (hlr0 ▸ h12)]
                exact (hrep0 c1 h12).2.2.1
              · have hc2_lt : c2 < r0.b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc2) hc2b
                have hc1_lt : c1 < r0.b := Nat.lt_trans h12 hc2_lt
                rw [listGetNat_append_left r0.repCoord u c1 (hlr0 ▸ hc1_lt),
                    listGetNat_append_left r0.repCoord u c2 (hlr0 ▸ hc2_lt)]
                exact hmono0 c1 c2 h12 hc2_lt
          · simp [hbk_lt] at hnew
      · simp only [hJu] at hr
        have hv0 := ih r hr
        rcases hv0 with ⟨hlb0, hls0, hlr0, hbk0, hlt0, hout0, hrep0, hmin0, hmono0⟩
        refine ⟨hlb0, hls0, hlr0, hbk0, ?_, ?_, ?_, ?_, hmono0⟩
        · intro i hi hiu
          by_cases hiu_eq : i.val = u
          · have : ⟨u, hu⟩ = i := Fin.ext hiu_eq.symm
            rw [← this] at hi
            rw [hi] at hJu; contradiction
          · exact hlt0 i hi (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq)
        · intro i hor
          rcases hor with hif | hle
          · exact hout0 i (Or.inl hif)
          · exact hout0 i (Or.inr (Nat.le_of_lt hle))
        · intro c hc
          obtain ⟨hn, hJrep, hltrep, hblkrep, hsgnrep⟩ := hrep0 c hc
          exact ⟨hn, hJrep, Nat.lt_succ_of_lt hltrep, hblkrep, hsgnrep⟩
        · intro i hi hiu
          by_cases hiu_eq : i.val = u
          · have : ⟨u, hu⟩ = i := Fin.ext hiu_eq.symm
            rw [← this] at hi
            rw [hi] at hJu; contradiction
          · exact hmin0 i hi (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq)
    · simp only [hu, dite_false] at hr
      have hv0 := ih r hr
      rcases hv0 with ⟨hlb0, hls0, hlr0, hbk0, hlt0, hout0, hrep0, hmin0, hmono0⟩
      refine ⟨hlb0, hls0, hlr0, hbk0, ?_, ?_, ?_, ?_, hmono0⟩
      · intro i hi _; exact hlt0 i hi (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hu))
      · intro i hor
        rcases hor with hif | hle
        · exact hout0 i (Or.inl hif)
        · exact absurd i.isLt (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_lt hu) (Nat.le_of_lt hle)))
      · intro c hc
        obtain ⟨hn, hJrep, hltrep, hblkrep, hsgnrep⟩ := hrep0 c hc
        exact ⟨hn, hJrep, Nat.lt_succ_of_lt hltrep, hblkrep, hsgnrep⟩
      · intro i hi _; exact hmin0 i hi (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hu))

private def finErase {k : Nat} (a : Fin k) : List (Fin k) → List (Fin k)
  | [] => []
  | x :: xs => if x = a then xs else x :: finErase a xs

private theorem mem_finErase_of_ne {k : Nat} {a x : Fin k} {l : List (Fin k)}
    (hne : x ≠ a) (hx : x ∈ l) : x ∈ finErase a l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [finErase]
    by_cases hy : y = a
    · subst hy
      simp only [ite_true]
      rcases List.mem_cons.mp hx with rfl | hys
      · exact absurd rfl hne
      · exact hys
    · simp only [hy, ite_false]
      rcases List.mem_cons.mp hx with rfl | hys
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hys)

private theorem length_finErase_succ {k : Nat} {a : Fin k} {l : List (Fin k)}
    (ha : a ∈ l) : (finErase a l).length + 1 = l.length := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    simp only [finErase]
    by_cases hy : y = a
    · simp [hy]
    · simp only [hy, ite_false, List.length_cons]
      rcases List.mem_cons.mp ha with rfl | hys
      · exact absurd rfl hy
      · rw [ih hys]

private theorem nodup_fin_card_le {k : Nat} (l : List (Fin k))
    (hnod : l.Nodup) : l.length ≤ k := by
  -- Every element of `l` is in `List.finRange k`, so `l.length ≤ (List.finRange k).length = k`.
  have hsub : ∀ x ∈ l, x ∈ List.finRange k := fun x _ => List.mem_finRange x
  have hlen : ∀ (l1 l2 : List (Fin k)), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro l2 hnd hs
      have hnd_a : a ∉ as := (List.nodup_cons.mp hnd).1
      have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
      have ha2 : a ∈ l2 := hs a List.mem_cons_self
      have ih_res := ih (finErase a l2) hnd_as (fun x hx => by
        have hx2 : x ∈ l2 := hs x (List.mem_cons_of_mem _ hx)
        have hxne : x ≠ a := fun h => hnd_a (h ▸ hx)
        exact mem_finErase_of_ne hxne hx2)
      have hl2 := length_finErase_succ ha2
      rw [List.length_cons, ← hl2]
      exact Nat.succ_le_succ ih_res
  have := hlen l (List.finRange k) hnod hsub
  simpa [List.length_finRange] using this

theorem exists_inPartialRaw_mem_enumPartialRaw {n k : Nat} (inJ : Fin n → Bool)
    (x : Fin n → M k) (_hxR : Term.isRVec x) (hJ : ∀ i, inJ i = true ↔ isAnf (x i) = true) :
    ∀ upto : Nat, ∃ r ∈ enumPartialRaw n k inJ upto, InPartialRaw inJ r upto x := by
  intro upto
  induction upto with
  | zero =>
    refine ⟨_, List.mem_singleton.mpr rfl, ?_, ?_⟩
    · intro i _ h0; exact absurd h0 (Nat.not_lt_zero _)
    · intro i j _ _ h0; exact absurd h0 (Nat.not_lt_zero _)
  | succ u ih =>
    rcases ih with ⟨r0, hr0, hlt0, hrel0⟩
    have hv0 := enumPartialRaw_valid n k inJ u r0 hr0
    rcases hv0 with ⟨hlb0, hls0, hlr0, hbk0, hlt_v0, hout0, hrep0, hmin0, hmono0⟩
    by_cases hu : u < n
    · by_cases hJu : inJ ⟨u, hu⟩ = true
      · let iu : Fin n := ⟨u, hu⟩
        have hanf_u : isAnf (x iu) = true := (hJ iu).mp hJu
        -- Extract `(ou, su)` of `x iu`.
        have hxu_atom : ∃ ou su, x iu = .atom ou su := by
          cases hx : x iu <;> simp_all [isAnf]
        rcases hxu_atom with ⟨ou, su, hxu⟩
        -- Check whether `ou` appeared at some block `c < r0.b` in `[0..u-1]`.
        let blockMatch : Nat → Bool := fun c =>
          if hc : c < r0.b then
            let rc : Fin n := ⟨listGetNat r0.repCoord c, (hrep0 c hc).1⟩
            match x rc with
            | .atom oc _ => finBeq oc ou
            | _ => false
          else false
        -- Search `List.range r0.b` for `blockMatch`.
        let found := (List.range r0.b).find? blockMatch
        cases hfound : found with
        | some c =>
          have hcmem := List.find?_some hfound
          have hc : c < r0.b := List.mem_range.mp ((List.mem_of_find?_eq_some hfound))
          have hbm : blockMatch c = true := hcmem
          simp only [blockMatch, hc, dite_true] at hbm
          let rc : Fin n := ⟨listGetNat r0.repCoord c, (hrep0 c hc).1⟩
          have hrc_anf : isAnf (x rc) = true := (hJ rc).mp (hrep0 c hc).2.1
          have hrc_atom : ∃ oc sc, x rc = .atom oc sc := by
            cases hx : x rc <;> simp_all [isAnf]
          rcases hrc_atom with ⟨oc, sc, hrc⟩
          rw [hrc] at hbm
          have hoco : oc = ou := (finBeq_true_iff oc ou).mp hbm
          subst hoco
          let s := xor su sc
          let r1 : RawPart :=
            { b := r0.b, blk := listSetNat r0.blk u c, sgn := listSetBool r0.sgn u s, repCoord := r0.repCoord }
          have hr1_mem : r1 ∈ enumPartialRaw n k inJ (u + 1) := by
            simp only [enumPartialRaw, stepRaw, hu, dite_true, hJu, ite_true, List.mem_flatMap,
              List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
            refine ⟨r0, hr0, Or.inl ⟨c, hc, s, ?_, rfl⟩⟩
            cases s <;> simp
          refine ⟨r1, hr1_mem, ?_, ?_⟩
          · intro i hi hiu
            by_cases hiu_eq : i.val = u
            · simp [r1, hiu_eq, listGetNat_set_eq r0.blk u c (hlb0 ▸ hu), hc]
            · simp [r1, listGetNat_set_ne r0.blk u i.val c (Ne.symm hiu_eq)]
              exact hlt0 i hi (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq)
          · intro i j hi hj hiu hju oi oj si sj hxi hxj
            -- Reduce cases `i.val = u` vs `< u`, `j.val = u` vs `< u`.
            have one_side : ∀ a : Fin n, inJ a = true → a.val < u → ∀ oa sa, x a = .atom oa sa →
                (listGetNat r1.blk a.val = c ↔ oa = oc) ∧
                (listGetNat r1.blk a.val = c → xor (listGetBool r1.sgn a.val) s = xor sa su) := by
              intro a ha hau oa sa hxa
              have hra_rel := hrel0 a rc ha (hrep0 c hc).2.1 hau (hrep0 c hc).2.2.1 oa oc sa sc hxa hrc
              have hrc_blk : listGetNat r0.blk rc.val = c := (hrep0 c hc).2.2.2.1
              have hrc_sgn : listGetBool r0.sgn rc.val = false := (hrep0 c hc).2.2.2.2
              have ha_blk : listGetNat r1.blk a.val = listGetNat r0.blk a.val :=
                listGetNat_set_ne r0.blk u a.val c (Ne.symm (Nat.ne_of_lt hau))
              have ha_sgn : listGetBool r1.sgn a.val = listGetBool r0.sgn a.val :=
                listGetBool_set_ne r0.sgn u a.val s (Ne.symm (Nat.ne_of_lt hau))
              rw [ha_blk, ha_sgn, ← hrc_blk]
              constructor
              · exact hra_rel.1
              · intro hblk
                have hx1 := hra_rel.2 hblk
                rw [hrc_sgn] at hx1
                exact bool_xor_step_match _ _ _ _ hx1
            by_cases hiu_eq : i.val = u <;> by_cases hju_eq : j.val = u
            · have hi_iu : i = iu := Fin.ext hiu_eq
              have hj_iu : j = iu := Fin.ext hju_eq
              subst hi_iu; subst hj_iu
              rw [hxu] at hxi hxj
              cases hxi; cases hxj
              constructor
              · constructor <;> intro _ <;> rfl
              · intro _
                exact bool_xor_self_eq _ _
            · have hi_iu : i = iu := Fin.ext hiu_eq
              subst hi_iu
              rw [hxu] at hxi
              cases hxi
              have hjlt : j.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hju) hju_eq
              have hos := one_side j hj hjlt oj sj hxj
              have hblk_u : listGetNat r1.blk iu.val = c :=
                listGetNat_set_eq r0.blk u c (hlb0 ▸ hu)
              have hsgn_u : listGetBool r1.sgn iu.val = s :=
                listGetBool_set_eq r0.sgn u s (hls0 ▸ hu)
              rw [hblk_u, hsgn_u]
              constructor
              · constructor
                · intro heq; exact (hos.1.mp heq.symm).symm
                · intro heq; exact (hos.1.mpr heq.symm).symm
              · intro heq
                exact bool_xor_step_symm _ _ _ _ (hos.2 heq.symm)
            · have hj_iu : j = iu := Fin.ext hju_eq
              subst hj_iu
              rw [hxu] at hxj
              cases hxj
              have hilt : i.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq
              have hos := one_side i hi hilt oi si hxi
              have hblk_u : listGetNat r1.blk iu.val = c :=
                listGetNat_set_eq r0.blk u c (hlb0 ▸ hu)
              have hsgn_u : listGetBool r1.sgn iu.val = s :=
                listGetBool_set_eq r0.sgn u s (hls0 ▸ hu)
              rw [hblk_u, hsgn_u]
              exact hos
            · have hilt : i.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq
              have hjlt : j.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hju) hju_eq
              rw [listGetNat_set_ne r0.blk u i.val c (Ne.symm hiu_eq),
                  listGetNat_set_ne r0.blk u j.val c (Ne.symm hju_eq),
                  listGetBool_set_ne r0.sgn u i.val s (Ne.symm hiu_eq),
                  listGetBool_set_ne r0.sgn u j.val s (Ne.symm hju_eq)]
              exact hrel0 i j hi hj hilt hjlt oi oj si sj hxi hxj
        | none =>
          -- `ou` is distinct from all orbits of `repCoord c` for `c < r0.b`, so `r0.b + 1 ≤ k`, i.e. `r0.b < k`.
          let repOrb : Nat → Fin k := fun c =>
            if hc : c < r0.b then
              let rc : Fin n := ⟨listGetNat r0.repCoord c, (hrep0 c hc).1⟩
              match x rc with
              | .atom oc _ => oc
              | _ => ou
            else ou
          have hne_rep : ∀ c, c < r0.b → repOrb c ≠ ou := by
            intro c hc heq
            have hnone := List.find?_eq_none.mp hfound c (List.mem_range.mpr hc)
            let rc : Fin n := ⟨listGetNat r0.repCoord c, (hrep0 c hc).1⟩
            have hrc_anf : isAnf (x rc) = true := (hJ rc).mp (hrep0 c hc).2.1
            cases hrc : x rc with
            | bot | top | e => simp [hrc, isAnf] at hrc_anf
            | atom oc sc =>
              have heq' : oc = ou := by
                have h1 : repOrb c = oc := by simp [repOrb, hc, rc, hrc]
                exact h1.symm.trans heq
              have hbm_false : blockMatch c = false := by
                cases h : blockMatch c
                · rfl
                · exfalso; rw [h] at hnone; exact hnone rfl
              have hbm_true : blockMatch c = true := by
                simp [blockMatch, hc, rc, hrc, heq', (finBeq_true_iff ou ou).mpr rfl]
              rw [hbm_true] at hbm_false
              exact Bool.noConfusion hbm_false
          have hrep_inj : ∀ c1 c2, c1 < r0.b → c2 < r0.b → repOrb c1 = repOrb c2 → c1 = c2 := by
            intro c1 c2 hc1 hc2 heq
            let r1c : Fin n := ⟨listGetNat r0.repCoord c1, (hrep0 c1 hc1).1⟩
            let r2c : Fin n := ⟨listGetNat r0.repCoord c2, (hrep0 c2 hc2).1⟩
            have hr1_anf : isAnf (x r1c) = true := (hJ r1c).mp (hrep0 c1 hc1).2.1
            have hr2_anf : isAnf (x r2c) = true := (hJ r2c).mp (hrep0 c2 hc2).2.1
            cases hx1 : x r1c with
            | bot | top | e => simp [hx1, isAnf] at hr1_anf
            | atom o1 s1 =>
              cases hx2 : x r2c with
              | bot | top | e => simp [hx2, isAnf] at hr2_anf
              | atom o2 s2 =>
                have ho12 : o1 = o2 := by
                  have h1 : repOrb c1 = o1 := by simp [repOrb, hc1, r1c, hx1]
                  have h2 : repOrb c2 = o2 := by simp [repOrb, hc2, r2c, hx2]
                  exact h1.symm.trans (heq.trans h2)
                have h12 := hrel0 r1c r2c (hrep0 c1 hc1).2.1 (hrep0 c2 hc2).2.1
                  (hrep0 c1 hc1).2.2.1 (hrep0 c2 hc2).2.2.1 o1 o2 s1 s2 hx1 hx2
                have hbeq := h12.1.mpr ho12
                rw [(hrep0 c1 hc1).2.2.2.1, (hrep0 c2 hc2).2.2.2.1] at hbeq
                exact hbeq
          let orbList : List (Fin k) := ou :: (List.range r0.b).map repOrb
          have hnod : orbList.Nodup := by
            rw [List.nodup_cons]
            constructor
            · intro hmem
              simp only [List.mem_map, List.mem_range] at hmem
              rcases hmem with ⟨c, hc, heq⟩
              exact hne_rep c hc heq
            · -- prove `((List.range r0.b).map repOrb).Nodup`
              have hnod_range : ∀ m, m ≤ r0.b → ((List.range m).map repOrb).Nodup := by
                intro m hm
                induction m with
                | zero => simp
                | succ m ih_m =>
                  rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
                  refine ⟨ih_m (Nat.le_of_lt hm), by simp, ?_⟩
                  intro a ha b hb heq
                  simp only [List.mem_singleton] at hb
                  subst hb
                  simp only [List.mem_map, List.mem_range] at ha
                  rcases ha with ⟨c, hcm, hce⟩
                  have heqm := hrep_inj c m (Nat.lt_trans hcm hm) hm (hce.trans heq)
                  exact Nat.ne_of_lt hcm heqm
              exact hnod_range r0.b (Nat.le_refl _)
          have hlen_le : orbList.length ≤ k := nodup_fin_card_le orbList hnod
          have hbk_lt : r0.b < k := by
            have h1 : r0.b + 1 ≤ k := by
              simpa [orbList, List.length_cons, List.length_map, List.length_range] using hlen_le
            exact h1
          let r1 : RawPart :=
            { b := r0.b + 1, blk := listSetNat r0.blk u r0.b, sgn := listSetBool r0.sgn u false,
              repCoord := r0.repCoord ++ [u] }
          have hr1_mem : r1 ∈ enumPartialRaw n k inJ (u + 1) := by
            simp only [enumPartialRaw, stepRaw, hu, dite_true, hJu, ite_true, List.mem_flatMap,
              List.mem_append]
            exact ⟨r0, hr0, Or.inr (by simp [hbk_lt, r1])⟩
          refine ⟨r1, hr1_mem, ?_, ?_⟩
          · intro i hi hiu
            by_cases hiu_eq : i.val = u
            · simp [r1, hiu_eq, listGetNat_set_eq r0.blk u r0.b (hlb0 ▸ hu)]
            · simp [r1, listGetNat_set_ne r0.blk u i.val r0.b (Ne.symm hiu_eq)]
              exact Nat.lt_succ_of_lt (hlt0 i hi (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq))
          · intro i j hi hj hiu hju oi oj si sj hxi hxj
            have ne_ou_of_lt : ∀ a : Fin n, inJ a = true → a.val < u → ∀ oa sa, x a = .atom oa sa →
                oa ≠ ou := by
              intro a ha hau oa sa hxa heq
              have hca : listGetNat r0.blk a.val < r0.b := hlt0 a ha hau
              let rc : Fin n := ⟨listGetNat r0.repCoord (listGetNat r0.blk a.val), (hrep0 _ hca).1⟩
              have hrc_anf : isAnf (x rc) = true := (hJ rc).mp (hrep0 _ hca).2.1
              cases hxrc : x rc with
              | bot | top | e => simp [hxrc, isAnf] at hrc_anf
              | atom oc sc =>
                have hrel_a := hrel0 a rc ha (hrep0 _ hca).2.1 hau (hrep0 _ hca).2.2.1 oa oc sa sc hxa hxrc
                have hblk_rc : listGetNat r0.blk a.val = listGetNat r0.blk rc.val :=
                  ((hrep0 _ hca).2.2.2.1).symm
                have hoc : oa = oc := hrel_a.1.mp hblk_rc
                have hrep_eq : repOrb (listGetNat r0.blk a.val) = oc := by
                  simp [repOrb, hca, rc, hxrc]
                exact hne_rep _ hca (hrep_eq.trans (hoc.symm.trans heq))
            by_cases hiu_eq : i.val = u <;> by_cases hju_eq : j.val = u
            · have hi_iu : i = iu := Fin.ext hiu_eq
              have hj_iu : j = iu := Fin.ext hju_eq
              subst hi_iu; subst hj_iu
              rw [hxu] at hxi hxj; cases hxi; cases hxj
              refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => bool_xor_self_eq _ _⟩
            · have hi_iu : i = iu := Fin.ext hiu_eq
              subst hi_iu
              rw [hxu] at hxi; cases hxi
              have hjlt : j.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hju) hju_eq
              have hne_o : oj ≠ ou := ne_ou_of_lt j hj hjlt oj sj hxj
              have hblk_u : listGetNat r1.blk iu.val = r0.b := listGetNat_set_eq r0.blk u r0.b (hlb0 ▸ hu)
              have hblk_j : listGetNat r1.blk j.val = listGetNat r0.blk j.val :=
                listGetNat_set_ne r0.blk u j.val r0.b (Ne.symm hju_eq)
              have hlt_j : listGetNat r0.blk j.val < r0.b := hlt0 j hj hjlt
              rw [hblk_u, hblk_j]
              refine ⟨⟨fun h => absurd h.symm (Nat.ne_of_lt hlt_j), fun h => absurd h.symm hne_o⟩,
                fun h => absurd h.symm (Nat.ne_of_lt hlt_j)⟩
            · have hj_iu : j = iu := Fin.ext hju_eq
              subst hj_iu
              rw [hxu] at hxj; cases hxj
              have hilt : i.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq
              have hne_o : oi ≠ ou := ne_ou_of_lt i hi hilt oi si hxi
              have hblk_u : listGetNat r1.blk iu.val = r0.b := listGetNat_set_eq r0.blk u r0.b (hlb0 ▸ hu)
              have hblk_i : listGetNat r1.blk i.val = listGetNat r0.blk i.val :=
                listGetNat_set_ne r0.blk u i.val r0.b (Ne.symm hiu_eq)
              have hlt_i : listGetNat r0.blk i.val < r0.b := hlt0 i hi hilt
              rw [hblk_u, hblk_i]
              refine ⟨⟨fun h => absurd h (Nat.ne_of_lt hlt_i), fun h => absurd h hne_o⟩,
                fun h => absurd h (Nat.ne_of_lt hlt_i)⟩
            · have hilt : i.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq
              have hjlt : j.val < u := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hju) hju_eq
              rw [listGetNat_set_ne r0.blk u i.val r0.b (Ne.symm hiu_eq),
                  listGetNat_set_ne r0.blk u j.val r0.b (Ne.symm hju_eq),
                  listGetBool_set_ne r0.sgn u i.val false (Ne.symm hiu_eq),
                  listGetBool_set_ne r0.sgn u j.val false (Ne.symm hju_eq)]
              exact hrel0 i j hi hj hilt hjlt oi oj si sj hxi hxj
      · refine ⟨r0, by simp [enumPartialRaw, stepRaw, hu, hJu, hr0], ?_, ?_⟩
        · intro i hi hiu
          by_cases hiu_eq : i.val = u
          · have : ⟨u, hu⟩ = i := Fin.ext hiu_eq.symm
            rw [← this] at hi; rw [hi] at hJu; contradiction
          · exact hlt0 i hi (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) hiu_eq)
        · intro i j hi hj hiu hju
          have hi_lt : i.val < u := by
            by_cases heq : i.val = u
            · have : ⟨u, hu⟩ = i := Fin.ext heq.symm
              rw [← this] at hi; rw [hi] at hJu; contradiction
            · exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hiu) heq
          have hj_lt : j.val < u := by
            by_cases heq : j.val = u
            · have : ⟨u, hu⟩ = j := Fin.ext heq.symm
              rw [← this] at hj; rw [hj] at hJu; contradiction
            · exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hju) heq
          exact hrel0 i j hi hj hi_lt hj_lt
    · refine ⟨r0, by simp [enumPartialRaw, stepRaw, hu, hr0], ?_, ?_⟩
      · intro i hi _; exact hlt0 i hi (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hu))
      · intro i j hi hj _ _; exact hrel0 i j hi hj
          (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hu))
          (Nat.lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hu))

theorem validPartial_b_pos_of_exists {n k : Nat} {inJ : Fin n → Bool} {r : RawPart}
    (hv : ValidPartial n k inJ n r) (hne : ∃ i, inJ i = true) : 0 < r.b :=
  let ⟨i0, hi0⟩ := hne
  validPartial_b_pos_of_mem hv i0 hi0 i0.isLt

def enumCanonParts (n k : Nat) (inJ : Fin n → Bool) (hne : ∃ i, inJ i = true) :
    List (CanonPart n k inJ) :=
  (enumPartialRaw n k inJ n).pmap
    (fun r hr =>
      let hv := enumPartialRaw_valid n k inJ n r hr
      let hpos := validPartial_b_pos_of_exists hv hne
      ⟨r, hpos, hv⟩)
    (fun _ h => h)

theorem exists_inPart_mem_enumCanonParts {n k : Nat} (inJ : Fin n → Bool) (hne : ∃ i, inJ i = true)
    (x : Fin n → M k) (hxR : Term.isRVec x) (hJ : ∀ i, inJ i = true ↔ isAnf (x i) = true) :
    ∃ p ∈ enumCanonParts n k inJ hne, InPart p x := by
  obtain ⟨r, hr, _, hrel⟩ := exists_inPartialRaw_mem_enumPartialRaw inJ x hxR hJ n
  have hv := enumPartialRaw_valid n k inJ n r hr
  have hpos := validPartial_b_pos_of_exists hv hne
  refine ⟨⟨r, hpos, hv⟩, List.mem_pmap.mpr ⟨r, hr, rfl⟩, ?_⟩
  refine ⟨hxR, hJ, ?_⟩
  intro i j hi hj
  exact hrel i j hi hj i.isLt j.isLt

/-! ### Enumerating Proper `e`-Blocks and All `EvenDesc` / `GapDesc` -/

def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allMasks n).map (false :: ·) ++ (allMasks n).map (true :: ·)

def maskToFun (n : Nat) (l : List Bool) : Fin n → Bool :=
  fun i => listGetBool l i.val

theorem allMasks_length (n : Nat) : ∀ l ∈ allMasks n, l.length = n := by
  induction n with
  | zero =>
    intro l hl
    simp only [allMasks, List.mem_singleton] at hl
    subst hl; rfl
  | succ n ih =>
    intro l hl
    simp only [allMasks, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩ <;> simp [ih l' hl']

def allProperMaskLists (n : Nat) : List (List Bool) :=
  (allMasks n).filter fun l =>
    (List.finRange n).any (fun i => listGetBool l i.val) &&
    (List.finRange n).any (fun i => !listGetBool l i.val)

theorem allProperMaskLists_spec {n : Nat} {l : List Bool}
    (hl : l ∈ allProperMaskLists n) :
    l.length = n ∧ (∃ i : Fin n, listGetBool l i.val = true) ∧ (∃ j : Fin n, listGetBool l j.val = false) := by
  simp only [allProperMaskLists, List.mem_filter, Bool.and_eq_true, List.any_eq_true] at hl
  refine ⟨allMasks_length n l hl.1, ?_, ?_⟩
  · rcases hl.2.1 with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  · rcases hl.2.2 with ⟨j, _, hj⟩
    exact ⟨j, by cases h : listGetBool l j.val <;> simp_all⟩

def allEvenDescs (n k : Nat) (hn : 0 < n) : List (EvenDesc n k) :=
  enumCanonParts n k (fun _ => true) ⟨⟨0, hn⟩, rfl⟩

/-- Constructive `mask_len`/`hasB`/`hasJ` enumeration avoiding `Classical.choose`. -/
def properSubsetsWithProofs (n : Nat) :
    List { l : List Bool // l.length = n ∧ (∃ i : Fin n, listGetBool l i.val = true) ∧
      (∃ j : Fin n, listGetBool l j.val = false) } :=
  (allProperMaskLists n).pmap
    (fun l h => ⟨l, allProperMaskLists_spec h⟩)
    (fun _ h => h)

def allGapDescs (n k : Nat) : List (GapDesc n k) :=
  (properSubsetsWithProofs n).flatMap fun ⟨mask, hlen, hb, hj⟩ =>
    (enumCanonParts n k (fun i => !(listGetBool mask i.val))
      (let ⟨j, hjj⟩ := hj; ⟨j, by simp [hjj]⟩)).map
      fun part => ⟨mask, hlen, hb, hj, part⟩

theorem allMasks_complete (n : Nat) (f : Fin n → Bool) :
    ∃ l ∈ allMasks n, ∀ i : Fin n, listGetBool l i.val = f i := by
  induction n with
  | zero => exact ⟨[], List.mem_singleton.mpr rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨l, hl, hfl⟩ := ih (fun i => f i.succ)
    cases hf0 : f 0 with
    | false =>
      refine ⟨false :: l, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨l, hl, rfl⟩)), fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact hf0.symm
      | succ j => simpa [listGetBool] using hfl j
    | true =>
      refine ⟨true :: l, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨l, hl, rfl⟩)), fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact hf0.symm
      | succ j => simpa [listGetBool] using hfl j

theorem allProperMaskLists_complete (n : Nat) (f : Fin n → Bool)
    (hb : ∃ i, f i = true) (hj : ∃ j, f j = false) :
    ∃ l ∈ allProperMaskLists n, l.length = n ∧ ∀ i : Fin n, listGetBool l i.val = f i := by
  obtain ⟨l, hl, hfl⟩ := allMasks_complete n f
  refine ⟨l, ?_, allMasks_length n l hl, hfl⟩
  simp only [allProperMaskLists, List.mem_filter, Bool.and_eq_true, List.any_eq_true]
  refine ⟨hl, ?_, ?_⟩
  · rcases hb with ⟨i, hi⟩
    exact ⟨i, List.mem_finRange i, by rw [hfl i, hi]⟩
  · rcases hj with ⟨j, hjv⟩
    exact ⟨j, List.mem_finRange j, by rw [hfl j, hjv]; rfl⟩

theorem list_bool_ext_fin {n : Nat} {l1 l2 : List Bool} (h1 : l1.length = n) (h2 : l2.length = n)
    (heq : ∀ i : Fin n, listGetBool l1 i.val = listGetBool l2 i.val) : l1 = l2 := by
  induction n generalizing l1 l2 with
  | zero =>
    cases l1 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons _ _ => exact Nat.noConfusion h2
    | cons _ _ => exact Nat.noConfusion h1
  | succ n ih =>
    cases l1 with
    | nil => exact Nat.noConfusion h1
    | cons a as =>
      cases l2 with
      | nil => exact Nat.noConfusion h2
      | cons b bs =>
        have ha : a = b := heq ⟨0, Nat.zero_lt_succ n⟩
        have htl : as = bs := ih (Nat.succ.inj h1) (Nat.succ.inj h2)
          (fun i => heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        subst ha; subst htl; rfl

theorem exists_even_mem {n k : Nat} (hn : 0 < n) (x : Fin n → M k)
    (hxR : Term.isRVec x) (hanf : ∀ i, isAnf (x i) = true) :
    ∃ σ ∈ allEvenDescs n k hn, InEven σ x :=
  exists_inPart_mem_enumCanonParts (fun _ => true) ⟨⟨0, hn⟩, rfl⟩ x hxR (fun i => by simp [hanf i])

theorem exists_gap_mem {n k : Nat} (x : Fin n → M k) (hxR : Term.isRVec x)
    (hb : ∃ i, x i = .e) (hj : ∃ j, isAnf (x j) = true) :
    ∃ g ∈ allGapDescs n k, InGap g x := by
  let inB : Fin n → Bool := fun i => !isAnf (x i)
  have hb' : ∃ i, inB i = true := by
    rcases hb with ⟨i, hi⟩
    exact ⟨i, by simp [inB, hi, isAnf]⟩
  have hj' : ∃ j, inB j = false := by
    rcases hj with ⟨j, hjj⟩
    exact ⟨j, by simp [inB, hjj]⟩
  obtain ⟨mask, hmask_mem, hlen, heq⟩ := allProperMaskLists_complete n inB hb' hj'
  have hspec := allProperMaskLists_spec hmask_mem
  have hJ : ∀ i, !(listGetBool mask i.val) = true ↔ isAnf (x i) = true := by
    intro i
    rw [heq i]
    simp [inB]
  obtain ⟨part, hpart_mem, hpart⟩ :=
    exists_inPart_mem_enumCanonParts (fun i => !(listGetBool mask i.val))
      (let ⟨j, hjj⟩ := hspec.2.2; ⟨j, by simp [hjj]⟩) x hxR hJ
  refine ⟨⟨mask, hspec.1, hspec.2.1, hspec.2.2, part⟩, ?_, hpart⟩
  simp only [allGapDescs, List.mem_flatMap, List.mem_map, properSubsetsWithProofs, List.mem_pmap]
  exact ⟨⟨mask, hspec⟩, ⟨mask, hmask_mem, rfl⟩, part, hpart_mem, rfl⟩
/-! ### Profile and the 4-Constraint `Spec` vs 3-Constraint `U3Spec` -/

def Covers {n : Nat} (B C : Fin n → Bool) : Prop :=
  ∀ i : Fin n, B i = true ∨ C i = true

def countTrue {n : Nat} (B : Fin n → Bool) : Nat :=
  (List.finRange n).countP B

def IsABand {n : Nat} (B : Fin n → Bool) : Prop :=
  countTrue B + 1 = n

structure Profile (n k : Nat) where
  even : (σ : EvenDesc n k) → Fin σ.b × Bool
  gap  : (g : GapDesc n k) → Option (Fin g.part.b × Bool)

def ProfileEq {n k : Nat} (p1 p2 : Profile n k) : Prop :=
  (∀ σ, p1.even σ = p2.even σ) ∧ (∀ g, p1.gap g = p2.gap g)

def evalEvenDatum {k n : Nat} (x : Fin n → M k) (σ : EvenDesc n k) (d : Fin σ.b × Bool) : M k :=
  let r := σ.repCoord d.1
  if d.2 then M.P (x r) else x r

def evalGapDatum {k n : Nat} (x : Fin n → M k) (g : GapDesc n k)
    (d : Option (Fin g.part.b × Bool)) : M k :=
  match d with
  | none => .e
  | some (c, s) =>
    let r := g.repCoord c
    if s then M.P (x r) else x r

/-- Realizability of a profile `p` by a constant-free term `t : Term n`. -/
def RealizesR {k n : Nat} (t : Term n) (p : Profile n k) : Prop :=
  (∀ x : Fin n → M k, Term.isRVec x → isR (t.eval x) = true) ∧
  (∀ x : Fin n → M k, Term.isAllE x → t.eval x = .e) ∧
  (∀ σ x, InEven σ x → t.eval x = evalEvenDatum x σ (p.even σ)) ∧
  (∀ g x, InGap g x → t.eval x = evalGapDatum x g (p.gap g))

/-- Constraint 1 (Origin-confined locality): satisfied by construction of `EvenDatum`/`GapDatum`,
expressed explicitly as a domain-local condition on `p`. -/
def SpecC1_Locality {n k : Nat} (p : Profile n k) : Prop :=
  (∀ σ : EvenDesc n k, (p.even σ).1.val < σ.b) ∧
  (∀ g : GapDesc n k, match p.gap g with | none => True | some (c, _) => c.val < g.part.b)

/-- Constraint 2 (`Γ`-equivariance): for every `γ : Iso k`, `evalDatum` commutes with `γ.apply`. -/
def SpecC2_Equivariance {n k : Nat} (p : Profile n k) : Prop :=
  ∀ (γ : Iso k),
    (∀ σ x, InEven σ x → evalEvenDatum (fun i => γ.apply (x i)) σ (p.even σ) =
      γ.apply (evalEvenDatum x σ (p.even σ))) ∧
    (∀ g x, InGap g x → evalGapDatum (fun i => γ.apply (x i)) g (p.gap g) =
      γ.apply (evalGapDatum x g (p.gap g)))

/-- Constraint 3 (Diffuse owner-forcing): A-band `(n-1)`-block gaps force covering neighbors to `e`. -/
def SpecC3_OwnerForcing {n k : Nat} (p : Profile n k) : Prop :=
  ∀ g h : GapDesc n k, (IsABand g.inB ∨ IsABand h.inB) → Covers g.inB h.inB →
    p.gap g = none ∨ p.gap h = none

/-- Constraint 4 (General covering one-hot, including diffuse–diffuse pairs): -/
def SpecC4_CoveringOneHot {n k : Nat} (p : Profile n k) : Prop :=
  ∀ g h : GapDesc n k, Covers g.inB h.inB → p.gap g = none ∨ p.gap h = none

/-- Legacy 3-constraint candidate `U_3` (missing Constraint 4 — insufficient for `n ≥ 4`, see `Mut-G2`). -/
def U3Spec {n k : Nat} (p : Profile n k) : Prop :=
  SpecC1_Locality p ∧ SpecC2_Equivariance p ∧ SpecC3_OwnerForcing p

/-- Exact 4-constraint admissibility specification `Spec`. -/
def Spec {n k : Nat} (p : Profile n k) : Prop :=
  U3Spec p ∧ SpecC4_CoveringOneHot p

theorem specC1_always {n k : Nat} (p : Profile n k) : SpecC1_Locality p :=
  ⟨fun σ => (p.even σ).1.isLt, fun g => by cases p.gap g <;> simp⟩

theorem specC2_always {n k : Nat} (p : Profile n k) : SpecC2_Equivariance p := by
  intro γ
  constructor
  · intro σ x _
    simp only [evalEvenDatum]
    cases (p.even σ).2 <;> simp [Iso.apply_P]
  · intro g x _
    simp only [evalGapDatum]
    cases p.gap g with
    | none => rfl
    | some cs => rcases cs with ⟨_, s⟩; cases s <;> simp [Iso.apply_P]

/-! ### Extraction & Necessity of All 4 `Spec` Constraints -/

def extractEvenDatum {k n : Nat} (t : Term n) (σ : EvenDesc n k) : Fin σ.b × Bool :=
  match t.eval σ.repTuple with
  | .atom o s => if h : o.val < σ.b then (⟨o.val, h⟩, s) else (⟨0, σ.hb_pos⟩, false)
  | _ => (⟨0, σ.hb_pos⟩, false)

def extractGapDatum {k n : Nat} (t : Term n) (g : GapDesc n k) : Option (Fin g.part.b × Bool) :=
  match t.eval g.repTuple with
  | .e => none
  | .atom o s => if h : o.val < g.part.b then some (⟨o.val, h⟩, s) else none
  | _ => none

def extractProfile {k n : Nat} (t : Term n) : Profile n k where
  even := extractEvenDatum t
  gap  := extractGapDatum t

theorem extractProfile_realizesR {k n : Nat} (t : Term n)
    (ht : ∀ x : Fin n → M k, Term.isRVec x → isR (t.eval x) = true) :
    RealizesR (k := k) t (extractProfile (k := k) t) := by
  refine ⟨ht, fun x hx => Term.eval_allE t hx, ?_, ?_⟩
  · intro σ x hx
    obtain ⟨γ, hγ⟩ := inPart_iso_of_rep σ hx
    have hrepR : isR (t.eval σ.repTuple) = true := ht σ.repTuple σ.repTuple_isR
    have horig := Term.eval_isR_origin t hrepR
    have heval_atom : ∃ o s, t.eval σ.repTuple = .atom o s ∧ o.val < σ.b := by
      rcases horig with ⟨i, hi | hi⟩
      · have hri : σ.repTuple i = .atom ⟨σ.blk i, Nat.lt_of_lt_of_le (σ.blkFin i).isLt σ.hb_k⟩ (σ.sgn i) := by
          simp [CanonPart.repTuple]
        rw [hi, hri]
        exact ⟨_, _, rfl, (σ.blkFin i).isLt⟩
      · have hri : σ.repTuple i = .atom ⟨σ.blk i, Nat.lt_of_lt_of_le (σ.blkFin i).isLt σ.hb_k⟩ (σ.sgn i) := by
          simp [CanonPart.repTuple]
        rw [hi, hri, M.P]
        exact ⟨_, _, rfl, (σ.blkFin i).isLt⟩
    rcases heval_atom with ⟨o, s, hev, ho⟩
    have hdat : extractEvenDatum t σ = (⟨o.val, ho⟩, s) := by
      simp [extractEvenDatum, hev, ho]
    have hrep_c : σ.repTuple (σ.repCoord ⟨o.val, ho⟩) =
        .atom ⟨o.val, Nat.lt_of_lt_of_le ho σ.hb_k⟩ false := by
      simp [CanonPart.repTuple, σ.rep_blk, σ.rep_sgn]
    have hte_rep : t.eval σ.repTuple =
        if s then M.P (σ.repTuple (σ.repCoord ⟨o.val, ho⟩)) else σ.repTuple (σ.repCoord ⟨o.val, ho⟩) := by
      rw [hev, hrep_c]
      cases s <;> simp [M.P]
    rw [← Term.eval_congr t hγ, Iso.term_equivariant, hte_rep]
    simp only [extractProfile, hdat, evalEvenDatum]
    cases s <;> simp [Iso.apply_P, hγ]
  · intro g x hx
    obtain ⟨γ, hγ⟩ := inPart_iso_of_rep g.part hx
    have hrepR : isR (t.eval g.repTuple) = true := ht g.repTuple g.repTuple_isR
    have horig := Term.eval_isR_origin t hrepR
    rcases (M.isR_iff (t.eval g.repTuple)).mp hrepR with hev_e | hev_anf
    · have hdat : extractGapDatum t g = none := by simp [extractGapDatum, hev_e]
      rw [← Term.eval_congr t hγ]
      simp only [GapDesc.repTuple] at hev_e ⊢
      rw [Iso.term_equivariant, hev_e]
      simp [extractProfile, hdat, evalGapDatum, Iso.apply]
    · have heval_atom : ∃ o s, t.eval g.repTuple = .atom o s ∧ o.val < g.part.b := by
        rcases horig with ⟨i, hi | hi⟩
        · have hbi : (!g.inB i) = true := by
            cases hbi_c : !g.inB i
            · have hri : g.repTuple i = .e := by
                have he := (g.repTuple_e_iff i).mpr (by
                  simp only [GapDesc.inB] at hbi_c ⊢
                  cases h : listGetBool g.mask i.val <;> simp_all)
                exact he
              rw [hi, hri] at hev_anf
              exact absurd hev_anf (by simp [isAnf])
            · rfl
          have hbi' : (!(listGetBool g.mask i.val)) = true := hbi
          have hri : g.repTuple i = .atom ⟨g.part.blk i, Nat.lt_of_lt_of_le (g.part.blkFin i).isLt g.part.hb_k⟩ (g.part.sgn i) := by
            simp [GapDesc.repTuple, CanonPart.repTuple, hbi']
          rw [hi, hri]
          exact ⟨_, _, rfl, (g.part.blkFin i).isLt⟩
        · have hbi : (!g.inB i) = true := by
            cases hbi_c : !g.inB i
            · have hri : g.repTuple i = .e := by
                have he := (g.repTuple_e_iff i).mpr (by
                  simp only [GapDesc.inB] at hbi_c ⊢
                  cases h : listGetBool g.mask i.val <;> simp_all)
                exact he
              rw [hi, hri] at hev_anf
              exact absurd hev_anf (by simp [M.P, isAnf])
            · rfl
          have hbi' : (!(listGetBool g.mask i.val)) = true := hbi
          have hri : g.repTuple i = .atom ⟨g.part.blk i, Nat.lt_of_lt_of_le (g.part.blkFin i).isLt g.part.hb_k⟩ (g.part.sgn i) := by
            simp [GapDesc.repTuple, CanonPart.repTuple, hbi']
          rw [hi, hri, M.P]
          exact ⟨_, _, rfl, (g.part.blkFin i).isLt⟩
      rcases heval_atom with ⟨o, s, hev, ho⟩
      have hdat : extractGapDatum t g = some (⟨o.val, ho⟩, s) := by
        simp [extractGapDatum, hev, ho]
      have hrep_c : g.repTuple (g.repCoord ⟨o.val, ho⟩) =
          .atom ⟨o.val, Nat.lt_of_lt_of_le ho g.part.hb_k⟩ false := by
        simp [GapDesc.repTuple, GapDesc.repCoord, CanonPart.repTuple, g.part.rep_inJ,
          g.part.rep_blk, g.part.rep_sgn]
      have hte_rep : t.eval g.repTuple =
          if s then M.P (g.repTuple (g.repCoord ⟨o.val, ho⟩)) else g.repTuple (g.repCoord ⟨o.val, ho⟩) := by
        rw [hev, hrep_c]
        cases s <;> simp [M.P]
      rw [← Term.eval_congr t hγ]
      simp only [GapDesc.repTuple] at hte_rep ⊢
      rw [Iso.term_equivariant, hte_rep]
      simp only [extractProfile, hdat, evalGapDatum, GapDesc.repCoord]
      cases s <;> simp [Iso.apply_P, hγ]

theorem realizesR_satisfies_Spec {k n : Nat} (t : Term n) (p : Profile n k)
    (hp : RealizesR t p) : Spec p := by
  have gap_must_be_none : ∀ g : GapDesc n k, t.eval g.repTuple = .e → p.gap g = none := by
    intro g hge
    have hgp := hp.2.2.2 g g.repTuple (inPart_repTuple g.part)
    rw [hge] at hgp
    cases hdg : p.gap g with
    | none => rfl
    | some cs =>
      rcases cs with ⟨c, s⟩
      simp only [hdg, evalGapDatum] at hgp
      have hanf : isAnf (g.repTuple (g.repCoord c)) = true := by
        simp [GapDesc.repTuple, GapDesc.repCoord, CanonPart.repTuple, g.part.rep_inJ, isAnf]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte] at hgp
        rw [← hgp] at hanf
        simp [isAnf] at hanf
      · simp only [↓reduceIte] at hgp
        have hanfP : isAnf (M.P (g.repTuple (g.repCoord c))) = true := by rw [M.isAnf_P]; exact hanf
        rw [← hgp] at hanfP
        simp [isAnf] at hanfP
  refine ⟨⟨specC1_always p, specC2_always p, ?_⟩, ?_⟩
  · intro g h _ hcov
    have hcov_r : ∀ i, g.repTuple i = .e ∨ h.repTuple i = .e := by
      intro i
      rw [g.repTuple_e_iff, h.repTuple_e_iff]
      exact hcov i
    rcases covering_term_onehot t g.repTuple h.repTuple g.repTuple_isR h.repTuple_isR
      hcov_r (hp.1 _ g.repTuple_isR) (hp.1 _ h.repTuple_isR) with hge | hhe
    · exact Or.inl (gap_must_be_none g hge)
    · exact Or.inr (gap_must_be_none h hhe)
  · intro g h hcov
    have hcov_r : ∀ i, g.repTuple i = .e ∨ h.repTuple i = .e := by
      intro i
      rw [g.repTuple_e_iff, h.repTuple_e_iff]
      exact hcov i
    rcases covering_term_onehot t g.repTuple h.repTuple g.repTuple_isR h.repTuple_isR
      hcov_r (hp.1 _ g.repTuple_isR) (hp.1 _ h.repTuple_isR) with hge | hhe
    · exact Or.inl (gap_must_be_none g hge)
    · exact Or.inr (gap_must_be_none h hhe)

theorem extractProfile_Spec {k n : Nat} (t : Term n)
    (ht : ∀ x : Fin n → M k, Term.isRVec x → isR (t.eval x) = true) :
    Spec (k := k) (extractProfile (k := k) t) :=
  realizesR_satisfies_Spec t (extractProfile (k := k) t) (extractProfile_realizesR t ht)

end OddCarrier
