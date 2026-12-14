/-
Series #15 (odd-carrier-all-strata-assembly) — Stage 2.5 Part C2 (`n = 6, 7`):
- Exact `n = 6` symbolic corona decomposition (`dInact k 6 = dInact6Formula k` for all `k ≥ 1`,
  directly on the `192` independent sets of `KG(6,2)` + `10` disjoint `L_3` pairs + `15` `L_2` whiskers),
  `Z_Cover_6_all_k`, `D_6(k) ∉ ℤ` for all `k ≥ 1`, and exact 6-digit remainders `k = 1..5`.
- Exact `n = 7` 267-term corona polynomial `dInact7Formula` (summing `22,021,982` `L_4 ∪ L_5` sets
  across `8` `S_7`-orbits), constructive `natPowMod` modular homomorphism, symbolic
  `dAct k 7 ≤ dInact7Formula k`, `D_7(k) ∉ ℤ` for all `k ≥ 1`, and exact 6-digit remainders `k = 1..6`.
- Unconditional non-divisibility `¬ (lawN k n ∣ Z_Cover n k)` for `n = 4, 5, 6` and all `k ≥ 1`.
-/
import OddCarrier.Counting

set_option autoImplicit false

namespace OddCarrier

/-! ### Constructive Modular Exponentiation & Shared Polynomial-Mod Evaluators -/

/-- Structural modulo exponentiation (`natPowMod b e m = (b ^ e) % m`). -/
def natPowMod (b : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | e + 1, m => (b % m * natPowMod b e m) % m

theorem natPowMod_eq (b e m : Nat) : natPowMod b e m = (b ^ e) % m := by
  induction e with
  | zero => simp [natPowMod]
  | succ e ih =>
    simp only [natPowMod, ih]
    rw [← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm]

theorem natPowMod_mod_base (b e m : Nat) : natPowMod (b % m) e m = (b ^ e) % m := by
  rw [natPowMod_eq]
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

/-- Constructive modular evaluator for `prod1To`. -/
def prod1ToMod : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, m => 1 % m
  | t + 1, f, m => (prod1ToMod t f m * (f (t + 1) % m)) % m

def aBlockMod (k n m : Nat) : Nat :=
  prod1ToMod (min k n) (fun b => natPowMod (2 * b + 1) (stirling2 n b * 2 ^ (n - b)) m) m

theorem aBlockMod_eq (k n m : Nat) : aBlockMod k n m = (aBlock k n) % m := by
  unfold aBlockMod aBlock
  have hfg : ∀ b, natPowMod (2 * b + 1) (stirling2 n b * 2 ^ (n - b)) m =
      ((2 * b + 1) ^ (stirling2 n b * 2 ^ (n - b))) % m :=
    fun b => natPowMod_eq _ _ m
  have aux : ∀ t, prod1ToMod t (fun b => natPowMod (2 * b + 1) (stirling2 n b * 2 ^ (n - b)) m) m =
      (prod1To t fun b => (2 * b + 1) ^ (stirling2 n b * 2 ^ (n - b))) % m := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [prod1ToMod, prod1To]
      rw [ih, hfg (t + 1)]
      simp only [Nat.mul_mod, Nat.mod_mod]
  exact aux (min k n)

private theorem mul_sub_mod_ne_zero_of_mul_mod_ne (c A B M : Nat) (hBA : B ≤ A)
    (hne : (c * A) % M ≠ (c * B) % M) : (c * (A - B)) % M ≠ 0 := by
  intro hz
  have h1 : c * (A - B) + c * B = c * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hBA]
  have h2 : (c * A) % M = ((c * (A - B)) % M + (c * B) % M) % M := by
    rw [← h1, Nat.add_mod]
  rw [hz, Nat.zero_add, Nat.mod_mod] at h2
  exact hne h2

private theorem mul_sub_mod_eq (c A B M : Nat) (hBA : B ≤ A) (hM : 0 < M) :
    (c * (A - B)) % M =
      if (c * B) % M ≤ (c * A) % M then (c * A) % M - (c * B) % M
      else M + (c * A) % M - (c * B) % M := by
  have h1 : c * (A - B) + c * B = c * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hBA]
  have hadd : ((c * (A - B)) % M + (c * B) % M) % M = (c * A) % M := by
    rw [← Nat.add_mod, h1]
  have hD_lt : (c * (A - B)) % M < M := Nat.mod_lt _ hM
  have hA_lt : (c * A) % M < M := Nat.mod_lt _ hM
  have hB_lt : (c * B) % M < M := Nat.mod_lt _ hM
  cases hle : decide ((c * B) % M ≤ (c * A) % M) with
  | true =>
    have hBA_mod : (c * B) % M ≤ (c * A) % M := decide_eq_true_eq.mp hle
    rw [ite_eq_left hBA_mod]
    have hlt_sum : (c * (A - B)) % M + (c * B) % M < M := by
      cases hge : decide (M ≤ (c * (A - B)) % M + (c * B) % M) with
      | false => exact Nat.lt_of_not_le (decide_eq_false_iff_not.mp hge)
      | true =>
        have hm := decide_eq_true_eq.mp hge
        have hlt2 : (c * (A - B)) % M + (c * B) % M < 2 * M := by omega
        have hmod : ((c * (A - B)) % M + (c * B) % M) % M = (c * (A - B)) % M + (c * B) % M - M := by
          rw [Nat.mod_eq_sub_mod hm, Nat.mod_eq_of_lt (by omega)]
        rw [hadd] at hmod
        omega
    rw [Nat.mod_eq_of_lt hlt_sum] at hadd
    omega
  | false =>
    have hnle : ¬ (c * B) % M ≤ (c * A) % M := decide_eq_false_iff_not.mp hle
    rw [ite_eq_right hnle]
    have hge_sum : M ≤ (c * (A - B)) % M + (c * B) % M := by
      cases hlt : decide ((c * (A - B)) % M + (c * B) % M < M) with
      | false => exact Nat.le_of_not_lt (decide_eq_false_iff_not.mp hlt)
      | true =>
        have hs := decide_eq_true_eq.mp hlt
        rw [Nat.mod_eq_of_lt hs] at hadd
        omega
    have hmod : ((c * (A - B)) % M + (c * B) % M) % M = (c * (A - B)) % M + (c * B) % M - M := by
      rw [Nat.mod_eq_sub_mod hge_sum, Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hmod
    omega

private theorem sub_one_mod_eq (x m : Nat) (hx : 1 ≤ x) (hm : 0 < m) :
    (x % m + m - 1) % m = (x - 1) % m := by
  have h := mul_sub_mod_eq 1 x 1 m hx hm
  simp only [Nat.one_mul] at h
  rw [h]
  cases hm1 : decide (m = 1) with
  | true =>
    have heq : m = 1 := decide_eq_true_eq.mp hm1
    subst heq; simp
  | false =>
    have hm_ge : 2 ≤ m := by have := decide_eq_false_iff_not.mp hm1; omega
    have hmod1 : 1 % m = 1 := Nat.mod_eq_of_lt hm_ge
    rw [hmod1]
    have hlt_m : x % m < m := Nat.mod_lt _ hm
    cases hx0 : decide (x % m = 0) with
    | true =>
      have hz := decide_eq_true_eq.mp hx0
      rw [hz, ite_eq_right (by omega), Nat.zero_add, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    | false =>
      have hpos : 1 ≤ x % m := by have := decide_eq_false_iff_not.mp hx0; omega
      rw [ite_eq_left hpos]
      have heq : x % m + m - 1 = (x % m - 1) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Shared 4-variable corona monomial evaluator & its exact modular homomorphism. -/
def evalMono4 (x1 x2 x3 x4 c e1 e2 e3 e4 : Nat) : Nat :=
  c * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4

def evalMono4Mod (r1 r2 r3 r4 m c e1 e2 e3 e4 : Nat) : Nat :=
  (((((c % m * natPowMod r1 e1 m) % m * natPowMod r2 e2 m) % m * natPowMod r3 e3 m) % m) * natPowMod r4 e4 m) % m

theorem evalMono4Mod_eq (x1 x2 x3 x4 m c e1 e2 e3 e4 : Nat) :
    evalMono4Mod (x1 % m) (x2 % m) (x3 % m) (x4 % m) m c e1 e2 e3 e4 =
      (evalMono4 x1 x2 x3 x4 c e1 e2 e3 e4) % m := by
  unfold evalMono4Mod evalMono4
  rw [natPowMod_mod_base x1 e1 m, natPowMod_mod_base x2 e2 m,
      natPowMod_mod_base x3 e3 m, natPowMod_mod_base x4 e4 m]
  simp only [Nat.mul_mod, Nat.mod_mod]

def evalMono4List (x1 x2 x3 x4 : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (c, e1, e2, e3, e4) :: ts =>
    evalMono4 x1 x2 x3 x4 c e1 e2 e3 e4 + evalMono4List x1 x2 x3 x4 ts

def evalMono4ListMod (r1 r2 r3 r4 m : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (c, e1, e2, e3, e4) :: ts =>
    (evalMono4Mod r1 r2 r3 r4 m c e1 e2 e3 e4 + evalMono4ListMod r1 r2 r3 r4 m ts) % m

theorem evalMono4ListMod_eq (x1 x2 x3 x4 m : Nat) (ts : List (Nat × Nat × Nat × Nat × Nat)) :
    evalMono4ListMod (x1 % m) (x2 % m) (x3 % m) (x4 % m) m ts =
      (evalMono4List x1 x2 x3 x4 ts) % m := by
  induction ts with
  | nil => simp [evalMono4ListMod, evalMono4List]
  | cons hd tl ih =>
    rcases hd with ⟨c, e1, e2, e3, e4⟩
    simp only [evalMono4ListMod, evalMono4List, evalMono4Mod_eq, ih]
    rw [← Nat.add_mod]

/-! ### Local Constructive List / Permutation / Matching Helpers -/

private theorem nat_beq_eq_true_iff_h (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private theorem nat_beq_false_iff_h (a b : Nat) : (a == b) = false ↔ a ≠ b := by
  constructor
  · intro hf heq
    have hb : (b == b) = true := Nat.beq_refl b
    rw [heq, hb] at hf
    exact Bool.noConfusion hf
  · intro hne
    cases hc : (a == b)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hc) hne

private theorem listMap_eq_of_forall_h {α β : Type} (l : List α) (f g : α → β) (h : ∀ x ∈ l, f x = g x) :
    l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem listSum_perm_h {l1 l2 : List Nat} (hp : List.Perm l1 l2) : listSum l1 = listSum l2 := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [listSum, ih]
  | swap a b l => simp only [listSum]; ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem listSum_map_const_h {α : Type} (l : List α) (v : Nat) :
    listSum (l.map fun _ => v) = l.length * v := by
  induction l with
  | nil => simp [listSum]
  | cons _ _ ih => simp only [List.map_cons, listSum, List.length_cons, Nat.succ_mul, ih, Nat.add_comm]

private theorem listSum_append_h (l1 l2 : List Nat) : listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, Nat.add_assoc]

private theorem listSum_mul_left_h (c : Nat) (l : List Nat) : c * listSum l = listSum (l.map (c * ·)) := by
  induction l with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, Nat.mul_add, ih]

private theorem listProd_const_val_h {α : Type} (l : List α) (v : Nat) :
    listProd (l.map fun _ => v) = v ^ l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, listProd, List.length_cons, Nat.pow_succ', ih]

private theorem list_filter_filter_eq_h {α : Type} (l : List α) (p1 p2 : α → Bool) :
    (l.filter p1).filter p2 = l.filter fun x => p1 x && p2 x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons]
    cases h1 : p1 a <;> cases h2 : p2 a
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false, ih]
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false, ih]
    · simp only [h2, Bool.true_and, Bool.false_eq_true, ite_true, ite_false, List.filter_cons, ih]
    · simp only [h2, Bool.true_and, ite_true, List.filter_cons, ih]

private theorem list_filter_ext_mem_h {α : Type} (l : List α) (p1 p2 : α → Bool)
    (heq : ∀ x ∈ l, p1 x = p2 x) : l.filter p1 = l.filter p2 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := heq a List.mem_cons_self
    have has := ih (fun x hx => heq x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, ha, has]

private theorem allIndepSubsets_mem_h {l S : List (List Bool)} (hS : S ∈ allIndepSubsets l) :
    ∀ x ∈ S, x ∈ l := by
  have aux : ∀ m : Nat, ∀ a : List (List Bool), a.length ≤ m →
      ∀ T ∈ allIndepSubsets a, ∀ x ∈ T, x ∈ a := by
    intro m
    induction m with
    | zero =>
      intro a ha T hT x hx
      cases a with
      | nil => rw [allIndepSubsets_nil, List.mem_singleton] at hT; subst hT; cases hx
      | cons _ _ => exact absurd ha (Nat.not_succ_le_zero _)
    | succ m ih =>
      intro a ha T hT x hx
      cases a with
      | nil => rw [allIndepSubsets_nil, List.mem_singleton] at hT; subst hT; cases hx
      | cons b bs =>
        have hbs : bs.length ≤ m := Nat.le_of_succ_le_succ ha
        have hbf : (bs.filter fun c => !(coversMask b c)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hbs
        rw [allIndepSubsets_cons, List.mem_append, List.mem_map] at hT
        rcases hT with hT0 | ⟨T', hT', rfl⟩
        · exact List.mem_cons_of_mem _ (ih bs hbs T hT0 x hx)
        · cases List.mem_cons.mp hx with
          | inl hxb => exact hxb ▸ List.mem_cons_self
          | inr hxT => exact List.mem_cons_of_mem _ (List.mem_filter.mp (ih _ hbf T' hT' x hxT)).1
  exact aux l.length l (Nat.le_refl _) S hS

private theorem listSum_group_by_tag (len lo : Nat) (l : List (List (List Bool)))
    (tag : List (List Bool) → Nat) (c : Nat → Nat) (f : Nat → Nat)
    (hbounds : ∀ S ∈ l, lo ≤ tag S ∧ tag S < lo + len)
    (hcounts : ∀ j, lo ≤ j → j < lo + len → (l.filter fun S => tag S == j).length = c j) :
    listSum (l.map fun S => f (tag S)) = sumRange lo len fun j => c j * f j := by
  induction len generalizing lo l with
  | zero =>
    cases l with
    | nil => rfl
    | cons S _ =>
      have hs := hbounds S List.mem_cons_self
      omega
  | succ len ih =>
    let l_lo := l.filter fun S => tag S == lo
    let l_hi := l.filter fun S => !(tag S == lo)
    have hperm := perm_filter_append_not (fun S : List (List Bool) => tag S == lo) l
    have hsum_perm : listSum (l.map fun S => f (tag S)) =
        listSum (l_lo.map fun S => f (tag S)) + listSum (l_hi.map fun S => f (tag S)) := by
      rw [listSum_perm_h (hperm.map _), List.map_append, listSum_append_h]
    have hlo_map : l_lo.map (fun S => f (tag S)) = l_lo.map (fun _ => f lo) :=
      listMap_eq_of_forall_h l_lo _ _ fun S hS =>
        congrArg f ((nat_beq_eq_true_iff_h _ _).mp (List.mem_filter.mp hS).2)
    have hlo_sum : listSum (l_lo.map fun S => f (tag S)) = c lo * f lo := by
      rw [hlo_map, listSum_map_const_h, hcounts lo (Nat.le_refl lo) (by omega), Nat.mul_comm]
    have hhi_bounds : ∀ S ∈ l_hi, lo + 1 ≤ tag S ∧ tag S < (lo + 1) + len := by
      intro S hS
      have hsf := List.mem_filter.mp hS
      have hne : tag S ≠ lo := fun heq => by
        have h2 := hsf.2
        have hl : (lo == lo) = true := Nat.beq_refl lo
        rw [heq, hl] at h2
        exact Bool.noConfusion h2
      have hb := hbounds S hsf.1
      exact ⟨Nat.lt_of_le_of_ne hb.1 (Ne.symm hne), by have hb2 := hb.2; omega⟩
    have hhi_counts : ∀ j, lo + 1 ≤ j → j < (lo + 1) + len →
        (l_hi.filter fun S => tag S == j).length = c j := by
      intro j hj1 hj2
      dsimp only [l_hi]
      rw [list_filter_filter_eq_h]
      have heq_f : l.filter (fun S => !(tag S == lo) && (tag S == j)) =
          l.filter (fun S => tag S == j) := by
        apply list_filter_ext_mem_h
        intro S _
        cases hsj : (tag S == j)
        · simp [Bool.and_false]
        · have heq := (nat_beq_eq_true_iff_h _ _).mp hsj
          have hne : tag S ≠ lo := by omega
          have hbf : (tag S == lo) = false := (nat_beq_false_iff_h _ _).mpr hne
          simp [hbf]
      rw [heq_f]
      exact hcounts j (by omega) (by omega)
    rw [hsum_perm, hlo_sum, ih (lo + 1) l_hi hhi_bounds hhi_counts, sumRange]

/-- Constructive equality check on `List Bool` without `BEq`/`Classical`. -/
def maskEq : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => (Bool.beq a b) && maskEq as bs
  | _, _ => false

theorem maskEq_eq (a b : List Bool) : maskEq a b = true → a = b := by
  induction a generalizing b with
  | nil => cases b <;> intro h <;> first | rfl | exact Bool.noConfusion h
  | cons x xs ih =>
    cases b with
    | nil => intro h; exact Bool.noConfusion h
    | cons y ys =>
      intro h
      simp only [maskEq, Bool.and_eq_true] at h
      have hxy : x = y := by cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h.1
      rw [hxy, ih ys h.2]

def pairEq (p q : List Bool × List Bool) : Bool :=
  maskEq p.1 q.1 && maskEq p.2 q.2

theorem pairEq_eq (p q : List Bool × List Bool) : pairEq p q = true → p = q := by
  cases p with | mk p1 p2 =>
  cases q with | mk q1 q2 =>
  intro h
  simp only [pairEq, Bool.and_eq_true] at h
  rw [maskEq_eq p1 q1 h.1, maskEq_eq p2 q2 h.2]

def hasNoPairDups : List (List Bool × List Bool) → Bool
  | [] => true
  | p :: ps => !(ps.any fun q => pairEq p q) && hasNoPairDups ps

theorem nodup_of_hasNoPairDups (ps : List (List Bool × List Bool)) (h : hasNoPairDups ps = true) :
    ps.Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    simp only [hasNoPairDups, Bool.and_eq_true] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    have hany : (ps.any fun q => pairEq p q) = true := by
      refine List.any_eq_true.mpr ⟨p, hmem, ?_⟩
      cases p with | mk a b =>
      have hm : ∀ l : List Bool, maskEq l l = true := fun l => by
        induction l with | nil => rfl | cons x xs ihx =>
          cases x
          · exact ihx
          · exact ihx
      simp [pairEq, hm]
    rw [hany] at h
    exact Bool.noConfusion h.1

def eraseMaskOnce (x : List Bool) : List (List Bool) → Option (List (List Bool))
  | [] => none
  | y :: ys =>
    match maskEq x y with
    | true => some ys
    | false => (eraseMaskOnce x ys).map (y :: ·)

private theorem perm_of_eraseMaskOnce (x : List Bool) (l l' : List (List Bool))
    (h : eraseMaskOnce x l = some l') : List.Perm l (x :: l') := by
  induction l generalizing l' with
  | nil => simp [eraseMaskOnce] at h
  | cons y ys ih =>
    simp only [eraseMaskOnce] at h
    cases hm : maskEq x y
    · rw [hm] at h
      cases he : eraseMaskOnce x ys with
      | none => rw [he] at h; cases h
      | some ys' =>
        rw [he] at h
        cases h
        exact List.Perm.trans (List.Perm.cons y (ih ys' he)) (List.Perm.swap x y ys')
    · rw [hm] at h
      cases h
      have hxy := maskEq_eq x y hm
      rw [hxy]

def checkPermBool : List (List Bool) → List (List Bool) → Bool
  | [], [] => true
  | x :: xs, l2 =>
    match eraseMaskOnce x l2 with
    | some l2' => checkPermBool xs l2'
    | none => false
  | _, _ => false

theorem perm_of_checkPermBool (l1 l2 : List (List Bool)) (h : checkPermBool l1 l2 = true) :
    List.Perm l1 l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons _ _ => exact Bool.noConfusion h
  | cons x xs ih =>
    simp only [checkPermBool] at h
    cases he : eraseMaskOnce x l2 with
    | none => rw [he] at h; exact Bool.noConfusion h
    | some l2' =>
      rw [he] at h
      exact List.Perm.trans (List.Perm.cons x (ih l2' h)) (perm_of_eraseMaskOnce x l2 l2' he).symm

/-- Exact splitting of `indepSum w (lL ++ lR)` over independent sets of `lL` with zero hypotheses on `lR`. -/
theorem indepSum_append_split (w : List Bool → Nat) (lL lR : List (List Bool)) :
    indepSum w (lL ++ lR) =
      listSum ((allIndepSubsets lL).map fun S =>
        listProd (S.map w) * indepSum w (lR.filter fun v => S.all fun u => !(coversMask u v))) := by
  have aux : ∀ m : Nat, ∀ a b : List (List Bool), a.length ≤ m →
      indepSum w (a ++ b) =
        listSum ((allIndepSubsets a).map fun S =>
          listProd (S.map w) * indepSum w (b.filter fun v => S.all fun u => !(coversMask u v))) := by
    intro m
    induction m with
    | zero =>
      intro a b ha
      cases a with
      | nil =>
        have hall_true : b.filter (fun _ => true) = b := by
          induction b with | nil => rfl | cons y ys iyb => exact congrArg (y :: ·) iyb
        rw [List.nil_append, allIndepSubsets_nil, List.map_singleton, listSum, listSum, Nat.add_zero,
            List.map_nil, listProd, Nat.one_mul]
        simp only [List.all_nil, hall_true]
      | cons _ _ => exact absurd ha (Nat.not_succ_le_zero _)
    | succ m ih =>
      intro a b ha
      cases a with
      | nil =>
        have hall_true : b.filter (fun _ => true) = b := by
          induction b with | nil => rfl | cons y ys iyb => exact congrArg (y :: ·) iyb
        rw [List.nil_append, allIndepSubsets_nil, List.map_singleton, listSum, listSum, Nat.add_zero,
            List.map_nil, listProd, Nat.one_mul]
        simp only [List.all_nil, hall_true]
      | cons x xs =>
        have hxs : xs.length ≤ m := Nat.le_of_succ_le_succ ha
        have hxf : (xs.filter fun c => !(coversMask x c)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hxs
        rw [List.cons_append, indepSum_cons, List.filter_append,
            ih xs b hxs, ih (xs.filter fun c => !(coversMask x c)) (b.filter fun v => !(coversMask x v)) hxf,
            allIndepSubsets_cons, List.map_append, listSum_append_h, listSum_mul_left_h, List.map_map, List.map_map]
        apply congrArg (listSum _ + ·)
        apply congrArg listSum
        apply listMap_eq_of_forall_h
        intro S _
        have hflt : (b.filter fun v => !(coversMask x v)).filter (fun v => S.all fun u => !(coversMask u v)) =
            b.filter fun v => (x :: S).all fun u => !(coversMask u v) := by
          rw [list_filter_filter_eq_h]
          apply list_filter_ext_mem_h
          intro v _
          rfl
        dsimp only [Function.comp_def]
        rw [hflt, List.map_cons, listProd, Nat.mul_assoc]
  exact aux lL.length lL lR (Nat.le_refl _)

def pairListFlat (ps : List (List Bool × List Bool)) : List (List Bool) :=
  ps.flatMap fun (a, b) => [a, b]

/-- Filtered `indepSum` over disjoint `K_2` pairs `ps` + isolated layer `l2` factors completely. -/
theorem indepSum_filtered_pairs (w : List Bool → Nat) (ps : List (List Bool × List Bool))
    (l2 : List (List Bool)) (pred : List Bool → Bool)
    (hpairs_edge : ∀ p ∈ ps, coversMask p.1 p.2 = true)
    (hpairs_disj : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q →
      coversMask p.1 q.1 = false ∧ coversMask p.1 q.2 = false ∧
      coversMask p.2 q.1 = false ∧ coversMask p.2 q.2 = false)
    (hcross : ∀ p ∈ ps, ∀ y ∈ l2, coversMask p.1 y = false ∧ coversMask p.2 y = false)
    (hno2 : ∀ u ∈ l2, ∀ v ∈ l2, coversMask u v = false)
    (hps_nodup : ps.Nodup) :
    indepSum w (((pairListFlat ps) ++ l2).filter pred) =
      listProd (ps.map fun (a, b) =>
        match pred a, pred b with
        | true, true => 1 + w a + w b
        | true, false => 1 + w a
        | false, true => 1 + w b
        | false, false => 1) *
      listProd ((l2.filter pred).map fun x => 1 + w x) := by
  induction ps with
  | nil =>
    simp only [pairListFlat, List.flatMap_nil, List.nil_append, List.map_nil, listProd, Nat.one_mul]
    exact indepSum_eq_prod_of_no_edges w (l2.filter pred)
      (fun u hu v hv => hno2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1)
  | cons p ps' ih =>
    rcases p with ⟨a, b⟩
    have hnotmem : (a, b) ∉ ps' := (List.nodup_cons.mp hps_nodup).1
    have hps'_nodup : ps'.Nodup := (List.nodup_cons.mp hps_nodup).2
    have hpe' : ∀ q ∈ ps', coversMask q.1 q.2 = true := fun q hq => hpairs_edge q (List.mem_cons_of_mem _ hq)
    have hpd' : ∀ q1 ∈ ps', ∀ q2 ∈ ps', q1 ≠ q2 →
        coversMask q1.1 q2.1 = false ∧ coversMask q1.1 q2.2 = false ∧
        coversMask q1.2 q2.1 = false ∧ coversMask q1.2 q2.2 = false :=
      fun q1 h1 q2 h2 hne => hpairs_disj q1 (List.mem_cons_of_mem _ h1) q2 (List.mem_cons_of_mem _ h2) hne
    have hcr' : ∀ q ∈ ps', ∀ y ∈ l2, coversMask q.1 y = false ∧ coversMask q.2 y = false :=
      fun q hq y hy => hcross q (List.mem_cons_of_mem _ hq) y hy
    have hih := ih hpe' hpd' hcr' hps'_nodup
    let rest := (pairListFlat ps' ++ l2).filter pred
    have h_a_no_rest : ∀ c ∈ rest, coversMask a c = false := by
      intro c hc
      have hcm := (List.mem_filter.mp hc).1
      rcases List.mem_append.mp hcm with hp | hl
      · rw [pairListFlat, List.mem_flatMap] at hp
        rcases hp with ⟨q, hq, hcq⟩
        have hne : (a, b) ≠ q := fun heq => hnotmem (heq ▸ hq)
        have hd := hpairs_disj (a, b) List.mem_cons_self q (List.mem_cons_of_mem _ hq) hne
        rcases List.mem_cons.mp hcq with h1 | h2
        · exact h1 ▸ hd.1
        · cases List.mem_singleton.mp h2; exact hd.2.1
      · exact (hcross (a, b) List.mem_cons_self c hl).1
    have h_b_no_rest : ∀ c ∈ rest, coversMask b c = false := by
      intro c hc
      have hcm := (List.mem_filter.mp hc).1
      rcases List.mem_append.mp hcm with hp | hl
      · rw [pairListFlat, List.mem_flatMap] at hp
        rcases hp with ⟨q, hq, hcq⟩
        have hne : (a, b) ≠ q := fun heq => hnotmem (heq ▸ hq)
        have hd := hpairs_disj (a, b) List.mem_cons_self q (List.mem_cons_of_mem _ hq) hne
        rcases List.mem_cons.mp hcq with h1 | h2
        · exact h1 ▸ hd.2.2.1
        · cases List.mem_singleton.mp h2; exact hd.2.2.2
      · exact (hcross (a, b) List.mem_cons_self c hl).2
    have hflt_a : rest.filter (fun c => !(coversMask a c)) = rest := by
      apply List.filter_eq_self.mpr
      intro c hc; rw [h_a_no_rest c hc]; rfl
    have hflt_b : rest.filter (fun c => !(coversMask b c)) = rest := by
      apply List.filter_eq_self.mpr
      intro c hc; rw [h_b_no_rest c hc]; rfl
    have hab_cov : coversMask a b = true := hpairs_edge (a, b) List.mem_cons_self
    have hsplit_head : (pairListFlat ((a, b) :: ps') ++ l2).filter pred =
        ([a, b].filter pred) ++ rest := by
      rw [pairListFlat, List.flatMap_cons, List.append_assoc, List.filter_append]
      rfl
    rw [hsplit_head, List.map_cons, listProd]
    dsimp only
    cases hpa : pred a <;> cases hpb : pred b
    · have hf : [a, b].filter pred = [] := by
        rw [List.filter_cons, ite_eq_right (fun ht => by rw [hpa] at ht; exact Bool.noConfusion ht),
            List.filter_cons, ite_eq_right (fun ht => by rw [hpb] at ht; exact Bool.noConfusion ht)]; rfl
      rw [hf, List.nil_append, hih]
      dsimp only
      rw [Nat.one_mul]
    · have hf : [a, b].filter pred = [b] := by
        rw [List.filter_cons, ite_eq_right (fun ht => by rw [hpa] at ht; exact Bool.noConfusion ht),
            List.filter_cons, ite_eq_left hpb]; rfl
      rw [hf, List.singleton_append, indepSum_cons, hflt_b]
      have hfactor : indepSum w rest + w b * indepSum w rest = (1 + w b) * indepSum w rest := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hfactor, hih, Nat.mul_assoc]
    · have hf : [a, b].filter pred = [a] := by
        rw [List.filter_cons, ite_eq_left hpa,
            List.filter_cons, ite_eq_right (fun ht => by rw [hpb] at ht; exact Bool.noConfusion ht)]; rfl
      rw [hf, List.singleton_append, indepSum_cons, hflt_a]
      have hfactor : indepSum w rest + w a * indepSum w rest = (1 + w a) * indepSum w rest := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hfactor, hih, Nat.mul_assoc]
    · have hf : [a, b].filter pred = [a, b] := by
        rw [List.filter_cons, ite_eq_left hpa, List.filter_cons, ite_eq_left hpb]; rfl
      have hflt_ab : (b :: rest).filter (fun c => !(coversMask a c)) = rest := by
        rw [List.filter_cons, ite_eq_right (fun ht => by rw [hab_cov] at ht; exact Bool.noConfusion ht), hflt_a]
      rw [hf, List.cons_append, List.singleton_append, indepSum_cons, hflt_ab, indepSum_cons, hflt_b]
      have hfactor : (indepSum w rest + w b * indepSum w rest) + w a * indepSum w rest =
          (1 + w a + w b) * indepSum w rest := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        ac_rfl
      rw [hfactor, hih, Nat.mul_assoc]

private theorem listProd_pairs_const (ps : List (List Bool × List Bool))
    (b1 b2 : List Bool × List Bool → Bool) (t a : Nat) :
    listProd (ps.map fun p =>
      match b1 p, b2 p with
      | true, true => t
      | true, false => a
      | false, true => a
      | false, false => 1) =
      t ^ (ps.filter fun p => b1 p && b2 p).length *
      a ^ (ps.filter fun p => b1 p != b2 p).length := by
  induction ps with
  | nil => rfl
  | cons p ps' ih =>
    rw [List.map_cons, listProd, List.filter_cons, List.filter_cons]
    cases h1 : b1 p <;> cases h2 : b2 p <;> dsimp only
    · rw [ite_eq_right (fun ht => Bool.noConfusion ht),
          ite_eq_right (fun ht => Bool.noConfusion ht), Nat.one_mul, ih]
    · have hb : (false != true) = true := rfl
      rw [ite_eq_right (fun ht => Bool.noConfusion ht),
          ite_eq_left hb, List.length_cons, ih, Nat.pow_succ']
      ac_rfl
    · have hb : (true != false) = true := rfl
      rw [ite_eq_left hb,
          ite_eq_right (fun ht => Bool.noConfusion ht), List.length_cons, ih, Nat.pow_succ']
      ac_rfl
    · have hb : (true && true) = true := rfl
      rw [ite_eq_left hb,
          ite_eq_right (fun ht => Bool.noConfusion ht), List.length_cons, ih, Nat.pow_succ']
      ac_rfl

/-! ### Exact `n = 6` Symbolic Corona Identity (`dInact k 6 = dInact6Formula k`) -/

def layer4Masks6 : List (List Bool) :=
  (allMasks 6).filter fun m => m.count true == 4

def layer2Masks6 : List (List Bool) :=
  (allMasks 6).filter fun m => m.count true == 2

def l3Pairs6 : List (List Bool × List Bool) :=
  ((allMasks 6).filter fun m => (m.count true == 3) && listGetBool m 0).map fun u => (u, u.map (!·))

def nBoth6 (S : List (List Bool)) : Nat :=
  (l3Pairs6.filter fun p =>
    S.all (fun u => !(coversMask u p.1)) && S.all (fun u => !(coversMask u p.2))).length

def nOne6 (S : List (List Bool)) : Nat :=
  (l3Pairs6.filter fun p =>
    (S.all (fun u => !(coversMask u p.1))) != (S.all (fun u => !(coversMask u p.2)))).length

def classOf6 (S : List (List Bool)) : Nat :=
  match S.length, nBoth6 S, nOne6 S with
  | 0, 10, 0 => 0
  | 1, 6, 4 => 1
  | 2, 3, 7 => 2
  | 3, 0, 10 => 3
  | 3, 1, 9 => 4
  | 4, 0, 10 => 5
  | 5, 0, 10 => 6
  | _, _, _ => 7

def dInact6Terms : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 0, 15, 10, 0), (15, 1, 14, 6, 4), (60, 2, 13, 3, 7),
   (20, 3, 12, 0, 10), (60, 3, 12, 1, 9), (30, 4, 11, 0, 10), (6, 5, 10, 0, 10)]

def dInact6Formula (k : Nat) : Nat :=
  evalMono4List (aBlock k 2 - 1) (aBlock k 4) (2 * aBlock k 3 - 1) (aBlock k 3) dInact6Terms

private def kg62BundleCheck : Bool :=
  let inds := allIndepSubsets layer4Masks6
  (inds.all fun S =>
    (classOf6 S < 7) &&
    ((layer2Masks6.filter fun v => S.all fun u => !(coversMask u v)).length == 15 - S.length)) &&
  ((inds.filter fun S => classOf6 S == 0).length == 1) &&
  ((inds.filter fun S => classOf6 S == 1).length == 15) &&
  ((inds.filter fun S => classOf6 S == 2).length == 60) &&
  ((inds.filter fun S => classOf6 S == 3).length == 20) &&
  ((inds.filter fun S => classOf6 S == 4).length == 60) &&
  ((inds.filter fun S => classOf6 S == 5).length == 30) &&
  ((inds.filter fun S => classOf6 S == 6).length == 6)

set_option maxRecDepth 8192 in
private theorem kg62_bundle_valid : kg62BundleCheck = true := by decide

/-- Symbolic `n = 6` corona theorem: `dInact k 6 = dInact6Formula k` for ALL `k ≥ 1`. -/
theorem dInact_6_all_k (k : Nat) (_hk : 1 ≤ k) : dInact k 6 = dInact6Formula k := by
  let w4 := aBlock k 2 - 1
  let a4 := aBlock k 4
  let a3 := aBlock k 3
  let t3 := 2 * a3 - 1
  have hf4 : (diffuseMasks 6).filter (fun m => m.count true == 4) = layer4Masks6 := by decide
  let rest32 := (diffuseMasks 6).filter fun m => !(m.count true == 4)
  have hf2 : rest32.filter (fun m => !(m.count true == 3)) = layer2Masks6 := by decide
  have hchk3 : checkPermBool (rest32.filter fun m => m.count true == 3) (pairListFlat l3Pairs6) = true := by decide
  have hperm6 : List.Perm (diffuseMasks 6) (layer4Masks6 ++ (pairListFlat l3Pairs6 ++ layer2Masks6)) := by
    have p1 := perm_filter_append_not (fun m : List Bool => m.count true == 4) (diffuseMasks 6)
    have p2 := perm_filter_append_not (fun m : List Bool => m.count true == 3) rest32
    have p3 := perm_of_checkPermBool _ _ hchk3
    rw [hf4] at p1
    change List.Perm rest32 _ at p2
    rw [hf2] at p2
    exact p1.trans (List.Perm.append_left layer4Masks6 (p2.trans (List.Perm.append_right layer2Masks6 p3)))
  have hpe_b : (l3Pairs6.all fun p => coversMask p.1 p.2) = true := by decide
  have hpairs_edge : ∀ p ∈ l3Pairs6, coversMask p.1 p.2 = true := fun p hp => List.all_eq_true.mp hpe_b p hp
  have hpd_b : (l3Pairs6.all fun p => l3Pairs6.all fun q =>
      pairEq p q || (!(coversMask p.1 q.1) && !(coversMask p.1 q.2) && !(coversMask p.2 q.1) && !(coversMask p.2 q.2))) = true := by
    decide
  have hpairs_disj : ∀ p ∈ l3Pairs6, ∀ q ∈ l3Pairs6, p ≠ q →
      coversMask p.1 q.1 = false ∧ coversMask p.1 q.2 = false ∧
      coversMask p.2 q.1 = false ∧ coversMask p.2 q.2 = false := by
    intro p hp q hq hne
    have hrow := List.all_eq_true.mp (List.all_eq_true.mp hpd_b p hp) q hq
    have hpeq : pairEq p q = false := by
      cases hx : pairEq p q
      · rfl
      · exact absurd (pairEq_eq p q hx) hne
    rw [hpeq, Bool.false_or] at hrow
    rcases Bool.and_eq_true _ _ |>.mp hrow with ⟨h123, h4⟩
    rcases Bool.and_eq_true _ _ |>.mp h123 with ⟨h12, h3⟩
    rcases Bool.and_eq_true _ _ |>.mp h12 with ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases c : coversMask p.1 q.1 <;> first | rfl | (rw [c] at h1; exact Bool.noConfusion h1)
    · cases c : coversMask p.1 q.2 <;> first | rfl | (rw [c] at h2; exact Bool.noConfusion h2)
    · cases c : coversMask p.2 q.1 <;> first | rfl | (rw [c] at h3; exact Bool.noConfusion h3)
    · cases c : coversMask p.2 q.2 <;> first | rfl | (rw [c] at h4; exact Bool.noConfusion h4)
  have hcr_b : (l3Pairs6.all fun p => layer2Masks6.all fun y =>
      !(coversMask p.1 y) && !(coversMask p.2 y)) = true := by decide
  have hcross : ∀ p ∈ l3Pairs6, ∀ y ∈ layer2Masks6, coversMask p.1 y = false ∧ coversMask p.2 y = false := by
    intro p hp y hy
    have hxy := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp hcr_b p hp) y hy)
    refine ⟨?_, ?_⟩
    · cases c : coversMask p.1 y <;> first | rfl | (rw [c] at hxy; exact Bool.noConfusion hxy.1)
    · cases c : coversMask p.2 y <;> first | rfl | (rw [c] at hxy; exact Bool.noConfusion hxy.2)
  have hno2_b : (layer2Masks6.all fun u => layer2Masks6.all fun v => !(coversMask u v)) = true := by decide
  have hno2 : ∀ u ∈ layer2Masks6, ∀ v ∈ layer2Masks6, coversMask u v = false := by
    intro u hu v hv
    have huv := List.all_eq_true.mp (List.all_eq_true.mp hno2_b u hu) v hv
    cases c : coversMask u v <;> first | rfl | (rw [c] at huv; exact Bool.noConfusion huv)
  have hnd_b : hasNoPairDups l3Pairs6 = true := by decide
  have hps_nodup : l3Pairs6.Nodup := nodup_of_hasNoPairDups l3Pairs6 hnd_b
  have h4_cnt : (layer4Masks6.all fun m => m.count false == 2) = true := by decide
  have h3_cnt : (l3Pairs6.all fun p => (p.1.count false == 3) && (p.2.count false == 3)) = true := by decide
  have h2_cnt : (layer2Masks6.all fun m => m.count false == 4) = true := by decide
  have hbun := kg62_bundle_valid
  simp only [kg62BundleCheck, Bool.and_eq_true] at hbun
  rcases hbun with ⟨⟨⟨⟨⟨⟨⟨hall_s, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩
  have hclass_lt : ∀ S ∈ allIndepSubsets layer4Masks6, classOf6 S < 7 := fun S hS => by
    have hs := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall_s S hS)
    exact decide_eq_true_eq.mp hs.1
  have hsurv2 : ∀ S ∈ allIndepSubsets layer4Masks6,
      (layer2Masks6.filter fun v => S.all fun u => !(coversMask u v)).length = 15 - S.length := fun S hS => by
    have hs := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall_s S hS)
    exact (nat_beq_eq_true_iff_h _ _).mp hs.2
  let term6 : Nat → Nat
    | 0 => a4 ^ 15 * t3 ^ 10
    | 1 => w4 * a4 ^ 14 * t3 ^ 6 * a3 ^ 4
    | 2 => w4 ^ 2 * a4 ^ 13 * t3 ^ 3 * a3 ^ 7
    | 3 => w4 ^ 3 * a4 ^ 12 * a3 ^ 10
    | 4 => w4 ^ 3 * a4 ^ 12 * t3 * a3 ^ 9
    | 5 => w4 ^ 4 * a4 ^ 11 * a3 ^ 10
    | _ => w4 ^ 5 * a4 ^ 10 * a3 ^ 10
  let c6 : Nat → Nat
    | 0 => 1
    | 1 => 15
    | 2 => 60
    | 3 => 20
    | 4 => 60
    | 5 => 30
    | _ => 6
  have ha3_pos := aBlock_pos k 3
  have ha4_pos := aBlock_pos k 4
  have hmap : (allIndepSubsets layer4Masks6).map (fun S =>
      listProd (S.map (maskWeight k)) *
      indepSum (maskWeight k) ((pairListFlat l3Pairs6 ++ layer2Masks6).filter fun v => S.all fun u => !(coversMask u v))) =
      (allIndepSubsets layer4Masks6).map (fun S => term6 (classOf6 S)) := by
    refine listMap_eq_of_forall_h _ _ _ fun S hS => ?_
    rw [indepSum_filtered_pairs (maskWeight k) l3Pairs6 layer2Masks6 (fun v => S.all fun u => !(coversMask u v))
        hpairs_edge hpairs_disj hcross hno2 hps_nodup]
    have hm1 : S.map (maskWeight k) = S.map (fun _ => w4) := by
      refine listMap_eq_of_forall_h S _ _ fun x hx => ?_
      have hx4 := allIndepSubsets_mem_h hS x hx
      have hxf : x.count false = 2 := (nat_beq_eq_true_iff_h _ _).mp (List.all_eq_true.mp h4_cnt x hx4)
      simp only [maskWeight, hxf, w4]
    have hm2 : l3Pairs6.map (fun (x, y) =>
        match S.all fun u => !(coversMask u x), S.all fun u => !(coversMask u y) with
        | true, true => 1 + maskWeight k x + maskWeight k y
        | true, false => 1 + maskWeight k x
        | false, true => 1 + maskWeight k y
        | false, false => 1) =
        l3Pairs6.map (fun p =>
          match S.all fun u => !(coversMask u p.1), S.all fun u => !(coversMask u p.2) with
          | true, true => t3
          | true, false => a3
          | false, true => a3
          | false, false => 1) := by
      refine listMap_eq_of_forall_h l3Pairs6 _ _ fun p hp => ?_
      have hc3 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h3_cnt p hp)
      have h1f : p.1.count false = 3 := (nat_beq_eq_true_iff_h _ _).mp hc3.1
      have h2f : p.2.count false = 3 := (nat_beq_eq_true_iff_h _ _).mp hc3.2
      have hw1 : 1 + maskWeight k p.1 = a3 := by simp only [maskWeight, h1f, a3]; omega
      have hw2 : 1 + maskWeight k p.2 = a3 := by simp only [maskWeight, h2f, a3]; omega
      have hw12 : 1 + maskWeight k p.1 + maskWeight k p.2 = t3 := by
        simp only [maskWeight, h1f, h2f, t3, a3]; omega
      rcases p with ⟨x, y⟩
      cases hx : S.all (fun u => !(coversMask u x)) <;> cases hy : S.all (fun u => !(coversMask u y)) <;>
        simp only [hx, hy]
      · exact hw2
      · exact hw1
      · exact hw12
    have hm3 : ((layer2Masks6.filter fun v => S.all fun u => !(coversMask u v)).map fun x => 1 + maskWeight k x) =
        (layer2Masks6.filter fun v => S.all fun u => !(coversMask u v)).map fun _ => a4 := by
      refine listMap_eq_of_forall_h _ _ _ fun v hv => ?_
      have hv2 := (List.mem_filter.mp hv).1
      have hvf : v.count false = 4 := (nat_beq_eq_true_iff_h _ _).mp (List.all_eq_true.mp h2_cnt v hv2)
      simp only [maskWeight, hvf, a4]; omega
    rw [hm1, listProd_const_val_h, hm2,
        listProd_pairs_const l3Pairs6 (fun p => S.all fun u => !(coversMask u p.1))
          (fun p => S.all fun u => !(coversMask u p.2)) t3 a3,
        hm3, listProd_const_val_h, hsurv2 S hS]
    change w4 ^ S.length * (t3 ^ nBoth6 S * a3 ^ nOne6 S * a4 ^ (15 - S.length)) = term6 (classOf6 S)
    have hlt7 := hclass_lt S hS
    dsimp only [classOf6] at hlt7 ⊢
    split at hlt7
    · next h1 h2 h3 =>
      simp only [term6, h1, h2, h3, Nat.pow_zero, Nat.mul_one, Nat.one_mul]; ac_rfl
    · next h1 h2 h3 =>
      simp only [term6, h1, h2, h3, Nat.pow_one]; ac_rfl
    · next h1 h2 h3 =>
      simp only [term6, h1, h2, h3]; ac_rfl
    · next h1 h2 h3 =>
      simp only [term6, h1, h2, h3, Nat.pow_zero, Nat.one_mul]; ac_rfl
    · next h1 h2 h3 =>
      simp only [term6, h1, h2, h3, Nat.pow_one]; ac_rfl
    · next h1 h2 h3 =>
      simp only [term6, h1, h2, h3, Nat.pow_zero, Nat.one_mul]; ac_rfl
    · next h1 h2 h3 =>
      simp only [term6, h1, h2, h3, Nat.pow_zero, Nat.one_mul]; ac_rfl
    · exact absurd hlt7 (by decide)
  have hbounds : ∀ S ∈ allIndepSubsets layer4Masks6, 0 ≤ classOf6 S ∧ classOf6 S < 0 + 7 := fun S hS =>
    ⟨Nat.zero_le _, hclass_lt S hS⟩
  have hcounts : ∀ j, 0 ≤ j → j < 0 + 7 →
      ((allIndepSubsets layer4Masks6).filter fun S => classOf6 S == j).length = c6 j := by
    intro j _ hj7
    cases j with | zero => exact (nat_beq_eq_true_iff_h _ _).mp hc0 | succ j =>
    cases j with | zero => exact (nat_beq_eq_true_iff_h _ _).mp hc1 | succ j =>
    cases j with | zero => exact (nat_beq_eq_true_iff_h _ _).mp hc2 | succ j =>
    cases j with | zero => exact (nat_beq_eq_true_iff_h _ _).mp hc3 | succ j =>
    cases j with | zero => exact (nat_beq_eq_true_iff_h _ _).mp hc4 | succ j =>
    cases j with | zero => exact (nat_beq_eq_true_iff_h _ _).mp hc5 | succ j =>
    cases j with | zero => exact (nat_beq_eq_true_iff_h _ _).mp hc6 | succ _ =>
    exact absurd hj7 (by omega)
  rw [dInact, indepSum_perm (maskWeight k) hperm6,
      indepSum_append_split (maskWeight k) layer4Masks6 (pairListFlat l3Pairs6 ++ layer2Masks6),
      hmap, listSum_group_by_tag 7 0 (allIndepSubsets layer4Masks6) classOf6 c6 term6 hbounds hcounts]
  dsimp only [sumRange, c6, term6, dInact6Formula, evalMono4List, dInact6Terms, evalMono4, w4, a4, a3, t3]
  simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.one_mul, Nat.add_zero]
  have hf0 : a4 ^ 15 * t3 ^ 10 = 1 * a4 ^ 15 * t3 ^ 10 := by ac_rfl
  have hf1 : 15 * (w4 * a4 ^ 14 * t3 ^ 6 * a3 ^ 4) = 15 * w4 * a4 ^ 14 * t3 ^ 6 * a3 ^ 4 := by ac_rfl
  have hf2' : 60 * (w4 ^ 2 * a4 ^ 13 * t3 ^ 3 * a3 ^ 7) = 60 * w4 ^ 2 * a4 ^ 13 * t3 ^ 3 * a3 ^ 7 := by ac_rfl
  have hf3' : 20 * (w4 ^ 3 * a4 ^ 12 * a3 ^ 10) = 20 * w4 ^ 3 * a4 ^ 12 * a3 ^ 10 := by ac_rfl
  have hf4' : 60 * (w4 ^ 3 * a4 ^ 12 * t3 * a3 ^ 9) = 60 * w4 ^ 3 * a4 ^ 12 * t3 * a3 ^ 9 := by ac_rfl
  have hf5' : 30 * (w4 ^ 4 * a4 ^ 11 * a3 ^ 10) = 30 * w4 ^ 4 * a4 ^ 11 * a3 ^ 10 := by ac_rfl
  have hf6' : 6 * (w4 ^ 5 * a4 ^ 10 * a3 ^ 10) = 6 * w4 ^ 5 * a4 ^ 10 * a3 ^ 10 := by ac_rfl
  rw [hf0, hf1, hf2', hf3', hf4', hf5', hf6']

theorem Z_Cover_6_all_k (k : Nat) (hk : 1 ≤ k) :
    Z_Cover 6 k = (eCell k 6) ^ 5 * (eCell k 6 * dInact6Formula k + 12 * dAct k 6) := by
  have h := N1a_two_branch_theorem 6 k (by decide) hk
  rw [dInact_6_all_k k hk] at h
  exact h

def dInact6Mod (k m : Nat) : Nat :=
  let w4 := (aBlockMod k 2 m + m - 1) % m
  let a4 := aBlockMod k 4 m
  let a3 := aBlockMod k 3 m
  let t3 := ((2 * a3) % m + m - 1) % m
  evalMono4ListMod w4 a4 t3 a3 m dInact6Terms

theorem dInact6Mod_eq (k m : Nat) (hm : 0 < m) :
    dInact6Mod k m = (dInact6Formula k) % m := by
  unfold dInact6Mod dInact6Formula
  dsimp only
  have hw4 : (aBlockMod k 2 m + m - 1) % m = (aBlock k 2 - 1) % m := by
    rw [aBlockMod_eq]
    exact sub_one_mod_eq (aBlock k 2) m (aBlock_pos k 2) hm
  have ha4 : aBlockMod k 4 m = (aBlock k 4) % m := aBlockMod_eq k 4 m
  have ha3 : aBlockMod k 3 m = (aBlock k 3) % m := aBlockMod_eq k 3 m
  have ht3 : ((2 * aBlockMod k 3 m) % m + m - 1) % m = (2 * aBlock k 3 - 1) % m := by
    have h2 : (2 * aBlockMod k 3 m) % m = (2 * aBlock k 3) % m := by
      rw [ha3, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h2]
    exact sub_one_mod_eq (2 * aBlock k 3) m (Nat.le_trans (aBlock_pos k 3) (by omega)) hm
  rw [ht3, hw4, ha4, ha3]
  exact evalMono4ListMod_eq _ _ _ _ m dInact6Terms

def dAct6Mod (k m : Nat) : Nat :=
  let r4 := natPowMod (aBlockMod k 4 m) 10 m
  let r3 := natPowMod (aBlockMod k 3 m) 10 m
  let r2 := natPowMod (aBlockMod k 2 m) 5 m
  ((r4 * r3) % m * r2) % m

theorem dAct6Mod_eq (k m : Nat) : dAct6Mod k m = (dAct k 6) % m := by
  have hc2 : natChoose 5 2 = 10 := by decide
  have hc3 : natChoose 5 3 = 10 := by decide
  have hc4 : natChoose 5 4 = 5 := by decide
  have hd : dAct k 6 = aBlock k 4 ^ 10 * aBlock k 3 ^ 10 * aBlock k 2 ^ 5 := by
    unfold dAct
    have hns : ¬ (6 ≤ 3) := by decide
    rw [ite_eq_right hns]
    have hsub : 6 - 3 = 3 := rfl
    rw [hsub]
    dsimp only [prodRange]
    rw [hc2, hc3, hc4, Nat.mul_one, Nat.mul_assoc]
  rw [hd, dAct6Mod, aBlockMod_eq, aBlockMod_eq, aBlockMod_eq,
      natPowMod_mod_base, natPowMod_mod_base, natPowMod_mod_base]
  simp only [Nat.mul_mod, Nat.mod_mod]

def rem6Last6 (k : Nat) : Nat :=
  let m := eCell k 6 + 12
  let rA := (12 * dInact6Mod k m) % m
  let rB := (12 * dAct6Mod k m) % m
  (if rB ≤ rA then rA - rB else m + rA - rB) % 1000000

theorem rem6Last6_eq (k : Nat) :
    rem6Last6 k = ((12 * (dInact6Formula k - dAct k 6)) % (eCell k 6 + 12)) % 1000000 := by
  by_cases hk0 : k = 0
  · subst hk0; decide
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hm : 0 < eCell k 6 + 12 := by omega
    have hBA : dAct k 6 ≤ dInact6Formula k := by
      rw [← dInact_6_all_k k hk]
      exact Nat.le_of_lt (N1a_strict_two_valued 6 k (by decide) hk)
    have hrA : (12 * dInact6Mod k (eCell k 6 + 12)) % (eCell k 6 + 12) =
        (12 * dInact6Formula k) % (eCell k 6 + 12) := by
      rw [dInact6Mod_eq k _ hm, Nat.mul_mod_mod]
    have hrB : (12 * dAct6Mod k (eCell k 6 + 12)) % (eCell k 6 + 12) =
        (12 * dAct k 6) % (eCell k 6 + 12) := by
      rw [dAct6Mod_eq k _, Nat.mul_mod_mod]
    unfold rem6Last6
    dsimp only
    rw [hrA, hrB, ← mul_sub_mod_eq 12 (dInact6Formula k) (dAct k 6) (eCell k 6 + 12) hBA hm]

private def checkD6ModNeq (k : Nat) : Bool :=
  let m := eCell k 6 + 12
  !((12 * dInact6Mod k m) % m == (12 * dAct6Mod k m) % m)

theorem D6_non_integer_k1_to_5 :
    [checkD6ModNeq 1, checkD6ModNeq 2, checkD6ModNeq 3, checkD6ModNeq 4, checkD6ModNeq 5] =
      [true, true, true, true, true] := by decide

theorem D6_remainders_last6_exact :
    [rem6Last6 1, rem6Last6 2, rem6Last6 3, rem6Last6 4, rem6Last6 5] =
      [677028, 404823, 594331, 503744, 311820] := by decide

theorem N1a_n6_stabilizes (k : Nat) (hk : 5 ≤ k) :
    eCell k 6 = eCell 5 6 ∧ dInact6Formula k = dInact6Formula 5 ∧ dAct k 6 = dAct 5 6 := by
  refine ⟨eCell_stabilizes k 6 (by decide) (by omega), ?_, ?_⟩
  · have h2 : aBlock k 2 = aBlock 5 2 := by
      rw [aBlock_stabilizes k 2 (by omega), aBlock_stabilizes 5 2 (by decide)]
    have h3 : aBlock k 3 = aBlock 5 3 := by
      rw [aBlock_stabilizes k 3 (by omega), aBlock_stabilizes 5 3 (by decide)]
    have h4 : aBlock k 4 = aBlock 5 4 := by
      rw [aBlock_stabilizes k 4 (by omega), aBlock_stabilizes 5 4 (by decide)]
    simp only [dInact6Formula, h2, h3, h4]
  · rw [dAct_stabilizes k 6 (by decide) (by omega), dAct_stabilizes 5 6 (by decide) (by decide)]

/-- `D_6(k) ∉ ℤ` for ALL `k ≥ 1`. -/
theorem D6_non_integer_all_k (k : Nat) (hk : 1 ≤ k) :
    (12 * (dInact k 6 - dAct k 6)) % (eCell k 6 + 12) ≠ 0 := by
  rw [dInact_6_all_k k hk]
  have helper : ∀ j, 1 ≤ j → j ≤ 5 → checkD6ModNeq j = true →
      (12 * (dInact6Formula j - dAct j 6)) % (eCell j 6 + 12) ≠ 0 := by
    intro j hj _ hchk
    have hm : 0 < eCell j 6 + 12 := by omega
    have hBA : dAct j 6 ≤ dInact6Formula j := by
      rw [← dInact_6_all_k j hj]
      exact Nat.le_of_lt (N1a_strict_two_valued 6 j (by decide) hj)
    have hne : (12 * dInact6Formula j) % (eCell j 6 + 12) ≠ (12 * dAct j 6) % (eCell j 6 + 12) := by
      simp only [checkD6ModNeq, Bool.not_eq_true'] at hchk
      rw [dInact6Mod_eq j _ hm, dAct6Mod_eq j _, Nat.mul_mod_mod, Nat.mul_mod_mod] at hchk
      exact (nat_beq_false_iff_h _ _).mp hchk
    exact mul_sub_mod_ne_zero_of_mul_mod_ne 12 (dInact6Formula j) (dAct j 6) (eCell j 6 + 12) hBA hne
  have h15 := D6_non_integer_k1_to_5
  by_cases h1 : k = 1
  · subst h1; exact helper 1 (by decide) (by decide) (by revert h15; cases checkD6ModNeq 1 <;> simp)
  · by_cases h2 : k = 2
    · subst h2; exact helper 2 (by decide) (by decide) (by revert h15; cases checkD6ModNeq 2 <;> simp)
    · by_cases h3 : k = 3
      · subst h3; exact helper 3 (by decide) (by decide) (by revert h15; cases checkD6ModNeq 3 <;> simp)
      · by_cases h4 : k = 4
        · subst h4; exact helper 4 (by decide) (by decide) (by revert h15; cases checkD6ModNeq 4 <;> simp)
        · have hk5 : 5 ≤ k := by omega
          have hst := N1a_n6_stabilizes k hk5
          have h5nz := helper 5 (by decide) (by decide) (by revert h15; cases checkD6ModNeq 5 <;> simp)
          simpa [hst.1, hst.2.1, hst.2.2] using h5nz

/-! ### Exact `n = 7` Corona Polynomial (`267` Terms), `D_7(k) ∉ ℤ` (`k ≥ 1`), & Exact Remainders -/

def dInact7TermsRaw : List (Nat × Nat × Nat × Nat) := [
  (1, 0, 0, 35), (35, 0, 1, 34), (525, 0, 2, 33), (4445, 0, 3, 32),
  (23555, 0, 4, 31), (81942, 0, 5, 30), (191170, 0, 6, 29), (300855, 0, 7, 28),
  (317730, 0, 8, 27), (221865, 0, 9, 26), (100296, 0, 10, 25), (29295, 0, 11, 24),
  (5950, 0, 12, 23), (910, 0, 13, 22), (105, 0, 14, 21), (7, 0, 15, 20),
  (21, 1, 0, 30), (420, 1, 1, 29), (105, 1, 1, 30), (3360, 1, 2, 28),
  (2100, 1, 2, 29), (210, 1, 2, 30), (13860, 1, 3, 27), (16800, 1, 3, 28),
  (4200, 1, 3, 29), (210, 1, 3, 30), (31710, 1, 4, 26), (69300, 1, 4, 27),
  (33600, 1, 4, 28), (4200, 1, 4, 29), (105, 1, 4, 30), (40404, 1, 5, 25),
  (158550, 1, 5, 26), (138600, 1, 5, 27), (33600, 1, 5, 28), (2100, 1, 5, 29),
  (21, 1, 5, 30), (27720, 1, 6, 24), (202020, 1, 6, 25), (317100, 1, 6, 26),
  (138600, 1, 6, 27), (16800, 1, 6, 28), (420, 1, 6, 29), (10080, 1, 7, 23),
  (138600, 1, 7, 24), (404040, 1, 7, 25), (317100, 1, 7, 26), (69300, 1, 7, 27),
  (3360, 1, 7, 28), (2415, 1, 8, 22), (50400, 1, 8, 23), (277200, 1, 8, 24),
  (404040, 1, 8, 25), (158550, 1, 8, 26), (13860, 1, 8, 27), (420, 1, 9, 21),
  (12075, 1, 9, 22), (100800, 1, 9, 23), (277200, 1, 9, 24), (202020, 1, 9, 25),
  (31710, 1, 9, 26), (42, 1, 10, 20), (2100, 1, 10, 21), (24150, 1, 10, 22),
  (100800, 1, 10, 23), (138600, 1, 10, 24), (40404, 1, 10, 25), (210, 1, 11, 20),
  (4200, 1, 11, 21), (24150, 1, 11, 22), (50400, 1, 11, 23), (27720, 1, 11, 24),
  (420, 1, 12, 20), (4200, 1, 12, 21), (12075, 1, 12, 22), (10080, 1, 12, 23),
  (420, 1, 13, 20), (2100, 1, 13, 21), (2415, 1, 13, 22), (210, 1, 14, 20),
  (420, 1, 14, 21), (42, 1, 15, 20), (105, 2, 0, 26), (1050, 2, 1, 25),
  (945, 2, 1, 26), (3465, 2, 2, 24), (9450, 2, 2, 25), (3780, 2, 2, 26),
  (4410, 2, 3, 23), (31185, 2, 3, 24), (37800, 2, 3, 25), (8820, 2, 3, 26),
  (2100, 2, 4, 22), (39690, 2, 4, 23), (124740, 2, 4, 24), (88200, 2, 4, 25),
  (13230, 2, 4, 26), (630, 2, 5, 21), (18900, 2, 5, 22), (158760, 2, 5, 23),
  (291060, 2, 5, 24), (132300, 2, 5, 25), (13230, 2, 5, 26), (105, 2, 6, 20),
  (5670, 2, 6, 21), (75600, 2, 6, 22), (370440, 2, 6, 23), (436590, 2, 6, 24),
  (132300, 2, 6, 25), (8820, 2, 6, 26), (945, 2, 7, 20), (22680, 2, 7, 21),
  (176400, 2, 7, 22), (555660, 2, 7, 23), (436590, 2, 7, 24), (88200, 2, 7, 25),
  (3780, 2, 7, 26), (3780, 2, 8, 20), (52920, 2, 8, 21), (264600, 2, 8, 22),
  (555660, 2, 8, 23), (291060, 2, 8, 24), (37800, 2, 8, 25), (945, 2, 8, 26),
  (8820, 2, 9, 20), (79380, 2, 9, 21), (264600, 2, 9, 22), (370440, 2, 9, 23),
  (124740, 2, 9, 24), (9450, 2, 9, 25), (105, 2, 9, 26), (13230, 2, 10, 20),
  (79380, 2, 10, 21), (176400, 2, 10, 22), (158760, 2, 10, 23), (31185, 2, 10, 24),
  (1050, 2, 10, 25), (13230, 2, 11, 20), (52920, 2, 11, 21), (75600, 2, 11, 22),
  (39690, 2, 11, 23), (3465, 2, 11, 24), (8820, 2, 12, 20), (22680, 2, 12, 21),
  (18900, 2, 12, 22), (4410, 2, 12, 23), (3780, 2, 13, 20), (5670, 2, 13, 21),
  (2100, 2, 13, 22), (945, 2, 14, 20), (630, 2, 14, 21), (105, 2, 15, 20),
  (35, 3, 0, 22), (140, 3, 0, 23), (1015, 3, 1, 22), (1680, 3, 1, 23),
  (420, 3, 2, 21), (9450, 3, 2, 22), (9240, 3, 2, 23), (140, 3, 3, 20),
  (5040, 3, 3, 21), (46970, 3, 3, 22), (30800, 3, 3, 23), (1680, 3, 4, 20),
  (27720, 3, 4, 21), (148225, 3, 4, 22), (69300, 3, 4, 23), (9240, 3, 5, 20),
  (92400, 3, 5, 21), (322245, 3, 5, 22), (110880, 3, 5, 23), (30800, 3, 6, 20),
  (207900, 3, 6, 21), (503580, 3, 6, 22), (129360, 3, 6, 23), (69300, 3, 7, 20),
  (332640, 3, 7, 21), (577500, 3, 7, 22), (110880, 3, 7, 23), (110880, 3, 8, 20),
  (388080, 3, 8, 21), (488565, 3, 8, 22), (69300, 3, 8, 23), (129360, 3, 9, 20),
  (332640, 3, 9, 21), (302225, 3, 9, 22), (30800, 3, 9, 23), (110880, 3, 10, 20),
  (207900, 3, 10, 21), (133210, 3, 10, 22), (9240, 3, 10, 23), (69300, 3, 11, 20),
  (92400, 3, 11, 21), (39690, 3, 11, 22), (1680, 3, 11, 23), (30800, 3, 12, 20),
  (27720, 3, 12, 21), (7175, 3, 12, 22), (140, 3, 12, 23), (9240, 3, 13, 20),
  (5040, 3, 13, 21), (595, 3, 13, 22), (1680, 3, 14, 20), (420, 3, 14, 21),
  (140, 3, 15, 20), (105, 4, 0, 21), (105, 4, 1, 20), (1470, 4, 1, 21),
  (1470, 4, 2, 20), (9555, 4, 2, 21), (9555, 4, 3, 20), (38220, 4, 3, 21),
  (38220, 4, 4, 20), (105105, 4, 4, 21), (105105, 4, 5, 20), (210210, 4, 5, 21),
  (210210, 4, 6, 20), (315315, 4, 6, 21), (315315, 4, 7, 20), (360360, 4, 7, 21),
  (360360, 4, 8, 20), (315315, 4, 8, 21), (315315, 4, 9, 20), (210210, 4, 9, 21),
  (210210, 4, 10, 20), (105105, 4, 10, 21), (105105, 4, 11, 20), (38220, 4, 11, 21),
  (38220, 4, 12, 20), (9555, 4, 12, 21), (9555, 4, 13, 20), (1470, 4, 13, 21),
  (1470, 4, 14, 20), (105, 4, 14, 21), (105, 4, 15, 20), (42, 5, 0, 20),
  (630, 5, 1, 20), (4410, 5, 2, 20), (19110, 5, 3, 20), (57330, 5, 4, 20),
  (126126, 5, 5, 20), (210210, 5, 6, 20), (270270, 5, 7, 20), (270270, 5, 8, 20),
  (210210, 5, 9, 20), (126126, 5, 10, 20), (57330, 5, 11, 20), (19110, 5, 12, 20),
  (4410, 5, 13, 20), (630, 5, 14, 20), (42, 5, 15, 20), (7, 6, 0, 20),
  (105, 6, 1, 20), (735, 6, 2, 20), (3185, 6, 3, 20), (9555, 6, 4, 20),
  (21021, 6, 5, 20), (35035, 6, 6, 20), (45045, 6, 7, 20), (45045, 6, 8, 20),
  (35035, 6, 9, 20), (21021, 6, 10, 20), (9555, 6, 11, 20), (3185, 6, 12, 20),
  (735, 6, 13, 20), (105, 6, 14, 20), (7, 6, 15, 20)
]

def dInact7Terms : List (Nat × Nat × Nat × Nat × Nat) :=
  dInact7TermsRaw.map fun (c, r5, p4, q4) => (c, r5, 21 - r5, p4, q4)

set_option maxRecDepth 4096 in
theorem dInact7Terms_count : dInact7Terms.length = 267 := by decide

set_option maxRecDepth 4096 in
theorem dInact7Terms_coeff_sum :
    listSum (dInact7Terms.map fun (c, _, _, _, _) => c) = 22021982 := by decide

def dInact7Formula (k : Nat) : Nat :=
  evalMono4List (aBlock k 2 - 1) (aBlock k 5) (aBlock k 3 - 1) (aBlock k 4) dInact7Terms

def dInact7Mod (k m : Nat) : Nat :=
  let w5 := (aBlockMod k 2 m + m - 1) % m
  let a5 := aBlockMod k 5 m
  let w4 := (aBlockMod k 3 m + m - 1) % m
  let a4 := aBlockMod k 4 m
  evalMono4ListMod w5 a5 w4 a4 m dInact7Terms

theorem dInact7Mod_eq (k m : Nat) (hm : 0 < m) :
    dInact7Mod k m = (dInact7Formula k) % m := by
  unfold dInact7Mod dInact7Formula
  dsimp only
  have hw5 : (aBlockMod k 2 m + m - 1) % m = (aBlock k 2 - 1) % m := by
    rw [aBlockMod_eq]; exact sub_one_mod_eq (aBlock k 2) m (aBlock_pos k 2) hm
  have ha5 : aBlockMod k 5 m = (aBlock k 5) % m := aBlockMod_eq k 5 m
  have hw4 : (aBlockMod k 3 m + m - 1) % m = (aBlock k 3 - 1) % m := by
    rw [aBlockMod_eq]; exact sub_one_mod_eq (aBlock k 3) m (aBlock_pos k 3) hm
  have ha4 : aBlockMod k 4 m = (aBlock k 4) % m := aBlockMod_eq k 4 m
  rw [hw5, ha5, hw4, ha4]
  exact evalMono4ListMod_eq _ _ _ _ m dInact7Terms

def dAct7Mod (k m : Nat) : Nat :=
  let r5 := natPowMod (aBlockMod k 5 m) 15 m
  let r4 := natPowMod (aBlockMod k 4 m) 20 m
  let r3 := natPowMod (aBlockMod k 3 m) 15 m
  let r2 := natPowMod (aBlockMod k 2 m) 6 m
  (((r5 * r4) % m * r3) % m * r2) % m

theorem dAct_7_formula (k : Nat) :
    dAct k 7 = aBlock k 5 ^ 15 * aBlock k 4 ^ 20 * aBlock k 3 ^ 15 * aBlock k 2 ^ 6 := by
  unfold dAct
  have hns : ¬ (7 ≤ 3) := by decide
  rw [ite_eq_right hns]
  have hsub : 7 - 3 = 4 := rfl
  rw [hsub]
  have hc2 : natChoose 6 2 = 15 := by decide
  have hc3 : natChoose 6 3 = 20 := by decide
  have hc4 : natChoose 6 4 = 15 := by decide
  have hc5 : natChoose 6 5 = 6 := by decide
  dsimp only [prodRange]
  have h72 : 7 - 2 = 5 := rfl
  have h73 : 7 - (1 + 2) = 4 := rfl
  have h74 : 7 - (1 + (1 + 2)) = 3 := rfl
  have h75 : 7 - (1 + (1 + (1 + 2))) = 2 := rfl
  rw [hc2, hc3, hc4, hc5, Nat.mul_one, h72, h73, h74, h75]
  ac_rfl

theorem dAct7Mod_eq (k m : Nat) : dAct7Mod k m = (dAct k 7) % m := by
  rw [dAct_7_formula, dAct7Mod, aBlockMod_eq, aBlockMod_eq, aBlockMod_eq, aBlockMod_eq,
      natPowMod_mod_base, natPowMod_mod_base, natPowMod_mod_base, natPowMod_mod_base]
  simp only [Nat.mul_mod, Nat.mod_mod]

private theorem aBlock_3_le_4 (k : Nat) : aBlock k 3 ≤ aBlock k 4 := by
  by_cases h0 : k = 0
  · subst h0; decide
  · by_cases h1 : k = 1
    · subst h1; decide
    · by_cases h2 : k = 2
      · subst h2; decide
      · by_cases h3 : k = 3
        · subst h3; decide
        · have hk4 : 4 ≤ k := by omega
          rw [aBlock_stabilizes k 3 (by omega), aBlock_stabilizes k 4 hk4]
          decide

private theorem aBlock_2_le_5 (k : Nat) : aBlock k 2 ≤ aBlock k 5 := by
  by_cases h0 : k = 0
  · subst h0; decide
  · by_cases h1 : k = 1
    · subst h1; decide
    · by_cases h2 : k = 2
      · subst h2; decide
      · by_cases h3 : k = 3
        · subst h3; decide
        · by_cases h4 : k = 4
          · subst h4; decide
          · have hk5 : 5 ≤ k := by omega
            rw [aBlock_stabilizes k 2 (by omega), aBlock_stabilizes k 5 hk5]
            decide

/-- Leading term `(1, 0, 21, 0, 35)` in `dInact7Terms` dominates `dAct k 7` for ALL `k : Nat`. -/
theorem dAct_7_le_dInact7Formula (k : Nat) : dAct k 7 ≤ dInact7Formula k := by
  rw [dAct_7_formula]
  have hhd : (aBlock k 5) ^ 21 * (aBlock k 4) ^ 35 ≤ dInact7Formula k := by
    have hcons : dInact7Terms = (1, 0, 21, 0, 35) :: dInact7Terms.tail := by
      unfold dInact7Terms dInact7TermsRaw; rfl
    unfold dInact7Formula
    rw [hcons, evalMono4List, evalMono4]
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    exact Nat.le_add_right _ _
  have h34 : (aBlock k 3) ^ 15 ≤ (aBlock k 4) ^ 15 := Nat.pow_le_pow_left (aBlock_3_le_4 k) 15
  have h25 : (aBlock k 2) ^ 6 ≤ (aBlock k 5) ^ 6 := Nat.pow_le_pow_left (aBlock_2_le_5 k) 6
  have h12 : aBlock k 5 ^ 15 * aBlock k 4 ^ 20 * aBlock k 3 ^ 15 * aBlock k 2 ^ 6 ≤
      (aBlock k 5 ^ 15 * aBlock k 5 ^ 6) * (aBlock k 4 ^ 20 * aBlock k 4 ^ 15) := by
    calc aBlock k 5 ^ 15 * aBlock k 4 ^ 20 * aBlock k 3 ^ 15 * aBlock k 2 ^ 6
      _ = (aBlock k 5 ^ 15 * aBlock k 2 ^ 6) * (aBlock k 4 ^ 20 * aBlock k 3 ^ 15) := by ac_rfl
      _ ≤ (aBlock k 5 ^ 15 * aBlock k 5 ^ 6) * (aBlock k 4 ^ 20 * aBlock k 4 ^ 15) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h25) (Nat.mul_le_mul_left _ h34)
  have he1 : (aBlock k 5) ^ 21 = (aBlock k 5) ^ 15 * (aBlock k 5) ^ 6 := by rw [← Nat.pow_add]
  have he2 : (aBlock k 4) ^ 35 = (aBlock k 4) ^ 20 * (aBlock k 4) ^ 15 := by rw [← Nat.pow_add]
  rw [← he1, ← he2] at h12
  exact Nat.le_trans h12 hhd

def rem7Last6 (k : Nat) : Nat :=
  let m := eCell k 7 + 14
  let rA := (14 * dInact7Mod k m) % m
  let rB := (14 * dAct7Mod k m) % m
  (if rB ≤ rA then rA - rB else m + rA - rB) % 1000000

theorem rem7Last6_eq (k : Nat) :
    rem7Last6 k = ((14 * (dInact7Formula k - dAct k 7)) % (eCell k 7 + 14)) % 1000000 := by
  have hm : 0 < eCell k 7 + 14 := by omega
  have hBA := dAct_7_le_dInact7Formula k
  have hrA : (14 * dInact7Mod k (eCell k 7 + 14)) % (eCell k 7 + 14) =
      (14 * dInact7Formula k) % (eCell k 7 + 14) := by
    rw [dInact7Mod_eq k _ hm, Nat.mul_mod_mod]
  have hrB : (14 * dAct7Mod k (eCell k 7 + 14)) % (eCell k 7 + 14) =
      (14 * dAct k 7) % (eCell k 7 + 14) := by
    rw [dAct7Mod_eq k _, Nat.mul_mod_mod]
  unfold rem7Last6
  dsimp only
  rw [hrA, hrB, ← mul_sub_mod_eq 14 (dInact7Formula k) (dAct k 7) (eCell k 7 + 14) hBA hm]

private def checkD7ModNeq (k : Nat) : Bool :=
  let m := eCell k 7 + 14
  !((14 * dInact7Mod k m) % m == (14 * dAct7Mod k m) % m)

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4096 in
theorem D7_non_integer_k1_to_6 :
    [checkD7ModNeq 1, checkD7ModNeq 2, checkD7ModNeq 3, checkD7ModNeq 4, checkD7ModNeq 5, checkD7ModNeq 6] =
      [true, true, true, true, true, true] := by decide

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4096 in
theorem D7_remainders_last6_exact :
    [rem7Last6 1, rem7Last6 2, rem7Last6 3, rem7Last6 4, rem7Last6 5, rem7Last6 6] =
      [165918, 62918, 73468, 354003, 47176, 56652] := by decide

theorem N1a_n7_stabilizes (k : Nat) (hk : 6 ≤ k) :
    eCell k 7 = eCell 6 7 ∧ dInact7Formula k = dInact7Formula 6 ∧ dAct k 7 = dAct 6 7 := by
  refine ⟨eCell_stabilizes k 7 (by decide) (by omega), ?_, ?_⟩
  · have h2 : aBlock k 2 = aBlock 6 2 := by
      rw [aBlock_stabilizes k 2 (by omega), aBlock_stabilizes 6 2 (by decide)]
    have h3 : aBlock k 3 = aBlock 6 3 := by
      rw [aBlock_stabilizes k 3 (by omega), aBlock_stabilizes 6 3 (by decide)]
    have h4 : aBlock k 4 = aBlock 6 4 := by
      rw [aBlock_stabilizes k 4 (by omega), aBlock_stabilizes 6 4 (by decide)]
    have h5 : aBlock k 5 = aBlock 6 5 := by
      rw [aBlock_stabilizes k 5 (by omega), aBlock_stabilizes 6 5 (by decide)]
    simp only [dInact7Formula, h2, h3, h4, h5]
  · rw [dAct_stabilizes k 7 (by decide) (by omega), dAct_stabilizes 6 7 (by decide) (by decide)]

/-- `D_7(k) ∉ ℤ` for ALL `k ≥ 1` on the 267-term corona polynomial `dInact7Formula`. -/
theorem D7_non_integer_all_k (k : Nat) (hk : 1 ≤ k) :
    (14 * (dInact7Formula k - dAct k 7)) % (eCell k 7 + 14) ≠ 0 := by
  have helper : ∀ j, 1 ≤ j → j ≤ 6 → checkD7ModNeq j = true →
      (14 * (dInact7Formula j - dAct j 7)) % (eCell j 7 + 14) ≠ 0 := by
    intro j _ _ hchk
    have hm : 0 < eCell j 7 + 14 := by omega
    have hBA := dAct_7_le_dInact7Formula j
    have hne : (14 * dInact7Formula j) % (eCell j 7 + 14) ≠ (14 * dAct j 7) % (eCell j 7 + 14) := by
      simp only [checkD7ModNeq, Bool.not_eq_true'] at hchk
      rw [dInact7Mod_eq j _ hm, dAct7Mod_eq j _, Nat.mul_mod_mod, Nat.mul_mod_mod] at hchk
      exact (nat_beq_false_iff_h _ _).mp hchk
    exact mul_sub_mod_ne_zero_of_mul_mod_ne 14 (dInact7Formula j) (dAct j 7) (eCell j 7 + 14) hBA hne
  have h16 := D7_non_integer_k1_to_6
  by_cases h1 : k = 1
  · subst h1; exact helper 1 (by decide) (by decide) (by revert h16; cases checkD7ModNeq 1 <;> simp)
  · by_cases h2 : k = 2
    · subst h2; exact helper 2 (by decide) (by decide) (by revert h16; cases checkD7ModNeq 2 <;> simp)
    · by_cases h3 : k = 3
      · subst h3; exact helper 3 (by decide) (by decide) (by revert h16; cases checkD7ModNeq 3 <;> simp)
      · by_cases h4 : k = 4
        · subst h4; exact helper 4 (by decide) (by decide) (by revert h16; cases checkD7ModNeq 4 <;> simp)
        · by_cases h5 : k = 5
          · subst h5; exact helper 5 (by decide) (by decide) (by revert h16; cases checkD7ModNeq 5 <;> simp)
          · have hk6 : 6 ≤ k := by omega
            have hst := N1a_n7_stabilizes k hk6
            have h6nz := helper 6 (by decide) (by decide) (by revert h16; cases checkD7ModNeq 6 <;> simp)
            simpa [hst.1, hst.2.1, hst.2.2] using h6nz

/-! ### Unconditional Non-Divisibility `¬ (lawN k n ∣ Z_Cover n k)` (`n = 4, 5, 6`, ALL `k ≥ 1`) -/

private theorem not_dvd_of_mod_ne_zero (a b : Nat) (h : b % a ≠ 0) : ¬ (a ∣ b) := by
  intro hdvd
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

theorem D4_not_dvd_all_k (k : Nat) (hk : 1 ≤ k) : ¬ (lawN k 4 ∣ Z_Cover 4 k) := by
  rw [Dn_divisibility_iff 4 k (by decide) hk, dInact_4_all_k k hk]
  exact not_dvd_of_mod_ne_zero _ _ (D4_non_integer_all_k k hk)

theorem D5_not_dvd_all_k (k : Nat) (hk : 1 ≤ k) : ¬ (lawN k 5 ∣ Z_Cover 5 k) := by
  rw [Dn_divisibility_iff 5 k (by decide) hk, N1b_petersen_corona_all_k k]
  exact not_dvd_of_mod_ne_zero _ _ (D5_non_integer_all_k k hk)

theorem D6_not_dvd_all_k (k : Nat) (hk : 1 ≤ k) : ¬ (lawN k 6 ∣ Z_Cover 6 k) := by
  rw [Dn_divisibility_iff 6 k (by decide) hk]
  exact not_dvd_of_mod_ne_zero _ _ (D6_non_integer_all_k k hk)

end OddCarrier
