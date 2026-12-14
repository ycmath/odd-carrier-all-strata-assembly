/-
Series #15 (odd-carrier-all-strata-assembly) — Stage 2.1a:
Finite flat odd carrier M_k (|M_k| = 2k + 3, |R| = 2k + 1), involution P,
flat meet/join, and the W′ two-point invariant V (reusing the Series #14 v1.0.2
core definition without Mathlib).
-/
set_option autoImplicit false

namespace OddCarrier

/-- Odd flat carrier `M_k` with `2k + 3` elements: `⊥`, `⊤`, fixed atom `e`,
and `2k` non-fixed atoms `atom i false = r_i`, `atom i true = P r_i`. -/
inductive M (k : Nat) where
  | bot  : M k
  | top  : M k
  | e    : M k
  | atom : Fin k → Bool → M k
  deriving DecidableEq, Repr

namespace M
variable {k : Nat}

/-- Involution `P` (`r_i ↔ P r_i`), fixing `⊥`, `⊤`, `e`. -/
def P : M k → M k
  | atom i s => atom i (!s)
  | x => x

/-- Flat meet on `M_k`. -/
def meet : M k → M k → M k
  | bot, _ => bot
  | top, y => y
  | e, bot => bot
  | e, top => e
  | e, e => e
  | e, atom _ _ => bot
  | atom _ _, bot => bot
  | atom i s, top => atom i s
  | atom _ _, e => bot
  | atom i s, atom j t => if i = j ∧ s = t then atom i s else bot

/-- Flat join on `M_k`. -/
def join : M k → M k → M k
  | top, _ => top
  | bot, y => y
  | e, top => top
  | e, bot => e
  | e, e => e
  | e, atom _ _ => top
  | atom _ _, top => top
  | atom i s, bot => atom i s
  | atom _ _, e => top
  | atom i s, atom j t => if i = j ∧ s = t then atom i s else top

/-- Membership in `A_nf` (non-fixed atoms). -/
def isAnf : M k → Bool
  | atom _ _ => true
  | _ => false

/-- Membership in `R = A_nf ∪ {e}`. -/
def isR : M k → Bool
  | atom _ _ => true
  | e => true
  | _ => false

/-! ### Elementary lattice, involution, and flatness laws -/

theorem meet_top (x : M k) : M.meet x .top = x := by cases x <;> rfl
theorem top_meet (x : M k) : M.meet .top x = x := by cases x <;> rfl
theorem meet_bot (x : M k) : M.meet x .bot = .bot := by cases x <;> rfl
theorem bot_meet (x : M k) : M.meet .bot x = .bot := by cases x <;> rfl
theorem join_bot (x : M k) : M.join x .bot = x := by cases x <;> rfl
theorem bot_join (x : M k) : M.join .bot x = x := by cases x <;> rfl
theorem join_top (x : M k) : M.join x .top = .top := by cases x <;> rfl
theorem top_join (x : M k) : M.join .top x = .top := by cases x <;> rfl

theorem meet_idem (x : M k) : M.meet x x = x := by
  cases x <;> simp [M.meet]

theorem join_idem (x : M k) : M.join x x = x := by
  cases x <;> simp [M.join]

theorem meet_comm (x y : M k) : M.meet x y = M.meet y x := by
  cases x <;> cases y <;> simp [M.meet] <;> (repeat' split) <;> simp_all

theorem join_comm (x y : M k) : M.join x y = M.join y x := by
  cases x <;> cases y <;> simp [M.join] <;> (repeat' split) <;> simp_all

theorem meet_assoc (x y z : M k) : M.meet (M.meet x y) z = M.meet x (M.meet y z) := by
  rcases x with _ | _ | _ | ⟨i1, s1⟩ <;> rcases y with _ | _ | _ | ⟨i2, s2⟩ <;>
    rcases z with _ | _ | _ | ⟨i3, s3⟩ <;>
    (try cases s1) <;> (try cases s2) <;> (try cases s3) <;>
    (try by_cases h12 : i1 = i2) <;> (try by_cases h23 : i2 = i3) <;>
    (try by_cases h13 : i1 = i3) <;> simp_all [M.meet]

theorem join_assoc (x y z : M k) : M.join (M.join x y) z = M.join x (M.join y z) := by
  rcases x with _ | _ | _ | ⟨i1, s1⟩ <;> rcases y with _ | _ | _ | ⟨i2, s2⟩ <;>
    rcases z with _ | _ | _ | ⟨i3, s3⟩ <;>
    (try cases s1) <;> (try cases s2) <;> (try cases s3) <;>
    (try by_cases h12 : i1 = i2) <;> (try by_cases h23 : i2 = i3) <;>
    (try by_cases h13 : i1 = i3) <;> simp_all [M.join]

theorem absorb_meet_join (x y : M k) : M.meet x (M.join x y) = x := by
  rcases x with _ | _ | _ | ⟨i1, s1⟩ <;> rcases y with _ | _ | _ | ⟨i2, s2⟩ <;>
    (try cases s1) <;> (try cases s2) <;> (try by_cases h12 : i1 = i2) <;>
    simp_all [M.meet, M.join]

theorem absorb_join_meet (x y : M k) : M.join x (M.meet x y) = x := by
  rcases x with _ | _ | _ | ⟨i1, s1⟩ <;> rcases y with _ | _ | _ | ⟨i2, s2⟩ <;>
    (try cases s1) <;> (try cases s2) <;> (try by_cases h12 : i1 = i2) <;>
    simp_all [M.meet, M.join]

theorem P_invol (x : M k) : M.P (M.P x) = x := by
  cases x <;> simp [M.P]

theorem P_meet (x y : M k) : M.P (M.meet x y) = M.meet (M.P x) (M.P y) := by
  cases x <;> cases y <;> simp [M.P, M.meet] <;> (repeat' split) <;> simp_all

theorem P_join (x y : M k) : M.P (M.join x y) = M.join (M.P x) (M.P y) := by
  cases x <;> cases y <;> simp [M.P, M.join] <;> (repeat' split) <;> simp_all

theorem P_fixes_e : M.P (.e : M k) = .e := rfl
theorem P_moves_atoms (i : Fin k) (s : Bool) : M.P (.atom i s) ≠ .atom i s := by
  simp [M.P]

theorem isAnf_P (x : M k) : isAnf (M.P x) = isAnf x := by
  cases x <;> rfl

theorem isR_P (x : M k) : isR (M.P x) = isR x := by
  cases x <;> rfl

theorem isR_iff (x : M k) : isR x = true ↔ x = .e ∨ isAnf x = true := by
  cases x <;> simp [isR, isAnf]

theorem isR_of_isAnf {x : M k} (h : isAnf x = true) : isR x = true := by
  cases x <;> simp_all [isAnf, isR]

theorem flat_atoms (x y : M k) (hx : isR x = true) (hy : isR y = true) (hne : x ≠ y) :
    M.meet x y = .bot ∧ M.join x y = .top := by
  cases x <;> cases y <;> simp_all [isR, M.meet, M.join] <;> (repeat' split) <;> simp_all

theorem meet_eq_cases (x y : M k) :
    M.meet x y = .bot ∨ M.meet x y = x ∨ M.meet x y = y := by
  cases x <;> cases y <;> try (simp [M.meet]; done)
  case atom.atom i s j t =>
    dsimp [M.meet]
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

theorem join_eq_cases (x y : M k) :
    M.join x y = .top ∨ M.join x y = x ∨ M.join x y = y := by
  cases x <;> cases y <;> try (simp [M.join]; done)
  case atom.atom i s j t =>
    dsimp [M.join]
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

end M

open M

section WPrimeInvariant
variable {k : Nat}

/-- Componentwise operations on `M_k²`. -/
def meet2 (p q : M k × M k) : M k × M k := (M.meet p.1 q.1, M.meet p.2 q.2)
def join2 (p q : M k × M k) : M k × M k := (M.join p.1 q.1, M.join p.2 q.2)
def P2 (p : M k × M k) : M k × M k := (M.P p.1, M.P p.2)

/-- The `W′` two-point invariant `V ⊆ M_k²`. -/
def InV (p : M k × M k) : Prop :=
  (isAnf p.1 = true → p.2 = .e) ∧ (isAnf p.2 = true → p.1 = .e) ∧
  p ≠ (.bot, .top) ∧ p ≠ (.top, .bot)

instance instDecInV (p : M k × M k) : Decidable (InV p) := by
  unfold InV; exact inferInstance

theorem InV_P (p : M k × M k) (hp : InV p) : InV (P2 p) := by
  obtain ⟨u, v⟩ := p
  cases u <;> cases v <;> simp_all [InV, P2, M.P, isAnf]

theorem InV_meet (p q : M k × M k) (hp : InV p) (hq : InV q) : InV (meet2 p q) := by
  obtain ⟨u, v⟩ := p
  obtain ⟨u', v'⟩ := q
  cases u <;> cases v <;> cases u' <;> cases v' <;>
    simp_all [InV, meet2, M.meet, isAnf] <;>
    (repeat' split) <;> simp_all [isAnf]

theorem InV_join (p q : M k × M k) (hp : InV p) (hq : InV q) : InV (join2 p q) := by
  obtain ⟨u, v⟩ := p
  obtain ⟨u', v'⟩ := q
  cases u <;> cases v <;> cases u' <;> cases v' <;>
    simp_all [InV, join2, M.join, isAnf] <;>
    (repeat' split) <;> simp_all [isAnf]

/-- Generator region `({e} × A_nf) ∪ (A_nf × {e}) ∪ {(e, e)}`. -/
def GenRegion (p : M k × M k) : Prop :=
  (p.1 = .e ∧ isAnf p.2 = true) ∨ (isAnf p.1 = true ∧ p.2 = .e) ∨ p = (.e, .e)

/-- Subalgebra of `M_k²` generated by `S` under componentwise `∧, ∨, P`. -/
inductive Gen (S : M k × M k → Prop) : M k × M k → Prop where
  | base {p} : S p → Gen S p
  | meet {p q} : Gen S p → Gen S q → Gen S (meet2 p q)
  | join {p q} : Gen S p → Gen S q → Gen S (join2 p q)
  | inv  {p} : Gen S p → Gen S (P2 p)

theorem GenRegion_InV (p : M k × M k) (h : GenRegion p) : InV p := by
  obtain ⟨u, v⟩ := p
  cases u <;> cases v <;> simp_all [GenRegion, InV, isAnf]

theorem Wprime_sub_V (S : M k × M k → Prop) (hS : ∀ p, S p → GenRegion p) :
    ∀ p, Gen S p → InV p := by
  intro p h
  induction h with
  | base hs => exact GenRegion_InV _ (hS _ hs)
  | meet _ _ ih1 ih2 => exact InV_meet _ _ ih1 ih2
  | join _ _ ih1 ih2 => exact InV_join _ _ ih1 ih2
  | inv _ ih => exact InV_P _ ih

theorem Wprime_avoids_AxA (S : M k × M k → Prop) (hS : ∀ p, S p → GenRegion p)
    (p : M k × M k) (h : Gen S p) : ¬ (isAnf p.1 = true ∧ isAnf p.2 = true) := by
  have hv := Wprime_sub_V S hS p h
  obtain ⟨u, v⟩ := p
  cases u <;> cases v <;> simp_all [InV, isAnf]

theorem Wprime_RxR (S : M k × M k → Prop) (hS : ∀ p, S p → GenRegion p)
    (p : M k × M k) (h : Gen S p) (h1 : isR p.1 = true) (h2 : isR p.2 = true) :
    GenRegion p := by
  have hv := Wprime_sub_V S hS p h
  obtain ⟨u, v⟩ := p
  cases u <;> cases v <;> simp_all [InV, isAnf, isR, GenRegion]

theorem V_sub_Gen (h : 0 < k) (p : M k × M k) (hp : InV p) : Gen (GenRegion (k := k)) p := by
  have ga : Gen (GenRegion (k := k)) (.atom ⟨0, h⟩ false, .e) :=
    Gen.base (by simp [GenRegion, isAnf])
  have gb : Gen (GenRegion (k := k)) (.atom ⟨0, h⟩ true, .e) :=
    Gen.base (by simp [GenRegion, isAnf])
  have ga' : Gen (GenRegion (k := k)) (.e, .atom ⟨0, h⟩ false) :=
    Gen.base (by simp [GenRegion, isAnf])
  have gb' : Gen (GenRegion (k := k)) (.e, .atom ⟨0, h⟩ true) :=
    Gen.base (by simp [GenRegion, isAnf])
  have g_be : Gen (GenRegion (k := k)) (.bot, .e) := by
    have := Gen.meet ga gb; simpa [meet2, M.meet] using this
  have g_te : Gen (GenRegion (k := k)) (.top, .e) := by
    have := Gen.join ga gb; simpa [join2, M.join] using this
  have g_eb : Gen (GenRegion (k := k)) (.e, .bot) := by
    have := Gen.meet ga' gb'; simpa [meet2, M.meet] using this
  have g_et : Gen (GenRegion (k := k)) (.e, .top) := by
    have := Gen.join ga' gb'; simpa [join2, M.join] using this
  have g_bb : Gen (GenRegion (k := k)) (.bot, .bot) := by
    have := Gen.meet g_be g_eb; simpa [meet2, M.meet] using this
  have g_tt : Gen (GenRegion (k := k)) (.top, .top) := by
    have := Gen.join g_te g_et; simpa [join2, M.join] using this
  obtain ⟨u, v⟩ := p
  cases u <;> cases v <;> simp [InV, isAnf] at hp
  all_goals first
    | exact g_bb | exact g_be | exact g_eb
    | exact Gen.base (Or.inr (Or.inr rfl))
    | exact g_et | exact g_te | exact g_tt
    | exact Gen.base (by simp [GenRegion, isAnf])

theorem Gen_full_eq_V (h : 0 < k) (p : M k × M k) : Gen (GenRegion (k := k)) p ↔ InV p :=
  ⟨Wprime_sub_V _ (fun _ hp => hp) p, V_sub_Gen h p⟩

end WPrimeInvariant

end OddCarrier
