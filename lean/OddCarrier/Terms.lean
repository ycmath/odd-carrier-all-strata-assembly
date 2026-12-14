/-
Series #15 (odd-carrier-all-strata-assembly) — Stage 2.1b:
Constant-free clone term grammar `Term n`, nonempty folds `meet1`/`join1`,
origin confinement, carrier automorphisms `Iso k` (with constructive extension
of any injection `Fin b → Fin k` for `b ≤ k`), equivariance, and covering
one-hot necessity via `Wprime_RxR`.
-/
import OddCarrier.WPrime

set_option autoImplicit false

namespace OddCarrier

open M

/-- Constant-free `n`-ary term over `{∧, ∨, P}`. No constants (`⊥`, `⊤`, `e`) exist in the grammar. -/
inductive Term (n : Nat) where
  | var  : Fin n → Term n
  | P    : Term n → Term n
  | meet : Term n → Term n → Term n
  | join : Term n → Term n → Term n
  deriving DecidableEq, Repr

namespace Term

def eval {k n : Nat} (x : Fin n → M k) : Term n → M k
  | var i    => x i
  | P t      => M.P (eval x t)
  | meet a b => M.meet (eval x a) (eval x b)
  | join a b => M.join (eval x a) (eval x b)

def size {n : Nat} : Term n → Nat
  | var _    => 0
  | P t      => 1 + size t
  | meet a b => 1 + size a + size b
  | join a b => 1 + size a + size b

/-- Nonempty meet fold: requires a head term `t` so no nullary `⊤` constant is needed. -/
def meet1 {n : Nat} (t : Term n) (ts : List (Term n)) : Term n :=
  ts.foldl Term.meet t

/-- Nonempty join fold: requires a head term `t` so no nullary `⊥` constant is needed. -/
def join1 {n : Nat} (t : Term n) (ts : List (Term n)) : Term n :=
  ts.foldl Term.join t

section FoldLemmas
variable {k n : Nat} (x : Fin n → M k)

private theorem eval_foldl_meet_bot (acc : Term n) (ts : List (Term n))
    (h : acc.eval x = .bot ∨ ∃ u ∈ ts, u.eval x = .bot) :
    (ts.foldl Term.meet acc).eval x = .bot := by
  induction ts generalizing acc with
  | nil =>
    rcases h with h0 | ⟨u, hu, _⟩
    · exact h0
    · cases hu
  | cons u us ih =>
    apply ih
    rcases h with h0 | ⟨w, hw, hwe⟩
    · left; simp [Term.eval, h0, M.bot_meet]
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hmem
      · left; simp [Term.eval, hwe, M.meet_bot]
      · right; exact ⟨w, hmem, hwe⟩

theorem eval_meet1_eq_bot (t : Term n) (ts : List (Term n))
    (h : t.eval x = .bot ∨ ∃ u ∈ ts, u.eval x = .bot) :
    (meet1 t ts).eval x = .bot :=
  eval_foldl_meet_bot x t ts h

private theorem eval_foldl_meet_top (acc : Term n) (ts : List (Term n))
    (ha : acc.eval x = .top) (hts : ∀ u ∈ ts, u.eval x = .top) :
    (ts.foldl Term.meet acc).eval x = .top := by
  induction ts generalizing acc with
  | nil => exact ha
  | cons u us ih =>
    apply ih
    · have hu := hts u List.mem_cons_self
      simp [Term.eval, ha, hu, M.meet]
    · intro w hw
      exact hts w (List.mem_cons_of_mem _ hw)

theorem eval_meet1_eq_top (t : Term n) (ts : List (Term n))
    (ht : t.eval x = .top) (hts : ∀ u ∈ ts, u.eval x = .top) :
    (meet1 t ts).eval x = .top :=
  eval_foldl_meet_top x t ts ht hts

private theorem eval_foldl_meet_top_or (v : M k) (acc : Term n) (ts : List (Term n))
    (ha : acc.eval x = .top ∨ acc.eval x = v)
    (hts : ∀ u ∈ ts, u.eval x = .top ∨ u.eval x = v)
    (hex : acc.eval x = v ∨ ∃ u ∈ ts, u.eval x = v) :
    (ts.foldl Term.meet acc).eval x = v := by
  induction ts generalizing acc with
  | nil =>
    rcases hex with hv | ⟨u, hu, _⟩
    · exact hv
    · cases hu
  | cons u us ih =>
    have hu := hts u List.mem_cons_self
    have hts' : ∀ w ∈ us, w.eval x = .top ∨ w.eval x = v :=
      fun w hw => hts w (List.mem_cons_of_mem _ hw)
    apply ih
    · rcases ha with ha | ha <;> rcases hu with hu | hu
      · left; simp [Term.eval, ha, hu, M.meet]
      · right; simp [Term.eval, ha, hu, M.top_meet]
      · right; simp [Term.eval, ha, hu, M.meet_top]
      · right; simp [Term.eval, ha, hu, M.meet_idem]
    · exact hts'
    · rcases hex with hv | ⟨w, hw, hwe⟩
      · left
        rcases hu with hu | hu
        · simp [Term.eval, hv, hu, M.meet_top]
        · simp [Term.eval, hv, hu, M.meet_idem]
      · simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · left
          rcases ha with ha | ha
          · simp [Term.eval, ha, hwe, M.top_meet]
          · simp [Term.eval, ha, hwe, M.meet_idem]
        · right; exact ⟨w, hmem, hwe⟩

theorem eval_meet1_eq_of_top_or (v : M k) (t : Term n) (ts : List (Term n))
    (hall : ∀ u ∈ t :: ts, u.eval x = .top ∨ u.eval x = v)
    (hex : ∃ u ∈ t :: ts, u.eval x = v) :
    (meet1 t ts).eval x = v := by
  apply eval_foldl_meet_top_or x v t ts
  · exact hall t List.mem_cons_self
  · intro u hu; exact hall u (List.mem_cons_of_mem _ hu)
  · rcases hex with ⟨u, hu, hue⟩
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hmem
    · left; exact hue
    · right; exact ⟨u, hmem, hue⟩

theorem eval_meet1_eq_e_of_all_e (t : Term n) (ts : List (Term n))
    (hall : ∀ u ∈ t :: ts, u.eval x = .e) :
    (meet1 t ts).eval x = .e :=
  eval_meet1_eq_of_top_or x .e t ts
    (fun u hu => Or.inr (hall u hu))
    ⟨t, List.mem_cons_self, hall t List.mem_cons_self⟩

private theorem eval_foldl_join_top (acc : Term n) (ts : List (Term n))
    (h : acc.eval x = .top ∨ ∃ u ∈ ts, u.eval x = .top) :
    (ts.foldl Term.join acc).eval x = .top := by
  induction ts generalizing acc with
  | nil =>
    rcases h with h0 | ⟨u, hu, _⟩
    · exact h0
    · cases hu
  | cons u us ih =>
    apply ih
    rcases h with h0 | ⟨w, hw, hwe⟩
    · left; simp [Term.eval, h0, M.top_join]
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hmem
      · left; simp [Term.eval, hwe, M.join_top]
      · right; exact ⟨w, hmem, hwe⟩

theorem eval_join1_eq_top (t : Term n) (ts : List (Term n))
    (h : t.eval x = .top ∨ ∃ u ∈ ts, u.eval x = .top) :
    (join1 t ts).eval x = .top :=
  eval_foldl_join_top x t ts h

private theorem eval_foldl_join_bot (acc : Term n) (ts : List (Term n))
    (ha : acc.eval x = .bot) (hts : ∀ u ∈ ts, u.eval x = .bot) :
    (ts.foldl Term.join acc).eval x = .bot := by
  induction ts generalizing acc with
  | nil => exact ha
  | cons u us ih =>
    apply ih
    · have hu := hts u List.mem_cons_self
      simp [Term.eval, ha, hu, M.join]
    · intro w hw
      exact hts w (List.mem_cons_of_mem _ hw)

theorem eval_join1_eq_bot (t : Term n) (ts : List (Term n))
    (ht : t.eval x = .bot) (hts : ∀ u ∈ ts, u.eval x = .bot) :
    (join1 t ts).eval x = .bot :=
  eval_foldl_join_bot x t ts ht hts

private theorem eval_foldl_join_bot_or (v : M k) (acc : Term n) (ts : List (Term n))
    (ha : acc.eval x = .bot ∨ acc.eval x = v)
    (hts : ∀ u ∈ ts, u.eval x = .bot ∨ u.eval x = v)
    (hex : acc.eval x = v ∨ ∃ u ∈ ts, u.eval x = v) :
    (ts.foldl Term.join acc).eval x = v := by
  induction ts generalizing acc with
  | nil =>
    rcases hex with hv | ⟨u, hu, _⟩
    · exact hv
    · cases hu
  | cons u us ih =>
    have hu := hts u List.mem_cons_self
    have hts' : ∀ w ∈ us, w.eval x = .bot ∨ w.eval x = v :=
      fun w hw => hts w (List.mem_cons_of_mem _ hw)
    apply ih
    · rcases ha with ha | ha <;> rcases hu with hu | hu
      · left; simp [Term.eval, ha, hu, M.join]
      · right; simp [Term.eval, ha, hu, M.bot_join]
      · right; simp [Term.eval, ha, hu, M.join_bot]
      · right; simp [Term.eval, ha, hu, M.join_idem]
    · exact hts'
    · rcases hex with hv | ⟨w, hw, hwe⟩
      · left
        rcases hu with hu | hu
        · simp [Term.eval, hv, hu, M.join_bot]
        · simp [Term.eval, hv, hu, M.join_idem]
      · simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · left
          rcases ha with ha | ha
          · simp [Term.eval, ha, hwe, M.bot_join]
          · simp [Term.eval, ha, hwe, M.join_idem]
        · right; exact ⟨w, hmem, hwe⟩

theorem eval_join1_eq_of_bot_or (v : M k) (t : Term n) (ts : List (Term n))
    (hall : ∀ u ∈ t :: ts, u.eval x = .bot ∨ u.eval x = v)
    (hex : ∃ u ∈ t :: ts, u.eval x = v) :
    (join1 t ts).eval x = v := by
  apply eval_foldl_join_bot_or x v t ts
  · exact hall t List.mem_cons_self
  · intro u hu; exact hall u (List.mem_cons_of_mem _ hu)
  · rcases hex with ⟨u, hu, hue⟩
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hmem
    · left; exact hue
    · right; exact ⟨u, hmem, hue⟩

theorem eval_join1_eq_e_of_all_e (t : Term n) (ts : List (Term n))
    (hall : ∀ u ∈ t :: ts, u.eval x = .e) :
    (join1 t ts).eval x = .e :=
  eval_join1_eq_of_bot_or x .e t ts
    (fun u hu => Or.inr (hall u hu))
    ⟨t, List.mem_cons_self, hall t List.mem_cons_self⟩

/-- If all inputs in `t :: ts` lie in `R` and at least one is non-fixed, their meet is `.bot` or non-fixed. -/
private theorem meet_bot_or_anf_of_isR {k : Nat} {a b : M k}
    (ha : a = .bot ∨ isAnf a = true) (hb : isR b = true) :
    M.meet a b = .bot ∨ isAnf (M.meet a b) = true := by
  rcases ha with rfl | ha
  · left; exact M.bot_meet b
  · cases a with
    | bot | top | e => simp [isAnf] at ha
    | atom i1 s1 =>
      cases b with
      | bot | top => simp [isR] at hb
      | e => left; rfl
      | atom i2 s2 =>
        by_cases h12 : i1 = i2 ∧ s1 = s2
        · right; simp [M.meet, h12, isAnf]
        · left; simp [M.meet, h12]

private theorem eval_foldl_meet_bot_or_anf (acc : Term n) (ts : List (Term n))
    (ha : acc.eval x = .bot ∨ isAnf (acc.eval x) = true)
    (hts : ∀ u ∈ ts, isR (u.eval x) = true) :
    (ts.foldl Term.meet acc).eval x = .bot ∨ isAnf ((ts.foldl Term.meet acc).eval x) = true := by
  induction ts generalizing acc with
  | nil => exact ha
  | cons u us ih =>
    apply ih
    · exact meet_bot_or_anf_of_isR ha (hts u List.mem_cons_self)
    · intro w hw; exact hts w (List.mem_cons_of_mem _ hw)

private theorem eval_foldl_meet_pending (acc : Term n) (ts : List (Term n))
    (hacc : acc.eval x = .bot ∨ isAnf (acc.eval x) = true ∨
      (acc.eval x = .e ∧ ∃ w ∈ ts, isAnf (w.eval x) = true))
    (hts : ∀ u ∈ ts, isR (u.eval x) = true) :
    (ts.foldl Term.meet acc).eval x = .bot ∨ isAnf ((ts.foldl Term.meet acc).eval x) = true := by
  induction ts generalizing acc with
  | nil =>
    rcases hacc with h | h | ⟨_, w, hw, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · cases hw
  | cons u us ih =>
    rcases hacc with hb | ha | ⟨he, w, hw, hwa⟩
    · exact eval_foldl_meet_bot_or_anf x (Term.meet acc u) us
        (meet_bot_or_anf_of_isR (Or.inl hb) (hts u List.mem_cons_self))
        (fun z hz => hts z (List.mem_cons_of_mem _ hz))
    · exact eval_foldl_meet_bot_or_anf x (Term.meet acc u) us
        (meet_bot_or_anf_of_isR (Or.inr ha) (hts u List.mem_cons_self))
        (fun z hz => hts z (List.mem_cons_of_mem _ hz))
    · apply ih
      · rcases (M.isR_iff (u.eval x)).mp (hts u List.mem_cons_self) with hue | hua
        · simp only [List.mem_cons] at hw
          rcases hw with rfl | hmem
          · simp [hue, isAnf] at hwa
          · right; right
            refine ⟨by simp [Term.eval, he, hue, M.meet], w, hmem, hwa⟩
        · left
          cases huval : u.eval x with
          | bot | top | e => simp [huval, isAnf] at hua
          | atom _ _ => simp [Term.eval, he, huval, M.meet]
      · intro z hz; exact hts z (List.mem_cons_of_mem _ hz)

theorem eval_meet1_bot_or_anf (t : Term n) (ts : List (Term n))
    (hall : ∀ u ∈ t :: ts, isR (u.eval x) = true)
    (hanf : ∃ u ∈ t :: ts, isAnf (u.eval x) = true) :
    (meet1 t ts).eval x = .bot ∨ isAnf ((meet1 t ts).eval x) = true := by
  rcases hanf with ⟨w, hw, hwa⟩
  simp only [List.mem_cons] at hw
  rcases hw with hwt | hmem
  · exact eval_foldl_meet_pending x t ts (Or.inr (Or.inl (hwt ▸ hwa)))
      (fun u hu => hall u (List.mem_cons_of_mem _ hu))
  · rcases (M.isR_iff (t.eval x)).mp (hall t List.mem_cons_self) with hte | hta
    · exact eval_foldl_meet_pending x t ts (Or.inr (Or.inr ⟨hte, w, hmem, hwa⟩))
        (fun u hu => hall u (List.mem_cons_of_mem _ hu))
    · exact eval_foldl_meet_pending x t ts (Or.inr (Or.inl hta))
        (fun u hu => hall u (List.mem_cons_of_mem _ hu))

theorem eval_congr {k n : Nat} (t : Term n) {x y : Fin n → M k} (h : ∀ i, x i = y i) :
    t.eval x = t.eval y := by
  induction t with
  | var i => exact h i
  | P a ih => simp [eval, ih]
  | meet a b iha ihb => simp [eval, iha, ihb]
  | join a b iha ihb => simp [eval, iha, ihb]

theorem meet_e_eq_bot_of_bot_or_anf {v : M k} (h : v = .bot ∨ isAnf v = true) :
    M.meet .e v = .bot := by
  rcases h with rfl | ha
  · rfl
  · cases v <;> simp_all [isAnf, M.meet]

end FoldLemmas

/-! ### All-`e`, Even Subalgebra Closure, and Origin Confinement -/

def isRVec {k n : Nat} (x : Fin n → M k) : Prop := ∀ i, isR (x i) = true
def isAllE {k n : Nat} (x : Fin n → M k) : Prop := ∀ i, x i = .e

theorem eval_allE {k n : Nat} (t : Term n) {x : Fin n → M k} (hx : isAllE x) :
    t.eval x = .e := by
  induction t with
  | var i => exact hx i
  | P a ih => simp [eval, ih, M.P]
  | meet a b iha ihb => simp [eval, iha, ihb, M.meet]
  | join a b iha ihb => simp [eval, iha, ihb, M.join]

/-- Elements of `M_k \ {e}` (non-fixed atoms plus `⊥, ⊤`) are closed under `P, ∧, ∨`. -/
theorem eval_ne_e_of_inputs_ne_e {k n : Nat} (t : Term n) {x : Fin n → M k}
    (hx : ∀ i, x i ≠ .e) : t.eval x ≠ .e := by
  induction t with
  | var i => exact hx i
  | P a ih =>
    cases h : a.eval x <;> simp_all [eval, M.P]
  | meet a b iha ihb =>
    cases ha : a.eval x <;> cases hb : b.eval x <;> simp_all [eval, M.meet]
    split <;> simp
  | join a b iha ihb =>
    cases ha : a.eval x <;> cases hb : b.eval x <;> simp_all [eval, M.join]
    split <;> simp

/-- Origin confinement (Constraint 1 necessity): every term output is `⊥`, `⊤`,
or a signed input literal `x_i` or `P(x_i)`. -/
theorem eval_origin_confinement {k n : Nat} (t : Term n) (x : Fin n → M k) :
    t.eval x = .bot ∨ t.eval x = .top ∨ ∃ i, t.eval x = x i ∨ t.eval x = M.P (x i) := by
  induction t with
  | var i => exact Or.inr (Or.inr ⟨i, Or.inl rfl⟩)
  | P a ih =>
    rcases ih with hb | ht | ⟨i, h | h⟩
    · left; simp [eval, hb, M.P]
    · right; left; simp [eval, ht, M.P]
    · right; right; exact ⟨i, Or.inr (by simp [eval, h])⟩
    · right; right; exact ⟨i, Or.inl (by simp [eval, h, M.P_invol])⟩
  | meet a b iha ihb =>
    rcases M.meet_eq_cases (a.eval x) (b.eval x) with hm | hm | hm
    · left; simp [eval, hm]
    · simp only [eval, hm]; exact iha
    · simp only [eval, hm]; exact ihb
  | join a b iha ihb =>
    rcases M.join_eq_cases (a.eval x) (b.eval x) with hj | hj | hj
    · right; left; simp [eval, hj]
    · simp only [eval, hj]; exact iha
    · simp only [eval, hj]; exact ihb

theorem eval_isR_origin {k n : Nat} (t : Term n) {x : Fin n → M k}
    (hR : isR (t.eval x) = true) :
    ∃ i, t.eval x = x i ∨ t.eval x = M.P (x i) := by
  rcases eval_origin_confinement t x with hb | ht | h
  · simp [hb, isR] at hR
  · simp [ht, isR] at hR
  · exact h

end Term

/-! ### Carrier Automorphisms `Iso k` and Equivariance (Constraint 2 Necessity) -/

/-- Element of `Γ = Aut(M_k, P) ≅ C_2^k ⋊ S_k`. -/
structure Iso (k : Nat) where
  perm      : Fin k → Fin k
  inv       : Fin k → Fin k
  left_inv  : ∀ i, inv (perm i) = i
  right_inv : ∀ i, perm (inv i) = i
  flip      : Fin k → Bool

namespace Iso

def id (k : Nat) : Iso k where
  perm := fun i => i
  inv := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  flip := fun _ => false

def comp {k : Nat} (g f : Iso k) : Iso k where
  perm := fun i => g.perm (f.perm i)
  inv := fun j => f.inv (g.inv j)
  left_inv := fun i => by simp [g.left_inv, f.left_inv]
  right_inv := fun j => by simp [f.right_inv, g.right_inv]
  flip := fun i => xor (f.flip i) (g.flip (f.perm i))

def apply {k : Nat} (γ : Iso k) : M k → M k
  | .bot      => .bot
  | .top      => .top
  | .e        => .e
  | .atom i s => .atom (γ.perm i) (xor s (γ.flip i))

theorem apply_P {k : Nat} (γ : Iso k) (x : M k) :
    γ.apply (M.P x) = M.P (γ.apply x) := by
  cases x with
  | bot | top | e => rfl
  | atom i s =>
    simp only [M.P, apply]
    cases s <;> cases γ.flip i <;> rfl

theorem perm_inj {k : Nat} (γ : Iso k) {i j : Fin k} (h : γ.perm i = γ.perm j) : i = j := by
  have := congrArg γ.inv h
  simpa [γ.left_inv] using this

theorem apply_meet {k : Nat} (γ : Iso k) (x y : M k) :
    γ.apply (M.meet x y) = M.meet (γ.apply x) (γ.apply y) := by
  cases x <;> cases y <;> simp [apply, M.meet]
  case atom.atom i s j t =>
    by_cases hij : i = j <;> by_cases hst : s = t
    · subst hij; subst hst; simp
    · subst hij
      have hne : xor s (γ.flip i) ≠ xor t (γ.flip i) := by
        cases s <;> cases t <;> cases γ.flip i <;> simp_all
      simp [hst, hne]
    · have hne : γ.perm i ≠ γ.perm j := fun h => hij (γ.perm_inj h)
      simp [hij, hne]
    · have hne : γ.perm i ≠ γ.perm j := fun h => hij (γ.perm_inj h)
      simp [hij, hne]

theorem apply_join {k : Nat} (γ : Iso k) (x y : M k) :
    γ.apply (M.join x y) = M.join (γ.apply x) (γ.apply y) := by
  cases x <;> cases y <;> simp [apply, M.join]
  case atom.atom i s j t =>
    by_cases hij : i = j <;> by_cases hst : s = t
    · subst hij; subst hst; simp
    · subst hij
      have hne : xor s (γ.flip i) ≠ xor t (γ.flip i) := by
        cases s <;> cases t <;> cases γ.flip i <;> simp_all
      simp [hst, hne]
    · have hne : γ.perm i ≠ γ.perm j := fun h => hij (γ.perm_inj h)
      simp [hij, hne]
    · have hne : γ.perm i ≠ γ.perm j := fun h => hij (γ.perm_inj h)
      simp [hij, hne]

theorem apply_comp {k : Nat} (g f : Iso k) (x : M k) :
    (g.comp f).apply x = g.apply (f.apply x) := by
  cases x with
  | bot | top | e => rfl
  | atom i s =>
    simp only [comp, apply]
    cases s <;> cases f.flip i <;> cases g.flip (f.perm i) <;> rfl

theorem term_equivariant {k n : Nat} (γ : Iso k) (t : Term n) (x : Fin n → M k) :
    t.eval (fun i => γ.apply (x i)) = γ.apply (t.eval x) := by
  induction t with
  | var i => rfl
  | P a ih => simp [Term.eval, ih, apply_P]
  | meet a b iha ihb => simp [Term.eval, iha, ihb, apply_meet]
  | join a b iha ihb => simp [Term.eval, iha, ihb, apply_join]

/-- Transposition of two coordinates in `Fin k`. -/
def swap {k : Nat} (u v : Fin k) : Iso k where
  perm := fun i => if i = u then v else if i = v then u else i
  inv  := fun i => if i = u then v else if i = v then u else i
  left_inv := fun i => by
    by_cases h1 : i = u
    · subst h1; by_cases huv : i = v <;> simp [huv]
    · by_cases h2 : i = v
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv := fun i => by
    by_cases h1 : i = u
    · subst h1; by_cases huv : i = v <;> simp [huv]
    · by_cases h2 : i = v
      · subst h2; simp [h1]
      · simp [h1, h2]
  flip := fun _ => false

private theorem swap_apply_lt {k : Nat} (u v i : Fin k) (hiu : i.val < u.val) (hiv : i.val < v.val) :
    (swap u v).perm i = i := by
  have h1 : i ≠ u := fun h => Nat.lt_irrefl i.val (h ▸ hiu)
  have h2 : i ≠ v := fun h => Nat.lt_irrefl i.val (h ▸ hiv)
  simp [swap, h1, h2]

private theorem swap_apply_left {k : Nat} (u v : Fin k) : (swap u v).perm u = v := by
  simp [swap]

/-- Constructively extend an injection `Fin b → Fin k` (`b ≤ k`) and flips `Fin b → Bool`
to a full carrier automorphism `Iso k`. -/
def buildFromPrefix {b k : Nat} (hb : b ≤ k) (f : Fin b → Fin k)
    (hinj : ∀ x y, f x = f y → x = y) (fl : Fin b → Bool) :
    (m : Nat) → (hm : m ≤ b) →
      { γ : Iso k // ∀ i : Fin b, i.val < m → γ.perm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ = f i ∧
                     γ.flip ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ = fl i }
  | 0, _ =>
    ⟨Iso.id k, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, hm =>
    let hm' : m ≤ b := Nat.le_of_lt hm
    let prev := buildFromPrefix hb f hinj fl m hm'
    let γ := prev.1
    let hprev := prev.2
    let u : Fin k := ⟨m, Nat.lt_of_lt_of_le hm hb⟩
    let um : Fin b := ⟨m, hm⟩
    let v : Fin k := γ.inv (f um)
    let sw := swap u v
    -- Note: `(γ.comp sw).perm u = γ.perm (sw.perm u) = γ.perm v = f um`,
    -- and for `i < m`, `u ≠ i` and `v ≠ i` so `sw.perm i = i`.
    let γ' : Iso k := {
      perm := (γ.comp sw).perm
      inv  := (γ.comp sw).inv
      left_inv := (γ.comp sw).left_inv
      right_inv := (γ.comp sw).right_inv
      flip := fun j =>
        if hj : j.val = m then fl ⟨m, hm⟩
        else γ.flip (sw.perm j)
    }
    ⟨γ', by
      intro i hi
      by_cases him : i.val = m
      · have hfl : γ'.flip ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ = fl i := by
          have hieq : i = um := Fin.ext him
          rw [hieq]
          dsimp [γ']
          simp [um]
        have hpm : γ'.perm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ = f i := by
          have hieq : i = um := Fin.ext him
          have hfin_u : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ : Fin k) = u := Fin.ext him
          rw [hfin_u, hieq]
          dsimp [γ', comp]
          rw [swap_apply_left]
          exact γ.right_inv (f um)
        exact ⟨hpm, hfl⟩
      · have hilt : i.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him
        have hvi_ne : v ≠ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ := by
          intro hveq
          have h1 : f um = γ.perm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ := by
            have := congrArg γ.perm hveq
            simpa [v, γ.right_inv] using this
          have h2 := (hprev i hilt).1
          have hfeq : f um = f i := h1.trans h2
          have hieq : um = i := hinj um i hfeq
          exact him (congrArg Fin.val hieq).symm
        have hui_ne : u ≠ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ := by
          intro hueq
          exact him (congrArg Fin.val hueq).symm
        have hsw : sw.perm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ =
            ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ := by
          have h1 : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ : Fin k) ≠ u := fun h => hui_ne h.symm
          have h2 : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ : Fin k) ≠ v := fun h => hvi_ne h.symm
          simp [sw, swap, h1, h2]
        constructor
        · dsimp [γ', comp]
          rw [hsw]
          exact (hprev i hilt).1
        · simp only [γ', him, dite_false]
          rw [hsw]
          exact (hprev i hilt).2⟩

def extendInj {b k : Nat} (hb : b ≤ k) (f : Fin b → Fin k)
    (hinj : ∀ x y, f x = f y → x = y) (fl : Fin b → Bool) :
    { γ : Iso k // ∀ i : Fin b, γ.perm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ = f i ∧
                   γ.flip ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩ = fl i } :=
  let res := buildFromPrefix hb f hinj fl b (Nat.le_refl b)
  ⟨res.1, fun i => res.2 i i.isLt⟩

end Iso

/-! ### Two-Point Subalgebra Bridge to `WPrime.lean` (Constraint 4 Necessity) -/

theorem term_pair_in_Gen {k n : Nat} (S : M k × M k → Prop) (t : Term n)
    (x y : Fin n → M k) (hxy : ∀ i, S (x i, y i)) :
    Gen S (t.eval x, t.eval y) := by
  induction t with
  | var i => exact Gen.base (hxy i)
  | P a ih => exact Gen.inv ih
  | meet a b iha ihb => exact Gen.meet iha ihb
  | join a b iha ihb => exact Gen.join iha ihb

/-- Any globally `R`-valued term satisfies the covering one-hot law on every pair
of `R`-inputs `(x, y)` whose `e`-positions cover `Fin n` (`x i = .e ∨ y i = .e`). -/
theorem covering_term_onehot {k n : Nat} (t : Term n) (x y : Fin n → M k)
    (hxR : Term.isRVec x) (hyR : Term.isRVec y)
    (hcov : ∀ i, x i = .e ∨ y i = .e)
    (htx : isR (t.eval x) = true) (hty : isR (t.eval y) = true) :
    t.eval x = .e ∨ t.eval y = .e := by
  have hS : ∀ i, GenRegion (x i, y i) := by
    intro i
    rcases hcov i with hxe | hye
    · rcases (M.isR_iff (y i)).mp (hyR i) with hye | hya
      · exact Or.inr (Or.inr (Prod.ext hxe hye))
      · exact Or.inl ⟨hxe, hya⟩
    · rcases (M.isR_iff (x i)).mp (hxR i) with hxe | hxa
      · exact Or.inr (Or.inr (Prod.ext hxe hye))
      · exact Or.inr (Or.inl ⟨hxa, hye⟩)
  have hgen : Gen GenRegion (t.eval x, t.eval y) := term_pair_in_Gen GenRegion t x y hS
  have hrxr := Wprime_RxR GenRegion (fun _ hp => hp) (t.eval x, t.eval y) hgen htx hty
  rcases hrxr with ⟨h1, _⟩ | ⟨_, h2⟩ | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exact Or.inl (congrArg Prod.fst h3)

end OddCarrier
