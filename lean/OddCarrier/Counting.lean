/-
Series #15 (odd-carrier-all-strata-assembly) — Stage 2.5:
All-parameter counting (`|O_{k,n}| = F(k,n) * Z_{Cover_n}(w)`), constructive
`enumPartialRaw` `Nodup` & Stirling×`2^{m-b}` enumeration, symbolic `N1a`
two-branch theorem (`n ≥ 3`; `n=3` one-valued vs `n ≥ 4` strictly two-valued),
`N1b` Petersen-corona closed form (`n=5`), 3-tier `k`-stabilization,
`D_n(k) ∉ ℤ` (`n=4,5` all `k ≥ 1`; `n=6,7` exact remainders), and all finite anchors.
-/
import OddCarrier.Assembly

set_option autoImplicit false

namespace OddCarrier

open M

/-! ### Stirling Numbers, Binomial Coefficients, and Closed-Form Counting Functions -/

def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, b + 1 => (b + 1) * stirling2 n (b + 1) + stirling2 n b

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n (k + 1) + natChoose n k

def prod1To : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | m + 1, f => prod1To m f * f (m + 1)

def prodRange (lo len : Nat) (f : Nat → Nat) : Nat :=
  match len with
  | 0 => 1
  | m + 1 => f lo * prodRange (lo + 1) m f

def listProd : List Nat → Nat
  | [] => 1
  | a :: as => a * listProd as

def listSum : List Nat → Nat
  | [] => 0
  | a :: as => a + listSum as

/-- `F(k, n) = ∏_{b=1}^{min(k, n)} (2b)^{S(n, b) * 2^{n - b}}`. -/
def evenCount (k n : Nat) : Nat :=
  prod1To (min k n) fun b => (2 * b) ^ (stirling2 n b * 2 ^ (n - b))

/-- `A(k, m) = ∏_{b=1}^{min(k, m)} (2b + 1)^{S(m, b) * 2^{m - b}}`. -/
def aBlock (k m : Nat) : Nat :=
  prod1To (min k m) fun b => (2 * b + 1) ^ (stirling2 m b * 2 ^ (m - b))

/-- Cell factor `e_k(n) = A(k, n - 1)` for `n ≥ 2` (`1` for `n = 1`). -/
def eCell (k n : Nat) : Nat :=
  if n = 1 then 1 else aBlock k (n - 1)

/-- Linear signature-stratum law count `|L(n, k)| = e_k^{n-1} (e_k + 2n)` (`n ≥ 3`). -/
def lawN (k n : Nat) : Nat :=
  (eCell k n) ^ (n - 1) * (eCell k n + 2 * n)

/-- A-band active diffuse product `d_act(k, n) = ∏_{j=2}^{n-2} A(k, n - j)^{C(n - 1, j)}`. -/
def dAct (k n : Nat) : Nat :=
  if n ≤ 3 then 1 else prodRange 2 (n - 3) fun j => (aBlock k (n - j)) ^ (natChoose (n - 1) j)

theorem prod1To_pos (m : Nat) (f : Nat → Nat) (hf : ∀ i, 1 ≤ i → i ≤ m → 1 ≤ f i) :
    1 ≤ prod1To m f := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    have hm := ih (fun i h1 h2 => hf i h1 (Nat.le_succ_of_le h2))
    have hlast := hf (m + 1) (Nat.succ_pos m) (Nat.le_refl _)
    exact Nat.mul_pos hm hlast

theorem aBlock_pos (k m : Nat) : 1 ≤ aBlock k m := by
  apply prod1To_pos
  intro i _ _
  exact Nat.pow_pos (Nat.succ_pos _)

theorem evenCount_pos (k n : Nat) : 1 ≤ evenCount k n := by
  apply prod1To_pos
  intro i hi _
  exact Nat.pow_pos (Nat.mul_pos (by decide) hi)

theorem aBlock_stabilizes (k m : Nat) (hk : m ≤ k) : aBlock k m = aBlock m m := by
  simp only [aBlock, Nat.min_eq_right hk, Nat.min_self]

theorem evenCount_stabilizes (k n : Nat) (hk : n ≤ k) : evenCount k n = evenCount n n := by
  simp only [evenCount, Nat.min_eq_right hk, Nat.min_self]

theorem eCell_stabilizes (k n : Nat) (hn : 2 ≤ n) (hk : n - 1 ≤ k) :
    eCell k n = eCell (n - 1) n := by
  have hne : n ≠ 1 := by omega
  simp only [eCell, hne, ite_false, aBlock_stabilizes k (n - 1) hk]

theorem dAct_stabilizes (k n : Nat) (_hn : 3 ≤ n) (hk : n - 2 ≤ k) :
    dAct k n = dAct (n - 2) n := by
  by_cases hn3 : n ≤ 3
  · simp [dAct, hn3]
  · simp only [dAct, hn3, ite_false]
    have hcongr : ∀ lo len (f g : Nat → Nat), (∀ i, i < len → f (lo + i) = g (lo + i)) →
        prodRange lo len f = prodRange lo len g := by
      intro lo len f g hfg
      induction len generalizing lo with
      | zero => rfl
      | succ m ih =>
        simp only [prodRange]
        have h0 := hfg 0 (Nat.zero_lt_succ m)
        simp only [Nat.add_zero] at h0
        rw [h0, ih (lo + 1) (fun i hi => by
          have h := hfg (i + 1) (Nat.succ_lt_succ hi)
          rw [show lo + (i + 1) = (lo + 1) + i by omega] at h
          exact h)]
    apply hcongr
    intro i hi
    have hnj : n - (2 + i) ≤ k := by omega
    have hnj' : n - (2 + i) ≤ n - 2 := by omega
    rw [aBlock_stabilizes k _ hnj, aBlock_stabilizes (n - 2) _ hnj']

/-! ### Constructive Partition Counting: `enumPartialRaw` `Nodup` and `S(m, b) * 2^{m - b}` -/

private theorem nat_beq_self (a : Nat) : (a == a) = true := by
  induction a with
  | zero => rfl
  | succ _ ih => exact ih

private theorem nat_beq_eq_true_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  nat_beq_true_iff a b

private theorem nat_beq_false_iff (a b : Nat) : (a == b) = false ↔ a ≠ b :=
  ⟨fun h heq => by rw [heq, nat_beq_self] at h; exact Bool.noConfusion h,
   fun hne => by cases hb : (a == b) with | false => rfl | true => exact absurd ((nat_beq_eq_true_iff a b).mp hb) hne⟩

private theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, fun a ha b hb => by
      simp only [List.mem_range] at ha
      simp only [List.mem_singleton] at hb
      omega⟩

def countTrueUpto {n : Nat} (inJ : Fin n → Bool) : Nat → Nat
  | 0 => 0
  | u + 1 => countTrueUpto inJ u + if h : u < n then (if inJ ⟨u, h⟩ then 1 else 0) else 0

private theorem listSetNat_same_eq (l : List Nat) (i : Nat) (hi : i < l.length) :
    listSetNat l i (listGetNat l i) = l := by
  induction l generalizing i with
  | nil => contradiction
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [listSetNat, listGetNat]
      rw [ih i' (Nat.lt_of_succ_lt_succ hi)]

private theorem listSetBool_same_eq (l : List Bool) (i : Nat) (hi : i < l.length) :
    listSetBool l i (listGetBool l i) = l := by
  induction l generalizing i with
  | nil => contradiction
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [listSetBool, listGetBool]
      rw [ih i' (Nat.lt_of_succ_lt_succ hi)]

private theorem listSetNat_set_cancel (l : List Nat) (i v w : Nat) :
    listSetNat (listSetNat l i v) i w = listSetNat l i w := by
  induction l generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => simp only [listSetNat]; rw [ih i']

private theorem listSetBool_set_cancel (l : List Bool) (i : Nat) (v w : Bool) :
    listSetBool (listSetBool l i v) i w = listSetBool l i w := by
  induction l generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => simp only [listSetBool]; rw [ih i']

private theorem list_nodup_bind {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∉ f a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.nodup_append]
    have ha_nd : a ∉ as := (List.nodup_cons.mp hl).1
    have has_nd : as.Nodup := (List.nodup_cons.mp hl).2
    refine ⟨hf a List.mem_cons_self, ih has_nd (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne), ?_⟩
    intro b hb1 b' hb2 hbb
    subst hbb
    simp only [List.mem_flatMap] at hb2
    rcases hb2 with ⟨a2, ha2, hba2⟩
    have hne : a ≠ a2 := fun heq => ha_nd (heq ▸ ha2)
    exact hdisj a List.mem_cons_self a2 (List.mem_cons_of_mem _ ha2) hne b hb1 hba2

private theorem list_nodup_map_inj {α β : Type} (l : List α) (f : α → β)
    (hl : l.Nodup) (hinj : ∀ a1 ∈ l, ∀ a2 ∈ l, f a1 = f a2 → a1 = a2) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons]
    have ha_nd : a ∉ as := (List.nodup_cons.mp hl).1
    have has_nd : as.Nodup := (List.nodup_cons.mp hl).2
    refine ⟨?_, ih has_nd (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    have heq := hinj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self hfx
    exact ha_nd (heq ▸ hx)

private theorem list_dropLast_append {α : Type} (l : List α) (x : α) :
    (l ++ [x]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons _ _ => exact congrArg (a :: ·) ih

private theorem valid_raw_rep_lt_u {n k u : Nat} {inJ : Fin n → Bool} {r : RawPart}
    (hv : ValidPartial n k inJ u r) (_hu : u ≤ n) :
    ∀ c : Nat, c < r.b → listGetNat r.repCoord c < u :=
  fun c hc => (hv.2.2.2.2.2.2.1 c hc).2.2.1

theorem enumPartialRaw_nodup (n k : Nat) (inJ : Fin n → Bool) (upto : Nat) :
    (enumPartialRaw n k inJ upto).Nodup := by
  induction upto with
  | zero => simp [enumPartialRaw]
  | succ u ih =>
    simp only [enumPartialRaw, stepRaw]
    by_cases hu : u < n
    · simp only [hu, dite_true]
      by_cases hJu : inJ ⟨u, hu⟩ = true
      · simp only [hJu, ite_true]
        let stepChild : RawPart → List RawPart := fun r =>
          ((List.range r.b).flatMap fun c =>
            [false, true].map fun s =>
              { b := r.b, blk := listSetNat r.blk u c, sgn := listSetBool r.sgn u s, repCoord := r.repCoord }) ++
          (if r.b < k then
            [{ b := r.b + 1, blk := listSetNat r.blk u r.b, sgn := listSetBool r.sgn u false,
               repCoord := r.repCoord ++ [u] }]
          else [])
        change ((enumPartialRaw n k inJ u).flatMap stepChild).Nodup
        apply list_nodup_bind _ _ ih
        · intro r0 hr0
          have hv0 := enumPartialRaw_valid n k inJ u r0 hr0
          rw [List.nodup_append]
          refine ⟨?_, ?_, ?_⟩
          · apply list_nodup_bind _ _ (range_nodup r0.b)
            · intro c _
              apply list_nodup_map_inj _ _ (by decide)
              intro s1 _ s2 _ h
              have hs := congrArg (fun r => listGetBool r.sgn u) h
              dsimp at hs
              rw [listGetBool_set_eq r0.sgn u s1 (hv0.2.1 ▸ hu),
                  listGetBool_set_eq r0.sgn u s2 (hv0.2.1 ▸ hu)] at hs
              exact hs
            · intro c1 hc1 c2 hc2 hne r hr1 hr2
              simp only [List.mem_map] at hr1 hr2
              rcases hr1 with ⟨s1, _, rfl⟩
              rcases hr2 with ⟨s2, _, heq⟩
              have hb := congrArg (fun r => listGetNat r.blk u) heq
              dsimp at hb
              rw [listGetNat_set_eq r0.blk u c1 (hv0.1 ▸ hu),
                  listGetNat_set_eq r0.blk u c2 (hv0.1 ▸ hu)] at hb
              exact hne hb.symm
          · split <;> simp
          · intro r1 hr1 r2 hr2 heq
            subst heq
            by_cases hbk : r0.b < k
            · simp only [hbk, ite_true, List.mem_singleton] at hr2
              subst hr2
              simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hr1
              rcases hr1 with ⟨c, _, s, _, hc_eq⟩
              have hbl := congrArg RawPart.b hc_eq
              dsimp at hbl
              omega
            · simp [hbk] at hr2
        · intro r1 hr1 r2 hr2 hne r hmem1 hmem2
          have hv1 := enumPartialRaw_valid n k inJ u r1 hr1
          have hv2 := enumPartialRaw_valid n k inJ u r2 hr2
          -- Direct case split on same vs new block for `r1` and `r2`.
          simp only [stepChild, List.mem_append] at hmem1 hmem2
          have hu1 := hv1.2.2.2.2.2.1 ⟨u, hu⟩ (Or.inr (Nat.le_refl u))
          have hu2 := hv2.2.2.2.2.2.1 ⟨u, hu⟩ (Or.inr (Nat.le_refl u))
          dsimp only at hu1 hu2
          rcases hmem1 with h1s | h1n <;> rcases hmem2 with h2s | h2n
          · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h1s h2s
            rcases h1s with ⟨c1, _, s1, _, h1e⟩
            rcases h2s with ⟨c2, _, s2, _, h2e⟩
            rw [← h1e] at h2e
            have hb_eq : r1.b = r2.b := (congrArg RawPart.b h2e).symm
            have hrc_eq : r1.repCoord = r2.repCoord := (congrArg RawPart.repCoord h2e).symm
            have hblk_eq : r1.blk = r2.blk := by
              have h := congrArg (fun x => listSetNat x.blk u 0) h2e
              dsimp at h
              rw [listSetNat_set_cancel, listSetNat_set_cancel] at h
              have hs1 := listSetNat_same_eq r1.blk u (hv1.1 ▸ hu); rw [hu1.1] at hs1
              have hs2 := listSetNat_same_eq r2.blk u (hv2.1 ▸ hu); rw [hu2.1] at hs2
              rw [hs1, hs2] at h
              exact h.symm
            have hsgn_eq : r1.sgn = r2.sgn := by
              have h := congrArg (fun x => listSetBool x.sgn u false) h2e
              dsimp at h
              rw [listSetBool_set_cancel, listSetBool_set_cancel] at h
              have hs1 := listSetBool_same_eq r1.sgn u (hv1.2.1 ▸ hu); rw [hu1.2] at hs1
              have hs2 := listSetBool_same_eq r2.sgn u (hv2.2.1 ▸ hu); rw [hu2.2] at hs2
              rw [hs1, hs2] at h
              exact h.symm
            apply hne
            rcases r1 with ⟨b1, blk1, sgn1, rep1⟩
            rcases r2 with ⟨b2, blk2, sgn2, rep2⟩
            simp only at hb_eq hblk_eq hsgn_eq hrc_eq
            subst hb_eq; subst hblk_eq; subst hsgn_eq; subst hrc_eq; rfl
          · by_cases hbk2 : r2.b < k
            · simp only [hbk2, ite_true, List.mem_singleton] at h2n
              simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h1s
              rcases h1s with ⟨c1, hc1, s1, _, h1e⟩
              rw [← h1e] at h2n
              have hbl := congrArg RawPart.b h2n
              dsimp at hbl
              have hrl := congrArg RawPart.repCoord h2n
              dsimp at hrl
              have hc1' : c1 < r2.b + 1 := hbl ▸ hc1
              have hget : listGetNat r1.repCoord r2.repCoord.length = listGetNat (r2.repCoord ++ [u]) r2.repCoord.length := by
                rw [← hrl]
              rw [listGetNat_append_right r2.repCoord u] at hget
              have hr1_lt : r2.b < r1.b := by omega
              have hlt_u := valid_raw_rep_lt_u hv1 (Nat.le_of_lt hu) r2.b hr1_lt
              rw [← hv2.2.2.1] at hlt_u
              rw [hget] at hlt_u
              exact absurd hlt_u (Nat.lt_irrefl _)
            · simp [hbk2] at h2n
          · by_cases hbk1 : r1.b < k
            · simp only [hbk1, ite_true, List.mem_singleton] at h1n
              simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h2s
              rcases h2s with ⟨c2, hc2, s2, _, h2e⟩
              rw [← h2e] at h1n
              have hbl := congrArg RawPart.b h1n
              dsimp at hbl
              have hrl := congrArg RawPart.repCoord h1n
              dsimp at hrl
              have hget : listGetNat r2.repCoord r1.repCoord.length = listGetNat (r1.repCoord ++ [u]) r1.repCoord.length := by
                rw [← hrl]
              rw [listGetNat_append_right r1.repCoord u] at hget
              have hr2_lt : r1.b < r2.b := by omega
              have hlt_u := valid_raw_rep_lt_u hv2 (Nat.le_of_lt hu) r1.b hr2_lt
              rw [← hv1.2.2.1] at hlt_u
              rw [hget] at hlt_u
              exact absurd hlt_u (Nat.lt_irrefl _)
            · simp [hbk1] at h1n
          · by_cases hbk1 : r1.b < k <;> by_cases hbk2 : r2.b < k
            · simp only [hbk1, hbk2, ite_true, List.mem_singleton] at h1n h2n
              rw [h1n] at h2n
              have hb_eq : r1.b = r2.b := by
                have h := congrArg RawPart.b h2n; dsimp at h; omega
              have hrc_eq : r1.repCoord = r2.repCoord := by
                have h := congrArg (List.dropLast ·) (congrArg RawPart.repCoord h2n)
                dsimp at h
                rw [list_dropLast_append, list_dropLast_append] at h
                exact h
              have hblk_eq : r1.blk = r2.blk := by
                have h := congrArg (fun x => listSetNat x.blk u 0) h2n
                dsimp at h
                rw [listSetNat_set_cancel, listSetNat_set_cancel] at h
                have hs1 := listSetNat_same_eq r1.blk u (hv1.1 ▸ hu); rw [hu1.1] at hs1
                have hs2 := listSetNat_same_eq r2.blk u (hv2.1 ▸ hu); rw [hu2.1] at hs2
                rw [hs1, hs2] at h
                exact h
              have hsgn_eq : r1.sgn = r2.sgn := by
                have h := congrArg (fun x => listSetBool x.sgn u false) h2n
                dsimp at h
                rw [listSetBool_set_cancel, listSetBool_set_cancel] at h
                have hs1 := listSetBool_same_eq r1.sgn u (hv1.2.1 ▸ hu); rw [hu1.2] at hs1
                have hs2 := listSetBool_same_eq r2.sgn u (hv2.2.1 ▸ hu); rw [hu2.2] at hs2
                rw [hs1, hs2] at h
                exact h
              apply hne
              rcases r1 with ⟨b1, blk1, sgn1, rep1⟩
              rcases r2 with ⟨b2, blk2, sgn2, rep2⟩
              simp only at hb_eq hblk_eq hsgn_eq hrc_eq
              subst hb_eq; subst hblk_eq; subst hsgn_eq; subst hrc_eq; rfl
            · simp [hbk2] at h2n
            · simp [hbk1] at h1n
            · simp [hbk1] at h1n
      · simp only [hJu]; exact ih
    · simp only [hu, dite_false]; exact ih

private theorem filter_flatMap_length {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = listSum (l.map fun a => ((f a).filter p).length) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, listSum, ih]

private theorem listSum_map_const {α : Type} (l : List α) (c : Nat) :
    listSum (l.map fun _ => c) = c * l.length := by
  induction l with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, Nat.mul_succ, Nat.add_comm]

theorem enumPartialRaw_count_b (n k : Nat) (inJ : Fin n → Bool) :
    ∀ upto b : Nat, b ≤ k →
      ((enumPartialRaw n k inJ upto).filter (fun r => r.b == b)).length =
        stirling2 (countTrueUpto inJ upto) b * 2 ^ (countTrueUpto inJ upto - b) := by
  intro upto
  induction upto with
  | zero =>
    intro b _
    cases b with
    | zero => rfl
    | succ b' => simp [enumPartialRaw, countTrueUpto, stirling2]
  | succ u ih =>
    intro b hbk
    simp only [enumPartialRaw, stepRaw, countTrueUpto]
    split
    · rename_i hu
      by_cases hJu : inJ ⟨u, hu⟩ = true
      · simp only [hJu, ite_true]
        let m := countTrueUpto inJ u
        change _ = stirling2 (m + 1) b * 2 ^ (m + 1 - b)
        rw [filter_flatMap_length]
        have listSum_zero : ∀ l : List Nat, (∀ x ∈ l, x = 0) → listSum l = 0 := by
          intro l hl; induction l with | nil => rfl | cons x xs ihl =>
            simp [listSum, hl x List.mem_cons_self, ihl (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        cases b with
        | zero =>
          have listSum_zero_inner := listSum_zero
          have hzero : ∀ r0 ∈ enumPartialRaw n k inJ u,
              (((((List.range r0.b).flatMap fun c =>
                [false, true].map fun s =>
                  RawPart.mk r0.b (listSetNat r0.blk u c) (listSetBool r0.sgn u s) r0.repCoord) ++
                (if r0.b < k then
                  [RawPart.mk (r0.b + 1) (listSetNat r0.blk u r0.b) (listSetBool r0.sgn u false) (r0.repCoord ++ [u])]
                else [])).filter (fun r => r.b == 0))).length = 0 := by
            intro r0 _
            rw [List.filter_append, List.length_append]
            have h1 : (((List.range r0.b).flatMap fun c =>
                [false, true].map fun s =>
                  RawPart.mk r0.b (listSetNat r0.blk u c) (listSetBool r0.sgn u s) r0.repCoord).filter (fun r => r.b == 0)).length = 0 := by
              rw [filter_flatMap_length]
              cases hrb : r0.b with
              | zero => rfl
              | succ b'' =>
                apply listSum_zero
                intro x hx
                simp only [List.mem_map] at hx
                rcases hx with ⟨c, _, rfl⟩
                rfl
            have h2 : ((if r0.b < k then
                [RawPart.mk (r0.b + 1) (listSetNat r0.blk u r0.b) (listSetBool r0.sgn u false) (r0.repCoord ++ [u])]
                else []).filter (fun r => r.b == 0)).length = 0 := by
              split <;> rfl
            omega
          have : listSum ((enumPartialRaw n k inJ u).map fun r0 =>
              ((((List.range r0.b).flatMap fun c =>
                [false, true].map fun s =>
                  RawPart.mk r0.b (listSetNat r0.blk u c) (listSetBool r0.sgn u s) r0.repCoord) ++
                (if r0.b < k then
                  [RawPart.mk (r0.b + 1) (listSetNat r0.blk u r0.b) (listSetBool r0.sgn u false) (r0.repCoord ++ [u])]
                else [])).filter (fun r => r.b == 0)).length) = 0 := by
            apply listSum_zero
            intro x hx
            simp only [List.mem_map] at hx
            rcases hx with ⟨r0, hr0, rfl⟩
            exact hzero r0 hr0
          rw [this]
          simp [stirling2]
        | succ b' =>
          have ih_b := ih (b' + 1) hbk
          have ih_prev := ih b' (Nat.le_trans (Nat.le_succ b') hbk)
          have hterm : ∀ r0 : RawPart,
              ((((List.range r0.b).flatMap fun c =>
                [false, true].map fun s =>
                  RawPart.mk r0.b (listSetNat r0.blk u c) (listSetBool r0.sgn u s) r0.repCoord) ++
                (if r0.b < k then
                  [RawPart.mk (r0.b + 1) (listSetNat r0.blk u r0.b) (listSetBool r0.sgn u false) (r0.repCoord ++ [u])]
                else [])).filter (fun r => r.b == (b' + 1))).length =
              (if r0.b == (b' + 1) then 2 * (b' + 1) else 0) +
              (if r0.b == b' then 1 else 0) := by
            intro r0
            rw [List.filter_append, List.length_append]
            have h1 : (((List.range r0.b).flatMap fun c =>
                [false, true].map fun s =>
                  RawPart.mk r0.b (listSetNat r0.blk u c) (listSetBool r0.sgn u s) r0.repCoord).filter (fun r => r.b == (b' + 1))).length =
                if r0.b == (b' + 1) then 2 * (b' + 1) else 0 := by
              rw [filter_flatMap_length]
              by_cases hbeq : r0.b = b' + 1
              · simp only [hbeq, nat_beq_self, ite_true]
                have hbt : (b' + 1 == b' + 1) = true := nat_beq_self _
                have hconst : ((List.range (b' + 1)).map fun c =>
                    (([false, true].map fun s =>
                      RawPart.mk (b' + 1) (listSetNat r0.blk u c) (listSetBool r0.sgn u s) r0.repCoord).filter (fun r => r.b == (b' + 1))).length) =
                    (List.range (b' + 1)).map fun _ => 2 := by
                  induction List.range (b' + 1) with
                  | nil => rfl
                  | cons hd _ ihc =>
                    have hl2 : (([false, true].map fun s =>
                        RawPart.mk (b' + 1) (listSetNat r0.blk u hd) (listSetBool r0.sgn u s) r0.repCoord).filter (fun r => r.b == (b' + 1))).length = 2 := by
                      simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, hbt, ite_true]
                      rfl
                    rw [List.map_cons (f := fun _ : Nat => 2)]
                    exact hl2 ▸ congrArg (2 :: ·) ihc
                rw [hconst, listSum_map_const, List.length_range]
              · have hbf : (r0.b == (b' + 1)) = false := (nat_beq_false_iff _ _).mpr hbeq
                simp only [hbf]
                apply listSum_zero
                intro x hx
                simp only [List.mem_map] at hx
                rcases hx with ⟨c, _, rfl⟩
                simp only [List.map_cons, List.filter_cons, hbf, Bool.false_eq_true, ite_false]
                rfl
            have h2 : ((if r0.b < k then
                [RawPart.mk (r0.b + 1) (listSetNat r0.blk u r0.b) (listSetBool r0.sgn u false) (r0.repCoord ++ [u])]
                else []).filter (fun r => r.b == (b' + 1))).length =
                if r0.b == b' then 1 else 0 := by
              by_cases hbeq : r0.b = b'
              · have hlt : r0.b < k := by omega
                have hlt' : b' < k := hbeq ▸ hlt
                have hbt : (b' + 1 == b' + 1) = true := nat_beq_self _
                have hbt' : (b' == b') = true := nat_beq_self _
                simp only [hbeq, hlt', ite_true, List.filter_cons, hbt, hbt']
                rfl
              · have hbf : (r0.b == b') = false := (nat_beq_false_iff _ _).mpr hbeq
                have hne : (r0.b + 1 == b' + 1) = false := (nat_beq_false_iff _ _).mpr (by omega)
                by_cases hlt : r0.b < k
                · simp only [hlt, ite_true, List.filter_cons, hne, hbf]; rfl
                · simp only [hlt, ite_false, hbf]; rfl
            rw [h1, h2]
          have hsum_split : ∀ (l : List RawPart),
              listSum (l.map fun r0 => (if r0.b == (b' + 1) then 2 * (b' + 1) else 0) +
                (if r0.b == b' then 1 else 0)) =
              2 * (b' + 1) * (l.filter (fun r => r.b == (b' + 1))).length +
              (l.filter (fun r => r.b == b')).length := by
            intro l
            induction l with
            | nil => simp [listSum]
            | cons r0 rs ihl =>
              simp only [List.map_cons, listSum, List.filter_cons, ihl]
              by_cases h1 : r0.b = b' + 1 <;> by_cases h2 : r0.b = b'
              · omega
              · have hb1 : (r0.b == b' + 1) = true := (nat_beq_eq_true_iff _ _).mpr h1
                have hb2 : (r0.b == b') = false := (nat_beq_false_iff _ _).mpr h2
                simp only [hb1, hb2, Bool.false_eq_true, ite_true, ite_false, List.length_cons,
                  Nat.add_zero]
                have hmul : 2 * (b' + 1) * ((List.filter (fun r => r.b == b' + 1) rs).length + 1) =
                    2 * (b' + 1) * (List.filter (fun r => r.b == b' + 1) rs).length + 2 * (b' + 1) :=
                  Nat.mul_succ _ _
                rw [hmul]; ac_rfl
              · have hb1 : (r0.b == b' + 1) = false := (nat_beq_false_iff _ _).mpr h1
                have hb2 : (r0.b == b') = true := (nat_beq_eq_true_iff _ _).mpr h2
                simp only [hb1, hb2, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
                omega
              · have hb1 : (r0.b == b' + 1) = false := (nat_beq_false_iff _ _).mpr h1
                have hb2 : (r0.b == b') = false := (nat_beq_false_iff _ _).mpr h2
                simp only [hb1, hb2, Bool.false_eq_true, ite_false]
                omega
          have hmap_eq : (enumPartialRaw n k inJ u).map (fun r0 =>
              ((((List.range r0.b).flatMap fun c =>
                [false, true].map fun s =>
                  RawPart.mk r0.b (listSetNat r0.blk u c) (listSetBool r0.sgn u s) r0.repCoord) ++
                (if r0.b < k then
                  [RawPart.mk (r0.b + 1) (listSetNat r0.blk u r0.b) (listSetBool r0.sgn u false) (r0.repCoord ++ [u])]
                else [])).filter (fun r => r.b == (b' + 1))).length) =
              (enumPartialRaw n k inJ u).map fun r0 =>
                (if r0.b == (b' + 1) then 2 * (b' + 1) else 0) + (if r0.b == b' then 1 else 0) := by
            clear ih ih_b ih_prev
            induction enumPartialRaw n k inJ u with
            | nil => rfl
            | cons r0 rs ihl =>
              rw [List.map_cons, List.map_cons, hterm r0, ihl]
          rw [hmap_eq, hsum_split, ih_b, ih_prev]
          -- Finish Stirling recurrence `2 * (b'+1) * S(m, b'+1) * 2^(m - (b'+1)) + S(m, b') * 2^(m - b')`.
          have stirling2_zero_of_lt : ∀ a c : Nat, a < c → stirling2 a c = 0 := by
            intro a
            induction a with
            | zero => intro c hc; cases c with | zero => exact absurd hc (Nat.not_lt_zero _) | succ _ => rfl
            | succ a' iha =>
              intro c hc
              cases c with
              | zero => exact absurd hc (Nat.not_lt_zero _)
              | succ c' =>
                simp only [stirling2]
                rw [iha (c' + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hc)),
                    iha c' (Nat.lt_of_succ_lt_succ hc)]
                rfl
          simp only [stirling2]
          rcases Nat.lt_trichotomy m b' with hlt | rfl | hgt
          · rw [stirling2_zero_of_lt m (b' + 1) (Nat.lt_succ_of_lt hlt), stirling2_zero_of_lt m b' hlt]
            simp
          · rw [stirling2_zero_of_lt m (m + 1) (Nat.lt_succ_self m)]
            dsimp only [m]
            simp [Nat.sub_self]
          · have hsub1 : m - b' = (m - (b' + 1)) + 1 := by omega
            have hsub2 : m + 1 - (b' + 1) = m - b' := by omega
            have hp : 2 ^ (m - b') = 2 * 2 ^ (m - (b' + 1)) := by
              rw [hsub1, Nat.pow_succ, Nat.mul_comm]
            rw [hsub2, hp, Nat.add_mul]
            have hterm1 : 2 * (b' + 1) * (stirling2 m (b' + 1) * 2 ^ (m - (b' + 1))) =
                (b' + 1) * stirling2 m (b' + 1) * (2 * 2 ^ (m - (b' + 1))) := by
              ac_rfl
            rw [hterm1]
      · simp only [hJu]
        exact ih b hbk
    · simp only [Nat.add_zero]; exact ih b hbk

/-! ### Constructive Profile Product Identities (`evenCount`, `aBlock`) -/

private theorem nat_pow_add_mul (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n :=
  Nat.pow_add a m n

private theorem listProd_append (l1 l2 : List Nat) :
    listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
  induction l1 with
  | nil => simp [listProd]
  | cons a as ih => simp [listProd, ih, Nat.mul_assoc]

private theorem prod1To_congr (m : Nat) (f g : Nat → Nat)
    (h : ∀ i, 1 ≤ i → i ≤ m → f i = g i) : prod1To m f = prod1To m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prod1To]
    rw [ih (fun i h1 h2 => h i h1 (Nat.le_succ_of_le h2)), h (m + 1) (Nat.succ_pos m) (Nat.le_refl _)]

private theorem filter_cons_true {α : Type} (p : α → Bool) (a : α) (as : List α) (h : p a = true) :
    (a :: as).filter p = a :: as.filter p := by
  rw [List.filter_cons, ite_eq_left h]

private theorem filter_cons_false {α : Type} (p : α → Bool) (a : α) (as : List α) (h : p a = false) :
    (a :: as).filter p = as.filter p := by
  rw [List.filter_cons, ite_eq_right (fun ht => by rw [h] at ht; exact Bool.noConfusion ht)]

private theorem listProd_group_by_b :
    ∀ (k : Nat) (l : List Nat) (f : Nat → Nat),
      (∀ b ∈ l, 1 ≤ b ∧ b ≤ k) →
      listProd (l.map f) = prod1To k fun b => (f b) ^ ((l.filter (· == b)).length) := by
  intro k l f hl
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons b _ =>
      have h0 := hl b List.mem_cons_self
      exact absurd h0.2 (Nat.not_le_of_gt h0.1)
  | succ k ih =>
    let l_le := l.filter fun b => !(b == k + 1)
    let l_top := l.filter fun b => b == k + 1
    have hsplit : listProd (l.map f) = listProd (l_le.map f) * listProd (l_top.map f) := by
      clear ih
      induction l with
      | nil => rfl
      | cons a as iha =>
        have has : ∀ b ∈ as, 1 ≤ b ∧ b ≤ k + 1 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
        cases hcmp : (a == k + 1) with
        | true =>
          have htop : (a :: as).filter (· == k + 1) = a :: as.filter (· == k + 1) :=
            filter_cons_true _ a as hcmp
          have hle : (a :: as).filter (fun b => !(b == k + 1)) = as.filter (fun b => !(b == k + 1)) :=
            filter_cons_false _ a as (by rw [hcmp]; rfl)
          dsimp only [l_le, l_top]
          rw [htop, hle, List.map_cons, List.map_cons, listProd, listProd, iha has]
          ac_rfl
        | false =>
          have htop : (a :: as).filter (· == k + 1) = as.filter (· == k + 1) :=
            filter_cons_false _ a as hcmp
          have hle : (a :: as).filter (fun b => !(b == k + 1)) = a :: as.filter (fun b => !(b == k + 1)) :=
            filter_cons_true _ a as (by rw [hcmp]; rfl)
          dsimp only [l_le, l_top]
          rw [htop, hle, List.map_cons, List.map_cons, listProd, listProd, iha has]
          ac_rfl
    have hl_le : ∀ b ∈ l_le, 1 ≤ b ∧ b ≤ k := by
      intro b hb
      have hbf := List.mem_filter.mp hb
      have hne : b ≠ k + 1 := fun heq => by
        have h2 := hbf.2
        rw [heq, nat_beq_self] at h2
        exact Bool.noConfusion h2
      have hlb := hl b hbf.1
      exact ⟨hlb.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hlb.2 hne)⟩
    have hih := ih l_le hl_le
    have hcongr : prod1To k (fun b => f b ^ (l_le.filter (· == b)).length) =
        prod1To k (fun b => f b ^ (l.filter (· == b)).length) := by
      apply prod1To_congr
      intro i _ hik
      have hne : i ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hik)
      have hfeq : l_le.filter (· == i) = l.filter (· == i) := by
        clear ih hsplit hih hl hl_le
        induction l with
        | nil => rfl
        | cons a as ihl =>
          simp only [l_le]
          cases hcmp : (a == k + 1) with
          | true =>
            have hak : a = k + 1 := (nat_beq_eq_true_iff _ _).mp hcmp
            have h1 : (a == i) = false := (nat_beq_false_iff _ _).mpr (by rw [hak]; exact hne.symm)
            rw [filter_cons_false (fun b => !(b == k + 1)) a as (by rw [hcmp]; rfl),
                filter_cons_false (· == i) a as h1, ihl]
          | false =>
            have h2 : !(a == k + 1) = true := by rw [hcmp]; rfl
            rw [filter_cons_true (fun b => !(b == k + 1)) a as h2]
            cases hci : (a == i) with
            | true =>
              rw [filter_cons_true (· == i) a _ hci, filter_cons_true (· == i) a as hci, ihl]
            | false =>
              rw [filter_cons_false (· == i) a _ hci, filter_cons_false (· == i) a as hci, ihl]
      rw [hfeq]
    have htop_prod : listProd (l_top.map f) = (f (k + 1)) ^ l_top.length := by
      have hall : ∀ x ∈ l_top, x = k + 1 := by
        intro x hx; exact (nat_beq_eq_true_iff _ _).mp (List.mem_filter.mp hx).2
      have aux_top : ∀ lt : List Nat, (∀ x ∈ lt, x = k + 1) → listProd (lt.map f) = (f (k + 1)) ^ lt.length := by
        intro lt hlt
        induction lt with
        | nil => rfl
        | cons a as iht =>
          have ha : a = k + 1 := hlt a List.mem_cons_self
          rw [List.map_cons, listProd, List.length_cons, Nat.pow_succ', ha,
              iht (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
      exact aux_top l_top hall
    rw [hsplit, hih, hcongr, htop_prod]
    rfl

private theorem prod1To_min_stabilize (k m : Nat) (f : Nat → Nat) (hz : ∀ b, m < b → f b = 1) :
    prod1To k f = prod1To (min k m) f := by
  by_cases hkm : k ≤ m
  · simp [Nat.min_eq_left hkm]
  · have hm_lt : m < k := Nat.lt_of_not_le hkm
    rw [Nat.min_eq_right (Nat.le_of_lt hm_lt)]
    clear hkm
    induction k with
    | zero => exact absurd hm_lt (Nat.not_lt_zero _)
    | succ k' ih =>
      by_cases hk'm : m < k'
      · simp only [prod1To, hz (k' + 1) (Nat.lt_trans hk'm (Nat.lt_succ_self k')), Nat.mul_one]
        exact ih hk'm
      · have hmk : m = k' := by omega
        subst hmk
        simp only [prod1To, hz (m + 1) (Nat.lt_succ_self m), Nat.mul_one]

private theorem list_take_succ_of_lt {α : Type} (l : List α) (u : Nat) (hu : u < l.length) :
    l.take (u + 1) = l.take u ++ [l[u]] := by
  induction l generalizing u with
  | nil => exact absurd hu (Nat.not_lt_zero _)
  | cons a as ih =>
    cases u with
    | zero => rfl
    | succ u' =>
      simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
      exact congrArg (a :: ·) (ih u' (Nat.lt_of_succ_lt_succ hu))

theorem countTrueUpto_eq_countTrue {n : Nat} (inJ : Fin n → Bool) :
    countTrueUpto inJ n = countTrue inJ := by
  have htake : ∀ u, u ≤ n → countTrueUpto inJ u = ((List.finRange n).take u).countP inJ := by
    intro u
    induction u with
    | zero => intro _; rfl
    | succ u ih =>
      intro hu
      have hu' : u < n := hu
      have hlen : u < (List.finRange n).length := by simp [hu']
      have htake_succ : (List.finRange n).take (u + 1) = (List.finRange n).take u ++ [⟨u, hu'⟩] := by
        have ht := list_take_succ_of_lt (List.finRange n) u hlen
        have hget : (List.finRange n)[u] = ⟨u, hu'⟩ := by simp
        rwa [hget] at ht
      simp only [countTrueUpto, hu', dite_true, htake_succ, List.countP_append,
        ih (Nat.le_of_lt hu'), List.countP_singleton]
  have htake_n : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (Nat.le_of_eq (List.length_finRange))
  rw [htake n (Nat.le_refl n), htake_n]
  rfl

/-! ### Independent Sets `coversMask`, `indepSum`, and `List.Perm` Invariance -/

def coversMask : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => (a || b) && coversMask as bs
  | _, _ => false

theorem coversMask_symm (l1 l2 : List Bool) : coversMask l1 l2 = coversMask l2 l1 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons a as ih =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      simp only [coversMask, Bool.or_comm a b, ih bs]

theorem coversMask_true_iff_Fin {n : Nat} {l1 l2 : List Bool} (h1 : l1.length = n) (h2 : l2.length = n) :
    coversMask l1 l2 = true ↔ Covers (fun i : Fin n => listGetBool l1 i.val) (fun i : Fin n => listGetBool l2 i.val) := by
  induction n generalizing l1 l2 with
  | zero =>
    cases l1 <;> cases l2
    · exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
    · exact absurd h2 (fun h => Nat.noConfusion h)
    · exact absurd h1 (fun h => Nat.noConfusion h)
    · exact absurd h1 (fun h => Nat.noConfusion h)
  | succ n ih =>
    cases l1 with
    | nil => exact absurd h1 (fun h => Nat.noConfusion h)
    | cons a as =>
      cases l2 with
      | nil => exact absurd h2 (fun h => Nat.noConfusion h)
      | cons b bs =>
        simp only [coversMask, Bool.and_eq_true]
        have ih' := ih (Nat.succ.inj h1) (Nat.succ.inj h2)
        constructor
        · rintro ⟨hab, hrest⟩ i
          cases i using Fin.cases with
          | zero =>
            cases a <;> cases b
            · exact Bool.noConfusion hab
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact Or.inl rfl
          | succ j => exact ih'.mp hrest j
        · intro hcov
          constructor
          · have h0 := hcov 0
            cases a <;> cases b
            · cases h0 with
              | inl h => exact Bool.noConfusion h
              | inr h => exact Bool.noConfusion h
            · rfl
            · rfl
            · rfl
          · exact ih'.mpr (fun j => hcov j.succ)

/-- Fuel-based structural kernel for `indepSum` (fast kernel reduction + zero termination obligations). -/
def indepSumAux (w : List Bool → Nat) : Nat → List (List Bool) → Nat
  | _, [] => 1
  | 0, _ => 1
  | fuel + 1, b :: bs =>
    indepSumAux w fuel bs + w b * indepSumAux w fuel (bs.filter fun c => !(coversMask b c))

private theorem indepSumAux_eq_of_le (w : List Bool → Nat) :
    ∀ fuel1 fuel2 bs, bs.length ≤ fuel1 → bs.length ≤ fuel2 →
      indepSumAux w fuel1 bs = indepSumAux w fuel2 bs := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 bs h1 h2
    cases bs with
    | nil => cases fuel2 <;> rfl
    | cons _ _ => exact absurd h1 (Nat.not_succ_le_zero _)
  | succ f1 ih =>
    intro fuel2 bs h1 h2
    cases bs with
    | nil => cases fuel2 <;> rfl
    | cons b bs' =>
      cases fuel2 with
      | zero => exact absurd h2 (Nat.not_succ_le_zero _)
      | succ f2 =>
        simp only [indepSumAux]
        have hbs1 : bs'.length ≤ f1 := Nat.le_of_succ_le_succ h1
        have hbs2 : bs'.length ≤ f2 := Nat.le_of_succ_le_succ h2
        have hbf1 : (bs'.filter fun c => !(coversMask b c)).length ≤ f1 :=
          Nat.le_trans (List.length_filter_le _ _) hbs1
        have hbf2 : (bs'.filter fun c => !(coversMask b c)).length ≤ f2 :=
          Nat.le_trans (List.length_filter_le _ _) hbs2
        rw [ih f2 bs' hbs1 hbs2, ih f2 _ hbf1 hbf2]

/-- Exact weighted independent-set sum over cover-complement adjacency `coversMask`. -/
def indepSum (w : List Bool → Nat) (l : List (List Bool)) : Nat :=
  indepSumAux w l.length l

theorem indepSum_nil (w : List Bool → Nat) : indepSum w [] = 1 := rfl

theorem indepSum_cons (w : List Bool → Nat) (b : List Bool) (bs : List (List Bool)) :
    indepSum w (b :: bs) = indepSum w bs + w b * indepSum w (bs.filter fun c => !(coversMask b c)) := by
  unfold indepSum
  dsimp only [List.length_cons, indepSumAux]
  rw [indepSumAux_eq_of_le w bs.length (bs.filter fun c => !(coversMask b c)).length
    (bs.filter fun c => !(coversMask b c)) (List.length_filter_le _ _) (Nat.le_refl _)]

private theorem list_filter_comm {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter p).filter q = (l.filter q).filter p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]

theorem indepSum_swap (w : List Bool → Nat) (x y : List Bool) (l : List (List Bool)) :
    indepSum w (x :: y :: l) = indepSum w (y :: x :: l) := by
  rw [indepSum_cons, indepSum_cons, indepSum_cons, indepSum_cons]
  have hsym := coversMask_symm x y
  cases hcxy : coversMask x y <;> cases hcyx : coversMask y x
  · have hfx : (y :: l).filter (fun c => !(coversMask x c)) = y :: l.filter (fun c => !(coversMask x c)) := by
      simp [hcxy]
    have hfy : (x :: l).filter (fun c => !(coversMask y c)) = x :: l.filter (fun c => !(coversMask y c)) := by
      simp [hcyx]
    rw [hfx, hfy, indepSum_cons, indepSum_cons, list_filter_comm]
    have hm : w x * (w y * indepSum w ((l.filter fun c => !(coversMask y c)).filter fun c => !(coversMask x c))) =
        w y * (w x * indepSum w ((l.filter fun c => !(coversMask y c)).filter fun c => !(coversMask x c))) := by
      ac_rfl
    rw [Nat.mul_add, Nat.mul_add, hm]
    ac_rfl
  · rw [hcxy, hcyx] at hsym; exact Bool.noConfusion hsym
  · rw [hcxy, hcyx] at hsym; exact Bool.noConfusion hsym
  · have hfx : (y :: l).filter (fun c => !(coversMask x c)) = l.filter (fun c => !(coversMask x c)) := by
      simp [hcxy]
    have hfy : (x :: l).filter (fun c => !(coversMask y c)) = l.filter (fun c => !(coversMask y c)) := by
      simp [hcyx]
    rw [hfx, hfy]
    ac_rfl

private theorem list_filter_perm {α : Type} (p : α → Bool) {l1 l2 : List α} (hp : List.Perm l1 l2) :
    List.Perm (l1.filter p) (l2.filter p) := by
  induction hp with
  | nil => exact List.Perm.nil
  | cons a _ ih =>
    simp only [List.filter_cons]
    cases hpa : p a
    · exact ih
    · exact List.Perm.cons a ih
  | swap a b l =>
    simp only [List.filter_cons]
    cases p a <;> cases p b <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    · exact List.Perm.swap a b _
  | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

theorem indepSum_perm (w : List Bool → Nat) {l1 l2 : List (List Bool)} (hp : List.Perm l1 l2) :
    indepSum w l1 = indepSum w l2 := by
  have aux : ∀ m : Nat, ∀ a b : List (List Bool), a.length ≤ m → List.Perm a b → indepSum w a = indepSum w b := by
    intro m
    induction m with
    | zero =>
      intro a b ha hperm
      cases a with
      | nil =>
        rw [List.Perm.nil_eq hperm]
      | cons _ _ => exact absurd ha (Nat.not_succ_le_zero _)
    | succ m ih =>
      intro a b ha hperm
      induction hperm with
      | nil => rfl
      | cons x hsub _ =>
        have hlen : _ ≤ m := Nat.le_of_succ_le_succ ha
        rw [indepSum_cons, indepSum_cons,
            ih _ _ hlen hsub,
            ih _ _ (Nat.le_trans (List.length_filter_le _ _) hlen) (list_filter_perm _ hsub)]
      | swap x y l => exact indepSum_swap w y x l
      | trans h12 h23 ih1 ih2 =>
        exact (ih1 ha).trans (ih2 (h12.length_eq ▸ ha))
  exact aux l1.length l1 l2 (Nat.le_refl _) hp

theorem indepSum_eq_prod_of_no_edges (w : List Bool → Nat) :
    ∀ l : List (List Bool),
      (∀ a ∈ l, ∀ b ∈ l, coversMask a b = false) →
      indepSum w l = listProd (l.map fun a => 1 + w a)
  | [], _ => rfl
  | a :: as, hno => by
    have hfilt : as.filter (fun c => !(coversMask a c)) = as := by
      apply List.filter_eq_self.mpr
      intro c hc
      simp [hno a List.mem_cons_self c (List.mem_cons_of_mem _ hc)]
    have has : ∀ u ∈ as, ∀ v ∈ as, coversMask u v = false :=
      fun u hu v hv => hno u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    rw [indepSum_cons, hfilt, indepSum_eq_prod_of_no_edges w as has]
    simp only [List.map_cons, listProd]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]

theorem indepSum_clique_append (w : List Bool → Nat) :
    ∀ (cl rest : List (List Bool)),
      (∀ a ∈ cl, ∀ b ∈ cl, a ≠ b → coversMask a b = true) →
      cl.Nodup →
      indepSum w (cl ++ rest) =
        indepSum w rest + listSum (cl.map fun a => w a * indepSum w (rest.filter fun c => !(coversMask a c)))
  | [], rest, _, _ => by simp [listSum]
  | a :: cl', rest, hcl, hnd => by
    have ha_not : a ∉ cl' := (List.nodup_cons.mp hnd).1
    have hcl'_nd : cl'.Nodup := (List.nodup_cons.mp hnd).2
    have hcl' : ∀ u ∈ cl', ∀ v ∈ cl', u ≠ v → coversMask u v = true :=
      fun u hu v hv => hcl u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    have hfilt_cl : cl'.filter (fun c => !(coversMask a c)) = [] := by
      have ha_cov : ∀ u ∈ cl', coversMask a u = true := fun u hu =>
        hcl a List.mem_cons_self u (List.mem_cons_of_mem _ hu) (fun heq => ha_not (heq ▸ hu))
      clear hcl hcl' hnd hcl'_nd ha_not
      induction cl' with
      | nil => rfl
      | cons b bs ihb =>
        have hcov : coversMask a b = true := ha_cov b List.mem_cons_self
        simp only [List.filter_cons, hcov, Bool.not_true]
        exact ihb (fun u hu => ha_cov u (List.mem_cons_of_mem _ hu))
    rw [List.cons_append, indepSum_cons, List.filter_append, hfilt_cl, List.nil_append,
        indepSum_clique_append w cl' rest hcl' hcl'_nd]
    simp only [List.map_cons, listSum]
    ac_rfl

/-! ### Cover Graph Partition Function `Z_Cover n k`, `N1a`, `N1b`, Stabilization, and `D_n` -/

def maskWeight (k : Nat) (m : List Bool) : Nat :=
  aBlock k (m.count false) - 1

def Z_Cover (n k : Nat) : Nat :=
  indepSum (maskWeight k) (allProperMaskLists n)

def abandMasks (n : Nat) : List (List Bool) :=
  (allProperMaskLists n).filter fun m => m.count true == n - 1

def cellsMasks (n : Nat) : List (List Bool) :=
  (allProperMaskLists n).filter fun m => m.count true == 1

def diffuseMasks (n : Nat) : List (List Bool) :=
  (allProperMaskLists n).filter fun m => decide (2 ≤ m.count true ∧ m.count true + 2 ≤ n)

def dInact (k n : Nat) : Nat :=
  indepSum (maskWeight k) (diffuseMasks n)

theorem indepSum_congr (w1 w2 : List Bool → Nat) (l : List (List Bool))
    (hw : ∀ m ∈ l, w1 m = w2 m) : indepSum w1 l = indepSum w2 l := by
  have aux : ∀ len, ∀ l' : List (List Bool), l'.length ≤ len →
      (∀ m ∈ l', w1 m = w2 m) → indepSum w1 l' = indepSum w2 l' := by
    intro len
    induction len with
    | zero =>
      intro l' hl' _
      cases l' with
      | nil => rw [indepSum_nil, indepSum_nil]
      | cons _ _ => exact absurd hl' (Nat.not_succ_le_zero _)
    | succ len ih =>
      intro l' hl' hw'
      cases l' with
      | nil => rw [indepSum_nil, indepSum_nil]
      | cons b bs =>
        rw [indepSum_cons, indepSum_cons]
        have hbs : bs.length ≤ len := Nat.le_of_succ_le_succ hl'
        have hbf : (bs.filter fun c => !(coversMask b c)).length ≤ len :=
          Nat.le_trans (List.length_filter_le _ _) hbs
        rw [hw' b List.mem_cons_self,
            ih bs hbs (fun m hm => hw' m (List.mem_cons_of_mem _ hm)),
            ih _ hbf (fun m hm => hw' m (List.mem_cons_of_mem _ (List.mem_filter.mp hm).1))]
  exact aux l.length l (Nat.le_refl _) hw

theorem dInact_stabilizes (k n : Nat) (hn : 3 ≤ n) (hk : n - 2 ≤ k) :
    dInact k n = dInact (n - 2) n := by
  apply indepSum_congr
  intro m hm
  simp only [diffuseMasks, List.mem_filter, decide_eq_true_eq] at hm
  have hlen : m.length = n := allMasks_length n m (List.mem_filter.mp hm.1).1
  have hcnt : m.count true + m.count false = n := by
    have aux_cnt : ∀ l : List Bool, l.count true + l.count false = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a as iha => cases a <;> simp [List.length_cons] <;> omega
    rw [aux_cnt, hlen]
  have hfalse : m.count false ≤ n - 2 := by omega
  simp only [maskWeight, aBlock_stabilizes k (m.count false) (Nat.le_trans hfalse hk),
    aBlock_stabilizes (n - 2) (m.count false) hfalse]

theorem perm_filter_append_not {α : Type} (p : α → Bool) :
    ∀ l : List α, List.Perm l (l.filter p ++ l.filter fun x => !(p x))
  | [] => List.Perm.nil
  | a :: as => by
    have ih := perm_filter_append_not p as
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.not_false]
      exact List.Perm.trans (List.Perm.cons a ih) List.perm_middle.symm
    · simp only [Bool.not_true]
      exact List.Perm.cons a ih

theorem natChoose_allMasks_count (n j : Nat) :
    ((allMasks n).filter fun m => m.count true == j).length = natChoose n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j' => rfl
  | succ n ih =>
    simp only [allMasks, List.filter_append, List.length_append]
    have h1 : (((allMasks n).map (true :: ·)).filter fun m => m.count true == j).length =
        match j with | 0 => 0 | j' + 1 => natChoose n j' := by
      cases j with
      | zero =>
        clear ih
        induction allMasks n with
        | nil => rfl
        | cons a as iha =>
          have hct : ((true :: a).count true == 0) = false := by simp
          simp [List.map_cons, iha]
      | succ j' =>
        dsimp only
        rw [← ih j']
        clear ih
        induction allMasks n with
        | nil => rfl
        | cons a as iha =>
          have hct : ((true :: a).count true == j' + 1) = (a.count true == j') := by
            simp only [List.count_cons]; rfl
          simp only [List.map_cons, List.filter_cons, hct]
          cases (a.count true == j') <;> simp [iha]
    have h0 : (((allMasks n).map (false :: ·)).filter fun m => m.count true == j).length = natChoose n j := by
      rw [← ih j]
      clear ih h1
      induction allMasks n with
      | nil => rfl
      | cons a as iha =>
        have hcf : (false :: a).count true = a.count true := rfl
        simp only [List.map_cons, List.filter_cons, hcf]
        cases (a.count true == j) <;> simp [iha]
    cases j with
    | zero => dsimp only at h1; rw [h0, h1, Nat.add_zero]; cases n <;> rfl
    | succ j' => dsimp only at h1; rw [h0, h1]; rfl

/-! ### Exact Petersen `KG(5, 2)` Verification, `D4`/`D5` Non-Integrality, and Finite Anchors -/

/-- Layer-2 vertices of `KG(5, 2)` (`|B| = 2`, 10 vertices). -/
def layer2Masks5 : List (List Bool) :=
  (allMasks 5).filter fun m => m.count true == 2

/-- Disjointness / `KG(5, 2)` cover-edge count (`15` edges in Layer 3 / `KG(5, 2)`). -/
def kg52EdgeCount : Nat :=
  let vs := layer2Masks5
  ((vs.flatMap fun u => (vs.filter fun v => coversMask (u.map (!·)) (v.map (!·))).map fun _ => 1).length) / 2

/-- Structural fuel helper for `petersenCoeff` (fast kernel reduction). -/
def petersenCountSizeAux : Nat → Nat → List (List Bool) → Nat
  | _, sz, [] => if sz = 0 then 1 else 0
  | 0, sz, _ => if sz = 0 then 1 else 0
  | fuel + 1, sz, b :: bs =>
    petersenCountSizeAux fuel sz bs +
    match sz with
    | 0 => 0
    | sz' + 1 => petersenCountSizeAux fuel sz' (bs.filter fun c => !(coversMask b c))

/-- `KG(5, 2)` independence polynomial `[1, 10, 30, 30, 5]` computed directly on 10 vertices! -/
def petersenCoeff (k_indep : Nat) : Nat :=
  let vs := layer2Masks5.map (fun u => u.map (!·))
  petersenCountSizeAux vs.length k_indep vs

theorem petersen_vertex_count : layer2Masks5.length = 10 := by decide
theorem petersen_edge_count : kg52EdgeCount = 15 := by decide
theorem petersen_indep_poly_exact :
    [petersenCoeff 0, petersenCoeff 1, petersenCoeff 2, petersenCoeff 3, petersenCoeff 4, petersenCoeff 5] =
      [1, 10, 30, 30, 5, 0] := by decide

/-- Closed-form `N1b` Petersen-corona polynomial for `dInact k 5`. -/
def dInact5Formula (k : Nat) : Nat :=
  let w3 := aBlock k 2 - 1
  let a3 := aBlock k 3
  1 * a3 ^ 10 + 10 * w3 * a3 ^ 9 + 30 * w3 ^ 2 * a3 ^ 8 + 30 * w3 ^ 3 * a3 ^ 7 + 5 * w3 ^ 4 * a3 ^ 6

/-- Closed-form `n = 4` diffuse factor `(2 * aBlock k 2 - 1)^3`. -/
def dInact4Formula (k : Nat) : Nat :=
  (2 * aBlock k 2 - 1) ^ 3

theorem dAct_3_eq_1 (k : Nat) : dAct k 3 = 1 := rfl
theorem dInact_3_eq_1 (k : Nat) : dInact k 3 = 1 := by
  have hmt : diffuseMasks 3 = [] := by decide
  rw [dInact, hmt, indepSum_nil]

theorem N1a_n4_stabilizes (k : Nat) (hk : 3 ≤ k) :
    lawN k 4 = lawN 3 4 ∧ dInact4Formula k = dInact4Formula 3 ∧ dAct k 4 = dAct 3 4 := by
  refine ⟨?_, ?_, dAct_stabilizes k 4 (by decide) (by omega)⟩
  · simp only [lawN, eCell_stabilizes k 4 (by decide) (by omega)]
  · have h2 : aBlock k 2 = aBlock 2 2 := aBlock_stabilizes k 2 (by omega)
    have h2' : aBlock 3 2 = aBlock 2 2 := aBlock_stabilizes 3 2 (by decide)
    simp only [dInact4Formula, h2, h2']

theorem N1a_n5_stabilizes (k : Nat) (hk : 4 ≤ k) :
    lawN k 5 = lawN 4 5 ∧ dInact5Formula k = dInact5Formula 4 ∧ dAct k 5 = dAct 4 5 := by
  refine ⟨?_, ?_, dAct_stabilizes k 5 (by decide) (by omega)⟩
  · simp only [lawN, eCell_stabilizes k 5 (by decide) (by omega)]
  · have h2 : aBlock k 2 = aBlock 2 2 := aBlock_stabilizes k 2 (by omega)
    have h2' : aBlock 4 2 = aBlock 2 2 := aBlock_stabilizes 4 2 (by decide)
    have h3 : aBlock k 3 = aBlock 3 3 := aBlock_stabilizes k 3 (by omega)
    have h3' : aBlock 4 3 = aBlock 3 3 := aBlock_stabilizes 4 3 (by decide)
    simp only [dInact5Formula, h2, h2', h3, h3']

/-- `D_4(k) ∉ ℤ` for ALL `k ≥ 1`: remainder `(8 * (dInact_4 - dAct_4)) % (e_k + 8) ≠ 0`. -/
theorem D4_non_integer_all_k (k : Nat) (hk : 1 ≤ k) :
    (8 * (dInact4Formula k - dAct k 4)) % (eCell k 4 + 8) ≠ 0 := by
  by_cases h1 : k = 1
  · subst h1; decide
  · by_cases h2 : k = 2
    · subst h2; decide
    · have hk3 : 3 ≤ k := by omega
      have hst := N1a_n4_stabilizes k hk3
      have hmod3 : (8 * (dInact4Formula 3 - dAct 3 4)) % (eCell 3 4 + 8) ≠ 0 := by decide
      simpa [hst.1, hst.2.1, hst.2.2, lawN, eCell_stabilizes k 4 (by decide) hk3] using hmod3

/-- `D_5(k) ∉ ℤ` for ALL `k ≥ 1`: remainder `(10 * (dInact_5 - dAct_5)) % (e_k + 10) ≠ 0`. -/
theorem D5_non_integer_all_k (k : Nat) (hk : 1 ≤ k) :
    (10 * (dInact5Formula k - dAct k 5)) % (eCell k 5 + 10) ≠ 0 := by
  by_cases h1 : k = 1
  · subst h1; decide
  · by_cases h2 : k = 2
    · subst h2; decide
    · by_cases h3 : k = 3
      · subst h3; decide
      · have hk4 : 4 ≤ k := by omega
        have hst := N1a_n5_stabilizes k hk4
        have hmod4 : (10 * (dInact5Formula 4 - dAct 4 5)) % (eCell 4 5 + 10) ≠ 0 := by decide
        simpa [hst.2.1, hst.2.2, eCell_stabilizes k 5 (by decide) hk4] using hmod4

/-- Exact `Z_Cover` closed form via `N1a` for `n = 4, 5` (checked equal to `Z_Cover` at `n = 3, 4`). -/
def Z_Cover_n1a (n k : Nat) : Nat :=
  (eCell k n) ^ (n - 1) * (eCell k n * (if n = 3 then 1 else if n = 4 then dInact4Formula k else dInact5Formula k) + 2 * n * dAct k n)

theorem O_1_k_eq_2 (k : Nat) (hk : 1 ≤ k) : evenCount k 1 * Z_Cover 1 k = 2 := by
  have he : evenCount k 1 = 2 := by
    rw [evenCount, Nat.min_eq_right hk]
    rfl
  have hmt : allProperMaskLists 1 = [] := by decide
  have hz : Z_Cover 1 k = 1 := by rw [Z_Cover, hmt, indepSum_nil]
  rw [he, hz]

theorem anchor_O_2_1 : evenCount 1 2 * Z_Cover 2 1 = 20 := by decide
theorem anchor_O_2_2 : evenCount 2 2 * Z_Cover 2 2 = 80 := by decide
theorem anchor_Z_3_1 : Z_Cover 3 1 = 1215 := by decide
theorem anchor_O_3_1 : evenCount 1 3 * Z_Cover 3 1 = 19440 := by decide
theorem anchor_Z_3_2 : Z_Cover 3 2 = 103275 := by decide
theorem anchor_Z_3_3 : Z_Cover 3 3 = 103275 := by decide
theorem anchor_n4_n1a_k1 : Z_Cover 4 1 = Z_Cover_n1a 4 1 := by decide
theorem anchor_n4_n1a_k2 : Z_Cover 4 2 = Z_Cover_n1a 4 2 := by decide
theorem anchor_L_4_1 : lawN 1 4 = 81 ^ 3 * 89 := by decide
theorem anchor_O_4_1 : evenCount 1 4 * Z_Cover_n1a 4 1 = 54934503471360 := by decide
theorem anchor_O_4_2_50digits :
    evenCount 2 4 * Z_Cover_n1a 4 2 = 33366471066190860977172381696000000000000000000000 := by decide
theorem anchor_e_5_5 : eCell 5 5 = 3 ^ 8 * 5 ^ 28 * 7 ^ 12 * 9 := by decide
theorem anchor_n5_tier_separation :
    Z_Cover_n1a 5 4 = Z_Cover_n1a 5 5 ∧ evenCount 4 5 < evenCount 5 5 := by
  constructor <;> decide

/-! ### Part A: Exact Profile Cardinality `|O_{k,n}| = F(k, n) * Z_{Cover_n}(w)` -/

private theorem nodup_pmap_inj {α β : Type} {P : α → Prop} (l : List α)
    (f : ∀ a, P a → β) (hP : ∀ a ∈ l, P a) (hl : l.Nodup)
    (hinj : ∀ a1 h1 a2 h2, f a1 h1 = f a2 h2 → a1 = a2) : (l.pmap f hP).Nodup := by
  induction l with
  | nil => simp [List.pmap]
  | cons a as ih =>
    rw [List.pmap, List.nodup_cons]
    have ha : a ∉ as := (List.nodup_cons.mp hl).1
    have has : as.Nodup := (List.nodup_cons.mp hl).2
    refine ⟨?_, ih (fun x hx => hP x (List.mem_cons_of_mem _ hx)) has⟩
    intro hmem
    rw [List.mem_pmap] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    exact ha ((hinj x _ a _ hfx) ▸ hx)

private theorem map_pmap_eq_map {α β γ : Type} {P : α → Prop} (l : List α)
    (f : ∀ a, P a → β) (g : β → γ) (k : α → γ) (hP : ∀ a ∈ l, P a)
    (heq : ∀ a h, g (f a h) = k a) : (l.pmap f hP).map g = l.map k := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.pmap, List.map_cons, List.map_cons, heq a _, ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))]

theorem enumCanonParts_nodup (n k : Nat) (inJ : Fin n → Bool) (hne : ∃ i, inJ i = true) :
    (enumCanonParts n k inJ hne).Nodup :=
  nodup_pmap_inj (enumPartialRaw n k inJ n) _ _ (enumPartialRaw_nodup n k inJ n)
    (fun _ _ _ _ h => congrArg CanonPart.raw h)

theorem allEvenDescs_nodup (n k : Nat) (hn : 0 < n) : (allEvenDescs n k hn).Nodup :=
  enumCanonParts_nodup n k (fun _ => true) ⟨⟨0, hn⟩, rfl⟩

private theorem map_enumCanonParts_b (n k : Nat) (inJ : Fin n → Bool) (hne : ∃ i, inJ i = true) :
    (enumCanonParts n k inJ hne).map CanonPart.b = (enumPartialRaw n k inJ n).map RawPart.b :=
  map_pmap_eq_map (enumPartialRaw n k inJ n) _ CanonPart.b RawPart.b _ (fun _ _ => rfl)

private theorem filter_map_length {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter fun x => p (f x)).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private theorem stirling2_zero_of_lt' (a c : Nat) (h : a < c) : stirling2 a c = 0 := by
  induction a generalizing c with
  | zero => cases c with | zero => exact absurd h (Nat.not_lt_zero _) | succ _ => rfl
  | succ a' ih =>
    cases c with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ c' =>
      simp only [stirling2]
      rw [ih (c' + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ h)), ih c' (Nat.lt_of_succ_lt_succ h)]
      simp only [Nat.mul_zero, Nat.add_zero]

theorem listProd_enumCanonParts_eq_prod1To (n k : Nat) (inJ : Fin n → Bool)
    (hne : ∃ i, inJ i = true) (f : Nat → Nat) :
    listProd ((enumCanonParts n k inJ hne).map fun p => f p.b) =
      prod1To (min k (countTrue inJ)) fun b => (f b) ^ (stirling2 (countTrue inJ) b * 2 ^ (countTrue inJ - b)) := by
  have hmap : ((enumCanonParts n k inJ hne).map fun p => f p.b) =
      ((enumPartialRaw n k inJ n).map RawPart.b).map f := by
    have hcomp : (fun p : CanonPart n k inJ => f p.b) = f ∘ CanonPart.b := rfl
    rw [hcomp, ← List.map_map, map_enumCanonParts_b, List.map_map]
  rw [hmap]
  have hbounds : ∀ b ∈ (enumPartialRaw n k inJ n).map RawPart.b, 1 ≤ b ∧ b ≤ k := by
    intro b hb
    simp only [List.mem_map] at hb
    rcases hb with ⟨r, hr, rfl⟩
    have hv := enumPartialRaw_valid n k inJ n r hr
    exact ⟨validPartial_b_pos_of_exists hv hne, hv.2.2.2.1⟩
  rw [listProd_group_by_b k _ f hbounds]
  have hcongr : prod1To k (fun b => f b ^ (((enumPartialRaw n k inJ n).map RawPart.b).filter (· == b)).length) =
      prod1To k (fun b => f b ^ (stirling2 (countTrue inJ) b * 2 ^ (countTrue inJ - b))) := by
    apply prod1To_congr
    intro b _ hbk
    rw [filter_map_length]
    have hc := enumPartialRaw_count_b n k inJ n b hbk
    rw [countTrueUpto_eq_countTrue] at hc
    rw [hc]
  rw [hcongr]
  apply prod1To_min_stabilize
  intro b hb
  rw [stirling2_zero_of_lt' (countTrue inJ) b hb, Nat.zero_mul, Nat.pow_zero]

def evenProfileCard (n k : Nat) (hn : 0 < n) : Nat :=
  listProd ((allEvenDescs n k hn).map fun σ => 2 * σ.b)

private theorem countTrue_const_true (n : Nat) : countTrue (fun _ : Fin n => true) = n := by
  unfold countTrue
  have aux : ∀ l : List (Fin n), l.countP (fun _ => true) = l.length := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
  rw [aux, List.length_finRange]

theorem evenProfileCount_eq_evenCount (n k : Nat) (hn : 0 < n) :
    evenProfileCard n k hn = evenCount k n := by
  unfold evenProfileCard allEvenDescs evenCount
  rw [listProd_enumCanonParts_eq_prod1To n k (fun _ => true) ⟨⟨0, hn⟩, rfl⟩ (fun b => 2 * b),
      countTrue_const_true]

theorem countTrue_eq_list_count (n : Nat) (l : List Bool) (hl : l.length = n) (target : Bool) :
    countTrue (fun i : Fin n => Bool.beq (listGetBool l i.val) target) = l.count target := by
  unfold countTrue
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ _ => exact absurd hl (Nat.noConfusion)
  | succ n ih =>
    cases l with
    | nil => exact absurd hl (Nat.noConfusion)
    | cons a as =>
      have hsucc : List.finRange (n + 1) = ⟨0, Nat.zero_lt_succ n⟩ :: (List.finRange n).map Fin.succ :=
        List.finRange_succ
      rw [hsucc, List.countP_cons, List.countP_map]
      have htail : (List.finRange n).countP ((fun i : Fin (n + 1) => Bool.beq (listGetBool (a :: as) i.val) target) ∘ Fin.succ) =
          as.count target :=
        ih as (Nat.succ.inj hl)
      rw [htail]
      simp only [listGetBool, List.count_cons]
      cases a <;> cases target <;> rfl

def gapMaskOptions (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n) : Nat :=
  let hj := (allProperMaskLists_spec hm).2.2
  listProd ((enumCanonParts n k (fun i => !(listGetBool m i.val))
    (let ⟨j, hjj⟩ := hj; ⟨j, by simp [hjj]⟩)).map fun p => 2 * p.b + 1)

theorem gapMaskOptions_eq_aBlock (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n) :
    gapMaskOptions n k m hm = aBlock k (m.count false) := by
  unfold gapMaskOptions aBlock
  have hlen : m.length = n := (allProperMaskLists_spec hm).1
  have hinj : (fun i : Fin n => !(listGetBool m i.val)) = (fun i : Fin n => Bool.beq (listGetBool m i.val) false) := by
    funext i; cases listGetBool m i.val <;> rfl
  dsimp only
  rw [listProd_enumCanonParts_eq_prod1To n k (fun i => !(listGetBool m i.val)) _ (fun b => 2 * b + 1)]
  have hcnt : countTrue (fun i : Fin n => !(listGetBool m i.val)) = m.count false := by
    rw [hinj, countTrue_eq_list_count n m hlen false]
  rw [hcnt]

theorem gapMaskWeight_eq_maskWeight (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n) :
    gapMaskOptions n k m hm - 1 = maskWeight k m := by
  rw [gapMaskOptions_eq_aBlock n k m hm]; rfl

/-- Structural enumerator of all independent sets of `coversMask` in `l`. -/
def allIndepSubsetsAux : Nat → List (List Bool) → List (List (List Bool))
  | _, [] => [[]]
  | 0, _ => [[]]
  | fuel + 1, b :: bs =>
    allIndepSubsetsAux fuel bs ++ (allIndepSubsetsAux fuel (bs.filter fun c => !(coversMask b c))).map (b :: ·)

private theorem allIndepSubsetsAux_eq_of_le :
    ∀ f1 f2 (bs : List (List Bool)), bs.length ≤ f1 → bs.length ≤ f2 →
      allIndepSubsetsAux f1 bs = allIndepSubsetsAux f2 bs := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 bs h1 h2
    cases bs with
    | nil => cases f2 <;> rfl
    | cons _ _ => exact absurd h1 (Nat.not_succ_le_zero _)
  | succ f1 ih =>
    intro f2 bs h1 h2
    cases bs with
    | nil => cases f2 <;> rfl
    | cons b bs' =>
      cases f2 with
      | zero => exact absurd h2 (Nat.not_succ_le_zero _)
      | succ f2 =>
        simp only [allIndepSubsetsAux]
        have hbs1 : bs'.length ≤ f1 := Nat.le_of_succ_le_succ h1
        have hbs2 : bs'.length ≤ f2 := Nat.le_of_succ_le_succ h2
        have hbf1 : (bs'.filter fun c => !(coversMask b c)).length ≤ f1 := Nat.le_trans (List.length_filter_le _ _) hbs1
        have hbf2 : (bs'.filter fun c => !(coversMask b c)).length ≤ f2 := Nat.le_trans (List.length_filter_le _ _) hbs2
        rw [ih f2 bs' hbs1 hbs2, ih f2 _ hbf1 hbf2]

def allIndepSubsets (l : List (List Bool)) : List (List (List Bool)) :=
  allIndepSubsetsAux l.length l

theorem allIndepSubsets_nil : allIndepSubsets [] = [[]] := rfl

theorem allIndepSubsets_cons (b : List Bool) (bs : List (List Bool)) :
    allIndepSubsets (b :: bs) =
      allIndepSubsets bs ++ (allIndepSubsets (bs.filter fun c => !(coversMask b c))).map (b :: ·) := by
  unfold allIndepSubsets
  dsimp only [List.length_cons, allIndepSubsetsAux]
  rw [allIndepSubsetsAux_eq_of_le bs.length (bs.filter fun c => !(coversMask b c)).length
    (bs.filter fun c => !(coversMask b c)) (List.length_filter_le _ _) (Nat.le_refl _)]

private theorem listSum_append (l1 l2 : List Nat) : listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, Nat.add_assoc]

private theorem listSum_mul_left (c : Nat) (l : List Nat) : c * listSum l = listSum (l.map (c * ·)) := by
  induction l with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, Nat.mul_add, ih]

theorem indepSum_eq_sum_allIndepSubsets (w : List Bool → Nat) (l : List (List Bool)) :
    indepSum w l = listSum ((allIndepSubsets l).map fun S => listProd (S.map w)) := by
  have aux : ∀ m : Nat, ∀ a : List (List Bool), a.length ≤ m →
      indepSum w a = listSum ((allIndepSubsets a).map fun S => listProd (S.map w)) := by
    intro m
    induction m with
    | zero =>
      intro a ha
      cases a with
      | nil => simp [indepSum_nil, allIndepSubsets_nil, listSum, listProd]
      | cons _ _ => exact absurd ha (Nat.not_succ_le_zero _)
    | succ m ih =>
      intro a ha
      cases a with
      | nil => simp [indepSum_nil, allIndepSubsets_nil, listSum, listProd]
      | cons b bs =>
        have hbs : bs.length ≤ m := Nat.le_of_succ_le_succ ha
        have hbf : (bs.filter fun c => !(coversMask b c)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hbs
        rw [indepSum_cons, allIndepSubsets_cons, List.map_append, listSum_append,
            ih bs hbs, ih _ hbf, listSum_mul_left, List.map_map, List.map_map]
        rfl
  exact aux l.length l (Nat.le_refl _)

theorem gapDesc_mask_mem_allProper {n k : Nat} (g : GapDesc n k) :
    g.mask ∈ allProperMaskLists n := by
  obtain ⟨l, hl, hlen, hfl⟩ := allProperMaskLists_complete n g.inB g.hasB g.hasJ
  have heq : l = g.mask := list_bool_ext_fin hlen g.mask_len hfl
  exact heq ▸ hl

theorem Spec_iff_indep_active_masks {n k : Nat} (p : Profile n k) :
    Spec p ↔ ∀ g h : GapDesc n k, coversMask g.mask h.mask = true → p.gap g = none ∨ p.gap h = none := by
  constructor
  · intro hp g h hcov
    exact hp.2 g h ((coversMask_true_iff_Fin g.mask_len h.mask_len).mp hcov)
  · intro hind
    refine ⟨⟨specC1_always p, specC2_always p, ?_⟩, ?_⟩
    · intro g h _ hcov
      exact hind g h ((coversMask_true_iff_Fin g.mask_len h.mask_len).mpr hcov)
    · intro g h hcov
      exact hind g h ((coversMask_true_iff_Fin g.mask_len h.mask_len).mpr hcov)

def gapMaskActiveCard (n k : Nat) (m : List Bool) : Nat :=
  listProd ((enumPartialRaw n k (fun i : Fin n => !(listGetBool m i.val)) n).map fun r => 2 * r.b + 1) - 1

theorem gapMaskActiveCard_eq_options (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n) :
    gapMaskActiveCard n k m = gapMaskOptions n k m hm - 1 := by
  unfold gapMaskActiveCard gapMaskOptions enumCanonParts
  dsimp only
  congr 2
  exact (map_pmap_eq_map (enumPartialRaw n k _ n) _ (fun p : CanonPart n k _ => 2 * p.b + 1) (fun r => 2 * r.b + 1) _ (fun _ _ => rfl)).symm

theorem gapMaskActiveCard_eq_maskWeight (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n) :
    gapMaskActiveCard n k m = maskWeight k m := by
  rw [gapMaskActiveCard_eq_options n k m hm, gapMaskWeight_eq_maskWeight n k m hm]

theorem card_Spec_eq_F_mul_Z (n k : Nat) (hn : 0 < n) :
    evenProfileCard n k hn *
      listSum ((allIndepSubsets (allProperMaskLists n)).map fun S =>
        listProd (S.map (gapMaskActiveCard n k))) =
      evenCount k n * Z_Cover n k := by
  rw [evenProfileCount_eq_evenCount, ← indepSum_eq_sum_allIndepSubsets]
  congr 1
  exact indepSum_congr (gapMaskActiveCard n k) (maskWeight k) (allProperMaskLists n)
    (fun m hm => gapMaskActiveCard_eq_maskWeight n k m hm)

/-! ### Part B: Symbolic `N1a` Two-Branch Theorem (`n ≥ 3`), Strict Two-Valuedness (`n ≥ 4`), & `D_n` -/

theorem eCell_pos (k n : Nat) : 1 ≤ eCell k n := by
  unfold eCell
  split
  · exact Nat.le_refl 1
  · exact aBlock_pos k (n - 1)

private theorem count_true_true (as : List Bool) : (true :: as).count true = as.count true + 1 := by
  rw [List.count_cons]; rfl

private theorem count_true_false (as : List Bool) : (false :: as).count true = as.count true := by
  rw [List.count_cons]; rfl

private theorem count_false_false (as : List Bool) : (false :: as).count false = as.count false + 1 := by
  rw [List.count_cons]; rfl

private theorem count_false_true (as : List Bool) : (true :: as).count false = as.count false := by
  rw [List.count_cons]; rfl

private theorem listBool_count_add (m : List Bool) : m.count true + m.count false = m.length := by
  induction m with
  | nil => rfl
  | cons a as ih =>
    cases a
    · rw [count_true_false, count_false_false, List.length_cons]; omega
    · rw [count_true_true, count_false_true, List.length_cons]; omega

private theorem nodup_filter_of_nodup {α : Type} (l : List α) (p : α → Bool) (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ha : a ∉ as := (List.nodup_cons.mp hl).1
    have has : as.Nodup := (List.nodup_cons.mp hl).2
    simp only [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ite_false]; exact ih has
    · simp only [ite_true, List.nodup_cons]
      exact ⟨fun hm => ha (List.mem_filter.mp hm).1, ih has⟩

theorem allMasks_nodup (n : Nat) : (allMasks n).Nodup := by
  induction n with
  | zero =>
    unfold allMasks
    simp only [List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self]
  | succ n ih =>
    rw [allMasks, List.nodup_append]
    refine ⟨list_nodup_map_inj _ (false :: ·) ih (fun _ _ _ _ h => (List.cons.inj h).2),
      list_nodup_map_inj _ (true :: ·) ih (fun _ _ _ _ h => (List.cons.inj h).2), ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, rfl⟩
    exact Bool.noConfusion (List.cons.inj hxy).1

theorem allProperMaskLists_nodup (n : Nat) : (allProperMaskLists n).Nodup :=
  nodup_filter_of_nodup (allMasks n) _ (allMasks_nodup n)

theorem abandMasks_nodup (n : Nat) : (abandMasks n).Nodup :=
  nodup_filter_of_nodup (allProperMaskLists n) _ (allProperMaskLists_nodup n)

private theorem listBool_count_pos_of_get (m : List Bool) (target : Bool) (i : Nat)
    (hi : i < m.length) (hget : listGetBool m i = target) : 1 ≤ m.count target := by
  induction m generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [listGetBool] at hget
      rw [hget, List.count_cons]
      cases target <;> simp <;> omega
    | succ i' =>
      have hcnt := ih i' (Nat.lt_of_succ_lt_succ hi) hget
      rw [List.count_cons]
      omega

private theorem listBool_exists_get_of_count_pos (m : List Bool) (target : Bool)
    (hc : 1 ≤ m.count target) : ∃ i, i < m.length ∧ listGetBool m i = target := by
  induction m with
  | nil => exact absurd hc (Nat.not_succ_le_zero _)
  | cons a as ih =>
    cases a <;> cases target
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · have hcount : as.count true = (false :: as).count true := (count_true_false as).symm
      obtain ⟨i, hi, hget⟩ := ih (hcount ▸ hc)
      exact ⟨i + 1, Nat.succ_lt_succ hi, hget⟩
    · have hcount : as.count false = (true :: as).count false := (count_false_true as).symm
      obtain ⟨i, hi, hget⟩ := ih (hcount ▸ hc)
      exact ⟨i + 1, Nat.succ_lt_succ hi, hget⟩
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩

theorem allProperMaskLists_count_bounds {n : Nat} {m : List Bool} (hm : m ∈ allProperMaskLists n) :
    1 ≤ m.count true ∧ m.count true + 1 ≤ n := by
  obtain ⟨hlen, ⟨i, hi⟩, ⟨j, hj⟩⟩ := allProperMaskLists_spec hm
  have ht : 1 ≤ m.count true := listBool_count_pos_of_get m true i.val (hlen ▸ i.isLt) hi
  have hf : 1 ≤ m.count false := listBool_count_pos_of_get m false j.val (hlen ▸ j.isLt) hj
  have hadd := listBool_count_add m
  exact ⟨ht, by rw [← hlen, ← hadd]; exact Nat.add_le_add_left hf _⟩

private theorem list_filter_filter_eq {α : Type} (l : List α) (p1 p2 : α → Bool) :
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

private theorem list_filter_ext_mem {α : Type} (l : List α) (p1 p2 : α → Bool)
    (heq : ∀ x ∈ l, p1 x = p2 x) : l.filter p1 = l.filter p2 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := heq a List.mem_cons_self
    have has := ih (fun x hx => heq x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, ha, has]

theorem allMasks_mem_proper_of_bounds {n : Nat} {m : List Bool} (hm : m ∈ allMasks n)
    (h1 : 1 ≤ m.count true) (h2 : m.count true + 1 ≤ n) : m ∈ allProperMaskLists n := by
  have hlen := allMasks_length n m hm
  have hadd := listBool_count_add m
  have hf : 1 ≤ m.count false := by omega
  obtain ⟨i, hi, hgi⟩ := listBool_exists_get_of_count_pos m true h1
  obtain ⟨j, hj, hgj⟩ := listBool_exists_get_of_count_pos m false hf
  simp only [allProperMaskLists, List.mem_filter, Bool.and_eq_true, List.any_eq_true]
  refine ⟨hm, ⟨⟨i, hlen ▸ hi⟩, List.mem_finRange _, hgi⟩,
    ⟨⟨j, hlen ▸ hj⟩, List.mem_finRange _, by simp [hgj]⟩⟩

theorem allProperMaskLists_perm_layers (n : Nat) (hn : 3 ≤ n) :
    List.Perm (allProperMaskLists n) (abandMasks n ++ (diffuseMasks n ++ cellsMasks n)) := by
  have p1 := perm_filter_append_not (fun m : List Bool => m.count true == n - 1) (allProperMaskLists n)
  let rest := (allProperMaskLists n).filter fun m => !(m.count true == n - 1)
  have p2 := perm_filter_append_not (fun m : List Bool => decide (2 ≤ m.count true ∧ m.count true + 2 ≤ n)) rest
  have hdiff : rest.filter (fun m => decide (2 ≤ m.count true ∧ m.count true + 2 ≤ n)) = diffuseMasks n := by
    dsimp only [rest, diffuseMasks]
    rw [list_filter_filter_eq]
    apply list_filter_ext_mem
    intro m _
    cases hd : decide (2 ≤ m.count true ∧ m.count true + 2 ≤ n)
    · rw [Bool.and_false]
    · have hbd : 2 ≤ m.count true ∧ m.count true + 2 ≤ n := decide_eq_true_eq.mp hd
      have hne : m.count true ≠ n - 1 := by
        have hlt : m.count true + 1 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hbd.2
        intro heq
        rw [heq] at hlt
        exact Nat.ne_of_lt hlt (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hn))
      have hbf : (m.count true == n - 1) = false := (nat_beq_false_iff _ _).mpr hne
      rw [hbf]; rfl
  have hcells : rest.filter (fun m => !(decide (2 ≤ m.count true ∧ m.count true + 2 ≤ n))) = cellsMasks n := by
    dsimp only [rest, cellsMasks]
    rw [list_filter_filter_eq]
    apply list_filter_ext_mem
    intro m hm
    have hb := allProperMaskLists_count_bounds hm
    cases h1 : (m.count true == 1)
    · have h1ne : m.count true ≠ 1 := (nat_beq_false_iff _ _).mp h1
      cases htop : (m.count true == n - 1)
      · have hne : m.count true ≠ n - 1 := (nat_beq_false_iff _ _).mp htop
        have h2 : 2 ≤ m.count true := by omega
        have h3 : m.count true + 2 ≤ n := by omega
        have hd : decide (2 ≤ m.count true ∧ m.count true + 2 ≤ n) = true :=
          decide_eq_true_eq.mpr ⟨h2, h3⟩
        rw [hd]; rfl
      · rfl
    · have heq1 : m.count true = 1 := (nat_beq_eq_true_iff _ _).mp h1
      have hne : m.count true ≠ n - 1 := by omega
      have hbf : (m.count true == n - 1) = false := (nat_beq_false_iff _ _).mpr hne
      have hnd : decide (2 ≤ m.count true ∧ m.count true + 2 ≤ n) = false := by
        cases hd : decide (2 ≤ m.count true ∧ m.count true + 2 ≤ n)
        · rfl
        · have hbd := decide_eq_true_eq.mp hd
          rw [heq1] at hbd
          exact absurd hbd.1 (by decide)
      rw [hbf, hnd]; rfl
  have hrest : List.Perm rest (diffuseMasks n ++ cellsMasks n) := by
    rw [← hdiff, ← hcells]
    exact p2
  exact p1.trans (List.Perm.append_left (abandMasks n) hrest)

private theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ a b, a < b → natChoose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => exact absurd hb (Nat.not_lt_zero _) | succ _ => rfl
      | succ a' iha =>
        intro b hb
        cases b with
        | zero => exact absurd hb (Nat.not_lt_zero _)
        | succ b' =>
          simp only [natChoose]
          rw [iha (b' + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hb)), iha b' (Nat.lt_of_succ_lt_succ hb)]
    simp only [natChoose, hgt n (n + 1) (Nat.lt_succ_self n), ih]

private theorem natChoose_one (n : Nat) (hn : 1 ≤ n) : natChoose n 1 = n := by
  induction n with
  | zero => exact absurd hn (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      rw [natChoose, ih (Nat.succ_pos n')]
      have h0 : natChoose (n' + 1) 0 = 1 := rfl
      rw [h0]

private theorem natChoose_sub_one (n : Nat) (hn : 1 ≤ n) : natChoose n (n - 1) = n := by
  induction n with
  | zero => exact absurd hn (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      have hsub : n' + 1 + 1 - 1 = n' + 1 := rfl
      have hsub' : n' + 1 - 1 = n' := rfl
      have hrec := ih (Nat.succ_pos n')
      rw [hsub'] at hrec
      rw [hsub, natChoose, natChoose_self (n' + 1), hrec]
      omega

private theorem filter_allProper_count_eq_allMasks (n j : Nat) (h1 : 1 ≤ j) (h2 : j + 1 ≤ n) :
    (allProperMaskLists n).filter (fun m => m.count true == j) = (allMasks n).filter (fun m => m.count true == j) := by
  unfold allProperMaskLists
  rw [list_filter_filter_eq]
  apply list_filter_ext_mem
  intro m hm
  cases hc : (m.count true == j)
  · simp [Bool.and_false]
  · have heq := (nat_beq_eq_true_iff _ _).mp hc
    have hmem : m ∈ allProperMaskLists n := allMasks_mem_proper_of_bounds hm (heq ▸ h1) (heq ▸ h2)
    have hfilt := (List.mem_filter.mp hmem).2
    simp [hfilt]

theorem abandMasks_length (n : Nat) (hn : 2 ≤ n) : (abandMasks n).length = n := by
  unfold abandMasks
  rw [filter_allProper_count_eq_allMasks n (n - 1) (by omega) (by omega),
      natChoose_allMasks_count, natChoose_sub_one n (by omega)]

theorem cellsMasks_length (n : Nat) (hn : 2 ≤ n) : (cellsMasks n).length = n := by
  unfold cellsMasks
  rw [filter_allProper_count_eq_allMasks n 1 (Nat.le_refl 1) hn,
      natChoose_allMasks_count, natChoose_one n (by omega)]

private theorem listBool_all_true_of_count (l : List Bool) (hc : l.count true = l.length) :
    ∀ j, j < l.length → listGetBool l j = true := by
  induction l with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons a as ih =>
    intro j hj
    cases a with
    | false =>
      have hcnt : (false :: as).count true = as.count true := rfl
      have hlen : (false :: as).length = as.length + 1 := rfl
      have hle : as.count true ≤ as.length := (listBool_count_add as) ▸ Nat.le_add_right _ _
      omega
    | true =>
      have hcas : as.count true = as.length := by
        rw [count_true_true, List.length_cons] at hc; omega
      cases j with
      | zero => rfl
      | succ j' => exact ih hcas j' (Nat.lt_of_succ_lt_succ hj)

private theorem list_bool_ext_idx (l1 l2 : List Bool) (hl : l1.length = l2.length)
    (heq : ∀ i < l1.length, listGetBool l1 i = listGetBool l2 i) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => exact absurd hl (fun h => Nat.noConfusion h)
  | cons a as ih =>
    cases l2 with
    | nil => exact absurd hl (fun h => Nat.noConfusion h)
    | cons b bs =>
      have h0 : a = b := heq 0 (Nat.zero_lt_succ _)
      have htl : as = bs := ih bs (Nat.succ.inj hl) (fun i hi => heq (i + 1) (Nat.succ_lt_succ hi))
      rw [h0, htl]

theorem listBool_missing_coord (a : List Bool) (hc : a.count true + 1 = a.length) :
    ∃ i, i < a.length ∧ listGetBool a i = false ∧ ∀ j, j < a.length → j ≠ i → listGetBool a j = true := by
  induction a with
  | nil => exact absurd hc (fun h => Nat.noConfusion h)
  | cons x xs ih =>
    cases x with
    | false =>
      have hcnt : (false :: xs).count true = xs.count true := rfl
      have hxs : xs.count true = xs.length := by simp [List.length_cons] at hc; omega
      refine ⟨0, Nat.zero_lt_succ _, rfl, fun j hj hne => ?_⟩
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => exact listBool_all_true_of_count xs hxs j' (Nat.lt_of_succ_lt_succ hj)
    | true =>
      have hc' : xs.count true + 1 = xs.length := by
        rw [count_true_true, List.length_cons] at hc; omega
      obtain ⟨i', hi', hfi', hall'⟩ := ih hc'
      refine ⟨i' + 1, Nat.succ_lt_succ hi', hfi', fun j hj hne => ?_⟩
      cases j with
      | zero => rfl
      | succ j' => exact hall' j' (Nat.lt_of_succ_lt_succ hj) (fun he => hne (congrArg Nat.succ he))

theorem coversMask_true_iff_idx (n : Nat) (m1 m2 : List Bool) (h1 : m1.length = n) (h2 : m2.length = n) :
    coversMask m1 m2 = true ↔ ∀ i, i < n → listGetBool m1 i = true ∨ listGetBool m2 i = true := by
  rw [coversMask_true_iff_Fin h1 h2]
  constructor
  · intro hc i hi; exact hc ⟨i, hi⟩
  · intro hc i; exact hc i.val i.isLt

theorem abandMasks_clique (n : Nat) (hn : 2 ≤ n) :
    ∀ a ∈ abandMasks n, ∀ b ∈ abandMasks n, a ≠ b → coversMask a b = true := by
  intro a ha b hb hne
  simp only [abandMasks, List.mem_filter, nat_beq_eq_true_iff] at ha hb
  have hla : a.length = n := (allProperMaskLists_spec ha.1).1
  have hlb : b.length = n := (allProperMaskLists_spec hb.1).1
  obtain ⟨ia, hia, hfa, halla⟩ := listBool_missing_coord a (by omega)
  obtain ⟨ib, hib, hfb, hallb⟩ := listBool_missing_coord b (by omega)
  have hine : ia ≠ ib := by
    intro heq
    apply hne
    apply list_bool_ext_idx a b (hla.trans hlb.symm)
    intro j hj
    by_cases hja : j = ia
    · rw [hja, hfa, heq, hfb]
    · rw [halla j hj hja, hallb j (by rw [hlb, ← hla]; exact hj) (by rw [← heq]; exact hja)]
  rw [coversMask_true_iff_idx n a b hla hlb]
  intro j hj
  by_cases hja : j = ia
  · right; exact hallb j (hlb.symm ▸ hj) (by rw [hja]; exact hine)
  · left; exact halla j (hla.symm ▸ hj) hja

theorem abandMasks_weight (k n : Nat) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ∀ a ∈ abandMasks n, maskWeight k a = 2 := by
  intro a ha
  simp only [abandMasks, List.mem_filter, nat_beq_eq_true_iff] at ha
  have hla : a.length = n := (allProperMaskLists_spec ha.1).1
  have hadd := listBool_count_add a
  have hfalse : a.count false = 1 := by omega
  have hmin : min k 1 = 1 := Nat.min_eq_right hk
  simp only [maskWeight, hfalse, aBlock, hmin, prod1To]
  rfl

theorem coversMask_count_bound (m1 m2 : List Bool) (hl : m1.length = m2.length) :
    coversMask m1 m2 = true → m1.length ≤ m1.count true + m2.count true := by
  induction m1 generalizing m2 with
  | nil => intro _; exact Nat.zero_le _
  | cons a as ih =>
    cases m2 with
    | nil => exact absurd hl (fun h => Nat.noConfusion h)
    | cons b bs =>
      simp only [coversMask, Bool.and_eq_true, List.length_cons]
      rintro ⟨hab, hrest⟩
      have htl := ih bs (Nat.succ.inj hl) hrest
      cases a <;> cases b
      · exact Bool.noConfusion hab
      · rw [count_true_false, count_true_true]; omega
      · rw [count_true_true, count_true_false]; omega
      · rw [count_true_true, count_true_true]; omega

theorem cellsMasks_no_edges (n : Nat) (hn : 3 ≤ n) :
    ∀ u ∈ cellsMasks n, ∀ v ∈ cellsMasks n, coversMask u v = false := by
  intro u hu v hv
  simp only [cellsMasks, List.mem_filter, nat_beq_eq_true_iff] at hu hv
  have hlu := (allProperMaskLists_spec hu.1).1
  have hlv := (allProperMaskLists_spec hv.1).1
  cases hc : coversMask u v
  · rfl
  · have hb := coversMask_count_bound u v (hlu.trans hlv.symm) hc
    omega

theorem cells_diffuse_no_edges (n : Nat) (_hn : 3 ≤ n) :
    ∀ d ∈ diffuseMasks n, ∀ c ∈ cellsMasks n, coversMask d c = false := by
  intro d hd c hc
  simp only [diffuseMasks, cellsMasks, List.mem_filter, decide_eq_true_eq, nat_beq_eq_true_iff] at hd hc
  have hld := (allProperMaskLists_spec hd.1).1
  have hlc := (allProperMaskLists_spec hc.1).1
  cases hcov : coversMask d c
  · rfl
  · have hb := coversMask_count_bound d c (hld.trans hlc.symm) hcov
    omega

theorem indepSum_append_isolated (w : List Bool → Nat) (l1 l2 : List (List Bool))
    (h12 : ∀ a ∈ l1, ∀ b ∈ l2, coversMask a b = false)
    (h22 : ∀ u ∈ l2, ∀ v ∈ l2, coversMask u v = false) :
    indepSum w (l1 ++ l2) = indepSum w l1 * listProd (l2.map fun b => 1 + w b) := by
  have aux : ∀ len, ∀ a : List (List Bool), a.length ≤ len →
      (∀ x ∈ a, ∀ b ∈ l2, coversMask x b = false) →
      indepSum w (a ++ l2) = indepSum w a * listProd (l2.map fun b => 1 + w b) := by
    intro len
    induction len with
    | zero =>
      intro a ha _
      cases a with
      | nil => simp [indepSum_nil, indepSum_eq_prod_of_no_edges w l2 h22]
      | cons _ _ => exact absurd ha (Nat.not_succ_le_zero _)
    | succ len ih =>
      intro a ha hxa
      cases a with
      | nil => simp [indepSum_nil, indepSum_eq_prod_of_no_edges w l2 h22]
      | cons x xs =>
        have hxs : xs.length ≤ len := Nat.le_of_succ_le_succ ha
        have hxf : (xs.filter fun c => !(coversMask x c)).length ≤ len :=
          Nat.le_trans (List.length_filter_le _ _) hxs
        have hfl2 : l2.filter (fun c => !(coversMask x c)) = l2 := by
          apply List.filter_eq_self.mpr
          intro b hb
          simp [hxa x List.mem_cons_self b hb]
        rw [List.cons_append, indepSum_cons, indepSum_cons, List.filter_append, hfl2,
            ih xs hxs (fun y hy => hxa y (List.mem_cons_of_mem _ hy)),
            ih _ hxf (fun y hy => hxa y (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1)),
            Nat.add_mul, Nat.mul_assoc]
  exact aux l1.length l1 (Nat.le_refl _) h12

theorem aband_survivors_no_edges (n : Nat) (a : List Bool) (ha : a ∈ abandMasks n) :
    ∀ u v : List Bool, u.length = n → v.length = n →
      coversMask a u = false → coversMask a v = false → coversMask u v = false := by
  intro u v hlu hlv hcu hcv
  simp only [abandMasks, List.mem_filter, nat_beq_eq_true_iff] at ha
  have hla := (allProperMaskLists_spec ha.1).1
  have hba := allProperMaskLists_count_bounds ha.1
  obtain ⟨ia, hia, hfa, halla⟩ := listBool_missing_coord a (by omega)
  have get_false : ∀ m : List Bool, m.length = n → coversMask a m = false → listGetBool m ia = false := by
    intro m hlm hcm
    cases hm_ia : listGetBool m ia with
    | false => rfl
    | true =>
      have hcov : coversMask a m = true := by
        rw [coversMask_true_iff_idx n a m hla hlm]
        intro j hj
        by_cases hja : j = ia
        · right; rw [hja, hm_ia]
        · left; exact halla j (hla.symm ▸ hj) hja
      rw [hcov] at hcm
      exact Bool.noConfusion hcm
  have hu_ia := get_false u hlu hcu
  have hv_ia := get_false v hlv hcv
  cases huv : coversMask u v with
  | false => rfl
  | true =>
    have hc := (coversMask_true_iff_idx n u v hlu hlv).mp huv ia (hla ▸ hia)
    rw [hu_ia, hv_ia] at hc
    cases hc with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h

theorem natChoose_allMasks_dropCoord (n i j : Nat) (hi : i < n) :
    ((allMasks n).filter fun m => !(listGetBool m i) && (m.count true == j)).length = natChoose (n - 1) j := by
  induction n generalizing i j with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    cases i with
    | zero =>
      rw [allMasks, List.filter_append, List.length_append]
      have h0 : (((allMasks n).map (false :: ·)).filter fun m => !(listGetBool m 0) && (m.count true == j)).length =
          natChoose n j := by
        rw [← natChoose_allMasks_count n j]
        induction allMasks n with
        | nil => rfl
        | cons a as iha =>
          have hget : listGetBool (false :: a) 0 = false := rfl
          have hcnt : (false :: a).count true = a.count true := rfl
          simp only [List.map_cons, List.filter_cons, hget, Bool.not_false, Bool.true_and, hcnt]
          cases (a.count true == j) <;> simp [iha]
      have h1 : (((allMasks n).map (true :: ·)).filter fun m => !(listGetBool m 0) && (m.count true == j)).length = 0 := by
        induction allMasks n with
        | nil => rfl
        | cons a as iha =>
          have hget : listGetBool (true :: a) 0 = true := rfl
          simp only [List.map_cons, List.filter_cons, hget, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
          exact iha
      rw [h0, h1, Nat.add_zero]
      rfl
    | succ i' =>
      cases n with
      | zero => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero _)
      | succ n' =>
        have hi' : i' < n' + 1 := Nat.lt_of_succ_lt_succ hi
        rw [allMasks, List.filter_append, List.length_append]
        have h1 : (((allMasks (n' + 1)).map (true :: ·)).filter fun m => !(listGetBool m (i' + 1)) && (m.count true == j)).length =
            match j with | 0 => 0 | j' + 1 => natChoose n' j' := by
          cases j with
          | zero =>
            induction allMasks (n' + 1) with
            | nil => rfl
            | cons a as iha =>
              have hct : ((true :: a).count true == 0) = false := by simp
              simp only [List.map_cons, List.filter_cons, hct, Bool.and_false, Bool.false_eq_true, ite_false]
              exact iha
          | succ j' =>
            dsimp only
            have ih' : ((allMasks (n' + 1)).filter fun m => !(listGetBool m i') && (m.count true == j')).length =
                natChoose n' j' := ih i' j' hi'
            rw [← ih']
            induction allMasks (n' + 1) with
            | nil => rfl
            | cons a as iha =>
              have hget : listGetBool (true :: a) (i' + 1) = listGetBool a i' := rfl
              have hct : ((true :: a).count true == j' + 1) = (a.count true == j') := by
                simp only [List.count_cons]; rfl
              simp only [List.map_cons, List.filter_cons, hget, hct]
              cases (!(listGetBool a i') && (a.count true == j')) <;> simp [iha]
        have h0 : (((allMasks (n' + 1)).map (false :: ·)).filter fun m => !(listGetBool m (i' + 1)) && (m.count true == j)).length =
            natChoose n' j := by
          have ih' : ((allMasks (n' + 1)).filter fun m => !(listGetBool m i') && (m.count true == j)).length =
              natChoose n' j := ih i' j hi'
          rw [← ih']
          induction allMasks (n' + 1) with
          | nil => rfl
          | cons a as iha =>
            have hget : listGetBool (false :: a) (i' + 1) = listGetBool a i' := rfl
            have hcnt : (false :: a).count true = a.count true := rfl
            simp only [List.map_cons, List.filter_cons, hget, hcnt]
            cases (!(listGetBool a i') && (a.count true == j)) <;> simp [iha]
        cases j with
        | zero =>
          dsimp only at h1; rw [h0, h1, Nat.add_zero]
          have hsub_n : n' + 1 + 1 - 1 = n' + 1 := rfl
          rw [hsub_n]; cases n' <;> rfl
        | succ j' => dsimp only at h1; rw [h0, h1]; rfl

private theorem listMap_eq_of_forall {α β : Type} (l : List α) (f g : α → β) (h : ∀ x ∈ l, f x = g x) :
    l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem filter_diffuse_coord_count (n i j : Nat) (hi : i < n) (hj1 : 2 ≤ j) (hj2 : j + 2 ≤ n) :
    (((diffuseMasks n).filter fun m => !(listGetBool m i)).filter fun m => m.count true == j).length =
      natChoose (n - 1) j := by
  unfold diffuseMasks allProperMaskLists
  rw [list_filter_filter_eq, list_filter_filter_eq, list_filter_filter_eq]
  have heq : (allMasks n).filter (fun x =>
      (((List.finRange n).any fun idx => listGetBool x idx.val) &&
       (List.finRange n).any fun idx => !listGetBool x idx.val) &&
      (decide (2 ≤ x.count true ∧ x.count true + 2 ≤ n) &&
       (!(listGetBool x i) && (x.count true == j)))) =
      (allMasks n).filter (fun m => !(listGetBool m i) && (m.count true == j)) := by
    apply list_filter_ext_mem
    intro m hm
    cases hmj : (m.count true == j)
    · simp [Bool.and_false]
    · have heq_j := (nat_beq_eq_true_iff _ _).mp hmj
      have hmem_p : m ∈ allProperMaskLists n :=
        allMasks_mem_proper_of_bounds hm (by omega) (by omega)
      have hpr := (List.mem_filter.mp hmem_p).2
      have hd : decide (2 ≤ m.count true ∧ m.count true + 2 ≤ n) = true :=
        decide_eq_true_eq.mpr ⟨by omega, by omega⟩
      cases hmi : listGetBool m i <;> simp [hpr, hd]
  rw [heq, natChoose_allMasks_dropCoord n i j hi]

private theorem listProd_perm (l1 l2 : List Nat) (hp : List.Perm l1 l2) : listProd l1 = listProd l2 := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [listProd, ih]
  | swap a b l => simp only [listProd]; ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem listProd_const_val {α : Type} (l : List α) (v : Nat) :
    listProd (l.map fun _ => v) = v ^ l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, listProd, List.length_cons, Nat.pow_succ', ih]

private theorem listProd_group_by_countTrue (n len lo : Nat) (l : List (List Bool)) (f : Nat → Nat)
    (hbounds : ∀ m ∈ l, lo ≤ m.count true ∧ m.count true < lo + len)
    (hcounts : ∀ j, lo ≤ j → j < lo + len → (l.filter fun m => m.count true == j).length = natChoose (n - 1) j) :
    listProd (l.map fun m => f (m.count true)) = prodRange lo len fun j => f j ^ natChoose (n - 1) j := by
  induction len generalizing lo l with
  | zero =>
    cases l with
    | nil => rfl
    | cons m _ =>
      have hm := hbounds m List.mem_cons_self
      omega
  | succ len ih =>
    let l_lo := l.filter fun m => m.count true == lo
    let l_hi := l.filter fun m => !(m.count true == lo)
    have hperm := perm_filter_append_not (fun m : List Bool => m.count true == lo) l
    have hprod_perm : listProd (l.map fun m => f (m.count true)) =
        listProd (l_lo.map fun m => f (m.count true)) * listProd (l_hi.map fun m => f (m.count true)) := by
      rw [listProd_perm _ _ (hperm.map _), List.map_append, listProd_append]
    have hlo_map : l_lo.map (fun m => f (m.count true)) = l_lo.map (fun _ => f lo) :=
      listMap_eq_of_forall l_lo _ _ (fun m hm => congrArg f ((nat_beq_eq_true_iff _ _).mp (List.mem_filter.mp hm).2))
    have hlo_prod : listProd (l_lo.map fun m => f (m.count true)) = f lo ^ natChoose (n - 1) lo := by
      rw [hlo_map, listProd_const_val, hcounts lo (Nat.le_refl lo) (by omega)]
    have hhi_bounds : ∀ m ∈ l_hi, lo + 1 ≤ m.count true ∧ m.count true < (lo + 1) + len := by
      intro m hm
      have hmf := List.mem_filter.mp hm
      have hne : m.count true ≠ lo := fun heq => by
        have h2 := hmf.2
        rw [heq, nat_beq_self] at h2
        exact Bool.noConfusion h2
      have hb := hbounds m hmf.1
      exact ⟨Nat.lt_of_le_of_ne hb.1 (Ne.symm hne), by have hb2 := hb.2; omega⟩
    have hhi_counts : ∀ j, lo + 1 ≤ j → j < (lo + 1) + len →
        (l_hi.filter fun m => m.count true == j).length = natChoose (n - 1) j := by
      intro j hj1 hj2
      dsimp only [l_hi]
      rw [list_filter_filter_eq]
      have heq_f : l.filter (fun m => !(m.count true == lo) && (m.count true == j)) =
          l.filter (fun m => m.count true == j) := by
        apply list_filter_ext_mem
        intro m _
        cases hmj : (m.count true == j)
        · simp [Bool.and_false]
        · have heq := (nat_beq_eq_true_iff _ _).mp hmj
          have hne : m.count true ≠ lo := by omega
          have hbf : (m.count true == lo) = false := (nat_beq_false_iff _ _).mpr hne
          simp [hbf]
      rw [heq_f]
      exact hcounts j (by omega) (by omega)
    rw [hprod_perm, hlo_prod, ih (lo + 1) l_hi hhi_bounds hhi_counts, prodRange]

private theorem aband_filter_eq_not_coord (n : Nat) (a : List Bool) (ha : a ∈ abandMasks n)
    (i : Nat) (hi : i < n) (hfa : listGetBool a i = false)
    (halla : ∀ j, j < n → j ≠ i → listGetBool a j = true) :
    ∀ m : List Bool, m.length = n → (!(coversMask a m)) = !(listGetBool m i) := by
  intro m hm
  have hla := (allProperMaskLists_spec (List.mem_filter.mp ha).1).1
  cases hmi : listGetBool m i with
  | false =>
    cases hcov : coversMask a m with
    | false => rfl
    | true =>
      have h := (coversMask_true_iff_idx n a m hla hm).mp hcov i hi
      rw [hfa, hmi] at h
      cases h with | inl hf => exact Bool.noConfusion hf | inr hf => exact Bool.noConfusion hf
  | true =>
    have hcov : coversMask a m = true := by
      rw [coversMask_true_iff_idx n a m hla hm]
      intro j hj
      by_cases hji : j = i
      · right; rw [hji, hmi]
      · left; exact halla j hj hji
    rw [hcov]

theorem N1a_two_branch_theorem (n k : Nat) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    Z_Cover n k = (eCell k n) ^ (n - 1) * (eCell k n * dInact k n + 2 * n * dAct k n) := by
  have hperm := allProperMaskLists_perm_layers n hn
  unfold Z_Cover
  rw [indepSum_perm (maskWeight k) hperm,
      indepSum_clique_append (maskWeight k) (abandMasks n) (diffuseMasks n ++ cellsMasks n)
        (abandMasks_clique n (by omega)) (abandMasks_nodup n)]
  have hisol : indepSum (maskWeight k) (diffuseMasks n ++ cellsMasks n) =
      dInact k n * (eCell k n) ^ n := by
    rw [indepSum_append_isolated (maskWeight k) (diffuseMasks n) (cellsMasks n)
      (cells_diffuse_no_edges n hn) (cellsMasks_no_edges n hn)]
    have hcells_map : (cellsMasks n).map (fun c => 1 + maskWeight k c) =
        (cellsMasks n).map (fun _ => eCell k n) := by
      refine listMap_eq_of_forall (cellsMasks n) _ _ fun c hc => ?_
      simp only [cellsMasks, List.mem_filter, nat_beq_eq_true_iff] at hc
      have hlc := (allProperMaskLists_spec hc.1).1
      have hadd := listBool_count_add c
      have hfalse : c.count false = n - 1 := by omega
      have hpos := aBlock_pos k (n - 1)
      have hne : n ≠ 1 := by omega
      rw [maskWeight, hfalse, eCell, ite_eq_right hne]
      omega
    rw [hcells_map, listProd_const_val, cellsMasks_length n (by omega)]
    rfl
  have hecell_pow : (eCell k n) ^ n = (eCell k n) ^ (n - 1) * eCell k n := by
    calc (eCell k n) ^ n = (eCell k n) ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = (eCell k n) ^ (n - 1) * eCell k n := Nat.pow_succ _ _
  have hterm1 : indepSum (maskWeight k) (diffuseMasks n ++ cellsMasks n) =
      (eCell k n) ^ (n - 1) * (eCell k n * dInact k n) := by
    rw [hisol, hecell_pow]
    ac_rfl
  have hbranch : ∀ a ∈ abandMasks n,
      maskWeight k a * indepSum (maskWeight k) ((diffuseMasks n ++ cellsMasks n).filter fun c => !(coversMask a c)) =
        (eCell k n) ^ (n - 1) * (2 * dAct k n) := by
    intro a ha
    rw [abandMasks_weight k n hk (by omega) a ha]
    have ha' := ha
    simp only [abandMasks, List.mem_filter, nat_beq_eq_true_iff] at ha'
    have hla := (allProperMaskLists_spec ha'.1).1
    have hadd_a := listBool_count_add a
    obtain ⟨ia, hia, hfa, halla⟩ := listBool_missing_coord a (by omega)
    have hia_n : ia < n := hla ▸ hia
    have halla_n : ∀ j, j < n → j ≠ ia → listGetBool a j = true := fun j hj => halla j (hla.symm ▸ hj)
    have hno : ∀ u ∈ (diffuseMasks n ++ cellsMasks n).filter fun c => !(coversMask a c),
        ∀ v ∈ (diffuseMasks n ++ cellsMasks n).filter fun c => !(coversMask a c), coversMask u v = false := by
      intro u hu v hv
      have hu' := List.mem_filter.mp hu
      have hv' := List.mem_filter.mp hv
      have hlu : u.length = n := by
        rcases List.mem_append.mp hu'.1 with hd | hc
        · exact (allProperMaskLists_spec (List.mem_filter.mp hd).1).1
        · exact (allProperMaskLists_spec (List.mem_filter.mp hc).1).1
      have hlv : v.length = n := by
        rcases List.mem_append.mp hv'.1 with hd | hc
        · exact (allProperMaskLists_spec (List.mem_filter.mp hd).1).1
        · exact (allProperMaskLists_spec (List.mem_filter.mp hc).1).1
      have hcu : coversMask a u = false := by
        cases h : coversMask a u with | false => rfl | true =>
          have hb := hu'.2; rw [h] at hb; exact Bool.noConfusion hb
      have hcv : coversMask a v = false := by
        cases h : coversMask a v with | false => rfl | true =>
          have hb := hv'.2; rw [h] at hb; exact Bool.noConfusion hb
      exact aband_survivors_no_edges n a ha u v hlu hlv hcu hcv
    rw [indepSum_eq_prod_of_no_edges _ _ hno, List.filter_append, List.map_append, listProd_append]
    -- Cells factor: `(eCell k n)^(n - 1)`
    have hcells_surv : ((cellsMasks n).filter fun c => !(coversMask a c)).length = n - 1 := by
      unfold cellsMasks
      rw [filter_allProper_count_eq_allMasks n 1 (Nat.le_refl 1) (by omega), list_filter_filter_eq]
      have heq : (allMasks n).filter (fun m => (m.count true == 1) && !(coversMask a m)) =
          (allMasks n).filter (fun m => !(listGetBool m ia) && (m.count true == 1)) := by
        apply list_filter_ext_mem
        intro m hm
        have hlm := allMasks_length n m hm
        rw [aband_filter_eq_not_coord n a ha ia hia_n hfa halla_n m hlm, Bool.and_comm]
      rw [heq, natChoose_allMasks_dropCoord n ia 1 hia_n, natChoose_one (n - 1) (by omega)]
    have hcells_prod : listProd (((cellsMasks n).filter fun c => !(coversMask a c)).map fun m => 1 + maskWeight k m) =
        (eCell k n) ^ (n - 1) := by
      have hcmap : ((cellsMasks n).filter fun c => !(coversMask a c)).map (fun m => 1 + maskWeight k m) =
          ((cellsMasks n).filter fun c => !(coversMask a c)).map (fun _ => eCell k n) := by
        refine listMap_eq_of_forall _ _ _ fun c hc => ?_
        have hc' := (List.mem_filter.mp hc).1
        simp only [cellsMasks, List.mem_filter, nat_beq_eq_true_iff] at hc'
        have hlc := (allProperMaskLists_spec hc'.1).1
        have hadd := listBool_count_add c
        have hfalse : c.count false = n - 1 := by omega
        have hpos := aBlock_pos k (n - 1)
        have hne : n ≠ 1 := by omega
        rw [maskWeight, hfalse, eCell, ite_eq_right hne]
        omega
      rw [hcmap, listProd_const_val, hcells_surv]
    -- Diffuse factor: `dAct k n`
    have hdiff_prod : listProd (((diffuseMasks n).filter fun d => !(coversMask a d)).map fun m => 1 + maskWeight k m) =
        dAct k n := by
      by_cases hn3 : n ≤ 3
      · have hn_eq : n = 3 := by omega
        subst hn_eq
        have hmt : diffuseMasks 3 = [] := by decide
        simp [hmt, List.filter_nil, listProd, dAct]
      · rw [dAct, ite_eq_right hn3]
        let ld := (diffuseMasks n).filter fun d => !(coversMask a d)
        have hld_eq : ld = (diffuseMasks n).filter fun m => !(listGetBool m ia) := by
          apply list_filter_ext_mem
          intro m hm
          have hlm := (allProperMaskLists_spec (List.mem_filter.mp hm).1).1
          exact aband_filter_eq_not_coord n a ha ia hia_n hfa halla_n m hlm
        have hmap_f : ld.map (fun m => 1 + maskWeight k m) = ld.map (fun m => aBlock k (n - m.count true)) := by
          refine listMap_eq_of_forall ld _ _ fun m hm => ?_
          have hm1 := List.mem_filter.mp hm
          have hm2 := List.mem_filter.mp hm1.1
          have hlm := (allProperMaskLists_spec hm2.1).1
          have hadd := listBool_count_add m
          have hfalse : m.count false = n - m.count true := by omega
          have hpos := aBlock_pos k (n - m.count true)
          simp only [maskWeight, hfalse]
          omega
        have hbounds : ∀ m ∈ ld, 2 ≤ m.count true ∧ m.count true < 2 + (n - 3) := by
          intro m hm
          have hm1 := (List.mem_filter.mp hm).1
          simp only [diffuseMasks, List.mem_filter, decide_eq_true_eq] at hm1
          exact ⟨hm1.2.1, by omega⟩
        have hcounts : ∀ j, 2 ≤ j → j < 2 + (n - 3) →
            (ld.filter fun m => m.count true == j).length = natChoose (n - 1) j := by
          intro j hj1 hj2
          rw [hld_eq]
          exact filter_diffuse_coord_count n ia j hia_n hj1 (by omega)
        rw [hmap_f, listProd_group_by_countTrue n (n - 3) 2 ld (fun j => aBlock k (n - j)) hbounds hcounts]
    rw [hcells_prod, hdiff_prod]
    ac_rfl
  have hsum_b : listSum ((abandMasks n).map fun a =>
      maskWeight k a * indepSum (maskWeight k) ((diffuseMasks n ++ cellsMasks n).filter fun c => !(coversMask a c))) =
      (eCell k n) ^ (n - 1) * (2 * n * dAct k n) := by
    have hall : (abandMasks n).map (fun a =>
        maskWeight k a * indepSum (maskWeight k) ((diffuseMasks n ++ cellsMasks n).filter fun c => !(coversMask a c))) =
        (abandMasks n).map (fun _ => (eCell k n) ^ (n - 1) * (2 * dAct k n)) := by
      have aux_m : ∀ l : List (List Bool), (∀ a ∈ l, a ∈ abandMasks n) →
          l.map (fun a => maskWeight k a * indepSum (maskWeight k) ((diffuseMasks n ++ cellsMasks n).filter fun c => !(coversMask a c))) =
          l.map (fun _ => (eCell k n) ^ (n - 1) * (2 * dAct k n)) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ihl =>
          rw [List.map_cons, List.map_cons, hbranch x (hl x List.mem_cons_self),
              ihl (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
      exact aux_m (abandMasks n) (fun _ h => h)
    rw [hall, listSum_map_const, abandMasks_length n (by omega)]
    ac_rfl
  rw [hterm1, hsum_b, ← Nat.mul_add]

private theorem aBlock_ge_three (k c : Nat) (hk : 1 ≤ k) (hc : 1 ≤ c) : 3 ≤ aBlock k c := by
  have hmin : 1 ≤ min k c := by omega
  have aux : ∀ m : Nat, 1 ≤ m → 3 ≤ prod1To m (fun b => (2 * b + 1) ^ (stirling2 c b * 2 ^ (c - b))) := by
    intro m hm
    induction m with
    | zero => exact absurd hm (Nat.not_succ_le_zero _)
    | succ m' ih =>
      cases m' with
      | zero =>
        simp only [prod1To, Nat.one_mul]
        have hst : 1 ≤ stirling2 c 1 := by
          clear hmin ih hm
          induction c with
          | zero => exact absurd hc (Nat.not_succ_le_zero _)
          | succ c' ihc =>
            cases c' with
            | zero => exact Nat.le_refl 1
            | succ c'' =>
              have hprev := ihc (Nat.succ_pos c'')
              have hz : (0 : Nat) + 1 = 1 := rfl
              rw [stirling2, hz, Nat.one_mul]
              exact Nat.le_trans hprev (Nat.le_add_right _ _)
        have hpow : 1 ≤ stirling2 c 1 * 2 ^ (c - 1) := Nat.mul_pos hst (Nat.pow_pos (by decide))
        exact Nat.le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hpow)
      | succ m'' =>
        simp only [prod1To]
        have hprev := ih (Nat.succ_pos m'')
        have hpos : 1 ≤ (2 * (m'' + 2) + 1) ^ (stirling2 c (m'' + 2) * 2 ^ (c - (m'' + 2))) :=
          Nat.pow_pos (Nat.succ_pos _)
        exact Nat.le_trans hprev (Nat.le_mul_of_pos_right _ hpos)
  exact aux (min k c) hmin

private theorem indepSum_pos (w : List Bool → Nat) (l : List (List Bool)) : 1 ≤ indepSum w l := by
  have aux : ∀ len, ∀ a : List (List Bool), a.length ≤ len → 1 ≤ indepSum w a := by
    intro len
    induction len with
    | zero =>
      intro a ha
      cases a with
      | nil => simp [indepSum_nil]
      | cons _ _ => exact absurd ha (Nat.not_succ_le_zero _)
    | succ len ih =>
      intro a ha
      cases a with
      | nil => simp [indepSum_nil]
      | cons b bs =>
        rw [indepSum_cons]
        exact Nat.le_trans (ih bs (Nat.le_of_succ_le_succ ha)) (Nat.le_add_right _ _)
  exact aux l.length l (Nat.le_refl _)

private theorem indepSum_lt_append_left (w : List Bool → Nat) (l1 l0 : List (List Bool))
    (hne : l1 ≠ []) (hw : ∀ x ∈ l1, 1 ≤ w x) : indepSum w l0 < indepSum w (l1 ++ l0) := by
  induction l1 with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    rw [List.cons_append, indepSum_cons]
    have hwx : 1 ≤ w x := hw x List.mem_cons_self
    have hind : 1 ≤ indepSum w ((xs ++ l0).filter fun c => !(coversMask x c)) := indepSum_pos w _
    have hmul : 1 ≤ w x * indepSum w ((xs ++ l0).filter fun c => !(coversMask x c)) := Nat.mul_pos hwx hind
    cases xs with
    | nil =>
      rw [List.nil_append] at hmul ⊢
      omega
    | cons y ys =>
      have hlt := ih (fun h => by cases h) (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      omega

theorem N1a_strict_two_valued (n k : Nat) (hn : 4 ≤ n) (hk : 1 ≤ k) : dAct k n < dInact k n := by
  let l0 := (diffuseMasks n).filter fun m => !(listGetBool m 0)
  let l1 := (diffuseMasks n).filter fun m => listGetBool m 0
  have hperm := perm_filter_append_not (fun m : List Bool => !(listGetBool m 0)) (diffuseMasks n)
  have hperm' : List.Perm (diffuseMasks n) (l1 ++ l0) := by
    have hfl : (diffuseMasks n).filter (fun m => !(!(listGetBool m 0))) = l1 := by
      apply list_filter_ext_mem
      intro m _
      exact Bool.not_not (listGetBool m 0)
    rw [← hfl]
    exact hperm.trans List.perm_append_comm
  have hd0 : indepSum (maskWeight k) l0 = dAct k n := by
    have hno : ∀ u ∈ l0, ∀ v ∈ l0, coversMask u v = false := by
      intro u hu v hv
      have hu' := List.mem_filter.mp hu
      have hv' := List.mem_filter.mp hv
      have hlu := (allProperMaskLists_spec (List.mem_filter.mp hu'.1).1).1
      have hlv := (allProperMaskLists_spec (List.mem_filter.mp hv'.1).1).1
      have hfu : listGetBool u 0 = false := by
        cases h : listGetBool u 0
        · rfl
        · have hb := hu'.2; rw [h] at hb; exact Bool.noConfusion hb
      have hfv : listGetBool v 0 = false := by
        cases h : listGetBool v 0
        · rfl
        · have hb := hv'.2; rw [h] at hb; exact Bool.noConfusion hb
      cases huv : coversMask u v with
      | false => rfl
      | true =>
        have h := (coversMask_true_iff_idx n u v hlu hlv).mp huv 0 (by omega)
        rw [hfu, hfv] at h
        cases h with | inl hf => exact Bool.noConfusion hf | inr hf => exact Bool.noConfusion hf
    rw [indepSum_eq_prod_of_no_edges _ _ hno]
    have hmap : l0.map (fun m => 1 + maskWeight k m) = l0.map (fun m => aBlock k (n - m.count true)) := by
      refine listMap_eq_of_forall l0 _ _ fun m hm => ?_
      have hm1 := List.mem_filter.mp hm
      have hm2 := List.mem_filter.mp hm1.1
      have hlm := (allProperMaskLists_spec hm2.1).1
      have hadd := listBool_count_add m
      have hfalse : m.count false = n - m.count true := by omega
      have hpos := aBlock_pos k (n - m.count true)
      simp only [maskWeight, hfalse]
      omega
    have hne3 : ¬ n ≤ 3 := by omega
    rw [dAct, ite_eq_right hne3]
    have hbounds : ∀ m ∈ l0, 2 ≤ m.count true ∧ m.count true < 2 + (n - 3) := by
      intro m hm
      have hm1 := List.mem_filter.mp hm
      simp only [diffuseMasks, List.mem_filter, decide_eq_true_eq] at hm1
      exact ⟨hm1.1.2.1, by omega⟩
    have hcounts : ∀ j, 2 ≤ j → j < 2 + (n - 3) →
        (l0.filter fun m => m.count true == j).length = natChoose (n - 1) j := fun j hj1 hj2 =>
      filter_diffuse_coord_count n 0 j (by omega) hj1 (by omega)
    rw [hmap, listProd_group_by_countTrue n (n - 3) 2 l0 (fun j => aBlock k (n - j)) hbounds hcounts]
  have rep_false_mem : ∀ r : Nat, List.replicate r false ∈ allMasks r := by
    intro r
    induction r with
    | zero => exact List.mem_singleton.mpr rfl
    | succ r ih => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))
  let m0 : List Bool := true :: true :: List.replicate (n - 2) false
  have hm0_masks : m0 ∈ allMasks n := by
    have hn2 : n = (n - 2) + 2 := by omega
    have hr := rep_false_mem (n - 2)
    have h1 : true :: List.replicate (n - 2) false ∈ allMasks (n - 2 + 1) :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, hr, rfl⟩))
    have h2 : true :: true :: List.replicate (n - 2) false ∈ allMasks (n - 2 + 2) :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, h1, rfl⟩))
    exact hn2 ▸ h2
  have hm0_cnt : m0.count true = 2 := by
    have aux : ∀ r : Nat, (List.replicate r false).count true = 0 := by
      intro r; induction r with | zero => rfl | succ r ih => simp [List.replicate_succ, ih]
    simp [m0, aux]
  have hm0_prop : m0 ∈ allProperMaskLists n :=
    allMasks_mem_proper_of_bounds hm0_masks (by omega) (by omega)
  have hm0_diff : m0 ∈ diffuseMasks n := by
    simp only [diffuseMasks, List.mem_filter, decide_eq_true_eq]
    exact ⟨hm0_prop, ⟨hm0_cnt ▸ Nat.le_refl 2, by omega⟩⟩
  have hm0_l1 : m0 ∈ l1 := List.mem_filter.mpr ⟨hm0_diff, rfl⟩
  have hne_l1 : l1 ≠ [] := fun hmt => by rw [hmt] at hm0_l1; cases hm0_l1
  have hw_l1 : ∀ x ∈ l1, 1 ≤ maskWeight k x := by
    intro x hx
    have hx' := List.mem_filter.mp (List.mem_filter.mp hx).1
    have hlx := (allProperMaskLists_spec hx'.1).1
    have hadd := listBool_count_add x
    have hc : 2 ≤ x.count true ∧ x.count true + 2 ≤ n := decide_eq_true_eq.mp hx'.2
    have hab := aBlock_ge_three k (x.count false) hk (by omega)
    simp only [maskWeight]
    omega
  rw [dInact, indepSum_perm (maskWeight k) hperm', ← hd0]
  exact indepSum_lt_append_left (maskWeight k) l1 l0 hne_l1 hw_l1

theorem Dn_divisibility_iff (n k : Nat) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    lawN k n ∣ Z_Cover n k ↔ (eCell k n + 2 * n) ∣ 2 * n * (dInact k n - dAct k n) := by
  have hz := N1a_two_branch_theorem n k hn hk
  have hpow_pos : 0 < (eCell k n) ^ (n - 1) := Nat.pow_pos (eCell_pos k n)
  unfold lawN
  rw [hz, Nat.mul_dvd_mul_iff_left hpow_pos]
  have hle : dAct k n ≤ dInact k n := by
    by_cases hn3 : n ≤ 3
    · have heq : n = 3 := by omega
      subst heq
      rw [dAct_3_eq_1, dInact_3_eq_1]
      exact Nat.le_refl 1
    · exact Nat.le_of_lt (N1a_strict_two_valued n k (by omega) hk)
  have hid : (eCell k n * dInact k n + 2 * n * dAct k n) + 2 * n * (dInact k n - dAct k n) =
      (eCell k n + 2 * n) * dInact k n := by
    rw [Nat.mul_sub, Nat.add_mul, Nat.add_assoc, Nat.add_comm (2 * n * dAct k n),
        Nat.sub_add_cancel (Nat.mul_le_mul_left (2 * n) hle)]
  have hdvd_rhs : (eCell k n + 2 * n) ∣ (eCell k n + 2 * n) * dInact k n := Nat.dvd_mul_right _ _
  constructor
  · intro h
    have := (Nat.dvd_add_right h).mp (hid ▸ hdvd_rhs)
    exact this
  · intro h
    exact (Nat.dvd_add_left h).mp (hid ▸ hdvd_rhs)

/-! ### Part C1: Corona Decomposition, Closed-Form `dInact` (`n = 4, 5`), and `n = 5` Separations -/

private theorem listSum_perm {l1 l2 : List Nat} (hp : List.Perm l1 l2) : listSum l1 = listSum l2 := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [listSum, ih]
  | swap a b l => simp only [listSum]; ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def sumRange (lo len : Nat) (f : Nat → Nat) : Nat :=
  match len with
  | 0 => 0
  | m + 1 => f lo + sumRange (lo + 1) m f

private theorem listSum_group_by_len (len lo : Nat) (l : List (List (List Bool))) (c : Nat → Nat) (f : Nat → Nat)
    (hbounds : ∀ S ∈ l, lo ≤ S.length ∧ S.length < lo + len)
    (hcounts : ∀ j, lo ≤ j → j < lo + len → (l.filter fun S => S.length == j).length = c j) :
    listSum (l.map fun S => f S.length) = sumRange lo len fun j => c j * f j := by
  induction len generalizing lo l with
  | zero =>
    cases l with
    | nil => rfl
    | cons S _ =>
      have hs := hbounds S List.mem_cons_self
      omega
  | succ len ih =>
    let l_lo := l.filter fun S => S.length == lo
    let l_hi := l.filter fun S => !(S.length == lo)
    have hperm := perm_filter_append_not (fun S : List (List Bool) => S.length == lo) l
    have hsum_perm : listSum (l.map fun S => f S.length) =
        listSum (l_lo.map fun S => f S.length) + listSum (l_hi.map fun S => f S.length) := by
      rw [listSum_perm (hperm.map _), List.map_append, listSum_append]
    have hlo_map : l_lo.map (fun S => f S.length) = l_lo.map (fun _ => f lo) :=
      listMap_eq_of_forall l_lo _ _ fun S hS => congrArg f ((nat_beq_eq_true_iff _ _).mp (List.mem_filter.mp hS).2)
    have hlo_sum : listSum (l_lo.map fun S => f S.length) = c lo * f lo := by
      rw [hlo_map, listSum_map_const, hcounts lo (Nat.le_refl lo) (by omega), Nat.mul_comm]
    have hhi_bounds : ∀ S ∈ l_hi, lo + 1 ≤ S.length ∧ S.length < (lo + 1) + len := by
      intro S hS
      have hsf := List.mem_filter.mp hS
      have hne : S.length ≠ lo := fun heq => by
        have h2 := hsf.2
        rw [heq, nat_beq_self] at h2
        exact Bool.noConfusion h2
      have hb := hbounds S hsf.1
      exact ⟨Nat.lt_of_le_of_ne hb.1 (Ne.symm hne), by have hb2 := hb.2; omega⟩
    have hhi_counts : ∀ j, lo + 1 ≤ j → j < (lo + 1) + len →
        (l_hi.filter fun S => S.length == j).length = c j := by
      intro j hj1 hj2
      dsimp only [l_hi]
      rw [list_filter_filter_eq]
      have heq_f : l.filter (fun S => !(S.length == lo) && (S.length == j)) =
          l.filter (fun S => S.length == j) := by
        apply list_filter_ext_mem
        intro S _
        cases hsj : (S.length == j)
        · simp [Bool.and_false]
        · have heq := (nat_beq_eq_true_iff _ _).mp hsj
          have hne : S.length ≠ lo := by omega
          have hbf : (S.length == lo) = false := (nat_beq_false_iff _ _).mpr hne
          simp [hbf]
      rw [heq_f]
      exact hcounts j (by omega) (by omega)
    rw [hsum_perm, hlo_sum, ih (lo + 1) l_hi hhi_bounds hhi_counts, sumRange]

private theorem allIndepSubsets_mem {l S : List (List Bool)} (hS : S ∈ allIndepSubsets l) :
    ∀ x ∈ S, x ∈ l := by
  have aux : ∀ m : Nat, ∀ a : List (List Bool), a.length ≤ m →
      ∀ T ∈ allIndepSubsets a, ∀ x ∈ T, x ∈ a := by
    intro m
    induction m with
    | zero =>
      intro a ha T hT x hx
      cases a with
      | nil =>
        rw [allIndepSubsets_nil, List.mem_singleton] at hT
        subst hT; cases hx
      | cons _ _ => exact absurd ha (Nat.not_succ_le_zero _)
    | succ m ih =>
      intro a ha T hT x hx
      cases a with
      | nil =>
        rw [allIndepSubsets_nil, List.mem_singleton] at hT
        subst hT; cases hx
      | cons b bs =>
        have hbs : bs.length ≤ m := Nat.le_of_succ_le_succ ha
        have hbf : (bs.filter fun c => !(coversMask b c)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hbs
        rw [allIndepSubsets_cons, List.mem_append, List.mem_map] at hT
        rcases hT with hT0 | ⟨T', hT', rfl⟩
        · exact List.mem_cons_of_mem _ (ih bs hbs T hT0 x hx)
        · cases List.mem_cons.mp hx with
          | inl hxb => exact hxb ▸ List.mem_cons_self
          | inr hxT =>
            have hmemf := ih _ hbf T' hT' x hxT
            exact List.mem_cons_of_mem _ (List.mem_filter.mp hmemf).1
  exact aux l.length l (Nat.le_refl _) S hS

/-- Exact corona reduction when the RHS layer `l2` has no internal edges:
`indepSum w (l3 ++ l2)` sums only over `allIndepSubsets l3` (`76` leaves for Petersen `KG(5,2)`). -/
theorem indepSum_append_no_edges_right (w : List Bool → Nat) (l3 l2 : List (List Bool))
    (hno2 : ∀ u ∈ l2, ∀ v ∈ l2, coversMask u v = false) :
    indepSum w (l3 ++ l2) =
      listSum ((allIndepSubsets l3).map fun S =>
        listProd (S.map w) * listProd ((l2.filter fun v => S.all fun u => !(coversMask u v)).map fun x => 1 + w x)) := by
  have aux : ∀ m : Nat, ∀ a b : List (List Bool), a.length ≤ m →
      (∀ u ∈ b, ∀ v ∈ b, coversMask u v = false) →
      indepSum w (a ++ b) =
        listSum ((allIndepSubsets a).map fun S =>
          listProd (S.map w) * listProd ((b.filter fun v => S.all fun u => !(coversMask u v)).map fun x => 1 + w x)) := by
    intro m
    induction m with
    | zero =>
      intro a b ha hno
      cases a with
      | nil =>
        have hall_true : b.filter (fun _ => true) = b := by
          clear hno
          induction b with | nil => rfl | cons x xs ixb => exact congrArg (x :: ·) ixb
        rw [List.nil_append, indepSum_eq_prod_of_no_edges w b hno, allIndepSubsets_nil,
            List.map_singleton, listSum, listSum, Nat.add_zero, List.map_nil, listProd, Nat.one_mul]
        simp only [List.all_nil, hall_true]
      | cons _ _ => exact absurd ha (Nat.not_succ_le_zero _)
    | succ m ih =>
      intro a b ha hno
      cases a with
      | nil =>
        have hall_true : b.filter (fun _ => true) = b := by
          clear hno
          induction b with | nil => rfl | cons x xs ixb => exact congrArg (x :: ·) ixb
        rw [List.nil_append, indepSum_eq_prod_of_no_edges w b hno, allIndepSubsets_nil,
            List.map_singleton, listSum, listSum, Nat.add_zero, List.map_nil, listProd, Nat.one_mul]
        simp only [List.all_nil, hall_true]
      | cons x xs =>
        have hxs : xs.length ≤ m := Nat.le_of_succ_le_succ ha
        have hxf : (xs.filter fun c => !(coversMask x c)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hxs
        have hno' : ∀ u ∈ b.filter fun v => !(coversMask x v),
            ∀ v ∈ b.filter fun v => !(coversMask x v), coversMask u v = false :=
          fun u hu v hv => hno u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1
        rw [List.cons_append, indepSum_cons, List.filter_append]
        rw [ih xs b hxs hno, ih (xs.filter fun c => !(coversMask x c)) (b.filter fun v => !(coversMask x v)) hxf hno']
        rw [allIndepSubsets_cons, List.map_append, listSum_append, listSum_mul_left, List.map_map, List.map_map]
        apply congrArg (listSum _ + ·)
        apply congrArg listSum
        apply listMap_eq_of_forall
        intro S _
        have hflt : (b.filter fun v => !(coversMask x v)).filter (fun v => S.all fun u => !(coversMask u v)) =
            b.filter fun v => (x :: S).all fun u => !(coversMask u v) := by
          rw [list_filter_filter_eq]
          apply list_filter_ext_mem
          intro v _
          rfl
        dsimp only [Function.comp_def]
        rw [hflt, List.map_cons, listProd, Nat.mul_assoc]
  exact aux l3.length l3 l2 (Nat.le_refl _) hno2

/-- Symbolic `n = 4` closed form `dInact k 4 = (2 * aBlock k 2 - 1) ^ 3` for all `k ≥ 1`. -/
theorem dInact_4_all_k (k : Nat) (hk : 1 ≤ k) : dInact k 4 = dInact4Formula k := by
  let w := aBlock k 2 - 1
  have hall_cnt : ((diffuseMasks 4).all fun m => m.count false == 2) = true := by decide
  have hall_lt : ((allIndepSubsets (diffuseMasks 4)).all fun S => S.length < 4) = true := by decide
  have hc0 : ((allIndepSubsets (diffuseMasks 4)).filter fun S => S.length == 0).length = 1 := by decide
  have hc1 : ((allIndepSubsets (diffuseMasks 4)).filter fun S => S.length == 1).length = 6 := by decide
  have hc2 : ((allIndepSubsets (diffuseMasks 4)).filter fun S => S.length == 2).length = 12 := by decide
  have hc3 : ((allIndepSubsets (diffuseMasks 4)).filter fun S => S.length == 3).length = 8 := by decide
  let c : Nat → Nat
    | 0 => 1
    | 1 => 6
    | 2 => 12
    | _ => 8
  have hmap : (allIndepSubsets (diffuseMasks 4)).map (fun S => listProd (S.map (maskWeight k))) =
      (allIndepSubsets (diffuseMasks 4)).map (fun S => w ^ S.length) := by
    refine listMap_eq_of_forall _ _ _ fun S hS => ?_
    have hsm : S.map (maskWeight k) = S.map (fun _ => w) := by
      refine listMap_eq_of_forall S _ _ fun x hx => ?_
      have hx_diff := allIndepSubsets_mem hS x hx
      have hcnt2 : x.count false = 2 := (nat_beq_eq_true_iff _ _).mp (List.all_eq_true.mp hall_cnt x hx_diff)
      simp only [maskWeight, hcnt2, w]
    rw [hsm, listProd_const_val]
  have hbounds : ∀ S ∈ allIndepSubsets (diffuseMasks 4), 0 ≤ S.length ∧ S.length < 0 + 4 := fun S hS =>
    ⟨Nat.zero_le _, decide_eq_true_eq.mp (List.all_eq_true.mp hall_lt S hS)⟩
  have hcounts : ∀ j, 0 ≤ j → j < 0 + 4 →
      ((allIndepSubsets (diffuseMasks 4)).filter fun S => S.length == j).length = c j := by
    intro j _ hj4
    cases j with
    | zero => exact hc0
    | succ j1 => cases j1 with
      | zero => exact hc1
      | succ j2 => cases j2 with
        | zero => exact hc2
        | succ j3 => cases j3 with
          | zero => exact hc3
          | succ j4 => exact absurd hj4 (by omega)
  have hsum : dInact k 4 = 1 + 6 * w + 12 * w ^ 2 + 8 * w ^ 3 := by
    rw [dInact, indepSum_eq_sum_allIndepSubsets, hmap, listSum_group_by_len 4 0 _ c (fun j => w ^ j) hbounds hcounts]
    dsimp only [sumRange, c]
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    have hpow1 : w ^ 1 = w := Nat.pow_one w
    rw [hpow1]
    ac_rfl
  have hab3 : 3 ≤ aBlock k 2 := aBlock_ge_three k 2 hk (by decide)
  have hw_eq : 2 * aBlock k 2 - 1 = 2 * w + 1 := by simp only [w]; omega
  rw [hsum, dInact4Formula, hw_eq]
  have hw2 : w ^ 2 = w * w := by rw [Nat.pow_succ, Nat.pow_one]
  have hw3 : w ^ 3 = w * (w * w) := by rw [Nat.pow_succ, hw2]; ac_rfl
  have hp3 : (2 * w + 1) ^ 3 = (2 * w + 1) * ((2 * w + 1) * (2 * w + 1)) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
  rw [hp3, hw2, hw3]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  have ha0 : 2 * w * (2 * w * (2 * w)) = 8 * (w * (w * w)) := by ac_rfl
  have ha1 : 2 * w * (2 * w) = 4 * (w * w) := by ac_rfl
  rw [ha0, ha1]
  omega

def layer3Masks5 : List (List Bool) :=
  (allMasks 5).filter fun m => m.count true == 3

/-- Symbolic `N1b` Petersen-corona theorem: `dInact k 5 = dInact5Formula k` for ALL `k : Nat`. -/
theorem N1b_petersen_corona_all_k (k : Nat) : dInact k 5 = dInact5Formula k := by
  let w3 := aBlock k 2 - 1
  let a3 := aBlock k 3
  have hf3 : (diffuseMasks 5).filter (fun m => m.count true == 3) = layer3Masks5 := by decide
  have hf2 : (diffuseMasks 5).filter (fun m => !(m.count true == 3)) = layer2Masks5 := by decide
  have hperm5 : List.Perm (diffuseMasks 5) (layer3Masks5 ++ layer2Masks5) := by
    have p := perm_filter_append_not (fun m : List Bool => m.count true == 3) (diffuseMasks 5)
    rwa [hf3, hf2] at p
  have hno2_all : (layer2Masks5.all fun u => layer2Masks5.all fun v => !(coversMask u v)) = true := by decide
  have hno2 : ∀ u ∈ layer2Masks5, ∀ v ∈ layer2Masks5, coversMask u v = false := by
    intro u hu v hv
    have huv := List.all_eq_true.mp (List.all_eq_true.mp hno2_all u hu) v hv
    cases hc : coversMask u v
    · rfl
    · rw [hc] at huv; exact Bool.noConfusion huv
  have h3_cnt : (layer3Masks5.all fun m => m.count false == 2) = true := by decide
  have h2_cnt : (layer2Masks5.all fun m => m.count false == 3) = true := by decide
  have hind_prop : ((allIndepSubsets layer3Masks5).all fun S =>
      decide (S.length ≤ 4) &&
      ((layer2Masks5.filter fun v => S.all fun u => !(coversMask u v)).length == 10 - S.length)) = true := by
    decide
  have hc0 : ((allIndepSubsets layer3Masks5).filter fun S => S.length == 0).length = 1 := by decide
  have hc1 : ((allIndepSubsets layer3Masks5).filter fun S => S.length == 1).length = 10 := by decide
  have hc2 : ((allIndepSubsets layer3Masks5).filter fun S => S.length == 2).length = 30 := by decide
  have hc3 : ((allIndepSubsets layer3Masks5).filter fun S => S.length == 3).length = 30 := by decide
  have hc4 : ((allIndepSubsets layer3Masks5).filter fun S => S.length == 4).length = 5 := by decide
  let c : Nat → Nat
    | 0 => 1
    | 1 => 10
    | 2 => 30
    | 3 => 30
    | _ => 5
  have hmap : (allIndepSubsets layer3Masks5).map (fun S =>
      listProd (S.map (maskWeight k)) *
      listProd ((layer2Masks5.filter fun v => S.all fun u => !(coversMask u v)).map fun x => 1 + maskWeight k x)) =
      (allIndepSubsets layer3Masks5).map (fun S => w3 ^ S.length * a3 ^ (10 - S.length)) := by
    refine listMap_eq_of_forall _ _ _ fun S hS => ?_
    have hp := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hind_prop S hS)
    have hsurv_len : (layer2Masks5.filter fun v => S.all fun u => !(coversMask u v)).length = 10 - S.length :=
      (nat_beq_eq_true_iff _ _).mp hp.2
    have hm1 : S.map (maskWeight k) = S.map (fun _ => w3) := by
      refine listMap_eq_of_forall S _ _ fun x hx => ?_
      have hx3 := allIndepSubsets_mem hS x hx
      have hxf : x.count false = 2 := (nat_beq_eq_true_iff _ _).mp (List.all_eq_true.mp h3_cnt x hx3)
      simp only [maskWeight, hxf, w3]
    have ha3_pos := aBlock_pos k 3
    have hm2 : ((layer2Masks5.filter fun v => S.all fun u => !(coversMask u v)).map fun x => 1 + maskWeight k x) =
        (layer2Masks5.filter fun v => S.all fun u => !(coversMask u v)).map fun _ => a3 := by
      refine listMap_eq_of_forall _ _ _ fun v hv => ?_
      have hv2 := (List.mem_filter.mp hv).1
      have hvf : v.count false = 3 := (nat_beq_eq_true_iff _ _).mp (List.all_eq_true.mp h2_cnt v hv2)
      simp only [maskWeight, hvf, a3]
      omega
    rw [hm1, hm2, listProd_const_val, listProd_const_val, hsurv_len]
  have hbounds : ∀ S ∈ allIndepSubsets layer3Masks5, 0 ≤ S.length ∧ S.length < 0 + 5 := by
    intro S hS
    have hp := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hind_prop S hS)
    exact ⟨Nat.zero_le _, Nat.lt_succ_of_le (decide_eq_true_eq.mp hp.1)⟩
  have hcounts : ∀ j, 0 ≤ j → j < 0 + 5 →
      ((allIndepSubsets layer3Masks5).filter fun S => S.length == j).length = c j := by
    intro j _ hj5
    cases j with
    | zero => exact hc0
    | succ j1 => cases j1 with
      | zero => exact hc1
      | succ j2 => cases j2 with
        | zero => exact hc2
        | succ j3 => cases j3 with
          | zero => exact hc3
          | succ j4 => cases j4 with
            | zero => exact hc4
            | succ j5 => exact absurd hj5 (by omega)
  rw [dInact, indepSum_perm (maskWeight k) hperm5,
      indepSum_append_no_edges_right (maskWeight k) layer3Masks5 layer2Masks5 hno2,
      hmap, listSum_group_by_len 5 0 _ c (fun j => w3 ^ j * a3 ^ (10 - j)) hbounds hcounts]
  dsimp only [sumRange, c]
  simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  have hpow1 : w3 ^ 1 = w3 := Nat.pow_one w3
  rw [hpow1]
  dsimp only [dInact5Formula, w3, a3]
  have h10 : 10 * ((aBlock k 2 - 1) * aBlock k 3 ^ 9) = 10 * (aBlock k 2 - 1) * aBlock k 3 ^ 9 := by ac_rfl
  have h30a : 30 * ((aBlock k 2 - 1) ^ 2 * aBlock k 3 ^ 8) = 30 * (aBlock k 2 - 1) ^ 2 * aBlock k 3 ^ 8 := by ac_rfl
  have h30b : 30 * ((aBlock k 2 - 1) ^ 3 * aBlock k 3 ^ 7) = 30 * (aBlock k 2 - 1) ^ 3 * aBlock k 3 ^ 7 := by ac_rfl
  have h5 : 5 * ((aBlock k 2 - 1) ^ 4 * aBlock k 3 ^ 6) = 5 * (aBlock k 2 - 1) ^ 4 * aBlock k 3 ^ 6 := by ac_rfl
  rw [h10, h30a, h30b, h5]
  ac_rfl

/-- All-`k` symbolic closed form `Z_{Cover_4}(w) = Z_Cover_n1a 4 k`. -/
theorem Z_Cover_4_all_k (k : Nat) (hk : 1 ≤ k) : Z_Cover 4 k = Z_Cover_n1a 4 k := by
  rw [N1a_two_branch_theorem 4 k (by decide) hk, dInact_4_all_k k hk, Z_Cover_n1a]
  rfl

/-- All-`k` symbolic Petersen-corona closed form `Z_{Cover_5}(w) = Z_Cover_n1a 5 k`. -/
theorem Z_Cover_5_all_k (k : Nat) (hk : 1 ≤ k) : Z_Cover 5 k = Z_Cover_n1a 5 k := by
  rw [N1a_two_branch_theorem 5 k (by decide) hk, N1b_petersen_corona_all_k k, Z_Cover_n1a]
  rfl

/-- `173 / 242 / 415 / 416` exact decimal separation on `n = 5` (`|L(5,4)|=|L(5,5)|=173d`, `F(4,5)=173d`, `Z_Cover_5=242d`, `|O_{4,5}|=415d`, `|O_{5,5}|=416d`). -/
theorem anchor_L_5_4_eq_5_5 : lawN 4 5 = lawN 5 5 := by
  have h45 := N1a_n5_stabilizes 5 (by decide)
  exact h45.1.symm

theorem anchor_L_5_5_173d_lo : 10 ^ 172 ≤ lawN 5 5 := by decide
theorem anchor_L_5_5_173d_hi : lawN 5 5 < 10 ^ 173 := by decide
theorem anchor_F_4_5_173d_lo : 10 ^ 172 ≤ evenCount 4 5 := by decide
theorem anchor_F_4_5_173d_hi : evenCount 4 5 < 10 ^ 173 := by decide
theorem anchor_Z_5_4_242d_lo : 10 ^ 241 ≤ Z_Cover_n1a 5 4 := by decide
theorem anchor_Z_5_4_242d_hi : Z_Cover_n1a 5 4 < 10 ^ 242 := by decide
theorem anchor_O_5_1_44d_lo : 10 ^ 43 ≤ evenCount 1 5 * Z_Cover_n1a 5 1 := by decide
theorem anchor_O_5_1_44d_hi : evenCount 1 5 * Z_Cover_n1a 5 1 < 10 ^ 44 := by decide
theorem anchor_O_5_2_256d_lo : 10 ^ 255 ≤ evenCount 2 5 * Z_Cover_n1a 5 2 := by decide
theorem anchor_O_5_2_256d_hi : evenCount 2 5 * Z_Cover_n1a 5 2 < 10 ^ 256 := by decide
set_option exponentiation.threshold 600 in
theorem anchor_O_5_3_392d_lo : 10 ^ 391 ≤ evenCount 3 5 * Z_Cover_n1a 5 3 := by decide
set_option exponentiation.threshold 600 in
theorem anchor_O_5_3_392d_hi : evenCount 3 5 * Z_Cover_n1a 5 3 < 10 ^ 392 := by decide
set_option exponentiation.threshold 600 in
theorem anchor_O_5_4_415d_lo : 10 ^ 414 ≤ evenCount 4 5 * Z_Cover_n1a 5 4 := by decide
set_option exponentiation.threshold 600 in
theorem anchor_O_5_4_415d_hi : evenCount 4 5 * Z_Cover_n1a 5 4 < 10 ^ 415 := by decide
set_option exponentiation.threshold 600 in
theorem anchor_O_5_5_416d_lo : 10 ^ 415 ≤ evenCount 5 5 * Z_Cover_n1a 5 5 := by decide
set_option exponentiation.threshold 600 in
theorem anchor_O_5_5_416d_hi : evenCount 5 5 * Z_Cover_n1a 5 5 < 10 ^ 416 := by decide
theorem anchor_O_5_5_eq_ten_mul_O_5_4 :
    evenCount 5 5 * Z_Cover_n1a 5 5 = 10 * (evenCount 4 5 * Z_Cover_n1a 5 4) := by decide

theorem anchor_F_2_3 : evenCount 2 3 = 65536 := by decide
theorem anchor_O_3_2 : evenCount 2 3 * Z_Cover 3 2 = 6768230400 := by decide
theorem anchor_rem_4_1 : (8 * (dInact4Formula 1 - dAct 1 4)) % (eCell 1 4 + 8) = 8 := by decide

/-! ### Part D: Genuine Subtype Bijection & Cardinality `|{p : Profile n k // Spec p}| = F(k,n) * Z_{Cover_n}(w)` -/

private theorem nodup_singleton_local {α : Type} (a : α) : [a].Nodup :=
  List.nodup_cons.mpr ⟨(fun h => by cases h), List.nodup_nil⟩

private theorem list_all_eq_false_exists_local {α : Type} (l : List α) (p : α → Bool)
    (h : l.all p = false) : ∃ a ∈ l, p a = false := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    rw [List.all_cons] at h
    cases hpa : p a with
    | false => exact ⟨a, List.mem_cons_self, hpa⟩
    | true =>
      rw [hpa, Bool.true_and] at h
      obtain ⟨x, hx, hpx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

private theorem nodup_map_inj_local {α β : Type} (l : List α) (f : α → β)
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ha : a ∉ as := (List.nodup_cons.mp hl).1
    have has : as.Nodup := (List.nodup_cons.mp hl).2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih has (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
    exact ha ((hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfab) ▸ hb)

private theorem nodup_flatMap_disjoint_local {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 a2, a1 ∈ l → a2 ∈ l → a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∈ f a2 → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ha : a ∉ as := (List.nodup_cons.mp hl).1
    have has : as.Nodup := (List.nodup_cons.mp hl).2
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨hf a List.mem_cons_self, ih has (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x1 x2 h1 h2 => hdisj x1 x2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)), ?_⟩
    intro b1 hb1 b2 hb2 heq
    subst heq
    rcases List.mem_flatMap.mp hb2 with ⟨a', ha', hb2'⟩
    have hne : a ≠ a' := fun h => ha (h ▸ ha')
    exact hdisj a a' List.mem_cons_self (List.mem_cons_of_mem _ ha') hne b1 hb1 hb2'

private theorem hasJ_inJ_exists {n : Nat} {m : List Bool} (hm : m ∈ allProperMaskLists n) :
    ∃ i : Fin n, !(listGetBool m i.val) = true :=
  let ⟨j, hjj⟩ := (allProperMaskLists_spec hm).2.2
  ⟨j, by rw [hjj]; rfl⟩

private theorem evenDesc_beq_iff {n k : Nat} (σ1 σ2 : EvenDesc n k) :
    (σ1.raw == σ2.raw) = true ↔ σ1 = σ2 := by
  constructor
  · intro h; exact canonPart_eq_of_raw_eq (eq_of_beq h)
  · intro h; subst h; exact beq_self_eq_true σ1.raw

private theorem canonPart_beq_iff {n k : Nat} {inJ : Fin n → Bool} (p1 p2 : CanonPart n k inJ) :
    (p1.raw == p2.raw) = true ↔ p1 = p2 := by
  constructor
  · intro h; exact canonPart_eq_of_raw_eq (eq_of_beq h)
  · intro h; subst h; exact beq_self_eq_true p1.raw

private theorem mem_enumCanonParts {n k : Nat} (inJ : Fin n → Bool) (hne : ∃ i, inJ i = true)
    (p : CanonPart n k inJ) : p ∈ enumCanonParts n k inJ hne := by
  have hp := inPart_repTuple p
  obtain ⟨q, hq_mem, hq_in⟩ := exists_inPart_mem_enumCanonParts inJ hne p.repTuple p.repTuple_isR hp.2.1
  have heq : q = p := canonPart_eq_of_raw_eq (inPart_unique_raw hq_in hp)
  exact heq ▸ hq_mem

private def finBoolPairs (b : Nat) : List (Fin b × Bool) :=
  (List.finRange b).flatMap fun c => [(c, false), (c, true)]

private theorem finBoolPairs_length (b : Nat) : (finBoolPairs b).length = 2 * b := by
  unfold finBoolPairs
  have aux : ∀ l : List (Fin b), (l.flatMap fun c => [(c, false), (c, true)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_cons, List.length_nil,
          ih, List.length_cons]
      omega
  rw [aux, List.length_finRange]

private theorem mem_finBoolPairs (b : Nat) (x : Fin b × Bool) : x ∈ finBoolPairs b := by
  rcases x with ⟨c, s⟩
  unfold finBoolPairs
  apply List.mem_flatMap.mpr
  refine ⟨c, List.mem_finRange c, ?_⟩
  cases s
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem finBoolPairs_nodup (b : Nat) : (finBoolPairs b).Nodup := by
  unfold finBoolPairs
  have aux : ∀ l : List (Fin b), l.Nodup → (l.flatMap fun c => [(c, false), (c, true)]).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.flatMap_cons]
      have ha_not : a ∉ as := (List.nodup_cons.mp hl).1
      have has : as.Nodup := (List.nodup_cons.mp hl).2
      apply List.nodup_append.mpr
      refine ⟨?_, ih has, ?_⟩
      · apply List.nodup_cons.mpr
        refine ⟨?_, nodup_singleton_local _⟩
        intro hm
        rcases List.mem_singleton.mp hm with h1
        cases h1
      · intro x hx1 y hy2 heq
        subst heq
        rcases List.mem_flatMap.mp hy2 with ⟨c, hc, hxc⟩
        have hca : a = c := by
          rcases List.mem_cons.mp hx1 with rfl | hx1'
          · rcases List.mem_cons.mp hxc with h | h
            · exact congrArg Prod.fst h
            · rcases List.mem_singleton.mp h with h'; exact congrArg Prod.fst h'
          · rcases List.mem_singleton.mp hx1' with rfl
            rcases List.mem_cons.mp hxc with h | h
            · exact congrArg Prod.fst h
            · rcases List.mem_singleton.mp h with h'; exact congrArg Prod.fst h'
        exact ha_not (hca ▸ hc)
  exact aux (List.finRange b) (List.nodup_finRange b)

private def optFinBoolPairs (b : Nat) : List (Option (Fin b × Bool)) :=
  none :: (finBoolPairs b).map some

private theorem optFinBoolPairs_length (b : Nat) : (optFinBoolPairs b).length = 2 * b + 1 := by
  unfold optFinBoolPairs
  rw [List.length_cons, List.length_map, finBoolPairs_length]

private theorem mem_optFinBoolPairs (b : Nat) (x : Option (Fin b × Bool)) : x ∈ optFinBoolPairs b := by
  unfold optFinBoolPairs
  cases x with
  | none => exact List.mem_cons_self
  | some v => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, mem_finBoolPairs b v, rfl⟩)

private theorem optFinBoolPairs_nodup (b : Nat) : (optFinBoolPairs b).Nodup := by
  unfold optFinBoolPairs
  apply List.nodup_cons.mpr
  refine ⟨?_, nodup_map_inj_local (finBoolPairs b) some (finBoolPairs_nodup b) (fun _ _ _ _ h => Option.some.inj h)⟩
  intro hmem
  rcases List.mem_map.mp hmem with ⟨_, _, heq⟩
  cases heq

private def updateDep {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} (f : (a : A) → B a) (a0 : A) (val : B a0) : (a : A) → B a :=
  fun a =>
    match h : beq a0 a with
    | true => (hbeq a0 a).mp h ▸ val
    | false => f a

private theorem updateDep_self {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} (f : (a : A) → B a) (a0 : A) (val : B a0) :
    updateDep beq hbeq f a0 val a0 = val := by
  unfold updateDep
  have h1 : beq a0 a0 = true := (hbeq a0 a0).mpr rfl
  split
  · rfl
  · next h2 => rw [h1] at h2; exact Bool.noConfusion h2

private theorem updateDep_ne {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} (f : (a : A) → B a) (a0 : A) (val : B a0) {a : A} (hne : a ≠ a0) :
    updateDep beq hbeq f a0 val a = f a := by
  unfold updateDep
  split
  · next h1 => exact absurd ((hbeq a0 a).mp h1).symm hne
  · rfl

private theorem updateDep_inj_val {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} {f1 f2 : (a : A) → B a} {a0 : A} {v1 v2 : B a0}
    (heq : updateDep beq hbeq f1 a0 v1 = updateDep beq hbeq f2 a0 v2) : v1 = v2 := by
  have h := congrFun heq a0
  rw [updateDep_self, updateDep_self] at h
  exact h

private theorem updateDep_inj_tail {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} {f1 f2 : (a : A) → B a} {a0 : A} {v1 v2 : B a0}
    (hf1 : f1 a0 = f2 a0)
    (heq : updateDep beq hbeq f1 a0 v1 = updateDep beq hbeq f2 a0 v2) : f1 = f2 := by
  funext a
  cases hb : beq a0 a with
  | true =>
    have ha : a = a0 := ((hbeq a0 a).mp hb).symm
    subst ha; exact hf1
  | false =>
    have ha : a ≠ a0 := fun heq => by rw [heq, (hbeq a0 a0).mpr rfl] at hb; cases hb
    have h := congrFun heq a
    rw [updateDep_ne beq hbeq f1 a0 v1 ha, updateDep_ne beq hbeq f2 a0 v2 ha] at h
    exact h

private def enumDepPi {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} (choices : ∀ a : A, List (B a)) (dflt : (a : A) → B a) :
    List A → List ((a : A) → B a)
  | [] => [dflt]
  | a0 :: rest =>
    (choices a0).flatMap fun val =>
      (enumDepPi beq hbeq choices dflt rest).map fun f =>
        updateDep beq hbeq f a0 val

private theorem enumDepPi_length {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} (choices : ∀ a : A, List (B a)) (dflt : (a : A) → B a) (l : List A) :
    (enumDepPi beq hbeq choices dflt l).length = listProd (l.map fun a => (choices a).length) := by
  induction l with
  | nil => rfl
  | cons a0 rest ih =>
    rw [enumDepPi, List.map_cons, listProd, ← ih]
    clear ih
    induction choices a0 with
    | nil => simp [List.flatMap_nil]
    | cons c cs ihc =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ihc, List.length_cons,
          Nat.succ_mul, Nat.add_comm]

private theorem enumDepPi_out_eq {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} (choices : ∀ a : A, List (B a)) (dflt : (a : A) → B a) (l : List A)
    {f : (a : A) → B a} (hf : f ∈ enumDepPi beq hbeq choices dflt l) :
    ∀ a, a ∉ l → f a = dflt a := by
  induction l generalizing f with
  | nil =>
    intro a _
    cases List.mem_singleton.mp hf
    rfl
  | cons a0 rest ih =>
    intro a ha
    rw [enumDepPi, List.mem_flatMap] at hf
    rcases hf with ⟨val, _, hf'⟩
    rcases List.mem_map.mp hf' with ⟨f0, hf0, rfl⟩
    have ha0 : a ≠ a0 := fun heq => ha (heq ▸ List.mem_cons_self)
    have harest : a ∉ rest := fun h => ha (List.mem_cons_of_mem _ h)
    rw [updateDep_ne beq hbeq f0 a0 val ha0]
    exact ih hf0 a harest

private theorem enumDepPi_nodup {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} (choices : ∀ a : A, List (B a)) (dflt : (a : A) → B a) (l : List A)
    (hl : l.Nodup) (hc : ∀ a ∈ l, (choices a).Nodup) :
    (enumDepPi beq hbeq choices dflt l).Nodup := by
  induction l with
  | nil => exact nodup_singleton_local dflt
  | cons a0 rest ih =>
    have ha0_not : a0 ∉ rest := (List.nodup_cons.mp hl).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hl).2
    have hih := ih hrest_nd (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    rw [enumDepPi]
    refine nodup_flatMap_disjoint_local (choices a0) _ (hc a0 List.mem_cons_self) ?_ ?_
    · intro val _
      refine nodup_map_inj_local _ _ hih ?_
      intro f1 hf1 f2 hf2 heq
      have hf10 : f1 a0 = dflt a0 := enumDepPi_out_eq beq hbeq choices dflt rest hf1 a0 ha0_not
      have hf20 : f2 a0 = dflt a0 := enumDepPi_out_eq beq hbeq choices dflt rest hf2 a0 ha0_not
      exact updateDep_inj_tail beq hbeq (hf10.trans hf20.symm) heq
    · intro v1 v2 _ _ hne f hm1 hm2
      rcases List.mem_map.mp hm1 with ⟨f1, _, rfl⟩
      rcases List.mem_map.mp hm2 with ⟨f2, _, heq⟩
      exact hne (updateDep_inj_val beq hbeq heq.symm)

private theorem mem_enumDepPi_iff {A : Type} (beq : A → A → Bool) (hbeq : ∀ x y, beq x y = true ↔ x = y)
    {B : A → Type} (choices : ∀ a : A, List (B a)) (dflt : (a : A) → B a) (l : List A)
    (hmem : ∀ a ∈ l, ∀ v : B a, v ∈ choices a) (f : (a : A) → B a) :
    f ∈ enumDepPi beq hbeq choices dflt l ↔ (∀ a, a ∉ l → f a = dflt a) := by
  constructor
  · exact enumDepPi_out_eq beq hbeq choices dflt l
  · intro hout
    induction l generalizing f with
    | nil =>
      have hfeq : f = dflt := funext fun a => hout a (fun h => by cases h)
      exact hfeq ▸ List.mem_singleton.mpr rfl
    | cons a0 rest ih =>
      let f0 : (a : A) → B a := updateDep beq hbeq f a0 (dflt a0)
      have hf0_out : ∀ a, a ∉ rest → f0 a = dflt a := by
        intro a ha
        cases hb : beq a0 a with
        | true =>
          have ha0 : a = a0 := ((hbeq a0 a).mp hb).symm
          subst ha0; exact updateDep_self beq hbeq f a (dflt a)
        | false =>
          have ha0 : a ≠ a0 := fun heq => by rw [heq, (hbeq a0 a0).mpr rfl] at hb; cases hb
          dsimp only [f0]
          rw [updateDep_ne beq hbeq f a0 (dflt a0) ha0]
          exact hout a (fun h => by
            rcases List.mem_cons.mp h with rfl | h'
            · exact ha0 rfl
            · exact ha h')
      have hf0_mem : f0 ∈ enumDepPi beq hbeq choices dflt rest :=
        ih (fun a ha => hmem a (List.mem_cons_of_mem _ ha)) f0 hf0_out
      have hrec : updateDep beq hbeq f0 a0 (f a0) = f := by
        funext a
        cases hb : beq a0 a with
        | true =>
          have ha0 : a = a0 := ((hbeq a0 a).mp hb).symm
          subst ha0; exact updateDep_self beq hbeq f0 a (f a)
        | false =>
          have ha0 : a ≠ a0 := fun heq => by rw [heq, (hbeq a0 a0).mpr rfl] at hb; cases hb
          rw [updateDep_ne beq hbeq f0 a0 (f a0) ha0]
          exact updateDep_ne beq hbeq f a0 (dflt a0) ha0
      rw [enumDepPi, List.mem_flatMap]
      refine ⟨f a0, hmem a0 List.mem_cons_self (f a0), List.mem_map.mpr ⟨f0, hf0_mem, hrec⟩⟩

private def evenEnum {n k : Nat} (hn : 0 < n) : List ((σ : EvenDesc n k) → Fin σ.b × Bool) :=
  enumDepPi (fun σ1 σ2 => σ1.raw == σ2.raw) evenDesc_beq_iff
    (fun σ => finBoolPairs σ.b) (fun σ => (⟨0, σ.hb_pos⟩, false)) (allEvenDescs n k hn)

private theorem evenEnum_length (n k : Nat) (hn : 0 < n) :
    (evenEnum (k := k) hn).length = evenCount k n := by
  unfold evenEnum
  rw [enumDepPi_length]
  have hm : ((allEvenDescs n k hn).map fun σ => (finBoolPairs σ.b).length) =
      (allEvenDescs n k hn).map fun σ => 2 * σ.b :=
    listMap_eq_of_forall _ _ _ (fun σ _ => finBoolPairs_length σ.b)
  rw [hm]
  exact evenProfileCount_eq_evenCount n k hn

private theorem evenEnum_nodup (n k : Nat) (hn : 0 < n) :
    (evenEnum (k := k) hn).Nodup :=
  enumDepPi_nodup _ evenDesc_beq_iff _ _ (allEvenDescs n k hn)
    (allEvenDescs_nodup n k hn) (fun σ _ => finBoolPairs_nodup σ.b)

private theorem mem_evenEnum (n k : Nat) (hn : 0 < n)
    (fe : (σ : EvenDesc n k) → Fin σ.b × Bool) :
    fe ∈ evenEnum (k := k) hn := by
  unfold evenEnum
  refine (mem_enumDepPi_iff _ evenDesc_beq_iff _ _ (allEvenDescs n k hn)
    (fun σ _ v => mem_finBoolPairs σ.b v) fe).mpr ?_
  intro σ hnot
  exact absurd (mem_enumCanonParts (fun _ => true) ⟨⟨0, hn⟩, rfl⟩ σ) hnot

private def allMaskGapFuncs (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n) :
    List ((p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool)) :=
  enumDepPi (fun p1 p2 => p1.raw == p2.raw) canonPart_beq_iff
    (fun p => optFinBoolPairs p.b) (fun _ => none)
    (enumCanonParts n k (fun i => !(listGetBool m i.val)) (hasJ_inJ_exists hm))

private def isAllNoneMaskFunc {n k : Nat} {inJ : Fin n → Bool} (ps : List (CanonPart n k inJ))
    (f : (p : CanonPart n k inJ) → Option (Fin p.b × Bool)) : Bool :=
  ps.all fun p => (f p).isNone

private def activeMaskGapFuncs (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n) :
    List ((p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool)) :=
  let ps := enumCanonParts n k (fun i => !(listGetBool m i.val)) (hasJ_inJ_exists hm)
  (allMaskGapFuncs n k m hm).filter fun f => !(isAllNoneMaskFunc ps f)

private theorem nodup_filter_drop_unique {α : Type} (l : List α) (pred : α → Bool)
    (hnd : l.Nodup) (u : α) (hu_mem : u ∈ l) (hu_false : pred u = false)
    (huniq : ∀ x ∈ l, pred x = false → x = u) :
    (l.filter pred).length + 1 = l.length := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
    have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
    have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hu_mem with rfl | hu_as
    · have hfl : as.filter pred = as := by
        apply List.filter_eq_self.mpr
        intro x hx
        cases hpx : pred x with
        | true => rfl
        | false =>
          have hxu := huniq x (List.mem_cons_of_mem _ hx) hpx
          exact absurd (hxu ▸ hx) ha_not
      rw [ite_eq_right (fun ht => by rw [hu_false] at ht; exact Bool.noConfusion ht), hfl]
    · have hpa : pred a = true := by
        cases hpa0 : pred a with
        | true => rfl
        | false =>
          have hau := huniq a List.mem_cons_self hpa0
          exact absurd (hau ▸ hu_as) ha_not
      rw [ite_eq_left hpa, List.length_cons]
      have hih := ih has_nd hu_as (fun x hx hpx => huniq x (List.mem_cons_of_mem _ hx) hpx)
      omega

private theorem activeMaskGapFuncs_length (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n) :
    (activeMaskGapFuncs n k m hm).length = gapMaskActiveCard n k m := by
  unfold activeMaskGapFuncs
  dsimp only
  let ps := enumCanonParts n k (fun i => !(listGetBool m i.val)) (hasJ_inJ_exists hm)
  let pred : ((p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool)) → Bool :=
    fun f => !(isAllNoneMaskFunc ps f)
  have hnd : (allMaskGapFuncs n k m hm).Nodup :=
    enumDepPi_nodup _ canonPart_beq_iff _ _ ps (enumCanonParts_nodup n k _ (hasJ_inJ_exists hm)) (fun p _ => optFinBoolPairs_nodup p.b)
  have hu_mem : (fun _ => none) ∈ allMaskGapFuncs n k m hm := by
    unfold allMaskGapFuncs
    exact (mem_enumDepPi_iff _ canonPart_beq_iff _ _ ps (fun p _ v => mem_optFinBoolPairs p.b v) _).mpr (fun _ _ => rfl)
  have hu_false : pred (fun _ => none) = false := by
    have hall : isAllNoneMaskFunc ps (fun _ => none) = true :=
      List.all_eq_true.mpr (fun _ _ => rfl)
    dsimp only [pred]
    rw [hall]; rfl
  have huniq : ∀ f ∈ allMaskGapFuncs n k m hm, pred f = false → f = fun _ => none := by
    intro f _ hpf
    dsimp only [pred] at hpf
    have hall : ps.all (fun p => (f p).isNone) = true := by
      dsimp only [isAllNoneMaskFunc] at hpf
      cases hc : ps.all (fun p => (f p).isNone) with
      | false => rw [hc] at hpf; cases hpf
      | true => rfl
    funext p
    have hpm : p ∈ ps := mem_enumCanonParts (fun i => !(listGetBool m i.val)) (hasJ_inJ_exists hm) p
    have hnone : (f p).isNone = true := List.all_eq_true.mp hall p hpm
    cases hfp : f p with
    | none => rfl
    | some _ => rw [hfp] at hnone; cases hnone
  have hsub := nodup_filter_drop_unique (allMaskGapFuncs n k m hm) pred hnd (fun _ => none) hu_mem hu_false huniq
  have hlen_all : (allMaskGapFuncs n k m hm).length = gapMaskOptions n k m hm := by
    unfold allMaskGapFuncs gapMaskOptions
    rw [enumDepPi_length]
    congr 1
    exact listMap_eq_of_forall _ _ _ (fun p _ => optFinBoolPairs_length p.b)
  have hpos : 1 ≤ gapMaskOptions n k m hm := by
    rw [gapMaskOptions_eq_aBlock n k m hm]
    exact aBlock_pos k (m.count false)
  have hsub_eq : (allMaskGapFuncs n k m hm).filter pred = (allMaskGapFuncs n k m hm).filter fun f => !(isAllNoneMaskFunc ps f) := rfl
  rw [gapMaskActiveCard_eq_options n k m hm, ← hlen_all]
  change (List.filter pred (allMaskGapFuncs n k m hm)).length = (allMaskGapFuncs n k m hm).length - 1
  omega

private theorem activeMaskGapFuncs_nodup (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n) :
    (activeMaskGapFuncs n k m hm).Nodup := by
  unfold activeMaskGapFuncs
  apply nodup_filter_of_nodup
  exact enumDepPi_nodup _ canonPart_beq_iff _ _ _
    (enumCanonParts_nodup n k _ _) (fun p _ => optFinBoolPairs_nodup p.b)

private theorem mem_activeMaskGapFuncs_iff (n k : Nat) (m : List Bool) (hm : m ∈ allProperMaskLists n)
    (f : (p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool)) :
    f ∈ activeMaskGapFuncs n k m hm ↔ ∃ p, f p ≠ none := by
  unfold activeMaskGapFuncs allMaskGapFuncs isAllNoneMaskFunc
  dsimp only
  let ps := enumCanonParts n k (fun i => !(listGetBool m i.val)) (hasJ_inJ_exists hm)
  have hmem_all : f ∈ @enumDepPi (CanonPart n k fun i => !(listGetBool m i.val))
      (fun p1 p2 => p1.raw == p2.raw) canonPart_beq_iff
      (fun p => Option (Fin p.b × Bool))
      (fun p => optFinBoolPairs p.b) (fun _ => none) ps :=
    (@mem_enumDepPi_iff (CanonPart n k fun i => !(listGetBool m i.val))
      (fun p1 p2 => p1.raw == p2.raw) canonPart_beq_iff
      (fun p => Option (Fin p.b × Bool))
      (fun p => optFinBoolPairs p.b) (fun _ => none) ps
      (fun p _ v => mem_optFinBoolPairs p.b v) f).mpr
      (fun p hnot => absurd (mem_enumCanonParts _ (hasJ_inJ_exists hm) p) hnot)
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, hfilt⟩
    have hnot_all : ps.all (fun p => (f p).isNone) = false := by
      cases hfa : ps.all (fun p => (f p).isNone)
      · rfl
      · rw [hfa] at hfilt; cases hfilt
    obtain ⟨p, _, hp_not⟩ := list_all_eq_false_exists_local ps _ hnot_all
    refine ⟨p, fun hnone => by rw [hnone] at hp_not; cases hp_not⟩
  · rintro ⟨p, hp_ne⟩
    refine ⟨hmem_all, ?_⟩
    have hpm : p ∈ ps := mem_enumCanonParts _ (hasJ_inJ_exists hm) p
    have hfalse : (f p).isNone = false := by
      cases hfp : f p with
      | none => exact absurd hfp hp_ne
      | some _ => rfl
    have hnot_all : ps.all (fun q => (f q).isNone) = false := by
      cases hfa : ps.all (fun q => (f q).isNone)
      · rfl
      · have hq := List.all_eq_true.mp hfa p hpm
        rw [hfalse] at hq; cases hq
    rw [hnot_all]; rfl

private theorem allIndepSubsets_prop :
    ∀ (l : List (List Bool)), l.Nodup →
      ∀ S ∈ allIndepSubsets l,
        S.Nodup ∧ (∀ m ∈ S, m ∈ l) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → coversMask a b = false := by
  have aux : ∀ len (l S : List (List Bool)), l.length ≤ len → l.Nodup →
      S ∈ allIndepSubsets l →
      S.Nodup ∧ (∀ m ∈ S, m ∈ l) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → coversMask a b = false := by
    intro len
    induction len with
    | zero =>
      intro l S hl _ hS
      cases l with
      | nil =>
        rw [allIndepSubsets_nil, List.mem_singleton] at hS
        subst hS
        exact ⟨List.nodup_nil, ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
      | cons _ _ => exact absurd hl (Nat.not_succ_le_zero _)
    | succ len ih =>
      intro l S hl hl_nd hS
      cases l with
      | nil =>
        rw [allIndepSubsets_nil, List.mem_singleton] at hS
        subst hS
        exact ⟨List.nodup_nil, ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
      | cons b bs =>
        have hb_not : b ∉ bs := (List.nodup_cons.mp hl_nd).1
        have hbs_nd : bs.Nodup := (List.nodup_cons.mp hl_nd).2
        have hbs : bs.length ≤ len := Nat.le_of_succ_le_succ hl
        have hbf : (bs.filter fun c => !(coversMask b c)).length ≤ len :=
          Nat.le_trans (List.length_filter_le _ _) hbs
        rw [allIndepSubsets_cons, List.mem_append] at hS
        rcases hS with hleft | hright
        · obtain ⟨hnd, hsub, hcov⟩ := ih bs S hbs hbs_nd hleft
          exact ⟨hnd, fun m hm => List.mem_cons_of_mem _ (hsub m hm), hcov⟩
        · rcases List.mem_map.mp hright with ⟨S', hS', rfl⟩
          obtain ⟨hnd', hsub', hcov'⟩ := ih _ S' hbf (nodup_filter_of_nodup bs _ hbs_nd) hS'
          have hsub_bs : ∀ m ∈ S', m ∈ bs ∧ coversMask b m = false := by
            intro m hm
            have hmf := List.mem_filter.mp (hsub' m hm)
            refine ⟨hmf.1, ?_⟩
            cases hc : coversMask b m with
            | false => rfl
            | true => have hnt := hmf.2; rw [hc] at hnt; cases hnt
          have hb_notS' : b ∉ S' := fun h => hb_not (hsub_bs b h).1
          refine ⟨List.nodup_cons.mpr ⟨hb_notS', hnd'⟩, ?_, ?_⟩
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub_bs m hm').1
          · intro x hx y hy hne
            rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hne
            · exact (hsub_bs y hy').2
            · rw [coversMask_symm]; exact (hsub_bs x hx').2
            · exact hcov' x hx' y hy' hne
  intro l hl S hS
  exact aux l.length l S (Nat.le_refl _) hl hS

private theorem allIndepSubsets_nodup_and_sep :
    ∀ (l : List (List Bool)), l.Nodup →
      (allIndepSubsets l).Nodup ∧
      ∀ S1 ∈ allIndepSubsets l, ∀ S2 ∈ allIndepSubsets l, S1 ≠ S2 →
        ∃ m ∈ l, (m ∈ S1 ∧ m ∉ S2) ∨ (m ∈ S2 ∧ m ∉ S1) := by
  have aux : ∀ len (l : List (List Bool)), l.length ≤ len → l.Nodup →
      (allIndepSubsets l).Nodup ∧
      ∀ S1 ∈ allIndepSubsets l, ∀ S2 ∈ allIndepSubsets l, S1 ≠ S2 →
        ∃ m ∈ l, (m ∈ S1 ∧ m ∉ S2) ∨ (m ∈ S2 ∧ m ∉ S1) := by
    intro len
    induction len with
    | zero =>
      intro l hl _
      cases l with
      | nil =>
        refine ⟨nodup_singleton_local _, fun S1 h1 S2 h2 hne => ?_⟩
        rw [allIndepSubsets_nil, List.mem_singleton] at h1 h2
        exact absurd (h1.trans h2.symm) hne
      | cons _ _ => exact absurd hl (Nat.not_succ_le_zero _)
    | succ len ih =>
      intro l hl hl_nd
      cases l with
      | nil =>
        refine ⟨nodup_singleton_local _, fun S1 h1 S2 h2 hne => ?_⟩
        rw [allIndepSubsets_nil, List.mem_singleton] at h1 h2
        exact absurd (h1.trans h2.symm) hne
      | cons b bs =>
        have hb_not : b ∉ bs := (List.nodup_cons.mp hl_nd).1
        have hbs_nd : bs.Nodup := (List.nodup_cons.mp hl_nd).2
        have hbs : bs.length ≤ len := Nat.le_of_succ_le_succ hl
        have hbf : (bs.filter fun c => !(coversMask b c)).length ≤ len :=
          Nat.le_trans (List.length_filter_le _ _) hbs
        obtain ⟨hnd1, hsep1⟩ := ih bs hbs hbs_nd
        obtain ⟨hnd2, hsep2⟩ := ih (bs.filter fun c => !(coversMask b c)) hbf (nodup_filter_of_nodup bs _ hbs_nd)
        have hb_not_left : ∀ S ∈ allIndepSubsets bs, b ∉ S := fun S hS hb_mem =>
          hb_not ((allIndepSubsets_prop bs hbs_nd S hS).2.1 b hb_mem)
        have hmap_nd : ((allIndepSubsets (bs.filter fun c => !(coversMask b c))).map (b :: ·)).Nodup :=
          nodup_map_inj_local _ _ hnd2 (fun _ _ _ _ h => (List.cons.inj h).2)
        have hnd : (allIndepSubsets (b :: bs)).Nodup := by
          rw [allIndepSubsets_cons]
          apply List.nodup_append.mpr
          refine ⟨hnd1, hmap_nd, ?_⟩
          intro S1 hS1 S2 hS2 heq
          subst heq
          rcases List.mem_map.mp hS2 with ⟨S', _, hcons⟩
          exact hb_not_left S1 hS1 (hcons ▸ List.mem_cons_self)
        refine ⟨hnd, fun S1 h1 S2 h2 hne => ?_⟩
        rw [allIndepSubsets_cons, List.mem_append] at h1 h2
        rcases h1 with h1l | h1r <;> rcases h2 with h2l | h2r
        · obtain ⟨m, hm, hdiff⟩ := hsep1 S1 h1l S2 h2l hne
          exact ⟨m, List.mem_cons_of_mem _ hm, hdiff⟩
        · rcases List.mem_map.mp h2r with ⟨S2', _, rfl⟩
          exact ⟨b, List.mem_cons_self, Or.inr ⟨List.mem_cons_self, hb_not_left S1 h1l⟩⟩
        · rcases List.mem_map.mp h1r with ⟨S1', _, rfl⟩
          exact ⟨b, List.mem_cons_self, Or.inl ⟨List.mem_cons_self, hb_not_left S2 h2l⟩⟩
        · rcases List.mem_map.mp h1r with ⟨S1', h1', rfl⟩
          rcases List.mem_map.mp h2r with ⟨S2', h2', rfl⟩
          have hne' : S1' ≠ S2' := fun heq => hne (congrArg (b :: ·) heq)
          obtain ⟨m, hm, hdiff⟩ := hsep2 S1' h1' S2' h2' hne'
          have hm_bs := (List.mem_filter.mp hm).1
          have hmb : m ≠ b := fun heq => hb_not (heq ▸ hm_bs)
          refine ⟨m, List.mem_cons_of_mem _ hm_bs, ?_⟩
          rcases hdiff with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
          · exact Or.inl ⟨List.mem_cons_of_mem _ hm1, fun h => by
              rcases List.mem_cons.mp h with heq | h'
              · exact hmb heq
              · exact hm2 h'⟩
          · exact Or.inr ⟨List.mem_cons_of_mem _ hm1, fun h => by
              rcases List.mem_cons.mp h with heq | h'
              · exact hmb heq
              · exact hm2 h'⟩
  intro l hl
  exact aux l.length l (Nat.le_refl _) hl

private theorem filter_eq_filter_filter_of_forall {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ x ∈ l, P x = true → Q x = true) :
    l.filter P = (l.filter Q).filter P := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hpa : P a with
    | false =>
      have hl1 : (a :: as).filter P = as.filter P := by
        rw [List.filter_cons, ite_eq_right (fun ht => by rw [hpa] at ht; exact Bool.noConfusion ht)]
      rw [hl1]
      cases hqa : Q a with
      | false =>
        have hr1 : (a :: as).filter Q = as.filter Q := by
          rw [List.filter_cons, ite_eq_right (fun ht => by rw [hqa] at ht; exact Bool.noConfusion ht)]
        rw [hr1]; exact htail
      | true =>
        have hr1 : (a :: as).filter Q = a :: as.filter Q := by
          rw [List.filter_cons, ite_eq_left hqa]
        rw [hr1, List.filter_cons, ite_eq_right (fun ht => by rw [hpa] at ht; exact Bool.noConfusion ht)]
        exact htail
    | true =>
      have hqa : Q a = true := h a List.mem_cons_self hpa
      have hl1 : (a :: as).filter P = a :: as.filter P := by
        rw [List.filter_cons, ite_eq_left hpa]
      have hr1 : (a :: as).filter Q = a :: as.filter Q := by
        rw [List.filter_cons, ite_eq_left hqa]
      rw [hl1, hr1, List.filter_cons, ite_eq_left hpa, htail]

private theorem filter_mem_allIndepSubsets :
    ∀ (l : List (List Bool)), l.Nodup → ∀ (P : List Bool → Bool),
      (∀ a ∈ l, ∀ b ∈ l, P a = true → P b = true → a ≠ b → coversMask a b = false) →
      l.filter P ∈ allIndepSubsets l := by
  have aux : ∀ len (l : List (List Bool)), l.length ≤ len → l.Nodup → ∀ (P : List Bool → Bool),
      (∀ a ∈ l, ∀ b ∈ l, P a = true → P b = true → a ≠ b → coversMask a b = false) →
      l.filter P ∈ allIndepSubsets l := by
    intro len
    induction len with
    | zero =>
      intro l hl _ _ _
      cases l with
      | nil => exact List.mem_singleton.mpr rfl
      | cons _ _ => exact absurd hl (Nat.not_succ_le_zero _)
    | succ len ih =>
      intro l hl hl_nd P hind
      cases l with
      | nil => exact List.mem_singleton.mpr rfl
      | cons b bs =>
        have hb_not : b ∉ bs := (List.nodup_cons.mp hl_nd).1
        have hbs_nd : bs.Nodup := (List.nodup_cons.mp hl_nd).2
        have hbs : bs.length ≤ len := Nat.le_of_succ_le_succ hl
        have hbf : (bs.filter fun c => !(coversMask b c)).length ≤ len :=
          Nat.le_trans (List.length_filter_le _ _) hbs
        rw [List.filter_cons, allIndepSubsets_cons, List.mem_append]
        cases hpb : P b with
        | false =>
          left
          exact ih bs hbs hbs_nd P (fun x hx y hy =>
            hind x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        | true =>
          right
          apply List.mem_map.mpr
          have hsub_cov : ∀ c ∈ bs, P c = true → !(coversMask b c) = true := by
            intro c hcb hpc
            have hne : b ≠ c := fun heq => hb_not (heq ▸ hcb)
            have hfc := hind b List.mem_cons_self c (List.mem_cons_of_mem _ hcb) hpb hpc hne
            rw [hfc]; rfl
          have heq_filt : bs.filter P = (bs.filter fun c => !(coversMask b c)).filter P :=
            filter_eq_filter_filter_of_forall bs P (fun c => !(coversMask b c)) hsub_cov
          refine ⟨(bs.filter fun c => !(coversMask b c)).filter P, ?_, ?_⟩
          · exact ih (bs.filter fun c => !(coversMask b c)) hbf (nodup_filter_of_nodup bs _ hbs_nd) P
              (fun x hx y hy => hind x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)
                y (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1))
          · rw [← heq_filt]; rfl
  intro l hl P hind
  exact aux l.length l (Nat.le_refl _) hl P hind

private def transportGapVal {n k : Nat} {m1 m2 : List Bool} (h : m1 = m2)
    (fm : (p : CanonPart n k (fun i => !(listGetBool m2 i.val))) → Option (Fin p.b × Bool))
    (p : CanonPart n k (fun i => !(listGetBool m1 i.val))) : Option (Fin p.b × Bool) := by
  cases h
  exact fm p

private theorem transportGapVal_self {n k : Nat} {m : List Bool} (h : m = m)
    (fm : (p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool))
    (p : CanonPart n k (fun i => !(listGetBool m i.val))) :
    transportGapVal h fm p = fm p := rfl

private def updateGapMask {n k : Nat} (m : List Bool)
    (fm : (p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool))
    (fg : (g : GapDesc n k) → Option (Fin g.part.b × Bool)) :
    (g : GapDesc n k) → Option (Fin g.part.b × Bool) :=
  fun g =>
    match h : (g.mask == m) with
    | true => transportGapVal (eq_of_beq h) fm g.part
    | false => fg g

private theorem updateGapMask_self {n k : Nat} (m : List Bool)
    (fm : (p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool))
    (fg : (g : GapDesc n k) → Option (Fin g.part.b × Bool))
    (hlen : m.length = n) (hb : ∃ i : Fin n, listGetBool m i.val = true)
    (hj : ∃ j : Fin n, listGetBool m j.val = false)
    (p : CanonPart n k (fun i => !(listGetBool m i.val))) :
    updateGapMask m fm fg ⟨m, hlen, hb, hj, p⟩ = fm p := by
  unfold updateGapMask
  have h1 : (m == m) = true := beq_self_eq_true m
  split
  · next h => exact transportGapVal_self (eq_of_beq h) fm p
  · next h =>
    change (m == m) = false at h
    rw [h1] at h
    exact Bool.noConfusion h

private theorem updateGapMask_ne {n k : Nat} (m : List Bool)
    (fm : (p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool))
    (fg : (g : GapDesc n k) → Option (Fin g.part.b × Bool))
    {g : GapDesc n k} (hne : g.mask ≠ m) :
    updateGapMask m fm fg g = fg g := by
  unfold updateGapMask
  split
  · next h => exact absurd (eq_of_beq h) hne
  · rfl

private theorem updateGapMask_inj_head {n k : Nat} (m : List Bool) (hm : m ∈ allProperMaskLists n)
    {fm1 fm2 : (p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool)}
    {fg1 fg2 : (g : GapDesc n k) → Option (Fin g.part.b × Bool)}
    (heq : updateGapMask m fm1 fg1 = updateGapMask m fm2 fg2) :
    fm1 = fm2 := by
  have hsp := allProperMaskLists_spec hm
  funext p
  have hg := congrFun heq ⟨m, hsp.1, hsp.2.1, hsp.2.2, p⟩
  rw [updateGapMask_self, updateGapMask_self] at hg
  exact hg

private theorem updateGapMask_inj_tail {n k : Nat} (m : List Bool)
    {fm1 fm2 : (p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool)}
    {fg1 fg2 : (g : GapDesc n k) → Option (Fin g.part.b × Bool)}
    (h1 : ∀ g : GapDesc n k, g.mask = m → fg1 g = none)
    (h2 : ∀ g : GapDesc n k, g.mask = m → fg2 g = none)
    (heq : updateGapMask m fm1 fg1 = updateGapMask m fm2 fg2) :
    fg1 = fg2 := by
  funext g
  by_cases hgm : g.mask = m
  · exact (h1 g hgm).trans (h2 g hgm).symm
  · have hg := congrFun heq g
    rw [updateGapMask_ne m fm1 fg1 hgm, updateGapMask_ne m fm2 fg2 hgm] at hg
    exact hg

private def enumSubsetGapFuncs (n k : Nat) :
    (S : List (List Bool)) → (∀ m ∈ S, m ∈ allProperMaskLists n) →
    List ((g : GapDesc n k) → Option (Fin g.part.b × Bool))
  | [], _ => [fun _ => none]
  | m :: ms, hS =>
    let hm : m ∈ allProperMaskLists n := hS m List.mem_cons_self
    let hms : ∀ u ∈ ms, u ∈ allProperMaskLists n := fun u hu => hS u (List.mem_cons_of_mem _ hu)
    (activeMaskGapFuncs n k m hm).flatMap fun fm =>
      (enumSubsetGapFuncs n k ms hms).map fun frest =>
        updateGapMask m fm frest

private theorem enumSubsetGapFuncs_length (n k : Nat) (S : List (List Bool))
    (hS : ∀ m ∈ S, m ∈ allProperMaskLists n) :
    (enumSubsetGapFuncs n k S hS).length = listProd (S.map (gapMaskActiveCard n k)) := by
  induction S with
  | nil => rfl
  | cons m ms ih =>
    rw [enumSubsetGapFuncs, List.map_cons, listProd, ← ih (fun u hu => hS u (List.mem_cons_of_mem _ hu)),
        ← activeMaskGapFuncs_length n k m (hS m List.mem_cons_self)]
    clear ih
    induction activeMaskGapFuncs n k m (hS m List.mem_cons_self) with
    | nil => simp [List.flatMap_nil]
    | cons a as iha =>
      rw [List.flatMap_cons, List.length_append, List.length_map, iha, List.length_cons,
          Nat.succ_mul, Nat.add_comm]

private theorem enumSubsetGapFuncs_out_none (n k : Nat) (S : List (List Bool))
    (hS : ∀ m ∈ S, m ∈ allProperMaskLists n)
    {fg : (g : GapDesc n k) → Option (Fin g.part.b × Bool)}
    (hfg : fg ∈ enumSubsetGapFuncs n k S hS) :
    ∀ g : GapDesc n k, g.mask ∉ S → fg g = none := by
  induction S generalizing fg with
  | nil =>
    intro g _
    cases List.mem_singleton.mp hfg
    rfl
  | cons m ms ih =>
    intro g hg_not
    rw [enumSubsetGapFuncs, List.mem_flatMap] at hfg
    rcases hfg with ⟨fm, _, hfg'⟩
    rcases List.mem_map.mp hfg' with ⟨frest, hfrest, rfl⟩
    have hgm : g.mask ≠ m := fun heq => hg_not (heq ▸ List.mem_cons_self)
    have hgms : g.mask ∉ ms := fun h => hg_not (List.mem_cons_of_mem _ h)
    rw [updateGapMask_ne m fm frest hgm]
    exact ih _ hfrest g hgms

private theorem enumSubsetGapFuncs_in_active (n k : Nat) (S : List (List Bool))
    (hS : ∀ m ∈ S, m ∈ allProperMaskLists n) (hS_nd : S.Nodup)
    {fg : (g : GapDesc n k) → Option (Fin g.part.b × Bool)}
    (hfg : fg ∈ enumSubsetGapFuncs n k S hS) :
    ∀ m ∈ S, ∃ g : GapDesc n k, g.mask = m ∧ fg g ≠ none := by
  induction S generalizing fg with
  | nil => intro _ hm; cases hm
  | cons m0 ms ih =>
    have hm0_not : m0 ∉ ms := (List.nodup_cons.mp hS_nd).1
    have hms_nd : ms.Nodup := (List.nodup_cons.mp hS_nd).2
    rw [enumSubsetGapFuncs, List.mem_flatMap] at hfg
    rcases hfg with ⟨fm, hfm, hfg'⟩
    rcases List.mem_map.mp hfg' with ⟨frest, hfrest, rfl⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · obtain ⟨p, hp⟩ := (mem_activeMaskGapFuncs_iff n k m (hS m List.mem_cons_self) fm).mp hfm
      have hsp := allProperMaskLists_spec (hS m List.mem_cons_self)
      refine ⟨⟨m, hsp.1, hsp.2.1, hsp.2.2, p⟩, rfl, ?_⟩
      rw [updateGapMask_self]
      exact hp
    · obtain ⟨g, hgm, hg_ne⟩ := ih _ hms_nd hfrest m hm'
      have hne0 : g.mask ≠ m0 := fun heq => hm0_not (heq ▸ (hgm ▸ hm'))
      refine ⟨g, hgm, ?_⟩
      rw [updateGapMask_ne m0 fm frest hne0]
      exact hg_ne

private theorem enumSubsetGapFuncs_nodup (n k : Nat) (S : List (List Bool))
    (hS : ∀ m ∈ S, m ∈ allProperMaskLists n) (hS_nd : S.Nodup) :
    (enumSubsetGapFuncs n k S hS).Nodup := by
  induction S with
  | nil => exact nodup_singleton_local _
  | cons m ms ih =>
    have hm_not : m ∉ ms := (List.nodup_cons.mp hS_nd).1
    have hms_nd : ms.Nodup := (List.nodup_cons.mp hS_nd).2
    have hih := ih (fun u hu => hS u (List.mem_cons_of_mem _ hu)) hms_nd
    rw [enumSubsetGapFuncs]
    refine nodup_flatMap_disjoint_local _ _ (activeMaskGapFuncs_nodup n k m (hS m List.mem_cons_self)) ?_ ?_
    · intro fm _
      refine nodup_map_inj_local _ _ hih ?_
      intro f1 hf1 f2 hf2 heq
      exact updateGapMask_inj_tail m
        (fun g hgm => enumSubsetGapFuncs_out_none n k ms _ hf1 g (hgm ▸ hm_not))
        (fun g hgm => enumSubsetGapFuncs_out_none n k ms _ hf2 g (hgm ▸ hm_not))
        heq
    · intro fm1 fm2 _ _ hne f hm1 hm2
      rcases List.mem_map.mp hm1 with ⟨f1, _, rfl⟩
      rcases List.mem_map.mp hm2 with ⟨f2, _, heq⟩
      exact hne (updateGapMask_inj_head m (hS m List.mem_cons_self) heq.symm)

private theorem mem_enumSubsetGapFuncs_of_spec (n k : Nat) (S : List (List Bool))
    (hS : ∀ m ∈ S, m ∈ allProperMaskLists n) (hS_nd : S.Nodup)
    (fg : (g : GapDesc n k) → Option (Fin g.part.b × Bool))
    (hact : ∀ m ∈ S, ∃ g : GapDesc n k, g.mask = m ∧ fg g ≠ none)
    (hinact : ∀ g : GapDesc n k, g.mask ∉ S → fg g = none) :
    fg ∈ enumSubsetGapFuncs n k S hS := by
  induction S generalizing fg with
  | nil =>
    have hfeq : fg = fun _ => none := funext fun g => hinact g (fun h => by cases h)
    exact hfeq ▸ List.mem_singleton.mpr rfl
  | cons m ms ih =>
    have hm_not : m ∉ ms := (List.nodup_cons.mp hS_nd).1
    have hms_nd : ms.Nodup := (List.nodup_cons.mp hS_nd).2
    have hm_prop : m ∈ allProperMaskLists n := hS m List.mem_cons_self
    have hsp := allProperMaskLists_spec hm_prop
    let fm : (p : CanonPart n k (fun i => !(listGetBool m i.val))) → Option (Fin p.b × Bool) :=
      fun p => fg ⟨m, hsp.1, hsp.2.1, hsp.2.2, p⟩
    have hfm_mem : fm ∈ activeMaskGapFuncs n k m hm_prop := by
      apply (mem_activeMaskGapFuncs_iff n k m hm_prop fm).mpr
      obtain ⟨g, hgm, hgne⟩ := hact m List.mem_cons_self
      cases g with
      | mk gm glen ghb ghj gp =>
        dsimp only at hgm
        subst hgm
        exact ⟨gp, hgne⟩
    let frest : (g : GapDesc n k) → Option (Fin g.part.b × Bool) :=
      updateGapMask m (fun _ => none) fg
    have hfrest_act : ∀ u ∈ ms, ∃ g : GapDesc n k, g.mask = u ∧ frest g ≠ none := by
      intro u hu
      obtain ⟨g, hgu, hgne⟩ := hact u (List.mem_cons_of_mem _ hu)
      have hne : g.mask ≠ m := fun heq => hm_not (heq ▸ (hgu ▸ hu))
      refine ⟨g, hgu, ?_⟩
      change updateGapMask m (fun _ => none) fg g ≠ none
      rw [updateGapMask_ne m _ fg hne]
      exact hgne
    have hfrest_inact : ∀ g : GapDesc n k, g.mask ∉ ms → frest g = none := by
      intro g hg_not
      by_cases hgm : g.mask = m
      · cases g with
        | mk gm glen ghb ghj gp =>
          dsimp only at hgm
          subst hgm
          exact updateGapMask_self gm (fun _ => none) fg glen ghb ghj gp
      · change updateGapMask m (fun _ => none) fg g = none
        rw [updateGapMask_ne m _ fg hgm]
        exact hinact g (fun h => by
          rcases List.mem_cons.mp h with heq | h'
          · exact hgm heq
          · exact hg_not h')
    have hfrest_mem : frest ∈ enumSubsetGapFuncs n k ms (fun u hu => hS u (List.mem_cons_of_mem _ hu)) :=
      ih _ hms_nd frest hfrest_act hfrest_inact
    have hrec : updateGapMask m fm frest = fg := by
      funext g
      by_cases hgm : g.mask = m
      · cases g with
        | mk gm glen ghb ghj gp =>
          dsimp only at hgm
          subst hgm
          exact updateGapMask_self gm fm frest glen ghb ghj gp
      · rw [updateGapMask_ne m fm frest hgm]
        change (updateGapMask m (fun _ => none) fg g) = fg g
        rw [updateGapMask_ne m _ fg hgm]
    rw [enumSubsetGapFuncs, List.mem_flatMap]
    exact ⟨fm, hfm_mem, List.mem_map.mpr ⟨frest, hfrest_mem, hrec⟩⟩

private theorem listFlatten_length {α : Type} (ls : List (List α)) :
    ls.flatten.length = listSum (ls.map List.length) := by
  induction ls with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatten_cons, List.length_append, ih, List.map_cons, listSum]

private theorem nodup_pmap_flatten_disjoint {α β : Type} {P : α → Prop} (l : List α)
    (f : ∀ a, P a → List β) (hP : ∀ a ∈ l, P a) (hl : l.Nodup)
    (hf : ∀ a (ha : P a), a ∈ l → (f a ha).Nodup)
    (hdisj : ∀ a1 ha1 a2 ha2, a1 ∈ l → a2 ∈ l → a1 ≠ a2 → ∀ x, x ∈ f a1 ha1 → x ∈ f a2 ha2 → False) :
    (l.pmap f hP).flatten.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ha_not : a ∉ as := (List.nodup_cons.mp hl).1
    have has_nd : as.Nodup := (List.nodup_cons.mp hl).2
    rw [List.pmap, List.flatten_cons]
    apply List.nodup_append.mpr
    refine ⟨hf a _ List.mem_cons_self,
      ih (fun x hx => hP x (List.mem_cons_of_mem _ hx)) has_nd
        (fun x hxmem hx => hf x hxmem (List.mem_cons_of_mem _ hx))
        (fun x1 hx1 x2 hx2 h1 h2 => hdisj x1 hx1 x2 hx2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)),
      ?_⟩
    intro b1 hb1 b2 hb2 heq
    subst heq
    rw [List.mem_flatten] at hb2
    rcases hb2 with ⟨sub, hsub, hb2'⟩
    rw [List.mem_pmap] at hsub
    rcases hsub with ⟨a', ha', rfl⟩
    have hne : a ≠ a' := fun h => ha_not (h ▸ ha')
    exact hdisj a _ a' _ List.mem_cons_self (List.mem_cons_of_mem _ ha') hne b1 hb1 hb2'

private def allGapSpecFuncs (n k : Nat) :
    List ((g : GapDesc n k) → Option (Fin g.part.b × Bool)) :=
  ((allIndepSubsets (allProperMaskLists n)).pmap
    (fun S hS => enumSubsetGapFuncs n k S
      (allIndepSubsets_prop (allProperMaskLists n) (allProperMaskLists_nodup n) S hS).2.1)
    (fun _ h => h)).flatten

private theorem allGapSpecFuncs_length (n k : Nat) :
    (allGapSpecFuncs n k).length = Z_Cover n k := by
  unfold allGapSpecFuncs
  rw [listFlatten_length]
  have hmap : ((allIndepSubsets (allProperMaskLists n)).pmap
      (fun S hS => enumSubsetGapFuncs n k S
        (allIndepSubsets_prop (allProperMaskLists n) (allProperMaskLists_nodup n) S hS).2.1)
      (fun _ h => h)).map List.length =
      (allIndepSubsets (allProperMaskLists n)).map fun S => listProd (S.map (gapMaskActiveCard n k)) :=
    map_pmap_eq_map _ _ List.length (fun S => listProd (S.map (gapMaskActiveCard n k))) _
      (fun S hS => enumSubsetGapFuncs_length n k S _)
  rw [hmap, ← indepSum_eq_sum_allIndepSubsets]
  exact indepSum_congr (gapMaskActiveCard n k) (maskWeight k) (allProperMaskLists n)
    (fun m hm => gapMaskActiveCard_eq_maskWeight n k m hm)

private theorem allGapSpecFuncs_nodup (n k : Nat) :
    (allGapSpecFuncs n k).Nodup := by
  unfold allGapSpecFuncs
  have hind_nd : (allIndepSubsets (allProperMaskLists n)).Nodup :=
    (allIndepSubsets_nodup_and_sep (allProperMaskLists n) (allProperMaskLists_nodup n)).1
  refine nodup_pmap_flatten_disjoint (allIndepSubsets (allProperMaskLists n)) _ _ hind_nd ?_ ?_
  · intro S hS _
    exact enumSubsetGapFuncs_nodup n k S _
      (allIndepSubsets_prop (allProperMaskLists n) (allProperMaskLists_nodup n) S hS).1
  · intro S1 h1 S2 h2 _ _ hne fg hm1 hm2
    obtain ⟨m, _, hdiff⟩ := (allIndepSubsets_nodup_and_sep (allProperMaskLists n) (allProperMaskLists_nodup n)).2
      S1 h1 S2 h2 hne
    rcases hdiff with ⟨hm_1, hm_not2⟩ | ⟨hm_2, hm_not1⟩
    · have hnd1 := (allIndepSubsets_prop (allProperMaskLists n) (allProperMaskLists_nodup n) S1 h1).1
      obtain ⟨g, hgm, hg_ne⟩ := enumSubsetGapFuncs_in_active n k S1 _ hnd1 hm1 m hm_1
      have hg_none := enumSubsetGapFuncs_out_none n k S2 _ hm2 g (hgm ▸ hm_not2)
      exact hg_ne hg_none
    · have hnd2 := (allIndepSubsets_prop (allProperMaskLists n) (allProperMaskLists_nodup n) S2 h2).1
      obtain ⟨g, hgm, hg_ne⟩ := enumSubsetGapFuncs_in_active n k S2 _ hnd2 hm2 m hm_2
      have hg_none := enumSubsetGapFuncs_out_none n k S1 _ hm1 g (hgm ▸ hm_not1)
      exact hg_ne hg_none

private def maskIsActiveBool (n k : Nat)
    (fg : (g : GapDesc n k) → Option (Fin g.part.b × Bool)) (m : List Bool) : Bool :=
  (properSubsetsWithProofs n).any fun s =>
    (s.1 == m) &&
      (enumCanonParts n k (fun i => !(listGetBool s.1 i.val))
        (let ⟨j, hj⟩ := s.2.2.2; ⟨j, by rw [hj]; rfl⟩)).any fun p =>
        !(fg ⟨s.1, s.2.1, s.2.2.1, s.2.2.2, p⟩).isNone

private theorem maskIsActiveBool_true_iff (n k : Nat)
    (fg : (g : GapDesc n k) → Option (Fin g.part.b × Bool)) (m : List Bool) :
    maskIsActiveBool n k fg m = true ↔
      m ∈ allProperMaskLists n ∧ ∃ g : GapDesc n k, g.mask = m ∧ fg g ≠ none := by
  unfold maskIsActiveBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨s, hsp⟩, hs_mem, hcond⟩
    have hand := Bool.and_eq_true _ _ |>.mp hcond
    have hsm : s = m := eq_of_beq hand.1
    subst hsm
    have hm : s ∈ allProperMaskLists n := by
      unfold properSubsetsWithProofs at hs_mem
      rw [List.mem_pmap] at hs_mem
      rcases hs_mem with ⟨l, hl, heq⟩
      have hls : l = s := congrArg Subtype.val heq
      exact hls ▸ hl
    rcases List.any_eq_true.mp hand.2 with ⟨p, _, hp⟩
    refine ⟨hm, ⟨s, hsp.1, hsp.2.1, hsp.2.2, p⟩, rfl, ?_⟩
    intro hnone
    rw [hnone] at hp; cases hp
  · rintro ⟨hm, g, hgm, hgne⟩
    cases g with
    | mk gm glen ghb ghj gp =>
      dsimp only at hgm
      subst hgm
      have hs_mem : ⟨gm, glen, ghb, ghj⟩ ∈ properSubsetsWithProofs n := by
        unfold properSubsetsWithProofs
        exact List.mem_pmap.mpr ⟨gm, hm, rfl⟩
      refine ⟨⟨gm, glen, ghb, ghj⟩, hs_mem, ?_⟩
      apply Bool.and_eq_true _ _ |>.mpr
      refine ⟨beq_self_eq_true gm, List.any_eq_true.mpr ?_⟩
      refine ⟨gp, mem_enumCanonParts _ _ gp, ?_⟩
      cases hfg : fg ⟨gm, glen, ghb, ghj, gp⟩ with
      | none => exact absurd hfg hgne
      | some _ => rfl

private theorem mem_allGapSpecFuncs_iff (n k : Nat)
    (fg : (g : GapDesc n k) → Option (Fin g.part.b × Bool)) :
    fg ∈ allGapSpecFuncs n k ↔
      ∀ g h : GapDesc n k, coversMask g.mask h.mask = true → fg g = none ∨ fg h = none := by
  constructor
  · intro hfg g h hcov
    unfold allGapSpecFuncs at hfg
    rw [List.mem_flatten] at hfg
    rcases hfg with ⟨sub, hsub, hfg'⟩
    rw [List.mem_pmap] at hsub
    rcases hsub with ⟨S, hS, rfl⟩
    have hS_prop := allIndepSubsets_prop (allProperMaskLists n) (allProperMaskLists_nodup n) S hS
    cases hmg : S.any (fun l => l == g.mask) with
    | false =>
      have hg : g.mask ∉ S := fun hm => by
        have ht : S.any (fun l => l == g.mask) = true := List.any_eq_true.mpr ⟨g.mask, hm, beq_self_eq_true g.mask⟩
        rw [ht] at hmg; cases hmg
      left; exact enumSubsetGapFuncs_out_none n k S _ hfg' g hg
    | true =>
      have hg : g.mask ∈ S := by
        rcases List.any_eq_true.mp hmg with ⟨l, hl, hlm⟩
        exact (eq_of_beq hlm) ▸ hl
      cases hmh : S.any (fun l => l == h.mask) with
      | false =>
        have hh : h.mask ∉ S := fun hm => by
          have ht : S.any (fun l => l == h.mask) = true := List.any_eq_true.mpr ⟨h.mask, hm, beq_self_eq_true h.mask⟩
          rw [ht] at hmh; cases hmh
        right; exact enumSubsetGapFuncs_out_none n k S _ hfg' h hh
      | true =>
        have hh : h.mask ∈ S := by
          rcases List.any_eq_true.mp hmh with ⟨l, hl, hlm⟩
          exact (eq_of_beq hlm) ▸ hl
        cases hghb : (g.mask == h.mask) with
        | true =>
          have hgh : g.mask = h.mask := eq_of_beq hghb
          have hsp := allProperMaskLists_spec (hS_prop.2.1 g.mask hg)
          obtain ⟨j, hj⟩ := hsp.2.2
          have hj_false : listGetBool g.mask j.val = false := hj
          have hcov_false : coversMask g.mask h.mask = false := by
            rw [← hgh]
            cases hc : coversMask g.mask g.mask with
            | false => rfl
            | true =>
              have hfin := (coversMask_true_iff_Fin hsp.1 hsp.1).mp hc j
              have hf1 : listGetBool g.mask j.val = true ∨ listGetBool g.mask j.val = true := hfin
              rw [hj_false] at hf1
              rcases hf1 with hf | hf <;> exact Bool.noConfusion hf
          rw [hcov_false] at hcov; cases hcov
        | false =>
          have hgh : g.mask ≠ h.mask := fun heq => by rw [heq, beq_self_eq_true h.mask] at hghb; cases hghb
          have hf := hS_prop.2.2 g.mask hg h.mask hh hgh
          rw [hf] at hcov; cases hcov
  · intro hind
    let P := maskIsActiveBool n k fg
    let S := (allProperMaskLists n).filter P
    have hS_mem : S ∈ allIndepSubsets (allProperMaskLists n) := by
      apply filter_mem_allIndepSubsets (allProperMaskLists n) (allProperMaskLists_nodup n) P
      intro a ha b hb hpa hpb _
      obtain ⟨_, ga, rfl, hga⟩ := (maskIsActiveBool_true_iff n k fg a).mp hpa
      obtain ⟨_, gb, rfl, hgb⟩ := (maskIsActiveBool_true_iff n k fg b).mp hpb
      cases hc : coversMask ga.mask gb.mask with
      | false => rfl
      | true =>
        rcases hind ga gb hc with h1 | h2
        · exact absurd h1 hga
        · exact absurd h2 hgb
    have hS_prop := allIndepSubsets_prop (allProperMaskLists n) (allProperMaskLists_nodup n) S hS_mem
    have hfg_mem : fg ∈ enumSubsetGapFuncs n k S hS_prop.2.1 := by
      apply mem_enumSubsetGapFuncs_of_spec n k S hS_prop.2.1 hS_prop.1 fg
      · intro m hm
        exact ((maskIsActiveBool_true_iff n k fg m).mp (List.mem_filter.mp hm).2).2
      · intro g hg_not
        cases hgn : fg g with
        | none => rfl
        | some v =>
          exfalso
          apply hg_not
          apply List.mem_filter.mpr
          refine ⟨gapDesc_mask_mem_allProper g, ?_⟩
          exact (maskIsActiveBool_true_iff n k fg g.mask).mpr
            ⟨gapDesc_mask_mem_allProper g, g, rfl, fun he => by rw [he] at hgn; cases hgn⟩
    unfold allGapSpecFuncs
    rw [List.mem_flatten]
    refine ⟨enumSubsetGapFuncs n k S hS_prop.2.1, List.mem_pmap.mpr ⟨S, hS_mem, rfl⟩, hfg_mem⟩

/-- Canonical duplicate-free list of all `Spec`-admissible profiles `p : Profile n k`. -/
def allSpecProfiles (n k : Nat) (hn : 0 < n) : List (Profile n k) :=
  (evenEnum (k := k) hn).flatMap fun fe =>
    (allGapSpecFuncs n k).map fun fg =>
      { even := fe, gap := fg }

theorem allSpecProfiles_nodup (n k : Nat) (hn : 0 < n) :
    (allSpecProfiles n k hn).Nodup := by
  unfold allSpecProfiles
  refine nodup_flatMap_disjoint_local _ _ (evenEnum_nodup n k hn) ?_ ?_
  · intro fe _
    refine nodup_map_inj_local _ _ (allGapSpecFuncs_nodup n k) ?_
    intro fg1 _ fg2 _ heq
    exact congrArg Profile.gap heq
  · intro fe1 fe2 _ _ hne p hm1 hm2
    rcases List.mem_map.mp hm1 with ⟨fg1, _, rfl⟩
    rcases List.mem_map.mp hm2 with ⟨fg2, _, heq⟩
    exact hne (congrArg Profile.even heq.symm)

theorem mem_allSpecProfiles_iff (n k : Nat) (hn : 0 < n) (p : Profile n k) :
    p ∈ allSpecProfiles n k hn ↔ Spec p := by
  rw [Spec_iff_indep_active_masks]
  unfold allSpecProfiles
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨fe, _, hm⟩
    rcases List.mem_map.mp hm with ⟨fg, hfg, rfl⟩
    exact (mem_allGapSpecFuncs_iff n k fg).mp hfg
  · intro hind
    refine ⟨p.even, mem_evenEnum n k hn p.even, List.mem_map.mpr ?_⟩
    exact ⟨p.gap, (mem_allGapSpecFuncs_iff n k p.gap).mpr hind, by cases p; rfl⟩

theorem allSpecProfiles_length (n k : Nat) (hn : 0 < n) :
    (allSpecProfiles n k hn).length = evenCount k n * Z_Cover n k := by
  unfold allSpecProfiles
  have aux : ∀ l : List ((σ : EvenDesc n k) → Fin σ.b × Bool),
      (l.flatMap fun fe => (allGapSpecFuncs n k).map fun fg => ({ even := fe, gap := fg } : Profile n k)).length =
      l.length * (allGapSpecFuncs n k).length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
          Nat.succ_mul, Nat.add_comm]
  rw [aux, evenEnum_length n k hn, allGapSpecFuncs_length n k]

/-- Exhaustive duplicate-free enumeration of the exact subtype `{p : Profile n k // Spec p}`. -/
def allSpecProfilesSubtype (n k : Nat) (hn : 0 < n) : List {p : Profile n k // Spec p} :=
  (allSpecProfiles n k hn).pmap
    (fun p hp => ⟨p, (mem_allSpecProfiles_iff n k hn p).mp hp⟩)
    (fun _ h => h)

theorem allSpecProfilesSubtype_nodup (n k : Nat) (hn : 0 < n) :
    (allSpecProfilesSubtype n k hn).Nodup := by
  unfold allSpecProfilesSubtype
  exact nodup_pmap_inj (allSpecProfiles n k hn) _ _ (allSpecProfiles_nodup n k hn)
    (fun _ _ _ _ h => congrArg Subtype.val h)

theorem mem_allSpecProfilesSubtype (n k : Nat) (hn : 0 < n) (p : {p : Profile n k // Spec p}) :
    p ∈ allSpecProfilesSubtype n k hn := by
  rcases p with ⟨pv, hspec⟩
  unfold allSpecProfilesSubtype
  rw [List.mem_pmap]
  exact ⟨pv, (mem_allSpecProfiles_iff n k hn pv).mpr hspec, rfl⟩

/-- Genuine kernel-level subtype cardinality theorem: `|{p : Profile n k // Spec p}| = F(k,n) * Z_{Cover_n}(w)`. -/
theorem card_Spec_subtype_eq_F_mul_Z (n k : Nat) (hn : 0 < n) :
    (allSpecProfilesSubtype n k hn).length = evenCount k n * Z_Cover n k := by
  unfold allSpecProfilesSubtype
  rw [List.length_pmap, allSpecProfiles_length n k hn]

end OddCarrier


