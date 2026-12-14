/-
Series #15 (odd-carrier-all-strata-assembly) — Stage 2.4:
Canonical uniqueness (`inPart_unique_raw`, `InEven_unique`, `InGap_unique`),
all-strata normal-form assembly `T = T_even ∨ ⋁_g A_g`, sufficiency
`Spec p → RealizesR (assembleTerm hn p) p`, DF-2 profile roundtrip & bijection,
and explicit per-branch quadratic (`O(n^2)` per descriptor) formula-size bound.
-/
import OddCarrier.Guards

set_option autoImplicit false

namespace OddCarrier

open M

/-! ### Canonical Uniqueness of `InPart`, `InEven`, and `InGap` -/

private theorem list_nat_ext_lt {m : Nat} {l1 l2 : List Nat} (h1 : l1.length = m) (h2 : l2.length = m)
    (heq : ∀ c : Nat, c < m → listGetNat l1 c = listGetNat l2 c) : l1 = l2 := by
  induction m generalizing l1 l2 with
  | zero =>
    cases l1 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons _ _ => exact Nat.noConfusion h2
    | cons _ _ => exact Nat.noConfusion h1
  | succ m ih =>
    cases l1 with
    | nil => exact Nat.noConfusion h1
    | cons a as =>
      cases l2 with
      | nil => exact Nat.noConfusion h2
      | cons b bs =>
        have ha : a = b := heq 0 (Nat.zero_lt_succ m)
        have htl : as = bs := ih (Nat.succ.inj h1) (Nat.succ.inj h2)
          (fun c hc => heq (c + 1) (Nat.succ_lt_succ hc))
        subst ha; subst htl; rfl

private theorem list_nat_ext_fin {n : Nat} {l1 l2 : List Nat} (h1 : l1.length = n) (h2 : l2.length = n)
    (heq : ∀ i : Fin n, listGetNat l1 i.val = listGetNat l2 i.val) : l1 = l2 :=
  list_nat_ext_lt h1 h2 (fun c hc => heq ⟨c, hc⟩)

theorem inPart_unique_raw {n k : Nat} {inJ : Fin n → Bool}
    {p1 p2 : CanonPart n k inJ} {x : Fin n → M k}
    (h1 : InPart p1 x) (h2 : InPart p2 x) : p1.raw = p2.raw := by
  have same_blk : ∀ i j : Fin n, inJ i = true → inJ j = true →
      (p1.blk i = p1.blk j ↔ p2.blk i = p2.blk j) := by
    intro i j hi hj
    have hxi_anf : isAnf (x i) = true := (h1.2.1 i).mp hi
    have hxj_anf : isAnf (x j) = true := (h1.2.1 j).mp hj
    cases hxi : x i with
    | bot | top | e => simp [hxi, isAnf] at hxi_anf
    | atom oi si =>
      cases hxj : x j with
      | bot | top | e => simp [hxj, isAnf] at hxj_anf
      | atom oj sj =>
        have r1 := (h1.2.2 i j hi hj oi oj si sj hxi hxj).1
        have r2 := (h2.2.2 i j hi hj oi oj si sj hxi hxj).1
        exact r1.trans r2.symm
  have same_sgn : ∀ i j : Fin n, inJ i = true → inJ j = true → p1.blk i = p1.blk j →
      xor (p1.sgn i) (p1.sgn j) = xor (p2.sgn i) (p2.sgn j) := by
    intro i j hi hj hblk1
    have hblk2 : p2.blk i = p2.blk j := (same_blk i j hi hj).mp hblk1
    have hxi_anf : isAnf (x i) = true := (h1.2.1 i).mp hi
    have hxj_anf : isAnf (x j) = true := (h1.2.1 j).mp hj
    cases hxi : x i with
    | bot | top | e => simp [hxi, isAnf] at hxi_anf
    | atom oi si =>
      cases hxj : x j with
      | bot | top | e => simp [hxj, isAnf] at hxj_anf
      | atom oj sj =>
        have r1 := (h1.2.2 i j hi hj oi oj si sj hxi hxj).2 hblk1
        have r2 := (h2.2.2 i j hi hj oi oj si sj hxi hxj).2 hblk2
        exact r1.trans r2.symm
  have rep_eq_up_to : ∀ m : Nat, ∀ c : Nat, c < m →
      (hc1 : c < p1.b) → (hc2 : c < p2.b) →
        listGetNat p1.raw.repCoord c = listGetNat p2.raw.repCoord c := by
    intro m
    induction m with
    | zero => intro c hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ m ih =>
      intro c hlt hc1 hc2
      by_cases hcm : c < m
      · exact ih c hcm hc1 hc2
      · let r1 := p1.repCoord ⟨c, hc1⟩
        let r2 := p2.repCoord ⟨c, hc2⟩
        have step_lt : ∀ {q1 q2 : CanonPart n k inJ},
            (∀ i j, inJ i = true → inJ j = true → (q1.blk i = q1.blk j ↔ q2.blk i = q2.blk j)) →
            (∀ c' < c, listGetNat q1.raw.repCoord c' = listGetNat q2.raw.repCoord c') →
            (hq1 : c < q1.b) → (hq2 : c < q2.b) →
            (q1.repCoord ⟨c, hq1⟩).val < (q2.repCoord ⟨c, hq2⟩).val → False := by
          intro q1 q2 hsb hprev hq1 hq2 hrlt
          let a := q1.repCoord ⟨c, hq1⟩
          let c2 := q2.blkFin a
          have ha_inJ : inJ a = true := q1.rep_inJ ⟨c, hq1⟩
          have hc2_min : (q2.repCoord c2).val ≤ a.val := q2.rep_min a ha_inJ
          have hr_lt : (q2.repCoord c2).val < (q2.repCoord ⟨c, hq2⟩).val :=
            Nat.lt_of_le_of_lt hc2_min hrlt
          have hc2_lt : c2.val < c := by
            rcases Nat.lt_trichotomy c2.val c with hlt' | heq' | hgt'
            · exact hlt'
            · have : c2 = ⟨c, hq2⟩ := Fin.ext heq'
              rw [this] at hr_lt
              exact absurd hr_lt (Nat.lt_irrefl _)
            · exact absurd (Nat.lt_trans (q2.rep_mono ⟨c, hq2⟩ c2 hgt') hr_lt) (Nat.lt_irrefl _)
          have hrc_eq : listGetNat q1.raw.repCoord c2.val = listGetNat q2.raw.repCoord c2.val :=
            hprev c2.val hc2_lt
          have hc2_lt1 : c2.val < q1.b := Nat.lt_trans hc2_lt hq1
          have hfin_eq : q1.repCoord ⟨c2.val, hc2_lt1⟩ = q2.repCoord c2 := Fin.ext hrc_eq
          have hq2_blk : q2.blk a = q2.blk (q2.repCoord c2) := by
            change c2.val = q2.blk (q2.repCoord c2)
            exact (q2.rep_blk c2).symm
          rw [← hfin_eq] at hq2_blk
          have hq1_blk : q1.blk a = q1.blk (q1.repCoord ⟨c2.val, hc2_lt1⟩) :=
            (hsb a (q1.repCoord ⟨c2.val, hc2_lt1⟩) ha_inJ (q1.rep_inJ _)).mpr hq2_blk
          rw [q1.rep_blk ⟨c, hq1⟩, q1.rep_blk ⟨c2.val, hc2_lt1⟩] at hq1_blk
          exact Nat.ne_of_lt hc2_lt hq1_blk.symm
        have hprev12 : ∀ c' < c, listGetNat p1.raw.repCoord c' = listGetNat p2.raw.repCoord c' := by
          intro c' hc'
          have hceqm : c = m := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.le_of_not_lt hcm)
          have hcm' : c' < m := hceqm ▸ hc'
          exact ih c' hcm' (Nat.lt_trans hc' hc1) (Nat.lt_trans hc' hc2)
        have hprev21 : ∀ c' < c, listGetNat p2.raw.repCoord c' = listGetNat p1.raw.repCoord c' :=
          fun c' hc' => (hprev12 c' hc').symm
        rcases Nat.lt_trichotomy r1.val r2.val with hrlt | hreq | hrgt
        · exact False.elim (step_lt same_blk hprev12 hc1 hc2 hrlt)
        · exact hreq
        · exact False.elim (step_lt (fun i j hi hj => (same_blk i j hi hj).symm) hprev21 hc2 hc1 hrgt)
  have hb_no_lt : ∀ {q1 q2 : CanonPart n k inJ},
      (∀ i j, inJ i = true → inJ j = true → (q1.blk i = q1.blk j ↔ q2.blk i = q2.blk j)) →
      (∀ c, c < q1.b → c < q2.b → listGetNat q1.raw.repCoord c = listGetNat q2.raw.repCoord c) →
      q1.b < q2.b → False := by
    intro q1 q2 hsb hrep hltb
    let r := q2.repCoord ⟨q1.b, hltb⟩
    have hr_inJ : inJ r = true := q2.rep_inJ ⟨q1.b, hltb⟩
    let c1 := q1.blkFin r
    have hc1_lt2 : c1.val < q2.b := Nat.lt_trans c1.isLt hltb
    have hrc_eq : q1.repCoord c1 = q2.repCoord ⟨c1.val, hc1_lt2⟩ :=
      Fin.ext (hrep c1.val c1.isLt hc1_lt2)
    have hq1_blk : q1.blk r = q1.blk (q1.repCoord c1) := by
      change c1.val = q1.blk (q1.repCoord c1)
      exact (q1.rep_blk c1).symm
    rw [hrc_eq] at hq1_blk
    have hq2_blk : q2.blk r = q2.blk (q2.repCoord ⟨c1.val, hc1_lt2⟩) :=
      (hsb r (q2.repCoord ⟨c1.val, hc1_lt2⟩) hr_inJ (q2.rep_inJ _)).mp hq1_blk
    rw [q2.rep_blk ⟨q1.b, hltb⟩, q2.rep_blk ⟨c1.val, hc1_lt2⟩] at hq2_blk
    exact Nat.lt_irrefl _ (hq2_blk.symm ▸ c1.isLt)
  have hb_eq : p1.b = p2.b := by
    rcases Nat.lt_trichotomy p1.b p2.b with hlt | heq | hgt
    · exact False.elim (hb_no_lt same_blk (fun c hc1 hc2 => rep_eq_up_to (c + 1) c (Nat.lt_succ_self c) hc1 hc2) hlt)
    · exact heq
    · exact False.elim (hb_no_lt (fun i j hi hj => (same_blk i j hi hj).symm)
        (fun c hc2 hc1 => (rep_eq_up_to (c + 1) c (Nat.lt_succ_self c) hc1 hc2).symm) hgt)
  have hrep_all : p1.raw.repCoord = p2.raw.repCoord := by
    apply list_nat_ext_lt p1.valid.2.2.1 (p2.valid.2.2.1.trans hb_eq.symm)
    intro c hc
    exact rep_eq_up_to (c + 1) c (Nat.lt_succ_self c) hc (hb_eq ▸ hc)
  have hblk_fin : ∀ i : Fin n, p1.blk i = p2.blk i := by
    intro i
    by_cases hi : inJ i = true
    · let c1 := p1.blkFin i
      have hc1_lt2 : c1.val < p2.b := hb_eq ▸ c1.isLt
      have hrc : p1.repCoord c1 = p2.repCoord ⟨c1.val, hc1_lt2⟩ :=
        Fin.ext (rep_eq_up_to (c1.val + 1) c1.val (Nat.lt_succ_self _) c1.isLt hc1_lt2)
      have hb1 : p1.blk i = p1.blk (p1.repCoord c1) := by
        change c1.val = p1.blk (p1.repCoord c1); exact (p1.rep_blk c1).symm
      rw [hrc] at hb1
      have hb2 : p2.blk i = p2.blk (p2.repCoord ⟨c1.val, hc1_lt2⟩) :=
        (same_blk i (p2.repCoord ⟨c1.val, hc1_lt2⟩) hi (p2.rep_inJ _)).mp hb1
      rw [p2.rep_blk ⟨c1.val, hc1_lt2⟩] at hb2
      exact hb2.symm
    · have hif : inJ i = false := Bool.eq_false_iff.mpr hi
      have hb1 := (p1.valid.2.2.2.2.2.1 i (Or.inl hif)).1
      have hb2 := (p2.valid.2.2.2.2.2.1 i (Or.inl hif)).1
      exact hb1.trans hb2.symm
  have hsgn_fin : ∀ i : Fin n, p1.sgn i = p2.sgn i := by
    intro i
    by_cases hi : inJ i = true
    · let c1 := p1.blkFin i
      have hc1_lt2 : c1.val < p2.b := hb_eq ▸ c1.isLt
      have hrc : p1.repCoord c1 = p2.repCoord ⟨c1.val, hc1_lt2⟩ :=
        Fin.ext (rep_eq_up_to (c1.val + 1) c1.val (Nat.lt_succ_self _) c1.isLt hc1_lt2)
      have hb1 : p1.blk i = p1.blk (p1.repCoord c1) := by
        change c1.val = p1.blk (p1.repCoord c1); exact (p1.rep_blk c1).symm
      have hsxor := same_sgn i (p1.repCoord c1) hi (p1.rep_inJ c1) hb1
      have hsr1 : p1.sgn (p1.repCoord c1) = false := p1.rep_sgn c1
      have hsr2 : p2.sgn (p1.repCoord c1) = false := by
        rw [hrc]; exact p2.rep_sgn ⟨c1.val, hc1_lt2⟩
      rw [hsr1, hsr2] at hsxor
      cases h1s : p1.sgn i <;> cases h2s : p2.sgn i <;> rw [h1s, h2s] at hsxor
      all_goals (first | rfl | exact False.elim (Bool.noConfusion hsxor))
    · have hif : inJ i = false := Bool.eq_false_iff.mpr hi
      have hs1 := (p1.valid.2.2.2.2.2.1 i (Or.inl hif)).2
      have hs2 := (p2.valid.2.2.2.2.2.1 i (Or.inl hif)).2
      exact hs1.trans hs2.symm
  have hblk_all : p1.raw.blk = p2.raw.blk :=
    list_nat_ext_fin p1.valid.1 p2.valid.1 hblk_fin
  have hsgn_all : p1.raw.sgn = p2.raw.sgn :=
    list_bool_ext_fin p1.valid.2.1 p2.valid.2.1 hsgn_fin
  rcases p1 with ⟨⟨b1, blk1, sgn1, rep1⟩, _, _⟩
  rcases p2 with ⟨⟨b2, blk2, sgn2, rep2⟩, _, _⟩
  simp only [CanonPart.b] at hb_eq
  simp only at hblk_all hsgn_all hrep_all
  subst hb_eq; subst hblk_all; subst hsgn_all; subst hrep_all
  rfl

theorem canonPart_eq_of_raw_eq {n k : Nat} {inJ : Fin n → Bool}
    {p1 p2 : CanonPart n k inJ} (h : p1.raw = p2.raw) : p1 = p2 := by
  cases p1; cases p2; simp only at h; subst h; rfl

theorem InEven_unique {n k : Nat} {σ1 σ2 : EvenDesc n k} {x : Fin n → M k}
    (h1 : InEven σ1 x) (h2 : InEven σ2 x) : σ1 = σ2 :=
  canonPart_eq_of_raw_eq (inPart_unique_raw h1 h2)

theorem InGap_unique {n k : Nat} {g1 g2 : GapDesc n k} {x : Fin n → M k}
    (h1 : InGap g1 x) (h2 : InGap g2 x) : g1 = g2 := by
  have hinB : ∀ i : Fin n, listGetBool g1.mask i.val = listGetBool g2.mask i.val := by
    intro i
    have hi1 := h1.2.1 i
    have hi2 := h2.2.1 i
    cases h1m : listGetBool g1.mask i.val <;> cases h2m : listGetBool g2.mask i.val
    · rfl
    · exfalso
      have ha : isAnf (x i) = true := hi1.mp (by simp [h1m])
      have hf : !(listGetBool g2.mask i.val) = true := hi2.mpr ha
      rw [h2m] at hf; exact Bool.noConfusion hf
    · exfalso
      have ha : isAnf (x i) = true := hi2.mp (by simp [h2m])
      have hf : !(listGetBool g1.mask i.val) = true := hi1.mpr ha
      rw [h1m] at hf; exact Bool.noConfusion hf
    · rfl
  have hmask : g1.mask = g2.mask := list_bool_ext_fin g1.mask_len g2.mask_len hinB
  cases g1 with
  | mk m1 hl1 hb1 hj1 pt1 =>
    cases g2 with
    | mk m2 hl2 hb2 hj2 pt2 =>
      simp only at hmask
      subst hmask
      have hpt : pt1 = pt2 := canonPart_eq_of_raw_eq (inPart_unique_raw h1 h2)
      subst hpt
      rfl

/-! ### Global Assembly Term `T = T_even ∨ ⋁_g A_g` and Realizability Theorem -/

def evenBranchList {n k : Nat} (hn : 0 < n) (p : Profile n k) : List (Term n) :=
  (allEvenDescs n k hn).map fun σ => branchEven σ (p.even σ)

def gapBranchList {n k : Nat} (p : Profile n k) : List (Term n) :=
  (allGapDescs n k).map fun g => branchGap g (p.gap g)

/-- Even-stratum normal-form block `T_even = ⋁_σ E_σ`. -/
def assembleEvenTerm {n k : Nat} (hn : 0 < n) (p : Profile n k) : Term n :=
  match evenBranchList hn p with
  | [] => .var ⟨0, hn⟩
  | t0 :: ts => Term.join1 t0 ts

/-- All-strata normal-form assembly `T = T_even ∨ ⋁_g A_g`. -/
def assembleTerm {n k : Nat} (hn : 0 < n) (p : Profile n k) : Term n :=
  Term.join1 (assembleEvenTerm hn p) (gapBranchList p)

private theorem exists_all_anf_even {n k : Nat} (hn : 0 < n) (hk : 0 < k) :
    ∃ σ, σ ∈ allEvenDescs n k hn := by
  let x0 : Fin n → M k := fun _ => .atom ⟨0, hk⟩ false
  have hxR : Term.isRVec x0 := fun _ => rfl
  have hanf : ∀ i, isAnf (x0 i) = true := fun _ => rfl
  obtain ⟨σ, hmem, _⟩ := exists_even_mem hn x0 hxR hanf
  exact ⟨σ, hmem⟩

private theorem evenBranchList_ne_nil {n k : Nat} (hn : 0 < n) (hk : 0 < k) (p : Profile n k) :
    evenBranchList hn p ≠ [] := by
  intro hnil
  obtain ⟨σ, hmem⟩ := exists_all_anf_even hn hk
  have hbmem : branchEven σ (p.even σ) ∈ evenBranchList hn p :=
    List.mem_map.mpr ⟨σ, hmem, rfl⟩
  rw [hnil] at hbmem
  cases hbmem

private theorem eval_assembleTerm_eq_join1 {n k : Nat} (hn : 0 < n) (p : Profile n k)
    {t0 : Term n} {ts : List (Term n)} (heq : evenBranchList hn p = t0 :: ts)
    (x : Fin n → M k) :
    (assembleTerm hn p).eval x = (Term.join1 t0 (ts ++ gapBranchList p)).eval x := by
  simp only [assembleTerm, assembleEvenTerm, heq, Term.join1, List.foldl_append]

private theorem list_exists_false_of_all_false {α : Type} :
    ∀ (l : List α) (f : α → Bool), l.all f = false → ∃ a ∈ l, f a = false
  | [], _, h => by simp at h
  | a :: as, f, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff] at h
    rcases h with ha | has
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rcases list_exists_false_of_all_false as f has with ⟨b, hb, hbf⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hbf⟩

private theorem trichotomy_RVec {n k : Nat} (x : Fin n → M k) (hxR : Term.isRVec x) :
    (∀ i, isAnf (x i) = true) ∨ Term.isAllE x ∨ ((∃ i, x i = .e) ∧ (∃ j, isAnf (x j) = true)) := by
  cases hall : (List.finRange n).all (fun i => isAnf (x i))
  · cases hany : (List.finRange n).any (fun i => isAnf (x i))
    · right; left
      intro i
      have hfalse : isAnf (x i) = false := by
        cases ha : isAnf (x i)
        · rfl
        · exfalso
          have htrue : (List.finRange n).any (fun j => isAnf (x j)) = true :=
            List.any_eq_true.mpr ⟨i, List.mem_finRange i, ha⟩
          rw [htrue] at hany
          exact Bool.noConfusion hany
      rcases (M.isR_iff (x i)).mp (hxR i) with hxe | hxa
      · exact hxe
      · rw [hxa] at hfalse; exact Bool.noConfusion hfalse
    · right; right
      have hall_false : ∃ i ∈ List.finRange n, isAnf (x i) = false :=
        list_exists_false_of_all_false (List.finRange n) (fun i => isAnf (x i)) hall
      rcases List.any_eq_true.mp hany with ⟨j, _, hj⟩
      rcases hall_false with ⟨i, _, hi⟩
      have hie : x i = .e := by
        rcases (M.isR_iff (x i)).mp (hxR i) with hxe | hxa
        · exact hxe
        · rw [hxa] at hi; exact Bool.noConfusion hi
      exact ⟨⟨i, hie⟩, ⟨j, hj⟩⟩
  · left
    intro i
    exact List.all_eq_true.mp hall i (List.mem_finRange i)

private theorem gap_overlap_or_cover {n k : Nat} (h g : GapDesc n k) :
    (∀ i, h.inB i = g.inB i) ∨
    Covers h.inB g.inB ∨
    ((∃ j1, h.inB j1 = false ∧ g.inB j1 = true) ∧ (∃ j2, h.inB j2 = false ∧ g.inB j2 = false)) ∨
    ((∀ j, h.inB j = false → g.inB j = false) ∧ (∃ i, h.inB i = true ∧ g.inB i = false)) := by
  cases hcov : (List.finRange n).all (fun i => h.inB i || g.inB i)
  · have hnotcov : ∃ j2, h.inB j2 = false ∧ g.inB j2 = false := by
      rcases list_exists_false_of_all_false (List.finRange n) (fun i => h.inB i || g.inB i) hcov with
        ⟨j2, _, hj2⟩
      cases hb1 : h.inB j2 <;> cases hb2 : g.inB j2 <;> rw [hb1, hb2] at hj2
      · exact ⟨j2, hb1, hb2⟩
      · exact Bool.noConfusion hj2
      · exact Bool.noConfusion hj2
      · exact Bool.noConfusion hj2
    cases hmix : (List.finRange n).any (fun j1 => !h.inB j1 && g.inB j1)
    · have hsub : ∀ j, h.inB j = false → g.inB j = false := by
        intro j hjh
        cases hbg : g.inB j
        · rfl
        · exfalso
          have ht : (List.finRange n).any (fun j1 => !h.inB j1 && g.inB j1) = true :=
            List.any_eq_true.mpr ⟨j, List.mem_finRange j, by simp [hjh, hbg]⟩
          rw [ht] at hmix
          exact Bool.noConfusion hmix
      cases hprop : (List.finRange n).any (fun i => h.inB i && !g.inB i)
      · left
        intro i
        cases hb1 : h.inB i
        · exact (hsub i hb1).symm
        · cases hb2 : g.inB i
          · exfalso
            have ht : (List.finRange n).any (fun r => h.inB r && !g.inB r) = true :=
              List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hb1, hb2]⟩
            rw [ht] at hprop
            exact Bool.noConfusion hprop
          · rfl
      · rcases List.any_eq_true.mp hprop with ⟨i, _, hi⟩
        cases hb1 : h.inB i <;> cases hb2 : g.inB i <;> rw [hb1, hb2] at hi
        · exact Bool.noConfusion hi
        · exact Bool.noConfusion hi
        · exact Or.inr (Or.inr (Or.inr ⟨hsub, ⟨i, hb1, hb2⟩⟩))
        · exact Bool.noConfusion hi
    · rcases List.any_eq_true.mp hmix with ⟨j1, _, hj1⟩
      cases hb1 : h.inB j1 <;> cases hb2 : g.inB j1 <;> rw [hb1, hb2] at hj1
      · exact Bool.noConfusion hj1
      · exact Or.inr (Or.inr (Or.inl ⟨⟨j1, hb1, hb2⟩, hnotcov⟩))
      · exact Bool.noConfusion hj1
      · exact Bool.noConfusion hj1
  · right; left
    intro i
    have hi := List.all_eq_true.mp hcov i (List.mem_finRange i)
    cases hb1 : h.inB i <;> cases hb2 : g.inB i <;> rw [hb1, hb2] at hi
    · exact Bool.noConfusion hi
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

theorem assembleTerm_realizes {n k : Nat} (hn : 0 < n) (hk : 0 < k) (p : Profile n k)
    (hp : Spec p) : RealizesR (assembleTerm hn p) p := by
  have hne : evenBranchList hn p ≠ [] := evenBranchList_ne_nil hn hk p
  have hex : ∃ t0 ts, evenBranchList hn p = t0 :: ts := by
    cases hl : evenBranchList hn p with
    | nil => exact absurd hl hne
    | cons t0 ts => exact ⟨t0, ts, rfl⟩
  rcases hex with ⟨t0, ts, heq⟩
  have heval_even : ∀ σ : EvenDesc n k, ∀ x, InEven σ x →
      (assembleTerm hn p).eval x = evalEvenDatum x σ (p.even σ) := by
    intro σ x hx
    rw [eval_assembleTerm_eq_join1 hn p heq x]
    obtain ⟨σ0, hσ0_mem, hσ0_in⟩ := exists_even_mem hn x hx.1 (fun i => (hx.2.1 i).mp rfl)
    have hσeq : σ0 = σ := InEven_unique hσ0_in hx
    subst hσeq
    have hw_mem : branchEven σ0 (p.even σ0) ∈ t0 :: (ts ++ gapBranchList p) := by
      have h1 : branchEven σ0 (p.even σ0) ∈ evenBranchList hn p := List.mem_map.mpr ⟨σ0, hσ0_mem, rfl⟩
      rw [heq] at h1
      rcases List.mem_cons.mp h1 with rfl | hts
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hts))
    apply Term.eval_join1_eq_of_bot_or x (evalEvenDatum x σ0 (p.even σ0)) t0 (ts ++ gapBranchList p)
    · intro u hu
      have hu' : u ∈ evenBranchList hn p ∨ u ∈ gapBranchList p := by
        rcases List.mem_cons.mp hu with rfl | htail
        · left; rw [heq]; exact List.mem_cons_self
        · rcases List.mem_append.mp htail with hts | hgp
          · left; rw [heq]; exact List.mem_cons_of_mem _ hts
          · right; exact hgp
      rcases hu' with hev | hgp
      · simp only [evenBranchList, List.mem_map] at hev
        rcases hev with ⟨σ', _, rfl⟩
        match decEq σ'.raw σ0.raw with
        | isTrue hraw =>
          have hsame : σ' = σ0 := canonPart_eq_of_raw_eq hraw
          subst hsame
          right
          exact eval_branchEven_own x σ' (p.even σ') hσ0_in
        | isFalse hraw =>
          left
          apply eval_branchEven_other_even x σ' σ0 (p.even σ') hσ0_in
          intro hpart
          exact hraw (inPart_unique_raw hpart hσ0_in)
      · simp only [gapBranchList, List.mem_map] at hgp
        rcases hgp with ⟨g, _, rfl⟩
        left
        exact eval_branchGap_on_even x g (p.gap g) σ0 hσ0_in
    · exact ⟨branchEven σ0 (p.even σ0), hw_mem, eval_branchEven_own x σ0 (p.even σ0) hσ0_in⟩
  have heval_gap : ∀ g : GapDesc n k, ∀ x, InGap g x →
      (assembleTerm hn p).eval x = evalGapDatum x g (p.gap g) := by
    intro g x hx
    rw [eval_assembleTerm_eq_join1 hn p heq x]
    have hb : ∃ i, x i = .e := by
      rcases g.hasB with ⟨i, hi⟩
      have hnot : isAnf (x i) = false := by
        cases hanf : isAnf (x i)
        · rfl
        · have := (hx.2.1 i).mpr hanf
          simp [hi] at this
      rcases (M.isR_iff (x i)).mp (hx.1 i) with hxe | hxa
      · exact ⟨i, hxe⟩
      · simp [hxa] at hnot
    have hj : ∃ j, isAnf (x j) = true := by
      rcases g.hasJ with ⟨j, hj⟩
      exact ⟨j, (hx.2.1 j).mp (by simp [hj])⟩
    obtain ⟨g0, hg0_mem, hg0_in⟩ := exists_gap_mem x hx.1 hb hj
    have hgeq : g0 = g := InGap_unique hg0_in hx
    subst hgeq
    have hw_mem : branchGap g0 (p.gap g0) ∈ t0 :: (ts ++ gapBranchList p) :=
      List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨g0, hg0_mem, rfl⟩)))
    apply Term.eval_join1_eq_of_bot_or x (evalGapDatum x g0 (p.gap g0)) t0 (ts ++ gapBranchList p)
    · intro u hu
      have hu' : u ∈ evenBranchList hn p ∨ u ∈ gapBranchList p := by
        rcases List.mem_cons.mp hu with rfl | htail
        · left; rw [heq]; exact List.mem_cons_self
        · rcases List.mem_append.mp htail with hts | hgp
          · left; rw [heq]; exact List.mem_cons_of_mem _ hts
          · right; exact hgp
      rcases hu' with hev | hgp
      · simp only [evenBranchList, List.mem_map] at hev
        rcases hev with ⟨σ, _, rfl⟩
        left
        exact eval_branchEven_on_gap x σ (p.even σ) g0 hg0_in
      · simp only [gapBranchList, List.mem_map] at hgp
        rcases hgp with ⟨h, _, rfl⟩
        have hsame_dec : (h = g0) ∨ (h ≠ g0) := by
          match decEq h.mask g0.mask with
          | isFalse hmn => exact Or.inr (fun heq => hmn (congrArg GapDesc.mask heq))
          | isTrue hm =>
            cases h with
            | mk hm1 hl1 hb1 hj1 pt1 =>
              cases g0 with
              | mk hm2 hl2 hb2 hj2 pt2 =>
                simp only at hm
                subst hm
                match decEq pt1.raw pt2.raw with
                | isTrue hr =>
                  have hpt : pt1 = pt2 := canonPart_eq_of_raw_eq hr
                  subst hpt
                  exact Or.inl rfl
                | isFalse hr =>
                  exact Or.inr (fun heq => by cases heq; exact hr rfl)
        rcases hsame_dec with hsame | hsame
        · subst hsame; right; exact eval_branchGap_own x h (p.gap h) hg0_in
        · rcases gap_overlap_or_cover h g0 with hsameB | hcov | ⟨he, ha⟩ | ⟨hsub, hprop⟩
          · left
            apply eval_branchGap_overlap_case1 x h g0 (p.gap h) hg0_in hsameB
            intro hpart
            have hg_in' : InGap h x := hpart
            exact hsame (InGap_unique hg_in' hg0_in)
          · cases hdh : p.gap h with
            | none => left; exact eval_branchGap_overlap_case3a x h g0 hg0_in hcov
            | some cs =>
              have hg0_none : p.gap g0 = none := by
                rcases hp.2 h g0 hcov with hhn | hgn
                · rw [hdh] at hhn; cases hhn
                · exact hgn
              right
              have hval : evalGapDatum x g0 (p.gap g0) = .e := by simp [hg0_none, evalGapDatum]
              rw [hval]
              exact eval_branchGap_overlap_case3b x h g0 cs hg0_in hcov
          · left; exact eval_branchGap_overlap_case2a x h g0 (p.gap h) hg0_in he ha
          · left; exact eval_branchGap_overlap_case2b x h g0 (p.gap h) hg0_in hsub hprop
    · exact ⟨branchGap g0 (p.gap g0), hw_mem, eval_branchGap_own x g0 (p.gap g0) hg0_in⟩
  refine ⟨?_, fun x hx => Term.eval_allE _ hx, heval_even, heval_gap⟩
  intro x hxR
  rcases trichotomy_RVec x hxR with hall_anf | hall_e | ⟨hb, hj⟩
  · obtain ⟨σ, _, hσ⟩ := exists_even_mem hn x hxR hall_anf
    rw [heval_even σ x hσ]
    rcases hpe : p.even σ with ⟨c, s⟩
    simp only [evalEvenDatum]
    have hanf : isAnf (x (σ.repCoord c)) = true := hall_anf _
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact M.isR_of_isAnf hanf
    · simp only [↓reduceIte]
      exact M.isR_of_isAnf (by rw [M.isAnf_P]; exact hanf)
  · rw [Term.eval_allE _ hall_e]
    rfl
  · obtain ⟨g, _, hg⟩ := exists_gap_mem x hxR hb hj
    rw [heval_gap g x hg]
    cases hdg : p.gap g with
    | none => simp [evalGapDatum, isR]
    | some cs =>
      rcases cs with ⟨c, s⟩
      simp only [evalGapDatum]
      have hanf : isAnf (x (g.repCoord c)) = true :=
        (hg.2.1 _).mp (g.part.rep_inJ c)
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact M.isR_of_isAnf hanf
      · simp only [↓reduceIte]
        exact M.isR_of_isAnf (by rw [M.isAnf_P]; exact hanf)

theorem realizable_iff_Spec {n k : Nat} (hn : 0 < n) (hk : 0 < k) (p : Profile n k) :
    (∃ t : Term n, RealizesR t p) ↔ Spec p :=
  ⟨fun ⟨t, ht⟩ => realizesR_satisfies_Spec t p ht,
   fun hp => ⟨assembleTerm hn p, assembleTerm_realizes hn hk p hp⟩⟩

/-! ### DF-2 Bijection & Roundtrip Profile Equivalence -/

theorem extractProfile_of_realizesR {n k : Nat} (t : Term n) (p : Profile n k)
    (ht : RealizesR t p) : ProfileEq (extractProfile (k := k) t) p := by
  constructor
  · intro σ
    have hrep := ht.2.2.1 σ σ.repTuple (inPart_repTuple σ)
    simp only [extractProfile, extractEvenDatum]
    rw [hrep]
    rcases hpe : p.even σ with ⟨c, s⟩
    simp only [evalEvenDatum]
    have hrc : σ.repTuple (σ.repCoord c) =
        .atom ⟨c.val, Nat.lt_of_lt_of_le c.isLt σ.hb_k⟩ false := by
      simp [CanonPart.repTuple, σ.rep_blk, σ.rep_sgn]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, hrc, c.isLt, dite_true]
    · simp only [↓reduceIte, hrc, M.P, Bool.not_false, c.isLt, dite_true]
  · intro g
    have hrep := ht.2.2.2 g g.repTuple (inPart_repTuple g.part)
    simp only [extractProfile, extractGapDatum]
    rw [hrep]
    cases hdg : p.gap g with
    | none => simp [evalGapDatum]
    | some cs =>
      rcases cs with ⟨c, s⟩
      simp only [evalGapDatum]
      have hrc : g.repTuple (g.repCoord c) =
          .atom ⟨c.val, Nat.lt_of_lt_of_le c.isLt g.part.hb_k⟩ false := by
        simp [GapDesc.repTuple, GapDesc.repCoord, CanonPart.repTuple, g.part.rep_inJ,
          g.part.rep_blk, g.part.rep_sgn]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, hrc, c.isLt, dite_true]
      · simp only [↓reduceIte, hrc, M.P, Bool.not_false, c.isLt, dite_true]

theorem DF2_roundtrip_profile {n k : Nat} (hn : 0 < n) (hk : 0 < k) (p : Profile n k)
    (hp : Spec p) :
    ProfileEq (extractProfile (k := k) (assembleTerm hn p)) p :=
  extractProfile_of_realizesR (assembleTerm hn p) p (assembleTerm_realizes hn hk p hp)

theorem DF2_bijection_witness {n k : Nat} (hn : 0 < n) (hk : 0 < k) :
    (∀ t : Term n, (∀ x : Fin n → M k, Term.isRVec x → isR (t.eval x) = true) →
      RealizesR t (extractProfile (k := k) t) ∧ Spec (k := k) (extractProfile (k := k) t)) ∧
    (∀ p : Profile n k, Spec p →
      RealizesR (assembleTerm hn p) p ∧ ProfileEq (extractProfile (k := k) (assembleTerm hn p)) p) :=
  ⟨fun t ht => ⟨extractProfile_realizesR t ht, extractProfile_Spec t ht⟩,
   fun p hp => ⟨assembleTerm_realizes hn hk p hp, DF2_roundtrip_profile hn hk p hp⟩⟩

/-! ### Explicit Per-Branch Quadratic (`O(n^2)` per Descriptor) Size Bound on `assembleTerm` -/

private theorem size_foldl_join_le {n : Nat} (acc : Term n) (ts : List (Term n)) (B : Nat)
    (hts : ∀ u ∈ ts, u.size ≤ B) :
    (ts.foldl Term.join acc).size ≤ acc.size + (B + 1) * ts.length := by
  induction ts generalizing acc with
  | nil => simp
  | cons u us ih =>
    have hu : u.size ≤ B := hts u List.mem_cons_self
    have hus : ∀ w ∈ us, w.size ≤ B := fun w hw => hts w (List.mem_cons_of_mem _ hw)
    have hacc : (Term.join acc u).size ≤ acc.size + B + 1 := by
      simp only [Term.size]; omega
    have hih := ih (Term.join acc u) hus
    dsimp only [List.foldl]
    rw [List.length_cons, Nat.mul_succ]
    omega

private theorem size_foldl_meet_le {n : Nat} (acc : Term n) (ts : List (Term n)) (B : Nat)
    (hts : ∀ u ∈ ts, u.size ≤ B) :
    (ts.foldl Term.meet acc).size ≤ acc.size + (B + 1) * ts.length := by
  induction ts generalizing acc with
  | nil => simp
  | cons u us ih =>
    have hu : u.size ≤ B := hts u List.mem_cons_self
    have hus : ∀ w ∈ us, w.size ≤ B := fun w hw => hts w (List.mem_cons_of_mem _ hw)
    have hacc : (Term.meet acc u).size ≤ acc.size + B + 1 := by
      simp only [Term.size]; omega
    have hih := ih (Term.meet acc u) hus
    dsimp only [List.foldl]
    rw [List.length_cons, Nat.mul_succ]
    omega

private theorem size_meet1_le {n : Nat} (t : Term n) (ts : List (Term n)) (B : Nat)
    (hts : ∀ u ∈ ts, u.size ≤ B) :
    (Term.meet1 t ts).size ≤ t.size + (B + 1) * ts.length :=
  size_foldl_meet_le t ts B hts

private theorem length_orderedPairs_double_le {n : Nat} (l : List (Fin n)) :
    2 * (orderedPairs l).length ≤ l.length * l.length := by
  induction l with
  | nil => simp [orderedPairs]
  | cons _ rest ih =>
    simp only [orderedPairs, List.length_append, List.length_map, List.length_cons]
    have h1 : (rest.length + 1) * (rest.length + 1) = rest.length * rest.length + 2 * rest.length + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

private theorem length_maskActiveCoords_le {n : Nat} (p : Fin n → Bool) :
    (maskActiveCoords n p).length ≤ n := by
  have h := List.length_filter_le p (List.finRange n)
  simpa [maskActiveCoords, List.length_finRange] using h

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun a => !p a)).length = l.length
  | [] => rfl
  | a :: as => by
    simp only [List.filter_cons]
    have ih := length_filter_add_not p as
    cases p a <;> simp [List.length_cons] <;> omega

private theorem size_maskQ_le {n : Nat} (j0 : Fin n) (rest : List (Fin n)) :
    (maskQ j0 rest).size ≤ 2 + 9 * (2 * rest.length) := by
  have hlen : (rest.flatMap fun j => [betaGate (.var j0) (.var j), betaGate (.var j) (.var j0)]).length =
      2 * rest.length := by
    induction rest with
    | nil => simp
    | cons _ _ ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp [List.length_cons]
      omega
  have hle := size_meet1_le (nuSupp (.var j0))
    (rest.flatMap fun j => [betaGate (.var j0) (.var j), betaGate (.var j) (.var j0)]) 8 (by
      intro u hu
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with ⟨j, _, rfl | rfl⟩ <;> simp [size_betaGate_var])
  simp only [maskQ]
  rw [hlen, size_nuSupp_var] at hle
  omega

private theorem size_detPair_le {n : Nat} (pt : PairType) (i j : Fin n) :
    (detPair pt (.var i) (.var j)).size ≤ 11 := by
  cases pt <;> simp [detPair, size_detS_var, size_detC_var, size_detX_var]

private theorem size_branchEven_le {n k : Nat} (_hn : 0 < n) (σ : EvenDesc n k) (d : Fin σ.b × Bool) :
    (branchEven σ d).size ≤ 19 * (n * n) + 19 * n := by
  have hsigned : (signedVar (σ.repCoord d.1) d.2).size ≤ 1 := by
    cases d.2 <;> simp [signedVar, Term.size]
  have hrest : ((maskActiveCoords n (fun _ => true)).filter
      (fun j => !(finBeq j (σ.repCoord ⟨0, σ.hb_pos⟩)))).length ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) (length_maskActiveCoords_le _)
  have hq : (maskQOfPart σ).size ≤ 2 + 18 * n := by
    have h1 := size_maskQ_le (σ.repCoord ⟨0, σ.hb_pos⟩)
      ((maskActiveCoords n (fun _ => true)).filter
        (fun j => !(finBeq j (σ.repCoord ⟨0, σ.hb_pos⟩))))
    dsimp only [maskQOfPart]
    omega
  have hp_len : (partDets σ).length = (orderedPairs (maskActiveCoords n (fun _ => true))).length := by
    simp [partDets]
  have hpd_2 : 2 * (partDets σ).length ≤ n * n := by
    rw [hp_len]
    have h1 := length_orderedPairs_double_le (maskActiveCoords n (fun _ => true))
    have h2 := length_maskActiveCoords_le (fun _ : Fin n => true)
    exact Nat.le_trans h1 (Nat.mul_le_mul h2 h2)
  have hdelta : (deltaEven σ).size ≤ (maskQOfPart σ).size + 12 * (partDets σ).length := by
    apply size_meet1_le
    intro u hu
    simp only [partDets, List.mem_map] at hu
    rcases hu with ⟨⟨i, j⟩, _, rfl⟩
    exact size_detPair_le _ i j
  have hbranch : (branchEven σ d).size = 1 + (signedVar (σ.repCoord d.1) d.2).size + (deltaEven σ).size := rfl
  have hn2 : n ≤ n * n := Nat.le_mul_self n
  omega

private theorem size_branchGap_le {n k : Nat} (_hn : 0 < n) (g : GapDesc n k)
    (d : Option (Fin g.part.b × Bool)) :
    (branchGap g d).size ≤ 19 * (n * n) + 19 * n := by
  let inJ : Fin n → Bool := fun i => !(listGetBool g.mask i.val)
  have hsplit : (maskActiveCoords n g.inB).length + (maskActiveCoords n inJ).length = n := by
    have h := length_filter_add_not g.inB (List.finRange n)
    simpa [maskActiveCoords, inJ, GapDesc.inB, List.length_finRange] using h
  have hrest : ((maskActiveCoords n inJ).filter
      (fun j => !(finBeq j (g.part.repCoord ⟨0, g.part.hb_pos⟩)))).length ≤
      (maskActiveCoords n inJ).length :=
    List.length_filter_le _ _
  have hq : (maskQOfPart g.part).size ≤ 2 + 18 * (maskActiveCoords n inJ).length := by
    have h1 := size_maskQ_le (g.part.repCoord ⟨0, g.part.hb_pos⟩)
      ((maskActiveCoords n inJ).filter (fun j => !(finBeq j (g.part.repCoord ⟨0, g.part.hb_pos⟩))))
    dsimp only [maskQOfPart, inJ] at h1 hrest ⊢
    omega
  have hα_len : (gapAlphaChecks g).length = (maskActiveCoords n g.inB).length := by
    simp [gapAlphaChecks]
  have hz_len : (zeroOnBChecks g).length = (maskActiveCoords n g.inB).length := by
    simp [zeroOnBChecks]
  have hpd_2 : 2 * (partDets g.part).length ≤ n * n := by
    have hp_len : (partDets g.part).length = (orderedPairs (maskActiveCoords n inJ)).length := by
      dsimp only [inJ]; simp [partDets]
    rw [hp_len]
    have h1 := length_orderedPairs_double_le (maskActiveCoords n inJ)
    have h2 := length_maskActiveCoords_le inJ
    exact Nat.le_trans h1 (Nat.mul_le_mul h2 h2)
  have hn2 : n ≤ n * n := Nat.le_mul_self n
  cases d with
  | none =>
    have hmt := size_meet1_le (maskQOfPart g.part)
      (gapAlphaChecks g ++ partDets g.part ++ zeroOnBChecks g) 11 (by
        intro u hu
        simp only [List.mem_append] at hu
        rcases hu with (hα | hd) | hz
        · simp only [gapAlphaChecks, List.mem_map] at hα
          rcases hα with ⟨i, _, rfl⟩
          rw [size_alphaGate_var]; decide
        · simp only [partDets, List.mem_map] at hd
          rcases hd with ⟨⟨i, j⟩, _, rfl⟩
          exact size_detPair_le _ i j
        · simp only [zeroOnBChecks, List.mem_map] at hz
          rcases hz with ⟨i, _, rfl⟩
          simp [Term.size])
    simp only [List.length_append] at hmt
    simp only [branchGap]
    omega
  | some cs =>
    have hsigned : (signedVar (g.repCoord cs.1) cs.2).size ≤ 1 := by
      cases cs.2 <;> simp [signedVar, Term.size]
    have hδ := size_meet1_le (maskQOfPart g.part) (gapAlphaChecks g ++ partDets g.part) 11 (by
      intro u hu
      rcases List.mem_append.mp hu with hα | hd
      · simp only [gapAlphaChecks, List.mem_map] at hα
        rcases hα with ⟨i, _, rfl⟩
        rw [size_alphaGate_var]; decide
      · simp only [partDets, List.mem_map] at hd
        rcases hd with ⟨⟨i, j⟩, _, rfl⟩
        exact size_detPair_le _ i j)
    simp only [List.length_append] at hδ
    have hbr : (branchGap g (some cs)).size =
        1 + (signedVar (g.repCoord cs.1) cs.2).size + (deltaGap g).size := rfl
    dsimp only [deltaGap] at hbr
    omega

theorem assembleTerm_size_bound {n k : Nat} (hn : 0 < n) (hk : 0 < k) (p : Profile n k) :
    (assembleTerm hn p).size ≤
      (20 * n * n + 20 * n) * ((allEvenDescs n k hn).length + (allGapDescs n k).length + 1) := by
  have hne : evenBranchList hn p ≠ [] := evenBranchList_ne_nil hn hk p
  cases he : evenBranchList hn p with
  | nil => exact absurd he hne
  | cons t0 ts =>
    have ht0 : t0.size ≤ 19 * (n * n) + 19 * n := by
      have hm : t0 ∈ evenBranchList hn p := by rw [he]; exact List.mem_cons_self
      simp only [evenBranchList, List.mem_map] at hm
      rcases hm with ⟨σ, _, rfl⟩
      exact size_branchEven_le hn σ (p.even σ)
    have htail : ∀ u ∈ ts ++ gapBranchList p, u.size ≤ 19 * (n * n) + 19 * n := by
      intro u hu
      rcases List.mem_append.mp hu with hts | hgp
      · have hm : u ∈ evenBranchList hn p := by rw [he]; exact List.mem_cons_of_mem _ hts
        simp only [evenBranchList, List.mem_map] at hm
        rcases hm with ⟨σ, _, rfl⟩
        exact size_branchEven_le hn σ (p.even σ)
      · simp only [gapBranchList, List.mem_map] at hgp
        rcases hgp with ⟨g, _, rfl⟩
        exact size_branchGap_le hn g (p.gap g)
    have hfold := size_foldl_join_le t0 (ts ++ gapBranchList p) (19 * (n * n) + 19 * n) htail
    have hasm : (assembleTerm hn p).size = ((ts ++ gapBranchList p).foldl Term.join t0).size := by
      simp [assembleTerm, assembleEvenTerm, he, Term.join1, List.foldl_append]
    rw [hasm]
    have hlen_e : ts.length + 1 = (allEvenDescs n k hn).length := by
      have := congrArg List.length he
      simp [evenBranchList] at this
      omega
    have hlen_g : (gapBranchList p).length = (allGapDescs n k).length := by
      simp [gapBranchList]
    rw [List.length_append] at hfold
    have hn2 : n ≤ n * n := Nat.le_mul_self n
    have hbound1 : (19 * (n * n) + 19 * n + 1) ≤ (20 * (n * n) + 20 * n) := by omega
    have hsum : (ts.length + (gapBranchList p).length + 1) ≤
        (allEvenDescs n k hn).length + (allGapDescs n k).length + 1 := by omega
    have hmul : (19 * (n * n) + 19 * n + 1) * (ts.length + (gapBranchList p).length + 1) ≤
        (20 * (n * n) + 20 * n) * ((allEvenDescs n k hn).length + (allGapDescs n k).length + 1) :=
      Nat.le_trans (Nat.mul_le_mul_left _ hsum) (Nat.mul_le_mul_right _ hbound1)
    have htot : t0.size + (19 * (n * n) + 19 * n + 1) * (ts.length + (gapBranchList p).length) ≤
        (19 * (n * n) + 19 * n + 1) * (ts.length + (gapBranchList p).length + 1) := by
      have hm1 : (19 * (n * n) + 19 * n + 1) * (ts.length + (gapBranchList p).length + 1) =
          (19 * (n * n) + 19 * n + 1) +
          (19 * (n * n) + 19 * n + 1) * (ts.length + (gapBranchList p).length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hm1]
      exact Nat.add_le_add_right (Nat.le_trans ht0 (Nat.le_succ _)) _
    rw [Nat.mul_assoc 20 n n]
    exact Nat.le_trans hfold (Nat.le_trans htot hmul)

end OddCarrier
