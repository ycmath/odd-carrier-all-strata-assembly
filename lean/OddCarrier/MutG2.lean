/-
Series #15 (odd-carrier-all-strata-assembly) — Stage 2.5 (Mut-G2):
Explicit `(n, k) = (4, 1)` witness `witness41` proving necessity of Constraint 4
(`SpecC4_CoveringOneHot`, separating `U3Spec` from `Spec`), via `(e, e, a, a)` vs
`(a, a, e, e)` (`B = {0, 1}` vs `C = {2, 3}`).
-/
import OddCarrier.Assembly

set_option autoImplicit false

namespace OddCarrier

open M

private def boolListEq : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then boolListEq as bs else false
  | _, _ => false

private theorem boolListEq_true_iff (l1 l2 : List Bool) :
    boolListEq l1 l2 = true ↔ l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | cons a as ih =>
    cases l2 with
    | nil => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
    | cons b bs =>
      simp only [boolListEq]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        exact Iff.trans (ih bs) ⟨congrArg (a :: ·), fun h => (List.cons.inj h).2⟩
      · simp only [hab, ite_false]
        exact ⟨fun h => Bool.noConfusion h, fun h => absurd (List.cons.inj h).1 hab⟩

def mask4_22a : List Bool := [true, true, false, false]
def mask4_22b : List Bool := [false, false, true, true]

private def raw4_22a : RawPart :=
  { b := 1, blk := [0, 0, 0, 0], sgn := [false, false, false, false], repCoord := [2] }

private def raw4_22b : RawPart :=
  { b := 1, blk := [0, 0, 0, 0], sgn := [false, false, false, false], repCoord := [0] }

private theorem valid_raw4_22a :
    ValidPartial 4 1 (fun i => !(listGetBool mask4_22a i.val)) 4 raw4_22a := by
  refine ⟨rfl, rfl, rfl, Nat.le_refl 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ _; rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => exact Nat.zero_lt_one
  · intro i _; rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => exact ⟨rfl, rfl⟩
  · intro c hc
    have hc0 : c = 0 := Nat.le_antisymm (Nat.lt_succ_iff.mp hc) (Nat.zero_le c)
    subst hc0
    refine ⟨by decide, rfl, by decide, rfl, rfl⟩
  · intro i hi _
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => contradiction
    | 1 => contradiction
    | 2 => exact Nat.le_refl 2
    | 3 => exact Nat.le_succ 2
  · intro c1 c2 h12 hc2
    have h0 : c2 = 0 := Nat.le_antisymm (Nat.lt_succ_iff.mp hc2) (Nat.zero_le c2)
    subst h0
    exact absurd h12 (Nat.not_lt_zero _)

private theorem valid_raw4_22b :
    ValidPartial 4 1 (fun i => !(listGetBool mask4_22b i.val)) 4 raw4_22b := by
  refine ⟨rfl, rfl, rfl, Nat.le_refl 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ _; rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => exact Nat.zero_lt_one
  · intro i _; rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => exact ⟨rfl, rfl⟩
  · intro c hc
    have hc0 : c = 0 := Nat.le_antisymm (Nat.lt_succ_iff.mp hc) (Nat.zero_le c)
    subst hc0
    refine ⟨by decide, rfl, by decide, rfl, rfl⟩
  · intro i hi _; rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => exact Nat.le_refl 0
    | 1 => exact Nat.zero_le 1
    | 2 | 3 => contradiction
  · intro c1 c2 h12 hc2
    have h0 : c2 = 0 := Nat.le_antisymm (Nat.lt_succ_iff.mp hc2) (Nat.zero_le c2)
    subst h0
    exact absurd h12 (Nat.not_lt_zero _)

def g41_a : GapDesc 4 1 where
  mask := mask4_22a
  mask_len := rfl
  hasB := ⟨⟨0, by decide⟩, rfl⟩
  hasJ := ⟨⟨2, by decide⟩, rfl⟩
  part := ⟨raw4_22a, Nat.zero_lt_one, valid_raw4_22a⟩

def g41_b : GapDesc 4 1 where
  mask := mask4_22b
  mask_len := rfl
  hasB := ⟨⟨2, by decide⟩, rfl⟩
  hasJ := ⟨⟨0, by decide⟩, rfl⟩
  part := ⟨raw4_22b, Nat.zero_lt_one, valid_raw4_22b⟩

/-- Explicit `(4, 1)` `Mut-G2` counterexample profile: active on `{0, 1}` (`g41_a`) and `{2, 3}`
(`g41_b`), inactive on every A-band and every non-`{0,1}/{2,3}` gap. -/
def witness41 : Profile 4 1 where
  even σ := (⟨0, σ.hb_pos⟩, false)
  gap g :=
    if boolListEq g.mask mask4_22a || boolListEq g.mask mask4_22b then
      some (⟨0, g.part.hb_pos⟩, false)
    else
      none

private theorem countTrue_mask22a : countTrue g41_a.inB = 2 := rfl
private theorem countTrue_mask22b : countTrue g41_b.inB = 2 := rfl

private theorem gap_not_ABand_of_active {g : GapDesc 4 1} (hact : witness41.gap g ≠ none) :
    ¬ IsABand g.inB := by
  intro hab
  simp only [witness41] at hact
  cases hcond : (boolListEq g.mask mask4_22a || boolListEq g.mask mask4_22b)
  · simp [hcond] at hact
  · have hcases : g.mask = mask4_22a ∨ g.mask = mask4_22b := by
      cases h1 : boolListEq g.mask mask4_22a <;> cases h2 : boolListEq g.mask mask4_22b <;>
        rw [h1, h2] at hcond
      · exact Bool.noConfusion hcond
      · exact Or.inr ((boolListEq_true_iff g.mask mask4_22b).mp h2)
      · exact Or.inl ((boolListEq_true_iff g.mask mask4_22a).mp h1)
      · exact Or.inl ((boolListEq_true_iff g.mask mask4_22a).mp h1)
    have hcnt : countTrue g.inB = 2 := by
      rcases hcases with hm | hm
      · change countTrue (fun i => listGetBool g.mask i.val) = 2
        rw [hm]; exact countTrue_mask22a
      · change countTrue (fun i => listGetBool g.mask i.val) = 2
        rw [hm]; exact countTrue_mask22b
    simp only [IsABand] at hab
    rw [hcnt] at hab
    cases hab

/-- `witness41` satisfies the 3-constraint legacy candidate `U3Spec`. -/
theorem witness41_U3Spec : U3Spec witness41 := by
  refine ⟨specC1_always witness41, specC2_always witness41, ?_⟩
  intro g h hor _
  rcases hor with hg | hh
  · left
    cases hdg : witness41.gap g with
    | none => rfl
    | some _ =>
      have hne : witness41.gap g ≠ none := fun he => by rw [he] at hdg; cases hdg
      exact absurd hg (gap_not_ABand_of_active hne)
  · right
    cases hdh : witness41.gap h with
    | none => rfl
    | some _ =>
      have hne : witness41.gap h ≠ none := fun he => by rw [he] at hdh; cases hdh
      exact absurd hh (gap_not_ABand_of_active hne)

theorem covers_g41_a_b : Covers g41_a.inB g41_b.inB := by
  intro i
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr rfl
  | 3 => exact Or.inr rfl

/-- `witness41` violates Constraint 4 (`SpecC4_CoveringOneHot`) at `(g41_a, g41_b)`. -/
theorem witness41_not_Spec : ¬ Spec witness41 := by
  intro hspec
  rcases hspec.2 g41_a g41_b covers_g41_a_b with ha | hb
  · have htrue : boolListEq mask4_22a mask4_22a = true := (boolListEq_true_iff _ _).mpr rfl
    simp [witness41, g41_a, htrue] at ha
  · have htrue : boolListEq mask4_22b mask4_22b = true := (boolListEq_true_iff _ _).mpr rfl
    simp [witness41, g41_b, htrue] at hb

/-- Therefore no constant-free 4-ary term can realize `witness41` (`Spec` is necessary at `(4, 1)`). -/
theorem witness41_not_realizable : ¬ ∃ t : Term 4, RealizesR t witness41 := by
  rintro ⟨t, ht⟩
  exact witness41_not_Spec (realizesR_satisfies_Spec t witness41 ht)

/-- Direct `Wprime_RxR` obstruction on `(e, e, a, a)` and `(a, a, e, e)`. -/
def mutG2_x : Fin 4 → M 1 := fun i => if i.val < 2 then .e else .atom ⟨0, Nat.zero_lt_one⟩ false
def mutG2_y : Fin 4 → M 1 := fun i => if i.val < 2 then .atom ⟨0, Nat.zero_lt_one⟩ false else .e

theorem mutG2_x_inGap : InGap g41_a mutG2_x := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j _ _ oi oj si sj hxi hxj => ?_⟩
  · rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => rfl
  · rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 | 1 => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    | 2 | 3 => exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rcases i with ⟨iv, hiv⟩ <;> rcases j with ⟨jv, hjv⟩ <;>
      match iv, jv with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 => contradiction
      | 2, 0 | 2, 1 | 3, 0 | 3, 1 => contradiction
      | 2, 2 | 2, 3 | 3, 2 | 3, 3 =>
        refine ⟨⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩, fun _ => ?_⟩
        change (M.atom ⟨0, Nat.zero_lt_one⟩ false) = M.atom oi si at hxi
        change (M.atom ⟨0, Nat.zero_lt_one⟩ false) = M.atom oj sj at hxj
        cases hxi; cases hxj; rfl

theorem mutG2_y_inGap : InGap g41_b mutG2_y := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j _ _ oi oj si sj hxi hxj => ?_⟩
  · rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => rfl
  · rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 | 1 => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | 2 | 3 => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · rcases i with ⟨iv, hiv⟩ <;> rcases j with ⟨jv, hjv⟩ <;>
      match iv, jv with
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => contradiction
      | 0, 2 | 0, 3 | 1, 2 | 1, 3 => contradiction
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
        refine ⟨⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩, fun _ => ?_⟩
        change (M.atom ⟨0, Nat.zero_lt_one⟩ false) = M.atom oi si at hxi
        change (M.atom ⟨0, Nat.zero_lt_one⟩ false) = M.atom oj sj at hxj
        cases hxi; cases hxj; rfl

theorem mutG2_direct_obstruction :
    ¬ ∃ t : Term 4,
      t.eval mutG2_x = .atom ⟨0, Nat.zero_lt_one⟩ false ∧
      t.eval mutG2_y = .atom ⟨0, Nat.zero_lt_one⟩ false := by
  rintro ⟨t, hx, hy⟩
  have hcov : ∀ i : Fin 4, mutG2_x i = .e ∨ mutG2_y i = .e := by
    intro i; rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 | 1 => exact Or.inl rfl
    | 2 | 3 => exact Or.inr rfl
  have hoh := covering_term_onehot t mutG2_x mutG2_y mutG2_x_inGap.1 mutG2_y_inGap.1 hcov
    (by rw [hx]; rfl) (by rw [hy]; rfl)
  rcases hoh with he | he
  · rw [hx] at he; cases he
  · rw [hy] at he; cases he

end OddCarrier
