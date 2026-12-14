/-
Series #15 (odd-carrier-all-strata-assembly) — Stage 2.3:
Support, overlap, and pairwise non-fixed guard gadgets (`nuSupp`, `betaGate`,
`alphaGate`, `detS`/`detC`/`detX`, nonempty-fold `maskQ`, `deltaEven`/`deltaGap`,
`branchEven`/`branchGap`) and the 5 explicit gap-overlap zero-leakage theorems.
-/
import OddCarrier.Descriptors

set_option autoImplicit false

namespace OddCarrier

open M

/-! ### Elementary Support & Pairwise Guard Gadgets -/

/-- Unary non-fixed support detector `ν_supp(z) = z ∨ P z`. -/
def nuSupp {n : Nat} (t : Term n) : Term n :=
  Term.join t (Term.P t)

/-- Binary asymmetry guard `β(u, v) = ν_supp(u ∧ ν_supp v)` (8 ops on variables). -/
def betaGate {n : Nat} (u v : Term n) : Term n :=
  nuSupp (Term.meet u (nuSupp v))

/-- Binary `B`-vs-`J` separation guard `α(u, v) = ((u ∧ P u) ∨ v) ∧ P((u ∧ P u) ∨ v)` (8 ops on variables). -/
def alphaGate {n : Nat} (u v : Term n) : Term n :=
  let w := Term.join (Term.meet u (Term.P u)) v
  Term.meet w (Term.P w)

/-- Same-orbit same-sign detector `D_S(u, v) = (u ∧ v) ∨ (P u ∧ P v)` (5 ops on variables). -/
def detS {n : Nat} (u v : Term n) : Term n :=
  Term.join (Term.meet u v) (Term.meet (Term.P u) (Term.P v))

/-- Same-orbit opposite-sign detector `D_C(u, v) = (u ∧ P v) ∨ (P u ∧ v)` (5 ops on variables). -/
def detC {n : Nat} (u v : Term n) : Term n :=
  Term.join (Term.meet u (Term.P v)) (Term.meet (Term.P u) v)

/-- Distinct-orbit detector `D_X(u, v)` (11 ops on variables). -/
def detX {n : Nat} (u v : Term n) : Term n :=
  Term.meet
    (Term.meet (Term.join u v) (Term.join (Term.P u) (Term.P v)))
    (Term.meet (Term.join u (Term.P v)) (Term.join (Term.P u) v))

def detPair {n : Nat} : PairType → Term n → Term n → Term n
  | .S => detS
  | .C => detC
  | .X => detX

theorem size_nuSupp_var {n : Nat} (i : Fin n) : (nuSupp (.var i)).size = 2 := rfl
theorem size_betaGate_var {n : Nat} (i j : Fin n) : (betaGate (.var i) (.var j)).size = 8 := rfl
theorem size_alphaGate_var {n : Nat} (i j : Fin n) : (alphaGate (.var i) (.var j)).size = 8 := rfl
theorem size_detS_var {n : Nat} (i j : Fin n) : (detS (.var i) (.var j)).size = 5 := rfl
theorem size_detC_var {n : Nat} (i j : Fin n) : (detC (.var i) (.var j)).size = 5 := rfl
theorem size_detX_var {n : Nat} (i j : Fin n) : (detX (.var i) (.var j)).size = 11 := rfl

section GadgetEval
variable {k n : Nat} (x : Fin n → M k)

theorem eval_nuSupp_of_e {t : Term n} (h : t.eval x = .e) :
    (nuSupp t).eval x = .e := by
  simp [nuSupp, Term.eval, h, M.P, M.join]

theorem eval_nuSupp_of_anf {t : Term n} (h : isAnf (t.eval x) = true) :
    (nuSupp t).eval x = .top := by
  cases ht : t.eval x with
  | bot | top | e => simp [ht, isAnf] at h
  | atom i s =>
    simp only [nuSupp, Term.eval, ht, M.P, M.join]
    cases s <;> simp

theorem eval_nuSupp_of_bot {t : Term n} (h : t.eval x = .bot) :
    (nuSupp t).eval x = .bot := by
  simp [nuSupp, Term.eval, h, M.P, M.join]

theorem eval_betaGate_ee {u v : Term n} (hu : u.eval x = .e) (hv : v.eval x = .e) :
    (betaGate u v).eval x = .e := by
  simp [betaGate, nuSupp, Term.eval, hu, hv, M.P, M.meet, M.join]

theorem eval_betaGate_e_anf {u v : Term n} (hu : u.eval x = .e) (hv : isAnf (v.eval x) = true) :
    (betaGate u v).eval x = .e := by
  have hnu : (nuSupp v).eval x = .top := eval_nuSupp_of_anf x hv
  have hm : (Term.meet u (nuSupp v)).eval x = .e := by
    simp [Term.eval, hu, hnu, M.meet]
  exact eval_nuSupp_of_e x hm

theorem eval_betaGate_anf_e {u v : Term n} (hu : isAnf (u.eval x) = true) (hv : v.eval x = .e) :
    (betaGate u v).eval x = .bot := by
  have hm : (Term.meet u (nuSupp v)).eval x = .bot := by
    have hnu : (nuSupp v).eval x = .e := eval_nuSupp_of_e x hv
    cases hut : u.eval x with
    | bot | top | e => simp [hut, isAnf] at hu
    | atom _ _ => simp [Term.eval, hut, hnu, M.meet]
  exact eval_nuSupp_of_bot x hm

theorem eval_betaGate_anf_anf {u v : Term n} (hu : isAnf (u.eval x) = true) (hv : isAnf (v.eval x) = true) :
    (betaGate u v).eval x = .top := by
  have hnu : (nuSupp v).eval x = .top := eval_nuSupp_of_anf x hv
  have hanf : isAnf ((Term.meet u (nuSupp v)).eval x) = true := by
    simp only [Term.eval] at hnu ⊢
    rw [hnu, M.meet_top]
    exact hu
  exact eval_nuSupp_of_anf x hanf

theorem eval_alphaGate_ee {u v : Term n} (hu : u.eval x = .e) (hv : v.eval x = .e) :
    (alphaGate u v).eval x = .e := by
  simp [alphaGate, Term.eval, hu, hv, M.P, M.meet, M.join]

theorem eval_alphaGate_e_anf {u v : Term n} (hu : u.eval x = .e) (hv : isAnf (v.eval x) = true) :
    (alphaGate u v).eval x = .top := by
  cases hvt : v.eval x with
  | bot | top | e => simp [hvt, isAnf] at hv
  | atom _ _ => simp [alphaGate, Term.eval, hu, hvt, M.P, M.meet, M.join]

theorem eval_alphaGate_anf_e {u v : Term n} (hu : isAnf (u.eval x) = true) (hv : v.eval x = .e) :
    (alphaGate u v).eval x = .e := by
  cases hut : u.eval x with
  | bot | top | e => simp [hut, isAnf] at hu
  | atom i s =>
    simp only [alphaGate, Term.eval, hut, hv, M.P]
    have hm : M.meet (.atom i s) (.atom i (!s)) = .bot := by
      cases s <;> simp [M.meet]
    rw [hm, M.bot_join]
    rfl

theorem eval_alphaGate_anf_anf {u v : Term n} (hu : isAnf (u.eval x) = true) (hv : isAnf (v.eval x) = true) :
    (alphaGate u v).eval x = .bot := by
  cases hut : u.eval x with
  | bot | top | e => simp [hut, isAnf] at hu
  | atom i s =>
    cases hvt : v.eval x with
    | bot | top | e => simp [hvt, isAnf] at hv
    | atom j t =>
      simp only [alphaGate, Term.eval, hut, hvt, M.P]
      have hm : M.meet (.atom i s) (.atom i (!s)) = .bot := by
        cases s <;> simp [M.meet]
      rw [hm, M.bot_join]
      cases t <;> simp [M.meet]

theorem eval_detPair_ee (pt : PairType) {u v : Term n} (hu : u.eval x = .e) (hv : v.eval x = .e) :
    (detPair pt u v).eval x = .e := by
  cases pt <;> simp [detPair, detS, detC, detX, Term.eval, hu, hv, M.P, M.meet, M.join]

private theorem atom_meet_eq_bot_of_ne {i j : Fin k} {s t : Bool} (hne : ¬(i = j ∧ s = t)) :
    M.meet (.atom i s) (.atom j t) = .bot := by
  dsimp [M.meet]
  split
  · rename_i h; exact absurd h hne
  · rfl

private theorem atom_join_eq_top_of_ne {i j : Fin k} {s t : Bool} (hne : ¬(i = j ∧ s = t)) :
    M.join (.atom i s) (.atom j t) = .top := by
  dsimp [M.join]
  split
  · rename_i h; exact absurd h hne
  · rfl

theorem eval_detPair_of_match (pt : PairType) {u v : Term n}
    (hu : isAnf (u.eval x) = true) (hv : isAnf (v.eval x) = true)
    (hm : matchPair pt (u.eval x) (v.eval x) = true) :
    (detPair pt u v).eval x = .top := by
  cases hut : u.eval x with
  | bot | top | e => simp [hut, isAnf] at hu
  | atom i s =>
    cases hvt : v.eval x with
    | bot | top | e => simp [hvt, isAnf] at hv
    | atom j t =>
      rw [hut, hvt] at hm
      cases pt with
      | S =>
        simp only [matchPair, Bool.and_eq_true, finBeq_true_iff, bool_beq_true_iff] at hm
        rcases hm with ⟨rfl, rfl⟩
        simp only [detPair, detS, Term.eval, hut, hvt, M.P, M.meet_idem]
        cases s <;> simp [M.join]
      | C =>
        simp only [matchPair, Bool.and_eq_true, finBeq_true_iff, bool_bne_true_iff] at hm
        rcases hm with ⟨rfl, hst⟩
        cases s <;> cases t <;> simp [detPair, detC, Term.eval, hut, hvt, M.P, M.meet, M.join] at hst ⊢
      | X =>
        simp only [matchPair, Bool.not_eq_true', finBeq_false_iff] at hm
        have h1 : M.join (.atom i s) (.atom j t) = .top :=
          atom_join_eq_top_of_ne (fun h => hm h.1)
        have h2 : M.join (.atom i (!s)) (.atom j (!t)) = .top :=
          atom_join_eq_top_of_ne (fun h => hm h.1)
        have h3 : M.join (.atom i s) (.atom j (!t)) = .top :=
          atom_join_eq_top_of_ne (fun h => hm h.1)
        have h4 : M.join (.atom i (!s)) (.atom j t) = .top :=
          atom_join_eq_top_of_ne (fun h => hm h.1)
        simp [detPair, detX, Term.eval, hut, hvt, M.P, h1, h2, h3, h4, M.meet]

theorem eval_detPair_of_mismatch (pt : PairType) {u v : Term n}
    (hu : isAnf (u.eval x) = true) (hv : isAnf (v.eval x) = true)
    (hm : matchPair pt (u.eval x) (v.eval x) = false) :
    (detPair pt u v).eval x = .bot := by
  cases hut : u.eval x with
  | bot | top | e => simp [hut, isAnf] at hu
  | atom i s =>
    cases hvt : v.eval x with
    | bot | top | e => simp [hvt, isAnf] at hv
    | atom j t =>
      rw [hut, hvt] at hm
      cases pt with
      | S =>
        by_cases hij : i = j
        · subst hij
          have hself : finBeq i i = true := (finBeq_true_iff i i).mpr rfl
          cases s <;> cases t <;> simp [matchPair, hself, detPair, detS, Term.eval, hut, hvt, M.P, M.meet, M.join] at hm ⊢
        · simp only [detPair, detS, Term.eval, hut, hvt, M.P]
          rw [atom_meet_eq_bot_of_ne (fun h => hij h.1), atom_meet_eq_bot_of_ne (fun h => hij h.1)]
          rfl
      | C =>
        by_cases hij : i = j
        · subst hij
          have hself : finBeq i i = true := (finBeq_true_iff i i).mpr rfl
          cases s <;> cases t <;> simp [matchPair, hself, detPair, detC, Term.eval, hut, hvt, M.P, M.meet, M.join] at hm ⊢
        · simp only [detPair, detC, Term.eval, hut, hvt, M.P]
          rw [atom_meet_eq_bot_of_ne (fun h => hij h.1), atom_meet_eq_bot_of_ne (fun h => hij h.1)]
          rfl
      | X =>
        have hij : i = j := by
          by_cases h : i = j
          · exact h
          · have hfb : finBeq i j = false := (finBeq_false_iff i j).mpr h
            simp [matchPair, hfb] at hm
        subst hij
        simp only [detPair, detX, Term.eval, hut, hvt, M.P]
        cases s <;> cases t <;> simp [M.join, M.meet]

end GadgetEval

/-! ### Support Mask `Q_J`, Detectors, and Gap Overlap Zero-Leakage -/

/-- Canonical list of coordinates in `Fin n` satisfying predicate `p`. -/
def maskActiveCoords (n : Nat) (p : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter p

theorem mem_maskActiveCoords {n : Nat} {p : Fin n → Bool} {i : Fin n} :
    i ∈ maskActiveCoords n p ↔ p i = true := by
  simp [maskActiveCoords, List.mem_finRange]

theorem maskActiveCoords_nodup {n : Nat} (p : Fin n → Bool) :
    (maskActiveCoords n p).Nodup :=
  (List.nodup_finRange n).filter p

/-- Strictly ordered pairs `(i, j)` with `i.val < j.val` drawn from `l`. -/
def orderedPairs {n : Nat} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | i :: rest => (rest.map fun j => (i, j)) ++ orderedPairs rest

private theorem mem_orderedPairs_pairwise {n : Nat} :
    ∀ (l : List (Fin n)), l.Pairwise (fun a b => a.val < b.val) →
      ∀ i j : Fin n, (i, j) ∈ orderedPairs l ↔ i ∈ l ∧ j ∈ l ∧ i.val < j.val
  | [], _, _, _ => by simp [orderedPairs]
  | a :: as, hpw, i, j => by
    have hpwas : as.Pairwise (fun u v => u.val < v.val) := (List.pairwise_cons.mp hpw).2
    have hhead : ∀ b ∈ as, a.val < b.val := (List.pairwise_cons.mp hpw).1
    rw [orderedPairs, List.mem_append, List.mem_map, mem_orderedPairs_pairwise as hpwas i j]
    constructor
    · rintro (⟨b, hb, heq⟩ | ⟨hi, hj, hij⟩)
      · cases heq
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb, hhead j hb⟩
      · exact ⟨List.mem_cons_of_mem _ hi, List.mem_cons_of_mem _ hj, hij⟩
    · rintro ⟨hi, hj, hij⟩
      rcases List.mem_cons.mp hi with rfl | hi_as
      · rcases List.mem_cons.mp hj with hj_a | hj_as
        · rw [hj_a] at hij; exact absurd hij (Nat.lt_irrefl _)
        · exact Or.inl ⟨j, hj_as, rfl⟩
      · rcases List.mem_cons.mp hj with rfl | hj_as
        · exact absurd (Nat.lt_trans (hhead i hi_as) hij) (Nat.lt_irrefl _)
        · exact Or.inr ⟨hi_as, hj_as, hij⟩

theorem mem_orderedPairs_maskActiveCoords {n : Nat} (p : Fin n → Bool) {i j : Fin n} :
    (i, j) ∈ orderedPairs (maskActiveCoords n p) ↔
      p i = true ∧ p j = true ∧ i.val < j.val := by
  have hpw_range : (List.finRange n).Pairwise (fun a b => a.val < b.val) := by
    refine List.pairwise_iff_getElem.mpr ?_
    intro a b ha hb hab
    simpa [List.getElem_finRange] using hab
  have hpw_filt : (maskActiveCoords n p).Pairwise (fun a b => a.val < b.val) :=
    hpw_range.filter p
  simpa [mem_maskActiveCoords] using mem_orderedPairs_pairwise (maskActiveCoords n p) hpw_filt i j

private theorem list_exists_of_all_eq_false {α : Type} :
    ∀ (l : List α) (f : α → Bool), l.all f = false → ∃ a ∈ l, f a = false
  | [], _, h => by simp at h
  | a :: as, f, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff] at h
    rcases h with ha | has
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rcases list_exists_of_all_eq_false as f has with ⟨b, hb, hbf⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hbf⟩

/-- Nonempty-fold support guard `Q_J`: `ν_supp(x_{j_0}) ∧ ⋀_{j ∈ rest} (β(x_{j_0}, x_j) ∧ β(x_j, x_{j_0}))`. -/
def maskQ {n : Nat} (j0 : Fin n) (rest : List (Fin n)) : Term n :=
  Term.meet1 (nuSupp (.var j0))
    (rest.flatMap fun j => [betaGate (.var j0) (.var j), betaGate (.var j) (.var j0)])

def maskQOfPart {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) : Term n :=
  let j0 := p.repCoord ⟨0, p.hb_pos⟩
  let rest := (maskActiveCoords n inJ).filter (fun j => !(finBeq j j0))
  maskQ j0 rest

private theorem mem_j0_cons_rest {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ)
    (j : Fin n) :
    j ∈ p.repCoord ⟨0, p.hb_pos⟩ :: (maskActiveCoords n inJ).filter (fun r => !(finBeq r (p.repCoord ⟨0, p.hb_pos⟩))) ↔
      inJ j = true := by
  let j0 := p.repCoord ⟨0, p.hb_pos⟩
  rw [List.mem_cons, List.mem_filter, mem_maskActiveCoords]
  constructor
  · rintro (rfl | ⟨hj, _⟩)
    · exact p.rep_inJ ⟨0, p.hb_pos⟩
    · exact hj
  · intro hj
    by_cases h : j = j0
    · exact Or.inl h
    · exact Or.inr ⟨hj, by rw [Bool.not_eq_true', finBeq_false_iff]; exact h⟩

section MaskQEval
variable {k n : Nat} (x : Fin n → M k)

theorem eval_maskQ_all_anf (j0 : Fin n) (rest : List (Fin n))
    (hall : ∀ j ∈ j0 :: rest, isAnf (x j) = true) :
    (maskQ j0 rest).eval x = .top := by
  apply Term.eval_meet1_eq_top
  · exact eval_nuSupp_of_anf x (hall j0 List.mem_cons_self)
  · intro u hu
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with ⟨j, hj, rfl | rfl⟩
    · exact eval_betaGate_anf_anf x (hall j0 List.mem_cons_self) (hall j (List.mem_cons_of_mem _ hj))
    · exact eval_betaGate_anf_anf x (hall j (List.mem_cons_of_mem _ hj)) (hall j0 List.mem_cons_self)

theorem eval_maskQ_all_e (j0 : Fin n) (rest : List (Fin n))
    (hall : ∀ j ∈ j0 :: rest, x j = .e) :
    (maskQ j0 rest).eval x = .e := by
  apply Term.eval_meet1_eq_e_of_all_e
  intro u hu
  simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | ⟨j, hj, rfl | rfl⟩
  · exact eval_nuSupp_of_e x (hall j0 List.mem_cons_self)
  · exact eval_betaGate_ee x (hall j0 List.mem_cons_self) (hall j (List.mem_cons_of_mem _ hj))
  · exact eval_betaGate_ee x (hall j (List.mem_cons_of_mem _ hj)) (hall j0 List.mem_cons_self)

theorem eval_maskQ_mixed (hxR : Term.isRVec x) (j0 : Fin n) (rest : List (Fin n))
    (he : ∃ j ∈ j0 :: rest, x j = .e) (ha : ∃ j' ∈ j0 :: rest, isAnf (x j') = true) :
    (maskQ j0 rest).eval x = .bot := by
  apply Term.eval_meet1_eq_bot
  rcases (M.isR_iff (x j0)).mp (hxR j0) with h0e | h0a
  · rcases ha with ⟨j', hj', hja⟩
    rcases List.mem_cons.mp hj' with rfl | hj'_rest
    · simp [h0e, isAnf] at hja
    · right
      refine ⟨betaGate (.var j') (.var j0), ?_, eval_betaGate_anf_e x hja h0e⟩
      exact List.mem_flatMap.mpr ⟨j', hj'_rest, List.mem_cons_of_mem _ List.mem_cons_self⟩
  · rcases he with ⟨j, hj, hje⟩
    rcases List.mem_cons.mp hj with rfl | hj_rest
    · simp [hje, isAnf] at h0a
    · right
      refine ⟨betaGate (.var j0) (.var j), ?_, eval_betaGate_anf_e x h0a hje⟩
      exact List.mem_flatMap.mpr ⟨j, hj_rest, List.mem_cons_self⟩

theorem eval_maskQOfPart_all_anf {inJ : Fin n → Bool} (p : CanonPart n k inJ)
    (hall : ∀ j, inJ j = true → isAnf (x j) = true) :
    (maskQOfPart p).eval x = .top :=
  eval_maskQ_all_anf x _ _ (fun j hj => hall j ((mem_j0_cons_rest p j).mp hj))

theorem eval_maskQOfPart_all_e {inJ : Fin n → Bool} (p : CanonPart n k inJ)
    (hall : ∀ j, inJ j = true → x j = .e) :
    (maskQOfPart p).eval x = .e :=
  eval_maskQ_all_e x _ _ (fun j hj => hall j ((mem_j0_cons_rest p j).mp hj))

theorem eval_maskQOfPart_mixed (hxR : Term.isRVec x) {inJ : Fin n → Bool} (p : CanonPart n k inJ)
    (he : ∃ j, inJ j = true ∧ x j = .e) (ha : ∃ j', inJ j' = true ∧ isAnf (x j') = true) :
    (maskQOfPart p).eval x = .bot := by
  rcases he with ⟨j, hj, hje⟩
  rcases ha with ⟨j', hj', hja⟩
  exact eval_maskQ_mixed x hxR _ _
    ⟨j, (mem_j0_cons_rest p j).mpr hj, hje⟩
    ⟨j', (mem_j0_cons_rest p j').mpr hj', hja⟩

end MaskQEval

/-! ### Branch Constructors (`branchEven`, `branchGap`) & Full Zero-Leakage -/

def partDets {n k : Nat} {inJ : Fin n → Bool} (p : CanonPart n k inJ) : List (Term n) :=
  (orderedPairs (maskActiveCoords n inJ)).map fun (i, j) =>
    detPair (p.pairType i j) (.var i) (.var j)

def gapAlphaChecks {n k : Nat} (g : GapDesc n k) : List (Term n) :=
  let j0 := g.repCoord ⟨0, g.part.hb_pos⟩
  (maskActiveCoords n g.inB).map fun i => alphaGate (.var i) (.var j0)

def zeroOnBChecks {n k : Nat} (g : GapDesc n k) : List (Term n) :=
  (maskActiveCoords n g.inB).map fun i => Term.meet (.var i) (Term.P (.var i))

def deltaEven {n k : Nat} (σ : EvenDesc n k) : Term n :=
  Term.meet1 (maskQOfPart σ) (partDets σ)

def deltaGap {n k : Nat} (g : GapDesc n k) : Term n :=
  Term.meet1 (maskQOfPart g.part) (gapAlphaChecks g ++ partDets g.part)

def signedVar {n : Nat} (i : Fin n) (s : Bool) : Term n :=
  if s then Term.P (.var i) else .var i

def branchEven {n k : Nat} (σ : EvenDesc n k) (d : Fin σ.b × Bool) : Term n :=
  Term.meet (signedVar (σ.repCoord d.1) d.2) (deltaEven σ)

def branchGap {n k : Nat} (g : GapDesc n k) : Option (Fin g.part.b × Bool) → Term n
  | none =>
    Term.meet1 (maskQOfPart g.part) (gapAlphaChecks g ++ partDets g.part ++ zeroOnBChecks g)
  | some (c, s) =>
    Term.meet (signedVar (g.repCoord c) s) (deltaGap g)

section BranchEval
variable {k n : Nat} (x : Fin n → M k)

private theorem eval_signedVar {r : Fin n} {s : Bool} :
    (signedVar r s).eval x = (if s then M.P (x r) else x r) := by
  cases s <;> simp [signedVar, Term.eval]

theorem eval_partDets_match {inJ : Fin n → Bool} (p : CanonPart n k inJ)
    (hx : InPart p x) :
    ∀ u ∈ partDets p, u.eval x = .top := by
  intro u hu
  simp only [partDets, List.mem_map] at hu
  rcases hu with ⟨⟨i, j⟩, hij, rfl⟩
  rcases (mem_orderedPairs_maskActiveCoords inJ).mp hij with ⟨hi, hj, _⟩
  have hxi_anf : isAnf (x i) = true := (hx.2.1 i).mp hi
  have hxj_anf : isAnf (x j) = true := (hx.2.1 j).mp hj
  apply eval_detPair_of_match x (p.pairType i j) (u := .var i) (v := .var j) hxi_anf hxj_anf
  -- Show `matchPair (p.pairType i j) (x i) (x j) = true` directly from `hx : InPart p x`.
  cases hxi : x i with
  | bot | top | e => simp [hxi, isAnf] at hxi_anf
  | atom oi si =>
    cases hxj : x j with
    | bot | top | e => simp [hxj, isAnf] at hxj_anf
    | atom oj sj =>
      have hrel := hx.2.2 i j hi hj oi oj si sj hxi hxj
      simp only [CanonPart.pairType, Term.eval, hxi, hxj, matchPair]
      by_cases hblk : p.blk i = p.blk j
      · have hoa : oi = oj := hrel.1.mp hblk
        have hsgn := hrel.2 hblk
        by_cases hsb : p.sgn i = p.sgn j
        · have hss : si = sj := by
            revert hsgn; rw [hsb]
            cases p.sgn j <;> cases si <;> cases sj <;> simp
          simp only [hblk, ite_true, hsb, Bool.and_eq_true, finBeq_true_iff, bool_beq_true_iff]
          exact ⟨hoa, hss⟩
        · have hss : si ≠ sj := by
            revert hsgn hsb
            cases p.sgn i <;> cases p.sgn j <;> cases si <;> cases sj <;> simp
          simp only [hblk, ite_true, hsb, ite_false, Bool.and_eq_true, finBeq_true_iff,
            bool_bne_true_iff]
          exact ⟨hoa, hss⟩
      · simp only [hblk, ite_false, Bool.not_eq_true', finBeq_false_iff]
        exact fun heq => hblk (hrel.1.mpr heq)

theorem eval_partDets_all_e {inJ : Fin n → Bool} (p : CanonPart n k inJ)
    (he : ∀ j, inJ j = true → x j = .e) :
    ∀ u ∈ partDets p, u.eval x = .e := by
  intro u hu
  simp only [partDets, List.mem_map] at hu
  rcases hu with ⟨⟨i, j⟩, hij, rfl⟩
  rcases (mem_orderedPairs_maskActiveCoords inJ).mp hij with ⟨hi, hj, _⟩
  exact eval_detPair_ee x (p.pairType i j) (he i hi) (he j hj)

theorem eval_branchEven_allE (σ : EvenDesc n k) (d : Fin σ.b × Bool) (hx : Term.isAllE x) :
    (branchEven σ d).eval x = .e := by
  have he : (deltaEven σ).eval x = .e := by
    apply Term.eval_meet1_eq_e_of_all_e
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hmem
    · exact eval_maskQOfPart_all_e x σ (fun j _ => hx j)
    · exact eval_partDets_all_e x σ (fun j _ => hx j) u hmem
  have hl : (signedVar (σ.repCoord d.1) d.2).eval x = .e := by
    rw [eval_signedVar, hx (σ.repCoord d.1)]
    cases d.2 <;> rfl
  simp [branchEven, Term.eval, hl, he, M.meet]

theorem eval_branchEven_own (σ : EvenDesc n k) (d : Fin σ.b × Bool) (hx : InEven σ x) :
    (branchEven σ d).eval x = evalEvenDatum x σ d := by
  have hd : (deltaEven σ).eval x = .top := by
    apply Term.eval_meet1_eq_top
    · exact eval_maskQOfPart_all_anf x σ (fun j _ => (hx.2.1 j).mp rfl)
    · exact eval_partDets_match x σ hx
  simp [branchEven, Term.eval, eval_signedVar, hd, M.meet_top, evalEvenDatum]

theorem eval_branchEven_other_even (σ σ' : EvenDesc n k) (d : Fin σ.b × Bool)
    (hx : InEven σ' x) (hne : ¬ InPart σ x) :
    (branchEven σ d).eval x = .bot := by
  -- Constructively locate a mismatching ordered pair in `partDets σ` since `InEven σ' x` is all-`A_nf`.
  let pairs := orderedPairs (maskActiveCoords n (fun _ => true))
  have hall_false : pairs.all (fun ij => matchPair (σ.pairType ij.1 ij.2) (x ij.1) (x ij.2)) = false := by
    cases h : pairs.all (fun ij => matchPair (σ.pairType ij.1 ij.2) (x ij.1) (x ij.2))
    · rfl
    · exfalso
      apply hne
      apply inPart_of_matchPair σ x hx.1 (fun i => by
        simp only [true_iff]
        exact (hx.2.1 i).mp rfl)
      intro i j hij _ _
      have hmem : (i, j) ∈ pairs :=
        (mem_orderedPairs_maskActiveCoords (fun _ => true)).mpr ⟨rfl, rfl, hij⟩
      exact List.all_eq_true.mp h (i, j) hmem
  obtain ⟨⟨i, j⟩, hmem_ij, hbad⟩ := list_exists_of_all_eq_false pairs _ hall_false
  have hmem_det : detPair (σ.pairType i j) (.var i) (.var j) ∈ partDets σ :=
    List.mem_map.mpr ⟨(i, j), hmem_ij, rfl⟩
  have hij_cond := (mem_orderedPairs_maskActiveCoords (fun _ => true)).mp hmem_ij
  have hxi : isAnf (x i) = true := (hx.2.1 i).mp rfl
  have hxj : isAnf (x j) = true := (hx.2.1 j).mp rfl
  have hdet_bot : (detPair (σ.pairType i j) (.var i) (.var j)).eval x = .bot :=
    eval_detPair_of_mismatch x (σ.pairType i j) hxi hxj hbad
  have hd_bot : (deltaEven σ).eval x = .bot :=
    Term.eval_meet1_eq_bot x _ _ (Or.inr ⟨_, hmem_det, hdet_bot⟩)
  simp [branchEven, Term.eval, hd_bot, M.meet_bot]

theorem eval_branchEven_on_gap (σ : EvenDesc n k) (d : Fin σ.b × Bool)
    (g : GapDesc n k) (hx : InGap g x) :
    (branchEven σ d).eval x = .bot := by
  have he : ∃ j, (fun _ : Fin n => true) j = true ∧ x j = .e := by
    rcases g.hasB with ⟨i, hi⟩
    have hnot : isAnf (x i) = false := by
      cases hanf : isAnf (x i)
      · rfl
      · have := (hx.2.1 i).mpr hanf
        simp [hi] at this
    rcases (M.isR_iff (x i)).mp (hx.1 i) with hxe | hxa
    · exact ⟨i, rfl, hxe⟩
    · simp [hxa] at hnot
  have ha : ∃ j', (fun _ : Fin n => true) j' = true ∧ isAnf (x j') = true := by
    rcases g.hasJ with ⟨j, hj⟩
    have hjj : !(listGetBool g.mask j.val) = true := by simp [hj]
    exact ⟨j, rfl, (hx.2.1 j).mp hjj⟩
  have hq_bot : (maskQOfPart σ).eval x = .bot :=
    eval_maskQOfPart_mixed x hx.1 σ he ha
  have hd_bot : (deltaEven σ).eval x = .bot :=
    Term.eval_meet1_eq_bot x _ _ (Or.inl hq_bot)
  simp [branchEven, Term.eval, hd_bot, M.meet_bot]

theorem eval_branchGap_allE (g : GapDesc n k) (d : Option (Fin g.part.b × Bool))
    (hx : Term.isAllE x) :
    (branchGap g d).eval x = .e := by
  have hα : ∀ u ∈ gapAlphaChecks g, u.eval x = .e := by
    intro u hu
    simp only [gapAlphaChecks, List.mem_map] at hu
    rcases hu with ⟨i, _, rfl⟩
    exact eval_alphaGate_ee x (hx i) (hx _)
  have hd : ∀ u ∈ partDets g.part, u.eval x = .e :=
    eval_partDets_all_e x g.part (fun j _ => hx j)
  have hq : (maskQOfPart g.part).eval x = .e :=
    eval_maskQOfPart_all_e x g.part (fun j _ => hx j)
  cases d with
  | none =>
    apply Term.eval_meet1_eq_e_of_all_e
    intro u hu
    simp only [List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | (hmem | hmem) | hmem
    · exact hq
    · exact hα u hmem
    · exact hd u hmem
    · simp only [zeroOnBChecks, List.mem_map] at hmem
      rcases hmem with ⟨i, _, rfl⟩
      simp [Term.eval, hx i, M.P, M.meet]
  | some cs =>
    have hδ : (deltaGap g).eval x = .e := by
      apply Term.eval_meet1_eq_e_of_all_e
      intro u hu
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | hmem | hmem
      · exact hq
      · exact hα u hmem
      · exact hd u hmem
    have hl : (signedVar (g.repCoord cs.1) cs.2).eval x = .e := by
      rw [eval_signedVar, hx (g.repCoord cs.1)]
      cases cs.2 <;> rfl
    simp [branchGap, Term.eval, hl, hδ, M.meet]

theorem eval_branchGap_own (g : GapDesc n k) (d : Option (Fin g.part.b × Bool))
    (hx : InGap g x) :
    (branchGap g d).eval x = evalGapDatum x g d := by
  have g_B_e : ∀ i : Fin n, g.inB i = true → x i = .e := by
    intro i hi
    have hnot : isAnf (x i) = false := by
      cases hanf : isAnf (x i)
      · rfl
      · have := (hx.2.1 i).mpr hanf
        simp only [GapDesc.inB] at hi
        simp [hi] at this
    rcases (M.isR_iff (x i)).mp (hx.1 i) with hxe | hxa
    · exact hxe
    · simp [hxa] at hnot
  have hq : (maskQOfPart g.part).eval x = .top :=
    eval_maskQOfPart_all_anf x g.part (fun j hj => (hx.2.1 j).mp hj)
  have hα : ∀ u ∈ gapAlphaChecks g, u.eval x = .top := by
    intro u hu
    simp only [gapAlphaChecks, List.mem_map, mem_maskActiveCoords] at hu
    rcases hu with ⟨i, hi, rfl⟩
    have hj0 : isAnf (x (g.repCoord ⟨0, g.part.hb_pos⟩)) = true :=
      (hx.2.1 _).mp (g.part.rep_inJ ⟨0, g.part.hb_pos⟩)
    exact eval_alphaGate_e_anf x (g_B_e i hi) hj0
  have hd : ∀ u ∈ partDets g.part, u.eval x = .top :=
    eval_partDets_match x g.part hx
  cases d with
  | none =>
    simp only [branchGap, evalGapDatum]
    apply Term.eval_meet1_eq_of_top_or x .e
    · intro u hu
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | (hmem | hmem) | hmem
      · exact Or.inl hq
      · exact Or.inl (hα u hmem)
      · exact Or.inl (hd u hmem)
      · right
        simp only [zeroOnBChecks, List.mem_map, mem_maskActiveCoords] at hmem
        rcases hmem with ⟨i, hi, rfl⟩
        simp [Term.eval, g_B_e i hi, M.P, M.meet]
    · rcases g.hasB with ⟨i0, hi0⟩
      refine ⟨Term.meet (.var i0) (Term.P (.var i0)), ?_, ?_⟩
      · apply List.mem_cons_of_mem
        apply List.mem_append.mpr; right
        exact List.mem_map.mpr ⟨i0, mem_maskActiveCoords.mpr hi0, rfl⟩
      · simp [Term.eval, g_B_e i0 hi0, M.P, M.meet]
  | some cs =>
    have hδ : (deltaGap g).eval x = .top := by
      apply Term.eval_meet1_eq_top
      · exact hq
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hα u h1
        · exact hd u h2
    simp [branchGap, Term.eval, eval_signedVar, hδ, M.meet_top, evalGapDatum]

theorem eval_branchGap_on_even (g : GapDesc n k) (d : Option (Fin g.part.b × Bool))
    (σ : EvenDesc n k) (hx : InEven σ x) :
    (branchGap g d).eval x = .bot := by
  have hj0 : isAnf (x (g.repCoord ⟨0, g.part.hb_pos⟩)) = true := (hx.2.1 _).mp rfl
  rcases g.hasB with ⟨i0, hi0⟩
  have hi0_anf : isAnf (x i0) = true := (hx.2.1 i0).mp rfl
  have hα_mem : alphaGate (.var i0) (.var (g.repCoord ⟨0, g.part.hb_pos⟩)) ∈ gapAlphaChecks g :=
    List.mem_map.mpr ⟨i0, mem_maskActiveCoords.mpr hi0, rfl⟩
  have hα_bot : (alphaGate (.var i0) (.var (g.repCoord ⟨0, g.part.hb_pos⟩))).eval x = .bot :=
    eval_alphaGate_anf_anf x hi0_anf hj0
  cases d with
  | none =>
    apply Term.eval_meet1_eq_bot
    right
    refine ⟨_, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hα_mem))), hα_bot⟩
  | some _ =>
    have hδ_bot : (deltaGap g).eval x = .bot :=
      Term.eval_meet1_eq_bot x _ _ (Or.inr ⟨_, List.mem_append.mpr (Or.inl hα_mem), hα_bot⟩)
    simp [branchGap, Term.eval, hδ_bot, M.meet_bot]

/-! ### Explicit 5-Case Overlap Zero-Leakage (`B_g` vs `B_h`) -/

private theorem gap_inB_e {g : GapDesc n k} {x : Fin n → M k} (hx : InGap g x)
    {i : Fin n} (hi : g.inB i = true) : x i = .e := by
  have hnot : isAnf (x i) = false := by
    cases hanf : isAnf (x i)
    · rfl
    · have := (hx.2.1 i).mpr hanf
      simp only [GapDesc.inB] at hi
      simp [hi] at this
  rcases (M.isR_iff (x i)).mp (hx.1 i) with hxe | hxa
  · exact hxe
  · simp [hxa] at hnot

private theorem gap_inJ_anf {g : GapDesc n k} {x : Fin n → M k} (hx : InGap g x)
    {j : Fin n} (hj : g.inB j = false) : isAnf (x j) = true :=
  (hx.2.1 j).mp (by simp only [GapDesc.inB] at hj; simp [hj])

/-- **Overlap Case 1**: same `e`-block (`g.inB = h.inB`), distinct partition `¬ InPart g.part x`. -/
theorem eval_branchGap_overlap_case1 (g h : GapDesc n k) (d : Option (Fin g.part.b × Bool))
    (hx : InGap h x) (hsame : ∀ i, g.inB i = h.inB i) (hne : ¬ InPart g.part x) :
    (branchGap g d).eval x = .bot := by
  let inJ : Fin n → Bool := fun i => !(listGetBool g.mask i.val)
  let pairs := orderedPairs (maskActiveCoords n inJ)
  have hJ_equiv : ∀ i, inJ i = true ↔ isAnf (x i) = true := by
    intro i
    have h1 := hx.2.1 i
    have h2 := hsame i
    simp only [GapDesc.inB] at h2
    simpa [inJ, h2] using h1
  have hall_false : pairs.all (fun ij => matchPair (g.part.pairType ij.1 ij.2) (x ij.1) (x ij.2)) = false := by
    cases h_all : pairs.all (fun ij => matchPair (g.part.pairType ij.1 ij.2) (x ij.1) (x ij.2))
    · rfl
    · exfalso
      apply hne
      apply inPart_of_matchPair g.part x hx.1 hJ_equiv
      intro i j hij hi hj
      have hmem : (i, j) ∈ pairs :=
        (mem_orderedPairs_maskActiveCoords inJ).mpr ⟨hi, hj, hij⟩
      exact List.all_eq_true.mp h_all (i, j) hmem
  obtain ⟨⟨i, j⟩, hmem_ij, hbad⟩ := list_exists_of_all_eq_false pairs _ hall_false
  have hmem_det : detPair (g.part.pairType i j) (.var i) (.var j) ∈ partDets g.part :=
    List.mem_map.mpr ⟨(i, j), hmem_ij, rfl⟩
  have hij_cond := (mem_orderedPairs_maskActiveCoords inJ).mp hmem_ij
  have hxi : isAnf (x i) = true := (hJ_equiv i).mp hij_cond.1
  have hxj : isAnf (x j) = true := (hJ_equiv j).mp hij_cond.2.1
  have hdet_bot : (detPair (g.part.pairType i j) (.var i) (.var j)).eval x = .bot :=
    eval_detPair_of_mismatch x (g.part.pairType i j) hxi hxj hbad
  cases d with
  | none =>
    apply Term.eval_meet1_eq_bot
    right
    refine ⟨_, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hmem_det))), hdet_bot⟩
  | some _ =>
    have hδ_bot : (deltaGap g).eval x = .bot :=
      Term.eval_meet1_eq_bot x _ _ (Or.inr ⟨_, List.mem_append.mpr (Or.inr hmem_det), hdet_bot⟩)
    simp [branchGap, Term.eval, hδ_bot, M.meet_bot]

/-- **Overlap Case 2a**: `B_h \ B_g ≠ ∅` and `¬ Covers g h`, so `J_g` is mixed on `h` (`Q_{J_g} = ⊥`). -/
theorem eval_branchGap_overlap_case2a (g h : GapDesc n k) (d : Option (Fin g.part.b × Bool))
    (hx : InGap h x)
    (he : ∃ j1, g.inB j1 = false ∧ h.inB j1 = true)
    (ha : ∃ j2, g.inB j2 = false ∧ h.inB j2 = false) :
    (branchGap g d).eval x = .bot := by
  rcases he with ⟨j1, hj1g, hj1h⟩
  rcases ha with ⟨j2, hj2g, hj2h⟩
  have hj1g' : !(listGetBool g.mask j1.val) = true := by simp only [GapDesc.inB] at hj1g; simp [hj1g]
  have hj2g' : !(listGetBool g.mask j2.val) = true := by simp only [GapDesc.inB] at hj2g; simp [hj2g]
  have hq_bot : (maskQOfPart g.part).eval x = .bot :=
    eval_maskQOfPart_mixed x hx.1 g.part
      ⟨j1, hj1g', gap_inB_e hx hj1h⟩
      ⟨j2, hj2g', gap_inJ_anf hx hj2h⟩
  cases d with
  | none => exact Term.eval_meet1_eq_bot x _ _ (Or.inl hq_bot)
  | some _ =>
    have hδ_bot : (deltaGap g).eval x = .bot := Term.eval_meet1_eq_bot x _ _ (Or.inl hq_bot)
    simp [branchGap, Term.eval, hδ_bot, M.meet_bot]

/-- **Overlap Case 2b**: `B_h ⊊ B_g` (`J_g ⊊ J_h`), so `∃ i ∈ B_g \ B_h`, giving `α(x_i, x_{j_0}) = ⊥`. -/
theorem eval_branchGap_overlap_case2b (g h : GapDesc n k) (d : Option (Fin g.part.b × Bool))
    (hx : InGap h x)
    (hsub : ∀ j, g.inB j = false → h.inB j = false)
    (hproper : ∃ i, g.inB i = true ∧ h.inB i = false) :
    (branchGap g d).eval x = .bot := by
  let j0 := g.repCoord ⟨0, g.part.hb_pos⟩
  have hj0g : g.inB j0 = false := by
    have hj : !(listGetBool g.mask j0.val) = true := g.part.rep_inJ ⟨0, g.part.hb_pos⟩
    simp only [GapDesc.inB]
    cases hm : listGetBool g.mask j0.val <;> simp_all
  have hj0h : h.inB j0 = false := hsub j0 hj0g
  have hj0_anf : isAnf (x j0) = true := gap_inJ_anf hx hj0h
  rcases hproper with ⟨i, hig, hih⟩
  have hi_anf : isAnf (x i) = true := gap_inJ_anf hx hih
  have hα_mem : alphaGate (.var i) (.var j0) ∈ gapAlphaChecks g :=
    List.mem_map.mpr ⟨i, mem_maskActiveCoords.mpr hig, rfl⟩
  have hα_bot : (alphaGate (.var i) (.var j0)).eval x = .bot :=
    eval_alphaGate_anf_anf x hi_anf hj0_anf
  cases d with
  | none =>
    apply Term.eval_meet1_eq_bot
    right
    refine ⟨_, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hα_mem))), hα_bot⟩
  | some _ =>
    have hδ_bot : (deltaGap g).eval x = .bot :=
      Term.eval_meet1_eq_bot x _ _ (Or.inr ⟨_, List.mem_append.mpr (Or.inl hα_mem), hα_bot⟩)
    simp [branchGap, Term.eval, hδ_bot, M.meet_bot]

/-- **Overlap Case 3a**: `Covers g h` (`B_g ∪ B_h = [n]`) with inactive `g` (`p.gap g = none`),
so `zeroOnBChecks` kills `branchGap g none` to `⊥` via `x_i ∧ P x_i = ⊥` for `i ∈ J_h ⊆ B_g`. -/
theorem eval_branchGap_overlap_case3a (g h : GapDesc n k)
    (hx : InGap h x) (hcov : Covers g.inB h.inB) :
    (branchGap g none).eval x = .bot := by
  rcases h.hasJ with ⟨i, hih⟩
  have hig : g.inB i = true := by
    rcases hcov i with h1 | h2
    · exact h1
    · simp only [GapDesc.inB] at h2; rw [hih] at h2; contradiction
  have hi_anf : isAnf (x i) = true := gap_inJ_anf hx hih
  have hmem : Term.meet (.var i) (Term.P (.var i)) ∈ zeroOnBChecks g :=
    List.mem_map.mpr ⟨i, mem_maskActiveCoords.mpr hig, rfl⟩
  have hbot : (Term.meet (.var i) (Term.P (.var i))).eval x = .bot := by
    cases hxi : x i with
    | bot | top | e => simp [hxi, isAnf] at hi_anf
    | atom o s =>
      simp only [Term.eval, hxi, M.P]
      cases s <;> simp [M.meet]
  apply Term.eval_meet1_eq_bot
  right
  exact ⟨_, List.mem_append.mpr (Or.inr hmem), hbot⟩

/-- **Overlap Case 3b**: `Covers g h` (`B_g ∪ B_h = [n]`) with active `g` (`p.gap g = some cs`),
evaluating cleanly to `.e` (compatible with `p.gap h = none` enforced by Constraint 4). -/
theorem eval_branchGap_overlap_case3b (g h : GapDesc n k) (cs : Fin g.part.b × Bool)
    (hx : InGap h x) (hcov : Covers g.inB h.inB) :
    (branchGap g (some cs)).eval x = .e := by
  have g_J_e : ∀ j, !(listGetBool g.mask j.val) = true → x j = .e := by
    intro j hj
    have hjg : g.inB j = false := by
      simp only [GapDesc.inB]; cases hm : listGetBool g.mask j.val <;> simp_all
    rcases hcov j with h1 | h2
    · rw [hjg] at h1; contradiction
    · exact gap_inB_e hx h2
  have hδ : (deltaGap g).eval x = .e := by
    apply Term.eval_meet1_eq_e_of_all_e
    intro u hu
    simp only [List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hα | hd
    · exact eval_maskQOfPart_all_e x g.part g_J_e
    · simp only [gapAlphaChecks, List.mem_map, mem_maskActiveCoords] at hα
      rcases hα with ⟨i, _, rfl⟩
      have hj0e : x (g.repCoord ⟨0, g.part.hb_pos⟩) = .e :=
        g_J_e _ (g.part.rep_inJ ⟨0, g.part.hb_pos⟩)
      rcases (M.isR_iff (x i)).mp (hx.1 i) with hie | hia
      · exact eval_alphaGate_ee x hie hj0e
      · exact eval_alphaGate_anf_e x hia hj0e
    · exact eval_partDets_all_e x g.part g_J_e u hd
  have hl : (signedVar (g.repCoord cs.1) cs.2).eval x = .e := by
    rw [eval_signedVar, g_J_e (g.repCoord cs.1) (g.part.rep_inJ cs.1)]
    cases cs.2 <;> rfl
  simp [branchGap, Term.eval, hl, hδ, M.meet]

end BranchEval

end OddCarrier
