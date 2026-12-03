import OMAStatements.S_arxiv_1911_11038

/-!
# Proof of arXiv:1911.11038 (Nicklasson, Conjecture B.1 / Conjecture 3.4)

Among strict partitions `large ⊆ {1, ..., N}` of sum `v` with `N.choose 2 ≤ v ≤ (N + 1).choose 2`,
the number of strict subpartitions `subpartitionCount N large` is minimized by one of the two
extremal shapes: either `{1, ..., N} \ {m}` (where `m = (N + 1).choose 2 - v ≤ N`) or
`{j, ..., N} ∪ ({k} if k > 0 else ∅)` corresponding to the reverse-lex complement `prefComp r d`.

## Proof outline
1. **Complement reformulation**: Passing to complements `C = {1, ..., N} \ large` (of sum `m ≤ N`)
   and `D = {1, ..., N} \ μ`, the subpartition condition becomes suffix dominance
   `∀ x ∈ {1, ..., N}, |C ∩ [x, N]| ≤ |D ∩ [x, N]|`, and
   `subpartitionCount N large + E N C = 2 ^ N`, where `E N C` counts subsets `D ⊆ {1, ..., N}`
   failing suffix dominance. We have `E N {m} = 2 ^ (m - 1)` and `N.choose (r - 1) ≤ E N (prefComp r d)`.
2. **Maximal-failure decomposition**: Grouping excluded subsets `D` by the largest index `j` where
   `|D ∩ [c_j, N]| ≤ |C| - 1 - j` yields the upper bound
   `E N C ≤ 2^(c_{r-1} - 1) + ∑_{j < r-1} 2^(c_j - 1) * (N + 1 - c_{j+1}).choose (r - 1 - j)`.
3. **Half 1 (`|C| = r_max(m)`)**: Writing `m = tri r + d` (`0 ≤ d ≤ r`) and `t = r - d`, every
   `r`-element set `C` of sum `m` contains `{1, ..., t}`. Splitting `D = D₁ ∪ (D₂ + t)` and
   comparing against `prefComp r d` reduces `E N C ≤ E N (prefComp r d)` via the maximal-failure
   bound and Vandermonde's identity to a `B`-free binomial inequality `F_Bfree d t M ≤ (M - 1).choose (d - 1)`,
   which decreases in `M` and holds at `M_min = r(r-1)/2 + 2d` by a finite check for `r ≤ 14` and
   a uniform Hockey-stick / geometric-sum bound for `r ≥ 15`.
4. **Half 2 (`2 ≤ |C| < r_max(m)`)**: Setting `R = r_max(m) - 1 ≥ 2`, the case `max C = m - 1`
   forces `C = {1, m - 1}` and is handled directly; when `max C ≤ m - 2`, each term of the
   maximal-failure bound is bounded against `max (2^(m-1)) (N.choose R)` by raising to the `R`-th
   power in `ℕ`, using finite integer weights for `R ≤ 10` (`6 ≤ m ≤ 65`) and a uniform pure-`ℕ`
   bound derived from `(R + 1)^R ≤ 3 * R^R` and `3^5 ≤ 2^8` for `R ≥ 11`.
-/

namespace OMA.P_arxiv_1911_11038

open Finset

/-! ### Part 1: Fast `chooseIter` and combinatorics of complement dominance -/

/-- Iterative linear-time binomial coefficient for kernel verification on small parameters. -/
def chooseIter (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseIter n k * (n - k) / (k + 1)

lemma chooseIter_eq (n k : ℕ) : chooseIter n k = n.choose k := by
  induction k with
  | zero => simp [chooseIter]
  | succ k ih =>
    simp only [chooseIter, ih]
    have h := Nat.choose_succ_right_eq n k
    rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- Local copy of the statement's subpartition predicate (definitionally equal). -/
def isSubpart (μ large : Finset ℕ) : Prop :=
  ∀ x ∈ μ, (μ.filter (fun y => x ≤ y)).card ≤ (large.filter (fun y => x ≤ y)).card

/-- Local copy of the statement's subpartition count (definitionally equal). -/
noncomputable def subpartCount (N : ℕ) (large : Finset ℕ) : ℕ :=
  {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧ isSubpart μ large}.ncard

/-- Local copy of the statement's partition predicate (definitionally equal). -/
def partOf (N v : ℕ) (large : Finset ℕ) : Prop :=
  large ⊆ Finset.Icc 1 N ∧ (∑ x ∈ large, x) = v

/-- Local copy of the statement's extremal shape predicate (definitionally equal). -/
def extremal (N : ℕ) (large : Finset ℕ) : Prop :=
  (∃ i ≤ N, large = (Finset.Icc 1 N).erase i) ∨
  (∃ j k : ℕ, 0 < j ∧ j ≤ N ∧ k < j ∧
    large = Finset.Icc j N ∪ (if k = 0 then ∅ else {k}))

/-- Suffix dominance on `{1, ..., N}`: every upper tail of `D` has at least as many elements as `C`. -/
def Dominates (N : ℕ) (D C : Finset ℕ) : Prop :=
  ∀ x ∈ Finset.Icc 1 N, (C.filter (fun y => x ≤ y)).card ≤ (D.filter (fun y => x ≤ y)).card

instance instDecidableDominates (N : ℕ) (D C : Finset ℕ) : Decidable (Dominates N D C) := by
  unfold Dominates
  infer_instance

/-- Subsets of `{1, ..., N}` failing suffix dominance against `C`. -/
def exclSet (N : ℕ) (C : Finset ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter (fun D => ¬ Dominates N D C)

/-- Subsets of `{1, ..., N}` satisfying suffix dominance against `C`. -/
def validSet (N : ℕ) (C : Finset ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter (fun D => Dominates N D C)

/-- Number of excluded subsets `D ⊆ {1, ..., N}`. -/
def E (N : ℕ) (C : Finset ℕ) : ℕ := (exclSet N C).card

lemma card_Icc_one (N : ℕ) : (Finset.Icc 1 N).card = N := by
  rw [Nat.card_Icc]; omega

lemma sum_Icc_one (N : ℕ) : ∑ x ∈ Finset.Icc 1 N, x = (N + 1).choose 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, sum_insert hmem, ih]
    have h1 : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1).choose 1 := by
      simpa [Nat.add_comm] using Nat.choose_succ_succ (n + 1) 1
    rw [h1, Nat.choose_one_right, Nat.add_comm]

lemma sum_compl_add {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    (∑ x ∈ A, x) + (∑ x ∈ Finset.Icc 1 N \ A, x) = (N + 1).choose 2 := by
  rw [Nat.add_comm, Finset.sum_sdiff hA, sum_Icc_one]

lemma filter_card_add_sdiff {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (x : ℕ) :
    (A.filter (fun y => x ≤ y)).card + ((Finset.Icc 1 N \ A).filter (fun y => x ≤ y)).card =
      ((Finset.Icc 1 N).filter (fun y => x ≤ y)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext y
    simp only [mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro (⟨hyA, hxy⟩ | ⟨⟨hyI, _⟩, hxy⟩)
      · exact ⟨hA hyA, hxy⟩
      · exact ⟨hyI, hxy⟩
    · rintro ⟨hyI, hxy⟩
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨hyA, hxy⟩
      · exact Or.inr ⟨⟨hyI, hyA⟩, hxy⟩
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [mem_filter, mem_sdiff] at hy1 hy2
    exact hy2.1.2 hy1.1

lemma isSubpart_iff_forall_Icc {N : ℕ} {μ large : Finset ℕ} (hμ : μ ⊆ Finset.Icc 1 N) :
    isSubpart μ large ↔
      ∀ x ∈ Finset.Icc 1 N,
        (μ.filter (fun y => x ≤ y)).card ≤ (large.filter (fun y => x ≤ y)).card := by
  constructor
  · intro h x _
    by_cases hne : (μ.filter (fun y => x ≤ y)).Nonempty
    · let y₀ := (μ.filter (fun y => x ≤ y)).min' hne
      have hy₀_mem : y₀ ∈ μ.filter (fun y => x ≤ y) := Finset.min'_mem _ hne
      have hy₀_μ : y₀ ∈ μ := (mem_filter.mp hy₀_mem).1
      have hxy₀ : x ≤ y₀ := (mem_filter.mp hy₀_mem).2
      have hμ_eq : μ.filter (fun y => x ≤ y) = μ.filter (fun y => y₀ ≤ y) := by
        ext z
        simp only [mem_filter]
        constructor
        · rintro ⟨hzμ, hxz⟩
          exact ⟨hzμ, Finset.min'_le _ _ (mem_filter.mpr ⟨hzμ, hxz⟩)⟩
        · rintro ⟨hzμ, hy₀z⟩
          exact ⟨hzμ, le_trans hxy₀ hy₀z⟩
      have hlg_sub : large.filter (fun y => y₀ ≤ y) ⊆ large.filter (fun y => x ≤ y) := by
        intro z hz
        simp only [mem_filter] at hz ⊢
        exact ⟨hz.1, le_trans hxy₀ hz.2⟩
      rw [hμ_eq]
      exact le_trans (h y₀ hy₀_μ) (Finset.card_le_card hlg_sub)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  · intro h x hx
    exact h x (hμ hx)

lemma isSubpart_iff_dominates {N : ℕ} {μ large : Finset ℕ}
    (hμ : μ ⊆ Finset.Icc 1 N) (hl : large ⊆ Finset.Icc 1 N) :
    isSubpart μ large ↔ Dominates N (Finset.Icc 1 N \ μ) (Finset.Icc 1 N \ large) := by
  rw [isSubpart_iff_forall_Icc hμ]
  unfold Dominates
  constructor <;> intro h x hx <;>
    have h1 := filter_card_add_sdiff hμ x <;>
    have h2 := filter_card_add_sdiff hl x <;>
    have hx' := h x hx <;> omega

lemma subpartCount_eq_validCard {N : ℕ} {large : Finset ℕ} (hl : large ⊆ Finset.Icc 1 N) :
    subpartCount N large = (validSet N (Finset.Icc 1 N \ large)).card := by
  classical
  unfold subpartCount
  let S : Finset (Finset ℕ) := (Finset.Icc 1 N).powerset.filter (fun μ => isSubpart μ large)
  have hset : {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧ isSubpart μ large} = (S : Set (Finset ℕ)) := by
    ext μ
    simp [S]
  rw [hset, Set.ncard_coe_finset]
  apply Finset.card_bij (fun μ _ => Finset.Icc 1 N \ μ)
  · intro μ hμ
    simp only [S, mem_filter, mem_powerset] at hμ
    simp only [validSet, mem_filter, mem_powerset]
    exact ⟨Finset.sdiff_subset, (isSubpart_iff_dominates hμ.1 hl).mp hμ.2⟩
  · intro μ₁ hμ₁ μ₂ hμ₂ heq
    simp only [S, mem_filter, mem_powerset] at hμ₁ hμ₂
    have h1 : Finset.Icc 1 N \ (Finset.Icc 1 N \ μ₁) = μ₁ := Finset.sdiff_sdiff_eq_self hμ₁.1
    have h2 : Finset.Icc 1 N \ (Finset.Icc 1 N \ μ₂) = μ₂ := Finset.sdiff_sdiff_eq_self hμ₂.1
    rw [← h1, ← h2, heq]
  · intro D hD
    simp only [validSet, mem_filter, mem_powerset] at hD
    refine ⟨Finset.Icc 1 N \ D, ?_, Finset.sdiff_sdiff_eq_self hD.1⟩
    simp only [S, mem_filter, mem_powerset]
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [isSubpart_iff_dominates Finset.sdiff_subset hl, Finset.sdiff_sdiff_eq_self hD.1]
    exact hD.2

lemma validCard_add_E (N : ℕ) (C : Finset ℕ) :
    (validSet N C).card + E N C = 2 ^ N := by
  unfold validSet E exclSet
  rw [Finset.card_filter_add_card_filter_not, Finset.card_powerset, card_Icc_one]

lemma subpartCount_le_iff_E_le {N : ℕ} {large₁ large₂ : Finset ℕ}
    (h1 : large₁ ⊆ Finset.Icc 1 N) (h2 : large₂ ⊆ Finset.Icc 1 N) :
    subpartCount N large₁ ≤ subpartCount N large₂ ↔
      E N (Finset.Icc 1 N \ large₂) ≤ E N (Finset.Icc 1 N \ large₁) := by
  rw [subpartCount_eq_validCard h1, subpartCount_eq_validCard h2]
  have ha := validCard_add_E N (Finset.Icc 1 N \ large₁)
  have hb := validCard_add_E N (Finset.Icc 1 N \ large₂)
  omega

lemma E_singleton {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    E N {m} = 2 ^ (m - 1) := by
  unfold E exclSet
  have hEq : (Finset.Icc 1 N).powerset.filter (fun D => ¬ Dominates N D {m}) =
      (Finset.Icc 1 (m - 1)).powerset := by
    ext D
    simp only [mem_filter, mem_powerset, Dominates, not_forall, not_le]
    constructor
    · rintro ⟨hDN, x, hxI, hlt⟩
      intro y hyD
      have hyI := hDN hyD
      simp only [mem_Icc] at hxI hyI ⊢
      refine ⟨hyI.1, ?_⟩
      by_contra hmy
      have hmy' : m ≤ y := by omega
      have hxm : x ≤ m := by
        by_contra hxm'
        have h0 : (({m} : Finset ℕ).filter (fun z => x ≤ z)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz; simp only [mem_singleton] at hz; omega
        omega
      have hD1 : 1 ≤ (D.filter (fun z => x ≤ z)).card :=
        Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨hyD, le_trans hxm hmy'⟩⟩
      have hC1 : (({m} : Finset ℕ).filter (fun z => x ≤ z)).card ≤ 1 := by
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      omega
    · intro hDm
      refine ⟨?_, m, mem_Icc.mpr ⟨hm1, hmN⟩, ?_⟩
      · intro y hy
        have := hDm hy
        simp only [mem_Icc] at this ⊢
        omega
      · have hD0 : (D.filter (fun z => m ≤ z)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz
          have := hDm hz
          simp only [mem_Icc] at this
          omega
        have hC1 : (({m} : Finset ℕ).filter (fun z => m ≤ z)).card = 1 := by
          rw [Finset.filter_true_of_mem (by intro z hz; simp only [mem_singleton] at hz; omega)]
          simp
        omega
  rw [hEq, Finset.card_powerset, card_Icc_one]

lemma choose_pred_le_E {N : ℕ} {C : Finset ℕ} (hN : 1 ≤ N) (hC : C ⊆ Finset.Icc 1 N)
    (hCne : 1 ≤ C.card) :
    N.choose (C.card - 1) ≤ E N C := by
  unfold E exclSet
  have hsub : (Finset.Icc 1 N).powersetCard (C.card - 1) ⊆
      (Finset.Icc 1 N).powerset.filter (fun D => ¬ Dominates N D C) := by
    intro D hD
    rw [mem_powersetCard] at hD
    rw [mem_filter, mem_powerset]
    refine ⟨hD.1, fun hdom => ?_⟩
    have h1 := hdom 1 (mem_Icc.mpr ⟨le_rfl, hN⟩)
    have hCf : C.filter (fun y => 1 ≤ y) = C := by
      rw [Finset.filter_true_of_mem]
      intro y hy; exact (mem_Icc.mp (hC hy)).1
    have hDf : D.filter (fun y => 1 ≤ y) = D := by
      rw [Finset.filter_true_of_mem]
      intro y hy; exact (mem_Icc.mp (hD.1 hy)).1
    rw [hCf, hDf, hD.2] at h1
    omega
  calc N.choose (C.card - 1)
      = ((Finset.Icc 1 N).powersetCard (C.card - 1)).card := by
        rw [Finset.card_powersetCard, card_Icc_one]
    _ ≤ _ := Finset.card_le_card hsub

/-! ### Maximal-index failure decomposition for `E N C` -/

lemma card_filter_ge_orderEmb {C : Finset ℕ} {r : ℕ} (hr : C.card = r) (j : Fin r) :
    (C.filter (fun y => C.orderEmbOfFin hr j ≤ y)).card = r - j.1 := by
  let e := C.orderEmbOfFin hr
  have hbij : (C.filter (fun y => e j ≤ y)).card =
      (Finset.univ.filter (fun i : Fin r => j ≤ i)).card := by
    symm
    apply Finset.card_bij (fun i _ => e i)
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨Finset.orderEmbOfFin_mem C hr i, e.monotone hi⟩
    · intro i₁ _ i₂ _ h
      exact e.injective h
    · intro y hy
      simp only [mem_filter] at hy
      have hyr : y ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hy.1
      rcases hyr with ⟨i, rfl⟩
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, e.le_iff_le.mp hy.2⟩, rfl⟩
  rw [hbij]
  have h2 : (Finset.univ.filter (fun i : Fin r => j ≤ i)).card = (Finset.Ico j.1 r).card := by
    apply Finset.card_bij (fun i _ => i.1)
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact mem_Ico.mpr ⟨hi, i.2⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      rw [mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩, mem_filter.mpr ⟨mem_univ _, hk.1⟩, rfl⟩
  rw [h2, Nat.card_Ico]

lemma not_dominates_exists_index {N : ℕ} {D C : Finset ℕ} {r : ℕ} (hr : C.card = r)
    (hnot : ¬ Dominates N D C) :
    ∃ j : Fin r, (D.filter (fun y => C.orderEmbOfFin hr j ≤ y)).card ≤ r - 1 - j.1 := by
  unfold Dominates at hnot
  push Not at hnot
  rcases hnot with ⟨x, _, hlt⟩
  have hne : (C.filter (fun y => x ≤ y)).Nonempty :=
    Finset.card_pos.mp (by omega)
  let c₀ := (C.filter (fun y => x ≤ y)).min' hne
  have hc₀_mem : c₀ ∈ C.filter (fun y => x ≤ y) := Finset.min'_mem _ hne
  have hc₀_C : c₀ ∈ C := (mem_filter.mp hc₀_mem).1
  have hxc₀ : x ≤ c₀ := (mem_filter.mp hc₀_mem).2
  have hcr : c₀ ∈ Set.range (C.orderEmbOfFin hr) := by
    rw [Finset.range_orderEmbOfFin]; exact hc₀_C
  rcases hcr with ⟨j, hj⟩
  have hC_eq : C.filter (fun y => x ≤ y) = C.filter (fun y => C.orderEmbOfFin hr j ≤ y) := by
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hyC, hxy⟩
      exact ⟨hyC, hj.symm ▸ Finset.min'_le _ _ (mem_filter.mpr ⟨hyC, hxy⟩)⟩
    · rintro ⟨hyC, hjy⟩
      exact ⟨hyC, le_trans hxc₀ (hj ▸ hjy)⟩
  have hD_le : (D.filter (fun y => C.orderEmbOfFin hr j ≤ y)).card ≤
      (D.filter (fun y => x ≤ y)).card := by
    apply Finset.card_le_card
    intro y hy
    simp only [mem_filter] at hy ⊢
    exact ⟨hy.1, le_trans hxc₀ (hj ▸ hy.2)⟩
  have hCc := card_filter_ge_orderEmb hr j
  rw [hC_eq, hCc] at hlt
  exact ⟨j, by omega⟩

/-- Maximal-index failure bound `B`:
`E N C ≤ 2^(c_{r-1} - 1) + ∑_{j : Fin (r-1)} 2^(c_j - 1) * (N + 1 - c_{j+1}).choose (r - 1 - j)`. -/
lemma E_le_B {N : ℕ} {C : Finset ℕ} {r : ℕ} (hr : C.card = r) (hr1 : 1 ≤ r) :
    E N C ≤
      2 ^ (C.orderEmbOfFin hr ⟨r - 1, by omega⟩ - 1) +
      ∑ j : Fin (r - 1),
        2 ^ (C.orderEmbOfFin hr ⟨j.1, by omega⟩ - 1) *
          (N + 1 - C.orderEmbOfFin hr ⟨j.1 + 1, by omega⟩).choose (r - 1 - j.1) := by
  let e := C.orderEmbOfFin hr
  let piece : ℕ → Finset (Finset ℕ) := fun j =>
    (exclSet N C).filter (fun D =>
      if hj : j < r then
        (D.filter (fun y => e ⟨j, hj⟩ ≤ y)).card ≤ r - 1 - j ∧
        ∀ i : Fin r, j < i.1 → r - i.1 ≤ (D.filter (fun y => e i ≤ y)).card
      else False)
  have hcover : exclSet N C ⊆
      piece (r - 1) ∪ (Finset.univ : Finset (Fin (r - 1))).biUnion (fun j => piece j.1) := by
    intro D hD
    have hD' := hD
    simp only [exclSet, mem_filter, mem_powerset] at hD'
    have hex := not_dominates_exists_index hr hD'.2
    let bad := (Finset.univ : Finset (Fin r)).filter
      (fun j => (D.filter (fun y => e j ≤ y)).card ≤ r - 1 - j.1)
    have hbad_ne : bad.Nonempty := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    let j₀ := bad.max' hbad_ne
    have hj₀_mem : j₀ ∈ bad := Finset.max'_mem _ hbad_ne
    have hj₀_le : (D.filter (fun y => e j₀ ≤ y)).card ≤ r - 1 - j₀.1 :=
      (mem_filter.mp hj₀_mem).2
    have hj₀_max : ∀ i : Fin r, j₀.1 < i.1 → r - i.1 ≤ (D.filter (fun y => e i ≤ y)).card := by
      intro i hi
      by_contra hlt
      have him : i ∈ bad := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hle : i ≤ j₀ := Finset.le_max' bad i him
      exact absurd hi (not_lt.mpr hle)
    have hin : D ∈ piece j₀.1 := by
      simp only [piece, mem_filter]
      exact ⟨hD, by simp only [j₀.2, ↓reduceDIte]; exact ⟨hj₀_le, hj₀_max⟩⟩
    by_cases hlast : j₀.1 = r - 1
    · exact mem_union_left _ (hlast ▸ hin)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨⟨j₀.1, by omega⟩, mem_univ _, hin⟩)
  have hcard_cover : E N C ≤ (piece (r - 1)).card +
      ∑ j : Fin (r - 1), (piece j.1).card := by
    unfold E
    exact le_trans (Finset.card_le_card hcover)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
  refine le_trans hcard_cover (Nat.add_le_add ?_ (Finset.sum_le_sum ?_))
  · -- Last piece j = r - 1
    have hsub : piece (r - 1) ⊆ (Finset.Icc 1 (e ⟨r - 1, by omega⟩ - 1)).powerset := by
      intro D hD
      simp only [piece, exclSet, mem_filter, mem_powerset] at hD
      have hj : r - 1 < r := by omega
      simp only [hj, ↓reduceDIte] at hD
      have h0 : (D.filter (fun y => e ⟨r - 1, hj⟩ ≤ y)).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      rw [mem_powerset]
      intro y hy
      have hyI := hD.1.1 hy
      have hlt : ¬ (e ⟨r - 1, hj⟩ ≤ y) := h0 hy
      simp only [mem_Icc] at hyI ⊢
      omega
    calc (piece (r - 1)).card
        ≤ ((Finset.Icc 1 (e ⟨r - 1, by omega⟩ - 1)).powerset).card := Finset.card_le_card hsub
      _ = 2 ^ (e ⟨r - 1, by omega⟩ - 1) := by rw [Finset.card_powerset, card_Icc_one]
  · -- Piece j : Fin (r - 1)
    intro j _
    have hjr : j.1 < r := by omega
    have hj1r : j.1 + 1 < r := by omega
    let lo := Finset.Icc 1 (e ⟨j.1, hjr⟩ - 1)
    let hi := Finset.Icc (e ⟨j.1 + 1, hj1r⟩) N
    have hcard_hi : hi.card = N + 1 - e ⟨j.1 + 1, hj1r⟩ := by
      dsimp only [hi]; rw [Nat.card_Icc]
    calc (piece j.1).card
        ≤ (lo.powerset ×ˢ hi.powersetCard (r - 1 - j.1)).card := by
          apply Finset.card_le_card_of_injOn
            (fun D => (D.filter (fun y => y < e ⟨j.1, hjr⟩),
                       D.filter (fun y => e ⟨j.1 + 1, hj1r⟩ ≤ y)))
          · intro D hD
            simp only [mem_coe, piece, exclSet, mem_filter, mem_powerset] at hD
            simp only [hjr, ↓reduceDIte] at hD
            have hDN := hD.1.1
            have hle := hD.2.1
            have hmax := hD.2.2
            have hge := hmax ⟨j.1 + 1, hj1r⟩ (by dsimp only; omega)
            dsimp only at hge
            have hsub_f : D.filter (fun y => e ⟨j.1 + 1, hj1r⟩ ≤ y) ⊆
                D.filter (fun y => e ⟨j.1, hjr⟩ ≤ y) := by
              intro y hy
              simp only [mem_filter] at hy ⊢
              exact ⟨hy.1, le_trans (e.monotone (show (⟨j.1, hjr⟩ : Fin r) ≤ ⟨j.1 + 1, hj1r⟩ by
                simp [Fin.le_def])) hy.2⟩
            have hcard_eq : (D.filter (fun y => e ⟨j.1 + 1, hj1r⟩ ≤ y)).card = r - 1 - j.1 := by
              have hle2 := Finset.card_le_card hsub_f
              omega
            rw [mem_coe, mem_product, mem_powerset, mem_powersetCard]
            refine ⟨?_, ?_, hcard_eq⟩
            · intro y hy
              simp only [mem_filter] at hy
              have hyI := hDN hy.1
              simp only [lo, mem_Icc] at hyI ⊢
              omega
            · intro y hy
              simp only [mem_filter] at hy
              have hyI := hDN hy.1
              simp only [hi, mem_Icc] at hyI ⊢
              exact ⟨hy.2, hyI.2⟩
          · intro D₁ hD₁ D₂ hD₂ heq
            simp only [Prod.mk.injEq] at heq
            have hrecon : ∀ D ∈ piece j.1,
                D = D.filter (fun y => y < e ⟨j.1, hjr⟩) ∪
                    D.filter (fun y => e ⟨j.1 + 1, hj1r⟩ ≤ y) := by
              intro D hD
              simp only [piece, exclSet, mem_filter, mem_powerset] at hD
              simp only [hjr, ↓reduceDIte] at hD
              have hle := hD.2.1
              have hmax := hD.2.2
              have hge := hmax ⟨j.1 + 1, hj1r⟩ (by dsimp only; omega)
              dsimp only at hge
              have hsub_f : D.filter (fun y => e ⟨j.1 + 1, hj1r⟩ ≤ y) ⊆
                  D.filter (fun y => e ⟨j.1, hjr⟩ ≤ y) := by
                intro y hy
                simp only [mem_filter] at hy ⊢
                exact ⟨hy.1, le_trans (e.monotone (show (⟨j.1, hjr⟩ : Fin r) ≤ ⟨j.1 + 1, hj1r⟩ by
                  simp [Fin.le_def])) hy.2⟩
              have hEq_f : D.filter (fun y => e ⟨j.1 + 1, hj1r⟩ ≤ y) =
                  D.filter (fun y => e ⟨j.1, hjr⟩ ≤ y) :=
                Finset.eq_of_subset_of_card_le hsub_f (by omega)
              rw [hEq_f]
              ext y; simp only [mem_union, mem_filter]
              constructor
              · intro hy; by_cases hlt : y < e ⟨j.1, hjr⟩
                · exact Or.inl ⟨hy, hlt⟩
                · exact Or.inr ⟨hy, not_lt.mp hlt⟩
              · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
            rw [hrecon D₁ hD₁, hrecon D₂ hD₂, heq.1, heq.2]
      _ = 2 ^ (e ⟨j.1, hjr⟩ - 1) * (N + 1 - e ⟨j.1 + 1, hj1r⟩).choose (r - 1 - j.1) := by
          rw [Finset.card_product, Finset.card_powerset, Finset.card_powersetCard,
              card_Icc_one, hcard_hi]

/-! ### Part 2: Triangular decomposition, `prefComp`, and Half 1 (`|C| = r_max(m)`) -/

def tri (r : ℕ) : ℕ := r * (r + 1) / 2

lemma tri_zero : tri 0 = 0 := rfl

lemma tri_succ (r : ℕ) : tri (r + 1) = tri r + (r + 1) := by
  unfold tri
  have h : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

lemma two_mul_tri (r : ℕ) : 2 * tri r = r * (r + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd

lemma tri_eq_choose (r : ℕ) : tri r = (r + 1).choose 2 := by
  induction r with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri_succ, ih]
    have h := Nat.choose_succ_succ (n + 1) 1
    simpa [Nat.choose_one_right, Nat.add_comm] using h.symm

lemma exists_tri_decomp (m : ℕ) : ∃ r d : ℕ, m = tri r + d ∧ d ≤ r := by
  induction m with
  | zero => exact ⟨0, 0, rfl, le_rfl⟩
  | succ m ih =>
    rcases ih with ⟨r, d, hm, hdr⟩
    by_cases hlt : d < r
    · exact ⟨r, d + 1, by omega, by omega⟩
    · have hdeq : d = r := by omega
      exact ⟨r + 1, 0, by rw [tri_succ]; omega, Nat.zero_le _⟩

lemma orderEmb_ge_succ {C : Finset ℕ} {r : ℕ} (hr : C.card = r)
    (hpos : ∀ x ∈ C, 1 ≤ x) (i : Fin r) :
    i.1 + 1 ≤ C.orderEmbOfFin hr i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    simpa using hpos _ (Finset.orderEmbOfFin_mem C hr ⟨0, hk⟩)
  | succ k ih =>
    have hlt : C.orderEmbOfFin hr ⟨k, by omega⟩ < C.orderEmbOfFin hr ⟨k + 1, hk⟩ :=
      (C.orderEmbOfFin hr).strictMono (by simp [Fin.lt_def])
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    omega

lemma sum_ge_tri_card {C : Finset ℕ} (hpos : ∀ x ∈ C, 1 ≤ x) :
    tri C.card ≤ ∑ x ∈ C, x := by
  set r := C.card
  let e := C.orderEmbOfFin (rfl : C.card = r)
  have hsum : ∑ x ∈ C, x = ∑ i : Fin r, e i := by
    symm
    apply Finset.sum_bij (fun i _ => e i)
    · intro i _; exact Finset.orderEmbOfFin_mem C rfl i
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro x hx
      have hxr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hxr with ⟨i, rfl⟩
      exact ⟨i, mem_univ _, rfl⟩
    · intro _ _; rfl
  have htri : tri r = ∑ i : Fin r, (i.1 + 1) := by
    rw [tri_eq_choose, ← sum_Icc_one]
    symm
    apply Finset.sum_bij (fun i _ => i.1 + 1)
    · intro i _; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
    · intro x hx
      rw [mem_Icc] at hx
      exact ⟨⟨x - 1, by omega⟩, mem_univ _, by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hsum, htri]
  exact Finset.sum_le_sum (fun i _ => orderEmb_ge_succ rfl hpos i)

lemma card_le_rmax {C : Finset ℕ} {r d : ℕ} (hpos : ∀ x ∈ C, 1 ≤ x)
    (hsum : ∑ x ∈ C, x = tri r + d) (hdr : d ≤ r) : C.card ≤ r := by
  by_contra hgt
  have hge : r + 1 ≤ C.card := by omega
  have htri_mono : tri (r + 1) ≤ tri C.card := by
    unfold tri
    exact Nat.div_le_div_right (Nat.mul_le_mul hge (by omega))
  have h1 := sum_ge_tri_card hpos
  rw [tri_succ] at htri_mono
  omega

/-- The reverse-lex complement of sum `tri r + d` (`0 ≤ d ≤ r`). -/
def prefComp (r d : ℕ) : Finset ℕ :=
  if d = 0 then Finset.Icc 1 r else (Finset.Icc 1 (r + 1)).erase (r + 1 - d)

lemma prefComp_card {r d : ℕ} (hdr : d ≤ r) : (prefComp r d).card = r := by
  unfold prefComp
  split_ifs with h0
  · exact card_Icc_one r
  · have hmem : r + 1 - d ∈ Finset.Icc 1 (r + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem hmem, card_Icc_one]; omega

lemma prefComp_sum {r d : ℕ} (hdr : d ≤ r) : ∑ x ∈ prefComp r d, x = tri r + d := by
  unfold prefComp
  split_ifs with h0
  · subst h0; rw [sum_Icc_one, ← tri_eq_choose, Nat.add_zero]
  · have hmem : r + 1 - d ∈ Finset.Icc 1 (r + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hadd := Finset.add_sum_erase (Finset.Icc 1 (r + 1)) id hmem
    simp only [id_eq] at hadd
    rw [sum_Icc_one, ← tri_eq_choose, tri_succ] at hadd
    omega

lemma prefComp_subset {N r d : ℕ} (hdr : d ≤ r) (hmN : tri r + d ≤ N) (hN : 1 ≤ N) :
    prefComp r d ⊆ Finset.Icc 1 N := by
  unfold prefComp
  split_ifs with h0
  · intro x hx
    rw [mem_Icc] at hx ⊢
    have hrN : r ≤ N := by
      have : r ≤ tri r := by
        cases r with
        | zero => simp [tri]
        | succ k => rw [tri_succ]; omega
      omega
    exact ⟨hx.1, le_trans hx.2 hrN⟩
  · intro x hx
    rw [mem_erase, mem_Icc] at hx
    rw [mem_Icc]
    have hle : r + 1 ≤ N := by
      have h2 := two_mul_tri r
      have hd1 : 1 ≤ d := by omega
      by_cases hr1 : r = 1
      · subst hr1; simp [tri] at hmN; omega
      · have hr2 : 2 ≤ r := by omega
        nlinarith
    exact ⟨hx.2.1, le_trans hx.2.2 hle⟩

lemma extremal_sdiff_prefComp {N r d : ℕ} (hdr : d ≤ r) (hmN : tri r + d ≤ N)
    (hN : 1 ≤ N) : extremal N (Finset.Icc 1 N \ prefComp r d) := by
  by_cases h10 : r = 1 ∧ d = 0
  · left
    rcases h10 with ⟨rfl, rfl⟩
    refine ⟨1, hN, ?_⟩
    ext x; simp only [prefComp, ↓reduceIte, mem_sdiff, mem_Icc, mem_erase]; omega
  · unfold prefComp
    split_ifs with h0
    · by_cases hr0 : r = 0
      · left
        refine ⟨0, Nat.zero_le N, ?_⟩
        subst hr0; ext x; simp only [mem_sdiff, mem_Icc, mem_erase]; omega
      · right
        have hr2 : 2 ≤ r := by omega
        have h2 := two_mul_tri r
        have hrN : r + 1 ≤ N := by nlinarith
        refine ⟨r + 1, 0, by omega, hrN, by omega, ?_⟩
        simp only [↓reduceIte, union_empty]
        ext x; simp only [mem_sdiff, mem_Icc]; omega
    · by_cases hr1 : r = 1
      · left
        have hd1 : d = 1 := by omega
        subst hr1 hd1
        have h2N : 2 ≤ N := by simp [tri] at hmN; omega
        refine ⟨2, h2N, ?_⟩
        ext x; simp only [mem_sdiff, mem_erase, mem_Icc]; omega
      · right
        have hr2 : 2 ≤ r := by omega
        have hd1 : 1 ≤ d := by omega
        have h2 := two_mul_tri r
        have hrN : r + 2 ≤ N := by nlinarith
        refine ⟨r + 2, r + 1 - d, by omega, hrN, by omega, ?_⟩
        have hne0 : r + 1 - d ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        ext x; simp only [mem_sdiff, mem_erase, mem_Icc, mem_union, mem_singleton]; omega

/-- Forced prefix lemma: every `r`-element subset of `ℕ_{≥ 1}` of sum `tri r + d` (`d ≤ r`)
contains `{1, ..., r - d}`. -/
lemma forced_prefix {C : Finset ℕ} {r d : ℕ} (hpos : ∀ x ∈ C, 1 ≤ x)
    (hcard : C.card = r) (hsum : ∑ x ∈ C, x = tri r + d) (hdr : d ≤ r) :
    Finset.Icc 1 (r - d) ⊆ C := by
  intro k hk
  rw [mem_Icc] at hk
  by_contra hkC
  let e := C.orderEmbOfFin hcard
  have hge : ∀ i : Fin r, (if i.1 + 1 < k then i.1 + 1 else i.1 + 2) ≤ e i := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      have h1 := hpos (e ⟨0, hj⟩) (Finset.orderEmbOfFin_mem C hcard ⟨0, hj⟩)
      dsimp only
      split_ifs with hlt
      · exact h1
      · have hk1 : k = 1 := by omega
        have hne : e ⟨0, hj⟩ ≠ 1 := fun h => hkC (hk1 ▸ h ▸ Finset.orderEmbOfFin_mem C hcard ⟨0, hj⟩)
        omega
    | succ j ih =>
      have hstep : e ⟨j, by omega⟩ < e ⟨j + 1, hj⟩ :=
        e.strictMono (by simp [Fin.lt_def])
      have hprev := ih (by omega)
      have hne : e ⟨j + 1, hj⟩ ≠ k := fun h => hkC (h ▸ Finset.orderEmbOfFin_mem C hcard ⟨j + 1, hj⟩)
      dsimp only at hprev ⊢
      split_ifs at hprev ⊢ <;> omega
  have hsum_e : ∑ x ∈ C, x = ∑ i : Fin r, e i := by
    symm
    apply Finset.sum_bij (fun i _ => e i)
    · intro i _; exact Finset.orderEmbOfFin_mem C hcard i
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro x hx
      have hxr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hxr with ⟨i, rfl⟩
      exact ⟨i, mem_univ _, rfl⟩
    · intro _ _; rfl
  have hsum_lb : ∑ i : Fin r, (if i.1 + 1 < k then i.1 + 1 else i.1 + 2) =
      tri (r + 1) - k := by
    have hSk : ∑ x ∈ (Finset.Icc 1 (r + 1)).erase k, x = tri (r + 1) - k := by
      have hkI : k ∈ Finset.Icc 1 (r + 1) := mem_Icc.mpr ⟨hk.1, by omega⟩
      have hadd := Finset.add_sum_erase (Finset.Icc 1 (r + 1)) id hkI
      simp only [id_eq] at hadd
      rw [sum_Icc_one, ← tri_eq_choose] at hadd
      omega
    rw [← hSk]
    apply Finset.sum_bij (fun i _ => if i.1 + 1 < k then i.1 + 1 else i.1 + 2)
    · intro i _
      simp only [mem_erase, mem_Icc]
      split_ifs <;> omega
    · intro i₁ _ i₂ _ h
      split_ifs at h <;> exact Fin.ext (by omega)
    · intro x hx
      simp only [mem_erase, mem_Icc] at hx
      by_cases hxk : x < k
      · refine ⟨⟨x - 1, by omega⟩, mem_univ _, ?_⟩
        simp only [show x - 1 + 1 < k by omega, ↓reduceIte]; omega
      · refine ⟨⟨x - 2, by omega⟩, mem_univ _, ?_⟩
        simp only [show ¬ (x - 2 + 1 < k) by omega, ↓reduceIte]; omega
    · intro _ _; rfl
  have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hge i)
  rw [← hsum_e, hsum, hsum_lb, tri_succ] at hle
  omega

open Classical in
/-- Valid `D₁ ⊆ {1, ..., t}` with surplus `e` from above. -/
noncomputable def goodD1 (t e : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 t).powerset.filter (fun D₁ =>
    ∀ x ∈ Finset.Icc 1 t, t + 1 - x ≤ (D₁.filter (fun y => x ≤ y)).card + e)

noncomputable def alpha (t e : ℕ) : ℕ := (goodD1 t e).card

lemma alpha_zero_ge_one (t : ℕ) : 1 ≤ alpha t 0 := by
  unfold alpha
  refine Finset.card_pos.mpr ⟨Finset.Icc 1 t, ?_⟩
  simp only [goodD1, mem_filter, mem_powerset]
  refine ⟨Subset.rfl, fun x hx => ?_⟩
  have hfeq : (Finset.Icc 1 t).filter (fun y => x ≤ y) = Finset.Icc x t := by
    ext y; simp only [mem_filter, mem_Icc] at hx ⊢; omega
  rw [hfeq, Nat.card_Icc, Nat.add_zero]
  exact le_rfl

lemma alpha_le_sum_choose (t e : ℕ) :
    alpha t e ≤ ∑ i ∈ Finset.range (e + 1), t.choose i := by
  unfold alpha
  let T := (Finset.range (e + 1)).biUnion (fun i => (Finset.Icc 1 t).powersetCard i)
  have hsub : (goodD1 t e).image (fun D₁ => Finset.Icc 1 t \ D₁) ⊆ T := by
    intro S hS
    rw [mem_image] at hS
    rcases hS with ⟨D₁, hD₁, rfl⟩
    simp only [goodD1, mem_filter, mem_powerset] at hD₁
    have hcard_le : (Finset.Icc 1 t \ D₁).card ≤ e := by
      by_cases ht : t = 0
      · subst ht; simp
      · have h1 := hD₁.2 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hDf : D₁.filter (fun y => 1 ≤ y) = D₁ :=
          Finset.filter_true_of_mem (fun y hy => (mem_Icc.mp (hD₁.1 hy)).1)
        rw [hDf] at h1
        have hs := Finset.card_sdiff_add_card_eq_card hD₁.1
        rw [card_Icc_one] at hs
        omega
    rw [mem_biUnion]
    refine ⟨(Finset.Icc 1 t \ D₁).card, mem_range.mpr (by omega), ?_⟩
    rw [mem_powersetCard]
    exact ⟨Finset.sdiff_subset, rfl⟩
  have hinj : Set.InjOn (fun D₁ => Finset.Icc 1 t \ D₁) (goodD1 t e) := by
    intro A hA B hB heq
    dsimp only at heq
    simp only [mem_coe, goodD1, mem_filter, mem_powerset] at hA hB
    rw [← Finset.sdiff_sdiff_eq_self hA.1, ← Finset.sdiff_sdiff_eq_self hB.1, heq]
  calc (goodD1 t e).card
      = ((goodD1 t e).image (fun D₁ => Finset.Icc 1 t \ D₁)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (e + 1), ((Finset.Icc 1 t).powersetCard i).card :=
        Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range (e + 1), t.choose i := by
        congr 1; ext i; rw [Finset.card_powersetCard, card_Icc_one]

/-- Valid `k`-element subsets of `{1, ..., M}` dominating `B`. -/
def validCard (M : ℕ) (B : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 M).powersetCard k |>.filter (fun D => Dominates M D B)

/-- Excluded `k`-element subsets of `{1, ..., M}` failing to dominate `B`. -/
def exclCard (M : ℕ) (B : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 M).powersetCard k |>.filter (fun D => ¬ Dominates M D B)

lemma validCard_add_exclCard (M : ℕ) (B : Finset ℕ) (k : ℕ) :
    (validCard M B k).card + (exclCard M B k).card = M.choose k := by
  unfold validCard exclCard
  rw [Finset.card_filter_add_card_filter_not, Finset.card_powersetCard, card_Icc_one]

/-- Splitting `D ⊆ {1, ..., t + M}` into `D₁ ⊆ {1, ..., t}` and `D₂ ⊆ {1, ..., M}`
for sets of the form `Icc 1 t ∪ B.image (· + t)`. -/
lemma validSet_prefix_card {t M d : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 M) (hBcard : B.card = d) :
    (validSet (t + M) (Finset.Icc 1 t ∪ B.image (· + t))).card =
      ∑ k ∈ Finset.Icc d M, alpha t (k - d) * (validCard M B k).card := by
  let C := Finset.Icc 1 t ∪ B.image (· + t)
  -- Express as card of Sigma over k ∈ Icc d M of validCard M B k × goodD1 t (k - d)
  let RHS := (Finset.Icc d M).biUnion (fun k =>
    (validCard M B k ×ˢ goodD1 t (k - d)).image (fun p => p.2 ∪ p.1.image (· + t)))
  have hEq : validSet (t + M) C = RHS := by
    ext D
    simp only [validSet, mem_filter, mem_powerset, RHS, mem_biUnion, mem_image, mem_product,
               validCard, goodD1, mem_powersetCard]
    constructor
    · rintro ⟨hDsub, hdom⟩
      let D₁ := D.filter (fun y => y ≤ t)
      let D₂ := (D.filter (fun y => t < y)).image (fun y => y - t)
      have hD₁sub : D₁ ⊆ Finset.Icc 1 t := by
        intro y hy; simp only [D₁, mem_filter] at hy
        have hyI := hDsub hy.1; simp only [mem_Icc] at hyI ⊢; exact ⟨hyI.1, hy.2⟩
      have hD₂sub : D₂ ⊆ Finset.Icc 1 M := by
        intro z hz; simp only [D₂, mem_image, mem_filter] at hz
        rcases hz with ⟨y, ⟨hyD, hty⟩, rfl⟩
        have hyI := hDsub hyD; simp only [mem_Icc] at hyI ⊢; omega
      have hD_eq : D₁ ∪ D₂.image (· + t) = D := by
        ext y; simp only [mem_union, mem_image, D₁, D₂, mem_filter]
        constructor
        · rintro (⟨hyD, _⟩ | ⟨z, ⟨w, ⟨hwD, htw⟩, rfl⟩, rfl⟩)
          · exact hyD
          · have : w - t + t = w := by omega
            rwa [this]
        · intro hyD
          by_cases hyt : y ≤ t
          · exact Or.inl ⟨hyD, hyt⟩
          · refine Or.inr ⟨y - t, ⟨y, ⟨hyD, by omega⟩, rfl⟩, by omega⟩
      have hfilter_hi : ∀ x ∈ Finset.Icc 1 M,
          (C.filter (fun y => x + t ≤ y)).card = (B.filter (fun y => x ≤ y)).card ∧
          (D.filter (fun y => x + t ≤ y)).card = (D₂.filter (fun y => x ≤ y)).card := by
        intro x hx
        rw [mem_Icc] at hx
        constructor
        · symm
          apply Finset.card_bij (fun y _ => y + t)
          · intro y hy; simp only [mem_filter] at hy ⊢
            exact ⟨mem_union_right _ (mem_image.mpr ⟨y, hy.1, rfl⟩), by omega⟩
          · intro y₁ _ y₂ _ h; omega
          · intro z hz; simp only [C, mem_filter, mem_union, mem_Icc, mem_image] at hz
            rcases hz with ⟨(hzt | ⟨y, hyB, rfl⟩), hxz⟩
            · omega
            · exact ⟨y, mem_filter.mpr ⟨hyB, by omega⟩, rfl⟩
        · symm
          apply Finset.card_bij (fun y _ => y + t)
          · intro y hy; simp only [D₂, mem_filter, mem_image] at hy ⊢
            rcases hy with ⟨⟨w, ⟨hwD, htw⟩, rfl⟩, hxy⟩
            have hw : w - t + t = w := by omega
            rw [hw]; exact ⟨hwD, by omega⟩
          · intro y₁ _ y₂ _ h; omega
          · intro z hz; simp only [mem_filter] at hz
            refine ⟨z - t, mem_filter.mpr ⟨mem_image.mpr ⟨z, mem_filter.mpr ⟨hz.1, by omega⟩, rfl⟩,
                    by omega⟩, by omega⟩
      have hdom₂ : Dominates M D₂ B := by
        intro x hx
        have hxI := mem_Icc.mp hx
        have h1 := hdom (x + t) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have ⟨hc, hd⟩ := hfilter_hi x hx
        omega
      have hd_le_k : d ≤ D₂.card := by
        by_cases hM : M = 0
        · subst hM
          have hBe : B = ∅ := Finset.subset_empty.mp (by simpa using hB)
          rw [← hBcard, hBe, card_empty]; exact Nat.zero_le _
        · have h1 := hdom₂ 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
          have hBf : B.filter (fun y => 1 ≤ y) = B :=
            Finset.filter_true_of_mem (fun y hy => (mem_Icc.mp (hB hy)).1)
          have hDf : D₂.filter (fun y => 1 ≤ y) = D₂ :=
            Finset.filter_true_of_mem (fun y hy => (mem_Icc.mp (hD₂sub hy)).1)
          rw [hBf, hDf, hBcard] at h1; exact h1
      have hk_le_M : D₂.card ≤ M := by
        calc D₂.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hD₂sub
          _ = M := card_Icc_one M
      have hD₁_good : ∀ x ∈ Finset.Icc 1 t,
          t + 1 - x ≤ (D₁.filter (fun y => x ≤ y)).card + (D₂.card - d) := by
        intro x hx
        have hxI := mem_Icc.mp hx
        have h1 := hdom x (mem_Icc.mpr ⟨hxI.1, by omega⟩)
        have hCf : (C.filter (fun y => x ≤ y)).card = (t + 1 - x) + d := by
          have hdisj : Disjoint ((Finset.Icc 1 t).filter (fun y => x ≤ y))
              ((B.image (· + t)).filter (fun y => x ≤ y)) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            simp only [mem_filter, mem_Icc, mem_image] at hy1 hy2
            rcases hy2.1 with ⟨z, hzB, rfl⟩
            have := (mem_Icc.mp (hB hzB)).1
            omega
          have hfu : C.filter (fun y => x ≤ y) =
              (Finset.Icc 1 t).filter (fun y => x ≤ y) ∪
              (B.image (· + t)).filter (fun y => x ≤ y) := Finset.filter_union _ _ _
          rw [hfu, Finset.card_union_of_disjoint hdisj]
          have h1c : (Finset.Icc 1 t).filter (fun y => x ≤ y) = Finset.Icc x t := by
            ext y; simp only [mem_filter, mem_Icc]; omega
          have h2c : (B.image (· + t)).filter (fun y => x ≤ y) = B.image (· + t) := by
            rw [Finset.filter_true_of_mem]
            intro y hy; rw [mem_image] at hy; rcases hy with ⟨z, hzB, rfl⟩
            have := (mem_Icc.mp (hB hzB)).1; omega
          rw [h1c, h2c, Nat.card_Icc, Finset.card_image_of_injective _ (fun _ _ h => by omega), hBcard]
        have hDf : (D.filter (fun y => x ≤ y)).card =
            (D₁.filter (fun y => x ≤ y)).card + D₂.card := by
          have hdisj : Disjoint (D₁.filter (fun y => x ≤ y))
              ((D₂.image (· + t)).filter (fun y => x ≤ y)) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            simp only [D₁, mem_filter, mem_image] at hy1 hy2
            rcases hy2.1 with ⟨z, hz, rfl⟩
            have := (mem_Icc.mp (hD₂sub hz)).1; omega
          have hfu : D.filter (fun y => x ≤ y) =
              D₁.filter (fun y => x ≤ y) ∪ (D₂.image (· + t)).filter (fun y => x ≤ y) := by
            conv_lhs => rw [← hD_eq]
            exact Finset.filter_union _ _ _
          rw [hfu, Finset.card_union_of_disjoint hdisj]
          have h2c : (D₂.image (· + t)).filter (fun y => x ≤ y) = D₂.image (· + t) := by
            rw [Finset.filter_true_of_mem]
            intro y hy; rw [mem_image] at hy; rcases hy with ⟨z, hz, rfl⟩
            have := (mem_Icc.mp (hD₂sub hz)).1; omega
          rw [h2c, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
        rw [hCf, hDf] at h1
        omega
      exact ⟨D₂.card, mem_Icc.mpr ⟨hd_le_k, hk_le_M⟩, (D₂, D₁),
             ⟨⟨⟨hD₂sub, rfl⟩, hdom₂⟩, ⟨hD₁sub, hD₁_good⟩⟩, hD_eq⟩
    · rintro ⟨k, hk, ⟨D₂, D₁⟩, ⟨⟨⟨hD₂sub, hD₂card⟩, hdom₂⟩, ⟨hD₁sub, hD₁good⟩⟩, rfl⟩
      have hDsub : D₁ ∪ D₂.image (· + t) ⊆ Finset.Icc 1 (t + M) := by
        intro y hy
        simp only [mem_union, mem_image] at hy
        rcases hy with hy1 | ⟨z, hz, rfl⟩
        · have := mem_Icc.mp (hD₁sub hy1); exact mem_Icc.mpr ⟨this.1, by omega⟩
        · have := mem_Icc.mp (hD₂sub hz); exact mem_Icc.mpr ⟨by omega, by omega⟩
      refine ⟨hDsub, fun x hx => ?_⟩
      have hxI := mem_Icc.mp hx
      by_cases hxt : x ≤ t
      · -- x ∈ Icc 1 t
        have hdisjC : Disjoint ((Finset.Icc 1 t).filter (fun y => x ≤ y))
            ((B.image (· + t)).filter (fun y => x ≤ y)) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          simp only [mem_filter, mem_Icc, mem_image] at hy1 hy2
          rcases hy2.1 with ⟨z, hz, rfl⟩; have := (mem_Icc.mp (hB hz)).1; omega
        have hdisjD : Disjoint (D₁.filter (fun y => x ≤ y))
            ((D₂.image (· + t)).filter (fun y => x ≤ y)) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          simp only [mem_filter, mem_image] at hy1 hy2
          have h1 := (mem_Icc.mp (hD₁sub hy1.1)).2
          rcases hy2.1 with ⟨z, hz, rfl⟩; have := (mem_Icc.mp (hD₂sub hz)).1; omega
        rw [Finset.filter_union, Finset.card_union_of_disjoint hdisjC,
            Finset.filter_union, Finset.card_union_of_disjoint hdisjD]
        have h1c : (Finset.Icc 1 t).filter (fun y => x ≤ y) = Finset.Icc x t := by
          ext y; simp only [mem_filter, mem_Icc]; omega
        have h2c : (B.image (· + t)).filter (fun y => x ≤ y) = B.image (· + t) := by
          rw [Finset.filter_true_of_mem]; intro y hy; rw [mem_image] at hy
          rcases hy with ⟨z, hz, rfl⟩; have := (mem_Icc.mp (hB hz)).1; omega
        have h2d : (D₂.image (· + t)).filter (fun y => x ≤ y) = D₂.image (· + t) := by
          rw [Finset.filter_true_of_mem]; intro y hy; rw [mem_image] at hy
          rcases hy with ⟨z, hz, rfl⟩; have := (mem_Icc.mp (hD₂sub hz)).1; omega
        rw [h1c, h2c, h2d, Nat.card_Icc,
            Finset.card_image_of_injective _ (fun _ _ h => by omega),
            Finset.card_image_of_injective _ (fun _ _ h => by omega), hBcard, hD₂card]
        have hgd := hD₁good x (mem_Icc.mpr ⟨hxI.1, hxt⟩)
        dsimp only at hgd
        have hdk : d ≤ k := (mem_Icc.mp hk).1
        omega
      · -- x > t
        have hC_eq : (C.filter (fun y => x ≤ y)).card = (B.filter (fun y => x - t ≤ y)).card := by
          symm
          apply Finset.card_bij (fun y _ => y + t)
          · intro y hy; simp only [mem_filter] at hy ⊢
            exact ⟨mem_union_right _ (mem_image.mpr ⟨y, hy.1, rfl⟩), by omega⟩
          · intro y₁ _ y₂ _ h; omega
          · intro z hz; simp only [C, mem_filter, mem_union, mem_Icc, mem_image] at hz
            rcases hz with ⟨(hzt | ⟨y, hyB, rfl⟩), hxz⟩
            · omega
            · exact ⟨y, mem_filter.mpr ⟨hyB, by omega⟩, rfl⟩
        have hD_eq : ((D₁ ∪ D₂.image (· + t)).filter (fun y => x ≤ y)).card =
            (D₂.filter (fun y => x - t ≤ y)).card := by
          symm
          apply Finset.card_bij (fun y _ => y + t)
          · intro y hy; simp only [mem_filter] at hy ⊢
            exact ⟨mem_union_right _ (mem_image.mpr ⟨y, hy.1, rfl⟩), by omega⟩
          · intro y₁ _ y₂ _ h; omega
          · intro z hz; simp only [mem_filter, mem_union, mem_image] at hz
            rcases hz with ⟨(hz1 | ⟨y, hy2, rfl⟩), hxz⟩
            · have := (mem_Icc.mp (hD₁sub hz1)).2; omega
            · exact ⟨y, mem_filter.mpr ⟨hy2, by omega⟩, rfl⟩
        rw [hC_eq, hD_eq]
        exact hdom₂ (x - t) (mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hEq]
  -- Disjointness across k and injectivity of the union map
  have hdisj : Set.PairwiseDisjoint (Finset.Icc d M : Set ℕ)
      (fun k => (validCard M B k ×ˢ goodD1 t (k - d)).image (fun p => p.2 ∪ p.1.image (· + t))) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    rw [mem_image] at hD₁ hD₂
    rcases hD₁ with ⟨⟨D₂a, D₁a⟩, ha, rfl⟩
    rcases hD₂ with ⟨⟨D₂b, D₁b⟩, hb, heq⟩
    simp only [mem_product, validCard, goodD1, mem_filter, mem_powersetCard, mem_powerset] at ha hb
    have hhi : ∀ D₁ D₂, D₁ ⊆ Finset.Icc 1 t → D₂ ⊆ Finset.Icc 1 M →
        ((D₁ ∪ D₂.image (· + t)).filter (fun y => t < y)).card = D₂.card := by
      intro D₁ D₂ h1 h2
      have hfeq : (D₁ ∪ D₂.image (· + t)).filter (fun y => t < y) = D₂.image (· + t) := by
        ext y; simp only [mem_filter, mem_union, mem_image]
        constructor
        · rintro ⟨(hy1 | ⟨z, hz, rfl⟩), hty⟩
          · have := (mem_Icc.mp (h1 hy1)).2; omega
          · exact ⟨z, hz, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          have := (mem_Icc.mp (h2 hz)).1
          exact ⟨Or.inr ⟨z, hz, rfl⟩, by omega⟩
      rw [hfeq, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    have hc1 := hhi D₁a D₂a ha.2.1 ha.1.1.1
    have hc2 := hhi D₁b D₂b hb.2.1 hb.1.1.1
    rw [heq] at hc2
    exact hne (by rw [← ha.1.1.2, ← hb.1.1.2, ← hc1, hc2])
  rw [Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro k _
  have hinj : Set.InjOn (fun p : Finset ℕ × Finset ℕ => p.2 ∪ p.1.image (· + t))
      ((validCard M B k ×ˢ goodD1 t (k - d) : Finset (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ)) := by
    rintro ⟨D₂a, D₁a⟩ ha ⟨D₂b, D₁b⟩ hb heq
    dsimp only at heq
    simp only [mem_coe, mem_product, validCard, goodD1, mem_filter, mem_powersetCard,
               mem_powerset] at ha hb
    have hD₁ : D₁a = D₁b := by
      ext y
      have hmem : ∀ D₁ D₂, D₁ ⊆ Finset.Icc 1 t → D₂ ⊆ Finset.Icc 1 M →
          (y ∈ D₁ ↔ y ∈ D₁ ∪ D₂.image (· + t) ∧ y ≤ t) := by
        intro D₁ D₂ h1 h2
        simp only [mem_union, mem_image]
        constructor
        · intro hy; exact ⟨Or.inl hy, (mem_Icc.mp (h1 hy)).2⟩
        · rintro ⟨(hy | ⟨z, hz, rfl⟩), hyt⟩
          · exact hy
          · have := (mem_Icc.mp (h2 hz)).1; omega
      rw [hmem D₁a D₂a ha.2.1 ha.1.1.1, hmem D₁b D₂b hb.2.1 hb.1.1.1, heq]
    have hD₂ : D₂a = D₂b := by
      ext z
      have hmem : ∀ D₁ D₂, D₁ ⊆ Finset.Icc 1 t → D₂ ⊆ Finset.Icc 1 M →
          (z ∈ D₂ ↔ z + t ∈ D₁ ∪ D₂.image (· + t) ∧ 1 ≤ z) := by
        intro D₁ D₂ h1 h2
        simp only [mem_union, mem_image]
        constructor
        · intro hz; exact ⟨Or.inr ⟨z, hz, rfl⟩, (mem_Icc.mp (h2 hz)).1⟩
        · rintro ⟨(hy | ⟨w, hw, hwz⟩), hz1⟩
          · have := (mem_Icc.mp (h1 hy)).2; omega
          · have : w = z := by omega
            rwa [← this]
      rw [hmem D₁a D₂a ha.2.1 ha.1.1.1, hmem D₁b D₂b hb.2.1 hb.1.1.1, heq]
    exact Prod.ext hD₂ hD₁
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.mul_comm]
  rfl

lemma exclCard_P_ge {M d : ℕ} (hd : 2 ≤ d) (hdM : d ≤ M) :
    (M - 1).choose (d - 1) ≤ (exclCard M (Finset.Icc 2 (d + 1)) d).card := by
  let S := ((Finset.Icc 2 M).powersetCard (d - 1)).image (insert 1)
  have hsub : S ⊆ exclCard M (Finset.Icc 2 (d + 1)) d := by
    intro D hD
    rw [mem_image] at hD
    rcases hD with ⟨D', hD', rfl⟩
    rw [mem_powersetCard] at hD'
    have h1not : 1 ∉ D' := fun h => by have := (mem_Icc.mp (hD'.1 h)).1; omega
    rw [exclCard, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, fun hdom => ?_⟩
    · intro y hy
      rw [mem_insert] at hy
      rcases hy with rfl | hy'
      · exact mem_Icc.mpr ⟨le_rfl, by omega⟩
      · have := mem_Icc.mp (hD'.1 hy'); exact mem_Icc.mpr ⟨by omega, this.2⟩
    · rw [Finset.card_insert_of_notMem h1not, hD'.2]; omega
    · have h2 := hdom 2 (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hCf : (Finset.Icc 2 (d + 1)).filter (fun y => 2 ≤ y) = Finset.Icc 2 (d + 1) :=
        Finset.filter_true_of_mem (fun y hy => (mem_Icc.mp hy).1)
      have hDf : (insert 1 D').filter (fun y => 2 ≤ y) = D' := by
        ext y; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨(rfl | hy'), hy2⟩
          · omega
          · exact hy'
        · intro hy'; exact ⟨Or.inr hy', (mem_Icc.mp (hD'.1 hy')).1⟩
      rw [hCf, hDf, Nat.card_Icc, hD'.2] at h2
      omega
  have hinj : Set.InjOn (insert 1)
      (((Finset.Icc 2 M).powersetCard (d - 1) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro A hA B hB heq
    rw [mem_coe, mem_powersetCard] at hA hB
    have h1A : 1 ∉ A := fun h => by have := (mem_Icc.mp (hA.1 h)).1; omega
    have h1B : 1 ∉ B := fun h => by have := (mem_Icc.mp (hB.1 h)).1; omega
    have := congrArg (fun X => X.erase 1) heq
    simpa [Finset.erase_insert h1A, Finset.erase_insert h1B] using this
  have hcard : S.card = (M - 1).choose (d - 1) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Nat.card_Icc,
        show M + 1 - 2 = M - 1 by omega]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Maximal-index upper bound on `exclCard M B k` when `k ≥ d` and `1 ∈ B` (`B.card = d ≥ 2`). -/
lemma exclCard_le_sum {M d k : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 M)
    (hBcard : B.card = d) (hd : 2 ≤ d) (hk : d ≤ k) (h1B : 1 ∈ B) :
    (exclCard M B k).card ≤
      (B.orderEmbOfFin hBcard ⟨d - 1, by omega⟩ - 1).choose k +
      ∑ j : Fin (d - 2),
        (B.orderEmbOfFin hBcard ⟨j.1 + 1, by omega⟩ - 1).choose (k - (d - 2 - j.1)) *
          (M + 1 - B.orderEmbOfFin hBcard ⟨j.1 + 2, by omega⟩).choose (d - 2 - j.1) := by
  let e := B.orderEmbOfFin hBcard
  have he0 : e ⟨0, by omega⟩ = 1 := by
    have hge := orderEmb_ge_succ hBcard (fun x hx => (mem_Icc.mp (hB hx)).1) ⟨0, by omega⟩
    change 0 + 1 ≤ e ⟨0, by omega⟩ at hge
    have h1r : 1 ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact h1B
    rcases h1r with ⟨i, hi⟩
    have hle : e ⟨0, by omega⟩ ≤ e i := e.monotone (show (⟨0, by omega⟩ : Fin d) ≤ i by
      simp [Fin.le_def])
    rw [hi] at hle
    omega
  let piece : ℕ → Finset (Finset ℕ) := fun j =>
    (exclCard M B k).filter (fun D =>
      if hj : j < d then
        (D.filter (fun y => e ⟨j, hj⟩ ≤ y)).card ≤ d - 1 - j ∧
        ∀ i : Fin d, j < i.1 → d - i.1 ≤ (D.filter (fun y => e i ≤ y)).card
      else False)
  have hcover : exclCard M B k ⊆
      piece (d - 1) ∪ (Finset.univ : Finset (Fin (d - 2))).biUnion (fun j => piece (j.1 + 1)) := by
    intro D hD
    have hD' := hD
    simp only [exclCard, mem_filter, mem_powersetCard] at hD'
    have hex := not_dominates_exists_index hBcard hD'.2
    let bad := (Finset.univ : Finset (Fin d)).filter
      (fun j => (D.filter (fun y => e j ≤ y)).card ≤ d - 1 - j.1)
    have hbad_ne : bad.Nonempty := by
      rcases hex with ⟨j, hj⟩; exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    let j₀ := bad.max' hbad_ne
    have hj₀_mem : j₀ ∈ bad := Finset.max'_mem _ hbad_ne
    have hj₀_le : (D.filter (fun y => e j₀ ≤ y)).card ≤ d - 1 - j₀.1 :=
      (mem_filter.mp hj₀_mem).2
    have hj₀_pos : 1 ≤ j₀.1 := by
      by_contra h0
      have hj0 : j₀ = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hj0, he0] at hj₀_le
      dsimp only at hj₀_le
      have hDf : D.filter (fun y => 1 ≤ y) = D :=
        Finset.filter_true_of_mem (fun y hy => (mem_Icc.mp (hD'.1.1 hy)).1)
      rw [hDf, hD'.1.2] at hj₀_le
      omega
    have hj₀_max : ∀ i : Fin d, j₀.1 < i.1 → d - i.1 ≤ (D.filter (fun y => e i ≤ y)).card := by
      intro i hi
      by_contra hlt
      have him : i ∈ bad := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hle : i ≤ j₀ := Finset.le_max' bad i him
      exact absurd hi (not_lt.mpr hle)
    have hin : D ∈ piece j₀.1 := by
      simp only [piece, mem_filter]
      exact ⟨hD, by simp only [j₀.2, ↓reduceDIte]; exact ⟨hj₀_le, hj₀_max⟩⟩
    by_cases hlast : j₀.1 = d - 1
    · exact mem_union_left _ (hlast ▸ hin)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨⟨j₀.1 - 1, by omega⟩, mem_univ _, ?_⟩)
      have heq : j₀.1 - 1 + 1 = j₀.1 := by omega
      rwa [heq]
  have hcard_cover : (exclCard M B k).card ≤ (piece (d - 1)).card +
      ∑ j : Fin (d - 2), (piece (j.1 + 1)).card :=
    le_trans (Finset.card_le_card hcover)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
  refine le_trans hcard_cover (Nat.add_le_add ?_ (Finset.sum_le_sum ?_))
  · have hsub : piece (d - 1) ⊆ (Finset.Icc 1 (e ⟨d - 1, by omega⟩ - 1)).powersetCard k := by
      intro D hD
      simp only [piece, exclCard, mem_filter, mem_powersetCard] at hD
      have hj : d - 1 < d := by omega
      simp only [hj, ↓reduceDIte] at hD
      have h0 : (D.filter (fun y => e ⟨d - 1, hj⟩ ≤ y)).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      rw [mem_powersetCard]
      refine ⟨?_, hD.1.1.2⟩
      intro y hy
      have hyI := hD.1.1.1 hy
      have hlt := h0 hy
      simp only [mem_Icc] at hyI ⊢
      omega
    calc (piece (d - 1)).card
        ≤ ((Finset.Icc 1 (e ⟨d - 1, by omega⟩ - 1)).powersetCard k).card := Finset.card_le_card hsub
      _ = (e ⟨d - 1, by omega⟩ - 1).choose k := by rw [Finset.card_powersetCard, card_Icc_one]
  · intro j _
    have hjd : j.1 + 1 < d := by omega
    have hj1d : j.1 + 2 < d := by omega
    let lo := Finset.Icc 1 (e ⟨j.1 + 1, hjd⟩ - 1)
    let hi := Finset.Icc (e ⟨j.1 + 2, hj1d⟩) M
    have hcard_hi : hi.card = M + 1 - e ⟨j.1 + 2, hj1d⟩ := by
      dsimp only [hi]; rw [Nat.card_Icc]
    calc (piece (j.1 + 1)).card
        ≤ (lo.powersetCard (k - (d - 2 - j.1)) ×ˢ hi.powersetCard (d - 2 - j.1)).card := by
          apply Finset.card_le_card_of_injOn
            (fun D => (D.filter (fun y => y < e ⟨j.1 + 1, hjd⟩),
                       D.filter (fun y => e ⟨j.1 + 2, hj1d⟩ ≤ y)))
          · intro D hD
            simp only [mem_coe, piece, exclCard, mem_filter, mem_powersetCard] at hD
            simp only [hjd, ↓reduceDIte] at hD
            have hDM := hD.1.1.1
            have hDk := hD.1.1.2
            have hle := hD.2.1
            have hmax := hD.2.2
            have hge := hmax ⟨j.1 + 2, hj1d⟩ (by dsimp only; omega)
            dsimp only at hge
            have hsub_f : D.filter (fun y => e ⟨j.1 + 2, hj1d⟩ ≤ y) ⊆
                D.filter (fun y => e ⟨j.1 + 1, hjd⟩ ≤ y) := by
              intro y hy; simp only [mem_filter] at hy ⊢
              exact ⟨hy.1, le_trans (e.monotone (show (⟨j.1 + 1, hjd⟩ : Fin d) ≤ ⟨j.1 + 2, hj1d⟩ by
                simp [Fin.le_def])) hy.2⟩
            have hcard_hi_eq : (D.filter (fun y => e ⟨j.1 + 2, hj1d⟩ ≤ y)).card = d - 2 - j.1 := by
              have := Finset.card_le_card hsub_f; omega
            have hEq_f : D.filter (fun y => e ⟨j.1 + 2, hj1d⟩ ≤ y) =
                D.filter (fun y => e ⟨j.1 + 1, hjd⟩ ≤ y) :=
              Finset.eq_of_subset_of_card_le hsub_f (by omega)
            have hpart : (D.filter (fun y => y < e ⟨j.1 + 1, hjd⟩)).card +
                (D.filter (fun y => e ⟨j.1 + 1, hjd⟩ ≤ y)).card = D.card := by
              have := Finset.card_filter_add_card_filter_not (s := D)
                (p := fun y => y < e ⟨j.1 + 1, hjd⟩)
              simpa [not_lt] using this
            rw [← hEq_f, hcard_hi_eq, hDk] at hpart
            rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
            refine ⟨⟨?_, by dsimp only; omega⟩, ⟨?_, hcard_hi_eq⟩⟩
            · intro y hy; simp only [mem_filter] at hy
              have hyI := hDM hy.1; simp only [lo, mem_Icc] at hyI ⊢; omega
            · intro y hy; simp only [mem_filter] at hy
              have hyI := hDM hy.1; simp only [hi, mem_Icc] at hyI ⊢; exact ⟨hy.2, hyI.2⟩
          · intro D₁ hD₁ D₂ hD₂ heq
            simp only [Prod.mk.injEq] at heq
            have hrecon : ∀ D ∈ piece (j.1 + 1),
                D = D.filter (fun y => y < e ⟨j.1 + 1, hjd⟩) ∪
                    D.filter (fun y => e ⟨j.1 + 2, hj1d⟩ ≤ y) := by
              intro D hD
              simp only [piece, exclCard, mem_filter, mem_powersetCard] at hD
              simp only [hjd, ↓reduceDIte] at hD
              have hle := hD.2.1
              have hmax := hD.2.2
              have hge := hmax ⟨j.1 + 2, hj1d⟩ (by dsimp only; omega)
              dsimp only at hge
              have hsub_f : D.filter (fun y => e ⟨j.1 + 2, hj1d⟩ ≤ y) ⊆
                  D.filter (fun y => e ⟨j.1 + 1, hjd⟩ ≤ y) := by
                intro y hy; simp only [mem_filter] at hy ⊢
                exact ⟨hy.1, le_trans (e.monotone (show (⟨j.1 + 1, hjd⟩ : Fin d) ≤ ⟨j.1 + 2, hj1d⟩ by
                  simp [Fin.le_def])) hy.2⟩
              have hEq_f : D.filter (fun y => e ⟨j.1 + 2, hj1d⟩ ≤ y) =
                  D.filter (fun y => e ⟨j.1 + 1, hjd⟩ ≤ y) :=
                Finset.eq_of_subset_of_card_le hsub_f (by omega)
              rw [hEq_f]; ext y; simp only [mem_union, mem_filter]
              constructor
              · intro hy; by_cases hlt : y < e ⟨j.1 + 1, hjd⟩
                · exact Or.inl ⟨hy, hlt⟩
                · exact Or.inr ⟨hy, not_lt.mp hlt⟩
              · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
            rw [hrecon D₁ hD₁, hrecon D₂ hD₂, heq.1, heq.2]
      _ = (e ⟨j.1 + 1, hjd⟩ - 1).choose (k - (d - 2 - j.1)) *
            (M + 1 - e ⟨j.1 + 2, hj1d⟩).choose (d - 2 - j.1) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
              card_Icc_one, hcard_hi]

/-- Vandermonde collapse of the inner double sum. -/
lemma vandermonde_collapse (t b j : ℕ) (hjb : j + 1 ≤ b) :
    ∑ e ∈ Finset.range (b - j),
      (∑ i ∈ Finset.range (e + 1), t.choose i) * (b - 1).choose (e + j) =
    ∑ u ∈ Finset.range (b - j), (t + (b - 1)).choose u := by
  let Δ := b - 1 - j
  have hΔ : b - j = Δ + 1 := by omega
  rw [hΔ]
  -- Rewrite (b - 1).choose (e + j) = (b - 1).choose (Δ - e)
  have hsym : ∀ e ∈ Finset.range (Δ + 1), (b - 1).choose (e + j) = (b - 1).choose (Δ - e) := by
    intro e he
    rw [mem_range] at he
    rw [← Nat.choose_symm (show e + j ≤ b - 1 by omega)]
    congr 1; omega
  calc ∑ e ∈ Finset.range (Δ + 1),
        (∑ i ∈ Finset.range (e + 1), t.choose i) * (b - 1).choose (e + j)
      = ∑ e ∈ Finset.range (Δ + 1),
          ∑ i ∈ Finset.range (e + 1), t.choose i * (b - 1).choose (Δ - e) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [hsym e he, Finset.sum_mul]
    _ = ∑ u ∈ Finset.range (Δ + 1), ∑ i ∈ Finset.range (u + 1),
          t.choose i * (b - 1).choose (u - i) := by
        -- Flatten both triangular sums to Prod over (range (Δ+1) ×ˢ range (Δ+1)).filter (p.2 ≤ p.1)
        have hflat : ∀ f : ℕ → ℕ → ℕ,
            ∑ a ∈ Finset.range (Δ + 1), ∑ i ∈ Finset.range (a + 1), f a i =
            ∑ p ∈ (Finset.range (Δ + 1) ×ˢ Finset.range (Δ + 1)).filter (fun p => p.2 ≤ p.1),
              f p.1 p.2 := by
          intro f
          rw [Finset.sum_filter, Finset.sum_product]
          apply Finset.sum_congr rfl
          intro a ha
          rw [mem_range] at ha
          rw [← Finset.sum_filter]
          congr 1; ext i; simp only [mem_filter, mem_range]; omega
        rw [hflat, hflat]
        apply Finset.sum_bij (fun p _ => (p.2 + (Δ - p.1), p.2))
        · intro ⟨e, i⟩ hp
          simp only [mem_filter, mem_product, mem_range] at hp ⊢
          omega
        · intro ⟨e₁, i₁⟩ hp₁ ⟨e₂, i₂⟩ hp₂ heq
          simp only [mem_filter, mem_product, mem_range] at hp₁ hp₂
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by omega) heq.2
        · intro ⟨u, i⟩ hq
          simp only [mem_filter, mem_product, mem_range] at hq
          refine ⟨(Δ - (u - i), i), ?_, ?_⟩
          · simp only [mem_filter, mem_product, mem_range]; omega
          · exact Prod.ext (by omega) rfl
        · intro ⟨e, i⟩ hp
          simp only [mem_filter, mem_product, mem_range] at hp
          congr 2; omega
    _ = ∑ u ∈ Finset.range (Δ + 1), (t + (b - 1)).choose u := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i k => t.choose i * (b - 1).choose k) u]

/-- The `B`-free upper bound for Half 1. -/
def F_Bfree (d t M : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (d - 1),
    if d / (s + 1) = 0 then 0 else
      (M - d + s).choose s *
        ∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u

lemma F_Bfree_mono_M {d t M : ℕ} (hd : 2 ≤ d) (hM : d ≤ M)
    (h : F_Bfree d t M ≤ (M - 1).choose (d - 1)) :
    F_Bfree d t (M + 1) ≤ M.choose (d - 1) := by
  have hpos : 0 < M + 1 - d := by omega
  have h1 : ∀ s ∈ Finset.range (d - 1),
      (M + 1 - d + s).choose s * (M - 1).choose (d - 1) ≤
      (M - d + s).choose s * M.choose (d - 1) := by
    intro s hs
    rw [mem_range] at hs
    have hstep_id : ∀ n k, k ≤ n → (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
      intro n k hkn
      have h1 := Nat.choose_symm (show k ≤ n + 1 by omega)
      have h2 := Nat.choose_symm hkn
      rw [← h1, ← h2]
      have h3 : n + 1 - k = (n - k) + 1 := by omega
      rw [h3]
      linarith [Nat.add_one_mul_choose_eq n (n - k)]
    have hA : (M + 1 - d + s).choose s * (M + 1 - d) =
        (M + 1 - d + s) * (M - d + s).choose s := by
      have eq1 : M + 1 - d + s = (M - d + s) + 1 := by omega
      rw [eq1]
      have hc2 := hstep_id (M - d + s) s (by omega)
      have hsub : (M - d + s) + 1 - s = M + 1 - d := by omega
      rwa [hsub] at hc2
    have hB : M.choose (d - 1) * (M + 1 - d) = M * (M - 1).choose (d - 1) := by
      have hM1 : (M - 1) + 1 = M := by omega
      have hc2 := hstep_id (M - 1) (d - 1) (by omega)
      rw [hM1] at hc2
      have hsub : M - (d - 1) = M + 1 - d := by omega
      rwa [hsub] at hc2
    have hle : M + 1 - d + s ≤ M := by omega
    have hmul : (M + 1 - d + s).choose s * (M - 1).choose (d - 1) * (M + 1 - d) ≤
        (M - d + s).choose s * M.choose (d - 1) * (M + 1 - d) := by
      calc (M + 1 - d + s).choose s * (M - 1).choose (d - 1) * (M + 1 - d)
          = ((M + 1 - d + s).choose s * (M + 1 - d)) * (M - 1).choose (d - 1) := by ring
        _ = (M + 1 - d + s) * (M - d + s).choose s * (M - 1).choose (d - 1) := by rw [hA]
        _ ≤ M * (M - d + s).choose s * (M - 1).choose (d - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
        _ = (M - d + s).choose s * (M * (M - 1).choose (d - 1)) := by ring
        _ = (M - d + s).choose s * (M.choose (d - 1) * (M + 1 - d)) := by rw [← hB]
        _ = (M - d + s).choose s * M.choose (d - 1) * (M + 1 - d) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos
  have hpos_c : 0 < (M - 1).choose (d - 1) := Nat.choose_pos (by omega)
  have htot : F_Bfree d t (M + 1) * (M - 1).choose (d - 1) ≤
      F_Bfree d t M * M.choose (d - 1) := by
    unfold F_Bfree
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s hs
    split_ifs with h0
    · simp
    · calc (M + 1 - d + s).choose s *
            (∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u) *
            (M - 1).choose (d - 1)
          = ((M + 1 - d + s).choose s * (M - 1).choose (d - 1)) *
            (∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u) := by ring
        _ ≤ ((M - d + s).choose s * M.choose (d - 1)) *
            (∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u) :=
            Nat.mul_le_mul_right _ (h1 s hs)
        _ = (M - d + s).choose s *
            (∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u) *
            M.choose (d - 1) := by ring
  have htot2 : F_Bfree d t (M + 1) * (M - 1).choose (d - 1) ≤
      M.choose (d - 1) * (M - 1).choose (d - 1) :=
    le_trans htot (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h)
  exact Nat.le_of_mul_le_mul_right htot2 hpos_c

lemma F_Bfree_le_of_ge {d t M₀ M : ℕ} (hd : 2 ≤ d) (hM₀ : d ≤ M₀) (hge : M₀ ≤ M)
    (h : F_Bfree d t M₀ ≤ (M₀ - 1).choose (d - 1)) :
    F_Bfree d t M ≤ (M - 1).choose (d - 1) := by
  induction M, hge using Nat.le_induction with
  | base => exact h
  | succ k hk ih => exact F_Bfree_mono_M hd (le_trans hM₀ hk) ih

/-- Half 1 core binomial bound for `d ≥ 2`, `s ≤ d - 2`:
`(s + d / (s + 1)).choose (s + 1) ≤ 2 ^ (d - 1 - s)`. -/
lemma hockey_le_pow2 {d s : ℕ} (hd : 2 ≤ d) (hs : s ≤ d - 2) :
    (s + d / (s + 1)).choose (s + 1) ≤ 2 ^ (d - 1 - s) := by
  have hpow_ge : ∀ n : ℕ, 4 ≤ n → n ≤ 2 ^ (n - 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk2 : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [hk2, pow_succ]
      omega
  by_cases hq1 : d / (s + 1) ≤ 1
  · by_cases hq0 : d / (s + 1) = 0
    · rw [hq0, Nat.add_zero, Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    · have hqeq : d / (s + 1) = 1 := Nat.le_antisymm hq1 (Nat.pos_of_ne_zero hq0)
      rw [hqeq, Nat.choose_self]; exact Nat.one_le_two_pow
  · by_cases hs0 : s = 0
    · subst hs0
      simp only [Nat.zero_add, Nat.div_one, Nat.choose_one_right, Nat.sub_zero]
      have hlin : ∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ (n - 1) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [hk1, pow_succ]; omega
      exact hlin d hd
    · by_cases hd10 : d < 10
      · -- Finite check for d < 10, s < d - 1
        have hcheck : ∀ d' < 10, ∀ s' < 10, 2 ≤ d' → s' ≤ d' - 2 →
            chooseIter (s' + d' / (s' + 1)) (s' + 1) ≤ 2 ^ (d' - 1 - s') := by decide
        rw [← chooseIter_eq]
        exact hcheck d hd10 s (by omega) hd hs
      · have hdge : 10 ≤ d := by omega
        by_cases hq2 : d / (s + 1) = 2
        · rw [hq2]
          have hsym : (s + 2).choose (s + 1) = s + 2 := by
            rw [show s + 2 = (s + 1) + 1 by omega, Nat.choose_succ_self_right]
          rw [hsym]
          have hs_ub : 2 * (s + 1) ≤ d := by
            have := Nat.div_mul_le_self d (s + 1)
            rw [hq2] at this; linarith
          have h2k : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
            intro k; induction k with
            | zero => decide
            | succ n ih => rw [pow_succ]; omega
          calc s + 2 ≤ (d - 1 - s) + 1 := by omega
            _ ≤ 2 ^ (d - 1 - s) := h2k (d - 1 - s)
        · -- d / (s + 1) ≥ 3 and s ≥ 1 and d ≥ 10 => s + d/(s+1) ≤ d - 1 - s!
          have hq3 : 3 ≤ d / (s + 1) := by omega
          have hmul3 : 3 * (s + 1) ≤ d := by
            have := Nat.div_mul_le_self d (s + 1); nlinarith
          have hs1 : 1 ≤ s := by omega
          have hsum_le : s + d / (s + 1) ≤ d - 1 - s := by
            have hdiv : (s + 1) * (d / (s + 1)) ≤ d := by
              rw [Nat.mul_comm]; exact Nat.div_mul_le_self d (s + 1)
            have hpoly : (s + 1) * (2 * s + 1) + d ≤ (s + 1) * d := by nlinarith
            have hmul : (s + 1) * (2 * s + d / (s + 1) + 1) ≤ (s + 1) * d := by nlinarith
            have h2s : 2 * s + d / (s + 1) + 1 ≤ d :=
              Nat.le_of_mul_le_mul_left hmul (by omega)
            omega
          calc (s + d / (s + 1)).choose (s + 1)
              ≤ 2 ^ (s + d / (s + 1)) := Nat.choose_le_two_pow _ _
            _ ≤ 2 ^ (d - 1 - s) := Nat.pow_le_pow_right (by omega) hsum_le

/-- Pure-`ℕ` product bound for each `(s, u)` term of `F_Bfree` against `(M - 1).choose (d - 1)`. -/
lemma half1_term_bound {M d s u A L : ℕ}
    (hd : 2 ≤ d) (_hs : s ≤ d - 2) (hsu : s + u ≤ d - 1) (hdM : d ≤ M)
    (hL : L = M - d + 1) (hA_d : d - 1 ≤ A) (_hAt : A ≥ 1) {T : ℕ} (hTA : T ≤ A) :
    (M - d + s).choose s * T.choose u * L ^ (d - 1 - s) ≤
      (M - 1).choose (d - 1) * (s + u).choose s * A ^ (d - 1 - s) := by
  set q := d - 1 - s
  have hsq : s + q = d - 1 := by omega
  have h1 : (M - d + s).choose s ≤ (M - 1).choose s := Nat.choose_le_choose s (by omega)
  have hdesc_add : ∀ n a b : ℕ,
      n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
    intro n a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
          show n - (a + b) = n - a - b by omega]
      ring
  have hdesc_split : (M - 1).descFactorial (d - 1) =
      (M - 1).descFactorial s * (M - 1 - s).descFactorial q := by
    rw [← hsq, hdesc_add]
  have hdesc_L : L ^ q ≤ (M - 1 - s).descFactorial q := by
    have haux : ∀ n k : ℕ, (n + 1 - k) ^ k ≤ n.descFactorial k := by
      intro n k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ']
        have hle1 : (n + 1 - (k + 1)) ^ k ≤ (n + 1 - k) ^ k :=
          Nat.pow_le_pow_left (by omega) k
        have hle2 : n + 1 - (k + 1) ≤ n - k := by omega
        exact Nat.mul_le_mul hle2 (le_trans hle1 ih)
    have hEq : (M - 1 - s) + 1 - q = L := by omega
    simpa [hEq] using haux (M - 1 - s) q
  have hdesc_T : T.descFactorial u ≤ A ^ u := by
    exact le_trans (Nat.descFactorial_le_pow T u) (Nat.pow_le_pow_left hTA u)
  -- (d - 1)! ≤ (s + u)! * A ^ (q - u)
  have hfac_bound : (d - 1).factorial ≤ (s + u).factorial * A ^ (q - u) := by
    have haux : ∀ a b : ℕ, (a + b).factorial ≤ a.factorial * (a + b) ^ b := by
      intro a b
      induction b with
      | zero => simp
      | succ b ih =>
        have h1 : a + (b + 1) = (a + b) + 1 := by omega
        rw [h1, Nat.factorial_succ, pow_succ]
        have h2 : (a + b) ^ b ≤ (a + b + 1) ^ b := Nat.pow_le_pow_left (by omega) b
        calc (a + b + 1) * (a + b).factorial
            ≤ (a + b + 1) * (a.factorial * (a + b) ^ b) := Nat.mul_le_mul_left _ ih
          _ ≤ (a + b + 1) * (a.factorial * (a + b + 1) ^ b) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
          _ = a.factorial * ((a + b + 1) ^ b * (a + b + 1)) := by ring
    have hadd : (s + u) + (q - u) = d - 1 := by omega
    rw [← hadd]
    calc ((s + u) + (q - u)).factorial
        ≤ (s + u).factorial * ((s + u) + (q - u)) ^ (q - u) := haux (s + u) (q - u)
      _ ≤ (s + u).factorial * A ^ (q - u) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  -- Multiply both sides by s! * u! * (d - 1)! > 0
  have hpos : 0 < s.factorial * u.factorial * (d - 1).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos u))
      (Nat.factorial_pos (d - 1))
  have hmain : (M - 1).choose s * T.choose u * L ^ q *
      (s.factorial * u.factorial * (d - 1).factorial) ≤
      (M - 1).choose (d - 1) * (s + u).choose s * A ^ q *
      (s.factorial * u.factorial * (d - 1).factorial) := by
    have hMs : (M - 1).choose s * s.factorial = (M - 1).descFactorial s := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hTu : T.choose u * u.factorial = T.descFactorial u := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hMd : (M - 1).choose (d - 1) * (d - 1).factorial = (M - 1).descFactorial (d - 1) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hsu_fac : (s + u).choose s * s.factorial * u.factorial = (s + u).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show s ≤ s + u by omega)
      simpa [Nat.add_sub_cancel_left] using this
    have hAqu : A ^ u * A ^ (q - u) = A ^ q := by
      rw [← pow_add]; congr 1; omega
    calc (M - 1).choose s * T.choose u * L ^ q * (s.factorial * u.factorial * (d - 1).factorial)
        = ((M - 1).choose s * s.factorial * L ^ q) * (T.choose u * u.factorial * (d - 1).factorial) := by ring
      _ = ((M - 1).descFactorial s * L ^ q) * (T.descFactorial u * (d - 1).factorial) := by
          rw [hMs, hTu]
      _ ≤ ((M - 1).descFactorial s * (M - 1 - s).descFactorial q) *
          (A ^ u * ((s + u).factorial * A ^ (q - u))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hdesc_L) (Nat.mul_le_mul hdesc_T hfac_bound)
      _ = (M - 1).descFactorial (d - 1) * ((s + u).factorial * (A ^ u * A ^ (q - u))) := by
          rw [← hdesc_split]; ring
      _ = ((M - 1).choose (d - 1) * (d - 1).factorial) *
          (((s + u).choose s * s.factorial * u.factorial) * A ^ q) := by
          rw [← hMd, ← hsu_fac, hAqu]
      _ = (M - 1).choose (d - 1) * (s + u).choose s * A ^ q *
          (s.factorial * u.factorial * (d - 1).factorial) := by ring
  have hstep := Nat.le_of_mul_le_mul_right hmain hpos
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)) hstep

/-- Analytic proof of Half 1 at `M = M_min` for all `r = t + d ≥ 15` (`2 ≤ d`). -/
lemma F_Bfree_le_analytic {d t : ℕ} (hd : 2 ≤ d) (hr15 : 15 ≤ t + d) :
    let r := t + d
    let M := r * (r - 1) / 2 + 2 * d
    F_Bfree d t M ≤ (M - 1).choose (d - 1) := by
  intro r M
  let A := r + d - 1
  let L := M - d + 1
  have hr2 : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
    have hev : Even (r * (r - 1)) := by
      rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]; exact ⟨k * (k + k - 1), by ring⟩
      · rw [hk]
        refine ⟨(2 * k + 1) * k, ?_⟩
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; ring
    exact Nat.mul_div_cancel' hev.two_dvd
  have h4AL : 4 * A ≤ L := by
    have hM : M = r * (r - 1) / 2 + 2 * d := rfl
    have hL : L = r * (r - 1) / 2 + d + 1 := by omega
    have hA : A + 1 = r + d := by dsimp only [A]; omega
    have hdr : d ≤ r := by omega
    have hr15' : 15 ≤ r := hr15
    have hrr : r * (r - 1) + r = r * r := by
      zify [show 1 ≤ r by omega]; ring
    nlinarith
  have hdM : d ≤ M := by omega
  have hLpos : 0 < L := by omega
  -- Prove each summand s satisfies 2^(d - 1) * term_s ≤ 2^s * (M - 1).choose (d - 1)
  have hterm : ∀ s ∈ Finset.range (d - 1),
      2 ^ (d - 1) * (if d / (s + 1) = 0 then 0 else
        (M - d + s).choose s *
          ∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u) ≤
      2 ^ s * (M - 1).choose (d - 1) := by
    intro s hs
    rw [mem_range] at hs
    split_ifs with hq0
    · simp
    · let q := d - 1 - s
      have hsq : s + q = d - 1 := by omega
      have hDle : d / (s + 1) - 1 ≤ q := by
        -- d / (s + 1) ≤ d - s <=> (s+1)*(d/(s+1)) ≤ (s+1)*(d - s)
        have h1 : (s + 1) * (d / (s + 1)) ≤ d := by
          rw [Nat.mul_comm]; exact Nat.div_mul_le_self d (s + 1)
        have h2 : d ≤ (s + 1) * (d - s) := by
          have : (s + 1) * (d - s) = d + s * (d - 1 - s) := by
            zify [show 1 ≤ d by omega, show s ≤ d by omega, show s ≤ d - 1 by omega]; ring
          omega
        have h3 : d / (s + 1) ≤ d - s := Nat.le_of_mul_le_mul_left (le_trans h1 h2) (by omega)
        omega
      have hTA : t + (d - s + d / (s + 1) - 1) ≤ A := by
        have h1 : d / (s + 1) ≤ d := Nat.div_le_self d (s + 1)
        omega
      have hsum_L : (M - d + s).choose s *
          (∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u) * L ^ q ≤
          (M - 1).choose (d - 1) * (s + d / (s + 1)).choose (s + 1) * A ^ q := by
        rw [Finset.mul_sum, Finset.sum_mul]
        have hstep : ∑ u ∈ Finset.range (d / (s + 1)),
            (M - d + s).choose s * (t + (d - s + d / (s + 1) - 1)).choose u * L ^ q ≤
            ∑ u ∈ Finset.range (d / (s + 1)),
            (M - 1).choose (d - 1) * (s + u).choose s * A ^ q := by
          apply Finset.sum_le_sum
          intro u hu
          rw [mem_range] at hu
          exact half1_term_bound hd (by omega) (by omega) hdM rfl (by omega) (by omega) hTA
        refine le_trans hstep ?_
        have hpull : ∑ u ∈ Finset.range (d / (s + 1)),
            (M - 1).choose (d - 1) * (s + u).choose s * A ^ q =
            (M - 1).choose (d - 1) * (∑ u ∈ Finset.range (d / (s + 1)), (s + u).choose s) * A ^ q := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hpull]
        -- Hockey stick: ∑ u ∈ range k, (s + u).choose s = (s + k).choose (s + 1)
        have hhs : ∀ k : ℕ, ∑ u ∈ Finset.range k, (s + u).choose s = (s + k).choose (s + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, show s + (k + 1) = (s + k) + 1 by omega,
                Nat.choose_succ_succ, Nat.add_comm]
        rw [hhs (d / (s + 1))]
      have hhk : (s + d / (s + 1)).choose (s + 1) ≤ 2 ^ q := hockey_le_pow2 hd (by omega)
      have h4q : 2 ^ q * (2 ^ q * A ^ q) ≤ L ^ q := by
        calc 2 ^ q * (2 ^ q * A ^ q) = (4 * A) ^ q := by
              rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow, mul_pow]; ring
          _ ≤ L ^ q := Nat.pow_le_pow_left h4AL q
      have hfin : 2 ^ (d - 1) * ((M - d + s).choose s *
          ∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u) * L ^ q ≤
          2 ^ s * (M - 1).choose (d - 1) * L ^ q := by
        calc 2 ^ (d - 1) * ((M - d + s).choose s *
              ∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u) * L ^ q
            = 2 ^ s * (2 ^ q * ((M - d + s).choose s *
              (∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u) * L ^ q)) := by
              rw [← hsq, pow_add]; ring
          _ ≤ 2 ^ s * (2 ^ q * ((M - 1).choose (d - 1) * (s + d / (s + 1)).choose (s + 1) * A ^ q)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_L)
          _ ≤ 2 ^ s * (2 ^ q * ((M - 1).choose (d - 1) * 2 ^ q * A ^ q)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhk)))
          _ = 2 ^ s * (M - 1).choose (d - 1) * (2 ^ q * (2 ^ q * A ^ q)) := by ring
          _ ≤ 2 ^ s * (M - 1).choose (d - 1) * L ^ q := Nat.mul_le_mul_left _ h4q
      exact Nat.le_of_mul_le_mul_right hfin (pow_pos hLpos q)
  have hsum2 : 2 ^ (d - 1) * F_Bfree d t M ≤
      (∑ s ∈ Finset.range (d - 1), 2 ^ s) * (M - 1).choose (d - 1) := by
    unfold F_Bfree
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hgeom : ∑ s ∈ Finset.range (d - 1), 2 ^ s ≤ 2 ^ (d - 1) := by
    have haux : ∀ k : ℕ, ∑ s ∈ Finset.range k, 2 ^ s + 1 = 2 ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have := haux (d - 1); omega
  have hfinal : 2 ^ (d - 1) * F_Bfree d t M ≤ 2 ^ (d - 1) * (M - 1).choose (d - 1) :=
    le_trans hsum2 (Nat.mul_le_mul_right _ hgeom)
  exact Nat.le_of_mul_le_mul_left hfinal (pow_pos (by omega) (d - 1))

/-- Finite checker for Half 1 at `M = M_min` with `2 ≤ d` and `t + d ≤ 14`. -/
def checkHalf1Pair (d t : ℕ) : Bool :=
  let r := t + d
  let M := r * (r - 1) / 2 + 2 * d
  let lhs := (List.range (d - 1)).foldl (fun acc s =>
    let q := d / (s + 1)
    if q == 0 then acc else
    let inner := (List.range q).foldl (fun a u => a + chooseIter (t + (d - s + q - 1)) u) 0
    acc + chooseIter (M - d + s) s * inner) 0
  lhs ≤ chooseIter (M - 1) (d - 1)

def checkHalf1All : Bool :=
  (List.range 15).all fun d =>
    if d < 2 then true else
    (List.range (15 - d)).all fun t => checkHalf1Pair d t

lemma half1_fin_ok : checkHalf1All = true := by decide

lemma foldl_add_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    ∀ acc : ℕ, (List.range n).foldl (fun a i => a + f i) acc =
      acc + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => intro acc; simp
  | succ k ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih acc, Finset.sum_range_succ, Nat.add_assoc]

lemma checkHalf1Pair_sound {d t : ℕ} (h : checkHalf1Pair d t = true) :
    let r := t + d
    let M := r * (r - 1) / 2 + 2 * d
    F_Bfree d t M ≤ (M - 1).choose (d - 1) := by
  dsimp only [checkHalf1Pair] at h
  simp only [decide_eq_true_eq] at h
  rw [chooseIter_eq] at h
  refine le_trans ?_ h
  unfold F_Bfree
  let r := t + d
  let M := r * (r - 1) / 2 + 2 * d
  have hfold := foldl_add_eq_sum (fun s =>
    if d / (s + 1) = 0 then 0 else
      chooseIter (M - d + s) s *
        ∑ u ∈ Finset.range (d / (s + 1)), chooseIter (t + (d - s + d / (s + 1) - 1)) u)
    (d - 1) 0
  have hstep : (List.range (d - 1)).foldl (fun acc s =>
      let q := d / (s + 1)
      if q == 0 then acc else
      let inner := (List.range q).foldl (fun a u => a + chooseIter (t + (d - s + q - 1)) u) 0
      acc + chooseIter (M - d + s) s * inner) 0 =
      ∑ s ∈ Finset.range (d - 1),
        if d / (s + 1) = 0 then 0 else
          (M - d + s).choose s *
            ∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u := by
    have heq_fn : (fun (acc s : ℕ) =>
        let q := d / (s + 1)
        if q == 0 then acc else
        let inner := (List.range q).foldl (fun a u => a + chooseIter (t + (d - s + q - 1)) u) 0
        acc + chooseIter (M - d + s) s * inner) =
      (fun acc s => acc +
        (if d / (s + 1) = 0 then 0 else
          chooseIter (M - d + s) s *
            ∑ u ∈ Finset.range (d / (s + 1)), chooseIter (t + (d - s + d / (s + 1) - 1)) u)) := by
      funext acc s
      by_cases hq : d / (s + 1) = 0
      · simp [hq]
      · simp only [beq_iff_eq, hq, ↓reduceIte]
        rw [foldl_add_eq_sum, Nat.zero_add]
    rw [heq_fn, hfold, Nat.zero_add]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs
    · rfl
    · rw [chooseIter_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro u _; exact chooseIter_eq _ _
  rw [hstep]

lemma F_Bfree_le_all {d t M : ℕ} (hd : 2 ≤ d)
    (hM : (t + d) * (t + d - 1) / 2 + 2 * d ≤ M) :
    F_Bfree d t M ≤ (M - 1).choose (d - 1) := by
  let M₀ := (t + d) * (t + d - 1) / 2 + 2 * d
  apply F_Bfree_le_of_ge hd (by omega) hM
  by_cases hr15 : 15 ≤ t + d
  · exact F_Bfree_le_analytic hd hr15
  · have hpair : checkHalf1Pair d t = true := by
      have hall := half1_fin_ok
      unfold checkHalf1All at hall
      rw [List.all_eq_true] at hall
      have hd15 : d ∈ List.range 15 := List.mem_range.mpr (by omega)
      have h1 := hall d hd15
      have hnot : ¬ d < 2 := by omega
      simp only [hnot, ↓reduceIte, List.all_eq_true] at h1
      exact h1 t (List.mem_range.mpr (by omega))
    exact checkHalf1Pair_sound hpair

/-- Half 1 theorem: for any `C ⊆ {1, ..., N}` with `|C| = r` and `∑ C = tri r + d` (`d ≤ r`,
`tri r + d ≤ N`), we have `E N C ≤ E N (prefComp r d)`. -/
theorem half1_E_le {N r d : ℕ} {C : Finset ℕ}
    (hC : C ⊆ Finset.Icc 1 N) (hcard : C.card = r)
    (hsum : ∑ x ∈ C, x = tri r + d) (hdr : d ≤ r) (hmN : tri r + d ≤ N) :
    E N C ≤ E N (prefComp r d) := by
  have hpos : ∀ x ∈ C, 1 ≤ x := fun x hx => (mem_Icc.mp (hC hx)).1
  by_cases hd2 : d < 2
  · -- When d = 0 or d = 1, C = prefComp r d uniquely!
    have hEq : C = prefComp r d := by
      have hpref := forced_prefix hpos hcard hsum hdr
      by_cases hd0 : d = 0
      · subst hd0
        have h1 : Finset.Icc 1 r ⊆ C := by simpa using hpref
        have h2 := Finset.eq_of_subset_of_card_le h1 (by rw [card_Icc_one, hcard])
        simpa [prefComp] using h2.symm
      · have hd1 : d = 1 := by omega
        subst hd1
        have h1 : Finset.Icc 1 (r - 1) ⊆ C := hpref
        have hsdiff_card : (C \ Finset.Icc 1 (r - 1)).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card h1
          rw [card_Icc_one, hcard] at this; omega
        rcases Finset.card_eq_one.mp hsdiff_card with ⟨y, hy⟩
        have hsum_split := Finset.sum_sdiff h1 (f := id)
        simp only [id_eq] at hsum_split
        rw [hy, Finset.sum_singleton, sum_Icc_one, ← tri_eq_choose, hsum] at hsum_split
        have htr : tri r = tri (r - 1) + r := by
          have hr1 : 1 ≤ r := by omega
          have := tri_succ (r - 1)
          rwa [show r - 1 + 1 = r by omega] at this
        have hy_eq : y = r + 1 := by omega
        have hCu : C = Finset.Icc 1 (r - 1) ∪ {r + 1} := by
          rw [← hy_eq, ← hy, Finset.union_sdiff_of_subset h1]
        rw [hCu]
        ext x; simp only [prefComp, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
                          mem_union, mem_Icc, mem_singleton, mem_erase]
        omega
    rw [hEq]
  · -- Main case: 2 ≤ d ≤ r
    have hd : 2 ≤ d := by omega
    let t := r - d
    let M := N - t
    have htM : t + M = N := by
      have htr : r ≤ tri r := by
        cases r with
        | zero => simp [tri]
        | succ k => rw [tri_succ]; omega
      omega
    have hprefC : Finset.Icc 1 t ⊆ C := forced_prefix hpos hcard hsum hdr
    let B := (C \ Finset.Icc 1 t).image (· - t)
    let P := Finset.Icc 2 (d + 1)
    have hBsub : B ⊆ Finset.Icc 1 M := by
      intro z hz; rw [mem_image] at hz
      rcases hz with ⟨x, hx, rfl⟩
      rw [mem_sdiff] at hx
      have hxI := mem_Icc.mp (hC hx.1)
      have hxt : t < x := by
        by_contra hle; exact hx.2 (mem_Icc.mpr ⟨hxI.1, not_lt.mp hle⟩)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hBcard : B.card = d := by
      have hinj : Set.InjOn (· - t) ((C \ Finset.Icc 1 t : Finset ℕ) : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        simp only [mem_coe, mem_sdiff] at hx hy
        have hx1 := (mem_Icc.mp (hC hx.1)).1
        have hy1 := (mem_Icc.mp (hC hy.1)).1
        have hxt : t < x := by by_contra h; exact hx.2 (mem_Icc.mpr ⟨hx1, not_lt.mp h⟩)
        have hyt : t < y := by by_contra h; exact hy.2 (mem_Icc.mpr ⟨hy1, not_lt.mp h⟩)
        omega
      rw [Finset.card_image_of_injOn hinj]
      have hs := Finset.card_sdiff_add_card_eq_card hprefC
      rw [card_Icc_one, hcard] at hs; omega
    have hBsum : ∑ z ∈ B, z = tri d + d := by
      have hinj : Set.InjOn (· - t) ((C \ Finset.Icc 1 t : Finset ℕ) : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        simp only [mem_coe, mem_sdiff] at hx hy
        have hx1 := (mem_Icc.mp (hC hx.1)).1
        have hy1 := (mem_Icc.mp (hC hy.1)).1
        have hxt : t < x := by by_contra h; exact hx.2 (mem_Icc.mpr ⟨hx1, not_lt.mp h⟩)
        have hyt : t < y := by by_contra h; exact hy.2 (mem_Icc.mpr ⟨hy1, not_lt.mp h⟩)
        omega
      rw [Finset.sum_image hinj]
      have hadd_t : ∑ x ∈ C \ Finset.Icc 1 t, (x - t) + d * t = ∑ x ∈ C \ Finset.Icc 1 t, x := by
        have hcd : (C \ Finset.Icc 1 t).card = d := by
          have hs := Finset.card_sdiff_add_card_eq_card hprefC
          rw [card_Icc_one, hcard] at hs; omega
        rw [← hcd, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx; rw [mem_sdiff] at hx
        have hx1 := (mem_Icc.mp (hC hx.1)).1
        have hxt : t < x := by by_contra h; exact hx.2 (mem_Icc.mpr ⟨hx1, not_lt.mp h⟩)
        omega
      have hsplit := Finset.sum_sdiff hprefC (f := id)
      simp only [id_eq] at hsplit
      rw [sum_Icc_one, ← tri_eq_choose, hsum] at hsplit
      have h2r := two_mul_tri r
      have h2t := two_mul_tri t
      have h2d := two_mul_tri d
      have hrtd : r = t + d := by omega
      nlinarith
    have hCeq : C = Finset.Icc 1 t ∪ B.image (· + t) := by
      ext x
      simp only [B, mem_union, mem_image, mem_sdiff]
      constructor
      · intro hx
        by_cases hxt : x ∈ Finset.Icc 1 t
        · exact Or.inl hxt
        · refine Or.inr ⟨x - t, ⟨x, ⟨hx, hxt⟩, rfl⟩, ?_⟩
          have hx1 := (mem_Icc.mp (hC hx)).1
          have : t < x := by by_contra h; exact hxt (mem_Icc.mpr ⟨hx1, not_lt.mp h⟩)
          omega
      · rintro (hxt | ⟨z, ⟨y, ⟨hyC, hyt⟩, rfl⟩, rfl⟩)
        · exact hprefC hxt
        · have hy1 := (mem_Icc.mp (hC hyC)).1
          have : t < y := by by_contra h; exact hyt (mem_Icc.mpr ⟨hy1, not_lt.mp h⟩)
          have heq : y - t + t = y := by omega
          rwa [heq]
    have hPeq : prefComp r d = Finset.Icc 1 t ∪ P.image (· + t) := by
      ext x
      simp only [prefComp, show d ≠ 0 by omega, ↓reduceIte, P, mem_erase, mem_Icc,
                 mem_union, mem_image]
      constructor
      · rintro ⟨hne, hx1, hxr⟩
        by_cases hxt : x ≤ t
        · exact Or.inl ⟨hx1, hxt⟩
        · exact Or.inr ⟨x - t, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨hx1, hxt⟩ | ⟨z, ⟨hz2, hzd⟩, rfl⟩)
        · exact ⟨by omega, hx1, by omega⟩
        · exact ⟨by omega, by omega, by omega⟩
    have hMmin : (t + d) * (t + d - 1) / 2 + 2 * d ≤ M := by
      have h2r := two_mul_tri r
      have htd : t + d = r := by omega
      rw [htd]
      have hrr : r * (r - 1) / 2 + r = tri r := by
        have h1 : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
          have hev : Even (r * (r - 1)) := by
            rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
            · rw [hk]; exact ⟨k * (k + k - 1), by ring⟩
            · rw [hk]
              refine ⟨(2 * k + 1) * k, ?_⟩
              have : 2 * k + 1 - 1 = 2 * k := by omega
              rw [this]; ring
          exact Nat.mul_div_cancel' hev.two_dvd
        have hrel : r * (r - 1) + 2 * r = r * (r + 1) := by
          zify [show 1 ≤ r by omega]; ring
        nlinarith
      omega
    have hPsub : P ⊆ Finset.Icc 1 M := by
      intro x hx; rw [mem_Icc] at hx ⊢
      exact ⟨by omega, by omega⟩
    have hPcard : P.card = d := by simp [P, Nat.card_Icc]
    by_cases hBP : B = P
    · rw [hCeq, hPeq, hBP]
    · -- Since B ≠ P and ∑ B = tri d + d, we must have 1 ∈ B!
      have h1B : 1 ∈ B := by
        by_contra h1not
        have hge2 : ∀ z ∈ B, 2 ≤ z := by
          intro z hz
          have hz1 := (mem_Icc.mp (hBsub hz)).1
          have hne1 : z ≠ 1 := fun h => h1not (h ▸ hz)
          omega
        let eB := B.orderEmbOfFin hBcard
        have hstep : ∀ i : Fin d, i.1 + 2 ≤ eB i := by
          intro ⟨j, hj⟩
          induction j with
          | zero => simpa using hge2 _ (Finset.orderEmbOfFin_mem B hBcard ⟨0, hj⟩)
          | succ j ih =>
            have hlt : eB ⟨j, by omega⟩ < eB ⟨j + 1, hj⟩ :=
              eB.strictMono (by simp [Fin.lt_def])
            have hprev := ih (by omega); dsimp only at hprev ⊢; omega
        have hsum_eB : ∑ z ∈ B, z = ∑ i : Fin d, eB i := by
          symm
          apply Finset.sum_bij (fun i _ => eB i)
          · intro i _; exact Finset.orderEmbOfFin_mem B hBcard i
          · intro i₁ _ i₂ _ h; exact eB.injective h
          · intro x hx
            have hxr : x ∈ Set.range eB := by rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hxr with ⟨i, rfl⟩; exact ⟨i, mem_univ _, rfl⟩
          · intro _ _; rfl
        have hsum_P : ∑ i : Fin d, (i.1 + 2) = tri d + d := by
          have : ∑ i : Fin d, (i.1 + 2) = (∑ i : Fin d, (i.1 + 1)) + ∑ _i : Fin d, 1 := by
            rw [← Finset.sum_add_distrib]
          rw [this, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_one]
          have htri : ∑ i : Fin d, (i.1 + 1) = tri d := by
            rw [tri_eq_choose, ← sum_Icc_one]
            apply Finset.sum_bij (fun i _ => i.1 + 1)
            · intro i _; exact mem_Icc.mpr ⟨by omega, by omega⟩
            · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
            · intro x hx; rw [mem_Icc] at hx; exact ⟨⟨x - 1, by omega⟩, mem_univ _, by dsimp only; omega⟩
            · intro _ _; rfl
          rw [htri]
        have heq_all : ∀ i : Fin d, eB i = i.1 + 2 := by
          have hle_sum : ∑ i : Fin d, (i.1 + 2) = ∑ i : Fin d, eB i := by
            rw [hsum_P, ← hsum_eB, hBsum]
          intro i
          by_contra hne
          have hlt : i.1 + 2 < eB i := lt_of_le_of_ne (hstep i) (Ne.symm hne)
          have hstrict := Finset.sum_lt_sum (fun j _ => hstep j) ⟨i, mem_univ _, hlt⟩
          omega
        apply hBP
        ext z
        constructor
        · intro hz
          have hzr : z ∈ Set.range eB := by rw [Finset.range_orderEmbOfFin]; exact hz
          rcases hzr with ⟨i, rfl⟩
          rw [heq_all i]; exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro hz
          rw [mem_Icc] at hz
          have hze := heq_all ⟨z - 2, by omega⟩
          dsimp only at hze
          have hz_eq : z = eB ⟨z - 2, by omega⟩ := by omega
          rw [hz_eq]; exact Finset.orderEmbOfFin_mem B hBcard _
      -- Compare via validSet cards!
      have hvC := validCard_add_E N C
      have hvP := validCard_add_E N (prefComp r d)
      suffices hval : (validSet N (prefComp r d)).card ≤ (validSet N C).card by omega
      rw [← htM, hCeq, hPeq, validSet_prefix_card hBsub hBcard, validSet_prefix_card hPsub hPcard]
      -- Use validCard + exclCard = M.choose k for each k ∈ Icc d M!
      have htot_eq : ∀ Q : Finset ℕ,
          ∑ k ∈ Finset.Icc d M, alpha t (k - d) * (validCard M Q k).card +
          ∑ k ∈ Finset.Icc d M, alpha t (k - d) * (exclCard M Q k).card =
          ∑ k ∈ Finset.Icc d M, alpha t (k - d) * M.choose k := by
        intro Q
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [← Nat.mul_add, validCard_add_exclCard]
      have h1 := htot_eq B
      have h2 := htot_eq P
      suffices hexcl :
          ∑ k ∈ Finset.Icc d M, alpha t (k - d) * (exclCard M B k).card ≤
          ∑ k ∈ Finset.Icc d M, alpha t (k - d) * (exclCard M P k).card by omega
      -- RHS ≥ (M - 1).choose (d - 1)
      have hRHS : (M - 1).choose (d - 1) ≤
          ∑ k ∈ Finset.Icc d M, alpha t (k - d) * (exclCard M P k).card := by
        have hd_mem : d ∈ Finset.Icc d M := mem_Icc.mpr ⟨le_rfl, by omega⟩
        calc (M - 1).choose (d - 1)
            = 1 * (M - 1).choose (d - 1) := (Nat.one_mul _).symm
          _ ≤ alpha t (d - d) * (exclCard M P d).card := by
              rw [Nat.sub_self]
              exact Nat.mul_le_mul (alpha_zero_ge_one t) (exclCard_P_ge hd (by omega))
          _ ≤ ∑ k ∈ Finset.Icc d M, alpha t (k - d) * (exclCard M P k).card :=
              Finset.single_le_sum (f := fun k => alpha t (k - d) * (exclCard M P k).card)
                (fun _ _ => Nat.zero_le _) hd_mem
      refine le_trans ?_ (le_trans (F_Bfree_le_all hd hMmin) hRHS)
      -- Bound LHS ≤ F_Bfree d t M!
      let eB := B.orderEmbOfFin hBcard
      have hBpos : ∀ x ∈ B, 1 ≤ x := fun x hx => (mem_Icc.mp (hBsub hx)).1
      -- Bound each b_j = eB j: (d - j) * (b_j - (j + 1)) ≤ d
      have hbj_bound : ∀ j : Fin d, (d - j.1) * (eB j - (j.1 + 1)) ≤ d := by
        intro j
        have hdiff_mono : ∀ i : Fin d, j ≤ i → eB j - (j.1 + 1) ≤ eB i - (i.1 + 1) := by
          intro ⟨m, hm⟩ hjm
          induction m with
          | zero =>
            rw [Fin.le_def] at hjm; dsimp only at hjm
            have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            subst hj0; exact le_rfl
          | succ m ih =>
            rw [Fin.le_def] at hjm; dsimp only at hjm
            by_cases hjeq : j.1 = m + 1
            · have : j = ⟨m + 1, hm⟩ := Fin.ext hjeq
              subst this; exact le_rfl
            · have hprev := ih (by omega) (show j ≤ ⟨m, by omega⟩ by
                simp only [Fin.le_def]; omega)
              have hlt : eB ⟨m, by omega⟩ < eB ⟨m + 1, hm⟩ :=
                eB.strictMono (by simp [Fin.lt_def])
              have hge1 := orderEmb_ge_succ hBcard hBpos ⟨m, by omega⟩
              change m + 1 ≤ eB ⟨m, by omega⟩ at hge1
              dsimp only at hprev ⊢
              omega
        have hsum_diff : ∑ i : Fin d, (eB i - (i.1 + 1)) = d := by
          have hadd : ∑ i : Fin d, (eB i - (i.1 + 1)) + ∑ i : Fin d, (i.1 + 1) =
              ∑ i : Fin d, eB i := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            have hge := orderEmb_ge_succ hBcard hBpos i
            change i.1 + 1 ≤ eB i at hge
            omega
          have htri : ∑ i : Fin d, (i.1 + 1) = tri d := by
            rw [tri_eq_choose, ← sum_Icc_one]
            apply Finset.sum_bij (fun i _ => i.1 + 1)
            · intro i _; exact mem_Icc.mpr ⟨by omega, by omega⟩
            · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
            · intro x hx; rw [mem_Icc] at hx; exact ⟨⟨x - 1, by omega⟩, mem_univ _, by dsimp only; omega⟩
            · intro _ _; rfl
          have hse : ∑ i : Fin d, eB i = ∑ z ∈ B, z := by
            apply Finset.sum_bij (fun i _ => eB i)
            · intro i _; exact Finset.orderEmbOfFin_mem B hBcard i
            · intro i₁ _ i₂ _ h; exact eB.injective h
            · intro x hx
              have hxr : x ∈ Set.range eB := by rw [Finset.range_orderEmbOfFin]; exact hx
              rcases hxr with ⟨i, rfl⟩; exact ⟨i, mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [htri, hse, hBsum] at hadd; omega
        have htail : (d - j.1) * (eB j - (j.1 + 1)) ≤
            ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => j ≤ i),
              (eB i - (i.1 + 1)) := by
          have hcf : ((Finset.univ : Finset (Fin d)).filter (fun i => j ≤ i)).card = d - j.1 := by
            have h2 : (Finset.univ.filter (fun i : Fin d => j ≤ i)).card =
                (Finset.Ico j.1 d).card := by
              apply Finset.card_bij (fun i _ => i.1)
              · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
                exact mem_Ico.mpr ⟨hi, i.2⟩
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro k hk; rw [mem_Ico] at hk
                exact ⟨⟨k, hk.2⟩, mem_filter.mpr ⟨mem_univ _, hk.1⟩, rfl⟩
            rw [h2, Nat.card_Ico]
          calc (d - j.1) * (eB j - (j.1 + 1))
              = ∑ _i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => j ≤ i),
                  (eB j - (j.1 + 1)) := by rw [Finset.sum_const, hcf, smul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum (fun i hi => hdiff_mono i (mem_filter.mp hi).2)
        have hle := Finset.sum_le_univ_sum_of_nonneg
          (f := fun i : Fin d => eB i - (i.1 + 1))
          (s := (Finset.univ : Finset (Fin d)).filter (fun i => j ≤ i))
          (fun _ => Nat.zero_le _)
        rw [hsum_diff] at hle
        exact le_trans htail hle
      -- Bound each k-summand via exclCard_le_sum and alpha_le_sum_choose, then swap sums!
      have hstep1 : ∑ k ∈ Finset.Icc d M, alpha t (k - d) * (exclCard M B k).card ≤
          ∑ k ∈ Finset.Icc d M,
            (∑ i ∈ Finset.range (k - d + 1), t.choose i) * (eB ⟨d - 1, by omega⟩ - 1).choose k +
          ∑ j : Fin (d - 2),
            (M + 1 - eB ⟨j.1 + 2, by omega⟩).choose (d - 2 - j.1) *
            ∑ k ∈ Finset.Icc d M,
              (∑ i ∈ Finset.range (k - d + 1), t.choose i) *
                (eB ⟨j.1 + 1, by omega⟩ - 1).choose (k - (d - 2 - j.1)) := by
        calc ∑ k ∈ Finset.Icc d M, alpha t (k - d) * (exclCard M B k).card
            ≤ ∑ k ∈ Finset.Icc d M,
                (∑ i ∈ Finset.range (k - d + 1), t.choose i) *
                ((eB ⟨d - 1, by omega⟩ - 1).choose k +
                  ∑ j : Fin (d - 2),
                    (eB ⟨j.1 + 1, by omega⟩ - 1).choose (k - (d - 2 - j.1)) *
                      (M + 1 - eB ⟨j.1 + 2, by omega⟩).choose (d - 2 - j.1)) := by
              apply Finset.sum_le_sum
              intro k hk
              exact Nat.mul_le_mul (alpha_le_sum_choose t (k - d))
                (exclCard_le_sum hBsub hBcard hd (mem_Icc.mp hk).1 h1B)
          _ = ∑ k ∈ Finset.Icc d M,
                ((∑ i ∈ Finset.range (k - d + 1), t.choose i) * (eB ⟨d - 1, by omega⟩ - 1).choose k +
                 ∑ j : Fin (d - 2),
                   (M + 1 - eB ⟨j.1 + 2, by omega⟩).choose (d - 2 - j.1) *
                     ((∑ i ∈ Finset.range (k - d + 1), t.choose i) *
                       (eB ⟨j.1 + 1, by omega⟩ - 1).choose (k - (d - 2 - j.1)))) := by
              apply Finset.sum_congr rfl; intro k _
              rw [Nat.mul_add, Finset.mul_sum]
              congr 1; apply Finset.sum_congr rfl; intro j _; ring
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_comm]
              congr 1; apply Finset.sum_congr rfl; intro j _
              rw [← Finset.mul_sum]
      refine le_trans hstep1 ?_
      -- Unify s = 0 (j = d - 1) and s = d - 2 - j.1 (j : Fin (d - 2)) into F_Bfree d t M!
      have hinner_bound : ∀ (j : ℕ) (hjd : j < d),
          let s := d - 1 - j
          let b := eB ⟨j, hjd⟩
          ∑ k ∈ Finset.Icc d M,
            (∑ i ∈ Finset.range (k - d + 1), t.choose i) * (b - 1).choose (k - s) ≤
          if d / (s + 1) = 0 then 0 else
            ∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u := by
        intro j hjd s b
        have hs_def : s = d - 1 - j := rfl
        have hb_ge : j + 1 ≤ b := orderEmb_ge_succ hBcard hBpos ⟨j, hjd⟩
        have hb_le : b - (j + 1) ≤ d / (s + 1) := by
          have h1 := hbj_bound ⟨j, hjd⟩
          have hdj : d - j = s + 1 := by omega
          rw [hdj] at h1
          exact (Nat.le_div_iff_mul_le (by omega : 0 < s + 1)).mpr (by rw [Nat.mul_comm]; exact h1)
        by_cases hbj : b = j + 1
        · have hzero : ∑ k ∈ Finset.Icc d M,
              (∑ i ∈ Finset.range (k - d + 1), t.choose i) * (b - 1).choose (k - s) = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            rw [mem_Icc] at hk
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero]
          rw [hzero]; exact Nat.zero_le _
        · have hjb2 : j + 2 ≤ b := by omega
          have hqpos : d / (s + 1) ≠ 0 := by omega
          simp only [hqpos, ↓reduceIte]
          have hsum_le : ∑ k ∈ Finset.Icc d M,
              (∑ i ∈ Finset.range (k - d + 1), t.choose i) * (b - 1).choose (k - s) ≤
              ∑ e ∈ Finset.range (b - (j + 1)),
                (∑ i ∈ Finset.range (e + 1), t.choose i) * (b - 1).choose (e + (j + 1)) := by
            have hfilter : ∑ k ∈ Finset.Icc d M,
                (∑ i ∈ Finset.range (k - d + 1), t.choose i) * (b - 1).choose (k - s) =
                ∑ k ∈ (Finset.Icc d M).filter (fun k => k - d < b - (j + 1)),
                  (∑ i ∈ Finset.range (k - d + 1), t.choose i) * (b - 1).choose (k - s) := by
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro k hk hnot
              rw [mem_filter] at hnot
              have hnot2 : ¬ (k - d < b - (j + 1)) := fun h => hnot ⟨hk, h⟩
              have hkd := (mem_Icc.mp hk).1
              have hgt : b - 1 < k - s := by omega
              rw [Nat.choose_eq_zero_of_lt hgt, Nat.mul_zero]
            rw [hfilter]
            let F := (Finset.Icc d M).filter (fun k => k - d < b - (j + 1))
            have hreidx : ∑ k ∈ F,
                (∑ i ∈ Finset.range (k - d + 1), t.choose i) * (b - 1).choose (k - s) =
                ∑ e ∈ F.image (fun k => k - d),
                  (∑ i ∈ Finset.range (e + 1), t.choose i) * (b - 1).choose (e + (j + 1)) := by
              rw [Finset.sum_image]
              · apply Finset.sum_congr rfl
                intro k hk
                have hkd := (mem_Icc.mp (mem_filter.mp hk).1).1
                have hks : k - s = k - d + (j + 1) := by omega
                rw [hks]
              · intro k₁ hk₁ k₂ hk₂ heq
                dsimp only at heq
                have h1 := (mem_Icc.mp (mem_filter.mp hk₁).1).1
                have h2 := (mem_Icc.mp (mem_filter.mp hk₂).1).1
                omega
            rw [hreidx]
            apply Finset.sum_le_sum_of_subset
            intro e he
            rw [mem_image] at he
            rcases he with ⟨k, hk, rfl⟩
            exact mem_range.mpr (mem_filter.mp hk).2
          exact le_trans hsum_le (by
            rw [vandermonde_collapse t b (j + 1) hjb2]
            have hrange : b - (j + 1) ≤ d / (s + 1) := hb_le
            have hb_ub : b - 1 ≤ d - s + d / (s + 1) - 1 := by omega
            calc ∑ u ∈ Finset.range (b - (j + 1)), (t + (b - 1)).choose u
                ≤ ∑ u ∈ Finset.range (d / (s + 1)), (t + (b - 1)).choose u :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono hrange)
              _ ≤ ∑ u ∈ Finset.range (d / (s + 1)), (t + (d - s + d / (s + 1) - 1)).choose u :=
                  Finset.sum_le_sum (fun u _ => Nat.choose_le_choose u (by omega)))
      unfold F_Bfree
      conv_rhs => rw [show d - 1 = (d - 2) + 1 by omega, Finset.sum_range_succ', Nat.add_comm]
      apply Nat.add_le_add
      · -- s = 0 (j = d - 1)
        have h0 := hinner_bound (d - 1) (by omega)
        simp only [Nat.sub_self, Nat.sub_zero, Nat.add_zero, Nat.choose_zero_right, Nat.one_mul] at h0 ⊢
        exact h0
      · -- s ∈ 1..d-2 ↔ j : Fin (d - 2) via k = d - 3 - j.1 (so k + 1 = d - 2 - j.1)
        have hreindex : ∑ j : Fin (d - 2),
            (M + 1 - eB ⟨j.1 + 2, by omega⟩).choose (d - 2 - j.1) *
            ∑ m ∈ Finset.Icc d M,
              (∑ i ∈ Finset.range (m - d + 1), t.choose i) *
                (eB ⟨j.1 + 1, by omega⟩ - 1).choose (m - (d - 2 - j.1)) =
            ∑ k : Fin (d - 2),
              (M + 1 - eB ⟨d - 1 - k.1, by omega⟩).choose (k.1 + 1) *
              ∑ m ∈ Finset.Icc d M,
                (∑ i ∈ Finset.range (m - d + 1), t.choose i) *
                  (eB ⟨d - 2 - k.1, by omega⟩ - 1).choose (m - (k.1 + 1)) := by
          apply Finset.sum_bij (fun j _ => (⟨d - 3 - j.1, by omega⟩ : Fin (d - 2)))
          · intro _ _; exact mem_univ _
          · intro j₁ _ j₂ _ h
            have hv := congrArg Fin.val h; dsimp only at hv
            exact Fin.ext (by omega)
          · intro k _
            refine ⟨⟨d - 3 - k.1, by omega⟩, mem_univ _, Fin.ext (by dsimp only; omega)⟩
          · intro j _
            have h1 : d - 1 - (d - 3 - j.1) = j.1 + 2 := by omega
            have h2 : d - 2 - (d - 3 - j.1) = j.1 + 1 := by omega
            have h3 : (d - 3 - j.1) + 1 = d - 2 - j.1 := by omega
            simp only [h1, h2, h3]
        have hrange_eq :
            ∑ k ∈ Finset.range (d - 2),
              (if d / (k + 1 + 1) = 0 then 0 else
                (M - d + (k + 1)).choose (k + 1) *
                  ∑ u ∈ Finset.range (d / (k + 1 + 1)),
                    (t + (d - (k + 1) + d / (k + 1 + 1) - 1)).choose u) =
            ∑ k : Fin (d - 2),
              (if d / (k.1 + 1 + 1) = 0 then 0 else
                (M - d + (k.1 + 1)).choose (k.1 + 1) *
                  ∑ u ∈ Finset.range (d / (k.1 + 1 + 1)),
                    (t + (d - (k.1 + 1) + d / (k.1 + 1 + 1) - 1)).choose u) := by
          rw [← Fin.sum_univ_eq_sum_range]
        rw [hreindex, hrange_eq]
        apply Finset.sum_le_sum
        intro k _
        let j := d - 2 - k.1
        have hjd : j < d := by omega
        have hinner := hinner_bound j hjd
        have hs_eq : d - 1 - j = k.1 + 1 := by omega
        simp only [hs_eq] at hinner
        have hbj1 : d - 1 - k.1 + 1 ≤ eB ⟨d - 1 - k.1, by omega⟩ :=
          orderEmb_ge_succ hBcard hBpos ⟨d - 1 - k.1, by omega⟩
        have hM_le : M + 1 - eB ⟨d - 1 - k.1, by omega⟩ ≤ M - d + (k.1 + 1) := by omega
        have hch_le : (M + 1 - eB ⟨d - 1 - k.1, by omega⟩).choose (k.1 + 1) ≤
            (M - d + (k.1 + 1)).choose (k.1 + 1) := Nat.choose_le_choose _ hM_le
        split_ifs at hinner ⊢ with hq0
        · have h0 : ∑ m ∈ Finset.Icc d M,
              (∑ i ∈ Finset.range (m - d + 1), t.choose i) *
                (eB ⟨j, hjd⟩ - 1).choose (m - (k.1 + 1)) = 0 :=
            Nat.le_zero.mp hinner
          rw [h0, Nat.mul_zero]
        · exact Nat.mul_le_mul hch_le hinner

/-! ### Part 3: Half 2 (`2 ≤ |C| < r_max(m)`) -/

/-- Upper bound on the `(k - 1 - s)`-th element of a strictly increasing set of sum `m`. -/
def cmax (m s : ℕ) : ℕ := (m - tri s) / (s + 1)

/-- Binomial step identity `(n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k`. -/
lemma choose_succ_mul_sub {n k : ℕ} (hkn : k ≤ n) :
    (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
  have h1 := Nat.choose_symm (show k ≤ n + 1 by omega)
  have h2 := Nat.choose_symm hkn
  rw [← h1, ← h2]
  have h3 : n + 1 - k = (n - k) + 1 := by omega
  rw [h3]
  linarith [Nat.add_one_mul_choose_eq n (n - k)]

/-- Unimodality lower bound: `N.choose 2 ≤ N.choose R` for `2 ≤ R ≤ N - 2`. -/
lemma choose_two_le_choose {N R : ℕ} (hR2 : 2 ≤ R) (hRN : R + 2 ≤ N) :
    N.choose 2 ≤ N.choose R := by
  have hstep : ∀ k : ℕ, 2 * k + 1 ≤ N → N.choose k ≤ N.choose (k + 1) := by
    intro k hk
    have hmul := Nat.choose_succ_right_eq N k
    have hle : N.choose k * (k + 1) ≤ N.choose (k + 1) * (k + 1) := by
      rw [hmul]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right hle (by omega)
  have hhalf : ∀ j : ℕ, 2 ≤ j → 2 * j ≤ N → N.choose 2 ≤ N.choose j := by
    intro j hj2 hjN
    induction j, hj2 using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact le_trans (ih (by omega)) (hstep k (by omega))
  by_cases h2R : 2 * R ≤ N
  · exact hhalf R hR2 h2R
  · rw [← Nat.choose_symm (show R ≤ N by omega)]
    exact hhalf (N - R) (by omega) (by omega)

/-- Elementary `e`-bound in `ℕ`: `(R + 1) ^ R ≤ 3 * R ^ R`. -/
lemma pow_succ_le_three_mul (R : ℕ) : (R + 1) ^ R ≤ 3 * R ^ R := by
  cases R with
  | zero => decide
  | succ m =>
    set R := m + 1
    have hfac2 : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        have h1 : n + 1 - 1 = (n - 1) + 1 := by omega
        rw [h1, pow_succ, Nat.factorial_succ]
        calc 2 ^ (n - 1) * 2 ≤ n.factorial * 2 := Nat.mul_le_mul_right 2 ih
          _ = 2 * n.factorial := Nat.mul_comm _ _
          _ ≤ (n + 1) * n.factorial := Nat.mul_le_mul_right _ (by omega)
    have hterm : ∀ k : ℕ, 1 ≤ k → k ≤ R → 2 ^ (k - 1) * R.choose k * R ^ (R - k) ≤ R ^ R := by
      intro k hk hkR
      have h1 : 2 ^ (k - 1) * R.choose k ≤ R ^ k := by
        calc 2 ^ (k - 1) * R.choose k
            ≤ k.factorial * R.choose k := Nat.mul_le_mul_right _ (hfac2 k hk)
          _ = R.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose R k).symm
          _ ≤ R ^ k := Nat.descFactorial_le_pow R k
      calc 2 ^ (k - 1) * R.choose k * R ^ (R - k)
          ≤ R ^ k * R ^ (R - k) := Nat.mul_le_mul_right _ h1
        _ = R ^ R := by rw [← pow_add, Nat.add_sub_cancel' hkR]
    have hbin : (R + 1) ^ R = R ^ R + ∑ k ∈ Finset.Icc 1 R, R.choose k * R ^ (R - k) := by
      rw [Nat.add_comm R 1, add_pow, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, pow_zero, Nat.sub_zero, Nat.one_mul, Nat.cast_one, Nat.mul_one]
      rw [Nat.add_comm]
      congr 1
      apply Finset.sum_bij (fun k _ => k + 1)
      · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro k hk; rw [mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
      · intro k _; simp only [one_pow, Nat.one_mul, Nat.cast_id, Nat.mul_comm]
    have hpow2 : 2 ^ R * (R + 1) ^ R ≤ 3 * 2 ^ R * R ^ R := by
      rw [hbin, Nat.mul_add, Finset.mul_sum]
      have hsum_le : ∑ k ∈ Finset.Icc 1 R, 2 ^ R * (R.choose k * R ^ (R - k)) ≤
          (∑ k ∈ Finset.Icc 1 R, 2 ^ (R + 1 - k)) * R ^ R := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        rw [mem_Icc] at hk
        have hsplit : 2 ^ R = 2 ^ (R + 1 - k) * 2 ^ (k - 1) := by
          rw [← pow_add]; congr 1; omega
        calc 2 ^ R * (R.choose k * R ^ (R - k))
            = 2 ^ (R + 1 - k) * (2 ^ (k - 1) * R.choose k * R ^ (R - k)) := by rw [hsplit]; ring
          _ ≤ 2 ^ (R + 1 - k) * R ^ R := Nat.mul_le_mul_left _ (hterm k hk.1 hk.2)
      have hgeom : ∑ k ∈ Finset.Icc 1 R, 2 ^ (R + 1 - k) ≤ 2 * 2 ^ R := by
        have hre : ∑ k ∈ Finset.Icc 1 R, 2 ^ (R + 1 - k) = ∑ i ∈ Finset.range R, 2 ^ (i + 1) := by
          apply Finset.sum_bij (fun k _ => R - k)
          · intro k hk; rw [mem_Icc] at hk; exact mem_range.mpr (by omega)
          · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
          · intro i hi; rw [mem_range] at hi; exact ⟨R - i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [mem_Icc] at hk; congr 1; omega
        rw [hre]
        have haux : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ (i + 1) + 2 = 2 * 2 ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
        have := haux R; omega
      calc 2 ^ R * R ^ R + ∑ k ∈ Finset.Icc 1 R, 2 ^ R * (R.choose k * R ^ (R - k))
          ≤ 2 ^ R * R ^ R + (∑ k ∈ Finset.Icc 1 R, 2 ^ (R + 1 - k)) * R ^ R :=
            Nat.add_le_add_left hsum_le _
        _ ≤ 2 ^ R * R ^ R + (2 * 2 ^ R) * R ^ R :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hgeom) _
        _ = 3 * 2 ^ R * R ^ R := by ring
    have hpow2' : (R + 1) ^ R * 2 ^ R ≤ (3 * R ^ R) * 2 ^ R := by linarith
    exact Nat.le_of_mul_le_mul_right hpow2' (pow_pos (by omega) R)

lemma fac_le_mul_pow (a b : ℕ) : (a + b).factorial ≤ a.factorial * (a + b) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, Nat.factorial_succ, pow_succ]
    have h2 : (a + b) ^ b ≤ (a + b + 1) ^ b := Nat.pow_le_pow_left (by omega) b
    calc (a + b + 1) * (a + b).factorial
        ≤ (a + b + 1) * (a.factorial * (a + b) ^ b) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + b + 1) * (a.factorial * (a + b + 1) ^ b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = a.factorial * ((a + b + 1) ^ b * (a + b + 1)) := by ring

lemma pow_self_le_three_pow_mul_fac (n : ℕ) : n ^ n ≤ 3 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Nat.factorial_succ]
    calc (k + 1) * (k + 1) ^ k
        ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ (pow_succ_le_three_mul k)
      _ ≤ (k + 1) * (3 * (3 ^ k * k.factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = 3 * 3 ^ k * ((k + 1) * k.factorial) := by ring

lemma pow_le_three_pow_mul_fac {R s : ℕ} (hR : 1 ≤ R) (hsR : s ≤ R) :
    R ^ s ≤ 3 ^ R * s.factorial := by
  have h1 : R.factorial ≤ s.factorial * R ^ (R - s) := by
    have hadd : s + (R - s) = R := by omega
    simpa [hadd] using fac_le_mul_pow s (R - s)
  have hmul : R ^ s * R ^ (R - s) ≤ (3 ^ R * s.factorial) * R ^ (R - s) := by
    calc R ^ s * R ^ (R - s)
        = R ^ R := by rw [← pow_add, Nat.add_sub_cancel' hsR]
      _ ≤ 3 ^ R * R.factorial := pow_self_le_three_pow_mul_fac R
      _ ≤ 3 ^ R * (s.factorial * R ^ (R - s)) := Nat.mul_le_mul_left _ h1
      _ = (3 ^ R * s.factorial) * R ^ (R - s) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) (R - s))

lemma fac_pow_le {R s : ℕ} (hR : 1 ≤ R) (hsR : s ≤ R) :
    R.factorial ^ s ≤ s.factorial ^ R * 3 ^ (R * (R - s)) := by
  have h1 : R.factorial ≤ s.factorial * R ^ (R - s) := by
    have hadd : s + (R - s) = R := by omega
    simpa [hadd] using fac_le_mul_pow s (R - s)
  have h2 := pow_le_three_pow_mul_fac hR hsR
  calc R.factorial ^ s
      ≤ (s.factorial * R ^ (R - s)) ^ s := Nat.pow_le_pow_left h1 s
    _ = s.factorial ^ s * (R ^ s) ^ (R - s) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (R - s) s]
    _ ≤ s.factorial ^ s * (3 ^ R * s.factorial) ^ (R - s) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 (R - s))
    _ = (s.factorial ^ s * s.factorial ^ (R - s)) * (3 ^ R) ^ (R - s) := by
        rw [mul_pow]; ring
    _ = s.factorial ^ R * 3 ^ (R * (R - s)) := by
        rw [← pow_add, Nat.add_sub_cancel' hsR, ← pow_mul]

lemma m_ratio_pow_le {m R : ℕ} (hR : 2 ≤ R) (hm : tri (R + 1) ≤ m) :
    (m - 1) ^ R ≤ 3 ^ 2 * (m - R + 1) ^ R := by
  have h2t := two_mul_tri (R + 1)
  have hRm : R + 2 ≤ m := by nlinarith
  have hlin : R * (m - 1) ≤ (R + 2) * (m - R + 1) := by
    zify [show 1 ≤ m by omega, show R ≤ m by omega] at *
    nlinarith
  have hR2 : (R + 2) ^ R ≤ 3 ^ 2 * R ^ R := by
    have hsq : R * (R + 2) ≤ (R + 1) ^ 2 := by nlinarith
    have hmul : R ^ R * (R + 2) ^ R ≤ R ^ R * (3 ^ 2 * R ^ R) := by
      calc R ^ R * (R + 2) ^ R
          = (R * (R + 2)) ^ R := (mul_pow R (R + 2) R).symm
        _ ≤ ((R + 1) ^ 2) ^ R := Nat.pow_le_pow_left hsq R
        _ = ((R + 1) ^ R) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 R]
        _ ≤ (3 * R ^ R) ^ 2 := Nat.pow_le_pow_left (pow_succ_le_three_mul R) 2
        _ = R ^ R * (3 ^ 2 * R ^ R) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) R)
  have hfin : R ^ R * (m - 1) ^ R ≤ R ^ R * (3 ^ 2 * (m - R + 1) ^ R) := by
    calc R ^ R * (m - 1) ^ R
        = (R * (m - 1)) ^ R := (mul_pow R (m - 1) R).symm
      _ ≤ ((R + 2) * (m - R + 1)) ^ R := Nat.pow_le_pow_left hlin R
      _ = (R + 2) ^ R * (m - R + 1) ^ R := mul_pow _ _ _
      _ ≤ (3 ^ 2 * R ^ R) * (m - R + 1) ^ R := Nat.mul_le_mul_right _ hR2
      _ = R ^ R * (3 ^ 2 * (m - R + 1) ^ R) := by ring
  exact Nat.le_of_mul_le_mul_left hfin (pow_pos (by omega) R)

/-- Pure-`ℕ` binomial power comparison for Half 2 (`R ≥ 2`, `1 ≤ s < R`, `tri (R + 1) ≤ m ≤ N`). -/
lemma choose_pred_pow_le {N m R s : ℕ} (hR : 2 ≤ R) (hsR : s < R)
    (hm : tri (R + 1) ≤ m) (hmN : m ≤ N) :
    ((N - 1).choose s) ^ R ≤ (N.choose R) ^ s * 3 ^ (R * (R - s) + 2 * s) := by
  have h2t := two_mul_tri (R + 1)
  have hRm : R + 2 ≤ m := by nlinarith
  have hdesc_s : s.factorial * (N - 1).choose s ≤ (N - 1) ^ s := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (N - 1) s
  have hdesc_R : (N - R + 1) ^ R ≤ R.factorial * N.choose R := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have haux : ∀ n k : ℕ, (n + 1 - k) ^ k ≤ n.descFactorial k := by
      intro n k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (by omega) (le_trans (Nat.pow_le_pow_left (by omega) k) ih)
    have hEq : N + 1 - R = N - R + 1 := by omega
    simpa [hEq] using haux N R
  have hcross : (N - 1) * (m - R + 1) ≤ (m - 1) * (N - R + 1) := by
    zify [show 1 ≤ m by omega, show R ≤ m by omega, show 1 ≤ N by omega, show R ≤ N by omega]
    nlinarith
  have hmrat := m_ratio_pow_le hR hm
  have hfac := fac_pow_le (by omega : 1 ≤ R) (by omega : s ≤ R)
  have hpos : 0 < s.factorial ^ R * (m - R + 1) ^ (R * s) :=
    Nat.mul_pos (pow_pos (Nat.factorial_pos s) R) (pow_pos (by omega) (R * s))
  have hmain : (s.factorial ^ R * (m - R + 1) ^ (R * s)) * ((N - 1).choose s) ^ R ≤
      (s.factorial ^ R * (m - R + 1) ^ (R * s)) *
        ((N.choose R) ^ s * 3 ^ (R * (R - s) + 2 * s)) := by
    calc (s.factorial ^ R * (m - R + 1) ^ (R * s)) * ((N - 1).choose s) ^ R
        = (s.factorial * (N - 1).choose s) ^ R * (m - R + 1) ^ (R * s) := by
            rw [mul_pow]; ring
      _ ≤ ((N - 1) ^ s) ^ R * (m - R + 1) ^ (R * s) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdesc_s R)
      _ = ((N - 1) * (m - R + 1)) ^ (R * s) := by
            rw [← pow_mul, Nat.mul_comm s R, mul_pow]
      _ ≤ ((m - 1) * (N - R + 1)) ^ (R * s) :=
            Nat.pow_le_pow_left hcross (R * s)
      _ = ((m - 1) ^ R) ^ s * ((N - R + 1) ^ R) ^ s := by
            rw [mul_pow, pow_mul, pow_mul]
      _ ≤ (3 ^ 2 * (m - R + 1) ^ R) ^ s * (R.factorial * N.choose R) ^ s :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hmrat s) (Nat.pow_le_pow_left hdesc_R s)
      _ = (m - R + 1) ^ (R * s) * (R.factorial ^ s * ((N.choose R) ^ s * 3 ^ (2 * s))) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ (m - R + 1) ^ (R * s) *
            ((s.factorial ^ R * 3 ^ (R * (R - s))) * ((N.choose R) ^ s * 3 ^ (2 * s))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfac)
      _ = (s.factorial ^ R * (m - R + 1) ^ (R * s)) *
            ((N.choose R) ^ s * 3 ^ (R * (R - s) + 2 * s)) := by
            rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_left hmain hpos

/-- Helper polynomial inequality for Half 2 (`R ≥ 11`, `s ≥ 2`, `u ≥ 3`). -/
lemma half2_poly_ge23 {S U : ℤ} (hS : 2 ≤ S) (hU : 3 ≤ U) (hSU : 11 ≤ S + U) :
    10 * (S + U) * (S + 1) * (U + 1) +
      5 * (S + U) * ((S + U + 1) * (S + U + 2) - S * (S + 1)) +
      16 * (S + 1) * ((S + U) * U + 2 * S) ≤
    5 * (S + 1) * U * ((S + U + 1) * (S + U + 2) - 2) := by
  let RZ : ℤ := S + U
  let B : ℤ := (S + 1) * U
  let A : ℤ := S * (U - 1)
  have hAB : 4 * B ≤ 9 * A := by dsimp only [B, A]; nlinarith
  have hposR : 0 ≤ (RZ + 1) * (RZ + 2) := by dsimp only [RZ]; nlinarith
  have hBR : 20 * B * ((RZ + 1) * (RZ + 2)) ≤ 45 * A * ((RZ + 1) * (RZ + 2)) := by
    have := mul_le_mul_of_nonneg_right hAB hposR
    linarith
  have hRZpos : 0 ≤ RZ := by dsimp only [RZ]; linarith
  have hRuB : 3 * (RZ * (S + 1)) ≤ RZ * B := by
    have h1 : 3 * (S + 1) ≤ B := by dsimp only [B]; nlinarith
    have := mul_le_mul_of_nonneg_left h1 hRZpos
    linarith
  have hBpos : 0 ≤ B := by dsimp only [B]; nlinarith
  have hR2B : 11 * (RZ * B) ≤ RZ * (RZ * B) := by
    have := mul_le_mul_of_nonneg_right (show (11 : ℤ) ≤ RZ from hSU) (mul_nonneg hRZpos hBpos)
    linarith
  have hB_le_RB : 11 * B ≤ RZ * B := by
    have := mul_le_mul_of_nonneg_right (show (11 : ℤ) ≤ RZ from hSU) hBpos
    linarith
  have hWpos : 0 ≤ S * (S + 1) := by nlinarith
  have hRs2 : 11 * (S * (S + 1)) ≤ RZ * (S * (S + 1)) := by
    have := mul_le_mul_of_nonneg_right (show (11 : ℤ) ≤ RZ from hSU) hWpos
    linarith
  have hid_L : 9 * (10 * RZ * (S + 1) * (U + 1) + 5 * RZ * ((RZ + 1) * (RZ + 2) - S * (S + 1)) +
      16 * (S + 1) * (RZ * U + 2 * S)) =
      234 * (RZ * B) + 90 * (RZ * (S + 1)) + 45 * RZ * ((RZ + 1) * (RZ + 2)) -
      45 * (RZ * (S * (S + 1))) + 288 * (S * (S + 1)) := by
    dsimp only [RZ, B]; ring
  have hid_R : 9 * (5 * (S + 1) * U * ((RZ + 1) * (RZ + 2) - 2)) =
      45 * B * ((RZ + 1) * (RZ + 2)) - 90 * B := by
    dsimp only [RZ, B]; ring
  have hid_diff : 45 * B * ((RZ + 1) * (RZ + 2)) - 45 * RZ * ((RZ + 1) * (RZ + 2)) =
      45 * A * ((RZ + 1) * (RZ + 2)) := by
    dsimp only [RZ, B, A]; ring
  have hid_B : 20 * B * ((RZ + 1) * (RZ + 2)) =
      20 * (RZ * (RZ * B)) + 60 * (RZ * B) + 40 * B := by
    ring
  change 10 * RZ * (S + 1) * (U + 1) + 5 * RZ * ((RZ + 1) * (RZ + 2) - S * (S + 1)) +
      16 * (S + 1) * (RZ * U + 2 * S) ≤
      5 * (S + 1) * U * ((RZ + 1) * (RZ + 2) - 2)
  linarith

/-- Analytic exponent bound for Half 2 when `R ≥ 11`. -/
lemma half2_analytic_exp {m R s : ℕ} (hR11 : 11 ≤ R) (hs : 1 ≤ s) (hsR : s < R)
    (hm : tri (R + 1) ≤ m) :
    let e_s := if s = R - 1 then 1 else R - s + 2
    5 * R * e_s + 5 * R * (cmax m s - 1) + 8 * (R * (R - s) + 2 * s) ≤
      5 * (m - 1) * (R - s) := by
  intro e_s
  have h2t := two_mul_tri (R + 1)
  have h2s := two_mul_tri s
  have hcmax_ge1 : 1 ≤ cmax m s := by
    unfold cmax
    have h1 : tri s + (s + 1) ≤ m := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < s + 1)).mpr (by omega)
  have hcmax_mul : (s + 1) * cmax m s ≤ m - tri s := by
    unfold cmax
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (m - tri s) (s + 1)
  have htr_le : tri s ≤ m := by nlinarith
  suffices hmul :
      (s + 1) * (5 * R * e_s + 5 * R * (cmax m s - 1) + 8 * (R * (R - s) + 2 * s)) ≤
      (s + 1) * (5 * (m - 1) * (R - s)) by
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hstep1 :
      (s + 1) * (5 * R * e_s + 5 * R * (cmax m s - 1) + 8 * (R * (R - s) + 2 * s)) ≤
      5 * R * (s + 1) * (e_s - 1) + 5 * R * (m - tri s) + 8 * (s + 1) * (R * (R - s) + 2 * s) := by
    have he1 : 1 ≤ e_s := by dsimp only [e_s]; split_ifs <;> omega
    have hcm : (s + 1) * (cmax m s - 1) + (s + 1) ≤ m - tri s := by
      have : (s + 1) * (cmax m s - 1) + (s + 1) = (s + 1) * cmax m s := by
        zify [hcmax_ge1]; ring
      omega
    have hre : 5 * R * (s + 1) * e_s = 5 * R * (s + 1) * (e_s - 1) + 5 * R * (s + 1) := by
      zify [he1]; ring
    nlinarith
  refine le_trans hstep1 ?_
  by_cases hlast : s = R - 1
  · -- s = R - 1: e_s = 1, reduces to 5 * R^2 - 53 * R + 22 ≥ 0
    have heq : e_s = 1 := by simp [e_s, hlast]
    have hs1 : s + 1 = R := by omega
    have hRs : R - s = 1 := by omega
    rw [heq, hs1, hRs]
    simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    have h2ts : 2 * tri s = R * (R - 1) := by
      have : s * (s + 1) = R * (R - 1) := by
        rw [hlast, show R - 1 + 1 = R by omega, Nat.mul_comm]
      omega
    have hm1 : 1 ≤ m := by nlinarith
    have hsR1 : s + 1 = R := hs1
    clear h2t h2s hcmax_ge1 hcmax_mul hstep1 heq hs1 hRs hlast hm
    zify [hm1, htr_le, show 1 ≤ R by omega] at h2ts hsR1 ⊢
    nlinarith
  · -- 1 ≤ s ≤ R - 2: u = R - s ≥ 2, e_s = u + 2
    set u := R - s
    have hu2 : 2 ≤ u := by omega
    have hsu : s + u = R := by omega
    have heq : e_s = u + 2 := by simp [e_s, hlast, u]
    rw [heq, show u + 2 - 1 = u + 1 by omega]
    -- Multiply by 2 and reduce to m = (R + 1) * (R + 2) / 2
    suffices h2goal :
        10 * R * (s + 1) * (u + 1) + 5 * R * (2 * m - s * (s + 1)) +
          16 * (s + 1) * (R * u + 2 * s) ≤
        5 * (s + 1) * u * (2 * m - 2) by
      have h1 : 2 * (m - tri s) = 2 * m - s * (s + 1) := by omega
      have h2 : 2 * (m - 1) = 2 * m - 2 := by omega
      have hLHS : 2 * (5 * R * (s + 1) * (u + 1) + 5 * R * (m - tri s) +
          8 * (s + 1) * (R * u + 2 * s)) =
          10 * R * (s + 1) * (u + 1) + 5 * R * (2 * m - s * (s + 1)) +
          16 * (s + 1) * (R * u + 2 * s) := by
        rw [← h1]; ring
      have hRHS : 2 * ((s + 1) * (5 * (m - 1) * u)) = 5 * (s + 1) * u * (2 * m - 2) := by
        rw [← h2]; ring
      omega
    have h2m : (R + 1) * (R + 2) ≤ 2 * m := by nlinarith
    have hcoeff : 5 * R ≤ 5 * (s + 1) * u := by nlinarith
    have hs_le : s * (s + 1) ≤ (R + 1) * (R + 2) := by nlinarith
    have h2_le : 2 ≤ (R + 1) * (R + 2) := by nlinarith
    suffices hbase :
        10 * R * (s + 1) * (u + 1) + 5 * R * ((R + 1) * (R + 2) - s * (s + 1)) +
          16 * (s + 1) * (R * u + 2 * s) ≤
        5 * (s + 1) * u * ((R + 1) * (R + 2) - 2) by
      set M0 := (R + 1) * (R + 2)
      set δ := 2 * m - M0
      have hsub1 : 2 * m - s * (s + 1) = (M0 - s * (s + 1)) + δ := by omega
      have hsub2 : 2 * m - 2 = (M0 - 2) + δ := by omega
      have hmul1 : 5 * R * (2 * m - s * (s + 1)) = 5 * R * (M0 - s * (s + 1)) + 5 * R * δ := by
        rw [hsub1, Nat.mul_add]
      have hmul2 : 5 * (s + 1) * u * (2 * m - 2) =
          5 * (s + 1) * u * (M0 - 2) + 5 * (s + 1) * u * δ := by
        rw [hsub2, Nat.mul_add]
      rw [hmul1, hmul2]
      have hδ : 5 * R * δ ≤ 5 * (s + 1) * u * δ := Nat.mul_le_mul_right δ hcoeff
      omega
    clear h2t h2s hcmax_ge1 hcmax_mul htr_le hstep1 h2m hcoeff hm heq hlast
    zify [hs_le, h2_le]
    by_cases hs1 : s = 1
    · subst hs1
      have hR_eq : (R : ℤ) = (u : ℤ) + 1 := by omega
      have hu10 : (10 : ℤ) ≤ (u : ℤ) := by omega
      rw [hR_eq]
      have hpoly : ∀ x : ℤ, 10 ≤ x →
          10 * (x + 1) * ((1 : ℤ) + 1) * (x + 1) +
            5 * (x + 1) * ((x + 1 + 1) * (x + 1 + 2) - (1 : ℤ) * ((1 : ℤ) + 1)) +
            16 * ((1 : ℤ) + 1) * ((x + 1) * x + 2 * (1 : ℤ)) ≤
          5 * ((1 : ℤ) + 1) * x * ((x + 1 + 1) * (x + 1 + 2) - 2) := by
        intro x hx
        have hx2 : 10 * x ≤ x ^ 2 := by nlinarith
        have hx3 : 10 * x ^ 2 ≤ x ^ 3 := by
          have := mul_le_mul_of_nonneg_left hx2 (show (0 : ℤ) ≤ x by linarith)
          linarith
        have hid : 5 * ((1 : ℤ) + 1) * x * ((x + 1 + 1) * (x + 1 + 2) - 2) -
            (10 * (x + 1) * ((1 : ℤ) + 1) * (x + 1) +
             5 * (x + 1) * ((x + 1 + 1) * (x + 1 + 2) - (1 : ℤ) * ((1 : ℤ) + 1)) +
             16 * ((1 : ℤ) + 1) * ((x + 1) * x + 2 * (1 : ℤ))) =
            5 * x ^ 3 - 32 * x ^ 2 - 77 * x - 104 := by ring
        linarith
      simpa using hpoly (u : ℤ) hu10
    · by_cases hu2' : u = 2
      · have hu_eq : (u : ℤ) = 2 := by omega
        have hR_eq : (R : ℤ) = (s : ℤ) + 2 := by omega
        have hs9 : (9 : ℤ) ≤ (s : ℤ) := by omega
        rw [hu_eq, hR_eq]
        have hs2_ge : 9 * (s : ℤ) ≤ (s : ℤ) ^ 2 := by nlinarith
        have hs3_ge : 9 * (s : ℤ) ^ 2 ≤ (s : ℤ) ^ 3 := by
          have := mul_le_mul_of_nonneg_left hs2_ge (show (0 : ℤ) ≤ (s : ℤ) by omega)
          linarith
        nlinarith
      · -- s ≥ 2, u ≥ 3, R = s + u ≥ 11: use 9*s*(u - 1) ≥ 4*(s + 1)*u!
        have hs2 : (2 : ℤ) ≤ (s : ℤ) := by omega
        have hu3 : (3 : ℤ) ≤ (u : ℤ) := by omega
        have hR_eq : (R : ℤ) = (s : ℤ) + (u : ℤ) := by omega
        have hR11' : (11 : ℤ) ≤ (s : ℤ) + (u : ℤ) := by omega
        rw [hR_eq]
        exact half2_poly_ge23 hs2 hu3 hR11'

lemma nat_le_of_pow_le_pow_left {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  exact absurd h (not_le.mpr (Nat.pow_lt_pow_left (not_le.mp hlt) hn))

/-- Single-term analytic bound for Half 2 (`R ≥ 11`). -/
lemma half2_analytic_term {N m R s : ℕ} (hR11 : 11 ≤ R) (hs : 1 ≤ s) (hsR : s < R)
    (hm : tri (R + 1) ≤ m) (hmN : m ≤ N) :
    let e_s := if s = R - 1 then 1 else R - s + 2
    2 ^ e_s * (2 ^ (cmax m s - 1) * (N - 1).choose s) ≤ max (2 ^ (m - 1)) (N.choose R) := by
  intro e_s
  set Z := max (2 ^ (m - 1)) (N.choose R)
  have hZ1 : 2 ^ (m - 1) ≤ Z := le_max_left _ _
  have hZ2 : N.choose R ≤ Z := le_max_right _ _
  have hexp := half2_analytic_exp hR11 hs hsR hm
  have hch := choose_pred_pow_le (by omega : 2 ≤ R) hsR hm hmN
  have h35 : (3 : ℕ) ^ 5 ≤ 2 ^ 8 := by decide
  have hpow5R : (2 ^ e_s * (2 ^ (cmax m s - 1) * (N - 1).choose s)) ^ (5 * R) ≤ Z ^ (5 * R) := by
    calc (2 ^ e_s * (2 ^ (cmax m s - 1) * (N - 1).choose s)) ^ (5 * R)
        = (2 ^ (5 * R * e_s) * 2 ^ (5 * R * (cmax m s - 1))) *
            (((N - 1).choose s) ^ R) ^ 5 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm R 5,
                Nat.mul_comm e_s, Nat.mul_comm (cmax m s - 1)]
            ring
      _ ≤ (2 ^ (5 * R * e_s) * 2 ^ (5 * R * (cmax m s - 1))) *
            ((N.choose R) ^ s * 3 ^ (R * (R - s) + 2 * s)) ^ 5 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hch 5)
      _ = (2 ^ (5 * R * e_s) * 2 ^ (5 * R * (cmax m s - 1)) *
            (3 ^ 5) ^ (R * (R - s) + 2 * s)) * ((N.choose R) ^ s) ^ 5 := by
            have h3 : (3 ^ (R * (R - s) + 2 * s)) ^ 5 = (3 ^ 5) ^ (R * (R - s) + 2 * s) := by
              rw [← pow_mul, ← pow_mul, Nat.mul_comm]
            rw [mul_pow, h3, Nat.mul_comm ((N.choose R ^ s) ^ 5), ← mul_assoc]
      _ ≤ (2 ^ (5 * R * e_s) * 2 ^ (5 * R * (cmax m s - 1)) *
            (2 ^ 8) ^ (R * (R - s) + 2 * s)) * ((N.choose R) ^ s) ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h35 _))
      _ = 2 ^ (5 * R * e_s + 5 * R * (cmax m s - 1) + 8 * (R * (R - s) + 2 * s)) *
            (N.choose R) ^ (5 * s) := by
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul, Nat.mul_comm s 5]
      _ ≤ 2 ^ (5 * (m - 1) * (R - s)) * (N.choose R) ^ (5 * s) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hexp)
      _ = (2 ^ (m - 1)) ^ (5 * (R - s)) * (N.choose R) ^ (5 * s) := by
            rw [← pow_mul]; congr 2; ring
      _ ≤ Z ^ (5 * (R - s)) * Z ^ (5 * s) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hZ1 _) (Nat.pow_le_pow_left hZ2 _)
      _ = Z ^ (5 * R) := by
            rw [← pow_add]; congr 1; omega
  exact nat_le_of_pow_le_pow_left (by omega : 5 * R ≠ 0) hpow5R

/-- Sum bound for Half 2 when `R ≥ 11`. -/
lemma half2_sum_analytic {N m R : ℕ} (hR11 : 11 ≤ R) (hm : tri (R + 1) ≤ m) (hmN : m ≤ N) :
    4 * ∑ s ∈ Finset.Icc 1 (R - 1), 2 ^ (cmax m s - 1) * (N - 1).choose s ≤
      3 * max (2 ^ (m - 1)) (N.choose R) := by
  set Z := max (2 ^ (m - 1)) (N.choose R)
  have hsplit : Finset.Icc 1 (R - 1) = insert (R - 1) (Finset.Icc 1 (R - 2)) := by
    ext s; simp only [mem_Icc, mem_insert]; omega
  have hnotmem : R - 1 ∉ Finset.Icc 1 (R - 2) := by simp only [mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, Nat.mul_add]
  have hlast : 4 * (2 ^ (cmax m (R - 1) - 1) * (N - 1).choose (R - 1)) ≤ 2 * Z := by
    have h1 := half2_analytic_term hR11 (show 1 ≤ R - 1 by omega) (by omega) hm hmN
    simp only [↓reduceIte, pow_one] at h1
    omega
  have hrest : 4 * ∑ s ∈ Finset.Icc 1 (R - 2), 2 ^ (cmax m s - 1) * (N - 1).choose s ≤ Z := by
    have hmul : 2 ^ (R + 2) * ∑ s ∈ Finset.Icc 1 (R - 2),
        2 ^ (cmax m s - 1) * (N - 1).choose s ≤
        (∑ s ∈ Finset.Icc 1 (R - 2), 2 ^ s) * Z := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro s hs
      rw [mem_Icc] at hs
      have h1 := half2_analytic_term hR11 hs.1 (by omega) hm hmN
      have hne : s ≠ R - 1 := by omega
      simp only [hne, ↓reduceIte] at h1
      have hpow : 2 ^ (R + 2) = 2 ^ s * 2 ^ (R - s + 2) := by
        rw [← pow_add]; congr 1; omega
      calc 2 ^ (R + 2) * (2 ^ (cmax m s - 1) * (N - 1).choose s)
          = 2 ^ s * (2 ^ (R - s + 2) * (2 ^ (cmax m s - 1) * (N - 1).choose s)) := by
              rw [hpow]; ring
        _ ≤ 2 ^ s * Z := Nat.mul_le_mul_left _ h1
    have hgeom : ∑ s ∈ Finset.Icc 1 (R - 2), 2 ^ s ≤ 2 ^ (R - 1) := by
      have haux : ∀ k : ℕ, ∑ s ∈ Finset.Icc 1 k, 2 ^ s ≤ 2 ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp only [mem_Icc]; omega), pow_succ]
          omega
      simpa [show R - 2 + 1 = R - 1 by omega] using haux (R - 2)
    have h8 : 2 ^ (R - 1) * (4 * ∑ s ∈ Finset.Icc 1 (R - 2),
        2 ^ (cmax m s - 1) * (N - 1).choose s) ≤ 2 ^ (R - 1) * Z := by
      have hpow3 : 2 ^ (R - 1) * 4 ≤ 2 ^ (R + 2) := by
        have hEq : 2 ^ (R + 2) = 2 ^ (R - 1) * 8 := by
          rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]; congr 1; omega
        omega
      calc 2 ^ (R - 1) * (4 * ∑ s ∈ Finset.Icc 1 (R - 2), 2 ^ (cmax m s - 1) * (N - 1).choose s)
          = (2 ^ (R - 1) * 4) * ∑ s ∈ Finset.Icc 1 (R - 2), 2 ^ (cmax m s - 1) * (N - 1).choose s := by
              ring
        _ ≤ 2 ^ (R + 2) * ∑ s ∈ Finset.Icc 1 (R - 2), 2 ^ (cmax m s - 1) * (N - 1).choose s :=
              Nat.mul_le_mul_right _ hpow3
        _ ≤ (∑ s ∈ Finset.Icc 1 (R - 2), 2 ^ s) * Z := hmul
        _ ≤ 2 ^ (R - 1) * Z := Nat.mul_le_mul_right _ hgeom
    exact Nat.le_of_mul_le_mul_left h8 (pow_pos (by omega) (R - 1))
  omega

/-- Pure-`ℕ` monotonicity in `N` for `(N.choose s) ^ R / (N.choose R) ^ s`. -/
lemma choose_pow_mono_N {m N R s : ℕ} (_hs : 1 ≤ s) (hsR : s < R) (hRm : R ≤ m) (hmN : m ≤ N) :
    N.choose s ^ R * m.choose R ^ s ≤ m.choose s ^ R * N.choose R ^ s := by
  have ham1 : ∀ u y : ℕ, u ≤ y → (y + 1) ^ u * (y - u) ≤ y ^ (u + 1) := by
    intro u y huy
    induction u with
    | zero => simp
    | succ u ih =>
      have h1 : (y + 1) * (y - (u + 1)) ≤ y * (y - u) := by
        zify [huy, show u ≤ y by omega]; nlinarith
      calc (y + 1) ^ (u + 1) * (y - (u + 1))
          = (y + 1) ^ u * ((y + 1) * (y - (u + 1))) := by rw [pow_succ]; ring
        _ ≤ (y + 1) ^ u * (y * (y - u)) := Nat.mul_le_mul_left _ h1
        _ = y * ((y + 1) ^ u * (y - u)) := by ring
        _ ≤ y * y ^ (u + 1) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = y ^ (u + 2) := by ring
  have ham2 : ∀ x u t : ℕ, 1 ≤ x → (x + u + t) ^ u * x ^ t ≤ (x + u) ^ (u + t) := by
    intro x u t hx
    induction t with
    | zero => simp
    | succ t ih =>
      set y := x + u
      have hypos : 0 < y := by omega
      have hstep : (y + t + 1) ^ u * x ≤ (y + t) ^ u * y := by
        have hcr : (y + t + 1) * y ≤ (y + 1) * (y + t) := by nlinarith
        have hmul : y ^ u * ((y + t + 1) ^ u * x) ≤ y ^ u * ((y + t) ^ u * y) := by
          calc y ^ u * ((y + t + 1) ^ u * x)
              = ((y + t + 1) * y) ^ u * x := by rw [mul_pow]; ring
            _ ≤ ((y + 1) * (y + t)) ^ u * x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcr u)
            _ = (y + t) ^ u * ((y + 1) ^ u * (y - u)) := by
                rw [mul_pow, show y - u = x by omega]; ring
            _ ≤ (y + t) ^ u * y ^ (u + 1) := Nat.mul_le_mul_left _ (ham1 u y (by omega))
            _ = y ^ u * ((y + t) ^ u * y) := by rw [pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left hmul (pow_pos hypos u)
      calc (x + u + (t + 1)) ^ u * x ^ (t + 1)
          = ((y + t + 1) ^ u * x) * x ^ t := by rw [pow_succ']; ring
        _ ≤ ((y + t) ^ u * y) * x ^ t := Nat.mul_le_mul_right _ hstep
        _ = y * ((x + u + t) ^ u * x ^ t) := by ring
        _ ≤ y * (x + u) ^ (u + t) := Nat.mul_le_mul_left _ ih
        _ = (x + u) ^ (u + (t + 1)) := by rw [show u + (t + 1) = (u + t) + 1 by omega, pow_succ']
  have hstepN : ∀ n : ℕ, R ≤ n →
      (n + 1).choose s ^ R * n.choose R ^ s ≤ n.choose s ^ R * (n + 1).choose R ^ s := by
    intro n hRn
    have hA := choose_succ_mul_sub (show s ≤ n by omega)
    have hB := choose_succ_mul_sub hRn
    have ham := ham2 (n + 1 - R) (R - s) s (by omega)
    have he1 : n + 1 - R + (R - s) + s = n + 1 := by omega
    have he2 : n + 1 - R + (R - s) = n + 1 - s := by omega
    have he3 : R - s + s = R := by omega
    rw [he1, he2, he3] at ham
    have hpos : 0 < (n + 1 - s) ^ R * (n + 1 - R) ^ s :=
      Nat.mul_pos (pow_pos (by omega) R) (pow_pos (by omega) s)
    have hmul : ((n + 1).choose s ^ R * n.choose R ^ s) * ((n + 1 - s) ^ R * (n + 1 - R) ^ s) ≤
        (n.choose s ^ R * (n + 1).choose R ^ s) * ((n + 1 - s) ^ R * (n + 1 - R) ^ s) := by
      calc ((n + 1).choose s ^ R * n.choose R ^ s) * ((n + 1 - s) ^ R * (n + 1 - R) ^ s)
          = ((n + 1).choose s * (n + 1 - s)) ^ R * n.choose R ^ s * (n + 1 - R) ^ s := by
              rw [mul_pow]; ring
        _ = ((n + 1) * n.choose s) ^ R * n.choose R ^ s * (n + 1 - R) ^ s := by rw [hA]
        _ = n.choose s ^ R * n.choose R ^ s * (n + 1) ^ s * ((n + 1) ^ (R - s) * (n + 1 - R) ^ s) := by
              rw [mul_pow, show (n + 1) ^ R = (n + 1) ^ s * (n + 1) ^ (R - s) by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)]]; ring
        _ ≤ n.choose s ^ R * n.choose R ^ s * (n + 1) ^ s * (n + 1 - s) ^ R :=
              Nat.mul_le_mul_left _ ham
        _ = n.choose s ^ R * ((n + 1) * n.choose R) ^ s * (n + 1 - s) ^ R := by
              rw [mul_pow]; ring
        _ = n.choose s ^ R * ((n + 1).choose R * (n + 1 - R)) ^ s * (n + 1 - s) ^ R := by rw [← hB]
        _ = (n.choose s ^ R * (n + 1).choose R ^ s) * ((n + 1 - s) ^ R * (n + 1 - R) ^ s) := by
              rw [mul_pow]; ring
    exact Nat.le_of_mul_le_mul_right hmul hpos
  induction N, hmN using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hst := hstepN k (le_trans hRm hk)
    have hpos : 0 < k.choose R ^ s := pow_pos (Nat.choose_pos (le_trans hRm hk)) s
    have hmul : ((k + 1).choose s ^ R * m.choose R ^ s) * k.choose R ^ s ≤
        (m.choose s ^ R * (k + 1).choose R ^ s) * k.choose R ^ s := by
      calc ((k + 1).choose s ^ R * m.choose R ^ s) * k.choose R ^ s
          = ((k + 1).choose s ^ R * k.choose R ^ s) * m.choose R ^ s := by ring
        _ ≤ (k.choose s ^ R * (k + 1).choose R ^ s) * m.choose R ^ s :=
            Nat.mul_le_mul_right _ hst
        _ = (k.choose s ^ R * m.choose R ^ s) * (k + 1).choose R ^ s := by ring
        _ ≤ (m.choose s ^ R * k.choose R ^ s) * (k + 1).choose R ^ s :=
            Nat.mul_le_mul_right _ ih
        _ = (m.choose s ^ R * (k + 1).choose R ^ s) * k.choose R ^ s := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Integer weight table (`den = 100`) for Half 2 covering all `6 ≤ m ≤ 77`, `m ∉ {7, 12}`. -/
def h2Weights : List (ℕ × ℕ × List ℕ) := [
  (6, 2, [55]),
  (8, 2, [54]),
  (9, 2, [75]),
  (10, 3, [26, 47]),
  (11, 3, [32, 37]),
  (13, 3, [25, 45]),
  (14, 3, [16, 36]),
  (15, 4, [11, 18, 36]),
  (16, 4, [7, 13, 30]),
  (17, 4, [8, 9, 25]),
  (18, 4, [5, 13, 42]),
  (19, 4, [6, 9, 35]),
  (20, 4, [4, 7, 30]),
  (21, 5, [3, 4, 6, 27]),
  (22, 5, [2, 3, 9, 24]),
  (23, 5, [2, 2, 7, 21]),
  (24, 5, [1, 2, 5, 18]),
  (25, 5, [1, 2, 4, 31]),
  (26, 5, [1, 1, 6, 27]),
  (27, 5, [1, 1, 4, 23]),
  (28, 6, [1, 1, 1, 4, 20]),
  (29, 6, [1, 1, 1, 3, 18]),
  (30, 6, [1, 1, 1, 4, 16]),
  (31, 6, [1, 1, 1, 4, 14]),
  (32, 6, [1, 1, 1, 3, 13]),
  (33, 6, [1, 1, 1, 2, 22]),
  (34, 6, [1, 1, 1, 2, 20]),
  (35, 6, [1, 1, 1, 3, 18]),
  (36, 7, [1, 1, 1, 1, 2, 15]),
  (37, 7, [1, 1, 1, 1, 2, 13]),
  (38, 7, [1, 1, 1, 1, 2, 12]),
  (39, 7, [1, 1, 1, 1, 2, 11]),
  (40, 7, [1, 1, 1, 1, 2, 10]),
  (41, 7, [1, 1, 1, 1, 2, 9]),
  (42, 7, [1, 1, 1, 1, 1, 16]),
  (43, 7, [1, 1, 1, 1, 1, 14]),
  (44, 7, [1, 1, 1, 1, 1, 13]),
  (45, 8, [1, 1, 1, 1, 1, 1, 11]),
  (46, 8, [1, 1, 1, 1, 1, 1, 10]),
  (47, 8, [1, 1, 1, 1, 1, 1, 9]),
  (48, 8, [1, 1, 1, 1, 1, 1, 8]),
  (49, 8, [1, 1, 1, 1, 1, 1, 8]),
  (50, 8, [1, 1, 1, 1, 1, 1, 7]),
  (51, 8, [1, 1, 1, 1, 1, 1, 7]),
  (52, 8, [1, 1, 1, 1, 1, 1, 12]),
  (53, 8, [1, 1, 1, 1, 1, 1, 11]),
  (54, 8, [1, 1, 1, 1, 1, 1, 10]),
  (55, 9, [1, 1, 1, 1, 1, 1, 1, 8]),
  (56, 9, [1, 1, 1, 1, 1, 1, 1, 7]),
  (57, 9, [1, 1, 1, 1, 1, 1, 1, 7]),
  (58, 9, [1, 1, 1, 1, 1, 1, 1, 6]),
  (59, 9, [1, 1, 1, 1, 1, 1, 1, 6]),
  (60, 9, [1, 1, 1, 1, 1, 1, 1, 5]),
  (61, 9, [1, 1, 1, 1, 1, 1, 1, 5]),
  (62, 9, [1, 1, 1, 1, 1, 1, 1, 5]),
  (63, 9, [1, 1, 1, 1, 1, 1, 1, 8]),
  (64, 9, [1, 1, 1, 1, 1, 1, 1, 8]),
  (65, 9, [1, 1, 1, 1, 1, 1, 1, 7]),
  (66, 10, [1, 1, 1, 1, 1, 1, 1, 1, 6]),
  (67, 10, [1, 1, 1, 1, 1, 1, 1, 1, 5]),
  (68, 10, [1, 1, 1, 1, 1, 1, 1, 1, 5]),
  (69, 10, [1, 1, 1, 1, 1, 1, 1, 1, 5]),
  (70, 10, [1, 1, 1, 1, 1, 1, 1, 1, 4]),
  (71, 10, [1, 1, 1, 1, 1, 1, 1, 1, 4]),
  (72, 10, [1, 1, 1, 1, 1, 1, 1, 1, 4]),
  (73, 10, [1, 1, 1, 1, 1, 1, 1, 1, 4]),
  (74, 10, [1, 1, 1, 1, 1, 1, 1, 1, 3]),
  (75, 10, [1, 1, 1, 1, 1, 1, 1, 1, 6]),
  (76, 10, [1, 1, 1, 1, 1, 1, 1, 1, 6]),
  (77, 10, [1, 1, 1, 1, 1, 1, 1, 1, 5])
]

/-- Fuel-bounded binary exponentiation for fast, low-depth kernel verification. -/
def powBinAux (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n = 0 then 1
    else
      let h := powBinAux a fuel (n / 2)
      if n % 2 = 0 then h * h else h * h * a

def powFast (a n : ℕ) : ℕ := powBinAux a 12 n

lemma powBinAux_eq (a : ℕ) : ∀ fuel n : ℕ, n < 2 ^ fuel → powBinAux a fuel n = a ^ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro n hn
    unfold powBinAux
    split_ifs with h0 hev
    · subst h0; rfl
    · have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      dsimp only
      rw [ih (n / 2) hlt, ← pow_add]
      congr 1; omega
    · have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      dsimp only
      rw [ih (n / 2) hlt, ← pow_add, ← pow_succ]
      congr 1; omega

lemma powFast_eq {a n : ℕ} (hn : n < 4096) : powFast a n = a ^ n :=
  powBinAux_eq a 12 n (by simpa [show (2 : ℕ) ^ 12 = 4096 by decide] using hn)

def checkHalf2Row (m R : ℕ) (ws : List ℕ) : Bool :=
  ws.length == R - 1 &&
  ws.foldl (· + ·) 0 ≤ 75 &&
  (List.range (R - 1)).all fun idx =>
    let s := idx + 1
    let a := ws.getD idx 0
    let lhs := powFast (100 * powFast 2 (cmax m s - 1) * chooseIter m s) R
    let rhs := powFast a R * powFast 2 ((m - 1) * (R - s)) * powFast (chooseIter m R) s
    lhs ≤ rhs

def checkHalf2All : Bool :=
  (List.range 78).all fun m =>
    if m < 6 || m == 7 || m == 12 then true else
    match h2Weights.find? (fun x => x.1 == m) with
    | none => false
    | some (_, R, ws) =>
      decide (tri (R + 1) ≤ m) && decide (m < tri (R + 2)) && checkHalf2Row m R ws

lemma half2_fin_ok : checkHalf2All = true := by decide

lemma list_foldl_add_eq_sum (ws : List ℕ) :
    ∀ acc : ℕ, ws.foldl (· + ·) acc = acc + ∑ idx ∈ Finset.range ws.length, ws.getD idx 0 := by
  induction ws with
  | nil => intro acc; simp
  | cons a tl ih =>
    intro acc
    rw [List.foldl_cons, ih (acc + a), List.length_cons, Finset.sum_range_succ']
    have h0 : (a :: tl).getD 0 0 = a := rfl
    have hsucc : ∀ i : ℕ, (a :: tl).getD (i + 1) 0 = tl.getD i 0 := fun _ => rfl
    simp only [h0, hsucc]
    omega

/-- Sum bound for Half 2 when `6 ≤ m ≤ 77`, `m ∉ {7, 12}`. -/
lemma half2_sum_finite {N m R : ℕ} (hm6 : 6 ≤ m) (hm77 : m ≤ 77) (hm7 : m ≠ 7) (hm12 : m ≠ 12)
    (hlo : tri (R + 1) ≤ m) (hhi : m < tri (R + 2)) (hmN : m ≤ N) :
    4 * ∑ s ∈ Finset.Icc 1 (R - 1), 2 ^ (cmax m s - 1) * (N - 1).choose s ≤
      3 * max (2 ^ (m - 1)) (N.choose R) := by
  have hall := half2_fin_ok
  unfold checkHalf2All at hall
  rw [List.all_eq_true] at hall
  have hm_mem := hall m (List.mem_range.mpr (by omega))
  have hcond : (m < 6 || m == 7 || m == 12) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨⟨by omega, hm7⟩, hm12⟩
  rw [hcond] at hm_mem
  simp only [Bool.false_eq_true, ↓reduceIte] at hm_mem
  cases hfind : h2Weights.find? (fun x => x.1 == m) with
  | none => rw [hfind] at hm_mem; contradiction
  | some row =>
    rcases row with ⟨m', R', ws⟩
    rw [hfind] at hm_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm_mem
    rcases hm_mem with ⟨⟨hlo', hhi'⟩, hrow⟩
    have hReq : R' = R := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : tri (R' + 2) ≤ tri (R + 1) := by
          unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        omega
      · have : tri (R + 2) ≤ tri (R' + 1) := by
          unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        omega
    subst R'
    unfold checkHalf2Row at hrow
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hrow
    rcases hrow with ⟨⟨hlen, hsum_ws⟩, hall_s⟩
    have hR2 : 2 ≤ R := by
      by_contra hlt
      have : tri (R + 2) ≤ tri 3 := by
        unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      have ht3 : tri 3 = 6 := by decide
      omega
    have hR10 : R ≤ 10 := by
      by_contra hgt
      have : tri 12 ≤ tri (R + 1) := by
        unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      have ht12 : tri 12 = 78 := by decide
      omega
    have hRm : R ≤ m := by
      have h2t := two_mul_tri (R + 1); nlinarith
    set Z := max (2 ^ (m - 1)) (N.choose R)
    have hZ1 : 2 ^ (m - 1) ≤ Z := le_max_left _ _
    have hZ2 : N.choose R ≤ Z := le_max_right _ _
    have hterm : ∀ s ∈ Finset.Icc 1 (R - 1),
        100 * (2 ^ (cmax m s - 1) * (N - 1).choose s) ≤ ws.getD (s - 1) 0 * Z := by
      intro s hs
      rw [mem_Icc] at hs
      have hs_check := hall_s (s - 1) (List.mem_range.mpr (by omega))
      have hcmax_lt : cmax m s - 1 < 4096 := by
        have : cmax m s ≤ m := Nat.div_le_self _ _ |>.trans (Nat.sub_le _ _)
        omega
      have hexp_lt : (m - 1) * (R - s) < 4096 :=
        lt_of_le_of_lt (Nat.mul_le_mul (by omega : m - 1 ≤ 77) (by omega : R - s ≤ 10)) (by decide)
      simp only [show s - 1 + 1 = s by omega, chooseIter_eq] at hs_check
      rw [powFast_eq (by omega : R < 4096), powFast_eq hcmax_lt, powFast_eq (by omega : R < 4096),
          powFast_eq hexp_lt, powFast_eq (by omega : s < 4096)] at hs_check
      have hmono := choose_pow_mono_N hs.1 (by omega : s < R) hRm hmN
      have hch_le : (N - 1).choose s ≤ N.choose s := Nat.choose_le_choose s (by omega)
      have hpos_mR : 0 < m.choose R ^ s := pow_pos (Nat.choose_pos hRm) s
      have hpowR : (100 * (2 ^ (cmax m s - 1) * (N - 1).choose s)) ^ R ≤
          (ws.getD (s - 1) 0 * Z) ^ R := by
        have hmul : (100 * (2 ^ (cmax m s - 1) * (N - 1).choose s)) ^ R * m.choose R ^ s ≤
            (ws.getD (s - 1) 0 * Z) ^ R * m.choose R ^ s := by
          calc (100 * (2 ^ (cmax m s - 1) * (N - 1).choose s)) ^ R * m.choose R ^ s
              ≤ (100 * (2 ^ (cmax m s - 1) * N.choose s)) ^ R * m.choose R ^ s :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hch_le)) R)
            _ = (100 * 2 ^ (cmax m s - 1)) ^ R * (N.choose s ^ R * m.choose R ^ s) := by
                rw [show 100 * (2 ^ (cmax m s - 1) * N.choose s) =
                    (100 * 2 ^ (cmax m s - 1)) * N.choose s by ring, mul_pow]; ring
            _ ≤ (100 * 2 ^ (cmax m s - 1)) ^ R * (m.choose s ^ R * N.choose R ^ s) :=
                Nat.mul_le_mul_left _ hmono
            _ = (100 * 2 ^ (cmax m s - 1) * m.choose s) ^ R * N.choose R ^ s := by
                rw [mul_pow]; ring
            _ ≤ (ws.getD (s - 1) 0 ^ R * 2 ^ ((m - 1) * (R - s)) * m.choose R ^ s) *
                  N.choose R ^ s :=
                Nat.mul_le_mul_right _ hs_check
            _ = (ws.getD (s - 1) 0 ^ R * ((2 ^ (m - 1)) ^ (R - s) * N.choose R ^ s)) *
                  m.choose R ^ s := by
                rw [pow_mul]; ring
            _ ≤ (ws.getD (s - 1) 0 ^ R * (Z ^ (R - s) * Z ^ s)) * m.choose R ^ s :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul (Nat.pow_le_pow_left hZ1 _) (Nat.pow_le_pow_left hZ2 _)))
            _ = (ws.getD (s - 1) 0 * Z) ^ R * m.choose R ^ s := by
                rw [← pow_add, Nat.sub_add_cancel (by omega : s ≤ R), mul_pow]
        exact Nat.le_of_mul_le_mul_right hmul hpos_mR
      exact nat_le_of_pow_le_pow_left (by omega : R ≠ 0) hpowR
    have hsum100 : 100 * ∑ s ∈ Finset.Icc 1 (R - 1), 2 ^ (cmax m s - 1) * (N - 1).choose s ≤
        (∑ s ∈ Finset.Icc 1 (R - 1), ws.getD (s - 1) 0) * Z := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hsum_idx : ∑ s ∈ Finset.Icc 1 (R - 1), ws.getD (s - 1) 0 ≤ 75 := by
      have hre : ∑ s ∈ Finset.Icc 1 (R - 1), ws.getD (s - 1) 0 =
          ∑ idx ∈ Finset.range ws.length, ws.getD idx 0 := by
        rw [hlen]
        apply Finset.sum_bij (fun s _ => s - 1)
        · intro s hs; rw [mem_Icc] at hs; exact mem_range.mpr (by omega)
        · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
        · intro idx hi; rw [mem_range] at hi
          exact ⟨idx + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hre]
      have hfold := list_foldl_add_eq_sum ws 0
      rw [Nat.zero_add] at hfold
      omega
    have hfin : 100 * ∑ s ∈ Finset.Icc 1 (R - 1), 2 ^ (cmax m s - 1) * (N - 1).choose s ≤ 75 * Z :=
      le_trans hsum100 (Nat.mul_le_mul_right Z hsum_idx)
    omega

/-- Half 2 theorem: for `C ⊆ {1, ..., N}` of sum `m = tri r + d` (`d ≤ r`, `m ≤ N`) and
`2 ≤ |C| < r`, we have `E N C ≤ max (2 ^ (m - 1)) (N.choose (r - 1))`. -/
theorem half2_E_le {N r d : ℕ} {C : Finset ℕ}
    (hC : C ⊆ Finset.Icc 1 N) (hsum : ∑ x ∈ C, x = tri r + d) (hdr : d ≤ r)
    (hmN : tri r + d ≤ N) (hcard_lo : 2 ≤ C.card) (hcard_hi : C.card < r) :
    E N C ≤ max (2 ^ (tri r + d - 1)) (N.choose (r - 1)) := by
  set m := tri r + d
  set R := r - 1
  set k := C.card
  have hpos : ∀ x ∈ C, 1 ≤ x := fun x hx => (mem_Icc.mp (hC hx)).1
  have hr3 : 3 ≤ r := by omega
  have hR2 : 2 ≤ R := by omega
  have htri3 : tri 3 ≤ tri r := by
    unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul hr3 (by omega))
  have hm6 : 6 ≤ m := by
    have : tri 3 = 6 := by decide
    omega
  have hkR : k ≤ R := by omega
  let e := C.orderEmbOfFin (rfl : C.card = k)
  have hsum_e : ∑ i : Fin k, e i = m := by
    rw [← hsum]
    apply Finset.sum_bij (fun i _ => e i)
    · intro i _; exact Finset.orderEmbOfFin_mem C rfl i
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro x hx
      have hxr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hxr with ⟨i, rfl⟩; exact ⟨i, mem_univ _, rfl⟩
    · intro _ _; rfl
  have he0_ge : 1 ≤ e ⟨0, by omega⟩ := hpos _ (Finset.orderEmbOfFin_mem C rfl ⟨0, by omega⟩)
  have hne0last : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hpair_le : e ⟨0, by omega⟩ + e ⟨k - 1, by omega⟩ ≤ m := by
    have hsub : ({⟨0, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin k => e i) hsub
    rw [Finset.sum_pair hne0last, hsum_e] at hle
    exact hle
  have hlast_le : e ⟨k - 1, by omega⟩ ≤ m - 1 := by omega
  by_cases hlast_eq : e ⟨k - 1, by omega⟩ = m - 1
  · -- Subcase 2a: max C = m - 1, forcing C = {1, m - 1}
    have hk2 : k = 2 := by
      by_contra hk3
      have hge3 : 3 ≤ k := by omega
      have hne1 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hne2 : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := hne0last
      have hne3 : (⟨1, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k)) ⊆
          Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin k => e i) hsub
      rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3, hsum_e] at hle
      have he1_ge := orderEmb_ge_succ (rfl : C.card = k) hpos ⟨1, by omega⟩
      change 1 + 1 ≤ e ⟨1, by omega⟩ at he1_ge
      omega
    have hB := E_le_B (N := N) (rfl : C.card = k) (by omega)
    have hsum_single : ∑ j : Fin (k - 1),
        2 ^ (e ⟨j.1, by omega⟩ - 1) * (N + 1 - e ⟨j.1 + 1, by omega⟩).choose (k - 1 - j.1) =
        2 ^ (e ⟨0, by omega⟩ - 1) * (N + 1 - e ⟨1, by omega⟩).choose 1 := by
      have h1 : k - 1 = 1 := by omega
      have hcard1 : (Finset.univ : Finset (Fin (k - 1))) = {⟨0, by omega⟩} := by
        ext j; simp only [mem_univ, mem_singleton, true_iff]; exact Fin.ext (by dsimp only; omega)
      rw [hcard1, Finset.sum_singleton]
      simp only [show k - 1 - 0 = 1 by omega]
    have hE_ub : E N C ≤ 2 ^ (m - 2) + (N + 2 - m) := by
      have he0_eq : e ⟨0, by omega⟩ = 1 := by omega
      have he1_eq : e ⟨1, by omega⟩ = m - 1 := by
        have hidx : (⟨1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, hlast_eq]
      change E N C ≤ 2 ^ (e ⟨k - 1, by omega⟩ - 1) +
        ∑ j : Fin (k - 1), 2 ^ (e ⟨j.1, by omega⟩ - 1) *
          (N + 1 - e ⟨j.1 + 1, by omega⟩).choose (k - 1 - j.1) at hB
      rw [hsum_single, hlast_eq, he0_eq, he1_eq, Nat.choose_one_right] at hB
      simp only [Nat.sub_self, pow_zero, Nat.one_mul] at hB
      have hsub1 : m - 1 - 1 = m - 2 := by omega
      have hsub2 : N + 1 - (m - 1) = N + 2 - m := by omega
      rw [hsub1, hsub2] at hB
      exact hB
    by_cases hsmall : N + 2 - m ≤ 2 ^ (m - 2)
    · refine le_trans hE_ub (le_trans ?_ (le_max_left _ _))
      have hpow : 2 ^ (m - 1) = 2 ^ (m - 2) + 2 ^ (m - 2) := by
        rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
      omega
    · refine le_trans hE_ub (le_trans ?_ (le_max_right _ _))
      have hpow16 : 16 ≤ 2 ^ (m - 2) := by
        have : 4 ≤ m - 2 := by omega
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by omega) this
      have hN21 : 21 ≤ N := by omega
      have h2t := two_mul_tri r
      have hRr : R + 1 = r := by omega
      have htri_N : tri r ≤ N := by omega
      have hRN : R + 2 ≤ N := by
        clear hB hsum_single hE_ub hsmall hpow16 hsum_e he0_ge hne0last hpair_le hlast_le hlast_eq hk2
        nlinarith
      have hch2 : N.choose 2 ≤ N.choose R := choose_two_le_choose hR2 hRN
      have h2N : 2 * N ≤ N.choose 2 := by
        have h2c : 2 * N.choose 2 = N * (N - 1) := by
          have := two_mul_tri (N - 1)
          rw [tri_eq_choose, show N - 1 + 1 = N by omega] at this
          rw [this, Nat.mul_comm]
        have hN1 : (N - 1) + 1 = N := by omega
        clear hB hsum_single hE_ub hsmall hpow16 hsum_e he0_ge hne0last hpair_le hlast_le hlast_eq hk2 hch2
        nlinarith
      omega
  · -- Subcase 2b: max C ≤ m - 2
    have hlast_le2 : e ⟨k - 1, by omega⟩ ≤ m - 2 := by omega
    -- Bound each e j by cmax m (k - 1 - j)
    have hej_le : ∀ j : Fin (k - 1), e ⟨j.1, by omega⟩ ≤ cmax m (k - 1 - j.1) := by
      intro j
      set s := k - 1 - j.1
      have htail_ge : ∀ i : Fin (s + 1), e ⟨j.1, by omega⟩ + i.1 ≤ e ⟨j.1 + i.1, by omega⟩ := by
        intro ⟨t, ht⟩
        induction t with
        | zero => simp
        | succ t ih =>
          have hlt : e ⟨j.1 + t, by omega⟩ < e ⟨j.1 + (t + 1), by omega⟩ :=
            e.strictMono (by simp only [Fin.lt_def]; omega)
          have hprev := ih (by omega)
          dsimp only at hprev ⊢
          omega
      have htail_sum : (s + 1) * e ⟨j.1, by omega⟩ + tri s ≤ m := by
        have hsum_tail : ∑ i : Fin (s + 1), (e ⟨j.1, by omega⟩ + i.1) ≤ ∑ i : Fin k, e i := by
          calc ∑ i : Fin (s + 1), (e ⟨j.1, by omega⟩ + i.1)
              ≤ ∑ i : Fin (s + 1), e ⟨j.1 + i.1, by omega⟩ :=
                Finset.sum_le_sum (fun i _ => htail_ge i)
            _ = ∑ i ∈ (Finset.univ : Finset (Fin (s + 1))).image
                  (fun i => (⟨j.1 + i.1, by omega⟩ : Fin k)), e i := by
                rw [Finset.sum_image]
                intro a _ b _ h
                have hv := congrArg Fin.val h; dsimp only at hv
                exact Fin.ext (by omega)
            _ ≤ ∑ i : Fin k, e i :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have hsum_lin : ∑ i : Fin (s + 1), (e ⟨j.1, by omega⟩ + i.1) =
            (s + 1) * e ⟨j.1, by omega⟩ + tri s := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun x => x), Finset.sum_range_succ']
          simp only [Nat.add_zero]
          rw [tri_eq_choose, ← sum_Icc_one]
          apply Finset.sum_bij (fun i _ => i + 1)
          · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro a _ b _ h; omega
          · intro x hx; rw [mem_Icc] at hx; exact ⟨x - 1, mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hsum_lin, hsum_e] at hsum_tail
        exact hsum_tail
      unfold cmax
      exact (Nat.le_div_iff_mul_le (by omega : 0 < s + 1)).mpr (by rw [Nat.mul_comm]; omega)
    -- Special tiny case m = 7 (R = 2, k = 2) handled directly from E_le_B!
    by_cases hm7 : m = 7
    · have hR_eq : R = 2 := by
        by_contra hne
        have : 4 ≤ r := by omega
        have ht4 : tri 4 ≤ tri r := by
          unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul this (by omega))
        have : tri 4 = 10 := by decide
        omega
      have hk2 : k = 2 := by omega
      have hB := E_le_B (N := N) (rfl : C.card = k) (by omega)
      have hsum_single : ∑ j : Fin (k - 1),
          2 ^ (e ⟨j.1, by omega⟩ - 1) * (N + 1 - e ⟨j.1 + 1, by omega⟩).choose (k - 1 - j.1) =
          2 ^ (e ⟨0, by omega⟩ - 1) * (N + 1 - e ⟨1, by omega⟩).choose 1 := by
        have hcard1 : (Finset.univ : Finset (Fin (k - 1))) = {⟨0, by omega⟩} := by
          ext j; simp only [mem_univ, mem_singleton, true_iff]; exact Fin.ext (by dsimp only; omega)
        rw [hcard1, Finset.sum_singleton]
        simp only [show k - 1 - 0 = 1 by omega]
      change E N C ≤ 2 ^ (e ⟨k - 1, by omega⟩ - 1) +
        ∑ j : Fin (k - 1), 2 ^ (e ⟨j.1, by omega⟩ - 1) *
          (N + 1 - e ⟨j.1 + 1, by omega⟩).choose (k - 1 - j.1) at hB
      rw [hsum_single, Nat.choose_one_right] at hB
      have hidx1 : (⟨k - 1, by omega⟩ : Fin k) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx1] at hB hlast_le2
      have hpair_eq : e ⟨0, by omega⟩ + e ⟨1, by omega⟩ = 7 := by
        have hcard2 : (Finset.univ : Finset (Fin k)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext i; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
          by_cases h0 : i.1 = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (by dsimp only; omega)
        have hne01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [← hm7, ← hsum_e, hcard2, Finset.sum_pair hne01]
      have hlt01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ :=
        e.strictMono (by simp [Fin.lt_def])
      have hE_4N : E N C ≤ max (2 * N + 8) (4 * N - 4) := by
        have hcases : (e ⟨0, by omega⟩ = 2 ∧ e ⟨1, by omega⟩ = 5) ∨
                      (e ⟨0, by omega⟩ = 3 ∧ e ⟨1, by omega⟩ = 4) := by omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1] at hB; exact le_trans hB (by omega)
        · rw [h0, h1] at hB; exact le_trans hB (by omega)
      rw [hm7, hR_eq]
      by_cases hN17 : N ≤ 17
      · refine le_trans hE_4N (le_trans ?_ (le_max_left _ _))
        have : (2 : ℕ) ^ (7 - 1) = 64 := by decide
        omega
      · refine le_trans hE_4N (le_trans ?_ (le_max_right _ _))
        have h2c : 2 * N.choose 2 = N * (N - 1) := by
          have := two_mul_tri (N - 1)
          rw [tri_eq_choose, show N - 1 + 1 = N by omega] at this
          rw [this, Nat.mul_comm]
        have hN18 : 18 ≤ N := by omega
        have hbound : max (2 * N + 8) (4 * N - 4) ≤ N.choose 2 := by
          have h1 : 2 * (2 * N + 8) ≤ N * (N - 1) := by
            have hN1 : (N - 1) + 1 = N := by omega
            clear hB hsum_single hE_4N hsum_e hpair_eq hlt01 hlast_le2 hej_le
            nlinarith
          have h2 : 2 * (4 * N - 4) ≤ N * (N - 1) := by
            have hN1 : (N - 1) + 1 = N := by omega
            have h4N : (4 * N - 4) + 4 = 4 * N := by omega
            clear hB hsum_single hE_4N hsum_e hpair_eq hlt01 hlast_le2 hej_le
            nlinarith
          omega
        exact hbound
    · -- General Subcase 2b bound: E N C ≤ 2^(m - 3) + ∑_{s=1}^{R-1} 2^(cmax m s - 1) * (N - 1).choose s
      have hE_sum : E N C ≤
          2 ^ (m - 3) + ∑ s ∈ Finset.Icc 1 (R - 1), 2 ^ (cmax m s - 1) * (N - 1).choose s := by
        have hB := E_le_B (N := N) (rfl : C.card = k) (by omega)
        change E N C ≤ 2 ^ (e ⟨k - 1, by omega⟩ - 1) +
          ∑ j : Fin (k - 1), 2 ^ (e ⟨j.1, by omega⟩ - 1) *
            (N + 1 - e ⟨j.1 + 1, by omega⟩).choose (k - 1 - j.1) at hB
        refine le_trans hB (Nat.add_le_add ?_ ?_)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · calc ∑ j : Fin (k - 1),
                2 ^ (e ⟨j.1, by omega⟩ - 1) *
                  (N + 1 - e ⟨j.1 + 1, by omega⟩).choose (k - 1 - j.1)
              ≤ ∑ j : Fin (k - 1),
                2 ^ (cmax m (k - 1 - j.1) - 1) * (N - 1).choose (k - 1 - j.1) := by
                apply Finset.sum_le_sum
                intro j _
                have hc1 := hej_le j
                have hc2 : 2 ≤ e ⟨j.1 + 1, by omega⟩ := by
                  have := orderEmb_ge_succ (rfl : C.card = k) hpos ⟨j.1 + 1, by omega⟩
                  change j.1 + 1 + 1 ≤ e ⟨j.1 + 1, by omega⟩ at this
                  omega
                exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
                  (Nat.choose_le_choose _ (by omega))
            _ = ∑ s ∈ Finset.Icc 1 (k - 1), 2 ^ (cmax m s - 1) * (N - 1).choose s := by
                apply Finset.sum_bij (fun j _ => k - 1 - j.1)
                · intro j _; exact mem_Icc.mpr ⟨by omega, by omega⟩
                · intro a _ b _ h; exact Fin.ext (by omega)
                · intro s hs; rw [mem_Icc] at hs
                  exact ⟨⟨k - 1 - s, by omega⟩, mem_univ _, by dsimp only; omega⟩
                · intro _ _; rfl
            _ ≤ ∑ s ∈ Finset.Icc 1 (R - 1), 2 ^ (cmax m s - 1) * (N - 1).choose s :=
                Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
      -- Special tiny case m = 12 (R = 3) handled directly from hE_sum!
      by_cases hm12 : m = 12
      · have hR_eq : R = 3 := by
          have ht4 : tri 4 = 10 := by decide
          have ht5 : tri 5 = 15 := by decide
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : tri (r + 1) ≤ tri 4 := by
              unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
            rw [tri_succ] at this; omega
          · have : tri 5 ≤ tri r := by
              unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
            omega
        rw [hm12, hR_eq] at hE_sum ⊢
        have hI12 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
        rw [hI12, Finset.sum_pair (by decide)] at hE_sum
        have hc1 : cmax 12 1 = 5 := by decide
        have hc2 : cmax 12 2 = 3 := by decide
        rw [hc1, hc2, Nat.choose_one_right] at hE_sum
        by_cases hN23 : N ≤ 23
        · refine le_trans hE_sum (le_trans ?_ (le_max_left _ _))
          have hch22 : (N - 1).choose 2 ≤ (22 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
          have h22 : (22 : ℕ).choose 2 = 231 := by decide
          have hpow : (2 : ℕ) ^ (12 - 1) = 2048 := by decide
          have hpow9 : (2 : ℕ) ^ (12 - 3) = 512 := by decide
          omega
        · refine le_trans hE_sum (le_trans ?_ (le_max_right _ _))
          have h2c : 2 * (N - 1).choose 2 = (N - 1) * (N - 2) := by
            have := two_mul_tri (N - 2)
            rw [tri_eq_choose, show N - 2 + 1 = N - 1 by omega] at this
            rw [this, Nat.mul_comm]
          have h6c : 6 * N.choose 3 = N * (N - 1) * (N - 2) := by
            have hd3 := Nat.descFactorial_eq_factorial_mul_choose N 3
            have hfac3 : (3 : ℕ).factorial = 6 := by decide
            rw [hfac3] at hd3
            rw [← hd3, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
            ring
          have hN24 : 24 ≤ N := by omega
          have hN1 : (N - 1) + 1 = N := by omega
          have hN2 : (N - 2) + 2 = N := by omega
          have hpow9 : (2 : ℕ) ^ (12 - 3) = 512 := by decide
          have hpow4 : (2 : ℕ) ^ (5 - 1) = 16 := by decide
          have hpow2 : (2 : ℕ) ^ (3 - 1) = 4 := by decide
          rw [hpow9, hpow4, hpow2]
          have hcub : 6 * (512 + 16 * (N - 1) + 2 * ((N - 1) * (N - 2))) ≤
              N * (N - 1) * (N - 2) := by
            have hN2_sq : 22 * (N - 1) ≤ (N - 1) * (N - 2) := by
              clear hE_sum h2c h6c hsum_e hej_le hpair_le hlast_le hlast_eq hlast_le2
              nlinarith
            have hN_cub : 24 * ((N - 1) * (N - 2)) ≤ N * ((N - 1) * (N - 2)) :=
              Nat.mul_le_mul_right _ hN24
            clear hE_sum h2c h6c hsum_e hej_le hpair_le hlast_le hlast_eq hlast_le2
            nlinarith
          have h4c : 4 * (N - 1).choose 2 = 2 * ((N - 1) * (N - 2)) := by omega
          rw [h4c]
          omega
      · -- All remaining cases: prove 4 * ∑ ≤ 3 * Z (analytic for R ≥ 11, finite table for R ≤ 10)!
        set Z := max (2 ^ (m - 1)) (N.choose R)
        have h4lead : 4 * 2 ^ (m - 3) ≤ Z := by
          have : 4 * 2 ^ (m - 3) = 2 ^ (m - 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
          rw [this]; exact le_max_left _ _
        have hlo : tri (R + 1) ≤ m := by rw [show R + 1 = r by omega]; omega
        have hhi : m < tri (R + 2) := by
          rw [show R + 2 = r + 1 by omega, tri_succ]; omega
        have hsum4 : 4 * ∑ s ∈ Finset.Icc 1 (R - 1), 2 ^ (cmax m s - 1) * (N - 1).choose s ≤ 3 * Z := by
          by_cases hR11 : 11 ≤ R
          · exact half2_sum_analytic hR11 hlo hmN
          · have hm77 : m ≤ 77 := by
              have : tri (R + 2) ≤ tri 12 := by
                unfold tri; exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
              have ht12 : tri 12 = 78 := by decide
              omega
            exact half2_sum_finite hm6 hm77 hm7 hm12 hlo hhi hmN
        omega

/-! ### Part 4: Main theorem assembly -/

theorem main_proof :
    ∀ N v : ℕ, 0 < N → 0 < v → N.choose 2 ≤ v → v ≤ (N + 1).choose 2 →
      ∃ large : Finset ℕ, partOf N v large ∧ extremal N large ∧
        ∀ μ : Finset ℕ, partOf N v μ →
          subpartCount N large ≤ subpartCount N μ := by
  intro N v hN hv hlo hhi
  have hN1 : 1 ≤ N := hN
  have hch_step : (N + 1).choose 2 = N.choose 2 + N := by
    have h := Nat.choose_succ_succ N 1
    rw [Nat.choose_one_right, Nat.add_comm] at h
    exact h
  set m := (N + 1).choose 2 - v
  have hmN : m ≤ N := by omega
  by_cases hm0 : m = 0
  · -- m = 0: unique partition is Icc 1 N = (Icc 1 N).erase 0
    have hv_eq : v = (N + 1).choose 2 := by omega
    refine ⟨Finset.Icc 1 N, ⟨Subset.rfl, by rw [sum_Icc_one, hv_eq]⟩,
            Or.inl ⟨0, Nat.zero_le N, by ext x; simp only [mem_erase, mem_Icc]; omega⟩, ?_⟩
    intro μ ⟨hμsub, hμsum⟩
    have hsdiff_sum : ∑ x ∈ Finset.Icc 1 N \ μ, x = 0 := by
      have := sum_compl_add hμsub
      omega
    have hμeq : μ = Finset.Icc 1 N := by
      apply Finset.Subset.antisymm hμsub
      intro x hx
      by_contra hxnot
      have hmem : x ∈ Finset.Icc 1 N \ μ := mem_sdiff.mpr ⟨hx, hxnot⟩
      have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
      have hle := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hmem
      omega
    rw [hμeq]
  · -- 1 ≤ m ≤ N: decompose m = tri r + d (d ≤ r) and compare the two extremal shapes
    have hm1 : 1 ≤ m := by omega
    rcases exists_tri_decomp m with ⟨r, d, hmd, hdr⟩
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have : r = 0 := by omega
      subst this; simp [tri] at hmd; omega
    let C₁ : Finset ℕ := {m}
    let C₂ : Finset ℕ := prefComp r d
    have hC₁sub : C₁ ⊆ Finset.Icc 1 N := by
      intro x hx; rw [mem_singleton] at hx; subst hx; exact mem_Icc.mpr ⟨hm1, hmN⟩
    have hC₂sub : C₂ ⊆ Finset.Icc 1 N := prefComp_subset hdr (by omega) hN1
    let large₁ : Finset ℕ := Finset.Icc 1 N \ C₁
    let large₂ : Finset ℕ := Finset.Icc 1 N \ C₂
    have hpart₁ : partOf N v large₁ := by
      refine ⟨Finset.sdiff_subset, ?_⟩
      have hs := sum_compl_add hC₁sub
      simp only [C₁, Finset.sum_singleton] at hs
      dsimp only [large₁, C₁]
      omega
    have hpart₂ : partOf N v large₂ := by
      refine ⟨Finset.sdiff_subset, ?_⟩
      have hs := sum_compl_add hC₂sub
      rw [show ∑ x ∈ C₂, x = m by rw [prefComp_sum hdr, ← hmd]] at hs
      dsimp only [large₂]
      omega
    have hext₁ : extremal N large₁ := by
      left
      refine ⟨m, hmN, ?_⟩
      ext x; simp only [large₁, C₁, mem_sdiff, mem_singleton, mem_erase, mem_Icc]
      tauto
    have hext₂ : extremal N large₂ := extremal_sdiff_prefComp hdr (by omega) hN1
    have hEC₁ : E N C₁ = 2 ^ (m - 1) := E_singleton hm1 hmN
    have hEC₂ : N.choose (r - 1) ≤ E N C₂ := by
      have := choose_pred_le_E hN1 hC₂sub (by rw [prefComp_card hdr]; exact hr1)
      rwa [prefComp_card hdr] at this
    -- Pick whichever of large₁, large₂ maximizes E N (complement)
    have hE_max : ∀ C : Finset ℕ, C ⊆ Finset.Icc 1 N → (∑ x ∈ C, x) = m →
        E N C ≤ max (E N C₁) (E N C₂) := by
      intro C hCsub hCsum
      have hCpos : ∀ x ∈ C, 1 ≤ x := fun x hx => (mem_Icc.mp (hCsub hx)).1
      have hCne : 1 ≤ C.card := by
        by_contra h0
        have he : C = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [he, Finset.sum_empty] at hCsum; omega
      have hCle : C.card ≤ r := card_le_rmax hCpos (hCsum.trans hmd) hdr
      by_cases hc1 : C.card = 1
      · rcases Finset.card_eq_one.mp hc1 with ⟨x, rfl⟩
        rw [Finset.sum_singleton] at hCsum
        subst hCsum
        exact le_max_left _ _
      · by_cases hcr : C.card = r
        · exact le_trans (half1_E_le hCsub hcr (hCsum.trans hmd) hdr (by omega)) (le_max_right _ _)
        · have h2 := half2_E_le hCsub (hCsum.trans hmd) hdr (by omega) (by omega) (by omega)
          rw [← hmd] at h2
          exact le_trans h2 (max_le_max (by rw [hEC₁]) hEC₂)
    by_cases hcmp : E N C₁ ≤ E N C₂
    · refine ⟨large₂, hpart₂, hext₂, ?_⟩
      intro μ ⟨hμsub, hμsum⟩
      rw [subpartCount_le_iff_E_le Finset.sdiff_subset hμsub,
          Finset.sdiff_sdiff_eq_self hC₂sub]
      have hCsum : ∑ x ∈ Finset.Icc 1 N \ μ, x = m := by
        have := sum_compl_add hμsub; omega
      have hle := hE_max (Finset.Icc 1 N \ μ) Finset.sdiff_subset hCsum
      rw [max_eq_right hcmp] at hle
      exact hle
    · refine ⟨large₁, hpart₁, hext₁, ?_⟩
      intro μ ⟨hμsub, hμsum⟩
      rw [subpartCount_le_iff_E_le Finset.sdiff_subset hμsub,
          Finset.sdiff_sdiff_eq_self hC₁sub]
      have hCsum : ∑ x ∈ Finset.Icc 1 N \ μ, x = m := by
        have := sum_compl_add hμsub; omega
      have hle := hE_max (Finset.Icc 1 N \ μ) Finset.sdiff_subset hCsum
      rw [max_eq_left (le_of_not_ge hcmp)] at hle
      exact hle

end OMA.P_arxiv_1911_11038

/-- Proof of arXiv:1911.11038 (Nicklasson, Conjecture B.1 / Conjecture 3.4). -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_11038.main :=
  OMA.P_arxiv_1911_11038.main_proof
