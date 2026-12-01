import OMAStatements.S_oeis_a069269

/-!
# Proof of OEIS A069269 (David Callan's conjecture)

We prove that for all `1 ≤ k ≤ n`, the number of permutations of `Fin n` avoiding the classical
patterns `4-2-3-1` and `4-2-5-1-3` whose last ascent ends at 1-indexed position `k` equals
`T (n - 1) (k - 1) = C(n - 1 + 2(k - 1), k - 1) * (n - k + 1) / (n + k - 1)`.

## Proof outline
Let `r = n - k + 1` (`1 ≤ r ≤ n`) and `d = k - 1` (`n = r + d`).
1. Let `D n r` be the set of `{4231, 42513}`-avoiding permutations of `Fin n` whose last `r`
   entries are strictly decreasing (`DecTail π r`), and let `I n r ⊆ D n r` be the subset of
   direct-sum-indecomposable permutations.
2. Since `4231` and `42513` are direct-sum-indecomposable, splitting off the last direct-sum
   component gives `|D n r| = ∑_{c=0}^{n-r} |Av c| * |I (n - c) r|`, and in particular
   `|Av n| = ∑_{c=0}^{n-1} |Av c| * |I (n - c) 1|`.
3. For `1 ≤ r < n`, partition `I n r` by the position `p_max` of the maximum value `n - 1`:
   - `p_max = n - r` (`Hit n r`): deleting `n - 1` gives a bijection `Hit n r ≅ I (n - 1) (r - 1)`
     for `r ≥ 2`, and `Hit n 1 = ∅` for `n ≥ 2`.
   - `p_max < n - r` (`P n r`): splits further into `I n (r + 1)` and `E n r` (where
     `π (n - r - 1) < π (n - r)`).
   - Our core bijection `E n r ≅ P (n + 1) (r + 2)` moves `v = π (n - r - 1)` to the end and
     re-indexes the strictly decreasing active values `> v` from `p_max` onwards by inserting the
     new maximum `n` at the index `j = #{x ∈ X : x < π (n - r)}`.
   This yields the exact recurrence `|I n r| = |I (n - 1) (r - 1)| + |I (n + 1) (r + 2)|`.
4. By induction on `(d, r)`, `|I (r + d) r| = R r d := C(r + 3d - 1, d) * r / (r + 2d)`.
5. The Raney convolution `∑_{a=0}^d R 1 a * R r (d - a) = R (r + 1) d` implies
   `|D n r| = |I n r| + |D n (r + 1)|`, hence `count n k = |D n r| - |D n (r + 1)| = |I n r| = R r d`.
-/

namespace OeisA069269Proof

open OMA.S_oeis_a069269

/-! ### Part 1: Raney numbers and algebraic recurrences -/

private def R (r d : ℕ) : ℚ :=
  if r = 0 then (if d = 0 then 1 else 0)
  else (Nat.choose (r + 3 * d - 1) d : ℚ) * (r : ℚ) / ((r : ℚ) + 2 * (d : ℚ))

private lemma R_zero_zero : R 0 0 = 1 := by simp [R]

private lemma R_zero_succ (d : ℕ) : R 0 (d + 1) = 0 := by simp [R]

private lemma R_pos_zero {r : ℕ} (hr : 1 ≤ r) : R r 0 = 1 := by
  have hr0 : r ≠ 0 := by omega
  have hrq : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
  simp [R, hr0, hrq]

private lemma R_eq_T {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    R (n - k + 1) (k - 1) = T (n - 1) (k - 1) := by
  have hr0 : n - k + 1 ≠ 0 := by omega
  simp only [R, hr0, ↓reduceIte, T]
  have htop : n - k + 1 + 3 * (k - 1) - 1 = n - 1 + 2 * (k - 1) := by omega
  rw [htop]
  have hnum : ((n - k + 1 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) - ((k - 1 : ℕ) : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub hk1]
    push_cast
    ring
  have hden : ((n - k + 1 : ℕ) : ℚ) + 2 * ((k - 1 : ℕ) : ℚ) =
      ((n - 1 : ℕ) : ℚ) + ((k - 1 : ℕ) : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub hk1]
    push_cast
    ring
  rw [hden, hnum]

private lemma R_rec {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    R r d = R (r - 1) d + R (r + 2) (d - 1) := by
  have hd0 : d ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  by_cases hr1 : r = 1
  · subst hr1
    have h0 : R 0 d = 0 := by simp [R, hd0]
    rw [h0, zero_add]
    simp only [R, one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false]
    have h1 : 1 + 3 * d - 1 = 3 * d := by omega
    have h2 : 1 + 2 + 3 * (d - 1) - 1 = 3 * d - 1 := by omega
    rw [h1, h2]
    have hch : d * Nat.choose (3 * d) d = 3 * d * Nat.choose (3 * d - 1) (d - 1) := by
      have hsucc := Nat.add_one_mul_choose_eq (3 * d - 1) (d - 1)
      have ha : 3 * d - 1 + 1 = 3 * d := by omega
      have hb : d - 1 + 1 = d := by omega
      rw [ha, hb] at hsucc
      linarith
    have hchq : (d : ℚ) * (Nat.choose (3 * d) d : ℚ) =
        3 * (d : ℚ) * (Nat.choose (3 * d - 1) (d - 1) : ℚ) := by
      exact_mod_cast hch
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hchq' : (Nat.choose (3 * d) d : ℚ) = 3 * (Nat.choose (3 * d - 1) (d - 1) : ℚ) := by
      apply mul_left_cancel₀ hdq
      linarith
    rw [hchq', Nat.cast_sub hd]
    have hden : (1 : ℚ) + 2 * (d : ℚ) ≠ 0 := by positivity
    have hden2 : (3 : ℚ) + 2 * ((d : ℚ) - 1) = 1 + 2 * (d : ℚ) := by ring
    push_cast
    rw [hden2]
    field_simp [hden]
  · have hr2 : 2 ≤ r := by omega
    have hrm1 : r - 1 ≠ 0 := by omega
    have hrp2 : r + 2 ≠ 0 := by omega
    simp only [R, hr0, hrm1, hrp2, ↓reduceIte]
    set N := r + 3 * d - 2 with hN_def
    have htop0 : r + 3 * d - 1 = N + 1 := by omega
    have htop1 : r - 1 + 3 * d - 1 = N := by omega
    have htop2 : r + 2 + 3 * (d - 1) - 1 = N := by omega
    rw [htop0, htop1, htop2]
    have hch1 : (N + 1) * Nat.choose N d = (N + 1 - d) * Nat.choose (N + 1) d := by
      have hdle : d ≤ N := by omega
      have h1 := Nat.add_one_mul_choose_eq N (N - d)
      have h2 : N - d + 1 = N + 1 - d := by omega
      rw [h2] at h1
      rw [← Nat.choose_symm hdle, ← Nat.choose_symm (by omega : d ≤ N + 1)]
      linarith
    have hch2 : (N + 1) * Nat.choose N (d - 1) = d * Nat.choose (N + 1) d := by
      have h := Nat.add_one_mul_choose_eq N (d - 1)
      have hb : d - 1 + 1 = d := by omega
      rw [hb] at h
      linarith
    have hNd : N + 1 - d = r + 2 * d - 1 := by omega
    rw [hNd] at hch1
    have hch1q : ((N + 1 : ℕ) : ℚ) * (Nat.choose N d : ℚ) =
        ((r + 2 * d - 1 : ℕ) : ℚ) * (Nat.choose (N + 1) d : ℚ) := by exact_mod_cast hch1
    have hch2q : ((N + 1 : ℕ) : ℚ) * (Nat.choose N (d - 1) : ℚ) =
        (d : ℚ) * (Nat.choose (N + 1) d : ℚ) := by exact_mod_cast hch2
    have hN1q : ((N + 1 : ℕ) : ℚ) = (r : ℚ) + 3 * (d : ℚ) - 1 := by
      have : N + 1 = r + 3 * d - 1 := by omega
      rw [this, Nat.cast_sub (by omega : 1 ≤ r + 3 * d)]
      push_cast; ring
    have hden1 : ((r - 1 : ℕ) : ℚ) + 2 * (d : ℚ) = ((r + 2 * d - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ r + 2 * d)]
      push_cast; ring
    have hden2 : ((r + 2 : ℕ) : ℚ) + 2 * ((d - 1 : ℕ) : ℚ) = (r : ℚ) + 2 * (d : ℚ) := by
      rw [Nat.cast_sub hd]; push_cast; ring
    have hposN1 : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hposD1 : ((r + 2 * d - 1 : ℕ) : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by omega)
    have hposD2 : (r : ℚ) + 2 * (d : ℚ) ≠ 0 := by positivity
    rw [hden1, hden2]
    have hc1 : (Nat.choose N d : ℚ) / ((r + 2 * d - 1 : ℕ) : ℚ) =
        (Nat.choose (N + 1) d : ℚ) / ((N + 1 : ℕ) : ℚ) := by
      rw [div_eq_div_iff hposD1 hposN1]
      linarith
    have hc2 : (Nat.choose N (d - 1) : ℚ) =
        (d : ℚ) * (Nat.choose (N + 1) d : ℚ) / ((N + 1 : ℕ) : ℚ) := by
      rw [eq_div_iff hposN1]
      linarith
    have hLHS : (Nat.choose N d : ℚ) * ((r - 1 : ℕ) : ℚ) / ((r + 2 * d - 1 : ℕ) : ℚ) =
        ((r - 1 : ℕ) : ℚ) * (Nat.choose (N + 1) d : ℚ) / ((N + 1 : ℕ) : ℚ) := by
      rw [mul_div_right_comm, hc1]; ring
    rw [hLHS, hc2, Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    push_cast at hN1q
    field_simp [hposN1, hposD2]
    rw [hN1q]
    ring

private lemma R_conv : ∀ d r : ℕ,
    ∑ a ∈ Finset.range (d + 1), R 1 a * R r (d - a) = R (r + 1) d := by
  intro d
  induction d with
  | zero =>
    intro r
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    rw [R_pos_zero (le_refl 1), one_mul]
    by_cases hr : r = 0
    · subst hr; rw [R_zero_zero, R_pos_zero (le_refl 1)]
    · rw [R_pos_zero (by omega), R_pos_zero (by omega)]
  | succ d ihd =>
    intro r
    induction r with
    | zero =>
      rw [Finset.sum_range_succ]
      have hzero : ∑ a ∈ Finset.range (d + 1), R 1 a * R 0 (d + 1 - a) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        have ha' : a < d + 1 := Finset.mem_range.mp ha
        have hpos : d + 1 - a = (d - a) + 1 := by omega
        rw [hpos, R_zero_succ, mul_zero]
      rw [hzero, zero_add, Nat.sub_self, R_zero_zero, mul_one]
    | succ r ihr =>
      rw [Finset.sum_range_succ]
      have hlast : R 1 (d + 1) * R (r + 1) (d + 1 - (d + 1)) = R 1 (d + 1) * R r 0 := by
        rw [Nat.sub_self, R_pos_zero (by omega)]
        by_cases hr0 : r = 0
        · subst hr0; rw [R_zero_zero]
        · rw [R_pos_zero (by omega)]
      have hsplit : ∑ a ∈ Finset.range (d + 1), R 1 a * R (r + 1) (d + 1 - a) =
          (∑ a ∈ Finset.range (d + 1), R 1 a * R r (d + 1 - a)) +
          (∑ a ∈ Finset.range (d + 1), R 1 a * R (r + 3) (d - a)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        have ha' : a < d + 1 := Finset.mem_range.mp ha
        have hrec := R_rec (r := r + 1) (d := d + 1 - a) (by omega) (by omega)
        have h1 : r + 1 - 1 = r := by omega
        have h2 : r + 1 + 2 = r + 3 := by omega
        have h3 : d + 1 - a - 1 = d - a := by omega
        rw [h1, h2, h3] at hrec
        rw [hrec, mul_add]
      rw [hsplit, hlast]
      have hfirst : (∑ a ∈ Finset.range (d + 1), R 1 a * R r (d + 1 - a)) +
          R 1 (d + 1) * R r 0 = ∑ a ∈ Finset.range (d + 2), R 1 a * R r (d + 1 - a) := by
        symm
        rw [Finset.sum_range_succ, Nat.sub_self]
      have hcomb : (∑ a ∈ Finset.range (d + 1), R 1 a * R r (d + 1 - a)) +
          (∑ a ∈ Finset.range (d + 1), R 1 a * R (r + 3) (d - a)) + R 1 (d + 1) * R r 0 =
          ((∑ a ∈ Finset.range (d + 1), R 1 a * R r (d + 1 - a)) + R 1 (d + 1) * R r 0) +
          (∑ a ∈ Finset.range (d + 1), R 1 a * R (r + 3) (d - a)) := by ring
      rw [hcomb, hfirst, ihr, ihd (r + 3)]
      have hrec2 := R_rec (r := r + 2) (d := d + 1) (by omega) (by omega)
      have ha1 : r + 2 - 1 = r + 1 := by omega
      have ha2 : r + 2 + 2 = r + 3 + 1 := by omega
      have ha3 : d + 1 - 1 = d := by omega
      rw [ha1, ha2, ha3] at hrec2
      linarith

/-! ### Part 2: Pattern avoidance, decreasing tail, and direct-sum indecomposability -/

private def Av4231 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (π d < π b ∧ π b < π c ∧ π c < π a)

private def Av42513 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b c d e : Fin n, a < b → b < c → c < d → d < e →
    ¬ (π d < π b ∧ π b < π e ∧ π e < π a ∧ π a < π c)

private lemma fin_lt_max_of_ne {n : ℕ} (hn : 1 ≤ n) {x : Fin n} (hne : x ≠ ⟨n - 1, by omega⟩) :
    x < ⟨n - 1, by omega⟩ :=
  Fin.lt_def.mpr (lt_of_le_of_ne (Nat.le_pred_of_lt x.isLt) (fun h => hne (Fin.ext h)))

private lemma not_contains_4231_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ¬ Contains π ![4, 2, 3, 1] ↔ Av4231 π := by
  constructor
  · intro h a b c d hab hbc hcd ⟨hdb, hbc', hca⟩
    apply h
    let f : Fin 4 → Fin n := fun i =>
      match i with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c
      | ⟨3, _⟩ => d
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      have h02 : a < c := lt_trans hab hbc
      have h13 : b < d := lt_trans hbc hcd
      have h03 : a < d := lt_trans h02 hcd
      fin_cases i <;> fin_cases j <;> dsimp only [f] at *
      all_goals
        first
        | exact (by exfalso; exact absurd hij (by decide))
        | exact hab | exact hbc | exact hcd | exact h02 | exact h13 | exact h03
    · intro i j
      have hdc : π d < π c := lt_trans hdb hbc'
      have hda : π d < π a := lt_trans hdc hca
      have hba : π b < π a := lt_trans hbc' hca
      fin_cases i <;> fin_cases j <;> dsimp only [f]
      all_goals
        constructor <;> intro hlt
        · first
          | decide
          | (exfalso; exact lt_irrefl _ hlt)
          | (exfalso; exact lt_asymm hlt hdb)
          | (exfalso; exact lt_asymm hlt hbc')
          | (exfalso; exact lt_asymm hlt hca)
          | (exfalso; exact lt_asymm hlt hdc)
          | (exfalso; exact lt_asymm hlt hda)
          | (exfalso; exact lt_asymm hlt hba)
        · first
          | (exfalso; exact absurd hlt (by decide))
          | exact hdb | exact hbc' | exact hca | exact hdc | exact hda | exact hba
  · intro h ⟨f, hmono, hord⟩
    have h01 : f 0 < f 1 := hmono (by decide : (0 : Fin 4) < 1)
    have h12 : f 1 < f 2 := hmono (by decide : (1 : Fin 4) < 2)
    have h23 : f 2 < f 3 := hmono (by decide : (2 : Fin 4) < 3)
    have h31 : π (f 3) < π (f 1) := (hord 3 1).mpr (by decide)
    have h12v : π (f 1) < π (f 2) := (hord 1 2).mpr (by decide)
    have h20 : π (f 2) < π (f 0) := (hord 2 0).mpr (by decide)
    exact h (f 0) (f 1) (f 2) (f 3) h01 h12 h23 ⟨h31, h12v, h20⟩

private lemma not_contains_42513_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ¬ Contains π ![4, 2, 5, 1, 3] ↔ Av42513 π := by
  constructor
  · intro h a b c d e hab hbc hcd hde ⟨hdb, hbe, hea, hac⟩
    apply h
    let f : Fin 5 → Fin n := fun i =>
      match i with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c
      | ⟨3, _⟩ => d
      | ⟨4, _⟩ => e
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      have h02 : a < c := lt_trans hab hbc
      have h13 : b < d := lt_trans hbc hcd
      have h24 : c < e := lt_trans hcd hde
      have h03 : a < d := lt_trans h02 hcd
      have h14 : b < e := lt_trans h13 hde
      have h04 : a < e := lt_trans h03 hde
      fin_cases i <;> fin_cases j <;> dsimp only [f] at *
      all_goals
        first
        | exact (by exfalso; exact absurd hij (by decide))
        | exact hab | exact hbc | exact hcd | exact hde
        | exact h02 | exact h13 | exact h24 | exact h03 | exact h14 | exact h04
    · intro i j
      have hde_lt : π d < π e := lt_trans hdb hbe
      have hda : π d < π a := lt_trans hde_lt hea
      have hdc : π d < π c := lt_trans hda hac
      have hba : π b < π a := lt_trans hbe hea
      have hbc_lt : π b < π c := lt_trans hba hac
      have hec : π e < π c := lt_trans hea hac
      fin_cases i <;> fin_cases j <;> dsimp only [f]
      all_goals
        constructor <;> intro hlt
        · first
          | decide
          | (exfalso; exact lt_irrefl _ hlt)
          | (exfalso; exact lt_asymm hlt hdb)
          | (exfalso; exact lt_asymm hlt hbe)
          | (exfalso; exact lt_asymm hlt hea)
          | (exfalso; exact lt_asymm hlt hac)
          | (exfalso; exact lt_asymm hlt hde_lt)
          | (exfalso; exact lt_asymm hlt hda)
          | (exfalso; exact lt_asymm hlt hdc)
          | (exfalso; exact lt_asymm hlt hba)
          | (exfalso; exact lt_asymm hlt hbc_lt)
          | (exfalso; exact lt_asymm hlt hec)
        · first
          | (exfalso; exact absurd hlt (by decide))
          | exact hdb | exact hbe | exact hea | exact hac
          | exact hde_lt | exact hda | exact hdc | exact hba | exact hbc_lt | exact hec
  · intro h ⟨f, hmono, hord⟩
    have h01 : f 0 < f 1 := hmono (by decide : (0 : Fin 5) < 1)
    have h12 : f 1 < f 2 := hmono (by decide : (1 : Fin 5) < 2)
    have h23 : f 2 < f 3 := hmono (by decide : (2 : Fin 5) < 3)
    have h34 : f 3 < f 4 := hmono (by decide : (3 : Fin 5) < 4)
    have h31 : π (f 3) < π (f 1) := (hord 3 1).mpr (by decide)
    have h14 : π (f 1) < π (f 4) := (hord 1 4).mpr (by decide)
    have h40 : π (f 4) < π (f 0) := (hord 4 0).mpr (by decide)
    have h02 : π (f 0) < π (f 2) := (hord 0 2).mpr (by decide)
    exact h (f 0) (f 1) (f 2) (f 3) (f 4) h01 h12 h23 h34 ⟨h31, h14, h40, h02⟩

private def IsAv {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  Av4231 π ∧ Av42513 π

private def IsCut {n : ℕ} (π : Equiv.Perm (Fin n)) (c : ℕ) : Prop :=
  ∀ i : Fin n, i.val < c → (π i).val < c

private def SumInd {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ c : ℕ, 0 < c → c < n → ¬ IsCut π c

private def DecTail {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ) : Prop :=
  r ≤ n ∧ ∀ i j : Fin n, n - r ≤ i.val → i < j → π j < π i

open Classical in
private noncomputable def Av (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter IsAv

open Classical in
private noncomputable def D (n r : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (Av n).filter (fun π => DecTail π r)

open Classical in
private noncomputable def I (n r : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (D n r).filter SumInd

private lemma lastAscent_le_iff_decTail {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin n)) :
    lastAscent π ≤ k ↔ DecTail π (n - k + 1) := by
  unfold lastAscent DecTail
  rw [max_le_iff]
  constructor
  · intro ⟨_, hsup⟩
    refine ⟨by omega, ?_⟩
    -- First show adjacent steps in the tail are decreasing
    have hadj : ∀ m (hm : m + 1 < n), n - (n - k + 1) ≤ m →
        π ⟨m + 1, hm⟩ < π ⟨m, by omega⟩ := by
      intro m hm hge
      by_contra hnot
      have hne : π ⟨m, by omega⟩ ≠ π ⟨m + 1, hm⟩ := by
        intro heq; have := π.injective heq; simp at this
      have hlt : π ⟨m, by omega⟩ < π ⟨m + 1, hm⟩ := lt_of_le_of_ne (not_lt.mp hnot) hne
      have hmem : (⟨m, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).filter (fun i =>
          ∃ j : Fin n, j.val = i.val + 1 ∧ π i < π j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨m + 1, hm⟩, rfl, hlt⟩
      have hle := Finset.le_sup (f := fun i : Fin n => i.val + 2) hmem
      have hlt_k : m + 2 ≤ k := le_trans hle hsup
      omega
    -- By induction on j.val - i.val
    intro i j hi hij
    have hdiff : ∀ t (ht : i.val + t + 1 < n), π ⟨i.val + t + 1, ht⟩ < π i := by
      intro t
      induction t with
      | zero =>
        intro ht
        exact hadj i.val ht hi
      | succ t ih =>
        intro ht
        have hstep := hadj (i.val + t + 1) ht (by omega)
        exact lt_trans hstep (ih (by omega))
    have hjeq : j = ⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ := by
      ext; dsimp only; have : i.val < j.val := hij; omega
    rw [hjeq]
    exact hdiff (j.val - i.val - 1) (by have : i.val < j.val := hij; omega)
  · intro ⟨_, hdec⟩
    refine ⟨hk1, Finset.sup_le ?_⟩
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨j, hjval, hlt⟩
    by_contra hgt
    have hi_ge : n - (n - k + 1) ≤ i.val := by omega
    have hij : i < j := by change i.val < j.val; omega
    exact lt_asymm hlt (hdec i j hi_ge hij)

private lemma count_add_D_succ {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    count n k + (D n (n - k + 2)).card = (D n (n - k + 1)).card := by
  classical
  set r := n - k + 1 with hr_def
  have hsub : D n (r + 1) ⊆ D n r := by
    intro π hπ
    simp only [D, Finset.mem_filter] at hπ ⊢
    refine ⟨hπ.1, by omega, ?_⟩
    intro i j hi hij
    exact hπ.2.2 i j (by omega) hij
  have hsdiff : (D n r) \ (D n (r + 1)) =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π =>
        ¬ Contains π ![4, 2, 3, 1] ∧ ¬ Contains π ![4, 2, 5, 1, 3] ∧ lastAscent π = k) := by
    ext π
    simp only [Finset.mem_sdiff, D, Av, Finset.mem_filter, Finset.mem_univ, true_and,
      IsAv, not_contains_4231_iff, not_contains_42513_iff]
    constructor
    · intro ⟨⟨hav, hdec⟩, hnot⟩
      refine ⟨hav.1, hav.2, ?_⟩
      have hle : lastAscent π ≤ k := (lastAscent_le_iff_decTail hk1 hkn π).mpr hdec
      by_cases hk1' : k = 1
      · have hge : 1 ≤ lastAscent π := le_max_left _ _
        omega
      · have hnotdec : ¬ DecTail π (r + 1) := fun h => hnot ⟨hav, h⟩
        have hrr : n - (k - 1) + 1 = r + 1 := by omega
        have hnotle : ¬ lastAscent π ≤ k - 1 := by
          rw [lastAscent_le_iff_decTail (by omega) (by omega) π, hrr]
          exact hnotdec
        omega
    · intro ⟨h1, h2, hla⟩
      refine ⟨⟨⟨h1, h2⟩, (lastAscent_le_iff_decTail hk1 hkn π).mp (le_of_eq hla)⟩, ?_⟩
      intro ⟨_, hdec2⟩
      by_cases hk1' : k = 1
      · have := hdec2.1; omega
      · have hrr : n - (k - 1) + 1 = r + 1 := by omega
        rw [← hrr] at hdec2
        have hle := (lastAscent_le_iff_decTail (by omega) (by omega) π).mpr hdec2
        omega
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hcount_eq : ((D n r) \ (D n (r + 1))).card = count n k := by
    rw [hsdiff]; rfl
  rw [hcount_eq] at hcard
  have hr1 : r + 1 = n - k + 2 := by omega
  rw [hr1] at hcard
  exact hcard

private lemma strictAnti_eq_of_image_eq {k n : ℕ} {f g : Fin k → Fin n}
    (hf : StrictAnti f) (hg : StrictAnti g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  classical
  funext i
  have hcnt : ∀ (h : Fin k → Fin n), StrictAnti h → ∀ x : Fin k,
      ((Finset.univ.image h).filter (fun y => h x < y)).card = x.val := by
    intro h hh x
    have heq : (Finset.univ.image h).filter (fun y => h x < y) =
        (Finset.univ.filter (fun z : Fin k => z < x)).image h := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z, rfl⟩, hlt⟩
        exact ⟨z, (hh.lt_iff_gt).mp hlt, rfl⟩
      · rintro ⟨z, hzx, rfl⟩
        exact ⟨⟨z, rfl⟩, hh hzx⟩
    rw [heq, Finset.card_image_of_injective _ hh.injective]
    have hlt_eq : (Finset.univ.filter (fun z : Fin k => z < x)).card = x.val := by
      have hbij : Finset.univ.filter (fun z : Fin k => z < x) =
          (Finset.range x.val).attach.image (fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) x.isLt⟩) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hz; exact ⟨z.val, hz, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact hm
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (Fin.mk.inj hab)
    exact hlt_eq
  have h1 := hcnt f hf i
  have h2 := hcnt g hg i
  rw [himg] at h1
  have hfmem : f i ∈ Finset.univ.image g := by
    rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hgmem : g i ∈ Finset.univ.image g := Finset.mem_image_of_mem g (Finset.mem_univ i)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (Finset.univ.image g).filter (fun y => g i < y) ⊂
        (Finset.univ.image g).filter (fun y => f i < y) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨g i, Finset.mem_filter.mpr ⟨hgmem, hlt⟩, by simp⟩
      · intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, lt_trans hlt hy.2⟩
    have := Finset.card_lt_card hsub
    omega
  · have hsub : (Finset.univ.image g).filter (fun y => f i < y) ⊂
        (Finset.univ.image g).filter (fun y => g i < y) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨f i, Finset.mem_filter.mpr ⟨hfmem, hgt⟩, by simp⟩
      · intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, lt_trans hgt hy.2⟩
    have := Finset.card_lt_card hsub
    omega

private lemma card_I_diag {r : ℕ} (hr : 1 ≤ r) : (I r r).card = 1 := by
  classical
  have heq : I r r = {Fin.revPerm} := by
    ext π
    simp only [I, D, Av, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨⟨_, hdec⟩, _⟩
      have hanti : StrictAnti π := fun i j hij => hdec.2 i j (by omega) hij
      have hrev : StrictAnti (Fin.revPerm : Equiv.Perm (Fin r)) := fun i j hij => by
        change r - (j.val + 1) < r - (i.val + 1)
        have hi := i.isLt; have hj := j.isLt; change i.val < j.val at hij; omega
      have himg : Finset.univ.image (π : Fin r → Fin r) =
          Finset.univ.image (Fin.revPerm : Fin r → Fin r) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ => ⟨Fin.revPerm.symm y, Fin.revPerm.apply_symm_apply y⟩,
               fun _ => ⟨π.symm y, π.apply_symm_apply y⟩⟩
      exact Equiv.ext (congrFun (strictAnti_eq_of_image_eq hanti hrev himg))
    · rintro rfl
      refine ⟨⟨⟨?_, ?_⟩, le_refl r, ?_⟩, ?_⟩
      · intro a b c d _ hbc _ ⟨_, hbc', _⟩
        change r - (b.val + 1) < r - (c.val + 1) at hbc'
        have := b.isLt; have := c.isLt; change b.val < c.val at hbc; omega
      · intro a b c d e hab hbc _ _ ⟨_, _, _, hac⟩
        change r - (a.val + 1) < r - (c.val + 1) at hac
        have := a.isLt; have := c.isLt
        have : a.val < c.val := lt_trans hab hbc; omega
      · intro i j _ hij
        change r - (j.val + 1) < r - (i.val + 1)
        have := i.isLt; have := j.isLt; change i.val < j.val at hij; omega
      · intro c hc0 hcr hcut
        have h0 := hcut ⟨0, by omega⟩ hc0
        change r - (0 + 1) < c at h0
        omega
  rw [heq, Finset.card_singleton]

private lemma card_Av_zero : (Av 0).card = 1 := by
  classical
  have heq : Av 0 = Finset.univ := by
    ext π
    simp only [Av, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, IsAv]
    exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  rw [heq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

/-! ### Part 3: Direct-sum decomposition of `D n r` -/

private lemma isCut_iff_ge {n : ℕ} (π : Equiv.Perm (Fin n)) (c : ℕ) (hcut : IsCut π c) :
    ∀ i : Fin n, c ≤ i.val → c ≤ (π i).val := by
  classical
  intro i hi
  by_contra hlt
  push Not at hlt
  -- Count elements mapping into {0..c-1}: all i < c already map into {0..c-1}, plus this i >= c!
  have hhc : c ≤ n := by omega
  let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < c)
  have hsub : insert i S ⊆ Finset.univ.filter (fun x : Fin n => (π x).val < c) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
    rcases hx with rfl | hx
    · exact hlt
    · exact hcut x hx
  have hnotmem : i ∉ S := by simp [S]; omega
  have hcard1 : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hnotmem
  have hcard2 : (Finset.univ.filter (fun x : Fin n => (π x).val < c)).card = S.card := by
    apply Finset.card_bij (fun x _ => π x)
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢; exact hx
    · intro x _ y _ hxy; exact π.injective hxy
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy ⊢
      exact ⟨π.symm y, by simpa using hy, π.apply_symm_apply y⟩
  have hle := Finset.card_le_card hsub
  omega

private def permSumTo {c n : ℕ} (hc : c ≤ n)
    (σ : Equiv.Perm (Fin c)) (τ : Equiv.Perm (Fin (n - c))) : Equiv.Perm (Fin n) where
  toFun i :=
    if hi : i.val < c then ⟨(σ ⟨i.val, hi⟩).val, by have := (σ ⟨i.val, hi⟩).isLt; omega⟩
    else ⟨c + (τ ⟨i.val - c, by omega⟩).val, by have := (τ ⟨i.val - c, by omega⟩).isLt; omega⟩
  invFun i :=
    if hi : i.val < c then ⟨(σ.symm ⟨i.val, hi⟩).val, by have := (σ.symm ⟨i.val, hi⟩).isLt; omega⟩
    else ⟨c + (τ.symm ⟨i.val - c, by omega⟩).val, by have := (τ.symm ⟨i.val - c, by omega⟩).isLt; omega⟩
  left_inv i := by
    by_cases hi : i.val < c
    · simp only [dif_pos hi, dif_pos (σ ⟨i.val, hi⟩).isLt]
      ext; simp
    · have hge : ¬ c + (τ ⟨i.val - c, by omega⟩).val < c := by omega
      simp only [dif_neg hi, dif_neg hge]
      ext; dsimp only
      have hsub : c + (τ ⟨i.val - c, by omega⟩).val - c = (τ ⟨i.val - c, by omega⟩).val := by omega
      have : (⟨c + (τ ⟨i.val - c, by omega⟩).val - c, by omega⟩ : Fin (n - c)) =
          τ ⟨i.val - c, by omega⟩ := Fin.ext hsub
      rw [this, Equiv.symm_apply_apply]
      dsimp only; omega
  right_inv i := by
    by_cases hi : i.val < c
    · simp only [dif_pos hi, dif_pos (σ.symm ⟨i.val, hi⟩).isLt]
      ext; simp
    · have hge : ¬ c + (τ.symm ⟨i.val - c, by omega⟩).val < c := by omega
      simp only [dif_neg hi, dif_neg hge]
      ext; dsimp only
      have hsub : c + (τ.symm ⟨i.val - c, by omega⟩).val - c = (τ.symm ⟨i.val - c, by omega⟩).val := by omega
      have : (⟨c + (τ.symm ⟨i.val - c, by omega⟩).val - c, by omega⟩ : Fin (n - c)) =
          τ.symm ⟨i.val - c, by omega⟩ := Fin.ext hsub
      rw [this, Equiv.apply_symm_apply]
      dsimp only; omega

private lemma permSumTo_val_lt {c n : ℕ} (hc : c ≤ n)
    (σ : Equiv.Perm (Fin c)) (τ : Equiv.Perm (Fin (n - c))) (i : Fin n) (hi : i.val < c) :
    (permSumTo hc σ τ i).val = (σ ⟨i.val, hi⟩).val := by
  simp [permSumTo, dif_pos hi]

private lemma permSumTo_val_ge {c n : ℕ} (hc : c ≤ n)
    (σ : Equiv.Perm (Fin c)) (τ : Equiv.Perm (Fin (n - c))) (i : Fin n) (hi : c ≤ i.val) :
    (permSumTo hc σ τ i).val = c + (τ ⟨i.val - c, by omega⟩).val := by
  have hnot : ¬ i.val < c := by omega
  simp [permSumTo, dif_neg hnot]

private lemma permSumTo_isCut {c n : ℕ} (hc : c ≤ n)
    (σ : Equiv.Perm (Fin c)) (τ : Equiv.Perm (Fin (n - c))) :
    IsCut (permSumTo hc σ τ) c := by
  intro i hi
  rw [permSumTo_val_lt hc σ τ i hi]
  exact (σ ⟨i.val, hi⟩).isLt

private lemma permSumTo_av4231 {c n : ℕ} (hc : c ≤ n)
    (σ : Equiv.Perm (Fin c)) (τ : Equiv.Perm (Fin (n - c)))
    (hσ : Av4231 σ) (hτ : Av4231 τ) : Av4231 (permSumTo hc σ τ) := by
  intro a b x d hab hbx hxd ⟨hdb, hbx', hxa⟩
  by_cases hd : d.val < c
  · have ha : a.val < c := lt_trans (lt_trans hab hbx) (lt_trans hxd hd)
    have hb : b.val < c := lt_trans (lt_trans hbx hxd) hd
    have hx : x.val < c := lt_trans hxd hd
    apply hσ ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨x.val, hx⟩ ⟨d.val, hd⟩ hab hbx hxd
    refine ⟨?_, ?_, ?_⟩
    · change (σ ⟨d.val, hd⟩).val < (σ ⟨b.val, hb⟩).val
      rw [← permSumTo_val_lt hc σ τ d hd, ← permSumTo_val_lt hc σ τ b hb]; exact hdb
    · change (σ ⟨b.val, hb⟩).val < (σ ⟨x.val, hx⟩).val
      rw [← permSumTo_val_lt hc σ τ b hb, ← permSumTo_val_lt hc σ τ x hx]; exact hbx'
    · change (σ ⟨x.val, hx⟩).val < (σ ⟨a.val, ha⟩).val
      rw [← permSumTo_val_lt hc σ τ x hx, ← permSumTo_val_lt hc σ τ a ha]; exact hxa
  · push Not at hd
    by_cases ha : a.val < c
    · have hva : (permSumTo hc σ τ a).val < c := permSumTo_isCut hc σ τ a ha
      have hvd : c ≤ (permSumTo hc σ τ d).val := by
        rw [permSumTo_val_ge hc σ τ d hd]; omega
      have hda : (permSumTo hc σ τ d).val < (permSumTo hc σ τ a).val :=
        lt_trans (lt_trans hdb hbx') hxa
      omega
    · push Not at ha
      have hb : c ≤ b.val := le_trans ha (le_of_lt hab)
      have hx : c ≤ x.val := le_trans hb (le_of_lt hbx)
      apply hτ ⟨a.val - c, by omega⟩ ⟨b.val - c, by omega⟩ ⟨x.val - c, by omega⟩ ⟨d.val - c, by omega⟩
        (by change a.val - c < b.val - c; change a.val < b.val at hab; omega)
        (by change b.val - c < x.val - c; change b.val < x.val at hbx; omega)
        (by change x.val - c < d.val - c; change x.val < d.val at hxd; omega)
      have h1 : (permSumTo hc σ τ d).val < (permSumTo hc σ τ b).val := hdb
      have h2 : (permSumTo hc σ τ b).val < (permSumTo hc σ τ x).val := hbx'
      have h3 : (permSumTo hc σ τ x).val < (permSumTo hc σ τ a).val := hxa
      rw [permSumTo_val_ge hc σ τ d hd, permSumTo_val_ge hc σ τ b hb] at h1
      rw [permSumTo_val_ge hc σ τ b hb, permSumTo_val_ge hc σ τ x hx] at h2
      rw [permSumTo_val_ge hc σ τ x hx, permSumTo_val_ge hc σ τ a ha] at h3
      exact ⟨by omega, by omega, by omega⟩

private lemma permSumTo_av42513 {c n : ℕ} (hc : c ≤ n)
    (σ : Equiv.Perm (Fin c)) (τ : Equiv.Perm (Fin (n - c)))
    (hσ : Av42513 σ) (hτ : Av42513 τ) : Av42513 (permSumTo hc σ τ) := by
  intro a b x d e hab hbx hxd hde ⟨hdb, hbe, hea, hax⟩
  by_cases he : e.val < c
  · have hd : d.val < c := lt_trans hde he
    have hx : x.val < c := lt_trans hxd hd
    have hb : b.val < c := lt_trans hbx hx
    have ha : a.val < c := lt_trans hab hb
    apply hσ ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨x.val, hx⟩ ⟨d.val, hd⟩ ⟨e.val, he⟩ hab hbx hxd hde
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (σ ⟨d.val, hd⟩).val < (σ ⟨b.val, hb⟩).val
      rw [← permSumTo_val_lt hc σ τ d hd, ← permSumTo_val_lt hc σ τ b hb]; exact hdb
    · change (σ ⟨b.val, hb⟩).val < (σ ⟨e.val, he⟩).val
      rw [← permSumTo_val_lt hc σ τ b hb, ← permSumTo_val_lt hc σ τ e he]; exact hbe
    · change (σ ⟨e.val, he⟩).val < (σ ⟨a.val, ha⟩).val
      rw [← permSumTo_val_lt hc σ τ e he, ← permSumTo_val_lt hc σ τ a ha]; exact hea
    · change (σ ⟨a.val, ha⟩).val < (σ ⟨x.val, hx⟩).val
      rw [← permSumTo_val_lt hc σ τ a ha, ← permSumTo_val_lt hc σ τ x hx]; exact hax
  · push Not at he
    by_cases ha : a.val < c
    · have hva : (permSumTo hc σ τ a).val < c := permSumTo_isCut hc σ τ a ha
      have hve : c ≤ (permSumTo hc σ τ e).val := by
        rw [permSumTo_val_ge hc σ τ e he]; omega
      have hea' : (permSumTo hc σ τ e).val < (permSumTo hc σ τ a).val := hea
      omega
    · push Not at ha
      have hb : c ≤ b.val := le_trans ha (le_of_lt hab)
      have hx : c ≤ x.val := le_trans hb (le_of_lt hbx)
      have hd : c ≤ d.val := le_trans hx (le_of_lt hxd)
      apply hτ ⟨a.val - c, by omega⟩ ⟨b.val - c, by omega⟩ ⟨x.val - c, by omega⟩
        ⟨d.val - c, by omega⟩ ⟨e.val - c, by omega⟩
        (by change a.val - c < b.val - c; change a.val < b.val at hab; omega)
        (by change b.val - c < x.val - c; change b.val < x.val at hbx; omega)
        (by change x.val - c < d.val - c; change x.val < d.val at hxd; omega)
        (by change d.val - c < e.val - c; change d.val < e.val at hde; omega)
      have h1 : (permSumTo hc σ τ d).val < (permSumTo hc σ τ b).val := hdb
      have h2 : (permSumTo hc σ τ b).val < (permSumTo hc σ τ e).val := hbe
      have h3 : (permSumTo hc σ τ e).val < (permSumTo hc σ τ a).val := hea
      have h4 : (permSumTo hc σ τ a).val < (permSumTo hc σ τ x).val := hax
      rw [permSumTo_val_ge hc σ τ d hd, permSumTo_val_ge hc σ τ b hb] at h1
      rw [permSumTo_val_ge hc σ τ b hb, permSumTo_val_ge hc σ τ e he] at h2
      rw [permSumTo_val_ge hc σ τ e he, permSumTo_val_ge hc σ τ a ha] at h3
      rw [permSumTo_val_ge hc σ τ a ha, permSumTo_val_ge hc σ τ x hx] at h4
      exact ⟨by omega, by omega,
             by omega, by omega⟩

private lemma card_D_decomp {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (D n r).card = ∑ c ∈ Finset.range (n - r + 1), (Av c).card * (I (n - c) r).card := by
  classical
  let Dom := (Finset.range (n - r + 1)).sigma fun c => Av c ×ˢ I (n - c) r
  have hdom : Dom.card = ∑ c ∈ Finset.range (n - r + 1), (Av c).card * (I (n - c) r).card := by
    simp [Dom, Finset.card_sigma, Finset.card_product]
  rw [← hdom]
  symm
  refine Finset.card_bij
    (fun (x : (c : ℕ) × (Equiv.Perm (Fin c) × Equiv.Perm (Fin (n - c)))) (hx : x ∈ Dom) =>
      permSumTo (by
        have hc := (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)
        omega : x.1 ≤ n) x.2.1 x.2.2) ?_ ?_ ?_
  · -- Maps into D n r
    intro ⟨c, σ, τ⟩ hx
    simp only [Dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Av, I, D, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨hc, hσ, ⟨hτav, hτdec⟩, _⟩
    refine ⟨⟨permSumTo_av4231 _ σ τ hσ.1 hτav.1, permSumTo_av42513 _ σ τ hσ.2 hτav.2⟩, hrn, ?_⟩
    intro i j hi hij
    have hic : c ≤ i.val := by omega
    have hjc : c ≤ j.val := le_trans hic (le_of_lt hij)
    change (permSumTo _ σ τ j).val < (permSumTo _ σ τ i).val
    rw [permSumTo_val_ge _ σ τ j hjc, permSumTo_val_ge _ σ τ i hic]
    have hlt := hτdec.2 ⟨i.val - c, by omega⟩ ⟨j.val - c, by omega⟩ (by dsimp only; omega)
      (by change i.val - c < j.val - c; change i.val < j.val at hij; omega)
    change (τ ⟨j.val - c, _⟩).val < (τ ⟨i.val - c, _⟩).val at hlt
    omega
  · -- Injective
    intro ⟨c₁, σ₁, τ₁⟩ hx₁ ⟨c₂, σ₂, τ₂⟩ hx₂ heq
    simp only [Dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      I, D, Av, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hc12 : c₁ = c₂ := by
      have hnotlt : ∀ {a b : ℕ} {σa : Equiv.Perm (Fin a)} {τa : Equiv.Perm (Fin (n - a))}
          {σb : Equiv.Perm (Fin b)} {τb : Equiv.Perm (Fin (n - b))}
          (ha : a ≤ n) (hb : b < n),
          SumInd τa → permSumTo ha σa τa = permSumTo (le_of_lt hb) σb τb → ¬ a < b := by
        intro a b σa τa σb τb ha hb hsum_a heq_ab hlt
        have hcut2 : IsCut (permSumTo ha σa τa) b := by
          rw [heq_ab]; exact permSumTo_isCut (le_of_lt hb) σb τb
        apply hsum_a (b - a) (by omega) (by omega)
        intro j hj
        have hi : a + j.val < b := by omega
        have hlt2 := hcut2 ⟨a + j.val, by omega⟩ hi
        rw [permSumTo_val_ge ha σa τa ⟨a + j.val, by omega⟩ (by dsimp only; omega)] at hlt2
        have hjeq : (⟨a + j.val - a, by omega⟩ : Fin (n - a)) = j := by ext; dsimp only; omega
        rw [hjeq] at hlt2
        omega
      have hc1_lt : c₁ < n := by have := hx₁.1; omega
      have hc2_lt : c₂ < n := by have := hx₂.1; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hnotlt (le_of_lt hc1_lt) hc2_lt hx₁.2.2.2 heq hlt
      · exact hnotlt (le_of_lt hc2_lt) hc1_lt hx₂.2.2.2 heq.symm hlt
    subst hc12
    have hσeq : σ₁ = σ₂ := by
      ext i
      have h := congrArg (fun f : Equiv.Perm (Fin n) => (f ⟨i.val, by omega⟩).val) heq
      rw [permSumTo_val_lt _ σ₁ τ₁ ⟨i.val, by omega⟩ i.isLt,
          permSumTo_val_lt _ σ₂ τ₂ ⟨i.val, by omega⟩ i.isLt] at h
      exact h
    have hτeq : τ₁ = τ₂ := by
      ext j
      have h := congrArg (fun f : Equiv.Perm (Fin n) => (f ⟨c₁ + j.val, by omega⟩).val) heq
      rw [permSumTo_val_ge _ σ₁ τ₁ ⟨c₁ + j.val, by omega⟩ (by dsimp only; omega),
          permSumTo_val_ge _ σ₂ τ₂ ⟨c₁ + j.val, by omega⟩ (by dsimp only; omega)] at h
      have hjeq : (⟨c₁ + j.val - c₁, by omega⟩ : Fin (n - c₁)) = j := by ext; dsimp only; omega
      rw [hjeq] at h
      omega
    subst hσeq; subst hτeq; rfl
  · -- Surjective
    intro π hπ
    simp only [D, Av, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    rcases hπ with ⟨hπav, hπdec⟩
    let cuts := (Finset.range n).filter (IsCut π)
    have h0mem : 0 ∈ cuts := by
      simp only [cuts, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fun i hi => by omega⟩
    let c := cuts.max' ⟨0, h0mem⟩
    have hcmem : c ∈ cuts := Finset.max'_mem cuts ⟨0, h0mem⟩
    have hc_lt : c < n := Finset.mem_range.mp (Finset.mem_filter.mp hcmem).1
    have hcut : IsCut π c := (Finset.mem_filter.mp hcmem).2
    have hmax : ∀ c' < n, IsCut π c' → c' ≤ c := fun c' hc' hcut' =>
      Finset.le_max' cuts c' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc', hcut'⟩)
    -- Show c ≤ n - r (otherwise c - 1 ≥ n - r gives an ascent c - 1 -> c!)
    have hc_le : c ≤ n - r := by
      by_contra hgt
      push Not at hgt
      have hcpos : 0 < c := by omega
      let p1 : Fin n := ⟨c - 1, by omega⟩
      let p2 : Fin n := ⟨c, hc_lt⟩
      have h1 : (π p1).val < c := hcut p1 (by dsimp only [p1]; omega)
      have h2 : c ≤ (π p2).val := isCut_iff_ge π c hcut p2 (le_refl c)
      have hdec := hπdec.2 p1 p2 (by dsimp only [p1]; omega) (by change c - 1 < c; omega)
      have hdec' : (π p2).val < (π p1).val := hdec
      omega
    -- Construct σ : Equiv.Perm (Fin c) and τ : Equiv.Perm (Fin (n - c))
    have hinv_cut : IsCut π.symm c := by
      intro y hy
      by_contra hge
      push Not at hge
      have := isCut_iff_ge π c hcut (π.symm y) hge
      rw [π.apply_symm_apply] at this
      omega
    have hinv_ge : ∀ y : Fin n, c ≤ y.val → c ≤ (π.symm y).val :=
      isCut_iff_ge π.symm c hinv_cut
    let σ : Equiv.Perm (Fin c) := {
      toFun := fun i => ⟨(π ⟨i.val, by omega⟩).val, hcut ⟨i.val, by omega⟩ i.isLt⟩
      invFun := fun i => ⟨(π.symm ⟨i.val, by omega⟩).val, hinv_cut ⟨i.val, by omega⟩ i.isLt⟩
      left_inv := fun i => by ext; dsimp only; exact congrArg Fin.val (π.symm_apply_apply ⟨i.val, by omega⟩)
      right_inv := fun i => by ext; dsimp only; exact congrArg Fin.val (π.apply_symm_apply ⟨i.val, by omega⟩)
    }
    let τ : Equiv.Perm (Fin (n - c)) := {
      toFun := fun j => ⟨(π ⟨c + j.val, by omega⟩).val - c, by omega⟩
      invFun := fun j => ⟨(π.symm ⟨c + j.val, by omega⟩).val - c, by omega⟩
      left_inv := fun j => by
        ext; dsimp only
        have hge := isCut_iff_ge π c hcut ⟨c + j.val, by omega⟩ (by dsimp only; omega)
        have heq : (⟨c + ((π ⟨c + j.val, by omega⟩).val - c), by omega⟩ : Fin n) =
            π ⟨c + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, π.symm_apply_apply]; dsimp only; omega
      right_inv := fun j => by
        ext; dsimp only
        have hge := hinv_ge ⟨c + j.val, by omega⟩ (by dsimp only; omega)
        have heq : (⟨c + ((π.symm ⟨c + j.val, by omega⟩).val - c), by omega⟩ : Fin n) =
            π.symm ⟨c + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, π.apply_symm_apply]; dsimp only; omega
    }
    have hsum_eq : permSumTo (by omega : c ≤ n) σ τ = π := by
      ext i
      by_cases hi : i.val < c
      · rw [permSumTo_val_lt _ σ τ i hi]; rfl
      · push Not at hi
        rw [permSumTo_val_ge _ σ τ i hi]
        have hτv : (τ ⟨i.val - c, by omega⟩).val = (π ⟨c + (i.val - c), by omega⟩).val - c := rfl
        rw [hτv]
        have hge := isCut_iff_ge π c hcut i hi
        have hieq : (⟨c + (i.val - c), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        rw [hieq]; omega
    refine ⟨⟨c, σ, τ⟩, ?_, hsum_eq⟩
    simp only [Dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Av, I, D, Finset.mem_filter, Finset.mem_univ, true_and, IsAv]
    refine ⟨by omega, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, by omega, ?_⟩, ?_⟩
    · intro a b x d hab hbx hxd hpat
      exact hπav.1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨x.val, by omega⟩ ⟨d.val, by omega⟩
        hab hbx hxd hpat
    · intro a b x d e hab hbx hxd hde hpat
      exact hπav.2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨x.val, by omega⟩ ⟨d.val, by omega⟩
        ⟨e.val, by omega⟩ hab hbx hxd hde hpat
    · intro a b x d hab hbx hxd ⟨h1, h2, h3⟩
      have hge : ∀ u : Fin (n - c), c ≤ (π ⟨c + u.val, by omega⟩).val := fun u =>
        isCut_iff_ge π c hcut ⟨c + u.val, by omega⟩ (by dsimp only; omega)
      have ha := hge a; have hb := hge b; have hx := hge x; have hd := hge d
      change (π ⟨c + d.val, _⟩).val - c < (π ⟨c + b.val, _⟩).val - c at h1
      change (π ⟨c + b.val, _⟩).val - c < (π ⟨c + x.val, _⟩).val - c at h2
      change (π ⟨c + x.val, _⟩).val - c < (π ⟨c + a.val, _⟩).val - c at h3
      exact hπav.1 ⟨c + a.val, by omega⟩ ⟨c + b.val, by omega⟩ ⟨c + x.val, by omega⟩
        ⟨c + d.val, by omega⟩ (by change c + a.val < c + b.val; change a.val < b.val at hab; omega)
        (by change c + b.val < c + x.val; change b.val < x.val at hbx; omega)
        (by change c + x.val < c + d.val; change x.val < d.val at hxd; omega)
        ⟨by omega, by omega, by omega⟩
    · intro a b x d e hab hbx hxd hde ⟨h1, h2, h3, h4⟩
      have hge : ∀ u : Fin (n - c), c ≤ (π ⟨c + u.val, by omega⟩).val := fun u =>
        isCut_iff_ge π c hcut ⟨c + u.val, by omega⟩ (by dsimp only; omega)
      have ha := hge a; have hb := hge b; have hx := hge x; have hd := hge d; have he := hge e
      change (π ⟨c + d.val, _⟩).val - c < (π ⟨c + b.val, _⟩).val - c at h1
      change (π ⟨c + b.val, _⟩).val - c < (π ⟨c + e.val, _⟩).val - c at h2
      change (π ⟨c + e.val, _⟩).val - c < (π ⟨c + a.val, _⟩).val - c at h3
      change (π ⟨c + a.val, _⟩).val - c < (π ⟨c + x.val, _⟩).val - c at h4
      exact hπav.2 ⟨c + a.val, by omega⟩ ⟨c + b.val, by omega⟩ ⟨c + x.val, by omega⟩
        ⟨c + d.val, by omega⟩ ⟨c + e.val, by omega⟩
        (by change c + a.val < c + b.val; change a.val < b.val at hab; omega)
        (by change c + b.val < c + x.val; change b.val < x.val at hbx; omega)
        (by change c + x.val < c + d.val; change x.val < d.val at hxd; omega)
        (by change c + d.val < c + e.val; change d.val < e.val at hde; omega)
        ⟨by omega, by omega,
         by omega, by omega⟩
    · intro i j hi hij
      have hgei := isCut_iff_ge π c hcut ⟨c + i.val, by omega⟩ (by dsimp only; omega)
      have hgej := isCut_iff_ge π c hcut ⟨c + j.val, by omega⟩ (by dsimp only; omega)
      have hdec := hπdec.2 ⟨c + i.val, by omega⟩ ⟨c + j.val, by omega⟩ (by dsimp only; omega)
        (by change c + i.val < c + j.val; change i.val < j.val at hij; omega)
      change (π ⟨c + j.val, _⟩).val < (π ⟨c + i.val, _⟩).val at hdec
      change (π ⟨c + j.val, _⟩).val - c < (π ⟨c + i.val, _⟩).val - c
      omega
    · intro d hd0 hdlt hdcut
      have hcut' : IsCut π (c + d) := by
        intro i hi
        by_cases hic : i.val < c
        · exact lt_trans (hcut i hic) (by omega)
        · push Not at hic
          have hd' := hdcut ⟨i.val - c, by omega⟩ (by dsimp only; omega)
          have hτv : (τ ⟨i.val - c, by omega⟩).val = (π ⟨c + (i.val - c), by omega⟩).val - c := rfl
          rw [hτv] at hd'
          have hieq : (⟨c + (i.val - c), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          rw [hieq] at hd'
          have hge := isCut_iff_ge π c hcut i hic
          omega
      have hle := hmax (c + d) (by omega) hcut'
      omega

private lemma card_Av_decomp {n : ℕ} (hn : 1 ≤ n) :
    (Av n).card = ∑ c ∈ Finset.range n, (Av c).card * (I (n - c) 1).card := by
  have hD1 : D n 1 = Av n := by
    ext π
    simp only [D, Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    refine ⟨hn, fun i j hi hij => ?_⟩
    have := j.isLt; change i.val < j.val at hij; omega
  rw [← hD1, card_D_decomp (le_refl 1) hn]
  have : n - 1 + 1 = n := by omega
  rw [this]

/-! ### Part 4: Splitting `I n r` by the position of the maximum element -/

private lemma pos_max_le {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ I n r) : (π.symm ⟨n - 1, by omega⟩).val ≤ n - r := by
  simp only [I, D, Finset.mem_filter] at hπ
  by_contra hgt
  push Not at hgt
  set p := π.symm ⟨n - 1, by omega⟩
  have hdec := hπ.1.2.2 ⟨p.val - 1, by omega⟩ p (by dsimp only; omega) (by change p.val - 1 < p.val; omega)
  rw [show π p = ⟨n - 1, by omega⟩ from π.apply_symm_apply _] at hdec
  have := (π ⟨p.val - 1, by omega⟩).isLt
  change n - 1 < (π ⟨p.val - 1, by omega⟩).val at hdec
  omega

private lemma pos_max_lt_of_r1 {n : ℕ} (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ I n 1) : (π.symm ⟨n - 1, by omega⟩).val < n - 1 := by
  have hle := pos_max_le (le_refl 1) (by omega : 1 ≤ n) hπ
  simp only [I, D, Finset.mem_filter] at hπ
  by_contra hge
  have heq : π.symm ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hval : π ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have h1 := congrArg π heq
    rw [π.apply_symm_apply] at h1
    exact h1.symm
  apply hπ.2 (n - 1) (by omega) (by omega)
  intro i hi
  by_contra hge'
  have hieq : π i = ⟨n - 1, by omega⟩ := Fin.ext (by have := (π i).isLt; omega)
  have := π.injective (hieq.trans hval.symm)
  have : i.val = n - 1 := congrArg Fin.val this
  omega

open Classical in
private noncomputable def Hit (n r : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (I n r).filter (fun π => ∃ hn : 0 < n, (π.symm ⟨n - 1, by omega⟩).val = n - r)

open Classical in
private noncomputable def P (n r : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (I n r).filter (fun π => ∃ hn : 0 < n, (π.symm ⟨n - 1, by omega⟩).val < n - r)

open Classical in
private noncomputable def E (n r : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (P n r).filter (fun π => ¬ DecTail π (r + 1))

private lemma card_I_eq_hit_add_P {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (I n r).card = (Hit n r).card + (P n r).card := by
  classical
  have hdisj : Disjoint (Hit n r) (P n r) := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [Hit, P, Finset.mem_filter] at h1 h2
    rcases h1.2 with ⟨_, heq⟩
    rcases h2.2 with ⟨_, hlt⟩
    omega
  have hunion : Hit n r ∪ P n r = I n r := by
    ext π
    simp only [Finset.mem_union, Hit, P, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hle := pos_max_le hr1 hrn h
      rcases eq_or_lt_of_le hle with heq | hlt
      · left; exact ⟨h, by omega, heq⟩
      · right; exact ⟨h, by omega, hlt⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_Hit_r1 {n : ℕ} (hn : 2 ≤ n) : (Hit n 1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  simp only [Hit, Finset.mem_filter] at hπ
  have hlt := pos_max_lt_of_r1 hn hπ.1
  rcases hπ.2 with ⟨_, heq⟩
  omega

private lemma card_P_eq_I_succ_add_E {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    (P n r).card = (I n (r + 1)).card + (E n r).card := by
  classical
  have hsub : I n (r + 1) ⊆ P n r := by
    intro π hπ
    have hle := pos_max_le (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ n) hπ
    simp only [P, I, D, Finset.mem_filter] at hπ ⊢
    refine ⟨⟨⟨hπ.1.1, by omega, fun i j hi hij => hπ.1.2.2 i j (by omega) hij⟩, hπ.2⟩,
      by omega, by omega⟩
  have hdisj : Disjoint (I n (r + 1)) (E n r) := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [I, D, E, Finset.mem_filter] at h1 h2
    exact h2.2 h1.1.2
  have hunion : I n (r + 1) ∪ E n r = P n r := by
    ext π
    simp only [Finset.mem_union, E, Finset.mem_filter]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hsub h
      · exact h
    · intro h
      by_cases hdec : DecTail π (r + 1)
      · left
        simp only [P, I, D, Finset.mem_filter] at h ⊢
        exact ⟨⟨h.1.1.1, hdec⟩, h.1.2⟩
      · right; exact ⟨h, hdec⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Inserting the maximum value `n - 1` at position `p` into a permutation of `Fin (n - 1)`. -/
private def insertMax {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (hp : p < n)
    (π' : Equiv.Perm (Fin (n - 1))) : Equiv.Perm (Fin n) where
  toFun i :=
    if hlt : i.val < p then ⟨(π' ⟨i.val, by omega⟩).val, by have := (π' ⟨i.val, by omega⟩).isLt; omega⟩
    else if heq : i.val = p then ⟨n - 1, by omega⟩
    else ⟨(π' ⟨i.val - 1, by omega⟩).val, by have := (π' ⟨i.val - 1, by omega⟩).isLt; omega⟩
  invFun y :=
    if hy : y.val = n - 1 then ⟨p, hp⟩
    else
      let x := π'.symm ⟨y.val, by omega⟩
      if x.val < p then ⟨x.val, by omega⟩ else ⟨x.val + 1, by have := x.isLt; omega⟩
  left_inv i := by
    by_cases hlt : i.val < p
    · have hne : (π' ⟨i.val, by omega⟩).val ≠ n - 1 := by have := (π' ⟨i.val, by omega⟩).isLt; omega
      simp only [dif_pos hlt, dif_neg hne]
      have hsym : π'.symm ⟨(π' ⟨i.val, by omega⟩).val, by omega⟩ = ⟨i.val, by omega⟩ := by
        simp
      simp only [hsym, hlt, ↓reduceIte]
    · by_cases heq : i.val = p
      · simp only [dif_neg hlt, dif_pos heq, ↓reduceDIte]
        exact Fin.ext heq.symm
      · have hne : (π' ⟨i.val - 1, by omega⟩).val ≠ n - 1 := by
          have := (π' ⟨i.val - 1, by omega⟩).isLt; omega
        simp only [dif_neg hlt, dif_neg heq, dif_neg hne]
        have hsym : π'.symm ⟨(π' ⟨i.val - 1, by omega⟩).val, by omega⟩ = ⟨i.val - 1, by omega⟩ := by
          simp
        have hnotlt : ¬ (i.val - 1) < p := by omega
        simp only [hsym, hnotlt, ↓reduceIte]
        ext; dsimp only; omega
  right_inv y := by
    by_cases hy : y.val = n - 1
    · simp only [dif_pos hy, show ¬ p < p from lt_irrefl p, ↓reduceDIte]
      exact Fin.ext hy.symm
    · simp only [dif_neg hy]
      by_cases hx : (π'.symm ⟨y.val, by omega⟩).val < p
      · simp only [if_pos hx, dif_pos hx]
        ext; dsimp only
        have : (⟨(π'.symm ⟨y.val, by omega⟩).val, by omega⟩ : Fin (n - 1)) = π'.symm ⟨y.val, by omega⟩ := Fin.ext rfl
        rw [this]; exact congrArg Fin.val (π'.apply_symm_apply ⟨y.val, by omega⟩)
      · have hnotlt : ¬ (π'.symm ⟨y.val, by omega⟩).val + 1 < p := by omega
        have hne : (π'.symm ⟨y.val, by omega⟩).val + 1 ≠ p := by omega
        simp only [if_neg hx, dif_neg hnotlt, dif_neg hne]
        ext; dsimp only
        have : (⟨(π'.symm ⟨y.val, by omega⟩).val + 1 - 1, by omega⟩ : Fin (n - 1)) =
            π'.symm ⟨y.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact congrArg Fin.val (π'.apply_symm_apply ⟨y.val, by omega⟩)

private lemma card_Hit_eq_I_pred {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    (Hit n r).card = (I (n - 1) (r - 1)).card := by
  classical
  symm
  refine Finset.card_bij
    (fun (π' : Equiv.Perm (Fin (n - 1))) _ => insertMax (by omega) (n - r) (by omega) π') ?_ ?_ ?_
  · -- Maps I (n - 1) (r - 1) into Hit n r
    intro π' hπ'
    simp only [I, D, Av, Hit, Finset.mem_filter, Finset.mem_univ, true_and, IsAv] at hπ' ⊢
    rcases hπ' with ⟨⟨⟨h4231, h42513⟩, hdec'⟩, hsum'⟩
    set π := insertMax (by omega : 1 ≤ n) (n - r) (by omega : n - r < n) π'
    have hval_lt : ∀ (i : Fin n) (hi : i.val < n - r), (π i).val = (π' ⟨i.val, by omega⟩).val := by
      intro i hi; simp [π, insertMax, dif_pos hi]
    have hval_eq : ∀ (i : Fin n) (hi : i.val = n - r), (π i).val = n - 1 := by
      intro i hi; simp [π, insertMax, show ¬ i.val < n - r by omega, dif_pos hi]
    have hval_gt : ∀ (i : Fin n) (hi : n - r < i.val), (π i).val = (π' ⟨i.val - 1, by omega⟩).val := by
      intro i hi
      simp [π, insertMax, show ¬ i.val < n - r by omega, show i.val ≠ n - r by omega]
    have hdec : DecTail π r := by
      refine ⟨hrn, fun i j hi hij => ?_⟩
      change (π j).val < (π i).val
      have hjgt : n - r < j.val := by change i.val < j.val at hij; omega
      rw [hval_gt j hjgt]
      by_cases hieq : i.val = n - r
      · rw [hval_eq i hieq]; exact (π' ⟨j.val - 1, by omega⟩).isLt
      · have higt : n - r < i.val := by omega
        rw [hval_gt i higt]
        exact hdec'.2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
          (by change i.val - 1 < j.val - 1; change i.val < j.val at hij; omega)
    have h4231_π : Av4231 π := by
      intro a b c d hab hbc hcd ⟨hdb, hbc', hca⟩
      by_cases ha : a.val = n - r
      · have hlt := hdec.2 b c (by change a.val < b.val at hab; omega) hbc
        exact lt_asymm hbc' hlt
      · -- None of a, b, c, d can equal n - r (since b, c, d have value < π a ≤ n - 1)
        have hnot : ∀ u : Fin n, (π u).val < (π a).val → u.val ≠ n - r := by
          intro u hu heq
          rw [hval_eq u heq] at hu
          have := (π a).isLt; omega
        have hb : b.val ≠ n - r := hnot b (lt_trans hbc' hca)
        have hc : c.val ≠ n - r := hnot c hca
        have hd : d.val ≠ n - r := hnot d (lt_trans (lt_trans hdb hbc') hca)
        let idx : ∀ u : Fin n, u.val ≠ n - r → Fin (n - 1) := fun u hu =>
          if hlt : u.val < n - r then ⟨u.val, by omega⟩ else ⟨u.val - 1, by omega⟩
        have hidx_val : ∀ u (hu : u.val ≠ n - r), (π' (idx u hu)).val = (π u).val := by
          intro u hu
          by_cases hlt : u.val < n - r
          · simp only [idx, dif_pos hlt]; exact (hval_lt u hlt).symm
          · simp only [idx, dif_neg hlt]; exact (hval_gt u (by omega)).symm
        have hidx_lt : ∀ u v (hu : u.val ≠ n - r) (hv : v.val ≠ n - r), u < v → idx u hu < idx v hv := by
          intro u v hu hv huv
          change u.val < v.val at huv
          by_cases hu1 : u.val < n - r <;> by_cases hv1 : v.val < n - r
          · simp only [idx, dif_pos hu1, dif_pos hv1]; exact huv
          · simp only [idx, dif_pos hu1, dif_neg hv1]; change u.val < v.val - 1; omega
          · omega
          · simp only [idx, dif_neg hu1, dif_neg hv1]; change u.val - 1 < v.val - 1; omega
        apply h4231 (idx a ha) (idx b hb) (idx c hc) (idx d hd)
          (hidx_lt a b ha hb hab) (hidx_lt b c hb hc hbc) (hidx_lt c d hc hd hcd)
        refine ⟨?_, ?_, ?_⟩
        · change (π' (idx d hd)).val < (π' (idx b hb)).val; rw [hidx_val d hd, hidx_val b hb]; exact hdb
        · change (π' (idx b hb)).val < (π' (idx c hc)).val; rw [hidx_val b hb, hidx_val c hc]; exact hbc'
        · change (π' (idx c hc)).val < (π' (idx a ha)).val; rw [hidx_val c hc, hidx_val a ha]; exact hca
    have h42513_π : Av42513 π := by
      intro a b c d e hab hbc hcd hde ⟨hdb, hbe, hea, hac⟩
      by_cases hc : c.val = n - r
      · have hlt := hdec.2 d e (by change c.val < d.val at hcd; omega) hde
        exact lt_asymm (lt_trans hdb hbe) hlt
      · have hnot : ∀ u : Fin n, (π u).val < (π c).val → u.val ≠ n - r := by
          intro u hu heq
          rw [hval_eq u heq] at hu
          have := (π c).isLt; omega
        have ha : a.val ≠ n - r := hnot a hac
        have he : e.val ≠ n - r := hnot e (lt_trans hea hac)
        have hb : b.val ≠ n - r := hnot b (lt_trans hbe (lt_trans hea hac))
        have hd : d.val ≠ n - r := hnot d (lt_trans hdb (lt_trans hbe (lt_trans hea hac)))
        let idx : ∀ u : Fin n, u.val ≠ n - r → Fin (n - 1) := fun u hu =>
          if hlt : u.val < n - r then ⟨u.val, by omega⟩ else ⟨u.val - 1, by omega⟩
        have hidx_val : ∀ u (hu : u.val ≠ n - r), (π' (idx u hu)).val = (π u).val := by
          intro u hu
          by_cases hlt : u.val < n - r
          · simp only [idx, dif_pos hlt]; exact (hval_lt u hlt).symm
          · simp only [idx, dif_neg hlt]; exact (hval_gt u (by omega)).symm
        have hidx_lt : ∀ u v (hu : u.val ≠ n - r) (hv : v.val ≠ n - r), u < v → idx u hu < idx v hv := by
          intro u v hu hv huv
          change u.val < v.val at huv
          by_cases hu1 : u.val < n - r <;> by_cases hv1 : v.val < n - r
          · simp only [idx, dif_pos hu1, dif_pos hv1]; exact huv
          · simp only [idx, dif_pos hu1, dif_neg hv1]; change u.val < v.val - 1; omega
          · omega
          · simp only [idx, dif_neg hu1, dif_neg hv1]; change u.val - 1 < v.val - 1; omega
        apply h42513 (idx a ha) (idx b hb) (idx c hc) (idx d hd) (idx e he)
          (hidx_lt a b ha hb hab) (hidx_lt b c hb hc hbc)
          (hidx_lt c d hc hd hcd) (hidx_lt d e hd he hde)
        refine ⟨?_, ?_, ?_, ?_⟩
        · change (π' (idx d hd)).val < (π' (idx b hb)).val; rw [hidx_val d hd, hidx_val b hb]; exact hdb
        · change (π' (idx b hb)).val < (π' (idx e he)).val; rw [hidx_val b hb, hidx_val e he]; exact hbe
        · change (π' (idx e he)).val < (π' (idx a ha)).val; rw [hidx_val e he, hidx_val a ha]; exact hea
        · change (π' (idx a ha)).val < (π' (idx c hc)).val; rw [hidx_val a ha, hidx_val c hc]; exact hac
    have hsum : SumInd π := by
      intro c hc0 hcn hcut
      by_cases hcle : c ≤ n - r
      · apply hsum' c hc0 (by omega)
        intro i hi
        have hlt := hcut ⟨i.val, by omega⟩ hi
        rw [hval_lt ⟨i.val, by omega⟩ (by dsimp only; omega)] at hlt
        exact hlt
      · have hlt := hcut ⟨n - r, by omega⟩ (by dsimp only; omega)
        rw [hval_eq ⟨n - r, by omega⟩ rfl] at hlt
        omega
    refine ⟨⟨⟨⟨h4231_π, h42513_π⟩, hdec⟩, hsum⟩, by omega, ?_⟩
    simp [π, insertMax]
  · -- Injective
    intro π₁ _ π₂ _ heq
    ext i
    by_cases hi : i.val < n - r
    · have h := congrArg (fun f : Equiv.Perm (Fin n) => (f ⟨i.val, by omega⟩).val) heq
      simp only [insertMax, Equiv.coe_fn_mk, dif_pos hi] at h
      exact h
    · have h := congrArg (fun f : Equiv.Perm (Fin n) => (f ⟨i.val + 1, by omega⟩).val) heq
      have h1 : ¬ i.val + 1 < n - r := by omega
      have h2 : i.val + 1 ≠ n - r := by omega
      simp only [insertMax, Equiv.coe_fn_mk, dif_neg h1, dif_neg h2] at h
      have hieq : (⟨i.val + 1 - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by dsimp only; omega)
      rw [hieq] at h
      exact h
  · -- Surjective
    intro π hπ
    simp only [Hit, I, D, Av, Finset.mem_filter, Finset.mem_univ, true_and, IsAv] at hπ
    rcases hπ with ⟨⟨⟨⟨h4231, h42513⟩, hdec⟩, hsum⟩, _, hpos⟩
    have hmax_at : π ⟨n - r, by omega⟩ = ⟨n - 1, by omega⟩ := by
      have : (⟨n - r, by omega⟩ : Fin n) = π.symm ⟨n - 1, by omega⟩ := Fin.ext hpos.symm
      rw [this, π.apply_symm_apply]
    have hlt_other : ∀ i : Fin n, i.val ≠ n - r → (π i).val < n - 1 := by
      intro i hi
      have hne : π i ≠ ⟨n - 1, by omega⟩ := by
        intro heq
        have := π.injective (heq.trans hmax_at.symm)
        exact hi (congrArg Fin.val this)
      have := (π i).isLt
      have : (π i).val ≠ n - 1 := fun h => hne (Fin.ext h)
      omega
    let π' : Equiv.Perm (Fin (n - 1)) := {
      toFun := fun i =>
        if hi : i.val < n - r then ⟨(π ⟨i.val, by omega⟩).val, hlt_other ⟨i.val, by omega⟩ (by dsimp only; omega)⟩
        else ⟨(π ⟨i.val + 1, by omega⟩).val, hlt_other ⟨i.val + 1, by omega⟩ (by dsimp only; omega)⟩
      invFun := fun y =>
        let x := π.symm ⟨y.val, by omega⟩
        if hx : x.val < n - r then ⟨x.val, by omega⟩ else ⟨x.val - 1, by
          have hne : x.val ≠ n - r := by
            intro h
            have : x = ⟨n - r, by omega⟩ := Fin.ext h
            have h1 := congrArg π this
            rw [π.apply_symm_apply, hmax_at] at h1
            have h1v : y.val = n - 1 := congrArg Fin.val h1
            have := y.isLt; omega
          have := x.isLt; omega⟩
      left_inv := fun i => by
        by_cases hi : i.val < n - r
        · simp only [dif_pos hi]
          have hsym : π.symm ⟨(π ⟨i.val, by omega⟩).val, by omega⟩ = ⟨i.val, by omega⟩ := by
            simp
          simp only [hsym, dif_pos hi]
        · simp only [dif_neg hi]
          have hsym : π.symm ⟨(π ⟨i.val + 1, by omega⟩).val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
            simp
          have hnot : ¬ i.val + 1 < n - r := by omega
          simp only [hsym, dif_neg hnot]
          ext; dsimp only; omega
      right_inv := fun y => by
        dsimp only
        have hxne : (π.symm ⟨y.val, by omega⟩).val ≠ n - r := by
          intro h
          have : π.symm ⟨y.val, by omega⟩ = ⟨n - r, by omega⟩ := Fin.ext h
          have h1 := congrArg π this
          rw [π.apply_symm_apply, hmax_at] at h1
          have h1v : y.val = n - 1 := congrArg Fin.val h1
          have := y.isLt; omega
        by_cases hx : (π.symm ⟨y.val, by omega⟩).val < n - r
        · simp only [dif_pos hx]
          ext; dsimp only
          have : (⟨(π.symm ⟨y.val, by omega⟩).val, by omega⟩ : Fin n) = π.symm ⟨y.val, by omega⟩ := Fin.ext rfl
          rw [this]; exact congrArg Fin.val (π.apply_symm_apply ⟨y.val, by omega⟩)
        · have hnot : ¬ (π.symm ⟨y.val, by omega⟩).val - 1 < n - r := by omega
          simp only [dif_neg hx, dif_neg hnot]
          ext; dsimp only
          have : (⟨(π.symm ⟨y.val, by omega⟩).val - 1 + 1, by omega⟩ : Fin n) = π.symm ⟨y.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [this]; exact congrArg Fin.val (π.apply_symm_apply ⟨y.val, by omega⟩)
    }
    have hπ'_lt : ∀ (j : Fin (n - 1)) (hj : j.val < n - r), (π' j).val = (π ⟨j.val, by omega⟩).val :=
      fun j hj => by simp only [π', Equiv.coe_fn_mk, dif_pos hj]
    have hπ'_ge : ∀ (j : Fin (n - 1)) (hj : ¬ j.val < n - r), (π' j).val = (π ⟨j.val + 1, by omega⟩).val :=
      fun j hj => by simp only [π', Equiv.coe_fn_mk, dif_neg hj]
    have hins : insertMax (by omega) (n - r) (by omega) π' = π := by
      ext i
      by_cases hlt : i.val < n - r
      · change (insertMax (by omega) (n - r) (by omega) π' i).val = (π i).val
        simp only [insertMax, Equiv.coe_fn_mk, dif_pos hlt]
        rw [hπ'_lt ⟨i.val, by omega⟩ hlt]
      · by_cases heq : i.val = n - r
        · change (insertMax (by omega) (n - r) (by omega) π' i).val = (π i).val
          simp only [insertMax, Equiv.coe_fn_mk, dif_neg hlt, dif_pos heq]
          have : i = ⟨n - r, by omega⟩ := Fin.ext heq
          rw [this, hmax_at]
        · have hnot : ¬ i.val - 1 < n - r := by omega
          change (insertMax (by omega) (n - r) (by omega) π' i).val = (π i).val
          simp only [insertMax, Equiv.coe_fn_mk, dif_neg hlt, dif_neg heq]
          rw [hπ'_ge ⟨i.val - 1, by omega⟩ hnot]
          have : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          rw [this]
    refine ⟨π', ?_, hins⟩
    simp only [I, D, Av, Finset.mem_filter, Finset.mem_univ, true_and, IsAv]
    let emb : Fin (n - 1) → Fin n := fun i =>
      if i.val < n - r then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    have hemb_mono : StrictMono emb := by
      intro i j hij
      change i.val < j.val at hij
      by_cases hi : i.val < n - r <;> by_cases hj : j.val < n - r
      · simp only [emb, if_pos hi, if_pos hj]; exact hij
      · simp only [emb, if_pos hi, if_neg hj]; change i.val < j.val + 1; omega
      · omega
      · simp only [emb, if_neg hi, if_neg hj]; change i.val + 1 < j.val + 1; omega
    have hemb_val : ∀ i : Fin (n - 1), (π' i).val = (π (emb i)).val := by
      intro i
      by_cases hi : i.val < n - r
      · simp [π', emb, hi]
      · simp [π', emb, hi]
    have hdec' : DecTail π' (r - 1) := by
      refine ⟨by omega, fun i j hi hij => ?_⟩
      change (π' j).val < (π' i).val
      rw [hemb_val i, hemb_val j]
      have hni : ¬ i.val < n - r := by omega
      have hnj : ¬ j.val < n - r := by change i.val < j.val at hij; omega
      simp only [emb, if_neg hni, if_neg hnj]
      exact hdec.2 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
        (by change i.val + 1 < j.val + 1; change i.val < j.val at hij; omega)
    refine ⟨⟨⟨?_, ?_⟩, hdec'⟩, ?_⟩
    · intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
      apply h4231 (emb a) (emb b) (emb c) (emb d)
        (hemb_mono hab) (hemb_mono hbc) (hemb_mono hcd)
      refine ⟨?_, ?_, ?_⟩
      · change (π (emb d)).val < (π (emb b)).val; rw [← hemb_val, ← hemb_val]; exact h1
      · change (π (emb b)).val < (π (emb c)).val; rw [← hemb_val, ← hemb_val]; exact h2
      · change (π (emb c)).val < (π (emb a)).val; rw [← hemb_val, ← hemb_val]; exact h3
    · intro a b c d e hab hbc hcd hde ⟨h1, h2, h3, h4⟩
      apply h42513 (emb a) (emb b) (emb c) (emb d) (emb e)
        (hemb_mono hab) (hemb_mono hbc) (hemb_mono hcd) (hemb_mono hde)
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (π (emb d)).val < (π (emb b)).val; rw [← hemb_val, ← hemb_val]; exact h1
      · change (π (emb b)).val < (π (emb e)).val; rw [← hemb_val, ← hemb_val]; exact h2
      · change (π (emb e)).val < (π (emb a)).val; rw [← hemb_val, ← hemb_val]; exact h3
      · change (π (emb a)).val < (π (emb c)).val; rw [← hemb_val, ← hemb_val]; exact h4
    · intro c hc0 hcn hcut
      by_cases hcle : c ≤ n - r
      · apply hsum c hc0 (by omega)
        intro i hi
        have hlt := hcut ⟨i.val, by omega⟩ hi
        rw [hemb_val ⟨i.val, by omega⟩] at hlt
        simp only [emb, if_pos (by omega : i.val < n - r)] at hlt
        exact hlt
      · let p1 : Fin (n - 1) := ⟨c - 1, by omega⟩
        let p2 : Fin (n - 1) := ⟨c, hcn⟩
        have h1 : (π' p1).val < c := hcut p1 (by dsimp only [p1]; omega)
        have h2 : c ≤ (π' p2).val := isCut_iff_ge π' c hcut p2 (le_refl c)
        have hdec_c := hdec'.2 p1 p2 (by dsimp only [p1]; omega) (by change c - 1 < c; omega)
        have hdec_c' : (π' p2).val < (π' p1).val := hdec_c
        omega

/-! ### Part 5: Core Bijection `E n r ≅ P (n + 1) (r + 2)` -/

/-- Structural relation linking `π : Equiv.Perm (Fin n)` and `σ : Equiv.Perm (Fin (n + 1))`. -/
private structure Related (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r + 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin (n + 1))) where
  p₀ : ℕ
  hp₀ : p₀ < n - r - 1
  v : Fin n
  P_X : Finset (Fin n)
  a : ℕ
  ha_eq : P_X.card = a
  ha_pos : 1 ≤ a
  hPX_spec : ∀ p : Fin n, p ∈ P_X ↔ p₀ ≤ p.val ∧ p.val < n - r - 1 ∧ v < π p
  hPX_spec_σ : ∀ p : Fin n, p ∈ P_X ↔ p₀ ≤ p.val ∧ p.val < n - r - 1 ∧ v.val < (σ p.castSucc).val
  posX : Fin a ↪o Fin n
  hposX_eq : posX = P_X.orderEmbOfFin ha_eq
  hp₀_mem : ⟨p₀, by omega⟩ ∈ P_X
  S_set : Finset (Fin n)
  hS_card : S_set.card = a + r
  s : Fin (a + r) → Fin n
  hs_anti : StrictAnti s
  hs_mem : ∀ i : Fin (a + r), s i ∈ S_set
  hs_gt_v : ∀ i : Fin (a + r), v < s i
  hs_zero : s ⟨0, by omega⟩ = ⟨n - 1, by omega⟩
  j : ℕ
  hj : j < a
  hπ_X_hi : ∀ k : Fin a, k.val < a - j → π (posX k) = s ⟨k.val, by omega⟩
  hπ_X_lo : ∀ k : Fin a, a - j ≤ k.val → π (posX k) = s ⟨k.val + r, by omega⟩
  hπ_q : π ⟨n - r - 1, by omega⟩ = v
  hπ_T : ∀ (p : Fin n) (_hp : n - r - 1 < p.val),
    π p = s ⟨a - j + (p.val - (n - r)), by omega⟩
  hσ_X_lo : ∀ k : Fin a, k.val < j → σ (posX k).castSucc = (s ⟨k.val, by omega⟩).castSucc
  hσ_X_mid : σ (posX ⟨j, hj⟩).castSucc = Fin.last n
  hσ_X_hi : ∀ k : Fin a, j < k.val → σ (posX k).castSucc = (s ⟨k.val - 1, by omega⟩).castSucc
  hσ_tail : ∀ (p : Fin n) (hp : n - r - 1 ≤ p.val),
    σ p.castSucc = (s ⟨a - 1 + (p.val - (n - r - 1)), by omega⟩).castSucc
  hσ_last : σ (Fin.last n) = v.castSucc
  hagree : ∀ p : Fin n, p.val < n - r - 1 → p ∉ P_X → σ p.castSucc = (π p).castSucc

private lemma Related.p₀_lt_n {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ) :
    R.p₀ < n := by
  have := R.hp₀; omega

private lemma Related.posX_zero {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ) :
    R.posX ⟨0, R.ha_pos⟩ = ⟨R.p₀, R.p₀_lt_n⟩ := by
  have hp0 := R.hp₀
  have hmem : R.posX ⟨0, R.ha_pos⟩ ∈ R.P_X := by
    rw [R.hposX_eq]; exact Finset.orderEmbOfFin_mem R.P_X R.ha_eq _
  have hge : R.p₀ ≤ (R.posX ⟨0, R.ha_pos⟩).val := (R.hPX_spec _).mp hmem |>.1
  have hrange : (⟨R.p₀, by omega⟩ : Fin n) ∈ Set.range R.posX := by
    rw [R.hposX_eq, Finset.range_orderEmbOfFin]; exact R.hp₀_mem
  rcases hrange with ⟨k, hk⟩
  have hle : R.posX ⟨0, R.ha_pos⟩ ≤ R.posX k := R.posX.monotone (Nat.zero_le _)
  rw [hk] at hle
  exact Fin.ext (le_antisymm hle hge)

private lemma Related.π_p₀ {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ) :
    π ⟨R.p₀, R.p₀_lt_n⟩ = ⟨n - 1, by omega⟩ := by
  rw [← R.posX_zero, R.hπ_X_hi ⟨0, R.ha_pos⟩ (by dsimp only; have := R.hj; omega)]
  exact R.hs_zero

private lemma Related.posX_mem {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    (k : Fin R.a) : R.posX k ∈ R.P_X := by
  rw [R.hposX_eq]; exact Finset.orderEmbOfFin_mem R.P_X R.ha_eq k

private lemma Related.mem_PX_iff_exists {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    (p : Fin n) : p ∈ R.P_X ↔ ∃ k : Fin R.a, R.posX k = p := by
  have := Finset.range_orderEmbOfFin R.P_X R.ha_eq
  rw [← R.hposX_eq] at this
  constructor
  · intro hp
    have : p ∈ Set.range R.posX := by rw [this]; exact hp
    exact this
  · rintro ⟨k, rfl⟩
    exact R.posX_mem k

private lemma Related.π_le_σ_on_PX {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    (k : Fin R.a) : (π (R.posX k)).val ≤ (σ (R.posX k).castSucc).val := by
  have hanti : ∀ i₁ i₂ : Fin (R.a + r), i₁.val ≤ i₂.val → (R.s i₂).val ≤ (R.s i₁).val := by
    intro i₁ i₂ hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : i₁ = i₂ := Fin.ext heq; rw [this]
    · exact le_of_lt (R.hs_anti hlt)
  by_cases hkj : k.val < R.j
  · rw [R.hσ_X_lo k hkj]; simp only [Fin.val_castSucc]
    by_cases hka : k.val < R.a - R.j
    · rw [R.hπ_X_hi k hka]
    · rw [R.hπ_X_lo k (by omega)]; exact hanti _ _ (by dsimp only; omega)
  · by_cases hkeq : k.val = R.j
    · have hkeq' : k = ⟨R.j, R.hj⟩ := Fin.ext hkeq
      rw [hkeq', R.hσ_X_mid]; simp only [Fin.val_last]; omega
    · rw [R.hσ_X_hi k (by omega)]; simp only [Fin.val_castSucc]
      by_cases hka : k.val < R.a - R.j
      · rw [R.hπ_X_hi k hka]; exact hanti _ _ (by dsimp only; omega)
      · rw [R.hπ_X_lo k (by omega)]; exact hanti _ _ (by dsimp only; omega)

private lemma Related.π_val_lt_σ_p₀ {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ) :
    n - 1 ≤ (σ (⟨R.p₀, R.p₀_lt_n⟩ : Fin n).castSucc).val := by
  rw [← R.posX_zero]
  by_cases hj0 : R.j = 0
  · have : (⟨0, R.ha_pos⟩ : Fin R.a) = ⟨R.j, R.hj⟩ := Fin.ext hj0.symm
    rw [this, R.hσ_X_mid]; simp only [Fin.val_last]; omega
  · rw [R.hσ_X_lo ⟨0, R.ha_pos⟩ (by dsimp only; omega)]
    simp only [Fin.val_castSucc, R.hs_zero]
    exact le_refl _

private lemma Related.π_mem_S_iff {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    (i : Fin (R.a + r)) :
    ∃ p : Fin n, (p ∈ R.P_X ∨ n - r - 1 < p.val) ∧ π p = R.s i := by
  by_cases h1 : i.val < R.a - R.j
  · refine ⟨R.posX ⟨i.val, by omega⟩, Or.inl (R.posX_mem _), ?_⟩
    rw [R.hπ_X_hi _ h1]
  · by_cases h2 : i.val < R.a - R.j + r
    · let p : Fin n := ⟨n - r + (i.val - (R.a - R.j)), by omega⟩
      refine ⟨p, Or.inr (by dsimp only [p]; omega), ?_⟩
      rw [R.hπ_T p (by dsimp only [p]; omega)]
      congr 1; ext; dsimp only [p]; omega
    · refine ⟨R.posX ⟨i.val - r, by omega⟩, Or.inl (R.posX_mem _), ?_⟩
      rw [R.hπ_X_lo _ (by dsimp only; omega)]
      congr 1; ext; dsimp only; omega

private lemma Related.σ_mem_S_iff {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    (i : Fin (R.a + r)) :
    ∃ p : Fin n, (p ∈ R.P_X ∨ n - r - 1 ≤ p.val) ∧ σ p.castSucc = (R.s i).castSucc := by
  have hjlt := R.hj
  by_cases h1 : i.val < R.j
  · refine ⟨R.posX ⟨i.val, by omega⟩, Or.inl (R.posX_mem _), ?_⟩
    rw [R.hσ_X_lo _ h1]
  · by_cases h2 : i.val < R.a - 1
    · refine ⟨R.posX ⟨i.val + 1, by omega⟩, Or.inl (R.posX_mem _), ?_⟩
      rw [R.hσ_X_hi _ (by dsimp only; omega)]
      congr 2
    · let p : Fin n := ⟨n - r - 1 + (i.val - (R.a - 1)), by omega⟩
      refine ⟨p, Or.inr (by dsimp only [p]; omega), ?_⟩
      rw [R.hσ_tail p (by dsimp only [p]; omega)]
      congr 1; congr 1; ext; dsimp only [p]; omega

private lemma Related.σ_gt_v_iff {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    (p : Fin n) (hp : R.p₀ ≤ p.val) (hgt : R.v.val < (σ p.castSucc).val) :
    p ∈ R.P_X ∨ n - r - 1 ≤ p.val := by
  by_cases hlt : p.val < n - r - 1
  · left; exact (R.hPX_spec_σ p).mpr ⟨hp, hlt, hgt⟩
  · right; omega

private lemma Related.σ_eq_s_or_last {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    (p : Fin n) (hp : p ∈ R.P_X ∨ n - r - 1 ≤ p.val) :
    σ p.castSucc = Fin.last n ∨ ∃ i : Fin (R.a + r), σ p.castSucc = (R.s i).castSucc := by
  have hapos := R.ha_pos
  rcases hp with hpx | hge
  · rcases (R.mem_PX_iff_exists p).mp hpx with ⟨k, rfl⟩
    by_cases h1 : k.val < R.j
    · right; exact ⟨⟨k.val, by omega⟩, R.hσ_X_lo k h1⟩
    · by_cases h2 : k.val = R.j
      · left; have : k = ⟨R.j, R.hj⟩ := Fin.ext h2; rw [this, R.hσ_X_mid]
      · right; exact ⟨⟨k.val - 1, by omega⟩, R.hσ_X_hi k (by omega)⟩
  · right; exact ⟨⟨R.a - 1 + (p.val - (n - r - 1)), by omega⟩, R.hσ_tail p hge⟩

private lemma Related.σ_anti_on_active {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    {p₁ p₂ : Fin n} (hp₁ : p₁ ∈ R.P_X ∨ n - r - 1 ≤ p₁.val)
    (hp₂ : p₂ ∈ R.P_X ∨ n - r - 1 ≤ p₂.val)
    (h12 : p₁ < p₂) (hnotlast : σ p₂.castSucc ≠ Fin.last n) :
    σ p₂.castSucc < σ p₁.castSucc := by
  have hanti : ∀ i₁ i₂ : Fin (R.a + r), i₁.val < i₂.val →
      (R.s i₂).castSucc < (R.s i₁).castSucc := fun i₁ i₂ h => R.hs_anti h
  by_cases h1last : σ p₁.castSucc = Fin.last n
  · rw [h1last]
    exact lt_of_le_of_ne (Fin.le_last _) hnotlast
  rcases hp₁ with hpx₁ | hge₁
  · rcases (R.mem_PX_iff_exists p₁).mp hpx₁ with ⟨k₁, rfl⟩
    have hk1ne : k₁.val ≠ R.j := by
      intro heq; apply h1last
      have : k₁ = ⟨R.j, R.hj⟩ := Fin.ext heq
      rw [this, R.hσ_X_mid]
    rcases hp₂ with hpx₂ | hge₂
    · rcases (R.mem_PX_iff_exists p₂).mp hpx₂ with ⟨k₂, rfl⟩
      have hk12 : k₁.val < k₂.val := R.posX.lt_iff_lt.mp h12
      have hk2ne : k₂.val ≠ R.j := by
        intro heq; apply hnotlast
        have : k₂ = ⟨R.j, R.hj⟩ := Fin.ext heq
        rw [this, R.hσ_X_mid]
      by_cases h1lt : k₁.val < R.j <;> by_cases h2lt : k₂.val < R.j
      · rw [R.hσ_X_lo k₁ h1lt, R.hσ_X_lo k₂ h2lt]; exact hanti _ _ hk12
      · rw [R.hσ_X_lo k₁ h1lt, R.hσ_X_hi k₂ (by omega)]; exact hanti _ _ (by dsimp only; omega)
      · omega
      · rw [R.hσ_X_hi k₁ (by omega), R.hσ_X_hi k₂ (by omega)]; exact hanti _ _ (by dsimp only; omega)
    · rw [R.hσ_tail p₂ hge₂]
      by_cases h1lt : k₁.val < R.j
      · rw [R.hσ_X_lo k₁ h1lt]; exact hanti _ _ (by dsimp only; have := R.hj; omega)
      · rw [R.hσ_X_hi k₁ (by omega)]; exact hanti _ _ (by dsimp only; have := k₁.isLt; omega)
  · rcases hp₂ with hpx₂ | hge₂
    · have := (R.hPX_spec p₂).mp hpx₂; change p₁.val < p₂.val at h12; omega
    · rw [R.hσ_tail p₁ hge₁, R.hσ_tail p₂ hge₂]
      exact hanti _ _ (by dsimp only; change p₁.val < p₂.val at h12; omega)

private lemma Related.π_anti_on_PX {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    {p₁ p₂ : Fin n} (hp₁ : p₁ ∈ R.P_X) (hp₂ : p₂ ∈ R.P_X) (h12 : p₁ < p₂) :
    π p₂ < π p₁ := by
  rcases (R.mem_PX_iff_exists p₁).mp hp₁ with ⟨k₁, rfl⟩
  rcases (R.mem_PX_iff_exists p₂).mp hp₂ with ⟨k₂, rfl⟩
  have hk12 : k₁.val < k₂.val := R.posX.lt_iff_lt.mp h12
  by_cases h1 : k₁.val < R.a - R.j <;> by_cases h2 : k₂.val < R.a - R.j
  · rw [R.hπ_X_hi k₁ h1, R.hπ_X_hi k₂ h2]; exact R.hs_anti hk12
  · rw [R.hπ_X_hi k₁ h1, R.hπ_X_lo k₂ (by omega)]; exact R.hs_anti (by change k₁.val < k₂.val + r; omega)
  · omega
  · rw [R.hπ_X_lo k₁ (by omega), R.hπ_X_lo k₂ (by omega)]
    exact R.hs_anti (by change k₁.val + r < k₂.val + r; omega)

private lemma Related.π_anti_on_T {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    {p₁ p₂ : Fin n} (hp₁ : n - r - 1 < p₁.val) (h12 : p₁ < p₂) :
    π p₂ < π p₁ := by
  have hp₂ : n - r - 1 < p₂.val := lt_trans hp₁ h12
  rw [R.hπ_T p₁ hp₁, R.hπ_T p₂ hp₂]
  exact R.hs_anti (by change R.a - R.j + (p₁.val - (n - r)) < R.a - R.j + (p₂.val - (n - r)); change p₁.val < p₂.val at h12; omega)

private lemma Related.π_X_T_no_interleave {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} (R : Related n r hr1 hrn π σ)
    {p : Fin n} (hp : p ∈ R.P_X) {t₁ t₂ : Fin n}
    (ht₁ : n - r - 1 < t₁.val) (ht₂ : n - r - 1 < t₂.val)
    (hlt : π p < π t₁) : π p < π t₂ := by
  rcases (R.mem_PX_iff_exists p).mp hp with ⟨k, rfl⟩
  rw [R.hπ_T t₁ ht₁] at hlt
  rw [R.hπ_T t₂ ht₂]
  by_cases hka : k.val < R.a - R.j
  · rw [R.hπ_X_hi k hka] at hlt
    have := R.hs_anti.lt_iff_gt.mp hlt
    change R.a - R.j + (t₁.val - (n - r)) < k.val at this
    omega
  · rw [R.hπ_X_lo k (by omega)]
    exact R.hs_anti (by change R.a - R.j + (t₂.val - (n - r)) < k.val + r; omega)

/-! #### Direction 1: `Related n r π σ → π ∈ E n r → σ ∈ P (n + 1) (r + 2)` -/

private lemma Related.mem_P {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))}
    (R : Related n r hr1 hrn π σ) (hπ : π ∈ E n r) :
    σ ∈ P (n + 1) (r + 2) := by
  simp only [E, P, I, D, Av, Finset.mem_filter, Finset.mem_univ, true_and, IsAv] at hπ ⊢
  rcases hπ with ⟨⟨⟨⟨⟨h4231, h42513⟩, _⟩, hsum⟩, _, _⟩, _⟩
  set q := n - r - 1 with hq_def
  have hσ_gt_v_tail : ∀ p : Fin n, q ≤ p.val → R.v.val < (σ p.castSucc).val := by
    intro p hp
    rw [R.hσ_tail p hp]; simp only [Fin.val_castSucc]; exact R.hs_gt_v _
  have hB_eq : ∀ p : Fin n, p.val < q → p ∉ R.P_X → σ p.castSucc = (π p).castSucc := R.hagree
  -- Helper: any i : Fin (n+1) with i < Fin.last n is castSucc
  have hcast : ∀ (i : Fin (n + 1)) (hi : i.val < n), (⟨i.val, hi⟩ : Fin n).castSucc = i :=
    fun _ _ => Fin.ext rfl
  have hp0ltq := R.hp₀
  -- 1. Position of Fin.last n in σ is posX j < q
  have hpos_last : σ.symm (Fin.last n) = (R.posX ⟨R.j, R.hj⟩).castSucc := by
    apply σ.injective; rw [σ.apply_symm_apply, R.hσ_X_mid]
  have hpos_last_lt : (σ.symm ⟨n + 1 - 1, by omega⟩).val < n + 1 - (r + 2) := by
    have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [this, hpos_last]; simp only [Fin.val_castSucc]
    have := (R.hPX_spec (R.posX ⟨R.j, R.hj⟩)).mp (R.posX_mem _)
    omega
  -- 2. DecTail σ (r + 2)
  have hdec : DecTail σ (r + 2) := by
    refine ⟨by omega, fun i j hi hij => ?_⟩
    have hiq : q ≤ i.val := by omega
    have hilt : i.val < n := by have := j.isLt; change i.val < j.val at hij; omega
    by_cases hjn : j.val = n
    · have hjlast : j = Fin.last n := Fin.ext hjn
      rw [hjlast, R.hσ_last, ← hcast i hilt]
      exact hσ_gt_v_tail ⟨i.val, hilt⟩ hiq
    · have hjlt : j.val < n := by have := j.isLt; omega
      rw [← hcast i hilt, ← hcast j hjlt, R.hσ_tail ⟨i.val, hilt⟩ hiq,
          R.hσ_tail ⟨j.val, hjlt⟩ (by dsimp only; change i.val < j.val at hij; omega)]
      exact R.hs_anti (by change R.a - 1 + (i.val - q) < R.a - 1 + (j.val - q); change i.val < j.val at hij; omega)
  -- 3. SumInd σ
  have hsum_σ : SumInd σ := by
    intro c hc0 hcn hcut
    by_cases hcp0 : c ≤ R.p₀
    · apply hsum c hc0 (by omega)
      intro i hi
      have hnotPX : i ∉ R.P_X := fun h => by have := (R.hPX_spec i).mp h; omega
      have hlt := hcut i.castSucc hi
      rw [R.hagree i (by omega) hnotPX] at hlt
      exact hlt
    · have hlt := hcut (⟨R.p₀, R.p₀_lt_n⟩ : Fin n).castSucc (by simp only [Fin.val_castSucc]; omega)
      have hge := R.π_val_lt_σ_p₀
      have hc_eq : c = n := by omega
      have hjlt : (R.posX ⟨R.j, R.hj⟩).val < c := by
        have := (R.hPX_spec (R.posX ⟨R.j, R.hj⟩)).mp (R.posX_mem _)
        omega
      have hlt2 := hcut (R.posX ⟨R.j, R.hj⟩).castSucc hjlt
      rw [R.hσ_X_mid] at hlt2
      simp only [Fin.val_last] at hlt2
      omega
  -- 4. Av4231 σ
  have h4231_σ : Av4231 σ := by
    intro i₁ i₂ i₃ i₄ h12 h23 h34 ⟨h42, h23v, h31⟩
    have hi3lt : i₃.val < n := by have := i₄.isLt; change i₃.val < i₄.val at h34; omega
    have hi2lt : i₂.val < n := lt_trans h23 hi3lt
    have hi1lt : i₁.val < n := lt_trans h12 hi2lt
    let p₁ : Fin n := ⟨i₁.val, hi1lt⟩
    let p₂ : Fin n := ⟨i₂.val, hi2lt⟩
    let p₃ : Fin n := ⟨i₃.val, hi3lt⟩
    have hp1 : p₁.castSucc = i₁ := Fin.ext rfl
    have hp2 : p₂.castSucc = i₂ := Fin.ext rfl
    have hp3 : p₃.castSucc = i₃ := Fin.ext rfl
    rw [← hp2] at h42 h23v
    rw [← hp3] at h23v h31
    rw [← hp1] at h31
    have h12p : p₁ < p₂ := h12
    have h23p : p₂ < p₃ := h23
    -- Case 1: i₃ < p₀ (i₁, i₂, i₃ all in L)
    by_cases h3p0 : p₃.val < R.p₀
    · have hnot1 : p₁ ∉ R.P_X := fun h => by have := (R.hPX_spec p₁).mp h; change p₁.val < p₂.val at h12p; change p₂.val < p₃.val at h23p; omega
      have hnot2 : p₂ ∉ R.P_X := fun h => by have := (R.hPX_spec p₂).mp h; change p₂.val < p₃.val at h23p; omega
      have hnot3 : p₃ ∉ R.P_X := fun h => by have := (R.hPX_spec p₃).mp h; omega
      have heq1 := R.hagree p₁ (by change p₁.val < p₂.val at h12p; change p₂.val < p₃.val at h23p; have := R.hp₀; omega) hnot1
      have heq2 := R.hagree p₂ (by change p₂.val < p₃.val at h23p; have := R.hp₀; omega) hnot2
      have heq3 := R.hagree p₃ (by have := R.hp₀; omega) hnot3
      simp only [heq1, heq2, heq3] at h42 h23v h31
      by_cases h4v : (σ i₄).val < R.v.val
      · have hi4lt : i₄.val < n := by
          by_contra hge; have : i₄ = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i₄.isLt; omega)
          rw [this, R.hσ_last] at h4v; simp at h4v
        let p₄ : Fin n := ⟨i₄.val, hi4lt⟩
        have h4q : p₄.val < q := by
          by_contra hge; push Not at hge
          have := hσ_gt_v_tail p₄ hge; rw [hcast i₄ hi4lt] at this; exact not_lt.mpr (le_of_lt this) h4v
        have hnot4 : p₄ ∉ R.P_X := fun h => by
          have := (R.hPX_spec_σ p₄).mp h; exact not_lt.mpr (le_of_lt this.2.2) h4v
        have heq4 : σ i₄ = (π p₄).castSucc := by
          rw [← hcast i₄ hi4lt]; exact R.hagree p₄ h4q hnot4
        rw [heq4] at h42
        exact h4231 p₁ p₂ p₃ p₄ h12p h23p h34 ⟨h42, h23v, h31⟩
      · -- σ i₄ ≥ v, so v = π q ≤ σ i₄ < π p₂ < π p₃ < π p₁!
        have hv2 : R.v < π p₂ := by
          change R.v.val < (π p₂).val
          have : (σ i₄).val < (π p₂).val := h42
          omega
        exact h4231 p₁ p₂ p₃ ⟨q, by omega⟩ h12p h23p (by change p₃.val < q; have := R.hp₀; omega)
          ⟨by rw [R.hπ_q]; exact hv2, h23v, h31⟩
    push Not at h3p0
    -- Case 2: p₃ ∉ active (so p₃ < q and p₃ ∉ P_X, hence σ p₃ = π p₃ < v)
    by_cases h3act : p₃ ∈ R.P_X ∨ q ≤ p₃.val
    · -- Case 4: p₃ is active! Since σ p₃ < σ p₁ ≤ n, σ p₃ ≠ Fin.last n!
      have h3ne : σ p₃.castSucc ≠ Fin.last n := by
        intro heq; rw [heq] at h31; exact not_lt.mpr (Fin.le_last _) h31
      -- Hence p₂ CANNOT be active (since active \ {last} is strictly decreasing)!
      have h2nact : ¬ (p₂ ∈ R.P_X ∨ q ≤ p₂.val) := fun h2act =>
        lt_asymm h23v (R.σ_anti_on_active h2act h3act h23p h3ne)
      have h2q : p₂.val < q := by omega
      have h2notPX : p₂ ∉ R.P_X := fun h => h2nact (Or.inl h)
      have heq2 : σ p₂.castSucc = (π p₂).castSucc := R.hagree p₂ h2q h2notPX
      -- Subcase 4a: p₀ ≤ p₂ (so p₂ ∈ B, π p₂ < v)
      by_cases h2p0 : R.p₀ ≤ p₂.val
      · have h2ltv : (π p₂).val < R.v.val := by
          by_contra hge
          have hne : π p₂ ≠ R.v := by
            intro heq; have := π.injective (heq.trans R.hπ_q.symm)
            have : p₂.val = q := congrArg Fin.val this; omega
          have hgt : R.v < π p₂ := lt_of_le_of_ne (not_lt.mp hge) hne.symm
          exact h2notPX ((R.hPX_spec p₂).mpr ⟨h2p0, h2q, hgt⟩)
        -- Then σ i₄ < σ p₂ = π p₂ < v, so i₄ ∈ B (i₄ < q, i₄ ∉ P_X)!
        have h4ltv : (σ i₄).val < R.v.val := by rw [heq2] at h42; exact lt_trans h42 h2ltv
        have hi4lt : i₄.val < n := by
          by_contra hge; have : i₄ = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i₄.isLt; omega)
          rw [this, R.hσ_last] at h4ltv; simp at h4ltv
        let p₄ : Fin n := ⟨i₄.val, hi4lt⟩
        have h4q : p₄.val < q := by
          by_contra hge; push Not at hge
          exact not_lt.mpr (le_of_lt (hσ_gt_v_tail p₄ hge)) (by rwa [hcast i₄ hi4lt])
        have h4notPX : p₄ ∉ R.P_X := fun h =>
          not_lt.mpr (le_of_lt ((R.hPX_spec_σ p₄).mp h).2.2) (by rwa [hcast i₄ hi4lt])
        have heq4 : σ i₄ = (π p₄).castSucc := by rw [← hcast i₄ hi4lt]; exact R.hagree p₄ h4q h4notPX
        have h3q : p₃.val < q := lt_trans h34 h4q
        have h3PX : p₃ ∈ R.P_X := h3act.resolve_right (by omega)
        have h3gtv : R.v < π p₃ := ((R.hPX_spec p₃).mp h3PX).2.2
        have hp0lt2 : (⟨R.p₀, by omega⟩ : Fin n) < p₂ := by
          change R.p₀ < p₂.val
          by_contra hle; have heq : p₂ = ⟨R.p₀, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact h2notPX (heq ▸ R.hp₀_mem)
        have h3ltmax : π p₃ < π ⟨R.p₀, by omega⟩ := by
          rw [R.π_p₀]
          have hne : π p₃ ≠ ⟨n - 1, by omega⟩ := by
            intro heq; have := π.injective (heq.trans R.π_p₀.symm)
            have : p₃.val = R.p₀ := congrArg Fin.val this
            change R.p₀ < p₂.val at hp0lt2; change p₂.val < p₃.val at h23p; omega
          exact fin_lt_max_of_ne (by omega) hne
        rw [heq2, heq4] at h42
        exact h4231 ⟨R.p₀, by omega⟩ p₂ p₃ p₄ hp0lt2 h23p h34
          ⟨h42, lt_trans h2ltv h3gtv, h3ltmax⟩
      · -- Subcase 4b: p₂ < p₀ (so BOTH p₁ < p₂ < p₀ are in L, untouched!)
        push Not at h2p0
        have h1notPX : p₁ ∉ R.P_X := fun h => by
          have := (R.hPX_spec p₁).mp h; change p₁.val < p₂.val at h12p; omega
        have heq1 : σ p₁.castSucc = (π p₁).castSucc := R.hagree p₁ (by change p₁.val < p₂.val at h12p; omega) h1notPX
        -- Extract s i = σ p₃
        rcases R.σ_eq_s_or_last p₃ h3act with hlast | ⟨idx3, hσ3⟩
        · exact absurd hlast h3ne
        simp only [heq1, heq2, hσ3] at h42 h23v h31
        by_cases h2ltv : (π p₂).val < R.v.val
        · -- Case 4b(i): π p₂ < v => i₄ ∈ B, p₃ ∈ P_X, and π p₃ ≤ σ p₃ < π p₁!
          have h4ltv : (σ i₄).val < R.v.val := lt_trans h42 h2ltv
          have hi4lt : i₄.val < n := by
            by_contra hge; have : i₄ = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i₄.isLt; omega)
            rw [this, R.hσ_last] at h4ltv; simp at h4ltv
          let p₄ : Fin n := ⟨i₄.val, hi4lt⟩
          have h4q : p₄.val < q := by
            by_contra hge; push Not at hge
            exact not_lt.mpr (le_of_lt (hσ_gt_v_tail p₄ hge)) (by rwa [hcast i₄ hi4lt])
          have h4notPX : p₄ ∉ R.P_X := fun h =>
            not_lt.mpr (le_of_lt ((R.hPX_spec_σ p₄).mp h).2.2) (by rwa [hcast i₄ hi4lt])
          have heq4 : σ i₄ = (π p₄).castSucc := by rw [← hcast i₄ hi4lt]; exact R.hagree p₄ h4q h4notPX
          have h3q : p₃.val < q := lt_trans h34 h4q
          have h3PX : p₃ ∈ R.P_X := h3act.resolve_right (by omega)
          rcases (R.mem_PX_iff_exists p₃).mp h3PX with ⟨k₃, hk₃⟩
          have hle3 : (π p₃).val ≤ (σ p₃.castSucc).val := by rw [← hk₃]; exact R.π_le_σ_on_PX k₃
          rw [hσ3] at hle3
          have h3gtv : R.v < π p₃ := ((R.hPX_spec p₃).mp h3PX).2.2
          rw [heq4] at h42
          exact h4231 p₁ p₂ p₃ p₄ h12p h23p h34
            ⟨h42, lt_trans h2ltv h3gtv, lt_of_le_of_lt hle3 h31⟩
        · -- Case 4b(ii): v < π p₂! Find p* with π p* = s idx3!
          have h2gtv : R.v < π p₂ := by
            have hne : π p₂ ≠ R.v := by
              intro heq; have := π.injective (heq.trans R.hπ_q.symm)
              have : p₂.val = q := congrArg Fin.val this; omega
            exact lt_of_le_of_ne (not_lt.mp h2ltv) hne.symm
          rcases R.π_mem_S_iff idx3 with ⟨pstar, hpstar_act, hπstar⟩
          have hp1ltmax : π p₁ < π ⟨R.p₀, by omega⟩ := by
            rw [R.π_p₀]
            have hne : π p₁ ≠ ⟨n - 1, by omega⟩ := by
              intro heq; have := π.injective (heq.trans R.π_p₀.symm)
              have : p₁.val = R.p₀ := congrArg Fin.val this; change p₁.val < p₂.val at h12p; omega
            exact fin_lt_max_of_ne (by omega) hne
          rcases hpstar_act with hpx | hT
          · have hpstar_ge : R.p₀ ≤ pstar.val := ((R.hPX_spec pstar).mp hpx).1
            have hpstar_lt : pstar.val < q := ((R.hPX_spec pstar).mp hpx).2.1
            exact h4231 p₁ p₂ pstar ⟨q, by omega⟩ h12p (by change p₂.val < pstar.val; omega)
              (by change pstar.val < q; omega)
              ⟨by rw [R.hπ_q]; exact h2gtv, by rw [hπstar]; exact h23v, by rw [hπstar]; exact h31⟩
          · exact h42513 p₁ p₂ ⟨R.p₀, by omega⟩ ⟨q, by omega⟩ pstar h12p
              (by change p₂.val < R.p₀; omega) (by change R.p₀ < q; exact R.hp₀)
              (by change q < pstar.val; exact hT)
              ⟨by rw [R.hπ_q]; exact h2gtv, by rw [hπstar]; exact h23v,
               by rw [hπstar]; exact h31, hp1ltmax⟩
    · -- Case 2: p₃ ∉ active (p₀ ≤ p₃ < q, p₃ ∉ P_X, so π p₃ = σ p₃ < v)
      have h3q : p₃.val < q := by omega
      have h3notPX : p₃ ∉ R.P_X := fun h => h3act (Or.inl h)
      have heq3 : σ p₃.castSucc = (π p₃).castSucc := R.hagree p₃ h3q h3notPX
      have h3ltv : (π p₃).val < R.v.val := by
        by_contra hge
        have hne : π p₃ ≠ R.v := by
          intro heq; have := π.injective (heq.trans R.hπ_q.symm)
          have : p₃.val = q := congrArg Fin.val this; omega
        exact h3notPX ((R.hPX_spec p₃).mpr ⟨h3p0, h3q, lt_of_le_of_ne (not_lt.mp hge) hne.symm⟩)
      -- Then σ i₄ < σ p₂ < σ p₃ < v, so p₂ and i₄ are also untouched (< q, ∉ P_X)!
      have h2ltv : (σ p₂.castSucc).val < R.v.val := by rw [heq3] at h23v; exact lt_trans h23v h3ltv
      have h4ltv : (σ i₄).val < R.v.val := lt_trans h42 h2ltv
      have h2q : p₂.val < q := lt_trans h23p h3q
      have h2notPX : p₂ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec_σ p₂).mp h).2.2) h2ltv
      have heq2 : σ p₂.castSucc = (π p₂).castSucc := R.hagree p₂ h2q h2notPX
      have hi4lt : i₄.val < n := by
        by_contra hge; have : i₄ = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i₄.isLt; omega)
        rw [this, R.hσ_last] at h4ltv; simp at h4ltv
      let p₄ : Fin n := ⟨i₄.val, hi4lt⟩
      have h4q : p₄.val < q := by
        by_contra hge; push Not at hge
        exact not_lt.mpr (le_of_lt (hσ_gt_v_tail p₄ hge)) (by rwa [hcast i₄ hi4lt])
      have h4notPX : p₄ ∉ R.P_X := fun h =>
        not_lt.mpr (le_of_lt ((R.hPX_spec_σ p₄).mp h).2.2) (by rwa [hcast i₄ hi4lt])
      have heq4 : σ i₄ = (π p₄).castSucc := by rw [← hcast i₄ hi4lt]; exact R.hagree p₄ h4q h4notPX
      simp only [heq2, heq3, heq4] at h42 h23v h31
      by_cases h1PX : p₁ ∈ R.P_X
      · have hp1_ge : R.p₀ ≤ p₁.val := ((R.hPX_spec p₁).mp h1PX).1
        have hp0lt2 : (⟨R.p₀, by omega⟩ : Fin n) < p₂ := by
          change R.p₀ < p₂.val; change p₁.val < p₂.val at h12p; omega
        have h3ltmax : π p₃ < π ⟨R.p₀, by omega⟩ := by
          rw [R.π_p₀]
          have : (π p₃).val < n - 1 := lt_trans h3ltv (by
            have hlt := R.hs_gt_v ⟨0, by omega⟩; rw [R.hs_zero] at hlt; exact hlt)
          exact this
        exact h4231 ⟨R.p₀, by omega⟩ p₂ p₃ p₄ hp0lt2 h23p h34 ⟨h42, h23v, h3ltmax⟩
      · have heq1 : σ p₁.castSucc = (π p₁).castSucc := R.hagree p₁ (lt_trans h12p h2q) h1PX
        rw [heq1] at h31
        exact h4231 p₁ p₂ p₃ p₄ h12p h23p h34 ⟨h42, h23v, h31⟩
  -- 5. Av42513 σ
  have h42513_σ : Av42513 σ := by
    intro i₁ i₂ i₃ i₄ i₅ h12 h23 h34 h45 ⟨h42, h25, h51, h13⟩
    have hi4lt : i₄.val < n := by have := i₅.isLt; change i₄.val < i₅.val at h45; omega
    have hi3lt : i₃.val < n := lt_trans h34 hi4lt
    have hi2lt : i₂.val < n := lt_trans h23 hi3lt
    have hi1lt : i₁.val < n := lt_trans h12 hi2lt
    let p₁ : Fin n := ⟨i₁.val, hi1lt⟩
    let p₂ : Fin n := ⟨i₂.val, hi2lt⟩
    let p₃ : Fin n := ⟨i₃.val, hi3lt⟩
    let p₄ : Fin n := ⟨i₄.val, hi4lt⟩
    have hp1 : p₁.castSucc = i₁ := Fin.ext rfl
    have hp2 : p₂.castSucc = i₂ := Fin.ext rfl
    have hp3 : p₃.castSucc = i₃ := Fin.ext rfl
    have hp4 : p₄.castSucc = i₄ := Fin.ext rfl
    rw [← hp4] at h42
    rw [← hp2] at h42 h25
    rw [← hp1] at h51 h13
    rw [← hp3] at h13
    have h12p : p₁ < p₂ := h12
    have h23p : p₂ < p₃ := h23
    have h34p : p₃ < p₄ := h34
    -- Helper: killing p₀ < p₂ < p₃ < p₄ with p₂, p₄ ∈ B (untouched, < v) and p₃ ∈ P_X!
    have hkill_B : ∀ (h2B : R.p₀ < p₂.val ∧ p₂.val < q ∧ (π p₂).val < R.v.val)
        (h4B : p₄.val < q ∧ (π p₄).val < R.v.val)
        (h3PX : p₃ ∈ R.P_X) (h42π : π p₄ < π p₂), False := by
      intro h2B h4B h3PX h42π
      have h3gtv : R.v < π p₃ := ((R.hPX_spec p₃).mp h3PX).2.2
      have h3ltmax : π p₃ < π ⟨R.p₀, by omega⟩ := by
        rw [R.π_p₀]
        have hne : π p₃ ≠ ⟨n - 1, by omega⟩ := by
          intro heq; have := π.injective (heq.trans R.π_p₀.symm)
          have : p₃.val = R.p₀ := congrArg Fin.val this; change p₂.val < p₃.val at h23p; omega
        exact fin_lt_max_of_ne (by omega) hne
      exact h4231 ⟨R.p₀, by omega⟩ p₂ p₃ p₄ h2B.1 h23p h34p ⟨h42π, lt_trans h2B.2.2 h3gtv, h3ltmax⟩
    -- Case 1: i₅ = Fin.last n (σ i₅ = v)
    by_cases h5n : i₅.val = n
    · have h5last : i₅ = Fin.last n := Fin.ext h5n
      rw [h5last, R.hσ_last] at h25 h51
      have h2ltv : (σ p₂.castSucc).val < R.v.val := h25
      have h4ltv : (σ p₄.castSucc).val < R.v.val := lt_trans h42 h2ltv
      have h4q : p₄.val < q := by
        by_contra hge; push Not at hge
        exact not_lt.mpr (le_of_lt (hσ_gt_v_tail p₄ hge)) h4ltv
      have h3q : p₃.val < q := lt_trans h34p h4q
      have h2q : p₂.val < q := lt_trans h23p h3q
      have h1q : p₁.val < q := lt_trans h12p h2q
      have h2notPX : p₂ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec_σ p₂).mp h).2.2) h2ltv
      have h4notPX : p₄ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec_σ p₄).mp h).2.2) h4ltv
      have heq2 : σ p₂.castSucc = (π p₂).castSucc := R.hagree p₂ h2q h2notPX
      have heq4 : σ p₄.castSucc = (π p₄).castSucc := R.hagree p₄ h4q h4notPX
      simp only [heq2, heq4] at h42 h25 h2ltv h4ltv
      by_cases h3PX : p₃ ∈ R.P_X
      · by_cases h2p0 : R.p₀ ≤ p₂.val
        · have hp0lt2 : R.p₀ < p₂.val := by
            by_contra hle; exact h2notPX ((Fin.ext (by dsimp only; omega) : p₂ = ⟨R.p₀, by omega⟩) ▸ R.hp₀_mem)
          exact hkill_B ⟨hp0lt2, h2q, h2ltv⟩ ⟨h4q, h4ltv⟩ h3PX h42
        · -- p₁ < p₂ < p₀ ≤ p₃ < p₄ < q
          push Not at h2p0
          have h1notPX : p₁ ∉ R.P_X := fun h => by have := (R.hPX_spec p₁).mp h; change p₁.val < p₂.val at h12p; omega
          have heq1 : σ p₁.castSucc = (π p₁).castSucc := R.hagree p₁ h1q h1notPX
          rw [heq1] at h51
          have hp0lt4 : (⟨R.p₀, by omega⟩ : Fin n) < p₄ :=
            lt_of_le_of_lt ((R.hPX_spec p₃).mp h3PX).1 h34p
          have hp1ltmax : π p₁ < π ⟨R.p₀, by omega⟩ := by
            rw [R.π_p₀]
            have hne : π p₁ ≠ ⟨n - 1, by omega⟩ := by
              intro heq; have := π.injective (heq.trans R.π_p₀.symm)
              have : p₁.val = R.p₀ := congrArg Fin.val this; change p₁.val < p₂.val at h12p; omega
            exact fin_lt_max_of_ne (by omega) hne
          exact h42513 p₁ p₂ ⟨R.p₀, by omega⟩ p₄ ⟨q, by omega⟩ h12p
            (by change p₂.val < R.p₀; omega) hp0lt4 h4q
            ⟨h42, by rw [R.hπ_q]; exact h2ltv, by rw [R.hπ_q]; exact h51, hp1ltmax⟩
      · -- p₃ ∉ P_X (and p₃ < q), so σ p₃ = π p₃! Since σ p₃ > σ p₁ > v, p₃ < p₀ (all of p₁, p₂, p₃ < p₀)!
        have h3p0 : p₃.val < R.p₀ := by
          by_contra hge; push Not at hge
          exact h3PX ((R.hPX_spec_σ p₃).mpr ⟨hge, h3q, lt_trans h51 h13⟩)
        have h1notPX : p₁ ∉ R.P_X := fun h => by
          have := (R.hPX_spec p₁).mp h; change p₁.val < p₂.val at h12p; change p₂.val < p₃.val at h23p; omega
        have heq1 : σ p₁.castSucc = (π p₁).castSucc := R.hagree p₁ h1q h1notPX
        have heq3 : σ p₃.castSucc = (π p₃).castSucc := R.hagree p₃ h3q h3PX
        simp only [heq1, heq3] at h51 h13
        exact h42513 p₁ p₂ p₃ p₄ ⟨q, by omega⟩ h12p h23p h34p h4q
          ⟨h42, by rw [R.hπ_q]; exact h2ltv, by rw [R.hπ_q]; exact h51, h13⟩
    -- Now i₅ < n
    have hi5lt : i₅.val < n := by have := i₅.isLt; omega
    let p₅ : Fin n := ⟨i₅.val, hi5lt⟩
    have hp5 : p₅.castSucc = i₅ := Fin.ext rfl
    rw [← hp5] at h25 h51
    have h45p : p₄ < p₅ := h45
    -- Case 2: p₅ < p₀ (all 5 in L, untouched)
    by_cases h5p0 : p₅.val < R.p₀
    · have hnot : ∀ u : Fin n, u.val < R.p₀ → u ∉ R.P_X := fun u hu h => by
        have := (R.hPX_spec u).mp h; omega
      have h1lt : p₁.val < R.p₀ := lt_trans h12p (lt_trans h23p (lt_trans h34p (lt_trans h45p h5p0)))
      have h2lt : p₂.val < R.p₀ := lt_trans h23p (lt_trans h34p (lt_trans h45p h5p0))
      have h3lt : p₃.val < R.p₀ := lt_trans h34p (lt_trans h45p h5p0)
      have h4lt : p₄.val < R.p₀ := lt_trans h45p h5p0
      simp only [R.hagree p₁ (by have := R.hp₀; omega) (hnot p₁ h1lt),
          R.hagree p₂ (by have := R.hp₀; omega) (hnot p₂ h2lt),
          R.hagree p₃ (by have := R.hp₀; omega) (hnot p₃ h3lt),
          R.hagree p₄ (by have := R.hp₀; omega) (hnot p₄ h4lt),
          R.hagree p₅ (by have := R.hp₀; omega) (hnot p₅ h5p0)] at h42 h25 h51 h13
      exact h42513 p₁ p₂ p₃ p₄ p₅ h12p h23p h34p h45p ⟨h42, h25, h51, h13⟩
    push Not at h5p0
    -- Case 3: p₅ is active (p₅ ∈ P_X ∨ q ≤ p₅) vs p₅ ∈ B
    by_cases h5act : p₅ ∈ R.P_X ∨ q ≤ p₅.val
    · -- Case 4: p₅ is active, and σ p₅ < σ p₁ < σ p₃ ≤ n, so σ p₅ ≠ Fin.last n!
      have h5ne : σ p₅.castSucc ≠ Fin.last n := by
        intro heq; rw [heq] at h51; exact not_lt.mpr (Fin.le_last _) (lt_trans h51 h13)
      rcases R.σ_eq_s_or_last p₅ h5act with hlast | ⟨idx5, hσ5⟩
      · exact absurd hlast h5ne
      -- Neither p₄ nor p₂ can be active (since σ p₄ < σ p₂ < σ p₅ ≠ Fin.last n)!
      have h4nact : ¬ (p₄ ∈ R.P_X ∨ q ≤ p₄.val) := fun h4act =>
        lt_asymm (lt_trans h42 h25) (R.σ_anti_on_active h4act h5act h45p h5ne)
      have h2nact : ¬ (p₂ ∈ R.P_X ∨ q ≤ p₂.val) := fun h2act =>
        lt_asymm h25 (R.σ_anti_on_active h2act h5act (lt_trans h23p (lt_trans h34p h45p)) h5ne)
      have h4q : p₄.val < q := by omega
      have h2q : p₂.val < q := by omega
      have h4notPX : p₄ ∉ R.P_X := fun h => h4nact (Or.inl h)
      have h2notPX : p₂ ∉ R.P_X := fun h => h2nact (Or.inl h)
      have heq4 : σ p₄.castSucc = (π p₄).castSucc := R.hagree p₄ h4q h4notPX
      have heq2 : σ p₂.castSucc = (π p₂).castSucc := R.hagree p₂ h2q h2notPX
      rcases R.π_mem_S_iff idx5 with ⟨pstar, hpstar_act, hπstar⟩
      -- Subcase 4b: p₄ < p₀ (all of p₁, p₂, p₃, p₄ in L, untouched!)
      by_cases h4p0 : p₄.val < R.p₀
      · have hnot : ∀ u : Fin n, u.val < R.p₀ → u ∉ R.P_X := fun u hu h => by
          have := (R.hPX_spec u).mp h; omega
        have h1lt : p₁.val < R.p₀ := lt_trans h12p (lt_trans h23p (lt_trans h34p h4p0))
        have h3lt : p₃.val < R.p₀ := lt_trans h34p h4p0
        simp only [R.hagree p₁ (by have := R.hp₀; omega) (hnot p₁ h1lt), heq2,
            R.hagree p₃ (by have := R.hp₀; omega) (hnot p₃ h3lt), heq4, hσ5] at h42 h25 h51 h13
        have hp4ltstar : p₄ < pstar := by
          change p₄.val < pstar.val
          rcases hpstar_act with hpx | hT
          · have := ((R.hPX_spec pstar).mp hpx).1; omega
          · have := R.hp₀; omega
        exact h42513 p₁ p₂ p₃ p₄ pstar h12p h23p h34p hp4ltstar
          ⟨h42, by rw [hπstar]; exact h25, by rw [hπstar]; exact h51, h13⟩
      · -- Subcase 4a: p₀ ≤ p₄ < q (so p₄ ∈ B, π p₄ < v)
        push Not at h4p0
        have h4ltv : (π p₄).val < R.v.val := by
          by_contra hge
          have hne : π p₄ ≠ R.v := by
            intro heq; have := π.injective (heq.trans R.hπ_q.symm)
            have : p₄.val = q := congrArg Fin.val this; omega
          exact h4notPX ((R.hPX_spec p₄).mpr ⟨h4p0, h4q, lt_of_le_of_ne (not_lt.mp hge) hne.symm⟩)
        by_cases h2p0 : R.p₀ ≤ p₂.val
        · -- p₂ ∈ B too! Then p₃ > p₂ ≥ p₀ has σ p₃ > σ p₅ > v, so p₃ ∈ P_X!
          have hp0lt2 : R.p₀ < p₂.val := by
            by_contra hle; exact h2notPX ((Fin.ext (by dsimp only; omega) : p₂ = ⟨R.p₀, by omega⟩) ▸ R.hp₀_mem)
          have h2ltv : (π p₂).val < R.v.val := by
            by_contra hge
            have hne : π p₂ ≠ R.v := by
              intro heq; have := π.injective (heq.trans R.hπ_q.symm)
              have : p₂.val = q := congrArg Fin.val this; omega
            exact h2notPX ((R.hPX_spec p₂).mpr ⟨h2p0, h2q, lt_of_le_of_ne (not_lt.mp hge) hne.symm⟩)
          have h3gtv : R.v.val < (σ p₃.castSucc).val := by
            rw [hσ5] at h51
            exact lt_trans (R.hs_gt_v idx5) (lt_trans h51 h13)
          have h3PX : p₃ ∈ R.P_X := (R.hPX_spec_σ p₃).mpr ⟨by change p₂.val < p₃.val at h23p; omega, lt_trans h34p h4q, h3gtv⟩
          rw [heq2, heq4] at h42
          exact hkill_B ⟨hp0lt2, h2q, h2ltv⟩ ⟨h4q, h4ltv⟩ h3PX h42
        · -- p₁ < p₂ < p₀ ≤ p₄ < q (both p₁, p₂ ∈ L, untouched!)
          push Not at h2p0
          have h1notPX : p₁ ∉ R.P_X := fun h => by
            have := (R.hPX_spec p₁).mp h; change p₁.val < p₂.val at h12p; omega
          have heq1 : σ p₁.castSucc = (π p₁).castSucc := R.hagree p₁ (lt_trans h12p h2q) h1notPX
          simp only [heq1, heq2, heq4, hσ5] at h42 h25 h51
          have hp1ltmax : π p₁ < π ⟨R.p₀, by omega⟩ := by
            rw [R.π_p₀]
            have hne : π p₁ ≠ ⟨n - 1, by omega⟩ := by
              intro heq; have := π.injective (heq.trans R.π_p₀.symm)
              have : p₁.val = R.p₀ := congrArg Fin.val this; change p₁.val < p₂.val at h12p; omega
            exact fin_lt_max_of_ne (by omega) hne
          by_cases h2ltv : (π p₂).val < R.v.val
          · by_cases h4star : p₄ < pstar
            · have hp0lt4 : (⟨R.p₀, by omega⟩ : Fin n) < p₄ := by
                change R.p₀ < p₄.val
                by_contra hle; exact h4notPX ((Fin.ext (by dsimp only; omega) : p₄ = ⟨R.p₀, by omega⟩) ▸ R.hp₀_mem)
              exact h42513 p₁ p₂ ⟨R.p₀, by omega⟩ p₄ pstar h12p (by change p₂.val < R.p₀; omega)
                hp0lt4 h4star ⟨h42, by rw [hπstar]; exact h25, by rw [hπstar]; exact h51, hp1ltmax⟩
            · have hpstar_lt4 : pstar < p₄ := by
                rcases lt_or_eq_of_le (not_lt.mp h4star) with hlt | heq
                · exact hlt
                · exfalso; rw [← heq] at h4ltv; rw [hπstar] at h4ltv
                  exact not_lt.mpr (le_of_lt (R.hs_gt_v idx5)) h4ltv
              have hpstar_ge : R.p₀ ≤ pstar.val := by
                rcases hpstar_act with hpx | hT
                · exact ((R.hPX_spec pstar).mp hpx).1
                · have := R.hp₀; omega
              exact h4231 p₁ p₂ pstar p₄ h12p (by change p₂.val < pstar.val; omega) hpstar_lt4
                ⟨h42, by rw [hπstar]; exact h25, by rw [hπstar]; exact h51⟩
          · have h2gtv : R.v < π p₂ := by
              have hne : π p₂ ≠ R.v := by
                intro heq; have := π.injective (heq.trans R.hπ_q.symm)
                have : p₂.val = q := congrArg Fin.val this; omega
              exact lt_of_le_of_ne (not_lt.mp h2ltv) hne.symm
            rcases hpstar_act with hpx | hT
            · exact h4231 p₁ p₂ pstar ⟨q, by omega⟩ h12p
                (by change p₂.val < pstar.val; have := ((R.hPX_spec pstar).mp hpx).1; omega)
                ((R.hPX_spec pstar).mp hpx).2.1
                ⟨by rw [R.hπ_q]; exact h2gtv, by rw [hπstar]; exact h25, by rw [hπstar]; exact h51⟩
            · exact h42513 p₁ p₂ ⟨R.p₀, by omega⟩ ⟨q, by omega⟩ pstar h12p
                (by change p₂.val < R.p₀; omega) R.hp₀ hT
                ⟨by rw [R.hπ_q]; exact h2gtv, by rw [hπstar]; exact h25,
                 by rw [hπstar]; exact h51, hp1ltmax⟩
    · -- Case 3: p₅ ∈ B (p₀ ≤ p₅ < q, p₅ ∉ P_X, so π p₅ = σ p₅ < v)
      have h5q : p₅.val < q := by omega
      have h5notPX : p₅ ∉ R.P_X := fun h => h5act (Or.inl h)
      have heq5 : σ p₅.castSucc = (π p₅).castSucc := R.hagree p₅ h5q h5notPX
      have h5ltv : (π p₅).val < R.v.val := by
        by_contra hge
        have hne : π p₅ ≠ R.v := by
          intro heq; have := π.injective (heq.trans R.hπ_q.symm)
          have : p₅.val = q := congrArg Fin.val this; omega
        exact h5notPX ((R.hPX_spec p₅).mpr ⟨h5p0, h5q, lt_of_le_of_ne (not_lt.mp hge) hne.symm⟩)
      have h2ltv : (σ p₂.castSucc).val < R.v.val := by rw [heq5] at h25; exact lt_trans h25 h5ltv
      have h4ltv : (σ p₄.castSucc).val < R.v.val := lt_trans h42 h2ltv
      have h4q : p₄.val < q := lt_trans h45p h5q
      have h3q : p₃.val < q := lt_trans h34p h4q
      have h2q : p₂.val < q := lt_trans h23p h3q
      have h1q : p₁.val < q := lt_trans h12p h2q
      have h2notPX : p₂ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec_σ p₂).mp h).2.2) h2ltv
      have h4notPX : p₄ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec_σ p₄).mp h).2.2) h4ltv
      have heq2 : σ p₂.castSucc = (π p₂).castSucc := R.hagree p₂ h2q h2notPX
      have heq4 : σ p₄.castSucc = (π p₄).castSucc := R.hagree p₄ h4q h4notPX
      simp only [heq2, heq4, heq5] at h42 h25 h51 h2ltv h4ltv
      by_cases h3PX : p₃ ∈ R.P_X
      · by_cases h2p0 : R.p₀ ≤ p₂.val
        · have hp0lt2 : R.p₀ < p₂.val := by
            by_contra hle; exact h2notPX ((Fin.ext (by dsimp only; omega) : p₂ = ⟨R.p₀, by omega⟩) ▸ R.hp₀_mem)
          exact hkill_B ⟨hp0lt2, h2q, h2ltv⟩ ⟨h4q, h4ltv⟩ h3PX h42
        · push Not at h2p0
          have h1notPX : p₁ ∉ R.P_X := fun h => by
            have := (R.hPX_spec p₁).mp h; change p₁.val < p₂.val at h12p; omega
          have heq1 : σ p₁.castSucc = (π p₁).castSucc := R.hagree p₁ h1q h1notPX
          rw [heq1] at h51
          have hp0lt4 : (⟨R.p₀, by omega⟩ : Fin n) < p₄ :=
            lt_of_le_of_lt ((R.hPX_spec p₃).mp h3PX).1 h34p
          have hp1ltmax : π p₁ < π ⟨R.p₀, by omega⟩ := by
            rw [R.π_p₀]
            have hne : π p₁ ≠ ⟨n - 1, by omega⟩ := by
              intro heq; have := π.injective (heq.trans R.π_p₀.symm)
              have : p₁.val = R.p₀ := congrArg Fin.val this; change p₁.val < p₂.val at h12p; omega
            exact fin_lt_max_of_ne (by omega) hne
          exact h42513 p₁ p₂ ⟨R.p₀, by omega⟩ p₄ p₅ h12p (by change p₂.val < R.p₀; omega)
            hp0lt4 h45p ⟨h42, h25, h51, hp1ltmax⟩
      · have heq3 : σ p₃.castSucc = (π p₃).castSucc := R.hagree p₃ h3q h3PX
        by_cases h1PX : p₁ ∈ R.P_X
        · -- p₀ ≤ p₁ < p₂ < p₃ < p₄ < q, and σ p₃ > σ p₁ > v => p₃ ∈ P_X, contradiction!
          have h1ge : R.p₀ ≤ p₁.val := ((R.hPX_spec p₁).mp h1PX).1
          have h1gtv : R.v.val < (σ p₁.castSucc).val := ((R.hPX_spec_σ p₁).mp h1PX).2.2
          exact absurd ((R.hPX_spec_σ p₃).mpr ⟨by change p₁.val < p₂.val at h12p; change p₂.val < p₃.val at h23p; omega, h3q, lt_trans h1gtv h13⟩) h3PX
        · have heq1 : σ p₁.castSucc = (π p₁).castSucc := R.hagree p₁ h1q h1PX
          rw [heq1] at h51 h13
          rw [heq3] at h13
          exact h42513 p₁ p₂ p₃ p₄ p₅ h12p h23p h34p h45p ⟨h42, h25, h51, h13⟩
  exact ⟨⟨⟨⟨h4231_σ, h42513_σ⟩, hdec⟩, hsum_σ⟩, by omega, hpos_last_lt⟩

/-! #### Direction 2: `Related n r π σ → σ ∈ P (n + 1) (r + 2) → π ∈ E n r` -/

private lemma Related.mem_E {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))}
    (R : Related n r hr1 hrn π σ) (hσ : σ ∈ P (n + 1) (r + 2)) :
    π ∈ E n r := by
  simp only [E, P, I, D, Av, Finset.mem_filter, Finset.mem_univ, true_and, IsAv] at hσ ⊢
  rcases hσ with ⟨⟨⟨⟨h4231, h42513⟩, _⟩, hsum⟩, _, _⟩
  set q := n - r - 1 with hq_def
  have hp0ltq := R.hp₀
  set p_n : Fin n := R.posX ⟨R.j, R.hj⟩ with hpn_def
  have hpn_val : σ p_n.castSucc = Fin.last n := R.hσ_X_mid
  have hpn_PX : p_n ∈ R.P_X := R.posX_mem ⟨R.j, R.hj⟩
  -- Helper: kill p₀ < p₂ < p₃ < p₄ < q with p₂, p₄ ∈ B (untouched, < v) and p₃ ∈ P_X!
  have hkill_B : ∀ {p₂ p₃ p₄ : Fin n} (h23 : p₂ < p₃) (h34 : p₃ < p₄)
      (h2B : R.p₀ < p₂.val ∧ p₂.val < q ∧ p₂ ∉ R.P_X ∧ (π p₂).val < R.v.val)
      (h4B : p₄.val < q ∧ p₄ ∉ R.P_X ∧ (π p₄).val < R.v.val)
      (h3PX : p₃ ∈ R.P_X) (h42π : π p₄ < π p₂), False := by
    intro p₂ p₃ p₄ h23 h34 h2B h4B h3PX h42π
    have heq2 : σ p₂.castSucc = (π p₂).castSucc := R.hagree p₂ h2B.2.1 h2B.2.2.1
    have heq4 : σ p₄.castSucc = (π p₄).castSucc := R.hagree p₄ h4B.1 h4B.2.1
    have h42σ : σ p₄.castSucc < σ p₂.castSucc := by rw [heq2, heq4]; exact h42π
    have h3gtv : R.v.val < (σ p₃.castSucc).val := ((R.hPX_spec_σ p₃).mp h3PX).2.2
    have h2lt3 : σ p₂.castSucc < σ p₃.castSucc := by
      rw [heq2]; exact Fin.lt_def.mpr (lt_trans h2B.2.2.2 h3gtv)
    have hp2ne : p_n ≠ p₂ := fun heq => h2B.2.2.1 (heq ▸ hpn_PX)
    have hp4ne : p_n ≠ p₄ := fun heq => h4B.2.1 (heq ▸ hpn_PX)
    by_cases hpn2 : p_n < p₂
    · have h3ne : p₃ ≠ p_n := ne_of_gt (lt_trans hpn2 h23)
      have h3ltmax : σ p₃.castSucc < σ p_n.castSucc := by
        rw [hpn_val]
        exact lt_of_le_of_ne (Fin.le_last _) (fun heq => h3ne (by
          have := σ.injective (heq.trans hpn_val.symm); exact Fin.castSucc_injective n this))
      exact h4231 p_n.castSucc p₂.castSucc p₃.castSucc p₄.castSucc hpn2 h23 h34
        ⟨h42σ, h2lt3, h3ltmax⟩
    · by_cases hpn4 : p_n < p₄
      · have h2ltpn : p₂ < p_n := lt_of_le_of_ne (not_lt.mp hpn2) hp2ne.symm
        have hjpos : 0 < R.j := by
          by_contra hj0
          have heq : p_n = ⟨R.p₀, R.p₀_lt_n⟩ := by
            have : (⟨R.j, R.hj⟩ : Fin R.a) = ⟨0, R.ha_pos⟩ := Fin.ext (by dsimp only; omega)
            rw [hpn_def, this, R.posX_zero]
          have : p₂.val < R.p₀ := by rw [heq] at h2ltpn; exact h2ltpn
          omega
        have hσp0 : σ (⟨R.p₀, R.p₀_lt_n⟩ : Fin n).castSucc = (⟨n - 1, by omega⟩ : Fin n).castSucc := by
          rw [← R.posX_zero, R.hσ_X_lo ⟨0, R.ha_pos⟩ hjpos, R.hs_zero]
        have hσq : σ (⟨q, by omega⟩ : Fin n).castSucc = (R.s ⟨R.a - 1, by omega⟩).castSucc := by
          rw [R.hσ_tail ⟨q, by omega⟩ (le_refl q)]; congr 1; congr 1; ext; dsimp only; omega
        have hqgtv : R.v < R.s ⟨R.a - 1, by omega⟩ := R.hs_gt_v _
        have hqltmax : R.s ⟨R.a - 1, by omega⟩ < ⟨n - 1, by omega⟩ := by
          rw [← R.hs_zero]
          have ha2 : 2 ≤ R.a := by have := R.hj; omega
          exact R.hs_anti (by change 0 < R.a - 1; omega)
        exact h42513 (⟨R.p₀, R.p₀_lt_n⟩ : Fin n).castSucc p₂.castSucc p_n.castSucc p₄.castSucc
          (⟨q, by omega⟩ : Fin n).castSucc h2B.1 h2ltpn hpn4 h4B.1
          ⟨h42σ, by rw [heq2, hσq]; exact Fin.lt_def.mpr (lt_trans h2B.2.2.2 hqgtv),
           by rw [hσq, hσp0]; exact hqltmax,
           by rw [hσp0, hpn_val]; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega⟩
      · have h4ltpn : p₄ < p_n := lt_of_le_of_ne (not_lt.mp hpn4) hp4ne.symm
        have hjpos : 0 < R.j := by
          by_contra hj0
          have heq : p_n = ⟨R.p₀, R.p₀_lt_n⟩ := by
            have : (⟨R.j, R.hj⟩ : Fin R.a) = ⟨0, R.ha_pos⟩ := Fin.ext (by dsimp only; omega)
            rw [hpn_def, this, R.posX_zero]
          have : p₄.val < R.p₀ := by rw [heq] at h4ltpn; exact h4ltpn
          change p₂.val < p₃.val at h23; change p₃.val < p₄.val at h34; omega
        have hσp0 : σ (⟨R.p₀, R.p₀_lt_n⟩ : Fin n).castSucc = (⟨n - 1, by omega⟩ : Fin n).castSucc := by
          rw [← R.posX_zero, R.hσ_X_lo ⟨0, R.ha_pos⟩ hjpos, R.hs_zero]
        have h3nepn : p₃ ≠ p_n := ne_of_lt (lt_trans h34 h4ltpn)
        have h3nep0 : p₃ ≠ ⟨R.p₀, R.p₀_lt_n⟩ := fun heq => by
          have : p₃.val = R.p₀ := congrArg Fin.val heq; change p₂.val < p₃.val at h23; omega
        have h3ltmax : σ p₃.castSucc < σ (⟨R.p₀, R.p₀_lt_n⟩ : Fin n).castSucc := by
          have h1 : σ p₃.castSucc ≠ Fin.last n := fun heq => h3nepn (by
            have := σ.injective (heq.trans hpn_val.symm); exact Fin.castSucc_injective n this)
          have h2 : σ p₃.castSucc ≠ (⟨n - 1, by omega⟩ : Fin n).castSucc := fun heq => h3nep0 (by
            have := σ.injective (heq.trans hσp0.symm); exact Fin.castSucc_injective n this)
          rw [hσp0]
          have hlt1 : (σ p₃.castSucc).val < n := lt_of_le_of_ne (Nat.le_of_lt_succ (σ p₃.castSucc).isLt)
            (fun h => h1 (Fin.ext h))
          have hne2 : (σ p₃.castSucc).val ≠ n - 1 := fun h => h2 (Fin.ext h)
          change (σ p₃.castSucc).val < n - 1; omega
        exact h4231 (⟨R.p₀, R.p₀_lt_n⟩ : Fin n).castSucc p₂.castSucc p₃.castSucc p₄.castSucc
          h2B.1 h23 h34 ⟨h42σ, h2lt3, h3ltmax⟩
  -- 1. DecTail π r and ¬ DecTail π (r + 1)
  have hdec : DecTail π r := by
    refine ⟨by omega, fun i j hi hij => R.π_anti_on_T (by omega) hij⟩
  have hnotdec : ¬ DecTail π (r + 1) := by
    intro hdec1
    have hlt := hdec1.2 ⟨q, by omega⟩ ⟨q + 1, by omega⟩ (by dsimp only; omega)
      (by change q < q + 1; omega)
    rw [R.hπ_q, R.hπ_T ⟨q + 1, by omega⟩ (by dsimp only; omega)] at hlt
    exact lt_asymm hlt (R.hs_gt_v _)
  -- 2. Position of max n - 1 in π is p₀ < q < n - r
  have hpos_max : (π.symm ⟨n - 1, by omega⟩).val < n - r := by
    have : π.symm ⟨n - 1, by omega⟩ = ⟨R.p₀, by omega⟩ := by
      apply π.injective; rw [π.apply_symm_apply, R.π_p₀]
    rw [this]; dsimp only; have := R.hp₀; omega
  -- 3. SumInd π
  have hsum_π : SumInd π := by
    intro c hc0 hcn hcut
    by_cases hcp0 : c ≤ R.p₀
    · apply hsum c hc0 (by omega)
      intro i hi
      have hilt : i.val < n := by omega
      let p : Fin n := ⟨i.val, hilt⟩
      have hnotPX : p ∉ R.P_X := fun h => by have := (R.hPX_spec p).mp h; dsimp only [p] at *; omega
      have hlt := hcut p hi
      have heq : σ i = (π p).castSucc := by
        have : p.castSucc = i := Fin.ext rfl
        rw [← this]; exact R.hagree p (by dsimp only [p]; have := R.hp₀; omega) hnotPX
      rw [heq]; exact hlt
    · have hlt := hcut ⟨R.p₀, by omega⟩ (by dsimp only; omega)
      rw [R.π_p₀] at hlt; dsimp only at hlt; omega
  -- Helper: π p ≤ σ p for all p < q (both in P_X and outside P_X!)
  have hπ_le_σ : ∀ p : Fin n, p.val < q → (π p).val ≤ (σ p.castSucc).val := by
    intro p hp
    by_cases hpx : p ∈ R.P_X
    · rcases (R.mem_PX_iff_exists p).mp hpx with ⟨k, rfl⟩; exact R.π_le_σ_on_PX k
    · rw [R.hagree p hp hpx]; exact le_refl _
  -- 4. Av4231 π
  have h4231_π : Av4231 π := by
    intro i₁ i₂ i₃ i₄ h12 h23 h34 ⟨h42, h23v, h31⟩
    -- Case 1: i₃ < p₀
    by_cases h3p0 : i₃.val < R.p₀
    · have hnot : ∀ u : Fin n, u.val < R.p₀ → u ∉ R.P_X := fun u hu h => by
        have := (R.hPX_spec u).mp h; omega
      have h1lt : i₁.val < R.p₀ := lt_trans h12 (lt_trans h23 h3p0)
      have h2lt : i₂.val < R.p₀ := lt_trans h23 h3p0
      have heq1 := R.hagree i₁ (by have := R.hp₀; omega) (hnot i₁ h1lt)
      have heq2 := R.hagree i₂ (by have := R.hp₀; omega) (hnot i₂ h2lt)
      have heq3 := R.hagree i₃ (by have := R.hp₀; omega) (hnot i₃ h3p0)
      by_cases h4ltv : (π i₄).val < R.v.val
      · have h4q : i₄.val < q := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · have : i₄ = ⟨q, by omega⟩ := Fin.ext heq.symm
            rw [this, R.hπ_q] at h4ltv; exact lt_irrefl _ h4ltv
          · rw [R.hπ_T i₄ hgt] at h4ltv; exact lt_asymm h4ltv (R.hs_gt_v _)
        have h4notPX : i₄ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₄).mp h).2.2) h4ltv
        have heq4 := R.hagree i₄ h4q h4notPX
        exact h4231 i₁.castSucc i₂.castSucc i₃.castSucc i₄.castSucc h12 h23 h34
          ⟨by rw [heq4, heq2]; exact h42, by rw [heq2, heq3]; exact h23v,
           by rw [heq3, heq1]; exact h31⟩
      · have hv2 : R.v < π i₂ := lt_of_le_of_lt (not_lt.mp h4ltv) h42
        exact h4231 i₁.castSucc i₂.castSucc i₃.castSucc (Fin.last n) h12 h23 (Fin.castSucc_lt_last _)
          ⟨by rw [R.hσ_last, heq2]; exact hv2, by rw [heq2, heq3]; exact h23v,
           by rw [heq3, heq1]; exact h31⟩
    push Not at h3p0
    -- Case 2: i₃ = q => π i₄ < π i₃ = v, impossible since i₄ > q => π i₄ > v!
    by_cases h3q : i₃.val = q
    · have h3eq : i₃ = ⟨q, by omega⟩ := Fin.ext h3q
      rw [h3eq, R.hπ_q] at h23v
      rw [R.hπ_T i₄ (by change i₃.val < i₄.val at h34; omega)] at h42
      exact lt_asymm (lt_trans h42 h23v) (R.hs_gt_v _)
    -- Case 3: i₃ > q (i₃, i₄ ∈ T)
    by_cases h3T : q < i₃.val
    · have h4T : q < i₄.val := lt_trans h3T h34
      have h4gtv : R.v < π i₄ := by rw [R.hπ_T i₄ h4T]; exact R.hs_gt_v _
      have h2gtv : R.v < π i₂ := lt_trans h4gtv h42
      -- i₂ cannot be in T (T is decreasing), cannot be q (π q = v < π i₂),
      -- cannot be in P_X (X and T do not interleave: π i₂ < π i₃ => π i₂ < π i₄!),
      -- cannot be in B (π i₂ > v)! So i₂ < p₀ (and i₁ < i₂ < p₀)!
      have h2p0 : i₂.val < R.p₀ := by
        by_contra hge; push Not at hge
        by_cases h2q : i₂.val < q
        · have h2PX : i₂ ∈ R.P_X := (R.hPX_spec i₂).mpr ⟨hge, h2q, h2gtv⟩
          exact lt_asymm h42 (R.π_X_T_no_interleave h2PX h3T h4T h23v)
        · rcases eq_or_lt_of_le (not_lt.mp h2q) with heq | hgt
          · have : i₂ = ⟨q, by omega⟩ := Fin.ext heq.symm
            rw [this, R.hπ_q] at h2gtv; exact lt_irrefl _ h2gtv
          · exact lt_asymm h23v (R.π_anti_on_T hgt h23)
      have h1lt : i₁.val < R.p₀ := lt_trans h12 h2p0
      have h1notPX : i₁ ∉ R.P_X := fun h => by have := (R.hPX_spec i₁).mp h; omega
      have h2notPX : i₂ ∉ R.P_X := fun h => by have := (R.hPX_spec i₂).mp h; omega
      have heq1 := R.hagree i₁ (by have := R.hp₀; omega) h1notPX
      have heq2 := R.hagree i₂ (by have := R.hp₀; omega) h2notPX
      rw [R.hπ_T i₃ h3T] at h23v h31
      rcases R.σ_mem_S_iff ⟨R.a - R.j + (i₃.val - (n - r)), by omega⟩ with ⟨pstar, hpstar_act, hσstar⟩
      have hpstar_ge : R.p₀ ≤ pstar.val := by
        rcases hpstar_act with hpx | hge
        · exact ((R.hPX_spec pstar).mp hpx).1
        · have := R.hp₀; omega
      exact h4231 i₁.castSucc i₂.castSucc pstar.castSucc (Fin.last n) h12
        (by change i₂.val < pstar.val; omega) (Fin.castSucc_lt_last _)
        ⟨by rw [R.hσ_last, heq2]; exact h2gtv,
         by rw [heq2, hσstar]; exact h23v,
         by rw [hσstar, heq1]; exact h31⟩
    -- Now p₀ ≤ i₃ < q
    have h3ltq : i₃.val < q := by omega
    by_cases h3PX : i₃ ∈ R.P_X
    · -- Case 4: i₃ ∈ P_X
      -- i₂ cannot be in P_X (P_X is decreasing in π)
      have h2notPX : i₂ ∉ R.P_X := fun h2PX => lt_asymm h23v (R.π_anti_on_PX h2PX h3PX h23)
      have h2ltq : i₂.val < q := lt_trans h23 h3ltq
      have heq2 := R.hagree i₂ h2ltq h2notPX
      by_cases h2p0 : R.p₀ ≤ i₂.val
      · -- Subcase 4a: i₂ ∈ B (p₀ < i₂ < i₃ < q, π i₂ < v)
        have hp0lt2 : R.p₀ < i₂.val := by
          by_contra hle; exact h2notPX ((Fin.ext (by dsimp only; omega) : i₂ = ⟨R.p₀, by omega⟩) ▸ R.hp₀_mem)
        have h2ltv : (π i₂).val < R.v.val := by
          by_contra hge
          have hne : π i₂ ≠ R.v := fun heq => by
            have := π.injective (heq.trans R.hπ_q.symm); have : i₂.val = q := congrArg Fin.val this; omega
          exact h2notPX ((R.hPX_spec i₂).mpr ⟨h2p0, h2ltq, lt_of_le_of_ne (not_lt.mp hge) hne.symm⟩)
        have h4ltv : (π i₄).val < R.v.val := lt_trans h42 h2ltv
        have h4ltq : i₄.val < q := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · have : i₄ = ⟨q, by omega⟩ := Fin.ext heq.symm
            rw [this, R.hπ_q] at h4ltv; exact lt_irrefl _ h4ltv
          · rw [R.hπ_T i₄ hgt] at h4ltv; exact lt_asymm h4ltv (R.hs_gt_v _)
        have h4notPX : i₄ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₄).mp h).2.2) h4ltv
        exact hkill_B h23 h34 ⟨hp0lt2, h2ltq, h2notPX, h2ltv⟩ ⟨h4ltq, h4notPX, h4ltv⟩ h3PX h42
      · -- Subcase 4b: i₁ < i₂ < p₀ ≤ i₃
        push Not at h2p0
        have h1notPX : i₁ ∉ R.P_X := fun h => by
          have := (R.hPX_spec i₁).mp h; change i₁.val < i₂.val at h12; omega
        have heq1 := R.hagree i₁ (lt_trans h12 h2ltq) h1notPX
        rcases (R.mem_PX_iff_exists i₃).mp h3PX with ⟨k₃, hk₃⟩
        -- Extract idx3 such that π i₃ = s idx3
        have hex3 : ∃ idx3 : Fin (R.a + r), π i₃ = R.s idx3 := by
          rw [← hk₃]
          by_cases hka : k₃.val < R.a - R.j
          · exact ⟨⟨k₃.val, by omega⟩, R.hπ_X_hi k₃ hka⟩
          · exact ⟨⟨k₃.val + r, by omega⟩, R.hπ_X_lo k₃ (by omega)⟩
        rcases hex3 with ⟨idx3, hπ3⟩
        rcases R.σ_mem_S_iff idx3 with ⟨pstar, hpstar_act, hσstar⟩
        have hpstar_ge : R.p₀ ≤ pstar.val := by
          rcases hpstar_act with hpx | hge
          · exact ((R.hPX_spec pstar).mp hpx).1
          · have := R.hp₀; omega
        by_cases h2ltv : (π i₂).val < R.v.val
        · -- i₄ ∈ B
          have h4ltv : (π i₄).val < R.v.val := lt_trans h42 h2ltv
          have h4ltq : i₄.val < q := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · have : i₄ = ⟨q, by omega⟩ := Fin.ext heq.symm
              rw [this, R.hπ_q] at h4ltv; exact lt_irrefl _ h4ltv
            · rw [R.hπ_T i₄ hgt] at h4ltv; exact lt_asymm h4ltv (R.hs_gt_v _)
          have h4notPX : i₄ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₄).mp h).2.2) h4ltv
          have heq4 := R.hagree i₄ h4ltq h4notPX
          by_cases hp4 : pstar < i₄
          · exact h4231 i₁.castSucc i₂.castSucc pstar.castSucc i₄.castSucc h12
              (by change i₂.val < pstar.val; omega) hp4
              ⟨by rw [heq4, heq2]; exact h42,
               by rw [heq2, hσstar, ← hπ3]; exact h23v,
               by rw [hσstar, ← hπ3, heq1]; exact h31⟩
          · have h4ltstar : i₄ < pstar := by
              rcases lt_or_eq_of_le (not_lt.mp hp4) with hlt | heq
              · exact hlt
              · exfalso; rw [heq] at heq4 h4ltv
                rw [hσstar] at heq4
                have : (R.s idx3).val = (π pstar).val := by
                  have := congrArg Fin.val heq4; simpa using this
                rw [← this] at h4ltv
                exact not_lt.mpr (le_of_lt (R.hs_gt_v idx3)) h4ltv
            have hp0lt4 : (⟨R.p₀, by omega⟩ : Fin n) < i₄ := by
              change R.p₀ < i₄.val; change i₃.val < i₄.val at h34; omega
            have h1ltp0 : σ i₁.castSucc < σ (⟨R.p₀, by omega⟩ : Fin n).castSucc := by
              rw [heq1]
              have hge := R.π_val_lt_σ_p₀
              have hne : π i₁ ≠ ⟨n - 1, by omega⟩ := fun heq => by
                have := π.injective (heq.trans R.π_p₀.symm)
                have : i₁.val = R.p₀ := congrArg Fin.val this; change i₁.val < i₂.val at h12; omega
              have hlt : (π i₁).val < n - 1 :=
                lt_of_le_of_ne (Nat.le_pred_of_lt (π i₁).isLt) (fun h => hne (Fin.ext h))
              change (π i₁).val < (σ (⟨R.p₀, by omega⟩ : Fin n).castSucc).val; omega
            exact h42513 i₁.castSucc i₂.castSucc (⟨R.p₀, by omega⟩ : Fin n).castSucc i₄.castSucc
              pstar.castSucc h12 (by change i₂.val < R.p₀; omega) hp0lt4 h4ltstar
              ⟨by rw [heq4, heq2]; exact h42,
               by rw [heq2, hσstar, ← hπ3]; exact h23v,
               by rw [hσstar, ← hπ3, heq1]; exact h31, h1ltp0⟩
        · have h2gtv : R.v < π i₂ := by
            have hne : π i₂ ≠ R.v := fun heq => by
              have := π.injective (heq.trans R.hπ_q.symm); have : i₂.val = q := congrArg Fin.val this; omega
            exact lt_of_le_of_ne (not_lt.mp h2ltv) hne.symm
          exact h4231 i₁.castSucc i₂.castSucc pstar.castSucc (Fin.last n) h12
            (by change i₂.val < pstar.val; omega) (Fin.castSucc_lt_last _)
            ⟨by rw [R.hσ_last, heq2]; exact h2gtv,
             by rw [heq2, hσstar, ← hπ3]; exact h23v,
             by rw [hσstar, ← hπ3, heq1]; exact h31⟩
    · -- Case 5: i₃ ∈ B (p₀ ≤ i₃ < q, i₃ ∉ P_X => π i₃ < v)
      have h3ltv : (π i₃).val < R.v.val := by
        by_contra hge
        have hne : π i₃ ≠ R.v := fun heq => by
          have := π.injective (heq.trans R.hπ_q.symm); have : i₃.val = q := congrArg Fin.val this; omega
        exact h3PX ((R.hPX_spec i₃).mpr ⟨h3p0, h3ltq, lt_of_le_of_ne (not_lt.mp hge) hne.symm⟩)
      have h2ltv : (π i₂).val < R.v.val := lt_trans h23v h3ltv
      have h4ltv : (π i₄).val < R.v.val := lt_trans h42 h2ltv
      have h2ltq : i₂.val < q := lt_trans h23 h3ltq
      have h1ltq : i₁.val < q := lt_trans h12 h2ltq
      have h4ltq : i₄.val < q := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have : i₄ = ⟨q, by omega⟩ := Fin.ext heq.symm
          rw [this, R.hπ_q] at h4ltv; exact lt_irrefl _ h4ltv
        · rw [R.hπ_T i₄ hgt] at h4ltv; exact lt_asymm h4ltv (R.hs_gt_v _)
      have h2notPX : i₂ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₂).mp h).2.2) h2ltv
      have h4notPX : i₄ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₄).mp h).2.2) h4ltv
      have heq2 := R.hagree i₂ h2ltq h2notPX
      have heq3 := R.hagree i₃ h3ltq h3PX
      have heq4 := R.hagree i₄ h4ltq h4notPX
      have hle1 := hπ_le_σ i₁ h1ltq
      exact h4231 i₁.castSucc i₂.castSucc i₃.castSucc i₄.castSucc h12 h23 h34
        ⟨by rw [heq4, heq2]; exact h42,
         by rw [heq2, heq3]; exact h23v,
         by rw [heq3]; exact Fin.lt_def.mpr (lt_of_lt_of_le h31 hle1)⟩
  -- 5. Av42513 π
  have h42513_π : Av42513 π := by
    intro i₁ i₂ i₃ i₄ i₅ h12 h23 h34 h45 ⟨h42, h25, h51, h13⟩
    -- Case 1: i₅ < p₀ (all 5 in L, untouched)
    by_cases h5p0 : i₅.val < R.p₀
    · have hnot : ∀ u : Fin n, u.val < R.p₀ → u ∉ R.P_X := fun u hu h => by
        have := (R.hPX_spec u).mp h; omega
      have h1lt : i₁.val < R.p₀ := lt_trans h12 (lt_trans h23 (lt_trans h34 (lt_trans h45 h5p0)))
      have h2lt : i₂.val < R.p₀ := lt_trans h23 (lt_trans h34 (lt_trans h45 h5p0))
      have h3lt : i₃.val < R.p₀ := lt_trans h34 (lt_trans h45 h5p0)
      have h4lt : i₄.val < R.p₀ := lt_trans h45 h5p0
      have heq1 := R.hagree i₁ (by have := R.hp₀; omega) (hnot i₁ h1lt)
      have heq2 := R.hagree i₂ (by have := R.hp₀; omega) (hnot i₂ h2lt)
      have heq3 := R.hagree i₃ (by have := R.hp₀; omega) (hnot i₃ h3lt)
      have heq4 := R.hagree i₄ (by have := R.hp₀; omega) (hnot i₄ h4lt)
      have heq5 := R.hagree i₅ (by have := R.hp₀; omega) (hnot i₅ h5p0)
      exact h42513 i₁.castSucc i₂.castSucc i₃.castSucc i₄.castSucc i₅.castSucc h12 h23 h34 h45
        ⟨by rw [heq4, heq2]; exact h42, by rw [heq2, heq5]; exact h25,
         by rw [heq5, heq1]; exact h51, by rw [heq1, heq3]; exact h13⟩
    push Not at h5p0
    -- Case 2: i₅ = q (π i₅ = v)
    by_cases h5q : i₅.val = q
    · have h5eq : i₅ = ⟨q, by omega⟩ := Fin.ext h5q
      rw [h5eq, R.hπ_q] at h25 h51
      have h4ltq : i₄.val < q := by rw [← h5q]; exact h45
      have h3ltq : i₃.val < q := lt_trans h34 h4ltq
      have h2ltq : i₂.val < q := lt_trans h23 h3ltq
      have h1ltq : i₁.val < q := lt_trans h12 h2ltq
      have h2notPX : i₂ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₂).mp h).2.2) h25
      have h4notPX : i₄ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₄).mp h).2.2) (lt_trans h42 h25)
      -- i₁ cannot be in P_X (else i₃ > i₁ has π i₃ > π i₁ > v so i₃ ∈ P_X, contradicting P_X decreasing!)
      have h1notPX : i₁ ∉ R.P_X := fun h1PX => by
        have h1ge := ((R.hPX_spec i₁).mp h1PX).1
        have h3PX : i₃ ∈ R.P_X := (R.hPX_spec i₃).mpr ⟨by change i₁.val < i₂.val at h12; change i₂.val < i₃.val at h23; omega, h3ltq, lt_trans h51 h13⟩
        exact lt_asymm h13 (R.π_anti_on_PX h1PX h3PX (lt_trans h12 h23))
      have heq1 := R.hagree i₁ h1ltq h1notPX
      have heq2 := R.hagree i₂ h2ltq h2notPX
      have heq4 := R.hagree i₄ h4ltq h4notPX
      have hle3 := hπ_le_σ i₃ h3ltq
      exact h42513 i₁.castSucc i₂.castSucc i₃.castSucc i₄.castSucc (Fin.last n)
        h12 h23 h34 (Fin.castSucc_lt_last _)
        ⟨by rw [heq4, heq2]; exact h42, by rw [heq2, R.hσ_last]; exact h25,
         by rw [R.hσ_last, heq1]; exact h51, by rw [heq1]; exact Fin.lt_def.mpr (lt_of_lt_of_le h13 hle3)⟩
    -- Case 3: i₅ ∈ P_X or i₅ ∈ T (shared handling! Both give π i₅ = s idx5 > v!)
    by_cases h5act : i₅ ∈ R.P_X ∨ q < i₅.val
    · have h5gtv : R.v < π i₅ := by
        rcases h5act with hpx | hT
        · exact ((R.hPX_spec i₅).mp hpx).2.2
        · rw [R.hπ_T i₅ hT]; exact R.hs_gt_v _
      have hex5 : ∃ idx5 : Fin (R.a + r), π i₅ = R.s idx5 := by
        rcases h5act with hpx | hT
        · rcases (R.mem_PX_iff_exists i₅).mp hpx with ⟨k₅, rfl⟩
          by_cases hka : k₅.val < R.a - R.j
          · exact ⟨⟨k₅.val, by omega⟩, R.hπ_X_hi k₅ hka⟩
          · exact ⟨⟨k₅.val + r, by omega⟩, R.hπ_X_lo k₅ (by omega)⟩
        · exact ⟨⟨R.a - R.j + (i₅.val - (n - r)), by omega⟩, R.hπ_T i₅ hT⟩
      rcases hex5 with ⟨idx5, hπ5⟩
      rcases R.σ_mem_S_iff idx5 with ⟨pstar, hpstar_act, hσstar⟩
      have hpstar_ge : R.p₀ ≤ pstar.val := by
        rcases hpstar_act with hpx | hge
        · exact ((R.hPX_spec pstar).mp hpx).1
        · have := R.hp₀; omega
      -- Show i₃ < q (i₃ cannot be q since π i₃ > v; cannot be in T since i₃ < i₄ < i₅ => π i₅ < π i₄!)
      have h3ltq : i₃.val < q := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have : i₃ = ⟨q, by omega⟩ := Fin.ext heq.symm
          rw [this, R.hπ_q] at h13; exact lt_asymm (lt_trans h5gtv (lt_trans h51 h13)) (lt_trans h5gtv (lt_trans h51 h13))
        · exact lt_asymm (lt_trans h42 h25) (R.π_anti_on_T (lt_trans hgt h34) h45)
      have h2ltq : i₂.val < q := lt_trans h23 h3ltq
      have h1ltq : i₁.val < q := lt_trans h12 h2ltq
      -- Show i₁ ∉ P_X (else i₃ ∈ P_X and π i₃ > π i₁ contradicts P_X decreasing!)
      have h1notPX : i₁ ∉ R.P_X := fun h1PX => by
        have h1ge := ((R.hPX_spec i₁).mp h1PX).1
        have h3PX : i₃ ∈ R.P_X := (R.hPX_spec i₃).mpr
          ⟨by change i₁.val < i₂.val at h12; change i₂.val < i₃.val at h23; omega, h3ltq,
           lt_trans h5gtv (lt_trans h51 h13)⟩
        exact lt_asymm h13 (R.π_anti_on_PX h1PX h3PX (lt_trans h12 h23))
      -- Show i₂ ∉ P_X (else i₃ ∈ P_X since π i₃ > π i₂ > v, contradicting P_X decreasing!)
      have h2notPX : i₂ ∉ R.P_X := fun h2PX => by
        have h2ge := ((R.hPX_spec i₂).mp h2PX).1
        have h3PX : i₃ ∈ R.P_X := (R.hPX_spec i₃).mpr
          ⟨by change i₂.val < i₃.val at h23; omega, h3ltq, lt_trans h5gtv (lt_trans h51 h13)⟩
        exact lt_asymm (lt_trans h25 (lt_trans h51 h13)) (R.π_anti_on_PX h2PX h3PX h23)
      have heq1 := R.hagree i₁ h1ltq h1notPX
      have heq2 := R.hagree i₂ h2ltq h2notPX
      have hle3 := hπ_le_σ i₃ h3ltq
      -- Split on whether π i₄ < v (so i₄ ∈ L ∪ B, untouched) vs v ≤ π i₄ (so v < π i₂ => i₂ < p₀!)
      by_cases h4ltv : (π i₄).val < R.v.val
      · have h4ltq : i₄.val < q := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · have : i₄ = ⟨q, by omega⟩ := Fin.ext heq.symm
            rw [this, R.hπ_q] at h4ltv; exact lt_irrefl _ h4ltv
          · rw [R.hπ_T i₄ hgt] at h4ltv; exact lt_asymm h4ltv (R.hs_gt_v _)
        have h4notPX : i₄ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₄).mp h).2.2) h4ltv
        have heq4 := R.hagree i₄ h4ltq h4notPX
        by_cases h4star : i₄ < pstar
        · exact h42513 i₁.castSucc i₂.castSucc i₃.castSucc i₄.castSucc pstar.castSucc
            h12 h23 h34 h4star
            ⟨by rw [heq4, heq2]; exact h42,
             by rw [heq2, hσstar, ← hπ5]; exact h25,
             by rw [hσstar, ← hπ5, heq1]; exact h51,
             by rw [heq1]; exact Fin.lt_def.mpr (lt_of_lt_of_le h13 hle3)⟩
        · have hpstar_lt4 : pstar < i₄ := by
            rcases lt_or_eq_of_le (not_lt.mp h4star) with hlt | heq
            · exact hlt
            · exfalso; rw [← heq] at heq4 h4ltv; rw [hσstar] at heq4
              have : (R.s idx5).val = (π pstar).val := by simpa using congrArg Fin.val heq4
              rw [← this] at h4ltv; exact not_lt.mpr (le_of_lt (R.hs_gt_v idx5)) h4ltv
          by_cases h2p0 : R.p₀ ≤ i₂.val
          · have hp0lt2 : R.p₀ < i₂.val := by
              by_contra hle; exact h2notPX ((Fin.ext (by dsimp only; omega) : i₂ = ⟨R.p₀, by omega⟩) ▸ R.hp₀_mem)
            have h2ltv : (π i₂).val < R.v.val := by
              by_contra hge
              have hne : π i₂ ≠ R.v := fun heq => by
                have := π.injective (heq.trans R.hπ_q.symm); have : i₂.val = q := congrArg Fin.val this; omega
              exact h2notPX ((R.hPX_spec i₂).mpr ⟨h2p0, h2ltq, lt_of_le_of_ne (not_lt.mp hge) hne.symm⟩)
            have h3PX : i₃ ∈ R.P_X := (R.hPX_spec i₃).mpr
              ⟨by change i₂.val < i₃.val at h23; omega, h3ltq, lt_trans h5gtv (lt_trans h51 h13)⟩
            exact hkill_B h23 h34 ⟨hp0lt2, h2ltq, h2notPX, h2ltv⟩ ⟨h4ltq, h4notPX, h4ltv⟩ h3PX h42
          · exact h4231 i₁.castSucc i₂.castSucc pstar.castSucc i₄.castSucc h12
              (by change i₂.val < pstar.val; omega) hpstar_lt4
              ⟨by rw [heq4, heq2]; exact h42,
               by rw [heq2, hσstar, ← hπ5]; exact h25,
               by rw [hσstar, ← hπ5, heq1]; exact h51⟩
      · -- v ≤ π i₄ < π i₂ => v < π i₂, so i₂ < p₀ (since i₂ < q and i₂ ∉ P_X)!
        have h2gtv : R.v < π i₂ := lt_of_le_of_lt (not_lt.mp h4ltv) h42
        have h2p0 : i₂.val < R.p₀ := by
          by_contra hge; exact h2notPX ((R.hPX_spec i₂).mpr ⟨not_lt.mp hge, h2ltq, h2gtv⟩)
        exact h4231 i₁.castSucc i₂.castSucc pstar.castSucc (Fin.last n) h12
          (by change i₂.val < pstar.val; omega) (Fin.castSucc_lt_last _)
          ⟨by rw [R.hσ_last, heq2]; exact h2gtv,
           by rw [heq2, hσstar, ← hπ5]; exact h25,
           by rw [hσstar, ← hπ5, heq1]; exact h51⟩
    · -- Case 4: i₅ ∈ B (p₀ ≤ i₅ < q, i₅ ∉ P_X => π i₅ < v)
      have h5ltq : i₅.val < q := by omega
      have h5notPX : i₅ ∉ R.P_X := fun h => h5act (Or.inl h)
      have h5ltv : (π i₅).val < R.v.val := by
        by_contra hge
        have hne : π i₅ ≠ R.v := fun heq => by
          have := π.injective (heq.trans R.hπ_q.symm); have : i₅.val = q := congrArg Fin.val this; omega
        exact h5notPX ((R.hPX_spec i₅).mpr ⟨h5p0, h5ltq, lt_of_le_of_ne (not_lt.mp hge) hne.symm⟩)
      have h4ltq : i₄.val < q := lt_trans h45 h5ltq
      have h3ltq : i₃.val < q := lt_trans h34 h4ltq
      have h2ltq : i₂.val < q := lt_trans h23 h3ltq
      have h1ltq : i₁.val < q := lt_trans h12 h2ltq
      have h2notPX : i₂ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₂).mp h).2.2) (lt_trans h25 h5ltv)
      have h4notPX : i₄ ∉ R.P_X := fun h => not_lt.mpr (le_of_lt ((R.hPX_spec i₄).mp h).2.2) (lt_trans (lt_trans h42 h25) h5ltv)
      have h1notPX : i₁ ∉ R.P_X := fun h1PX => by
        have h1ge := ((R.hPX_spec i₁).mp h1PX).1
        have h1gtv := ((R.hPX_spec i₁).mp h1PX).2.2
        have h3PX : i₃ ∈ R.P_X := (R.hPX_spec i₃).mpr
          ⟨by change i₁.val < i₂.val at h12; change i₂.val < i₃.val at h23; omega, h3ltq, lt_trans h1gtv h13⟩
        exact lt_asymm h13 (R.π_anti_on_PX h1PX h3PX (lt_trans h12 h23))
      have heq1 := R.hagree i₁ h1ltq h1notPX
      have heq2 := R.hagree i₂ h2ltq h2notPX
      have heq4 := R.hagree i₄ h4ltq h4notPX
      have heq5 := R.hagree i₅ h5ltq h5notPX
      have hle3 := hπ_le_σ i₃ h3ltq
      exact h42513 i₁.castSucc i₂.castSucc i₃.castSucc i₄.castSucc i₅.castSucc h12 h23 h34 h45
        ⟨by rw [heq4, heq2]; exact h42, by rw [heq2, heq5]; exact h25,
         by rw [heq5, heq1]; exact h51, by rw [heq1]; exact Fin.lt_def.mpr (lt_of_lt_of_le h13 hle3)⟩
  exact ⟨⟨⟨⟨⟨h4231_π, h42513_π⟩, hdec⟩, hsum_π⟩, by omega, hpos_max⟩, hnotdec⟩

/-! #### Construction of `Φ` (existence from `E n r`) and `Ψ` (existence from `P (n + 1) (r + 2)`) -/

private lemma exists_related_of_mem_E {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r + 2 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ E n r) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), Nonempty (Related n r hr1 hrn π σ) := by
  classical
  simp only [E, P, I, D, Av, Finset.mem_filter, Finset.mem_univ, true_and, IsAv] at hπ
  rcases hπ with ⟨⟨⟨⟨⟨h4231, h42513⟩, hdec⟩, hsum⟩, _, hpos_lt⟩, hnotdec⟩
  set q := n - r - 1 with hq_def
  set v : Fin n := π ⟨q, by omega⟩ with hv_def
  set p₀ : ℕ := (π.symm ⟨n - 1, by omega⟩).val with hp0_def
  have hπp0 : π ⟨p₀, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have : (⟨p₀, by omega⟩ : Fin n) = π.symm ⟨n - 1, by omega⟩ := Fin.ext rfl
    rw [this, π.apply_symm_apply]
  -- Show v < π (q + 1) (from ¬ DecTail π (r + 1) and DecTail π r)
  have hv_lt_q1 : v < π ⟨q + 1, by omega⟩ := by
    by_contra hnot
    apply hnotdec
    refine ⟨by omega, fun i j hi hij => ?_⟩
    by_cases hiq : i.val = q
    · have hieq : i = ⟨q, by omega⟩ := Fin.ext hiq
      rw [hieq]
      have hjge : q + 1 ≤ j.val := by change i.val < j.val at hij; omega
      have hq1lt : π ⟨q + 1, by omega⟩ < v := lt_of_le_of_ne (not_lt.mp hnot) (fun heq => by
        have := π.injective heq; have : q + 1 = q := congrArg Fin.val this; omega)
      rcases eq_or_lt_of_le hjge with heq | hgt
      · have : j = ⟨q + 1, by omega⟩ := Fin.ext heq.symm; rw [this]; exact hq1lt
      · exact lt_trans (hdec.2 ⟨q + 1, by omega⟩ j (by dsimp only; omega) hgt) hq1lt
    · exact hdec.2 i j (by omega) hij
  -- Show p₀ < q
  have hp0_lt_q : p₀ < q := by
    have hle : p₀ ≤ q := by omega
    by_contra hge
    have heq : p₀ = q := by omega
    have hvmax : v = ⟨n - 1, by omega⟩ := by
      rw [hv_def]; have : (⟨q, by omega⟩ : Fin n) = ⟨p₀, by omega⟩ := Fin.ext heq.symm
      rw [this, hπp0]
    rw [hvmax] at hv_lt_q1
    have := (π ⟨q + 1, by omega⟩).isLt
    change n - 1 < (π ⟨q + 1, by omega⟩).val at hv_lt_q1
    omega
  -- Lemma E1: ∀ p > q, v < π p
  have hE1 : ∀ p : Fin n, q < p.val → v < π p := by
    intro p hp
    rcases eq_or_lt_of_le (show q + 1 ≤ p.val by omega) with heq | hgt
    · have : p = ⟨q + 1, by omega⟩ := Fin.ext heq.symm; rw [this]; exact hv_lt_q1
    · by_contra hnot
      have hplt : π p < v := lt_of_le_of_ne (not_lt.mp hnot) (fun heq => by
        have := π.injective heq; have : p.val = q := congrArg Fin.val this; omega)
      have hq1ltmax : π ⟨q + 1, by omega⟩ < π ⟨p₀, by omega⟩ := by
        rw [hπp0]
        have hne : π ⟨q + 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ := fun heq => by
          have := π.injective (heq.trans hπp0.symm); have : q + 1 = p₀ := congrArg Fin.val this; omega
        exact fin_lt_max_of_ne (by omega) hne
      exact h4231 ⟨p₀, by omega⟩ ⟨q, by omega⟩ ⟨q + 1, by omega⟩ p
        hp0_lt_q (by change q < q + 1; omega) hgt ⟨hplt, hv_lt_q1, hq1ltmax⟩
  -- Define P_X
  let P_X : Finset (Fin n) := Finset.univ.filter (fun p : Fin n => p₀ ≤ p.val ∧ p.val < q ∧ v < π p)
  have hp0_mem : (⟨p₀, by omega⟩ : Fin n) ∈ P_X := by
    simp only [P_X, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨le_refl p₀, hp0_lt_q, ?_⟩
    rw [hπp0]
    exact lt_of_lt_of_le hv_lt_q1 (Nat.le_pred_of_lt (π ⟨q + 1, by omega⟩).isLt)
  set a := P_X.card with ha_def
  have ha_pos : 1 ≤ a := Finset.one_le_card.mpr ⟨⟨p₀, by omega⟩, hp0_mem⟩
  let posX : Fin a ↪o Fin n := P_X.orderEmbOfFin rfl
  -- Lemma E2: π is strictly decreasing on P_X!
  have hE2 : ∀ p₁ p₂ : Fin n, p₁ ∈ P_X → p₂ ∈ P_X → p₁ < p₂ → π p₂ < π p₁ := by
    intro p₁ p₂ hp₁ hp₂ h12
    simp only [P_X, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    by_cases h1p0 : p₁.val = p₀
    · have : p₁ = ⟨p₀, by omega⟩ := Fin.ext h1p0
      rw [this, hπp0]
      have hne : π p₂ ≠ ⟨n - 1, by omega⟩ := fun heq => by
        have := π.injective (heq.trans hπp0.symm); have : p₂.val = p₀ := congrArg Fin.val this
        change p₁.val < p₂.val at h12; omega
      exact fin_lt_max_of_ne (by omega) hne
    · by_contra hnot
      have hlt : π p₁ < π p₂ := lt_of_le_of_ne (not_lt.mp hnot) (fun heq => by
        have := π.injective heq; exact ne_of_lt h12 this)
      have h2ltmax : π p₂ < π ⟨p₀, by omega⟩ := by
        rw [hπp0]
        have hne : π p₂ ≠ ⟨n - 1, by omega⟩ := fun heq => by
          have := π.injective (heq.trans hπp0.symm); have : p₂.val = p₀ := congrArg Fin.val this
          change p₁.val < p₂.val at h12; omega
        exact fin_lt_max_of_ne (by omega) hne
      exact h4231 ⟨p₀, by omega⟩ p₁ p₂ ⟨q, by omega⟩ (by change p₀ < p₁.val; omega) h12 hp₂.2.1
        ⟨hp₁.2.2, hlt, h2ltmax⟩
  -- Lemma E3: X and T do not interleave!
  have hE3 : ∀ p : Fin n, p ∈ P_X → ∀ t : Fin n, q < t.val → π p < π ⟨q + 1, by omega⟩ → π p < π t := by
    intro p hp t ht hlt
    rcases eq_or_lt_of_le (show q + 1 ≤ t.val by omega) with heq | hgt
    · have : t = ⟨q + 1, by omega⟩ := Fin.ext heq.symm; rw [this]; exact hlt
    · by_contra hnot
      have htlt : π t < π p := lt_of_le_of_ne (not_lt.mp hnot) (fun heq => by
        have htp := π.injective heq; have h1 := (Finset.mem_filter.mp hp).2.2.1
        have : t.val = p.val := congrArg Fin.val htp; omega)
      have hpne0 : p.val ≠ p₀ := fun heq => by
        have : p = ⟨p₀, by omega⟩ := Fin.ext heq
        rw [this, hπp0] at hlt
        exact not_lt.mpr (Nat.le_pred_of_lt (π ⟨q + 1, by omega⟩).isLt) hlt
      have hpge := (Finset.mem_filter.mp hp).2.1
      have hq1ltmax : π ⟨q + 1, by omega⟩ < π ⟨p₀, by omega⟩ := by
        rw [hπp0]
        have hne : π ⟨q + 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ := fun heq => by
          have := π.injective (heq.trans hπp0.symm); have : q + 1 = p₀ := congrArg Fin.val this; omega
        exact fin_lt_max_of_ne (by omega) hne
      exact h4231 ⟨p₀, by omega⟩ p ⟨q + 1, by omega⟩ t (by change p₀ < p.val; omega)
        (by change p.val < q + 1; have := (Finset.mem_filter.mp hp).2.2.1; omega) hgt
        ⟨htlt, hlt, hq1ltmax⟩
  -- Define j = #{k : Fin a | π (posX k) < π (q + 1)}
  let jSet : Finset (Fin a) := Finset.univ.filter (fun k : Fin a => π (posX k) < π ⟨q + 1, by omega⟩)
  set j := jSet.card with hj_def
  -- posX 0 = p₀, and π p₀ = n - 1 > π (q + 1), so 0 ∉ jSet, hence j < a!
  have hposX0 : posX ⟨0, ha_pos⟩ = ⟨p₀, by omega⟩ := by
    have hmem : posX ⟨0, ha_pos⟩ ∈ P_X := Finset.orderEmbOfFin_mem P_X rfl _
    have hge : p₀ ≤ (posX ⟨0, ha_pos⟩).val := (Finset.mem_filter.mp hmem).2.1
    have hrange : (⟨p₀, by omega⟩ : Fin n) ∈ Set.range posX := by
      rw [Finset.range_orderEmbOfFin]; exact hp0_mem
    rcases hrange with ⟨k, hk⟩
    have hle : posX ⟨0, ha_pos⟩ ≤ posX k := posX.monotone (Nat.zero_le _)
    rw [hk] at hle; exact Fin.ext (le_antisymm hle hge)
  have hj_lt : j < a := by
    have h0not : (⟨0, ha_pos⟩ : Fin a) ∉ jSet := by
      simp only [jSet, Finset.mem_filter, Finset.mem_univ, true_and, hposX0, hπp0, not_lt]
      exact Nat.le_pred_of_lt (π ⟨q + 1, by omega⟩).isLt
    have hssub : jSet ⊂ Finset.univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
      ⟨⟨0, ha_pos⟩, Finset.mem_univ _, h0not⟩
    have := Finset.card_lt_card hssub
    simpa [Fintype.card_fin] using this
  -- Since π ∘ posX is strictly decreasing, jSet is EXACTLY {k | a - j ≤ k.val}!
  have hjSet_eq : jSet = Finset.univ.filter (fun k : Fin a => a - j ≤ k.val) := by
    -- Wait: jSet is an upper set of Fin a (if k₁ ∈ jSet and k₁ ≤ k₂ then k₂ ∈ jSet)!
    have hup : ∀ k₁ k₂ : Fin a, k₁ ∈ jSet → k₁ ≤ k₂ → k₂ ∈ jSet := by
      intro k₁ k₂ hk1 h12
      simp only [jSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 ⊢
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact hk1
      · exact lt_trans (hE2 (posX k₁) (posX k₂) (Finset.orderEmbOfFin_mem P_X rfl k₁)
          (Finset.orderEmbOfFin_mem P_X rfl k₂) (posX.lt_iff_lt.mpr hlt)) hk1
    let upper : Finset (Fin a) := Finset.univ.filter (fun k : Fin a => a - j ≤ k.val)
    have hup_card : upper.card = j := by
      have hbij : upper = (Finset.range j).attach.image
          (fun m => ⟨a - j + m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
        ext k
        simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k.val - (a - j), by omega, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨m, hm, rfl⟩; dsimp only; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro x y hxy; exact Subtype.ext (by have := Fin.mk.inj hxy; omega)
    -- Show jSet ⊆ upper (else some k < a - j is in jSet, then all ≥ k are in jSet, giving ≥ j + 1 elements!)
    have hsub : jSet ⊆ upper := by
      intro k hk
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hlt
      push Not at hlt
      have hge_sub : Finset.univ.filter (fun x : Fin a => k.val ≤ x.val) ⊆ jSet :=
        fun x hx => hup k x hk (Finset.mem_filter.mp hx).2
      have hcard_ge : (Finset.univ.filter (fun x : Fin a => k.val ≤ x.val)).card = a - k.val := by
        have hbij : Finset.univ.filter (fun x : Fin a => k.val ≤ x.val) =
            (Finset.range (a - k.val)).attach.image
              (fun m => ⟨k.val + m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hx; exact ⟨x.val - k.val, by omega, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨m, hm, rfl⟩; dsimp only; omega
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro x y hxy; exact Subtype.ext (by have := Fin.mk.inj hxy; omega)
      have := Finset.card_le_card hge_sub
      rw [hcard_ge] at this
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hup_card])
  -- Define S_set and s directly from π!
  let T_pos : Finset (Fin n) := Finset.univ.filter (fun p : Fin n => q < p.val)
  have hdisj_XT : Disjoint P_X T_pos := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2.2.1
    have := (Finset.mem_filter.mp h2).2
    omega
  have hT_card : T_pos.card = r := by
    have hbij : T_pos = (Finset.range r).attach.image
        (fun m => ⟨q + 1 + m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
      ext p
      simp only [T_pos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hp; exact ⟨p.val - (q + 1), by omega, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨m, hm, rfl⟩; dsimp only; omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; exact Subtype.ext (by have := Fin.mk.inj hxy; omega)
  let S_set : Finset (Fin n) := (P_X ∪ T_pos).image π
  have hS_card : S_set.card = a + r := by
    rw [Finset.card_image_of_injective _ π.injective, Finset.card_union_of_disjoint hdisj_XT, hT_card]
  -- Define s : Fin (a + r) → Fin n explicitly in decreasing order!
  let s : Fin (a + r) → Fin n := fun i =>
    if h1 : i.val < a - j then π (posX ⟨i.val, by omega⟩)
    else if h2 : i.val < a - j + r then π ⟨n - r + (i.val - (a - j)), by omega⟩
    else π (posX ⟨i.val - r, by omega⟩)
  -- Helper: k < a - j => π (q + 1) < π (posX k), and a - j ≤ k => π (posX k) < π (q + 1)
  have hhi_gt : ∀ k : Fin a, k.val < a - j → π ⟨q + 1, by omega⟩ < π (posX k) := by
    intro k hk
    have hnot : k ∉ jSet := by rw [hjSet_eq]; simp; omega
    simp only [jSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact lt_of_le_of_ne hnot (fun heq => by
      have := π.injective heq
      have hlt : (posX k).val < q := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem P_X rfl k)).2.2.1
      have : q + 1 = (posX k).val := congrArg Fin.val this; omega)
  have hlo_lt : ∀ k : Fin a, a - j ≤ k.val → π (posX k) < π ⟨q + 1, by omega⟩ := by
    intro k hk
    have hmem : k ∈ jSet := by
      rw [hjSet_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk
    exact (Finset.mem_filter.mp hmem).2
  have hs_anti : StrictAnti s := by
    intro i₁ i₂ h12
    change i₁.val < i₂.val at h12
    by_cases a1 : i₁.val < a - j
    · by_cases a2 : i₂.val < a - j
      · simp only [s, dif_pos a1, dif_pos a2]
        exact hE2 _ _ (Finset.orderEmbOfFin_mem P_X rfl _) (Finset.orderEmbOfFin_mem P_X rfl _)
          (posX.lt_iff_lt.mpr h12)
      · by_cases b2 : i₂.val < a - j + r
        · simp only [s, dif_pos a1, dif_neg a2, dif_pos b2]
          have hq1 := hhi_gt ⟨i₁.val, by omega⟩ a1
          rcases eq_or_lt_of_le (show q + 1 ≤ n - r + (i₂.val - (a - j)) by omega) with heq | hgt
          · have : (⟨n - r + (i₂.val - (a - j)), by omega⟩ : Fin n) = ⟨q + 1, by omega⟩ := Fin.ext heq.symm
            rw [this]; exact hq1
          · exact lt_trans (hdec.2 ⟨q + 1, by omega⟩ _ (by dsimp only; omega) hgt) hq1
        · simp only [s, dif_pos a1, dif_neg a2, dif_neg b2]
          exact hE2 _ _ (Finset.orderEmbOfFin_mem P_X rfl _) (Finset.orderEmbOfFin_mem P_X rfl _)
            (posX.lt_iff_lt.mpr (by change i₁.val < i₂.val - r; omega))
    · by_cases b1 : i₁.val < a - j + r
      · by_cases b2 : i₂.val < a - j + r
        · have a2 : ¬ i₂.val < a - j := by omega
          simp only [s, dif_neg a1, dif_pos b1, dif_neg a2, dif_pos b2]
          exact hdec.2 _ _ (by dsimp only; omega) (by change n - r + (i₁.val - (a - j)) < n - r + (i₂.val - (a - j)); omega)
        · have a2 : ¬ i₂.val < a - j := by omega
          simp only [s, dif_neg a1, dif_pos b1, dif_neg a2, dif_neg b2]
          exact hE3 _ (Finset.orderEmbOfFin_mem P_X rfl _) _ (by dsimp only; omega)
            (hlo_lt ⟨i₂.val - r, by omega⟩ (by dsimp only; omega))
      · have a2 : ¬ i₂.val < a - j := by omega
        have b2 : ¬ i₂.val < a - j + r := by omega
        simp only [s, dif_neg a1, dif_neg b1, dif_neg a2, dif_neg b2]
        exact hE2 _ _ (Finset.orderEmbOfFin_mem P_X rfl _) (Finset.orderEmbOfFin_mem P_X rfl _)
          (posX.lt_iff_lt.mpr (by change i₁.val - r < i₂.val - r; omega))
  have hs_mem : ∀ i : Fin (a + r), s i ∈ S_set := by
    intro i
    simp only [S_set, Finset.mem_image, Finset.mem_union]
    by_cases h1 : i.val < a - j
    · simp only [s, dif_pos h1]
      exact ⟨posX ⟨i.val, by omega⟩, Or.inl (Finset.orderEmbOfFin_mem P_X rfl _), rfl⟩
    · by_cases h2 : i.val < a - j + r
      · simp only [s, dif_neg h1, dif_pos h2]
        exact ⟨⟨n - r + (i.val - (a - j)), by omega⟩, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩), rfl⟩
      · simp only [s, dif_neg h1, dif_neg h2]
        exact ⟨posX ⟨i.val - r, by omega⟩, Or.inl (Finset.orderEmbOfFin_mem P_X rfl _), rfl⟩
  have hs_gt_v : ∀ i : Fin (a + r), v < s i := by
    intro i
    by_cases h1 : i.val < a - j
    · simp only [s, dif_pos h1]
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem P_X rfl _)).2.2.2
    · by_cases h2 : i.val < a - j + r
      · simp only [s, dif_neg h1, dif_pos h2]; exact hE1 _ (by dsimp only; omega)
      · simp only [s, dif_neg h1, dif_neg h2]
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem P_X rfl _)).2.2.2
  have hs_zero : s ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
    simp only [s, dif_pos (by omega : 0 < a - j), hposX0, hπp0]
  -- Define σFun : Fin (n + 1) → Fin (n + 1)
  have hPX_idx : ∀ p : Fin n, p ∈ P_X → ∃ k : Fin a, posX k = p := fun p hp => by
    have : p ∈ Set.range posX := by rw [Finset.range_orderEmbOfFin]; exact hp
    exact this
  have hPX_choose : ∀ (k : Fin a) (hmem : posX k ∈ P_X), (hPX_idx (posX k) hmem).choose = k :=
    fun k hmem => posX.injective (hPX_idx (posX k) hmem).choose_spec
  let fX : Fin a → Fin (n + 1) := fun k =>
    if hkj : k.val < j then (s ⟨k.val, by omega⟩).castSucc
    else if hkeq : k.val = j then Fin.last n
    else (s ⟨k.val - 1, by omega⟩).castSucc
  let σFun : Fin (n + 1) → Fin (n + 1) := fun i =>
    if hin : i.val = n then v.castSucc
    else
      let p : Fin n := ⟨i.val, by have := i.isLt; omega⟩
      if hq : q ≤ p.val then (s ⟨a - 1 + (p.val - q), by omega⟩).castSucc
      else if hpx : p ∈ P_X then fX (hPX_idx p hpx).choose
      else (π p).castSucc
  -- Prove σFun is injective!
  have hσ_s_mem : ∀ x : Fin (n + 1), ∀ p : Fin n, p.val < q → p ∉ P_X → π p ∉ S_set := by
    intro _ p hpq hnpx hmem
    simp only [S_set, Finset.mem_image, Finset.mem_union] at hmem
    rcases hmem with ⟨u, hu | hu, heq⟩
    · have := π.injective heq; subst this; exact hnpx hu
    · have := π.injective heq; subst this; have := (Finset.mem_filter.mp hu).2; omega
  have hv_not_S : v ∉ S_set := by
    intro hmem
    simp only [S_set, Finset.mem_image, Finset.mem_union] at hmem
    rcases hmem with ⟨u, hu | hu, heq⟩
    · have huq := π.injective (heq.trans hv_def); subst huq
      have hlt := (Finset.mem_filter.mp hu).2.2.1; dsimp only at hlt; omega
    · have huq := π.injective (heq.trans hv_def); subst huq
      have hgt := (Finset.mem_filter.mp hu).2; dsimp only at hgt; omega
  have hσ_inj : Function.Injective σFun := by
    have hnot_v_of_out : ∀ p : Fin n, p.val < q → π p ≠ v := fun p hp heq => by
      have := π.injective (heq.trans hv_def); have : p.val = q := congrArg Fin.val this; omega
    have hs_ne_last : ∀ idx : Fin (a + r), (s idx).castSucc ≠ Fin.last n := fun idx =>
      Fin.castSucc_ne_last _
    have hs_ne_v : ∀ idx : Fin (a + r), s idx ≠ v := fun idx => ne_of_gt (hs_gt_v idx)
    -- Clean value classification lemma for σFun
    let clsX : Fin a → Option (Fin (a + r)) := fun k =>
      if hkj : k.val < j then some ⟨k.val, by omega⟩
      else if hkeq : k.val = j then none
      else some ⟨k.val - 1, by omega⟩
    let cls : Fin (n + 1) → Option (Fin (a + r)) := fun i =>
      if hin : i.val = n then none
      else
        let p : Fin n := ⟨i.val, by have := i.isLt; omega⟩
        if hq : q ≤ p.val then some ⟨a - 1 + (p.val - q), by omega⟩
        else if hpx : p ∈ P_X then clsX (hPX_idx p hpx).choose
        else none
    have hcls_eq : ∀ i : Fin (n + 1), ∀ idx : Fin (a + r), cls i = some idx → σFun i = (s idx).castSucc := by
      intro i idx h
      by_cases hin : i.val = n
      · simp only [cls, dif_pos hin] at h; cases h
      · simp only [cls, σFun, dif_neg hin] at h ⊢
        by_cases hq : q ≤ i.val
        · simp only [dif_pos hq, Option.some.injEq] at h ⊢; rw [h]
        · simp only [dif_neg hq] at h ⊢
          by_cases hpx : (⟨i.val, by have := i.isLt; omega⟩ : Fin n) ∈ P_X
          · simp only [dif_pos hpx] at h ⊢
            generalize (hPX_idx ⟨i.val, by have := i.isLt; omega⟩ hpx).choose = k at h ⊢
            simp only [clsX, fX] at h ⊢
            by_cases hkj : k.val < j
            · simp only [dif_pos hkj, Option.some.injEq] at h ⊢; rw [h]
            · simp only [dif_neg hkj] at h ⊢
              by_cases hkeq : k.val = j
              · simp only [dif_pos hkeq] at h; cases h
              · simp only [dif_neg hkeq, Option.some.injEq] at h ⊢; rw [h]
          · simp only [dif_neg hpx] at h; cases h
    have hcls_inj : ∀ i₁ i₂ idx, cls i₁ = some idx → cls i₂ = some idx → i₁ = i₂ := by
      intro i₁ i₂ idx h1 h2
      by_cases hin1 : i₁.val = n
      · simp only [cls, dif_pos hin1] at h1; cases h1
      by_cases hin2 : i₂.val = n
      · simp only [cls, dif_pos hin2] at h2; cases h2
      simp only [cls, dif_neg hin1] at h1
      simp only [cls, dif_neg hin2] at h2
      by_cases hq1 : q ≤ i₁.val <;> by_cases hq2 : q ≤ i₂.val
      · simp only [dif_pos hq1, Option.some.injEq] at h1
        simp only [dif_pos hq2, Option.some.injEq] at h2
        have hv1 : a - 1 + (i₁.val - q) = idx.val := congrArg Fin.val h1
        have hv2 : a - 1 + (i₂.val - q) = idx.val := congrArg Fin.val h2
        exact Fin.ext (by omega)
      · simp only [dif_pos hq1, Option.some.injEq] at h1
        simp only [dif_neg hq2] at h2
        by_cases hpx2 : (⟨i₂.val, by have := i₂.isLt; omega⟩ : Fin n) ∈ P_X
        · simp only [dif_pos hpx2] at h2
          generalize (hPX_idx ⟨i₂.val, by have := i₂.isLt; omega⟩ hpx2).choose = k₂ at h2
          simp only [clsX] at h2
          by_cases hkj2 : k₂.val < j
          · simp only [dif_pos hkj2, Option.some.injEq] at h2
            have hv1 : a - 1 + (i₁.val - q) = idx.val := congrArg Fin.val h1
            have hv2 : k₂.val = idx.val := congrArg Fin.val h2; omega
          · by_cases hkeq2 : k₂.val = j
            · simp only [dif_neg hkj2, dif_pos hkeq2] at h2; cases h2
            · simp only [dif_neg hkj2, dif_neg hkeq2, Option.some.injEq] at h2
              have hv1 : a - 1 + (i₁.val - q) = idx.val := congrArg Fin.val h1
              have hv2 : k₂.val - 1 = idx.val := congrArg Fin.val h2; have := k₂.isLt; omega
        · simp only [dif_neg hpx2] at h2; cases h2
      · simp only [dif_pos hq2, Option.some.injEq] at h2
        simp only [dif_neg hq1] at h1
        by_cases hpx1 : (⟨i₁.val, by have := i₁.isLt; omega⟩ : Fin n) ∈ P_X
        · simp only [dif_pos hpx1] at h1
          generalize (hPX_idx ⟨i₁.val, by have := i₁.isLt; omega⟩ hpx1).choose = k₁ at h1
          simp only [clsX] at h1
          by_cases hkj1 : k₁.val < j
          · simp only [dif_pos hkj1, Option.some.injEq] at h1
            have hv1 : k₁.val = idx.val := congrArg Fin.val h1
            have hv2 : a - 1 + (i₂.val - q) = idx.val := congrArg Fin.val h2; omega
          · by_cases hkeq1 : k₁.val = j
            · simp only [dif_neg hkj1, dif_pos hkeq1] at h1; cases h1
            · simp only [dif_neg hkj1, dif_neg hkeq1, Option.some.injEq] at h1
              have hv1 : k₁.val - 1 = idx.val := congrArg Fin.val h1
              have hv2 : a - 1 + (i₂.val - q) = idx.val := congrArg Fin.val h2; have := k₁.isLt; omega
        · simp only [dif_neg hpx1] at h1; cases h1
      · simp only [dif_neg hq1] at h1
        simp only [dif_neg hq2] at h2
        by_cases hpx1 : (⟨i₁.val, by have := i₁.isLt; omega⟩ : Fin n) ∈ P_X
        · by_cases hpx2 : (⟨i₂.val, by have := i₂.isLt; omega⟩ : Fin n) ∈ P_X
          · simp only [dif_pos hpx1] at h1
            simp only [dif_pos hpx2] at h2
            have hk1_eq := (hPX_idx ⟨i₁.val, by have := i₁.isLt; omega⟩ hpx1).choose_spec
            have hk2_eq := (hPX_idx ⟨i₂.val, by have := i₂.isLt; omega⟩ hpx2).choose_spec
            generalize (hPX_idx ⟨i₁.val, by have := i₁.isLt; omega⟩ hpx1).choose = k₁ at h1 hk1_eq
            generalize (hPX_idx ⟨i₂.val, by have := i₂.isLt; omega⟩ hpx2).choose = k₂ at h2 hk2_eq
            simp only [clsX] at h1 h2
            have hk12 : k₁ = k₂ := by
              by_cases h1lt : k₁.val < j <;> by_cases h2lt : k₂.val < j
              · simp only [dif_pos h1lt, Option.some.injEq] at h1
                simp only [dif_pos h2lt, Option.some.injEq] at h2
                have hv1 : k₁.val = idx.val := congrArg Fin.val h1
                have hv2 : k₂.val = idx.val := congrArg Fin.val h2
                exact Fin.ext (by omega)
              · by_cases h2eq : k₂.val = j
                · simp only [dif_neg h2lt, dif_pos h2eq] at h2; cases h2
                · simp only [dif_pos h1lt, Option.some.injEq] at h1
                  simp only [dif_neg h2lt, dif_neg h2eq, Option.some.injEq] at h2
                  have hv1 : k₁.val = idx.val := congrArg Fin.val h1
                  have hv2 : k₂.val - 1 = idx.val := congrArg Fin.val h2; omega
              · by_cases h1eq : k₁.val = j
                · simp only [dif_neg h1lt, dif_pos h1eq] at h1; cases h1
                · simp only [dif_neg h1lt, dif_neg h1eq, Option.some.injEq] at h1
                  simp only [dif_pos h2lt, Option.some.injEq] at h2
                  have hv1 : k₁.val - 1 = idx.val := congrArg Fin.val h1
                  have hv2 : k₂.val = idx.val := congrArg Fin.val h2; omega
              · by_cases h1eq : k₁.val = j
                · simp only [dif_neg h1lt, dif_pos h1eq] at h1; cases h1
                by_cases h2eq : k₂.val = j
                · simp only [dif_neg h2lt, dif_pos h2eq] at h2; cases h2
                simp only [dif_neg h1lt, dif_neg h1eq, Option.some.injEq] at h1
                simp only [dif_neg h2lt, dif_neg h2eq, Option.some.injEq] at h2
                have hv1 : k₁.val - 1 = idx.val := congrArg Fin.val h1
                have hv2 : k₂.val - 1 = idx.val := congrArg Fin.val h2
                exact Fin.ext (by omega)
            have hp12 : (⟨i₁.val, by have := i₁.isLt; omega⟩ : Fin n) = ⟨i₂.val, by have := i₂.isLt; omega⟩ := by
              rw [← hk1_eq, ← hk2_eq, hk12]
            exact Fin.ext (Fin.mk.inj hp12)
          · simp only [dif_neg hpx2] at h2; cases h2
        · simp only [dif_neg hpx1] at h1; cases h1
    have hnone_val : ∀ i : Fin (n + 1), cls i = none →
        (i.val = n ∧ σFun i = v.castSucc) ∨
        (∃ h : i.val < n, (⟨i.val, h⟩ : Fin n) = posX ⟨j, hj_lt⟩ ∧ σFun i = Fin.last n) ∨
        (∃ h : i.val < n, i.val < q ∧ (⟨i.val, h⟩ : Fin n) ∉ P_X ∧ σFun i = (π ⟨i.val, h⟩).castSucc) := by
      intro i hi
      by_cases hin : i.val = n
      · left; exact ⟨hin, by simp [σFun, dif_pos hin]⟩
      · have hilt : i.val < n := by have := i.isLt; omega
        simp only [cls, dif_neg hin] at hi
        by_cases hq : q ≤ i.val
        · simp only [dif_pos hq] at hi; cases hi
        · simp only [dif_neg hq] at hi
          by_cases hpx : (⟨i.val, hilt⟩ : Fin n) ∈ P_X
          · simp only [dif_pos hpx] at hi
            have hk_eq := (hPX_idx ⟨i.val, hilt⟩ hpx).choose_spec
            generalize hk_def : (hPX_idx ⟨i.val, hilt⟩ hpx).choose = k at hi hk_eq
            simp only [clsX] at hi
            by_cases hkj : k.val < j
            · simp only [dif_pos hkj] at hi; cases hi
            · by_cases hkeq : k.val = j
              · right; left
                refine ⟨hilt, ?_, ?_⟩
                · rw [← hk_eq]; congr 1; exact Fin.ext hkeq
                · simp only [σFun, dif_neg hin, dif_neg hq, dif_pos hpx, hk_def, fX, dif_neg hkj, dif_pos hkeq]
              · simp only [dif_neg hkj, dif_neg hkeq] at hi; cases hi
          · right; right
            refine ⟨hilt, by omega, hpx, ?_⟩
            simp only [σFun, dif_neg hin, dif_neg hq, dif_neg hpx]
    intro i₁ i₂ heq
    cases hc1 : cls i₁ with
    | some idx1 =>
      cases hc2 : cls i₂ with
      | some idx2 =>
        rw [hcls_eq i₁ idx1 hc1, hcls_eq i₂ idx2 hc2] at heq
        have hs12 : s idx1 = s idx2 := Fin.castSucc_injective n heq
        have hidx : idx1 = idx2 := hs_anti.injective hs12
        subst hidx; exact hcls_inj i₁ i₂ idx1 hc1 hc2
      | none =>
        rw [hcls_eq i₁ idx1 hc1] at heq
        rcases hnone_val i₂ hc2 with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨h2lt, h2q, h2npx, h2⟩
        · rw [h2] at heq; exact absurd (Fin.castSucc_injective n heq) (hs_ne_v idx1)
        · rw [h2] at heq; exact absurd heq (hs_ne_last idx1)
        · rw [h2] at heq
          have : π ⟨i₂.val, h2lt⟩ = s idx1 := (Fin.castSucc_injective n heq).symm
          exact absurd (this ▸ hs_mem idx1) (hσ_s_mem i₂ ⟨i₂.val, h2lt⟩ h2q h2npx)
    | none =>
      cases hc2 : cls i₂ with
      | some idx2 =>
        rw [hcls_eq i₂ idx2 hc2] at heq
        rcases hnone_val i₁ hc1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨h1lt, h1q, h1npx, h1⟩
        · rw [h1] at heq; exact absurd (Fin.castSucc_injective n heq).symm (hs_ne_v idx2)
        · rw [h1] at heq; exact absurd heq.symm (hs_ne_last idx2)
        · rw [h1] at heq
          have : π ⟨i₁.val, h1lt⟩ = s idx2 := Fin.castSucc_injective n heq
          exact absurd (this ▸ hs_mem idx2) (hσ_s_mem i₁ ⟨i₁.val, h1lt⟩ h1q h1npx)
      | none =>
        rcases hnone_val i₁ hc1 with ⟨h1n, h1⟩ | ⟨h1lt, h1eq, h1⟩ | ⟨h1lt, h1q, h1npx, h1⟩ <;>
        rcases hnone_val i₂ hc2 with ⟨h2n, h2⟩ | ⟨h2lt, h2eq, h2⟩ | ⟨h2lt, h2q, h2npx, h2⟩
        · exact Fin.ext (h1n.trans h2n.symm)
        · rw [h1, h2] at heq; exact absurd heq (Fin.castSucc_ne_last v)
        · rw [h1, h2] at heq; exact absurd (Fin.castSucc_injective n heq).symm (hnot_v_of_out _ h2q)
        · rw [h1, h2] at heq; exact absurd heq.symm (Fin.castSucc_ne_last v)
        · exact Fin.ext (by have := congrArg Fin.val (h1eq.trans h2eq.symm); exact this)
        · rw [h1, h2] at heq; exact absurd heq.symm (Fin.castSucc_ne_last _)
        · rw [h1, h2] at heq; exact absurd (Fin.castSucc_injective n heq) (hnot_v_of_out _ h1q)
        · rw [h1, h2] at heq; exact absurd heq (Fin.castSucc_ne_last _)
        · rw [h1, h2] at heq
          have h12 : (⟨i₁.val, h1lt⟩ : Fin n) = ⟨i₂.val, h2lt⟩ :=
            π.injective (Fin.castSucc_injective n heq)
          exact Fin.ext (Fin.mk.inj h12)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_apply : ∀ i : Fin (n + 1), σ i = σFun i := fun _ => rfl
  -- Verify Related n r hr1 hrn π σ!
  refine ⟨σ, ⟨{
    p₀ := p₀
    hp₀ := hp0_lt_q
    v := v
    P_X := P_X
    a := a
    ha_eq := rfl
    ha_pos := ha_pos
    hPX_spec := fun p => by simp [P_X, hq_def]
    hPX_spec_σ := fun p => by
      constructor
      · intro hp
        have hspec := (Finset.mem_filter.mp hp).2
        refine ⟨hspec.1, hspec.2.1, ?_⟩
        rw [hσ_apply]
        have hne : p.castSucc.val ≠ n := ne_of_lt p.isLt
        have hnq : ¬ q ≤ p.val := not_le.mpr hspec.2.1
        simp only [σFun, dif_neg hne, Fin.val_castSucc, dif_neg hnq, dif_pos hp]
        generalize (hPX_idx p hp).choose = k
        simp only [fX]
        by_cases hkj : k.val < j
        · simp only [dif_pos hkj, Fin.val_castSucc]; exact hs_gt_v _
        · by_cases hkeq : k.val = j
          · simp only [dif_neg hkj, dif_pos hkeq, Fin.val_last]; exact v.isLt
          · simp only [dif_neg hkj, dif_neg hkeq, Fin.val_castSucc]; exact hs_gt_v _
      · intro ⟨hp0, hpq, hgt⟩
        by_contra hnpx
        rw [hσ_apply] at hgt
        have hne : p.castSucc.val ≠ n := ne_of_lt p.isLt
        have hnq : ¬ q ≤ p.val := not_le.mpr hpq
        simp only [σFun, dif_neg hne, Fin.val_castSucc, dif_neg hnq, dif_neg hnpx] at hgt
        exact hnpx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0, hpq, hgt⟩)
    posX := posX
    hposX_eq := rfl
    hp₀_mem := hp0_mem
    S_set := S_set
    hS_card := hS_card
    s := s
    hs_anti := hs_anti
    hs_mem := hs_mem
    hs_gt_v := hs_gt_v
    hs_zero := hs_zero
    j := j
    hj := hj_lt
    hπ_X_hi := fun k hka => by simp [s, dif_pos hka]
    hπ_X_lo := fun k hka => by
      have h1 : ¬ k.val + r < a - j := by omega
      have h2 : ¬ k.val + r < a - j + r := by omega
      simp only [s, dif_neg h1, dif_neg h2]
      congr 1; congr 1; ext; dsimp only; omega
    hπ_q := rfl
    hπ_T := fun p hp => by
      have h1 : ¬ a - j + (p.val - (n - r)) < a - j := by omega
      have h2 : a - j + (p.val - (n - r)) < a - j + r := by omega
      simp only [s, dif_neg h1, dif_pos h2]
      congr 1; ext; dsimp only; omega
    hσ_X_lo := fun k hkj => by
      have hmem : posX k ∈ P_X := Finset.orderEmbOfFin_mem P_X rfl k
      have hpq : (posX k).val < q := (Finset.mem_filter.mp hmem).2.2.1
      have hne : (posX k).castSucc.val ≠ n := ne_of_lt (posX k).isLt
      have hnq : ¬ q ≤ (posX k).val := not_le.mpr hpq
      rw [hσ_apply]
      simp only [σFun, dif_neg hne, Fin.val_castSucc, dif_neg hnq, dif_pos hmem, hPX_choose k hmem, fX, dif_pos hkj]
    hσ_X_mid := by
      have hmem : posX ⟨j, hj_lt⟩ ∈ P_X := Finset.orderEmbOfFin_mem P_X rfl _
      have hpq : (posX ⟨j, hj_lt⟩).val < q := (Finset.mem_filter.mp hmem).2.2.1
      have hne : (posX ⟨j, hj_lt⟩).castSucc.val ≠ n := ne_of_lt (posX ⟨j, hj_lt⟩).isLt
      have hnq : ¬ q ≤ (posX ⟨j, hj_lt⟩).val := not_le.mpr hpq
      rw [hσ_apply]
      simp only [σFun, dif_neg hne, Fin.val_castSucc, dif_neg hnq, dif_pos hmem,
        hPX_choose ⟨j, hj_lt⟩ hmem, fX, dif_neg (lt_irrefl j), ↓reduceDIte]
    hσ_X_hi := fun k hkj => by
      have hmem : posX k ∈ P_X := Finset.orderEmbOfFin_mem P_X rfl k
      have hpq : (posX k).val < q := (Finset.mem_filter.mp hmem).2.2.1
      have hne : (posX k).castSucc.val ≠ n := ne_of_lt (posX k).isLt
      have hnq : ¬ q ≤ (posX k).val := not_le.mpr hpq
      rw [hσ_apply]
      simp only [σFun, dif_neg hne, Fin.val_castSucc, dif_neg hnq, dif_pos hmem, hPX_choose k hmem, fX,
        dif_neg (by omega : ¬ k.val < j), dif_neg (by omega : k.val ≠ j)]
    hσ_tail := fun p hp => by
      have hne : p.castSucc.val ≠ n := ne_of_lt p.isLt
      have hp' : q ≤ p.val := by omega
      rw [hσ_apply]
      simp only [σFun, dif_neg hne, Fin.val_castSucc, dif_pos hp']
      congr 2
    hσ_last := by rw [hσ_apply]; simp [σFun]
    hagree := fun p hpq hnpx => by
      have hne : p.castSucc.val ≠ n := ne_of_lt p.isLt
      have hnq : ¬ q ≤ p.val := by omega
      rw [hσ_apply]
      simp only [σFun, dif_neg hne, Fin.val_castSucc, dif_neg hnq, dif_neg hnpx]
  }⟩⟩

private lemma exists_related_of_mem_P {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r + 2 ≤ n)
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : σ ∈ P (n + 1) (r + 2)) :
    ∃ π : Equiv.Perm (Fin n), Nonempty (Related n r hr1 hrn π σ) := by
  classical
  simp only [P, I, D, Av, Finset.mem_filter, Finset.mem_univ, true_and, IsAv] at hσ
  rcases hσ with ⟨⟨⟨⟨h4231, h42513⟩, hdec⟩, hsum⟩, _, hpos_lt⟩
  set q := n - r - 1 with hq_def
  -- Show σ (Fin.last n) < n - 1 (since σ q > σ (q + 1) > σ (Fin.last n), and σ q < n since pos(n) < q!)
  have hpos_n_lt : (σ.symm (Fin.last n)).val < q := by
    have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [← this]; omega
  set p_n : Fin n := ⟨(σ.symm (Fin.last n)).val, by omega⟩ with hpn_def
  have hσ_pn : σ p_n.castSucc = Fin.last n := by
    have : p_n.castSucc = σ.symm (Fin.last n) := Fin.ext rfl
    rw [this, σ.apply_symm_apply]
  have hσ_tail_gt_last : ∀ p : Fin n, q ≤ p.val → σ (Fin.last n) < σ p.castSucc := fun p hp =>
    hdec.2 p.castSucc (Fin.last n) (by simp only [Fin.val_castSucc]; omega) (Fin.castSucc_lt_last p)
  have hlast_lt_n : (σ (Fin.last n)).val < n := by
    have hlt := hσ_tail_gt_last ⟨q, by omega⟩ (le_refl q)
    exact lt_of_lt_of_le (Fin.lt_def.mp hlt) (Nat.le_of_lt_succ (σ _).isLt)
  set v : Fin n := ⟨(σ (Fin.last n)).val, hlast_lt_n⟩ with hv_def
  have hv_cast : v.castSucc = σ (Fin.last n) := Fin.ext rfl
  -- Also v < n - 1 (since q < q + 1 ≤ n - 1 < n and σ q < n so σ q ≤ n - 1 and σ (q+1) < σ q!)
  have hv_lt_n1 : v.val < n - 1 := by
    have h1 := hdec.2 (⟨q, by omega⟩ : Fin n).castSucc (⟨q + 1, by omega⟩ : Fin n).castSucc
      (by simp only [Fin.val_castSucc]; omega) (by change q < q + 1; omega)
    have h2 := hdec.2 (⟨q + 1, by omega⟩ : Fin n).castSucc (Fin.last n)
      (by simp only [Fin.val_castSucc]; omega) (Fin.castSucc_lt_last _)
    have hqne : σ (⟨q, by omega⟩ : Fin n).castSucc ≠ Fin.last n := fun heq => by
      have := σ.injective (heq.trans hσ_pn.symm)
      have hqp : q = p_n.val := congrArg Fin.val this
      have : p_n.val < q := hpos_n_lt; omega
    have hqle : (σ (⟨q, by omega⟩ : Fin n).castSucc).val ≤ n - 1 := by
      have hlt : (σ (⟨q, by omega⟩ : Fin n).castSucc).val < n :=
        lt_of_le_of_ne (Nat.le_of_lt_succ (σ _).isLt) (fun h => hqne (Fin.ext h))
      omega
    have h2v : (σ (Fin.last n)).val < (σ (⟨q + 1, by omega⟩ : Fin n).castSucc).val := h2
    have h1v : (σ (⟨q + 1, by omega⟩ : Fin n).castSucc).val < (σ (⟨q, by omega⟩ : Fin n).castSucc).val := h1
    have hvv : v.val = (σ (Fin.last n)).val := rfl
    omega
  set p_n1 : ℕ := (σ.symm (⟨n - 1, by omega⟩ : Fin n).castSucc).val with hpn1_def
  have hpn1_lt_n : p_n1 < n := by
    by_contra hge
    have heq : σ.symm (⟨n - 1, by omega⟩ : Fin n).castSucc = Fin.last n :=
      Fin.ext (by simp only [Fin.val_last]; have := (σ.symm (⟨n - 1, by omega⟩ : Fin n).castSucc).isLt; omega)
    have hval := congrArg σ heq
    rw [σ.apply_symm_apply] at hval
    have hval' := congrArg Fin.val hval
    simp only [Fin.val_castSucc] at hval'
    have : v.val = (σ (Fin.last n)).val := rfl
    omega
  have hσ_pn1 : σ (⟨p_n1, hpn1_lt_n⟩ : Fin n).castSucc = (⟨n - 1, by omega⟩ : Fin n).castSucc := by
    have : (⟨p_n1, hpn1_lt_n⟩ : Fin n).castSucc = σ.symm (⟨n - 1, by omega⟩ : Fin n).castSucc := Fin.ext rfl
    rw [this, σ.apply_symm_apply]
  set p₀ : ℕ := min p_n.val p_n1 with hp0_def
  have hp0_lt_q : p₀ < q := lt_of_le_of_lt (min_le_left _ _) hpos_n_lt
  -- Define P_X
  let P_X : Finset (Fin n) := Finset.univ.filter (fun p : Fin n => p₀ ≤ p.val ∧ p.val < q ∧ v.val < (σ p.castSucc).val)
  have hpn_mem : p_n ∈ P_X := by
    simp only [P_X, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨min_le_left _ _, hpos_n_lt, ?_⟩
    rw [hσ_pn]; simp only [Fin.val_last]; exact v.isLt
  have hp0_mem : (⟨p₀, by omega⟩ : Fin n) ∈ P_X := by
    simp only [P_X, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨le_refl p₀, hp0_lt_q, ?_⟩
    rcases min_cases p_n.val p_n1 with ⟨heq, _⟩ | ⟨heq, _⟩
    · have : (⟨p₀, by omega⟩ : Fin n) = p_n := Fin.ext heq
      rw [this, hσ_pn]; simp only [Fin.val_last]; exact v.isLt
    · have : (⟨p₀, by omega⟩ : Fin n) = ⟨p_n1, hpn1_lt_n⟩ := Fin.ext heq
      rw [this, hσ_pn1]; simp only [Fin.val_castSucc]; exact hv_lt_n1
  set a := P_X.card with ha_def
  have ha_pos : 1 ≤ a := Finset.one_le_card.mpr ⟨p_n, hpn_mem⟩
  let posX : Fin a ↪o Fin n := P_X.orderEmbOfFin rfl
  -- Find j : Fin a such that posX j = p_n
  have hpn_range : p_n ∈ Set.range posX := by rw [Finset.range_orderEmbOfFin]; exact hpn_mem
  rcases hpn_range with ⟨jFin, hjFin⟩
  set j := jFin.val with hj_def
  have hj_lt : j < a := jFin.isLt
  -- Lemma P1: σ is strictly decreasing on (P_X ∪ [q, n)) \ {p_n}!
  have hP1 : ∀ p₁ p₂ : Fin n, p₀ ≤ p₁.val → p₁ < p₂ →
      v.val < (σ p₁.castSucc).val → v.val < (σ p₂.castSucc).val →
      p₁ ≠ p_n → p₂ ≠ p_n → σ p₂.castSucc < σ p₁.castSucc := by
    intro p₁ p₂ hp1ge h12 h1gt h2gt h1ne h2ne
    by_contra hnot
    have hlt : σ p₁.castSucc < σ p₂.castSucc := lt_of_le_of_ne (not_lt.mp hnot) (fun heq =>
      ne_of_lt h12 (Fin.castSucc_injective n (σ.injective heq)))
    have h2ltlast : σ p₂.castSucc < Fin.last n := lt_of_le_of_ne (Fin.le_last _) (fun heq =>
      h2ne (Fin.castSucc_injective n (σ.injective (heq.trans hσ_pn.symm))))
    by_cases hpn1 : p_n < p₁
    · exact h4231 p_n.castSucc p₁.castSucc p₂.castSucc (Fin.last n) hpn1 h12 (Fin.castSucc_lt_last _)
        ⟨by rw [← hv_cast]; exact h1gt, hlt, by rw [hσ_pn]; exact h2ltlast⟩
    · -- p₁ < p_n (since p₁ ≠ p_n), so p₀ = p_n1 ≤ p₁!
      have h1ltpn : p₁ < p_n := lt_of_le_of_ne (not_lt.mp hpn1) h1ne
      have hp0_eq : p₀ = p_n1 := by
        rcases min_cases p_n.val p_n1 with ⟨heq, _⟩ | ⟨heq, _⟩
        · change p₁.val < p_n.val at h1ltpn; omega
        · exact heq
      have h1ne_pn1 : p₁.val ≠ p_n1 := fun heq => by
        have : p₁ = ⟨p_n1, hpn1_lt_n⟩ := Fin.ext heq
        rw [this, hσ_pn1] at hlt
        have h2lt : (σ p₂.castSucc).val < n := h2ltlast
        change n - 1 < (σ p₂.castSucc).val at hlt
        omega
      have h2ne_pn1 : p₂.val ≠ p_n1 := fun heq => by
        change p₁.val < p₂.val at h12; omega
      have h2lt_n1 : σ p₂.castSucc < σ (⟨p_n1, hpn1_lt_n⟩ : Fin n).castSucc := by
        rw [hσ_pn1]
        have h2lt : (σ p₂.castSucc).val < n := h2ltlast
        have h2ne' : (σ p₂.castSucc).val ≠ n - 1 := fun h => h2ne_pn1 (by
          have : σ p₂.castSucc = σ (⟨p_n1, hpn1_lt_n⟩ : Fin n).castSucc := by
            rw [hσ_pn1]; exact Fin.ext h
          exact congrArg Fin.val (Fin.castSucc_injective n (σ.injective this)))
        change (σ p₂.castSucc).val < n - 1; omega
      exact h4231 (⟨p_n1, hpn1_lt_n⟩ : Fin n).castSucc p₁.castSucc p₂.castSucc (Fin.last n)
        (by change p_n1 < p₁.val; omega) h12 (Fin.castSucc_lt_last _)
        ⟨by rw [← hv_cast]; exact h1gt, hlt, h2lt_n1⟩
  -- Define S_set and s directly from σ!
  let tailPos : Finset (Fin n) := Finset.univ.filter (fun p : Fin n => q ≤ p.val)
  have hdisj_Xt : Disjoint P_X tailPos := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2.2.1; have := (Finset.mem_filter.mp h2).2; omega
  have htail_card : tailPos.card = r + 1 := by
    have hbij : tailPos = (Finset.range (r + 1)).attach.image
        (fun m => ⟨q + m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
      ext p
      simp only [tailPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hp; exact ⟨p.val - q, by omega, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨m, hm, rfl⟩; dsimp only; omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; exact Subtype.ext (by have := Fin.mk.inj hxy; omega)
  have hσ_lt_n_of_ne : ∀ p : Fin n, p ≠ p_n → (σ p.castSucc).val < n := fun p hp =>
    lt_of_le_of_ne (Nat.le_of_lt_succ (σ p.castSucc).isLt) (fun h => hp (Fin.castSucc_injective n
      (σ.injective (by rw [hσ_pn]; exact Fin.ext h))))
  let activeNe : Finset (Fin n) := (P_X ∪ tailPos).erase p_n
  have hactive_card : activeNe.card = a + r := by
    rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hpn_mem),
        Finset.card_union_of_disjoint hdisj_Xt, htail_card]; omega
  let S_set : Finset (Fin n) := activeNe.attach.image (fun p =>
    ⟨(σ p.1.castSucc).val, hσ_lt_n_of_ne p.1 (Finset.ne_of_mem_erase p.2)⟩)
  have hS_card : S_set.card = a + r := by
    rw [Finset.card_image_of_injective]
    · simp [hactive_card]
    · intro x y hxy
      have h1 : σ x.1.castSucc = σ y.1.castSucc := Fin.ext (Fin.mk.inj hxy)
      exact Subtype.ext (Fin.castSucc_injective n (σ.injective h1))
  -- Define s : Fin (a + r) → Fin n explicitly from σ on P_X \ {p_n} and tailPos!
  let s : Fin (a + r) → Fin n := fun i =>
    if h1 : i.val < j then
      ⟨(σ (posX ⟨i.val, by omega⟩).castSucc).val, hσ_lt_n_of_ne _ (fun heq => by
        have := posX.injective (heq.trans hjFin.symm); have : i.val = j := congrArg Fin.val this; omega)⟩
    else if h2 : i.val < a - 1 then
      ⟨(σ (posX ⟨i.val + 1, by omega⟩).castSucc).val, hσ_lt_n_of_ne _ (fun heq => by
        have := posX.injective (heq.trans hjFin.symm); have : i.val + 1 = j := congrArg Fin.val this; omega)⟩
    else
      ⟨(σ (⟨q + (i.val - (a - 1)), by omega⟩ : Fin n).castSucc).val, hσ_lt_n_of_ne _ (fun heq => by
        have : q + (i.val - (a - 1)) = p_n.val := congrArg Fin.val heq
        have : p_n.val < q := hpos_n_lt; omega)⟩
  -- Map each i : Fin (a + r) to its source position src(i) ∈ activeNe!
  let src : Fin (a + r) → Fin n := fun i =>
    if h1 : i.val < j then posX ⟨i.val, by omega⟩
    else if h2 : i.val < a - 1 then posX ⟨i.val + 1, by omega⟩
    else ⟨q + (i.val - (a - 1)), by omega⟩
  have hsrc_mono : StrictMono src := by
    intro i₁ i₂ h12
    change i₁.val < i₂.val at h12
    by_cases a1 : i₁.val < j
    · by_cases a2 : i₂.val < j
      · simp only [src, dif_pos a1, dif_pos a2]; exact posX.lt_iff_lt.mpr h12
      · by_cases b2 : i₂.val < a - 1
        · simp only [src, dif_pos a1, dif_neg a2, dif_pos b2]
          exact posX.lt_iff_lt.mpr (by change i₁.val < i₂.val + 1; omega)
        · simp only [src, dif_pos a1, dif_neg a2, dif_neg b2]
          have hlt : (posX ⟨i₁.val, by omega⟩).val < q :=
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem P_X rfl ⟨i₁.val, by omega⟩)).2.2.1
          change (posX ⟨i₁.val, by omega⟩).val < q + (i₂.val - (a - 1)); omega
    · by_cases b1 : i₁.val < a - 1
      · by_cases b2 : i₂.val < a - 1
        · have a2 : ¬ i₂.val < j := by omega
          simp only [src, dif_neg a1, dif_pos b1, dif_neg a2, dif_pos b2]
          exact posX.lt_iff_lt.mpr (by change i₁.val + 1 < i₂.val + 1; omega)
        · have a2 : ¬ i₂.val < j := by omega
          simp only [src, dif_neg a1, dif_pos b1, dif_neg a2, dif_neg b2]
          have hlt : (posX ⟨i₁.val + 1, by omega⟩).val < q :=
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem P_X rfl ⟨i₁.val + 1, by omega⟩)).2.2.1
          change (posX ⟨i₁.val + 1, by omega⟩).val < q + (i₂.val - (a - 1)); omega
      · have a2 : ¬ i₂.val < j := by omega
        have b2 : ¬ i₂.val < a - 1 := by omega
        simp only [src, dif_neg a1, dif_neg b1, dif_neg a2, dif_neg b2]
        change q + (i₁.val - (a - 1)) < q + (i₂.val - (a - 1)); omega
  have hsrc_mem : ∀ i : Fin (a + r), src i ∈ activeNe := by
    intro i
    simp only [activeNe, Finset.mem_erase, Finset.mem_union]
    by_cases h1 : i.val < j
    · simp only [src, dif_pos h1]
      refine ⟨fun heq => by have := posX.injective (heq.trans hjFin.symm); have : i.val = j := congrArg Fin.val this; omega,
              Or.inl (Finset.orderEmbOfFin_mem P_X rfl _)⟩
    · by_cases h2 : i.val < a - 1
      · simp only [src, dif_neg h1, dif_pos h2]
        refine ⟨fun heq => by have := posX.injective (heq.trans hjFin.symm); have : i.val + 1 = j := congrArg Fin.val this; omega,
                Or.inl (Finset.orderEmbOfFin_mem P_X rfl _)⟩
      · simp only [src, dif_neg h1, dif_neg h2]
        refine ⟨fun heq => by
          have : q + (i.val - (a - 1)) = p_n.val := congrArg Fin.val heq
          have : p_n.val < q := hpos_n_lt; omega,
                Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)⟩
  have hsrc_val : ∀ i : Fin (a + r), (s i).castSucc = σ (src i).castSucc := by
    intro i
    by_cases h1 : i.val < j
    · ext; simp [s, src, dif_pos h1]
    · by_cases h2 : i.val < a - 1
      · ext; simp [s, src, dif_neg h1, dif_pos h2]
      · ext; simp [s, src, dif_neg h1, dif_neg h2]
  have hsrc_gt_v : ∀ i : Fin (a + r), v.val < (σ (src i).castSucc).val := by
    intro i
    have hm := hsrc_mem i
    simp only [activeNe, Finset.mem_erase, Finset.mem_union] at hm
    rcases hm.2 with hpx | ht
    · exact (Finset.mem_filter.mp hpx).2.2.2
    · exact hσ_tail_gt_last (src i) (Finset.mem_filter.mp ht).2
  have hsrc_ge_p0 : ∀ i : Fin (a + r), p₀ ≤ (src i).val := by
    intro i
    have hm := hsrc_mem i
    simp only [activeNe, Finset.mem_erase, Finset.mem_union] at hm
    rcases hm.2 with hpx | ht
    · exact (Finset.mem_filter.mp hpx).2.1
    · have := (Finset.mem_filter.mp ht).2; omega
  have hs_anti : StrictAnti s := fun i₁ i₂ h12 => by
    change (s i₂).castSucc < (s i₁).castSucc
    rw [hsrc_val i₁, hsrc_val i₂]
    exact hP1 (src i₁) (src i₂) (hsrc_ge_p0 i₁) (hsrc_mono h12) (hsrc_gt_v i₁) (hsrc_gt_v i₂)
      (Finset.ne_of_mem_erase (hsrc_mem i₁)) (Finset.ne_of_mem_erase (hsrc_mem i₂))
  have hs_mem : ∀ i : Fin (a + r), s i ∈ S_set := fun i => by
    simp only [S_set, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and]
    refine ⟨src i, hsrc_mem i, ?_⟩
    apply Fin.ext
    dsimp only
    have := congrArg Fin.val (hsrc_val i)
    simp only [Fin.val_castSucc] at this
    exact this.symm
  have hs_gt_v : ∀ i : Fin (a + r), v < s i := fun i => by
    change v.val < (s i).val
    have := hsrc_gt_v i
    rw [← hsrc_val i] at this; exact this
  -- Show s 0 = ⟨n - 1, _⟩ (since ⟨n - 1, _⟩ ∈ S_set and s is strictly decreasing onto S_set!)
  have hs_surj : Finset.univ.image s = S_set := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hs_mem i
    · rw [Finset.card_image_of_injective _ hs_anti.injective, Finset.card_univ, Fintype.card_fin, hS_card]
  have hs_zero : s ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have hpn1_mem : (⟨p_n1, hpn1_lt_n⟩ : Fin n) ∈ activeNe := by
      simp only [activeNe, Finset.mem_erase, Finset.mem_union]
      refine ⟨fun heq => by
        have h1 := congrArg (fun x : Fin n => σ x.castSucc) heq
        rw [hσ_pn1, hσ_pn] at h1
        exact Fin.castSucc_ne_last _ h1, ?_⟩
      by_cases hlt : p_n1 < q
      · left
        simp only [P_X, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨min_le_right _ _, hlt, by rw [hσ_pn1]; simp only [Fin.val_castSucc]; exact hv_lt_n1⟩
      · right
        simp only [tailPos, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hmax_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ S_set := by
      simp only [S_set, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and]
      refine ⟨⟨p_n1, hpn1_lt_n⟩, hpn1_mem, ?_⟩
      apply Fin.ext
      dsimp only
      have := congrArg Fin.val hσ_pn1
      simpa only [Fin.val_castSucc] using this
    rw [← hs_surj] at hmax_mem
    rcases Finset.mem_image.mp hmax_mem with ⟨i, _, hi⟩
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [← this, hi]
    · have hlt := hs_anti (show (⟨0, by omega⟩ : Fin (a + r)) < i by change 0 < i.val; omega)
      rw [hi] at hlt
      exact absurd hlt (not_lt.mpr (Nat.le_pred_of_lt (s ⟨0, by omega⟩).isLt))
  -- Define πFun : Fin n → Fin n!
  have hPX_idx : ∀ p : Fin n, p ∈ P_X → ∃ k : Fin a, posX k = p := fun p hp => by
    have : p ∈ Set.range posX := by rw [Finset.range_orderEmbOfFin]; exact hp
    exact this
  have hPX_choose : ∀ (k : Fin a) (hmem : posX k ∈ P_X), (hPX_idx (posX k) hmem).choose = k :=
    fun k hmem => posX.injective (hPX_idx (posX k) hmem).choose_spec
  let gX : Fin a → Fin n := fun k =>
    if hka : k.val < a - j then s ⟨k.val, by omega⟩
    else s ⟨k.val + r, by omega⟩
  let πFun : Fin n → Fin n := fun p =>
    if hq_eq : p.val = q then v
    else if hq_gt : q < p.val then s ⟨a - j + (p.val - (n - r)), by omega⟩
    else if hpx : p ∈ P_X then gX (hPX_idx p hpx).choose
    else ⟨(σ p.castSucc).val, hσ_lt_n_of_ne p (fun heq => hpx (heq ▸ hpn_mem))⟩
  -- Prove πFun is injective!
  have hout_not_S : ∀ (p : Fin n) (hpq : p.val < q) (hpx : p ∉ P_X),
      ⟨(σ p.castSucc).val, hσ_lt_n_of_ne p (fun heq => hpx (heq ▸ hpn_mem))⟩ ∉ S_set := by
    intro p hpq hnpx hmem
    simp only [S_set, Finset.mem_image, Finset.mem_attach, Subtype.exists] at hmem
    rcases hmem with ⟨u, hu, _, heq⟩
    have h1 : σ u.castSucc = σ p.castSucc := Fin.ext (Fin.mk.inj heq)
    have hup : u = p := Fin.castSucc_injective n (σ.injective h1)
    subst hup
    simp only [activeNe, Finset.mem_erase, Finset.mem_union] at hu
    rcases hu.2 with hpx | ht
    · exact hnpx hpx
    · have := (Finset.mem_filter.mp ht).2; omega
  have hout_ne_v : ∀ (p : Fin n) (hpq : p.val < q) (hpx : p ∉ P_X),
      (⟨(σ p.castSucc).val, hσ_lt_n_of_ne p (fun heq => hpx (heq ▸ hpn_mem))⟩ : Fin n) ≠ v := by
    intro p _ _ heq
    have h1 : σ p.castSucc = σ (Fin.last n) := by rw [← hv_cast]; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)
    exact Fin.castSucc_ne_last p (σ.injective h1)
  have hπ_inj : Function.Injective πFun := by
    let clsX : Fin a → Option (Fin (a + r)) := fun k =>
      if hka : k.val < a - j then some ⟨k.val, by omega⟩
      else some ⟨k.val + r, by omega⟩
    let cls : Fin n → Option (Fin (a + r)) := fun p =>
      if hq_eq : p.val = q then none
      else if hq_gt : q < p.val then some ⟨a - j + (p.val - (n - r)), by omega⟩
      else if hpx : p ∈ P_X then clsX (hPX_idx p hpx).choose
      else none
    have hcls_eq : ∀ p idx, cls p = some idx → πFun p = s idx := by
      intro p idx h
      by_cases hq_eq : p.val = q
      · simp only [cls, dif_pos hq_eq] at h; cases h
      · by_cases hq_gt : q < p.val
        · simp only [cls, πFun, dif_neg hq_eq, dif_pos hq_gt, Option.some.injEq] at h ⊢; rw [h]
        · by_cases hpx : p ∈ P_X
          · simp only [cls, πFun, dif_neg hq_eq, dif_neg hq_gt, dif_pos hpx] at h ⊢
            generalize (hPX_idx p hpx).choose = k at h ⊢
            simp only [clsX, gX] at h ⊢
            by_cases hka : k.val < a - j
            · simp only [dif_pos hka, Option.some.injEq] at h ⊢; rw [h]
            · simp only [dif_neg hka, Option.some.injEq] at h ⊢; rw [h]
          · simp only [cls, dif_neg hq_eq, dif_neg hq_gt, dif_neg hpx] at h; cases h
    have hcls_inj : ∀ p₁ p₂ idx, cls p₁ = some idx → cls p₂ = some idx → p₁ = p₂ := by
      intro p₁ p₂ idx h1 h2
      by_cases e1 : p₁.val = q
      · simp only [cls, dif_pos e1] at h1; cases h1
      by_cases e2 : p₂.val = q
      · simp only [cls, dif_pos e2] at h2; cases h2
      by_cases g1 : q < p₁.val <;> by_cases g2 : q < p₂.val
      · simp only [cls, dif_neg e1, dif_pos g1, Option.some.injEq] at h1
        simp only [cls, dif_neg e2, dif_pos g2, Option.some.injEq] at h2
        have hv1 : a - j + (p₁.val - (n - r)) = idx.val := congrArg Fin.val h1
        have hv2 : a - j + (p₂.val - (n - r)) = idx.val := congrArg Fin.val h2
        exact Fin.ext (by omega)
      · simp only [cls, dif_neg e1, dif_pos g1, Option.some.injEq] at h1
        simp only [cls, dif_neg e2, dif_neg g2] at h2
        by_cases hpx2 : p₂ ∈ P_X
        · simp only [dif_pos hpx2] at h2
          generalize (hPX_idx p₂ hpx2).choose = k₂ at h2
          simp only [clsX] at h2
          by_cases hka2 : k₂.val < a - j
          · simp only [dif_pos hka2, Option.some.injEq] at h2
            have hv1 : a - j + (p₁.val - (n - r)) = idx.val := congrArg Fin.val h1
            have hv2 : k₂.val = idx.val := congrArg Fin.val h2; omega
          · simp only [dif_neg hka2, Option.some.injEq] at h2
            have hv1 : a - j + (p₁.val - (n - r)) = idx.val := congrArg Fin.val h1
            have hv2 : k₂.val + r = idx.val := congrArg Fin.val h2; omega
        · simp only [dif_neg hpx2] at h2; cases h2
      · simp only [cls, dif_neg e2, dif_pos g2, Option.some.injEq] at h2
        simp only [cls, dif_neg e1, dif_neg g1] at h1
        by_cases hpx1 : p₁ ∈ P_X
        · simp only [dif_pos hpx1] at h1
          generalize (hPX_idx p₁ hpx1).choose = k₁ at h1
          simp only [clsX] at h1
          by_cases hka1 : k₁.val < a - j
          · simp only [dif_pos hka1, Option.some.injEq] at h1
            have hv1 : k₁.val = idx.val := congrArg Fin.val h1
            have hv2 : a - j + (p₂.val - (n - r)) = idx.val := congrArg Fin.val h2; omega
          · simp only [dif_neg hka1, Option.some.injEq] at h1
            have hv1 : k₁.val + r = idx.val := congrArg Fin.val h1
            have hv2 : a - j + (p₂.val - (n - r)) = idx.val := congrArg Fin.val h2; omega
        · simp only [dif_neg hpx1] at h1; cases h1
      · simp only [cls, dif_neg e1, dif_neg g1] at h1
        simp only [cls, dif_neg e2, dif_neg g2] at h2
        by_cases hpx1 : p₁ ∈ P_X
        · by_cases hpx2 : p₂ ∈ P_X
          · simp only [dif_pos hpx1] at h1
            simp only [dif_pos hpx2] at h2
            have hk1_eq := (hPX_idx p₁ hpx1).choose_spec
            have hk2_eq := (hPX_idx p₂ hpx2).choose_spec
            generalize (hPX_idx p₁ hpx1).choose = k₁ at h1 hk1_eq
            generalize (hPX_idx p₂ hpx2).choose = k₂ at h2 hk2_eq
            simp only [clsX] at h1 h2
            have hk12 : k₁ = k₂ := by
              by_cases a1 : k₁.val < a - j <;> by_cases a2 : k₂.val < a - j
              · simp only [dif_pos a1, Option.some.injEq] at h1
                simp only [dif_pos a2, Option.some.injEq] at h2
                have hv1 : k₁.val = idx.val := congrArg Fin.val h1
                have hv2 : k₂.val = idx.val := congrArg Fin.val h2
                exact Fin.ext (by omega)
              · simp only [dif_pos a1, Option.some.injEq] at h1
                simp only [dif_neg a2, Option.some.injEq] at h2
                have hv1 : k₁.val = idx.val := congrArg Fin.val h1
                have hv2 : k₂.val + r = idx.val := congrArg Fin.val h2; omega
              · simp only [dif_neg a1, Option.some.injEq] at h1
                simp only [dif_pos a2, Option.some.injEq] at h2
                have hv1 : k₁.val + r = idx.val := congrArg Fin.val h1
                have hv2 : k₂.val = idx.val := congrArg Fin.val h2; omega
              · simp only [dif_neg a1, Option.some.injEq] at h1
                simp only [dif_neg a2, Option.some.injEq] at h2
                have hv1 : k₁.val + r = idx.val := congrArg Fin.val h1
                have hv2 : k₂.val + r = idx.val := congrArg Fin.val h2
                exact Fin.ext (by omega)
            rw [← hk1_eq, ← hk2_eq, hk12]
          · simp only [dif_neg hpx2] at h2; cases h2
        · simp only [dif_neg hpx1] at h1; cases h1
    have hnone_val : ∀ p : Fin n, cls p = none →
        (p.val = q ∧ πFun p = v) ∨
        (∃ (_ : p.val < q) (hnpx : p ∉ P_X), πFun p = ⟨(σ p.castSucc).val, hσ_lt_n_of_ne p (fun heq => hnpx (heq ▸ hpn_mem))⟩) := by
      intro p hp
      by_cases e : p.val = q
      · left; exact ⟨e, by simp only [πFun, dif_pos e]⟩
      · by_cases g : q < p.val
        · simp only [cls, dif_neg e, dif_pos g] at hp; cases hp
        · by_cases hpx : p ∈ P_X
          · simp only [cls, dif_neg e, dif_neg g, dif_pos hpx] at hp
            generalize (hPX_idx p hpx).choose = k at hp
            simp only [clsX] at hp
            by_cases hka : k.val < a - j
            · simp only [dif_pos hka] at hp; cases hp
            · simp only [dif_neg hka] at hp; cases hp
          · right
            refine ⟨by omega, hpx, ?_⟩
            simp only [πFun, dif_neg e, dif_neg g, dif_neg hpx]
    intro p₁ p₂ heq
    cases hc1 : cls p₁ with
    | some idx1 =>
      cases hc2 : cls p₂ with
      | some idx2 =>
        rw [hcls_eq p₁ idx1 hc1, hcls_eq p₂ idx2 hc2] at heq
        have hidx : idx1 = idx2 := hs_anti.injective heq
        subst hidx; exact hcls_inj p₁ p₂ idx1 hc1 hc2
      | none =>
        rw [hcls_eq p₁ idx1 hc1] at heq
        rcases hnone_val p₂ hc2 with ⟨_, h2⟩ | ⟨h2q, h2npx, h2⟩
        · rw [h2] at heq; exact absurd heq (ne_of_gt (hs_gt_v idx1))
        · rw [h2] at heq
          exact absurd (heq ▸ hs_mem idx1) (hout_not_S p₂ h2q h2npx)
    | none =>
      cases hc2 : cls p₂ with
      | some idx2 =>
        rw [hcls_eq p₂ idx2 hc2] at heq
        rcases hnone_val p₁ hc1 with ⟨_, h1⟩ | ⟨h1q, h1npx, h1⟩
        · rw [h1] at heq; exact absurd heq.symm (ne_of_gt (hs_gt_v idx2))
        · rw [h1] at heq
          exact absurd (heq.symm ▸ hs_mem idx2) (hout_not_S p₁ h1q h1npx)
      | none =>
        rcases hnone_val p₁ hc1 with ⟨h1q, h1⟩ | ⟨h1q, h1npx, h1⟩ <;>
        rcases hnone_val p₂ hc2 with ⟨h2q, h2⟩ | ⟨h2q, h2npx, h2⟩
        · exact Fin.ext (h1q.trans h2q.symm)
        · rw [h1, h2] at heq; exact absurd heq.symm (hout_ne_v p₂ h2q h2npx)
        · rw [h1, h2] at heq; exact absurd heq (hout_ne_v p₁ h1q h1npx)
        · rw [h1, h2] at heq
          have hσeq : σ p₁.castSucc = σ p₂.castSucc := Fin.ext (Fin.mk.inj heq)
          exact Fin.castSucc_injective n (σ.injective hσeq)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
  have hπ_apply : ∀ p : Fin n, π p = πFun p := fun _ => rfl
  refine ⟨π, ⟨{
    p₀ := p₀
    hp₀ := hp0_lt_q
    v := v
    P_X := P_X
    a := a
    ha_eq := rfl
    ha_pos := ha_pos
    hPX_spec := fun p => by
      constructor
      · intro hp
        have hspec := (Finset.mem_filter.mp hp).2
        refine ⟨hspec.1, hspec.2.1, ?_⟩
        rw [hπ_apply]
        have hne : p.val ≠ q := ne_of_lt hspec.2.1
        have hng : ¬ q < p.val := not_lt.mpr (le_of_lt hspec.2.1)
        simp only [πFun, dif_neg hne, dif_neg hng, dif_pos hp]
        generalize (hPX_idx p hp).choose = k
        simp only [gX]
        by_cases hka : k.val < a - j
        · simp only [dif_pos hka]; exact hs_gt_v _
        · simp only [dif_neg hka]; exact hs_gt_v _
      · intro ⟨hp0, hpq, hgt⟩
        by_contra hnpx
        rw [hπ_apply] at hgt
        have hne : p.val ≠ q := ne_of_lt hpq
        have hng : ¬ q < p.val := not_lt.mpr (le_of_lt hpq)
        simp only [πFun, dif_neg hne, dif_neg hng, dif_neg hnpx] at hgt
        exact hnpx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0, hpq, hgt⟩)
    hPX_spec_σ := fun p => by simp [P_X, hq_def]
    posX := posX
    hposX_eq := rfl
    hp₀_mem := hp0_mem
    S_set := S_set
    hS_card := hS_card
    s := s
    hs_anti := hs_anti
    hs_mem := hs_mem
    hs_gt_v := hs_gt_v
    hs_zero := hs_zero
    j := j
    hj := hj_lt
    hπ_X_hi := fun k hka => by
      have hmem : posX k ∈ P_X := Finset.orderEmbOfFin_mem P_X rfl k
      have hpq : (posX k).val < q := (Finset.mem_filter.mp hmem).2.2.1
      rw [hπ_apply]
      simp only [πFun, dif_neg (ne_of_lt hpq), dif_neg (not_lt.mpr (le_of_lt hpq)), dif_pos hmem,
        hPX_choose k hmem, gX, dif_pos hka]
    hπ_X_lo := fun k hka => by
      have hmem : posX k ∈ P_X := Finset.orderEmbOfFin_mem P_X rfl k
      have hpq : (posX k).val < q := (Finset.mem_filter.mp hmem).2.2.1
      rw [hπ_apply]
      simp only [πFun, dif_neg (ne_of_lt hpq), dif_neg (not_lt.mpr (le_of_lt hpq)), dif_pos hmem,
        hPX_choose k hmem, gX, dif_neg (by omega : ¬ k.val < a - j)]
    hπ_q := by rw [hπ_apply]; simp only [πFun, dif_pos hq_def.symm]
    hπ_T := fun p hp => by
      have hp' : q < p.val := by omega
      rw [hπ_apply]; simp only [πFun, dif_neg (ne_of_gt hp'), dif_pos hp']
    hσ_X_lo := fun k hkj => by
      ext; simp [s, dif_pos hkj]
    hσ_X_mid := by
      have : (⟨j, hj_lt⟩ : Fin a) = jFin := Fin.ext rfl
      rw [this, hjFin, hσ_pn]
    hσ_X_hi := fun k hkj => by
      have h1 : ¬ k.val - 1 < j := by omega
      have h2 : k.val - 1 < a - 1 := by have := k.isLt; omega
      ext
      simp only [s, dif_neg h1, dif_pos h2, Fin.val_castSucc]
      have : (⟨k.val - 1 + 1, by omega⟩ : Fin a) = k := Fin.ext (by dsimp only; omega)
      rw [this]
    hσ_tail := fun p hp => by
      have h1 : ¬ a - 1 + (p.val - (n - r - 1)) < j := by omega
      have h2 : ¬ a - 1 + (p.val - (n - r - 1)) < a - 1 := by omega
      ext
      simp only [s, dif_neg h1, dif_neg h2, Fin.val_castSucc]
      have : (⟨q + (a - 1 + (p.val - (n - r - 1)) - (a - 1)), by omega⟩ : Fin n) = p := Fin.ext (by dsimp only; omega)
      rw [this]
    hσ_last := hv_cast.symm
    hagree := fun p hpq hnpx => by
      have hpq' : p.val < q := by omega
      rw [hπ_apply]
      simp only [πFun, dif_neg (ne_of_lt hpq'), dif_neg (not_lt.mpr (le_of_lt hpq')), dif_neg hnpx]
      ext; simp
  }⟩⟩

/-! #### Uniqueness of `Related` on both sides -/

private lemma related_right_unique {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π : Equiv.Perm (Fin n)} {σ₁ σ₂ : Equiv.Perm (Fin (n + 1))}
    (R₁ : Related n r hr1 hrn π σ₁) (R₂ : Related n r hr1 hrn π σ₂) :
    σ₁ = σ₂ := by
  classical
  set q := n - r - 1 with hq_def
  -- 1. Same v
  have hv : R₁.v = R₂.v := by rw [← R₁.hπ_q, ← R₂.hπ_q]
  -- 2. Same p₀
  have hp0 : R₁.p₀ = R₂.p₀ := by
    have h1 := R₁.π_p₀; have h2 := R₂.π_p₀
    have := π.injective (h1.trans h2.symm)
    exact congrArg Fin.val this
  -- 3. Same P_X and a
  have hPX : R₁.P_X = R₂.P_X := by
    ext p; rw [R₁.hPX_spec, R₂.hPX_spec, hp0, hv]
  have ha : R₁.a = R₂.a := by rw [← R₁.ha_eq, ← R₂.ha_eq, hPX]
  -- 4. Same j (j = #{k : Fin a | π (posX k) < π (q + 1)})
  have hj_char : ∀ (σ : Equiv.Perm (Fin (n + 1))) (R : Related n r hr1 hrn π σ),
      R.j = (R.P_X.filter (fun p => π p < π ⟨q + 1, by omega⟩)).card := by
    intro σ R
    have hq1 : π ⟨q + 1, by omega⟩ = R.s ⟨R.a - R.j, by omega⟩ := by
      rw [R.hπ_T ⟨q + 1, by omega⟩ (by dsimp only; omega)]
      congr 1; ext; dsimp only; omega
    have hfilt : R.P_X.filter (fun p => π p < π ⟨q + 1, by omega⟩) =
        (Finset.range R.j).attach.image (fun m => R.posX ⟨R.a - R.j + m.1, by have := Finset.mem_range.mp m.2; have := R.hj; omega⟩) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range, true_and]
      constructor
      · intro ⟨hp, hlt⟩
        rcases (R.mem_PX_iff_exists p).mp hp with ⟨k, rfl⟩
        rw [hq1] at hlt
        have hge : R.a - R.j ≤ k.val := by
          by_contra hlt2
          rw [R.hπ_X_hi k (not_le.mp hlt2)] at hlt
          have := R.hs_anti.lt_iff_gt.mp hlt
          change R.a - R.j < k.val at this; omega
        exact ⟨k.val - (R.a - R.j), by omega, by congr 1; ext; dsimp only; omega⟩
      · rintro ⟨m, hm, rfl⟩
        refine ⟨R.posX_mem _, ?_⟩
        rw [R.hπ_X_lo _ (by dsimp only; omega), hq1]
        exact R.hs_anti (by change R.a - R.j < R.a - R.j + m + r; omega)
    rw [hfilt, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      have := R.posX.injective hxy
      exact Subtype.ext (by have := Fin.mk.inj this; omega)
  have hj : R₁.j = R₂.j := by rw [hj_char σ₁ R₁, hj_char σ₂ R₂, hPX]
  -- 5. Same S_set (image of P_X ∪ T under π) and same s (unique StrictAnti onto S_set!)
  have hs_img : ∀ (σ : Equiv.Perm (Fin (n + 1))) (R : Related n r hr1 hrn π σ),
      Finset.univ.image R.s = (R.P_X ∪ Finset.univ.filter (fun p : Fin n => q < p.val)).image π := by
    intro σ R
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      rcases R.π_mem_S_iff i with ⟨p, hp, hπp⟩
      exact ⟨p, hp, hπp⟩
    · rintro ⟨p, hpx | hT, rfl⟩
      · rcases (R.mem_PX_iff_exists p).mp hpx with ⟨k, rfl⟩
        by_cases hka : k.val < R.a - R.j
        · exact ⟨⟨k.val, by omega⟩, (R.hπ_X_hi k hka).symm⟩
        · exact ⟨⟨k.val + r, by omega⟩, (R.hπ_X_lo k (by omega)).symm⟩
      · exact ⟨⟨R.a - R.j + (p.val - (n - r)), by omega⟩, (R.hπ_T p hT).symm⟩
  -- Compare s₁ and s₂ by casting indices along ha
  have hs_eq : ∀ i : ℕ, (h1 : i < R₁.a + r) → (h2 : i < R₂.a + r) → R₁.s ⟨i, h1⟩ = R₂.s ⟨i, h2⟩ := by
    let g : Fin (R₁.a + r) → Fin n := fun i => R₂.s ⟨i.val, by omega⟩
    have hg_anti : StrictAnti g := fun i₁ i₂ h12 => R₂.hs_anti h12
    have hg_img : Finset.univ.image R₁.s = Finset.univ.image g := by
      rw [hs_img σ₁ R₁, hPX, ← hs_img σ₂ R₂]
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
      exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩⟩
    have hfun := strictAnti_eq_of_image_eq R₁.hs_anti hg_anti hg_img
    intro i h1 h2
    exact congrFun hfun ⟨i, h1⟩
  -- Compare posX₁ and posX₂ by casting indices along ha
  have hposX_eq : ∀ k : ℕ, (h1 : k < R₁.a) → (h2 : k < R₂.a) → R₁.posX ⟨k, h1⟩ = R₂.posX ⟨k, h2⟩ := by
    intro k h1 h2
    -- posX₁ and posX₂ are strictly increasing onto the same finset P_X!
    -- Apply strictAnti_eq_of_image_eq to posX ∘ Fin.rev!
    let f1 : Fin R₁.a → Fin n := fun x => R₁.posX (Fin.rev x)
    let f2 : Fin R₁.a → Fin n := fun x => R₂.posX (Fin.rev ⟨x.val, by omega⟩)
    have hf1 : StrictAnti f1 := fun x y hxy => R₁.posX.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hxy)
    have hf2 : StrictAnti f2 := fun x y hxy => R₂.posX.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hxy)
    have himg : Finset.univ.image f1 = Finset.univ.image f2 := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f1, f2]
      constructor
      · rintro ⟨x, rfl⟩
        have hm : R₁.posX (Fin.rev x) ∈ R₂.P_X := hPX ▸ R₁.posX_mem _
        rcases (R₂.mem_PX_iff_exists _).mp hm with ⟨k2, hk2⟩
        refine ⟨⟨(Fin.rev k2).val, by omega⟩, ?_⟩
        have : (⟨(Fin.rev k2).val, by omega⟩ : Fin R₂.a) = Fin.rev k2 := Fin.ext rfl
        rw [this, Fin.rev_rev]; exact hk2
      · rintro ⟨x, rfl⟩
        have hm : R₂.posX (Fin.rev ⟨x.val, by omega⟩) ∈ R₁.P_X := hPX.symm ▸ R₂.posX_mem _
        rcases (R₁.mem_PX_iff_exists _).mp hm with ⟨k1, hk1⟩
        exact ⟨Fin.rev k1, by simpa [Fin.rev_rev] using hk1⟩
    have hfun := strictAnti_eq_of_image_eq hf1 hf2 himg
    have hrev := congrFun hfun (Fin.rev ⟨k, h1⟩)
    simp only [f1, f2, Fin.rev_rev] at hrev
    have hfin : Fin.rev (⟨(Fin.rev ⟨k, h1⟩).val, by omega⟩ : Fin R₂.a) = ⟨k, h2⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [hfin] at hrev
    exact hrev
  -- Now σ₁ = σ₂ pointwise!
  apply Equiv.ext; intro i
  by_cases hin : i.val = n
  · have hlast : i = Fin.last n := Fin.ext hin
    rw [hlast, R₁.hσ_last, R₂.hσ_last, hv]
  · have hilt : i.val < n := by have := i.isLt; omega
    let p : Fin n := ⟨i.val, hilt⟩
    have hp : p.castSucc = i := Fin.ext rfl
    rw [← hp]
    by_cases hpq : q ≤ p.val
    · rw [R₁.hσ_tail p hpq, R₂.hσ_tail p hpq]
      congr 1
      have hi : R₁.a - 1 + (p.val - (n - r - 1)) = R₂.a - 1 + (p.val - (n - r - 1)) := by omega
      have h1lt : R₁.a - 1 + (p.val - (n - r - 1)) < R₁.a + r := by have := R₁.ha_pos; have := p.isLt; omega
      exact (hs_eq _ h1lt (by omega)).trans (by congr 1; exact Fin.ext hi)
    · push Not at hpq
      by_cases hpx : p ∈ R₁.P_X
      · rcases (R₁.mem_PX_iff_exists p).mp hpx with ⟨k₁, hk₁⟩
        let k₂ : Fin R₂.a := ⟨k₁.val, by omega⟩
        have hk₂ : R₂.posX k₂ = p := (hposX_eq k₁.val k₁.isLt k₂.isLt).symm.trans hk₁
        conv_lhs => rw [← hk₁]
        conv_rhs => rw [← hk₂]
        have := k₁.isLt; have := R₁.hj; have := R₂.hj
        by_cases hkj : k₁.val < R₁.j
        · rw [R₁.hσ_X_lo k₁ hkj, R₂.hσ_X_lo k₂ (by dsimp only [k₂]; omega)]
          congr 1; exact hs_eq k₁.val (by omega) (by omega)
        · by_cases hkeq : k₁.val = R₁.j
          · have hk1j : k₁ = ⟨R₁.j, R₁.hj⟩ := Fin.ext hkeq
            have hk2j : k₂ = ⟨R₂.j, R₂.hj⟩ := Fin.ext (by dsimp only [k₂]; omega)
            rw [hk1j, hk2j, R₁.hσ_X_mid, R₂.hσ_X_mid]
          · rw [R₁.hσ_X_hi k₁ (by omega), R₂.hσ_X_hi k₂ (by dsimp only [k₂]; omega)]
            congr 1; exact hs_eq (k₁.val - 1) (by omega) (by omega)
      · have hpx2 : p ∉ R₂.P_X := hPX ▸ hpx
        rw [R₁.hagree p hpq hpx, R₂.hagree p hpq hpx2]

private lemma related_left_unique {n r : ℕ} {hr1 : 1 ≤ r} {hrn : r + 2 ≤ n}
    {π₁ π₂ : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))}
    (R₁ : Related n r hr1 hrn π₁ σ) (R₂ : Related n r hr1 hrn π₂ σ) :
    π₁ = π₂ := by
  classical
  set q := n - r - 1 with hq_def
  -- 1. Same v
  have hv : R₁.v = R₂.v := Fin.castSucc_injective n (R₁.hσ_last.symm.trans R₂.hσ_last)
  -- 2. Same p₀ (p₀ = min (pos of Fin.last n) (pos of (n - 1).castSucc))
  have hp0_char : ∀ (π : Equiv.Perm (Fin n)) (R : Related n r hr1 hrn π σ),
      R.p₀ = min (σ.symm (Fin.last n)).val (σ.symm (⟨n - 1, by omega⟩ : Fin n).castSucc).val := by
    intro π R
    have hpn : σ.symm (Fin.last n) = (R.posX ⟨R.j, R.hj⟩).castSucc := by
      apply σ.injective; rw [σ.apply_symm_apply, R.hσ_X_mid]
    rw [hpn]; simp only [Fin.val_castSucc]
    by_cases hj0 : R.j = 0
    · have hp0_eq : R.posX ⟨R.j, R.hj⟩ = ⟨R.p₀, R.p₀_lt_n⟩ := by
        have : (⟨R.j, R.hj⟩ : Fin R.a) = ⟨0, R.ha_pos⟩ := Fin.ext hj0
        rw [this, R.posX_zero]
      rw [hp0_eq]; dsimp only
      -- Also pos of n - 1 is ≥ p₀ (it's in P_X ∪ tail!)
      rcases R.σ_mem_S_iff ⟨0, by omega⟩ with ⟨p1, hp1_act, hσ1⟩
      rw [R.hs_zero] at hσ1
      have hsym : σ.symm (⟨n - 1, by omega⟩ : Fin n).castSucc = p1.castSucc := by
        apply σ.injective; rw [σ.apply_symm_apply, hσ1]
      rw [hsym]; simp only [Fin.val_castSucc]
      have hp1ge : R.p₀ ≤ p1.val := by
        rcases hp1_act with hpx | hge
        · exact ((R.hPX_spec p1).mp hpx).1
        · have := R.hp₀; omega
      exact (min_eq_left hp1ge).symm
    · have hσ0 : σ (⟨R.p₀, R.p₀_lt_n⟩ : Fin n).castSucc = (⟨n - 1, by omega⟩ : Fin n).castSucc := by
        rw [← R.posX_zero, R.hσ_X_lo ⟨0, R.ha_pos⟩ (by dsimp only; omega), R.hs_zero]
      have hsym : σ.symm (⟨n - 1, by omega⟩ : Fin n).castSucc = (⟨R.p₀, R.p₀_lt_n⟩ : Fin n).castSucc := by
        apply σ.injective; rw [σ.apply_symm_apply, hσ0]
      rw [hsym]; simp only [Fin.val_castSucc]
      have hpnge : R.p₀ ≤ (R.posX ⟨R.j, R.hj⟩).val := ((R.hPX_spec _).mp (R.posX_mem _)).1
      exact (min_eq_right hpnge).symm
  have hp0 : R₁.p₀ = R₂.p₀ := (hp0_char π₁ R₁).trans (hp0_char π₂ R₂).symm
  -- 3. Same P_X and a
  have hPX : R₁.P_X = R₂.P_X := by
    ext p; rw [R₁.hPX_spec_σ, R₂.hPX_spec_σ, hp0, hv]
  have ha : R₁.a = R₂.a := by rw [← R₁.ha_eq, ← R₂.ha_eq, hPX]
  -- 4. Same posX
  have hposX_eq : ∀ k : ℕ, (h1 : k < R₁.a) → (h2 : k < R₂.a) → R₁.posX ⟨k, h1⟩ = R₂.posX ⟨k, h2⟩ := by
    intro k h1 h2
    let f1 : Fin R₁.a → Fin n := fun x => R₁.posX (Fin.rev x)
    let f2 : Fin R₁.a → Fin n := fun x => R₂.posX (Fin.rev ⟨x.val, by omega⟩)
    have hf1 : StrictAnti f1 := fun x y hxy => R₁.posX.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hxy)
    have hf2 : StrictAnti f2 := fun x y hxy => R₂.posX.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hxy)
    have himg : Finset.univ.image f1 = Finset.univ.image f2 := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f1, f2]
      constructor
      · rintro ⟨x, rfl⟩
        have hm : R₁.posX (Fin.rev x) ∈ R₂.P_X := hPX ▸ R₁.posX_mem _
        rcases (R₂.mem_PX_iff_exists _).mp hm with ⟨k2, hk2⟩
        refine ⟨⟨(Fin.rev k2).val, by omega⟩, ?_⟩
        have : (⟨(Fin.rev k2).val, by omega⟩ : Fin R₂.a) = Fin.rev k2 := Fin.ext rfl
        rw [this, Fin.rev_rev]; exact hk2
      · rintro ⟨x, rfl⟩
        have hm : R₂.posX (Fin.rev ⟨x.val, by omega⟩) ∈ R₁.P_X := hPX.symm ▸ R₂.posX_mem _
        rcases (R₁.mem_PX_iff_exists _).mp hm with ⟨k1, hk1⟩
        exact ⟨Fin.rev k1, by simpa [Fin.rev_rev] using hk1⟩
    have hfun := strictAnti_eq_of_image_eq hf1 hf2 himg
    have hrev := congrFun hfun (Fin.rev ⟨k, h1⟩)
    simp only [f1, f2, Fin.rev_rev] at hrev
    have hfin : Fin.rev (⟨(Fin.rev ⟨k, h1⟩).val, by omega⟩ : Fin R₂.a) = ⟨k, h2⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [hfin] at hrev
    exact hrev
  -- 5. Same j (posX j = σ.symm (Fin.last n))
  have hj : R₁.j = R₂.j := by
    have h12 : R₁.posX ⟨R₁.j, R₁.hj⟩ = R₂.posX ⟨R₂.j, R₂.hj⟩ :=
      Fin.castSucc_injective n (σ.injective (R₁.hσ_X_mid.trans R₂.hσ_X_mid.symm))
    have := R₁.hj
    rw [hposX_eq R₁.j R₁.hj (by omega)] at h12
    exact congrArg Fin.val (R₂.posX.injective h12)
  -- 6. Same s (image of s is values of σ on (P_X ∪ [q, n)) \ {posX j})
  have hs_img : ∀ (π : Equiv.Perm (Fin n)) (R : Related n r hr1 hrn π σ),
      Finset.univ.image (fun i => (R.s i).castSucc) =
        ((R.P_X ∪ Finset.univ.filter (fun p : Fin n => q ≤ p.val)).image (fun p => σ p.castSucc)).erase (Fin.last n) := by
    intro π R
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.castSucc_ne_last _, ?_⟩
      rcases R.σ_mem_S_iff i with ⟨p, hp, hσp⟩
      exact ⟨p, hp, hσp⟩
    · rintro ⟨hne, p, hp, rfl⟩
      rcases R.σ_eq_s_or_last p hp with hlast | ⟨i, hi⟩
      · exact absurd hlast hne
      · exact ⟨i, hi.symm⟩
  have hs_eq : ∀ i : ℕ, (h1 : i < R₁.a + r) → (h2 : i < R₂.a + r) → R₁.s ⟨i, h1⟩ = R₂.s ⟨i, h2⟩ := by
    let g : Fin (R₁.a + r) → Fin n := fun i => R₂.s ⟨i.val, by omega⟩
    have hg_anti : StrictAnti g := fun i₁ i₂ h12 => R₂.hs_anti h12
    have himg_cast : Finset.univ.image (fun i => (R₁.s i).castSucc) =
        Finset.univ.image (fun i => (g i).castSucc) := by
      rw [hs_img π₁ R₁, hPX, ← hs_img π₂ R₂]
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
      exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩⟩
    have himg : Finset.univ.image R₁.s = Finset.univ.image g := by
      ext y
      have h := Finset.ext_iff.mp himg_cast y.castSucc
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at h ⊢
      constructor
      · rintro ⟨i, hi⟩
        rcases h.mp ⟨i, by rw [hi]⟩ with ⟨i', hi'⟩
        exact ⟨i', Fin.castSucc_injective n hi'⟩
      · rintro ⟨i, hi⟩
        rcases h.mpr ⟨i, by rw [hi]⟩ with ⟨i', hi'⟩
        exact ⟨i', Fin.castSucc_injective n hi'⟩
    have hfun := strictAnti_eq_of_image_eq R₁.hs_anti hg_anti himg
    intro i h1 h2
    exact congrFun hfun ⟨i, h1⟩
  -- Now π₁ = π₂ pointwise!
  apply Equiv.ext; intro p
  by_cases hpq : p.val = q
  · have hpeq : p = ⟨q, by omega⟩ := Fin.ext hpq
    rw [hpeq, R₁.hπ_q, R₂.hπ_q, hv]
  · by_cases hpT : q < p.val
    · rw [R₁.hπ_T p hpT, R₂.hπ_T p hpT]
      have hidx : R₁.a - R₁.j + (p.val - (n - r)) = R₂.a - R₂.j + (p.val - (n - r)) := by omega
      have h1lt : R₁.a - R₁.j + (p.val - (n - r)) < R₁.a + r := by have := R₁.hj; have := p.isLt; omega
      exact (hs_eq _ h1lt (by omega)).trans (by congr 1; exact Fin.ext hidx)
    · have hplt : p.val < q := by omega
      by_cases hpx : p ∈ R₁.P_X
      · rcases (R₁.mem_PX_iff_exists p).mp hpx with ⟨k₁, hk₁⟩
        let k₂ : Fin R₂.a := ⟨k₁.val, by omega⟩
        have hk₂ : R₂.posX k₂ = p := (hposX_eq k₁.val k₁.isLt k₂.isLt).symm.trans hk₁
        conv_lhs => rw [← hk₁]
        conv_rhs => rw [← hk₂]
        have := k₁.isLt; have := R₁.hj; have := R₂.hj
        by_cases hka : k₁.val < R₁.a - R₁.j
        · rw [R₁.hπ_X_hi k₁ hka, R₂.hπ_X_hi k₂ (by dsimp only [k₂]; omega)]
          exact hs_eq k₁.val (by omega) (by omega)
        · rw [R₁.hπ_X_lo k₁ (by omega), R₂.hπ_X_lo k₂ (by dsimp only [k₂]; omega)]
          exact hs_eq (k₁.val + r) (by omega) (by omega)
      · have hpx2 : p ∉ R₂.P_X := hPX ▸ hpx
        have h1 := R₁.hagree p hplt hpx
        have h2 := R₂.hagree p hplt hpx2
        exact Fin.castSucc_injective n (h1.symm.trans h2)

private lemma card_E_eq_card_P {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    (E n r).card = (P (n + 1) (r + 2)).card := by
  classical
  by_cases hrn2 : r + 2 ≤ n
  · refine Finset.card_bij
      (fun π hπ => (exists_related_of_mem_E hr1 hrn2 hπ).choose) ?_ ?_ ?_
    · intro π hπ
      rcases (exists_related_of_mem_E hr1 hrn2 hπ).choose_spec with ⟨R⟩
      exact R.mem_P hπ
    · intro π₁ hπ₁ π₂ hπ₂ heq
      rcases (exists_related_of_mem_E hr1 hrn2 hπ₁).choose_spec with ⟨R₁⟩
      rcases (exists_related_of_mem_E hr1 hrn2 hπ₂).choose_spec with ⟨R₂⟩
      rw [heq] at R₁
      exact related_left_unique R₁ R₂
    · intro σ hσ
      rcases exists_related_of_mem_P hr1 hrn2 hσ with ⟨π, ⟨R⟩⟩
      have hπ : π ∈ E n r := R.mem_E hσ
      refine ⟨π, hπ, ?_⟩
      rcases (exists_related_of_mem_E hr1 hrn2 hπ).choose_spec with ⟨R'⟩
      exact related_right_unique R' R
  · -- Edge case: r = n - 1, so BOTH E n (n - 1) and P (n + 1) (n + 1) are empty!
    have hE0 : E n r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      simp only [E, P, I, D, Finset.mem_filter] at hπ
      rcases hπ with ⟨⟨⟨⟨_, hdec⟩, _⟩, _, hpos⟩, hnotdec⟩
      -- p_max < n - r = 1, so p_max = 0, so π 0 = n - 1!
      have hp0 : π.symm ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hπ0 : π ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by rw [← hp0, π.apply_symm_apply]
      apply hnotdec
      refine ⟨by omega, fun i j _ hij => ?_⟩
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, hπ0]
        have hne : π j ≠ ⟨n - 1, by omega⟩ := fun heq => by
          have := π.injective (heq.trans hπ0.symm); have : j.val = 0 := congrArg Fin.val this
          change i.val < j.val at hij; omega
        exact fin_lt_max_of_ne (by omega) hne
      · exact hdec.2 i j (by omega) hij
    have hP0 : P (n + 1) (r + 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      simp only [P, Finset.mem_filter] at hσ
      rcases hσ.2 with ⟨_, hlt⟩
      omega
    rw [hE0, hP0, Finset.card_empty, Finset.card_empty]

/-! ### Part 6: Closed form for `|I n r|` and final assembly -/

private lemma card_I_eq_R : ∀ d r : ℕ, 1 ≤ r → ((I (r + d) r).card : ℚ) = R r d := by
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [Nat.add_zero, card_I_diag hr, R_pos_zero hr]
    simp
  | succ d ihd =>
    intro r hr
    induction r with
    | zero => omega
    | succ r ihr =>
      by_cases hr0 : r = 0
      · subst hr0
        have h1 : (I (1 + (d + 1)) 1).card = (Hit (1 + (d + 1)) 1).card + (P (1 + (d + 1)) 1).card :=
          card_I_eq_hit_add_P (le_refl 1) (by omega)
        have h2 : (Hit (1 + (d + 1)) 1).card = 0 := card_Hit_r1 (by omega)
        have h3 : (P (1 + (d + 1)) 1).card = (I (1 + (d + 1)) 2).card + (E (1 + (d + 1)) 1).card :=
          card_P_eq_I_succ_add_E (le_refl 1) (by omega)
        have h4 : (E (1 + (d + 1)) 1).card = (P (1 + (d + 1) + 1) 3).card :=
          card_E_eq_card_P (le_refl 1) (by omega)
        have h5 : (I (1 + (d + 1) + 1) 3).card =
            (Hit (1 + (d + 1) + 1) 3).card + (P (1 + (d + 1) + 1) 3).card :=
          card_I_eq_hit_add_P (by omega) (by omega)
        have h6 : (Hit (1 + (d + 1) + 1) 3).card = (I (1 + (d + 1)) 2).card := by
          have := card_Hit_eq_I_pred (n := 1 + (d + 1) + 1) (r := 3) (by omega) (by omega)
          simpa using this
        have hnat : (I (1 + (d + 1)) 1).card = (I (3 + d) 3).card := by
          have hidx : 1 + (d + 1) + 1 = 3 + d := by omega
          rw [hidx] at h4 h5 h6
          omega
        rw [hnat, ihd 3 (by omega)]
        have hrec := R_rec (r := 1) (d := d + 1) (le_refl 1) (by omega)
        rw [show (1 : ℕ) - 1 = 0 by rfl, R_zero_succ d, zero_add] at hrec
        simpa using hrec.symm
      · have hr1 : 1 ≤ r := by omega
        have h1 : (I (r + 1 + (d + 1)) (r + 1)).card =
            (Hit (r + 1 + (d + 1)) (r + 1)).card + (P (r + 1 + (d + 1)) (r + 1)).card :=
          card_I_eq_hit_add_P (by omega) (by omega)
        have h2 : (Hit (r + 1 + (d + 1)) (r + 1)).card = (I (r + (d + 1)) r).card := by
          have := card_Hit_eq_I_pred (n := r + 1 + (d + 1)) (r := r + 1) (by omega) (by omega)
          have hn1 : r + 1 + (d + 1) - 1 = r + (d + 1) := by omega
          have hr' : r + 1 - 1 = r := by omega
          rw [hn1, hr'] at this
          exact this
        have h3 : (P (r + 1 + (d + 1)) (r + 1)).card =
            (I (r + 1 + (d + 1)) (r + 2)).card + (E (r + 1 + (d + 1)) (r + 1)).card :=
          card_P_eq_I_succ_add_E (by omega) (by omega)
        have h4 : (E (r + 1 + (d + 1)) (r + 1)).card = (P (r + 1 + (d + 1) + 1) (r + 3)).card :=
          card_E_eq_card_P (by omega) (by omega)
        have h5 : (I (r + 1 + (d + 1) + 1) (r + 3)).card =
            (Hit (r + 1 + (d + 1) + 1) (r + 3)).card + (P (r + 1 + (d + 1) + 1) (r + 3)).card :=
          card_I_eq_hit_add_P (by omega) (by omega)
        have h6 : (Hit (r + 1 + (d + 1) + 1) (r + 3)).card = (I (r + 1 + (d + 1)) (r + 2)).card := by
          have := card_Hit_eq_I_pred (n := r + 1 + (d + 1) + 1) (r := r + 3) (by omega) (by omega)
          have hn1 : r + 1 + (d + 1) + 1 - 1 = r + 1 + (d + 1) := by omega
          have hr' : r + 3 - 1 = r + 2 := by omega
          rw [hn1, hr'] at this
          exact this
        have hnat : (I (r + 1 + (d + 1)) (r + 1)).card =
            (I (r + (d + 1)) r).card + (I ((r + 3) + d) (r + 3)).card := by
          have hidx : r + 1 + (d + 1) + 1 = (r + 3) + d := by omega
          rw [hidx] at h4 h5 h6
          omega
        rw [hnat, Nat.cast_add, ihr hr1, ihd (r + 3) (by omega)]
        have hrec := R_rec (r := r + 1) (d := d + 1) (by omega) (by omega)
        have ha1 : r + 1 - 1 = r := by omega
        have ha2 : r + 1 + 2 = r + 3 := by omega
        have ha3 : d + 1 - 1 = d := by omega
        rw [ha1, ha2, ha3] at hrec
        exact hrec.symm

private lemma card_D_eq_I_add_D_succ {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ((D n r).card : ℚ) = ((I n r).card : ℚ) + ((D n (r + 1)).card : ℚ) := by
  classical
  by_cases heq : r = n
  · subst heq
    have hD0 : D r (r + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      simp only [D, Finset.mem_filter] at hπ
      have := hπ.2.1
      omega
    have hDr : (D r r).card = (I r r).card := by
      rw [card_D_decomp hr1 (le_refl r)]
      simp [card_Av_zero]
    rw [hD0, hDr]; simp
  · have hrlt : r < n := by omega
    have hD1 : ((D n r).card : ℚ) =
        ∑ c ∈ Finset.range (n - r + 1), ((Av c).card : ℚ) * ((I (n - c) r).card : ℚ) := by
      rw [card_D_decomp hr1 hrn]; push_cast; rfl
    have hD2 : ((D n (r + 1)).card : ℚ) =
        ∑ b ∈ Finset.range (n - r), ((Av b).card : ℚ) * ((I (n - b) (r + 1)).card : ℚ) := by
      have := card_D_decomp (n := n) (r := r + 1) (by omega) (by omega)
      have hsub : n - (r + 1) + 1 = n - r := by omega
      rw [hsub] at this
      rw [this]; push_cast; rfl
    rw [hD1, hD2]
    -- Peel off c = 0 from the first sum!
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, card_Av_zero, Nat.cast_one, one_mul]
    rw [add_comm]
    congr 1
    -- Show ∑ c' < n - r, Av (c' + 1) * I (n - (c' + 1)) r = ∑ b < n - r, Av b * I (n - b) (r + 1)
    have hstep1 : ∑ c' ∈ Finset.range (n - r), ((Av (c' + 1)).card : ℚ) * ((I (n - (c' + 1)) r).card : ℚ) =
        ∑ c' ∈ Finset.range (n - r),
          ∑ b ∈ Finset.range (c' + 1),
            ((Av b).card : ℚ) * (((I (c' + 1 - b) 1).card : ℚ) * ((I (n - (c' + 1)) r).card : ℚ)) := by
      apply Finset.sum_congr rfl
      intro c' _
      rw [card_Av_decomp (by omega : 1 ≤ c' + 1)]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _; ring
    rw [hstep1]
    -- Swap sums via sigma over {(b, c') | b ≤ c' < n - r} ↔ {(b, a) | b < n - r, a < n - r - b}
    have hswap : ∑ c' ∈ Finset.range (n - r),
          ∑ b ∈ Finset.range (c' + 1),
            ((Av b).card : ℚ) * (((I (c' + 1 - b) 1).card : ℚ) * ((I (n - (c' + 1)) r).card : ℚ)) =
        ∑ b ∈ Finset.range (n - r),
          ∑ a ∈ Finset.range (n - r - b),
            ((Av b).card : ℚ) * (((I (a + 1) 1).card : ℚ) * ((I (n - (b + a + 1)) r).card : ℚ)) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨c', b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨c₁, b₁⟩ hp₁ ⟨c₂, b₂⟩ hp₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        have hb : b₁ = b₂ := congrArg Sigma.fst heq
        subst hb
        have hc : c₁ - b₁ = c₂ - b₁ := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using heq
        have : c₁ = c₂ := by omega
        subst this; rfl
      · intro ⟨b, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        refine ⟨⟨b + a, b⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · congr 1; dsimp only; omega
      · intro ⟨c', b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have h1 : c' + 1 - b = c' - b + 1 := by omega
        have h2 : b + (c' - b) + 1 = c' + 1 := by omega
        rw [h1, h2]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro b hb
    have hblt : b < n - r := Finset.mem_range.mp hb
    rw [← Finset.mul_sum]
    congr 1
    -- ∑ a < n - r - b, I (a + 1) 1 * I (n - (b + a + 1)) r = I (n - b) (r + 1)
    set d := n - r - b - 1 with hd_def
    have hrange : n - r - b = d + 1 := by omega
    rw [hrange]
    have hterm : ∑ a ∈ Finset.range (d + 1),
        ((I (a + 1) 1).card : ℚ) * ((I (n - (b + a + 1)) r).card : ℚ) =
        ∑ a ∈ Finset.range (d + 1), R 1 a * R r (d - a) := by
      apply Finset.sum_congr rfl
      intro a ha
      have halt : a < d + 1 := Finset.mem_range.mp ha
      have h1 : a + 1 = 1 + a := by omega
      have h2 : n - (b + a + 1) = r + (d - a) := by omega
      rw [h1, h2, card_I_eq_R a 1 (le_refl 1), card_I_eq_R (d - a) r hr1]
    rw [hterm, R_conv d r]
    have hnb : n - b = (r + 1) + d := by omega
    rw [hnb, card_I_eq_R d (r + 1) (by omega)]

private lemma main_proof : ∀ n k : ℕ, 1 ≤ k → k ≤ n → (count n k : ℚ) = T (n - 1) (k - 1) := by
  intro n k hk1 hkn
  set r := n - k + 1 with hr_def
  set d := k - 1 with hd_def
  have h1 : (count n k : ℚ) + ((D n (r + 1)).card : ℚ) = ((D n r).card : ℚ) := by
    have hnat := count_add_D_succ hk1 hkn
    have hr1 : r + 1 = n - k + 2 := by omega
    rw [← hr1] at hnat
    exact_mod_cast hnat
  have h2 := card_D_eq_I_add_D_succ (n := n) (r := r) (by omega) (by omega)
  have h3 : (count n k : ℚ) = ((I n r).card : ℚ) := by linarith
  have hnrd : n = r + d := by omega
  rw [h3]
  have hI : ((I n r).card : ℚ) = R r d := by rw [hnrd]; exact card_I_eq_R d r (by omega)
  rw [hI, hr_def, hd_def, R_eq_T hk1 hkn]

end OeisA069269Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a069269.main :=
  OeisA069269Proof.main_proof
