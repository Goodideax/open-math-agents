import OMAReductions.R_oeis_a319940_R1

/-!
# Proof of `oeis-a319940.R1.H2`

For even `n > 2`, extracts the defining recursion for `a_n = [x^n] A(x)` from
`[x^n] exp(-n A(x)) / (1 - n x)^n = 0`, clears the odd part `D` of `n!`, and verifies
by a 2-adic valuation comparison (plus Freshman's dream in `(ZMod 2)⟦X⟧` when `n ≡ 2 (mod 4)`
and `k = 2^m`) that every term on the right-hand side is an even integer.
-/

open Finset PowerSeries
open scoped BigOperators

namespace OMA.Proof_oeis_a319940_R1_H2

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {f : PowerSeries R}
    (h0 : constantCoeff f = 0) : ∀ {d e : ℕ}, e < d → coeff e (f ^ d) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, e, h => by
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h2 : e - i = 0
    · rw [h2, coeff_zero_eq_constantCoeff, h0, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt h0 (d := d) (e := i) (by omega), zero_mul]

private lemma coeff_pow_congr_lt {R : Type*} [CommRing R] {f g : PowerSeries R} {N : ℕ}
    (hfg : ∀ j < N, coeff j f = coeff j g) :
    ∀ (d : ℕ) {e : ℕ}, e < N → coeff e (f ^ d) = coeff e (g ^ d)
  | 0, e, _ => by simp
  | d + 1, e, he => by
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_pow_congr_lt hfg d (by omega), hfg (e - i) (by omega)]

private lemma coeff_pow_congr_le {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0) {N : ℕ}
    (hfg : ∀ j < N, coeff j f = coeff j g) {d : ℕ} (hd : 2 ≤ d) :
    coeff N (f ^ d) = coeff N (g ^ d) := by
  have hd1 : d = (d - 1) + 1 := by omega
  rw [hd1, pow_succ, pow_succ, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases h2 : N - i = 0
  · rw [h2, coeff_zero_eq_constantCoeff, hf0, hg0, mul_zero, mul_zero]
  · by_cases h1 : i = 0
    · rw [h1, coeff_pow_eq_zero_of_lt hf0 (by omega), coeff_pow_eq_zero_of_lt hg0 (by omega),
        zero_mul, zero_mul]
    · rw [coeff_pow_congr_lt hfg (d - 1) (by omega), hfg (N - i) (by omega)]

private lemma coeff_subst_exp_C_mul {A : PowerSeries ℚ} (h0 : constantCoeff A = 0)
    (c : ℚ) (r : ℕ) :
    coeff r (PowerSeries.subst (C c * A) (PowerSeries.exp ℚ)) =
      ∑ k ∈ Finset.range (r + 1), (c ^ k / (k.factorial : ℚ)) * coeff r (A ^ k) := by
  have h0' : constantCoeff (C c * A) = 0 := by simp [h0]
  have hb : HasSubst (C c * A) := HasSubst.of_constantCoeff_zero' h0'
  rw [coeff_subst' hb]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (r + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, mul_pow,
      ← map_pow, coeff_C_mul]
    ring
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hk
    rw [coeff_pow_eq_zero_of_lt h0' (by omega), smul_zero]

private lemma inv_one_sub_C_mul_X (c : ℚ) :
    (1 - C c * (X : PowerSeries ℚ))⁻¹ = PowerSeries.mk (fun j => c ^ j) := by
  have hc : constantCoeff (1 - C c * (X : PowerSeries ℚ)) ≠ 0 := by simp
  rw [inv_eq_iff_mul_eq_one hc]
  ext j
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_one, if_neg (Nat.succ_ne_zero j)]
    have hterm : ∀ i ∈ Finset.range (j + 2),
        coeff i (PowerSeries.mk (fun k => c ^ k)) * coeff (j + 1 - i) (1 - C c * X) =
          if i = j + 1 then c ^ (j + 1) else if i = j then -(c ^ (j + 1)) else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [coeff_mk, map_sub, coeff_one, coeff_C_mul, coeff_X]
      by_cases hi1 : i = j + 1
      · rw [hi1]; simp
      · by_cases hi2 : i = j
        · rw [hi2]
          have hsub : j + 1 - j = 1 := by omega
          rw [hsub, if_neg (by omega), if_pos rfl]
          simp [pow_succ]
        · have hne0 : j + 1 - i ≠ 0 := by omega
          have hne1 : j + 1 - i ≠ 1 := by omega
          simp [if_neg hi1, if_neg hi2, if_neg hne0, if_neg hne1]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ x ∈ Finset.range j,
        (if x = j + 1 then c ^ (j + 1) else if x = j then -(c ^ (j + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hzero, if_neg (by omega), if_pos rfl, if_pos rfl]
    ring

private lemma coeff_zero_inv_one_sub_C_mul_X_pow (c : ℚ) (d : ℕ) :
    coeff 0 (((1 - C c * (X : PowerSeries ℚ)) ^ d)⁻¹) = 1 := by
  rw [coeff_zero_eq_constantCoeff, constantCoeff_inv, map_pow]
  simp

private lemma exists_int_coeff_inv_one_sub_C_mul_X_pow (c : ℚ) :
    ∀ (d m : ℕ), ∃ b : ℤ, coeff m (((1 - C c * (X : PowerSeries ℚ)) ^ d)⁻¹) = (b : ℚ) * c ^ m
  | 0, m => by
    cases m with
    | zero => exact ⟨1, by simp⟩
    | succ m => exact ⟨0, by simp [coeff_one]⟩
  | d + 1, m => by
    rw [pow_succ, PowerSeries.mul_inv_rev, mul_comm, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    choose b hb using exists_int_coeff_inv_one_sub_C_mul_X_pow c d
    refine ⟨∑ i ∈ Finset.range (m + 1), b i, ?_⟩
    rw [Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hb i, inv_one_sub_C_mul_X, coeff_mk, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]

private lemma coeff_one_and_two {A : PowerSeries ℚ} (hA : OMA.S_oeis_a319940.IsSol A) :
    coeff 1 A = 1 ∧ coeff 2 A = 3 := by
  have h0 : constantCoeff A = 0 := hA.1
  have h1 : coeff 1 A = 1 := by
    have heq := hA.2 1 (by omega)
    rw [pow_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at heq
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at heq
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_one] at heq
    rw [coeff_subst_exp_C_mul h0 (-1) 0, coeff_subst_exp_C_mul h0 (-1) 1,
      inv_one_sub_C_mul_X] at heq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, coeff_one, coeff_mk,
      one_mul, coeff_zero_eq_constantCoeff, map_one] at heq
    norm_num at heq
    linarith
  have h2 : coeff 2 A = 3 := by
    have heq := hA.2 2 (by omega)
    have hinv2 : ((1 - C (2 : ℚ) * (X : PowerSeries ℚ)) ^ 2)⁻¹ =
        PowerSeries.mk (fun j => (2 : ℚ) ^ j) * PowerSeries.mk (fun j => (2 : ℚ) ^ j) := by
      rw [pow_two, PowerSeries.mul_inv_rev, inv_one_sub_C_mul_X]
    have hc20 : coeff 0 (((1 - C (2 : ℚ) * (X : PowerSeries ℚ)) ^ 2)⁻¹) = 1 := by
      rw [hinv2, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp
    have hc21 : coeff 1 (((1 - C (2 : ℚ) * (X : PowerSeries ℚ)) ^ 2)⁻¹) = 4 := by
      rw [hinv2, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp; norm_num
    have hc22 : coeff 2 (((1 - C (2 : ℚ) * (X : PowerSeries ℚ)) ^ 2)⁻¹) = 12 := by
      rw [hinv2, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp; norm_num
    have hA22 : coeff 2 (A ^ 2) = 1 := by
      rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp [coeff_zero_eq_constantCoeff, h0, h1]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at heq
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at heq
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
      Nat.sub_self] at heq
    rw [hc22, hc21, hc20, coeff_subst_exp_C_mul h0 (-2) 0, coeff_subst_exp_C_mul h0 (-2) 1,
      coeff_subst_exp_C_mul h0 (-2) 2] at heq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one, coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0),
      if_neg (by decide : (2 : ℕ) ≠ 0), one_mul, mul_zero, h1, hA22] at heq
    norm_num at heq
    linarith
  exact ⟨h1, h2⟩

private lemma padicValNat_two_factorial_le_and_eq :
    ∀ k : ℕ, 1 ≤ k →
      padicValNat 2 k.factorial ≤ k - 1 ∧
      (padicValNat 2 k.factorial = k - 1 → ∃ m, k = 2 ^ m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.factorial_one, padicValNat_one_right, Nat.sub_self, le_refl, true_and]
      exact fun _ => ⟨0, by norm_num⟩
    · have hhalf_pos : 1 ≤ k / 2 := by omega
      have hhalf_lt : k / 2 < k := by omega
      obtain ⟨hle, heq⟩ := ih (k / 2) hhalf_lt hhalf_pos
      have hv : padicValNat 2 k.factorial = padicValNat 2 (k / 2).factorial + k / 2 := by
        rw [← padicValNat_mul_div_factorial (p := 2) k, padicValNat_factorial_mul]
      constructor
      · omega
      · intro h
        have heven : k = 2 * (k / 2) := by omega
        obtain ⟨m, hm⟩ := heq (by omega)
        exact ⟨m + 1, by rw [heven, hm, pow_succ']⟩

private lemma zmod2_add_self (f : PowerSeries (ZMod 2)) : f + f = 0 := by
  ext j
  simp only [map_add, map_zero]
  have h : coeff j f + coeff j f = 2 * coeff j f := (two_mul _).symm
  rw [h, show (2 : ZMod 2) = 0 by decide, zero_mul]

private lemma zmod2_add_sq (a b : PowerSeries (ZMod 2)) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [zmod2_add_self, add_zero]

private lemma zmod2_X_add_X_sq_pow_two_pow (m : ℕ) :
    ((X : PowerSeries (ZMod 2)) + X ^ 2) ^ (2 ^ m) = X ^ (2 ^ m) + X ^ (2 ^ (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ 2 m, pow_mul, ih, zmod2_add_sq, ← pow_mul, ← pow_mul,
      ← pow_succ 2 m, ← pow_succ 2 (m + 1)]

private lemma dvd_coeff_pow_two_pow {AZ : PowerSeries ℤ} {n m : ℕ}
    (h0 : constantCoeff AZ = 0)
    (h1 : coeff 1 AZ = 1) (h2 : coeff 2 AZ = 3)
    (hprev : ∀ j, 2 < j → j < n → coeff j AZ % 2 = 0)
    (hn : 2 < n) (hn4 : ¬ 4 ∣ n) (hm : 1 ≤ m) :
    (2 : ℤ) ∣ coeff n (AZ ^ (2 ^ m)) := by
  let φ := Int.castRingHom (ZMod 2)
  let A2 : PowerSeries (ZMod 2) := PowerSeries.map φ AZ
  have hA20 : constantCoeff A2 = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    change coeff 0 (PowerSeries.map φ AZ) = 0
    rw [coeff_map, coeff_zero_eq_constantCoeff, h0, map_zero]
  have hX0 : constantCoeff ((X : PowerSeries (ZMod 2)) + X ^ 2) = 0 := by simp
  have hagree : ∀ j < n, coeff j A2 = coeff j ((X : PowerSeries (ZMod 2)) + X ^ 2) := by
    intro j hj
    rw [coeff_map, map_add, coeff_X, coeff_X_pow]
    match j with
    | 0 => simp [coeff_zero_eq_constantCoeff, h0]
    | 1 => simp [h1]
    | 2 =>
      rw [h2]
      decide
    | j + 3 =>
      have hmod : coeff (j + 3) AZ % 2 = 0 := hprev (j + 3) (by omega) hj
      have hdvd : (2 : ℤ) ∣ coeff (j + 3) AZ := Int.dvd_of_emod_eq_zero hmod
      have hzero : φ (coeff (j + 3) AZ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
      rw [hzero, if_neg (by omega), if_neg (by omega), add_zero]
  have hpow2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hne : ∀ t : ℕ, n ≠ 2 ^ t := by
    intro t ht
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have : t ≤ 1 := by omega
      interval_cases t <;> omega
    apply hn4
    rw [ht]
    exact pow_dvd_pow 2 ht2
  have hcoeff : coeff n (A2 ^ (2 ^ m)) = 0 := by
    rw [coeff_pow_congr_le hA20 hX0 hagree hpow2, zmod2_X_add_X_sq_pow_two_pow,
      map_add, coeff_X_pow, coeff_X_pow, if_neg (hne m), if_neg (hne (m + 1)), add_zero]
  have hmap : φ (coeff n (AZ ^ (2 ^ m))) = 0 := by
    rw [← coeff_map, map_pow]
    exact hcoeff
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hmap

end OMA.Proof_oeis_a319940_R1_H2

open Finset PowerSeries OMA.Proof_oeis_a319940_R1_H2
open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a319940_R1.H2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro A hA hint n hn heven hprev
  have hA0 : constantCoeff A = 0 := hA.1
  have hn0 : 0 < n := by omega
  have h2n : 2 ∣ n := even_iff_two_dvd.mp heven
  let AZ : PowerSeries ℤ := PowerSeries.mk (fun j => (coeff j A).num)
  have hAmap : A = PowerSeries.map (Int.castRingHom ℚ) AZ := by
    ext j
    rw [coeff_map, coeff_mk]
    exact (Rat.coe_int_num_of_den_eq_one (hint j)).symm
  have hAZ_coeff : ∀ j : ℕ, ((coeff j AZ : ℤ) : ℚ) = coeff j A := by
    intro j
    rw [hAmap, coeff_map]
    rfl
  have hAZ0 : constantCoeff AZ = 0 := by
    have : ((constantCoeff AZ : ℤ) : ℚ) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, hAZ_coeff 0, coeff_zero_eq_constantCoeff, hA0]
    exact_mod_cast this
  have hA12 := coeff_one_and_two hA
  have hAZ1 : coeff 1 AZ = 1 := by
    have : ((coeff 1 AZ : ℤ) : ℚ) = 1 := by rw [hAZ_coeff 1, hA12.1]
    exact_mod_cast this
  have hAZ2 : coeff 2 AZ = 3 := by
    have : ((coeff 2 AZ : ℤ) : ℚ) = 3 := by rw [hAZ_coeff 2, hA12.2]
    exact_mod_cast this
  have hpow_cast : ∀ k r : ℕ, coeff r (A ^ k) = ((coeff r (AZ ^ k) : ℤ) : ℚ) := by
    intro k r
    rw [hAmap, ← map_pow, coeff_map]
    rfl
  -- Extract the odd part `D` of `n!`
  let E : ℕ := padicValNat 2 n.factorial
  let D : ℕ := n.factorial / 2 ^ E
  have hED : 2 ^ E * D = n.factorial := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hD_odd : ¬ 2 ∣ D := by
    intro h2D
    apply pow_succ_padicValNat_not_dvd (p := 2) (Nat.factorial_ne_zero n)
    obtain ⟨t, ht⟩ := h2D
    exact ⟨t, by change n.factorial = 2 ^ (E + 1) * t; rw [← hED, ht]; ring⟩
  -- For each `k ≤ n`, `D / oddPart(k!)` is an exact natural number `qk k`
  let ek : ℕ → ℕ := fun k => padicValNat 2 k.factorial
  let dk : ℕ → ℕ := fun k => k.factorial / 2 ^ ek k
  let qk : ℕ → ℕ := fun k => D / dk k
  have hdk_eq : ∀ k : ℕ, 2 ^ ek k * dk k = k.factorial := fun k =>
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have hqk_mul : ∀ k ≤ n, dk k * qk k = D := by
    intro k hk
    have hdk_odd : ¬ 2 ∣ dk k := by
      intro h2d
      apply pow_succ_padicValNat_not_dvd (p := 2) (Nat.factorial_ne_zero k)
      obtain ⟨t, ht⟩ := h2d
      exact ⟨t, by change k.factorial = 2 ^ (ek k + 1) * t; rw [← hdk_eq k, ht]; ring⟩
    have hcop : Nat.Coprime (dk k) (2 ^ E) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hdk_odd).symm).pow_right E
    have hdvd_fact : dk k ∣ 2 ^ E * D := by
      rw [hED]
      exact dvd_trans ⟨2 ^ ek k, by rw [mul_comm, hdk_eq k]⟩ (Nat.factorial_dvd_factorial hk)
    exact Nat.mul_div_cancel' (hcop.dvd_of_dvd_mul_left hdvd_fact)
  have hD_div_fact : ∀ k ≤ n, (D : ℚ) / (k.factorial : ℚ) = (qk k : ℚ) / (2 ^ ek k : ℚ) := by
    intro k hk
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2e : (2 ^ ek k : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff hkf h2e]
    have hnat : D * 2 ^ ek k = qk k * k.factorial := by
      rw [← hqk_mul k hk, ← hdk_eq k]
      ring
    exact_mod_cast hnat
  -- Integer coefficients for `((1 - n X)^n)⁻¹`
  choose b hb using exists_int_coeff_inv_one_sub_C_mul_X_pow (n : ℚ) n
  -- Expand `[x^n] exp(-n A(x)) / (1 - n x)^n = 0`
  have hmain := hA.2 n hn0
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmain
  rw [Finset.sum_range_succ] at hmain
  simp only [Nat.sub_self] at hmain
  rw [coeff_zero_inv_one_sub_C_mul_X_pow, mul_one, coeff_subst_exp_C_mul hA0 (-(n : ℚ)) n] at hmain
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
        ((-(n : ℚ)) ^ k / (k.factorial : ℚ)) * coeff n (A ^ k) =
      -(n : ℚ) * coeff n A +
        ∑ k ∈ Finset.Ico 2 (n + 1),
          ((-(n : ℚ)) ^ k / (k.factorial : ℚ)) * coeff n (A ^ k) := by
    have hdecomp : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Ico 2 (n + 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hdecomp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
      coeff_one, if_neg (by omega : n ≠ 0), mul_zero, zero_add]
  rw [hsplit] at hmain
  -- Solve for `D * coeff n A` in `ℚ`
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat_eq :
      (D : ℚ) * coeff n A =
        (∑ k ∈ Finset.Ico 2 (n + 1),
          (-1 : ℚ) ^ k * (qk k : ℚ) * ((n ^ (k - 1) : ℚ) / (2 ^ ek k : ℚ)) *
            ((coeff n (AZ ^ k) : ℤ) : ℚ)) +
        ∑ r ∈ Finset.range n,
          ∑ k ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ k * (qk k : ℚ) * ((n ^ (k + (n - 1 - r)) : ℚ) / (2 ^ ek k : ℚ)) *
              (b (n - r) : ℚ) * ((coeff r (AZ ^ k) : ℤ) : ℚ) := by
    have hna : (n : ℚ) * coeff n A =
        (∑ k ∈ Finset.Ico 2 (n + 1),
          ((-(n : ℚ)) ^ k / (k.factorial : ℚ)) * coeff n (A ^ k)) +
        ∑ r ∈ Finset.range n,
          coeff r (PowerSeries.subst (C (-(n : ℚ)) * A) (PowerSeries.exp ℚ)) *
            coeff (n - r) (((1 - C (n : ℚ) * X) ^ n)⁻¹) := by
      linarith
    have hmul : (D : ℚ) * coeff n A = ((D : ℚ) / (n : ℚ)) * ((n : ℚ) * coeff n A) := by
      field_simp [hnQ]
    rw [hmul, hna, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [hpow_cast k n, neg_eq_neg_one_mul, mul_pow]
      have hnpow : (n : ℚ) ^ k = (n : ℚ) * (n : ℚ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hnpow]
      have hDf := hD_div_fact k (by omega)
      calc
        (D : ℚ) / (n : ℚ) * ((-1 : ℚ) ^ k * ((n : ℚ) * (n : ℚ) ^ (k - 1)) / (k.factorial : ℚ) *
            ((coeff n (AZ ^ k) : ℤ) : ℚ))
          = (-1 : ℚ) ^ k * ((D : ℚ) / (k.factorial : ℚ)) * (n : ℚ) ^ (k - 1) *
              ((coeff n (AZ ^ k) : ℤ) : ℚ) := by field_simp [hnQ]
        _ = (-1 : ℚ) ^ k * (qk k : ℚ) * ((n ^ (k - 1) : ℚ) / (2 ^ ek k : ℚ)) *
              ((coeff n (AZ ^ k) : ℤ) : ℚ) := by rw [hDf]; ring
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [coeff_subst_exp_C_mul hA0 (-(n : ℚ)) r, hb (n - r), Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hpow_cast k r, neg_eq_neg_one_mul, mul_pow]
      have hnpow : (n : ℚ) ^ k * (n : ℚ) ^ (n - r) = (n : ℚ) * (n : ℚ) ^ (k + (n - 1 - r)) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      have hDf := hD_div_fact k (by omega)
      calc
        (D : ℚ) / (n : ℚ) * (((-1 : ℚ) ^ k * (n : ℚ) ^ k / (k.factorial : ℚ)) *
            ((coeff r (AZ ^ k) : ℤ) : ℚ) * ((b (n - r) : ℚ) * (n : ℚ) ^ (n - r)))
          = (-1 : ℚ) ^ k * ((D : ℚ) / (k.factorial : ℚ)) *
              ((n : ℚ) ^ k * (n : ℚ) ^ (n - r) / (n : ℚ)) *
              (b (n - r) : ℚ) * ((coeff r (AZ ^ k) : ℤ) : ℚ) := by ring
        _ = (-1 : ℚ) ^ k * ((D : ℚ) / (k.factorial : ℚ)) * (n : ℚ) ^ (k + (n - 1 - r)) *
              (b (n - r) : ℚ) * ((coeff r (AZ ^ k) : ℤ) : ℚ) := by
                rw [hnpow, mul_div_cancel_left₀ _ hnQ]
        _ = (-1 : ℚ) ^ k * (qk k : ℚ) * ((n ^ (k + (n - 1 - r)) : ℚ) / (2 ^ ek k : ℚ)) *
              (b (n - r) : ℚ) * ((coeff r (AZ ^ k) : ℤ) : ℚ) := by rw [hDf]; ring
  -- Divisibility of every `n ^ (...)` by `2 ^ ek k`
  have hdvd1 : ∀ k ∈ Finset.Ico 2 (n + 1), 2 ^ ek k ∣ n ^ (k - 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hle : ek k ≤ k - 1 := (padicValNat_two_factorial_le_and_eq k (by omega)).1
    exact (pow_dvd_pow 2 hle).trans (pow_dvd_pow_of_dvd h2n (k - 1))
  have hdvd2 : ∀ r ∈ Finset.range n, ∀ k ∈ Finset.range (r + 1),
      2 ^ ek k ∣ n ^ (k + (n - 1 - r)) := by
    intro r hr k hk
    rw [Finset.mem_range] at hr hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [ek]
    · have hle : ek k ≤ k - 1 := (padicValNat_two_factorial_le_and_eq k (by omega)).1
      exact (pow_dvd_pow 2 (by omega : ek k ≤ k + (n - 1 - r))).trans
        (pow_dvd_pow_of_dvd h2n _)
  -- Lift the identity to `ℤ`
  have hint_eq :
      (D : ℤ) * coeff n AZ =
        (∑ k ∈ Finset.Ico 2 (n + 1),
          (-1 : ℤ) ^ k * (qk k : ℤ) * ((n ^ (k - 1) / 2 ^ ek k : ℕ) : ℤ) * coeff n (AZ ^ k)) +
        ∑ r ∈ Finset.range n,
          ∑ k ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ k * (qk k : ℤ) * ((n ^ (k + (n - 1 - r)) / 2 ^ ek k : ℕ) : ℤ) *
              b (n - r) * coeff r (AZ ^ k) := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    rw [hAZ_coeff n, hrat_eq]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hd := hdvd1 k hk
      have hq : ((n ^ (k - 1) / 2 ^ ek k : ℕ) : ℚ) = (n : ℚ) ^ (k - 1) / (2 : ℚ) ^ ek k := by
        rw [Nat.cast_div hd (by positivity), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [hq]
    · apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro k hk
      have hd := hdvd2 r hr k hk
      have hq : ((n ^ (k + (n - 1 - r)) / 2 ^ ek k : ℕ) : ℚ) =
          (n : ℚ) ^ (k + (n - 1 - r)) / (2 : ℚ) ^ ek k := by
        rw [Nat.cast_div hd (by positivity), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [hq]
  -- Show both integer sums are even
  have heven_sum1 :
      (2 : ℤ) ∣ ∑ k ∈ Finset.Ico 2 (n + 1),
        (-1 : ℤ) ^ k * (qk k : ℤ) * ((n ^ (k - 1) / 2 ^ ek k : ℕ) : ℤ) * coeff n (AZ ^ k) := by
    apply Finset.dvd_sum
    intro k hk
    have hd := hdvd1 k hk
    rw [Finset.mem_Ico] at hk
    by_cases hstrong : 2 ^ (ek k + 1) ∣ n ^ (k - 1)
    · have h2q : 2 ∣ n ^ (k - 1) / 2 ^ ek k := by
        obtain ⟨t, ht⟩ := hstrong
        refine ⟨t, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ ek k)
        rw [Nat.mul_div_cancel' hd, ht, pow_succ]
        ring
      have h2qZ : (2 : ℤ) ∣ ((n ^ (k - 1) / 2 ^ ek k : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h2q
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2qZ _) _
    · have hle_eq := padicValNat_two_factorial_le_and_eq k (by omega)
      have hle_ek : ek k ≤ k - 1 := hle_eq.1
      have hn4 : ¬ 4 ∣ n := by
        intro h4
        apply hstrong
        have h4pow : 2 ^ (2 * (k - 1)) ∣ n ^ (k - 1) := by
          rw [pow_mul]
          exact pow_dvd_pow_of_dvd h4 (k - 1)
        exact (pow_dvd_pow 2 (by omega : ek k + 1 ≤ 2 * (k - 1))).trans h4pow
      have heq_ek : ek k = k - 1 := by
        by_contra hne
        apply hstrong
        exact (pow_dvd_pow 2 (by omega : ek k + 1 ≤ k - 1)).trans (pow_dvd_pow_of_dvd h2n (k - 1))
      obtain ⟨m, hm⟩ := hle_eq.2 heq_ek
      have hm1 : 1 ≤ m := by
        by_contra h0m
        have : m = 0 := by omega
        subst this
        norm_num at hm
        omega
      have hc2 : (2 : ℤ) ∣ coeff n (AZ ^ k) := by
        rw [hm]
        exact dvd_coeff_pow_two_pow hAZ0 hAZ1 hAZ2
          (fun j hj1 hj2 => by simpa [AZ] using hprev j hj1 hj2) hn hn4 hm1
      exact dvd_mul_of_dvd_right hc2 _
  have heven_sum2 :
      (2 : ℤ) ∣ ∑ r ∈ Finset.range n,
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ k * (qk k : ℤ) * ((n ^ (k + (n - 1 - r)) / 2 ^ ek k : ℕ) : ℤ) *
            b (n - r) * coeff r (AZ ^ k) := by
    apply Finset.dvd_sum
    intro r hr
    apply Finset.dvd_sum
    intro k hk
    have hd := hdvd2 r hr k hk
    rw [Finset.mem_range] at hr hk
    by_cases hk0 : k = 0
    · subst hk0
      by_cases hr0 : r = 0
      · subst hr0
        have he0 : ek 0 = 0 := by simp [ek]
        have hstrong : 2 ^ (ek 0 + 1) ∣ n ^ (0 + (n - 1 - 0)) := by
          rw [he0, zero_add, pow_one]
          exact (pow_dvd_pow 2 (by omega : 1 ≤ 0 + (n - 1 - 0))).trans
            (pow_dvd_pow_of_dvd h2n _)
        have h2q : 2 ∣ n ^ (0 + (n - 1 - 0)) / 2 ^ ek 0 := by
          obtain ⟨t, ht⟩ := hstrong
          refine ⟨t, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ ek 0)
          rw [Nat.mul_div_cancel' hd, ht, pow_succ]
          ring
        have h2qZ : (2 : ℤ) ∣ ((n ^ (0 + (n - 1 - 0)) / 2 ^ ek 0 : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr h2q
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2qZ _) _) _
      · simp [pow_zero, coeff_one, if_neg hr0]
    · have hle_ek : ek k ≤ k - 1 := (padicValNat_two_factorial_le_and_eq k (by omega)).1
      have hstrong : 2 ^ (ek k + 1) ∣ n ^ (k + (n - 1 - r)) :=
        (pow_dvd_pow 2 (by omega : ek k + 1 ≤ k + (n - 1 - r))).trans
          (pow_dvd_pow_of_dvd h2n _)
      have h2q : 2 ∣ n ^ (k + (n - 1 - r)) / 2 ^ ek k := by
        obtain ⟨t, ht⟩ := hstrong
        refine ⟨t, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ ek k)
        rw [Nat.mul_div_cancel' hd, ht, pow_succ]
        ring
      have h2qZ : (2 : ℤ) ∣ ((n ^ (k + (n - 1 - r)) / 2 ^ ek k : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr h2q
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2qZ _) _) _
  have h2DZ : (2 : ℤ) ∣ (D : ℤ) * coeff n AZ := by
    rw [hint_eq]
    exact dvd_add heven_sum1 heven_sum2
  have h2Z : (2 : ℤ) ∣ coeff n AZ := by
    have hcopZ : IsCoprime (2 : ℤ) (D : ℤ) := by
      exact_mod_cast (Nat.prime_two.coprime_iff_not_dvd.mpr hD_odd).isCoprime
    exact hcopZ.dvd_of_dvd_mul_left h2DZ
  have hmod : coeff n AZ % 2 = 0 := Int.emod_eq_zero_of_dvd h2Z
  simpa [AZ] using hmod
