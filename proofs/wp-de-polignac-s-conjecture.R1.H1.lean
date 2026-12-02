import OMAReductions.R_wp_de_polignac_s_conjecture_R1

/-!
# Proof of `wp-de-polignac-s-conjecture.R1.H1`

Derives de Polignac's conjecture (infinitely many prime gaps of size `n` for every positive even `n`)
from the unbounded odd-prime witness formulation with `n = 2k` and odd interior exclusions `p + 2j`.
-/

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h n hn heven
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨p, hpM, hpodd, hpprime, hp2k, hno⟩ := h k hk (a + 1)
  refine ⟨p, ⟨hpprime, by simpa [two_mul] using hp2k, ?_⟩, by omega⟩
  intro q hqp hqlt hqprime
  by_cases hqeven : q % 2 = 0
  · have hq2 : q = 2 := by
      have hdvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero hqeven
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqprime).mp hdvd).symm
    have hp2 : 2 ≤ p := hpprime.two_le
    omega
  · set j := (q - p) / 2
    have hqeq : q = p + 2 * j := by omega
    have hj1 : 1 ≤ j := by omega
    have hjk : j < k := by omega
    exact hno j hj1 hjk (hqeq ▸ hqprime)
