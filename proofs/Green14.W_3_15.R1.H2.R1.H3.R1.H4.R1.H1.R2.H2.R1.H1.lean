import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1

/-!
# Proof of `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H2.R1.H1`

Credit: @Goodideax. Builds on reduction `R2` by @Egor-971 (@Genbox, @minimumnz)
and the 512-bit-lane SIMD `reject3` propagation framework from
`proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_R2_H2_R1_H1

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

private def rootR_0 : Nat := 0x2001800000000000000000000000000
private def rootB_0 : Nat := 0x2000000000000000000000055ffe02a280000000000000000000000
private def rootR_1 : Nat := 0x42001008000000000000000000000000
private def rootB_1 : Nat := 0x2000000000000000000000115ffe002280000000000000000000000
private def rootR_2 : Nat := 0x42001800000000000000000000000000
private def rootB_2 : Nat := 0x2000000000000000000000015ffe02a280000000000000000000000

private def p512 : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor x (Nat.shiftLeft (p512 xs) 512)

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 107 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 99 ∨ x.val = 101 ∨ x.val = 122 ∨ x.val = 124 ∨ x.val = 126 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_1 : ∀ x : Fin 218, Bit rootR_1 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 99 ∨ x.val = 126 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_1 : ∀ x : Fin 218, Bit rootB_1 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 122 ∨ x.val = 128 ∨ x.val = 124 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_2 : ∀ x : Fin 218, Bit rootR_2 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 107 ∨ x.val = 126 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_2 : ∀ x : Fin 218, Bit rootB_2 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 99 ∨ x.val = 101 ∨ x.val = 122 ∨ x.val = 124 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem m0_sub_0 : ClosedState 218 (0x8000040002001800002000000000000000000000, 0x2000000000000000000800055ffe02a280000000000000000000000) :=
  (br 146
   (chk 8 4 3 2 5 17 (p512 [
  0xe548ad316ea2bc51b16463169669ca4a297a334bd123889f65316665b084595eb5ab691c469e144b348424e46bd4d9233ec97d6e5a57cc518afb568a93162741,
  0x2ab15488f095588d23dabd362c45e95258ad4a56993d2f52b629754f499c8cfb34d3f111664f9092d5234d85727d45525468d96d45845c458a22d1727da6ad13,
  0xb0c065e33426ebea19a6bd32647652ce9eac64f8fb53d6d204795e5453260212abd8496758c5ec2562093938c94dbecd390d3445e9e959554b64e5846695c479,
  0x2f4fb4e52145cb0a5680889bed2d29490b264e6985ebed094d9854062e334bd15b
   ]) (by decide +kernel))
   (br 137
    (chk 7 4 2 2 4 14 (p512 [
  0x6e02a93156b4118a548a94d59a9e8bd2a51a212a0d2d2b0d8952568d2a4ae50509152fb4ac1c4674a9428d0e22fb15268b12b849f62e51a4ad4624c8d4598aad,
  0x1071809f62b989848fb49a7258c3fec66b24d2ebd17abb8af12ebd4696213cfb3fc9583ea32571b5aaa461d2e2a952b312e334bd2bd525264225cb3849790974,
  0x629925896b090e32
    ]) (by decide +kernel))
    (br 149
     (chk 8 4 2 2 5 15 (p512 [
  0x7d7a4fa36128b13eb794d13188a5271a18bd4d911485295494d4a54762818b4dbb88fa3bed5f648b3917594c5a64f49ec2484d245d5910cd2d6bf5b88d865b33,
  0x98ae9085c92b61485a624ca12f49f62849d0c5e93ec5252a97d94f2bf656249f474af95fb2965c4a562212a93095b09929897a88972c50d26697250e2212a569,
  0x7d98a2b98321c9d3e19a46bed52a30cd499092e5053ec9f938cd02f96d45849f6bd0d67da7d1a20a952b4fb42536146fb54a5c5c84fa3d02588b9908b988b4c4,
  0x2c2c50432f8eab52d84aa8f053ee362f49f0c52ea464a45d2c52a5ec269646d52af08d294339ec64cbd8a29a52d948d41464a230924235ad64e046a562298b14,
  0x1273142fad4b7beca90fb9396a4f8bd284c9
     ]) (by decide +kernel))
     (br 69
      (chk 8 4 2 2 5 15 (p512 [
  0x54d54f29698a5aa7c5d2f69cf488a8e99a7a9888d4c53d3ed7a4c66a2dea7d045059a5ebecc954c6ca1a8e4991746e22629114a5355048d8489f1728d315f6ad,
  0xd7a9685e993433892134cb92855225ed3242a91a6a598890a2f4313ea97d851bed054bd8a89040af5357da3a9792d2d4b94744aa0a428f6bd0fb5aa0b354689,
  0x6696d3ca196b2d74765d3350e2e5ccff4065f31054b346d2345e96a9093f01286c2234952ee46aa53527e9e2bc5f2349f629474849314958559a3d8d438bbec5,
  0x45ca5a675522e25eb688d69ccc4265e8ba4ec343135a5a
      ]) (by decide +kernel))
      (br 86
       (chk 5 2 1 1 4 9 0x2f450a2225547172224b51721cb3a0a3664c249391a4d4954853e2f4753352efb (by decide +kernel))
       (br 158
        (chk 7 5 3 3 4 16 (p512 [
  0xcc5a7170ff5f51a9790211ab3c047d993314757a2f45192efb2e47dcc53e1898bbed9a4051d1a69f50cd42c2a2c05116982bd7a64bec80ad5372112e988aab3,
  0x6d1b011277da9696cc4d309532622ada92222a6a351b34e023ed633251d98ccc204a14e58aa19235ce4e2f4254bd62ada93cb4c99891b28e02139b9e4ca12228,
  0xaf46c6491262c9c46d9a147b0c9d4d4252f4
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 19 (p512 [
  0xa14d46af491a4eb3848bd25ea599127d3366c26620d63baa49ac848716a9f1414a552404134dddc19a871dd53471269aa87230d6498acd1c93a495e4fc9df697,
  0xc291a230145cc1cc64e266a6a2eb7a8b0197933126cbc5c49adf272842b3174aa4297a9696cc5a7431615e93651c549948ea24ada867fa469b05cd865e91ccd6,
  0xbd53ca0c6c5adfe24e9e88c5e62d30b11debe5f6ee445772c5523143b14d3e17db1926fb8ba9682858bed839196317b3348c38a7291c0424cc98bcc64258ca2a,
  0x212bbaf4b0a2258d5b5651d3362e2f4cd59e67412b29391749d0951cb58b3106d54a5a5e9051954f8e91d90835adf4f8b8a3564bd48490923b3935a7ad517998,
  0xa64962fb1293ba9f17549334252f4d826d2b115866a3252d213616764e3ecc92824262e978714464e126fb4050952cc99aabd7a1464688d49d5efb52c57cb54a,
  0xfccc938c557e6626f3e93578b920232901448cd408894fc5c80c842834f2c5496691246aa54626693a22969331272790abca30672be46a092da3aa6aafb0ee11,
  0x752d1728927d6a19a329131784a8c8d8a92269210e3373a59e9341ad955a799b56e5b33127668c55ea6a282cd2f5524849527c2184327a375b19a27e6ab6889a,
  0x4eb324614c9b5aaa429717a7aceaaa5e59e8ead92349d671274f2435b181adacf2fb095b2f48ba8f275b466aa636534c94168aaf19a23b4f584ca448a931454c,
  0x4e52748c3b98abd2
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_1 : ClosedState 218 (0x8040000002001800002000000000000000000000, 0x2000000000000000000040055ffe02a280000000000000000000000) :=
  (br 146
   (chk 8 5 3 2 6 15 (p512 [
  0x8a3c4b962314da91abc58a425a99a4ba7e22a928e91992344cd2b4bd34d5f1a25e94d91a62c50cd2d52e59aa6221a25ec9c5ab4c88b160a2a52b44d055b64341,
  0xb882a8f0919a4fa4f1144e56c5122ca94b26d2b90a4e49cb10ad4894a98af5214ae222bab6a4e90c163e49d5d4de2ed32d6514b12443498afb14a6496a5e92e5,
  0xb6992afd1d2321291a930511f111494860b1f4b8950e24aaf4c957a6c415113dada28e49c1511459014c4aea12a5a7289a2c45bdc93c457a12aa6916579ecbd8,
  0x255216699295a5c95888d3d2b4057a64abc8896682949648b56884bacc2c65659b249f0cd2d52ed10f788ab44c4dabd38c9c27a5699836a572757d7a12a59cbc,
  0x3251124d39246498b3
   ]) (by decide +kernel))
   (br 147
    (chk 8 4 2 2 5 19 (p512 [
  0x9a3a8b2b16a688d1444cd2bc88af468932a9248d12ccaf34cbd4b868b125be23375254595c749ead6316820b6a3ab5344a19a89964a8e492a633682cda5e031f,
  0xb12d4be27b44a951909414fb20282a4d5e3ec932df5f3dd2e2d56325d4112ed145c4491e27aa62313161a0a929b8cd0a334edf378882e36f51c4541898d35b54,
  0x15ecc462963b7afa98a2f4912657ade3449f48e03051f61a32f3ed1149a634320234501324b384a628bcf451a02988f728a324bd2d7370188cdc52c8f249620,
  0x6499b090a97b9464d61291a974f0976897afb45c688b384a2e579473dd0162909595
    ]) (by decide +kernel))
    (br 137
     (chk 8 6 4 3 6 15 (p512 [
  0xf89e43a3eb52968b23a1ed7a49a3e2cce29768cd46294b5b4ff3163a2d4c5a099222cb55e8bd324c5478fb2655e17a4c993013143889262a248b18b2b34622a9,
  0x2c8faf45996a8f992714b83ecb53890162af51f57d0c222954758a3ec458f68d2229c9167bb1484ab456a5d7a33509286423dccd2f48b5989cdb53747c1eccd2,
  0x2cd1fe15eb522e22919eebd049c05234255f33624a7227c45a2444d147c934586522284a02bd579ee28aaf23cbd34656c522223a82a225999271315268f97d2,
  0x12e5f131346228ea
     ]) (by decide +kernel))
     (chk 9 5 3 2 5 20 (p512 [
  0xcc9b66a8447e9284cf60a2ea8d33e82d0c294af66a72c50cd99adf9117598ab262b26ae8afc7438d654fb7d6c566de4b99f56539afcde2224c7f98a954dd532b,
  0xa2f1f2bea183db14a48e2b5d0c5792e9b8e8f751d45918d348c5054345c7c23c8b5a9625bd65a18cd4db44919234753768a7253682c514a9b9fe6487b1e4712,
  0xae843dbd16247433159a19ac55194590b44415211ed928e9a2345392a58a50a644ca0a0bb1d5a8b6abaa7cd4aeb2482d1d16415422a49b66897325472a68b418,
  0x99abda489a9a6d190869b441cb168227cb0acd31135324a17ba42669612249f45ccc4b91dae91d669354757554a72b526a15ca927c43b35164d4cd5d5395ad3c,
  0xaa33133d0a911666af5fe59c76024cc9a9a2162fb3dd370945c28b434b9471190935484a1a6a4d49b90bee0b37142314cd6893d5988e99ab5246c509ba1accb7,
  0xe662c534c6699268a2f33888954064644501908a19a72382cf42c55b3dd590d12b62ecd50e221128b97a24e6a4d933a1c45f6314bd097a1abecd0c5549a26499,
  0x474317a17a4aa23334ba6c99aa642126adb153522cb0abe2efb1ee50c62a0264bfc62abe58bde22474cd9095f18aa318a336beaf282afc24d34851d8bcc4ae84,
  0x38d6d4719a5aabcf74d8b5549555fd4b50e463347117a57c7667210cda7a8653ea6a393910562aba88a724ba86d12bc4166aa1af42be9ea1aa64620a3dade88a,
  0xb524c84bfcad95bb8cd45e9525a828e1288a4cf7b0c8cada8625ec52be3a2472f689232124bad491abd3e3fc29f537b8ff97c75092d7235eccc3466a212
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_2 : ClosedState 218 (0x8000000002001800002000000000000000000000, 0x2000000000000000040040055ffe02a280000000000000000000000) :=
  (br 137
   (chk 9 5 2 2 5 16 (p512 [
  0x8b1b61574d149cb7cad53250a9908f71ef5f3154346e6e26aa9314acc6cd1a08f79199146c4698ac39a2a1ad4cd85721ca98da434148e223445e916c52ce0b1d,
  0x3464ab4e23258a545315e8d1274b314964cb34ad9a4a93a50d7a710a305b8da2d4168868dbe56c5828d1484f7146459eec51ee4bc9c0a3389936f93cae22242c,
  0x4494b65e3618a5897c97a964ea32922664e8fa5c33636a5a2da22f4d116fcbc249c9925c83625d7a24c9768c9e561274b943459c56705146569ee26a979f691b,
  0xa22d11425ca7a2e5a22233d26445ab56a556467bb345ab122351b458c495b4b485237b8669b4af4baf61335161848fb2ba3e49862a6b1b459272752e2d433646,
  0x88b7b8d12bcf7629531c4a921c5e92654c84908c50955350d6a8bb24468a346da28b9f73707b6296622e54a355d1eebd2d4ad2990f41888a1a2c544a1518b545,
  0x4989eec50a3889414c5515b6367ba43010606ca84af457e6eb1a46a1c451a25468a62bd234992569b9375551f4ad5165e367bc458b3d1a27d96157917344b590,
  0xb322c54a4e8da4650d2748ec2d11173464ea1cc493ab
   ]) (by decide +kernel))
   (br 143
    (br 139
     (chk 5 2 1 1 4 9 0x894297aaed6468b3448d312bd35668d3515319ec4454946698a9a0c8539 (by decide +kernel))
     (br 144
      (chk 7 5 3 3 5 11 (p512 [
  0xf59b93858ad49f66a6e4b050bd68b121a76119ad1a99050a88fea62f85f4faf66a54c416a6bd6268e554aac6e9b0124aaa96f4ae4eac84db354d24eb7af60b41,
  0x24e549932515a528b15145aa7d3d6684fd8d455657b371724d91222ca1a36337474d127aaaeaa499abd6883459a4e97a71286d30a1a
      ]) (by decide +kernel))
      (chk 9 5 3 2 5 17 (p512 [
  0xba47355e86d22422ea69f0d122c45a7d8a2d64693ecd13e69ac686566a33717a5495112554b16d7232a234d518e8872266a3355a4753508954a6a8762d062333,
  0x4493cdcd348e3a2f42c36ba0a473553603391235a88ea82cd28c8926e3250ea511d325ee66a82b554825d9a315471d28262a4735689511ee2b93f1d0226829f7,
  0x6890119a629a25694e4a50a7c5496644505689053356a644b592d1e821dd05214549a2891ecb3082a2341a985b28cbd406d6446569f8ec9ca794f6b4b19ea4e3,
  0x928b9c450112561d2e7be6c4f882933114ba362027bcd4d14f50551dae6e2cc5f166531665e9a244c142a53a4697b0120a809352f4b320254a5d6a4445894d71,
  0xfa9951404d34fcd45b4d1254b982ca4a8cf56a3dcb351c28ebd0975e8fcaf82d4c64a8e048a6d7a59c14a9b4d4788ac4888a6953534db1146cb6a875182ad69f,
  0x6c15412cc5460a92cdc5ecc6022832519766c45531b19a2cd5d5ad2b82882b160240451897598975e895588a35cc15a212bb092a345612568b0520a1a30534ca,
  0x3a50662a7c45532507b234c59e97a3448b2bc4dacc46a959a4953d22492d2459913414288b0c52e6c24c68222ca34c66ecd1ab62b12a8a522a305a7a6b6f888b,
  0x9e93f7bb593d254a099ac595a2cb686d48cb1a3a80ad4b39a95d1a62b90144457178d34fa6ca0a3a4450558d3f352ba45b157a4dd772474127d4d136588d31de,
  0x792a598144a94f993352ce22152c5324b380a644d5525bc7721c924b8530ecb31789ad053e15c20c8a3cc0505076598bc9fcd8a922297224598bc9f20231682,
  0x36b14892f4950a99a972598a94493556854b352a5ec4434d639aa6e4dd9a4dc5ecd6a301142
      ]) (by decide +kernel))
     )
    )
    (br 149
     (chk 9 7 4 4 5 16 (p512 [
  0x83ddbd3f25888c52df25025cb76f46d598483265cd970eb9d854190c14505735bd72504d12f42f4cdb5d864a8dc443464345a3c9c3453149848d5e93929f6a9,
  0x3f390d1ac9922f451b473607f65c787ba87594fc860a585551a2aab1e2f55d4fdbcaaab23449fb2955315731d2423d955afb1e64c9b34c84a8e6e15c59abe93b,
  0x3a26c5e98aaf0ad24d8a8b28c50c9f4ba3aa7ccc2bd372116ab4b4e4b1108dad74118a4953db5b43378e8c54dc2cd262e9374fc74498f6598814fd044a966565,
  0x513e30a722b321a191b535a650c4ba364253146b344cd095c99213f093fe6ec59e8296f36f4843155f34d734148c424936292e4249b2ded319a4255ac5afcde,
  0xa53d1d48ca592d24ac8ce26c579166d84ca4a6a5284a6e92d04535411f7598dce58a4a51d494a49721c64a8b06697a8d49a5c32240a528ea4ede4d9a7214e687,
  0x7668afae8a523b594b838912bd2544793e27cbd0da5e83eb31b2b694a8e344994952e9cc85a64753d34492a6e38a466d0ffb7926892b2918d14494a52d235767,
  0xd1729b9513159a13662cde3a476433d17a94b36338bd36a3a2be4610337325230ce64a5d37251295be96a291d9e8b52bcc93344ba6c3da46c592d0c7b8acc6cf,
  0x919164fa823fd6baf9372e4a09ec4dd3e57c8d8a0ad4ba373748d371
     ]) (by decide +kernel))
     (br 146
      (br 86
       (chk 7 4 2 2 4 15 (p512 [
  0xb999635bd5f54caaaa6a1cdcc92be25c8f05997b4d7ba7e6e648d151dad7b93869a4f218b8d32f54345c6998a5f1a6a1a2e9f9183d92e4d96629c9cfb48e8311,
  0x9acdc932ff232463d87b9398aa346c97172919924dd0c8e93264864d0d8a49a2c4d98a4dc6924c62936f
       ]) (by decide +kernel))
       (br 136
        (chk 8 3 2 2 5 17 (p512 [
  0xa64933809a216a52ccda617b3348cd162a2f3d26615e4e1a684c9c919ef5f5e91648d272667b97b6b56d3e3dc7ba832722d664dc334db272d65f4777bc8d531d,
  0xc9b3daeba18a5e9212a55e5727e8727069b45611a2bd90a9f1705caa6c62bc66a6cc5849f634cc519a5aa8aa7aa6665f4fb5ac24d368ba8654ac5415ec8c2bd7,
  0x68b14da58459dad532c6a992151553c8d055f179b18a3b5cdc1c966c9669415554f2c37b16a544da84a824fdac9bd4d7a29aa79b55f54d7f0b1829925456527c,
  0x10926c262a92fb35b08c525ca54d8bd5355f13eaea62a2b4def3321214d6a6883447eb520a
        ]) (by decide +kernel))
        (chk 9 4 2 2 6 17 (p512 [
  0xa425313ec8288e478bd3255e9b29a82b4ca3aa63649ca697ad1a0c84b4a362d5235a45e2da52ad4a19a93d52c549a721a6849b4d3557d378e94b334a949e8317,
  0x6d929b87134468a6d6a255373dcd15e8a3aa7613447da6ebea8e2f66a19a51c9da25857d13f3551f0a7114351d2e7b94725d9b3de4e7da6ca194b50d5393b4e0,
  0x406971b4e4aeccc136a19c612976889f46d333ed450bd8d1a2afb2f2c49f4dc24828af10a9f8da8b1d5e86b51c9b059ef64f4dbdd1b5988e9671b58d53231162,
  0x50593a6681b587b9a72f0da684975e9524156727498afa8693cdc1a2519ac878da4f055294b54d2f4cc68a86a78d146e6f099ac748496180a8620ac54dc9a936,
  0x557c142bc8f3d9054dd37095e86d205413ed050af5545ebeca217250cf4d182cd53e4249b49d6649c52d34b3505531b0d1829274c4a1acca91362be4ba733750,
  0x4dad339b8cd18abd2555e4bd331332795e4720af71a259ad52e9b20aa69364050520b773d94da9901a089b34d6249ca8d354115b505353386722d1e09d2b9b4a,
  0x3d8c5a8a033d1c54f18a116c58285aa0a9793b449a8cd16a4ca929793acc4a83090b2f4dd164ddeebd17a4f83
        ]) (by decide +kernel))
       )
      )
      (br 142
       (chk 9 5 3 3 5 21 (p512 [
  0x8da32316aa9017d6aff999379393791a5c2d49b278beb323646cd1426469888da164f49a088f051c5cf6689174154a1274dda249a8cf791952c520ab32bd3301,
  0x4493a9ea425795f06484cd99c6c5197a17a69a7cd19a927484bd8dcdc8dacca78b3315a2555113156aa99184ec9c5a9a24da249a97b312e63dd7a52c4dcbe49a,
  0x828794155e6d31493a62485fe45e6a7b08f99a4e82a5da62fea198b331ef2718a0b92d5ff33afa6aa18519eeb593cde2225cd159d4353cb54cc2cf5128cd311a,
  0xf2112851c56b052bd3612e455249acbc1d48b528935e966628c55556a3145e96a62a0693375488b9a27b88f458484bed11954f1a287116b91fe9aa6d6a2d48b,
  0xa424860a2d662d7c235a28b98b439b87fd6c28edf173dca1aea234bd3162f374ce6a6248d9434f60ab50449c57a629662ccbd68cde4e26abd1495ea5cb346cc5,
  0x5a4bd2ab1b1ee4cebea1cdc999fe7b8d12f4a962d046295984
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 19 (p512 [
  0x4cf61250ca51f71b4a438a0294a8e64c9cf717a28caf3259a2b4cbab694b34bd8d8add04fb4dc9f2be9be0e12335297bcd499a3669cf42cf1b3de6aa2d562331,
  0x98cd9e89b27b751c5393163645c5751b34697374a4c908b53cf7649372ba9ba7d214cb3490916d894345d5a66af5451165693566a5245c8526457d7a629669b6,
  0x82b4e7a213350cd9bc6c8ba132f29a09b5a9a3052a4a55359b2126ea1a4210657b34d32228d8291145e6b2711b8895e2cd09445214d9a73da2c04a09219aa729,
  0x28dd3447dc57a3dd1b88b34359ee91a0a88cd448d214457a484cd1f7054452e1a3512843449e47ada93b363624e9ca22bd19b2157a6c90a2222c48e36d116a9f,
  0xb211374595e9795d99a9a9c871234d3193212df2f5ec5cb0a5e5e8bd9088d4bcd109b7b91a2eaf61252e2f272d62d57a8bc466a49c2d64e7ba22a1af44251b21,
  0x51642f6daa6d0c27cd15a9f69b0952bc8122d7a4eb4e4213268c9c3dd1b2793e4ca6c8b5995d2f49b9375e9671ba08991a24dd7b094e53307d9a2bd2729b34e0,
  0x5e128bc9c82a2224e6e10c93066a4e0a88abc99a8a3349d82a5e86212a289aa5e6649b35054d89ba870526a284d125e0a9345e4e514bd54c84334a525e8b9c95,
  0x4384cbc9a841a6eadb15359ec5c2d51b688a94150962ca46bc916895e5e8339ad4756541282bd27caf8d8b79ac4148968a8c9ea6a4fabc9ea6ea49294d5a24fa,
  0xa888f2668b5ea6b3726b390a5a2aa4999052664cd094d4be28f09aea72d12a54627a84ccd5e19a4ce6ea4a87092a5394bc8c628712dabd33a8a514668674acf5,
  0x888c52957b3d0bd66834612cd9ecd43358a
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_3 : ClosedState 218 (0x8040000002001800000000000000000000000000, 0x2000000000000000800000055ffe02a282000000000000000000000) :=
  (br 148
   (chk 8 4 3 2 4 14 (p512 [
  0xba78589052428b2856ad14543454b4fa5ec518a88aa6864251118b1712e84c867a0cf34d6b211276096a294c554c5692fb1274da925248b195a24d4c5276b71f,
  0x76da27caf1524fa6e875b18a2c2c588a2b3b15d5a884a2b6d62823e2284b443162a84db6b65b493a46d124e6991154a6a18a609631549edb5920a31505426c34,
  0x598d154d0cb9b14d327aa485ad255262a6c84b0a9e88e1a3114745ac55a64751545ca90d16993e548d33d8c54da3c4da
   ]) (by decide +kernel))
   (br 89
    (chk 7 4 2 2 5 15 (p512 [
  0x54ae3b272269085aea697c145e94b4d8092f8492753c84d16461535149e4bad4a114291c25054e5318ed0c6882a7095857a8e8d152ad6025081d1360b3519aa9,
  0x58a5d0124ca514a4948b2d60b5f1625e953a38cd2f526106a38bacf2f4566c29ccf60a2e282af45ea829980880c4d459182a92258c154a16a50c050
    ]) (by decide +kernel))
    (br 84
     (chk 8 5 3 3 5 17 (p512 [
  0x5c04ada188b0b48eb148998a508c52f55b152c69223490af444d1d4c9428bb14b1989312631395bfca093e2f6422949f19a90af4af8f8938984caf4c52863a9d,
  0xad2856a5888e8a562c06daa38989b4d51d45483d2d231364fa46bd083a3aa33dcb0d2e02264c934cf7a0b1488ab69e2267bad6668f725e8eaf513458d32d4c5a,
  0x529325e99256c848398a8769c444f8c514666a7d4a2024194d7a26a488e269af65e20298b357d2851a222445f67d255625053589c548a9215a94127d8a50822a,
  0x27d1c4b695ad45abec289128d518bd2c446962a34b84696262a8ca7a72af418a30d2fb056c7532528d2971369595ac90715aa7d16126bad85072027bab21ca8c,
  0xbd1a6a2d34a2c845198a324c557c4c4d54597a92b59271d19226c46bed5e7b82e
     ]) (by decide +kernel))
     (br 162
      (chk 8 5 2 2 4 15 (p512 [
  0x516a57ada324fb3056da1c843456a578459a24fad4af4bcd6036f1711a6678794c5014db453588a2695834d6a51c453e8b9071ed3b4ae3a08eb05a29ec053b27,
  0x1ca1ad73d28689a435520e89a8644c62a0d9a44d9244cd14cd2e44df69a9a68f889212273d09a9eeb568a7a5799250d3534d2e2c49f66a3c9d8284749d5299eb,
  0x7b26c835c44da663391743132c515efb47892b251d11ad1316023ecafadad182889d85059ab345e88f648adc1d13136958c9479ff43121b2a836d4d52e44d4f4,
  0x33d2547c41d014d8bd34489a351ea9d7c9e9a288a02d3286628
      ]) (by decide +kernel))
      (br 169
       (chk 8 4 2 2 5 16 (p512 [
  0xc6994f14382a96bd93869c8469a95479785be22829f6af22d21899278b89734d1f44d0115ebd45c137213153982a944063e7da668bdac4163e97a4e8bd1d3b25,
  0x4d218bcf49e8295369734c5b5314b94266d6c4fdae028bc7c27431a0d7a688c94d50141488a3cff16aa09a321518fb1f67f1f75b0c54851d1c5313d92a9d57c4,
  0x65a5a64751198933315f63ee2f4f13e259097d84852e7dc065e57e2e16b4d63b013ed0545d3b5b17b0c980b364217a98a6e4e7fd0c3ecb7b4d0157e22324fb3,
  0x1274bc5c65f7f222fb14752cf74064e3362e222d37d9113dc66c5eff310b5c9c7bccd
       ]) (by decide +kernel))
       (br 183
        (chk 9 5 2 2 5 20 (p512 [
  0x19077ba94914f49da6b752565eaef598885e916a7a3f25474a08c98f9358ec05174e880a7c2e95a9713e7b96311056a5e0f1d1925893d4fa228ec5c99cd5fed3,
  0x35271f684a6ccf5e9113ed5a49d4322290c15175889727c24b2b4d93eb14d483c74a38b529a8f8f69b5293214d8ea949dcd53f014eb4457a022f5358a8a324a5,
  0x22e228f0ad4f48b84a744ea0a7fc84a4947159592753c972029ec15178f841b149e9ef270bd33d6b84a3e8b8a580a764a9f01ecc31141c4fc5d4a49c8d678c52,
  0xf69d57c5c8898a9393a4f49d49e2e25f43908b0cbd2723a9d2765792f3325e2973b7f91d4e8adcbe67351fe4ea763fe67218095d6256b14b62612a0db5110c5,
  0x47facb01b6888a2697d7d4d19e29a8ec053638a768642419e5e94697184955a9613fe670147e6b2119244c455f689b15357fa428e93a2f4459f7114843d91709,
  0xa948ea0a8fa26af20215f2f566268fcf44255ec50e24e58a203095f53947d414d99f254eaf4255fe15a5ecad112128ec052e2029d4459a5051d33c589fe952f,
  0xbd2223424e0aac88d9e8449ed7589abcc4a96223dc7d906af389115693d24eb6c9488ab5624d48d23a9312e3f8d6889ee4be3a255629b7f8f7645752551f2726,
  0x324cf15e6798b1142419aad226c588bfc425416499e9d18a67c54283273164a828829f6a526a898a83f91641abe260fe2b9136494ba6a
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 21 (p512 [
  0xf08b52e869d91534cf72474ba7897a9f015556d7d88389af66a2b4c92d5214243ed6a9911169a6a8b2c4127157da629989eac661526a4a22fb4cda69aa7e2eff,
  0x4c88a2615f4ba731120a714daf4d1a928e88ea0b494458a25d05b6a7e56425111f6d34143ee034b336423ed13226cd16d5a94b34c5a94222a2d52c9d52b06029,
  0x99a124cd6a7dc8d360f34b2b33d12ab118a1fc8b4aa031198949314b5a0a50d6b458608e252d269701163318e9438994913258c248299a4c6be62c445698267c,
  0xc445191699b262e8f080a349ca2280a46d34b90127b1148c222d37d9012b517435b4828fe7bb153e13e64a77052f33d2032f15ab115a2553920d3e2b56311132,
  0x48b8993b57c5652e56458a5ebecd0e2404935f44db259b4304ee4b4b82b4cafc46424052712f49e031513b24d5e569171320b219a9091f684af52134462aba93,
  0xe916af0a6a1abeb105ea6d6a282bd5789b20d62672be2f4b18aabb7516a49cc52c53e29a38d7d5d2ca80c9da2a3888c933cafc9c9391a3dd26445431f69357af,
  0x314149564c264a0e258a7c2c53f4d212a5869c1e02588629c4b14060a49c69a4d59a0852927074065ebd8a845a7c97116ae99a1272799abd345366792eb51275,
  0x588e2cd4bc84ad87ba0ab192e93c7c57c4e028ba43351922bc912b5315e8cf688f74f9275056d29297962a0af4a0b44528c7abc52ad69b27c935ec042bcad499,
  0x9064c64a8995d7a2d5a3092125293341c69c9d3e9792f2132547d132b88fa82bd1834d68c04264bd27e964f6bb1720a48c3da18af2b4b12aa82d0d9a34c7115a,
  0x91c9513226494aebd17a62d046096a48d255053e2d44a
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_4 : ClosedState 218 (0x8800000002001800000000000000000000000000, 0x2000000000000000040000055ffe02a282000000000000000000000) :=
  (br 146
   (chk 9 5 3 3 6 18 (p512 [
  0x896b1116a918b52ba4dc15234fc25771275ad4182db4a0b5e9eaca4dc76be13e4c92a90ad5233ed5249d3d485a634c549fc284d34f9b4948c98893e50a958b2b,
  0x8b324fb5491d56d414848ecf57a8f2a6ada63292b67d8b151ae622d321290a3a19f6b4e5214264e5a491a895529a0956a64d945a8b5a7a1351889552de5e992a,
  0x2863aa591888952a3202a1988232d4832524091152a0a5ea6cdac512a909354748dc8cc95a890af4c5549214752e5c8a93443fa6ca9a3a9708ea7ca55a99256c,
  0x3435a94240d4353d27a99112863b351f650a44c89916491b91af612ad22222a3a829114151d3ed3626d3e4054215268a8c8317a569529b0838d97c2f8a32b53e,
  0xc6c4cc914d87f136b516eb6515317d84c99eb52f48ba4ec9479032c7433ed519495b0a399bed7222cb6ab69348d111268d9927dc9c22e967dd0cb6a229b0991a,
  0x32457a2f4d12961927fb5acc81852d348fd05a2a39392728291ab7054247d9096490991a453628291b354d49d1d5485064e9f1a23445c9a2b53eca14f937099a,
  0xf7179ed6c81917a7ac2414c93ed1722e7d917a79a33522f433f9531a2173053366a4c97a34562a9c24c18b5b4c764e26ab0c5d21345534b1664f9a2344855a92,
  0xa91034f99e41a79090b324c9f81c144ea8482a72998bd889339085a9670384d85362a48ba8df65442f60a9aa6ca89a25c84dcd56b110cd9abed1d123331355a9,
  0x942f724680ccca9c26c29b09f48d7a2a69996321242a945c4d9524cd094155345af6c22a6999632145c9aa4e498829229b45af67afb2124d4a942566679030da,
  0x4743dd1d54ccd0945c648c92660a8488f27c9d20d7a25562334bd59c9c93e9ec7c48e22415118f
   ]) (by decide +kernel))
   (br 154
    (chk 8 4 2 2 5 14 (p512 [
  0x35a952919835bf363ed36173cdb45795ad034c509109416b65e87f67bed3e5d5131f62995acd4f6ca11acd4851319aa8adf090cf2cd9a6353a5ec168244e3b1b,
  0xa6cdaff1393a0613e6889f5ec062e2f5313ecc1d4c668cd89e247dd0e42041a7cd324e699275197d6a22c5f34ca313ea5275424f4a159931294a162c063b4b11,
  0x318b88d1a34113aa697ab1c051116a689222f51127d0162c9e3f6b0ca8f9014258a18b09458d309ec0536b51372142517adc7433ea628c7da029f16b532ca2d6,
  0x80ade2bb012b43295ab513ea088727d6a275a29b8f82d63f0348426e3ecd948a30bd80ad4fb8bd6c688bd3eca380a62406222f4316030991827e12fb3de522f5,
  0x4249b10962a7c415464850526cd3a1a4c22ec6cf117530a366a62
    ]) (by decide +kernel))
    (br 158
     (chk 8 5 3 3 5 14 (p512 [
  0xe2d4ff4a4285461829f3256a27d7b052465651d529922aa45e05775652a40d674e41b56acdaf909566a31108b28d3e6997ab99584eb4517898acada93dae3ec5,
  0x52b124616a4f244b12f5f62b309958a7c6d09205328fa7e0a312afad709146699665956ba597a4dc051f8ec9c5a92388a520d2c184845a7d7a17a4e6a25aa7e2,
  0x518289593e9b2568b9744344e3b5f2be6254b2d6bd80a3eb6b4c8da1290a5234489ad4b92f440a069596a5e9739b1666896b3ee7294d942854ba88fb44e7247e,
  0x566370529aac8fe26d55848bd1fcb330aad2e6222471726d53908918bd7da271b47e0b51474bba128992b3ed13919338b911404a2a129b90881c4481c8d
     ]) (by decide +kernel))
     (br 142
      (chk 8 3 2 2 5 16 (p512 [
  0xac154b5942ce36a58cb012031f93a843058a368f7458a3485278d8c51375f46d43ad893a7c9750e9634468a6462af499ad6a1cc44fc7c17243aa8d162cae22d3,
  0x72bd62c14426568d9520c57ba569baf8518fe549671b25e4ea1c8c416568b901426864144f9675f4d90557c933342d60ad128d174058a102b5315526256b30aa,
  0x9e3dd274d8d162c04a1a3646e231320293c7c848469a221db555594565556897a19459e0cbda5c051f93890a274ba191b5b536126b92d446d2942582d113e38a,
  0x10c4cb154518a10cc5aac44519129382ec9c8b57da228e
      ]) (by decide +kernel))
      (chk 9 4 3 2 5 18 (p512 [
  0xbe5621327b5921add7c484fb93a261465757c8fd24d1b589b7f9553452116a6697b27acdb44056d17ac1c46364046890eb75109f5e96a49c4453f2b60b168305,
  0xbf2b40c2135d60a065b6572914f5255f49e562ba9f5ea2739628aaac34d11fb59f75d2f45997a3ed3e3459e830cd68a025ea6493889a439b68c68e0c28cb393d,
  0x93aba2cb21526df2b12b3ee435b28aa4945cd895d854958daebe2b6b2aee2c76f56ebe5455ba9c8449c9b326432918931ab2ab69b90a8b2b44c2e6531fb68cd2,
  0x4fa4a48d304bd2470aaab442d59a9cabaa6a8a88953245115ec04a2a371f14b599a313a887dc8d2947c515394a5f6a5d469250d5325493a4667b449f136bd242,
  0x555345292c2aaac5532525ca3436a5690a7d4d50894c24b7886abc84b7a4693af45749140494a3f634d91f45dac58e3e33df681d6c56d2990a274ba185e8b12f,
  0x217c7f58aa624c94d2d1b6788d2c4b9121a59f683166575a284a654658491252fb47c64e7290c05363454f5754526cac93236cad1f19948ec24ad225ebed3e2e,
  0x99bec98d6cb59f7431f68fab7512a28fad7270a527e4698b14678b333e824694a32662908c557c8dc9d214fc045c9a
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_5 : ClosedState 218 (0x8000000002001800000000000000000000000000, 0x2000000000000000840000055ffe02a282000000000000000000000) :=
  (br 154
   (br 142
    (chk 8 3 2 2 5 16 (p512 [
  0x256cf757d43a28ff1ef114047f94a80a425693ac12bc4ea42bd2221ad7a68ab6b9989012f35312e4f9469d454b92233d8f8a0932116a69d2e49e9ef1146e4ad3,
  0xf97940515898a9c05135e85f19f1146e4b410a193d53cd1a5c05fea28b3d2d4384a4a286372312e579463dd3e2974f50c4dd6dfe2f4ff01b5369f5a916a64857,
  0xc174c581a264b95e40d46544c52a4a3485135c9435d5fe27a455d56b496a6287095552597c04564a1a5eff80a37150d126cf74f927679015149922267ae49d8,
  0x97a376f5
    ]) (by decide +kernel))
    (br 160
     (chk 9 3 2 2 4 15 (p512 [
  0x8a024ead44e98a6892f0519aac8bd3456d82ae523b5c7c415692d6f72b703b091f2744eb3cbda98cd21db166cbd8d8c94147ba367da46bd2c893ae56140d5b25,
  0x86a64c42f6269083f66c463656c50a4e99b153a20d21236aeb348d17a24e9f629429d829152b30548c2b622809a266c9d82a469f20ab8a46bd5c8c54551111b8,
  0x15787f9f65cc542f5f7172b688c6da6594f717b011f6516127b9172a62a8f12a1b9094457a4258a424ad2259b1b64cc499a2a808c545501ad8c518a5e9a7114,
  0xa0299a128d10593a135d7dd547b90962a0a88a2a2f6462ea8d324bd056de62a82a125872f2715a5e97257c8df74f0ad8a92f44c89a2e8b46d7a17288ac715425,
  0xf05689114555a0d18dc148dae291af47d8b55ec548aab6c313246ad8bd17ac15748299a469014457b852376118a5ea46ad8990522280ac2bd222ad043c14a98d,
  0x45d6d2c288a2ebd18a9d1925e8bd45c5e94654a258a202bd5c8bd19a5ec4458e4
     ]) (by decide +kernel))
     (br 146
      (chk 9 5 3 3 5 20 (p512 [
  0x89ecfb48d6515e599219eb2481966990b9314af82868936939ed6a41468a0523245429f1533ecc994ab42e4f64595a5f4ad598fb48d36344b95bcb54faf6131b,
  0x189daeafb53cc91f70940e668bca45eada9d9324ed0e67a4619a9ca4e9b2e41fa52af2cc51966d1a9985334be99b2908f9f76958567a8c9c2993694a733b4f86,
  0x422670927699d864634451a0b1113353d39a9aca97af5a6b927605ac4551ad8b5b5c14a89925ad2e067d8a50d14ee967da7d4f13e0b3b3d44d11a2c5a59f7099,
  0x90a1216aaac442d55588ab5f62f4cf14b114b34b94642521579f7530a54b93d2956b2f2025865e446068f90949e7a9f8294f294b094b9e92f27d9a1c53b053ed,
  0xaaf9f69f4bc9195b49d1397a0640d274853e9cc15654e91f485012079b2264064281a5c89d7c203274bd0382abe89a22c9169b1a2682bec49e2247d3ad3a9d84,
  0x6242af22c26cad84cbd3909e99a40a6d3b42623337d881a4298c452712182a069d69d4c4f96397840d6a9f2bc51a0699b4cc9276fb888c98b965416261ef2316,
  0x3d132273b5aca7a7a812129d2a2afa7290866d7d3ab31365989d23d062cd214e6be2753ebd11ea8a7690abe0a2ca1a38f102689a56b0924280905cea7681dfe9,
  0x2870552c8488fd3d278289e92f0534d5dcda7c52d5544d6a829a72f19250d94a79112b52e0bd40eb70924293c46be207095
      ]) (by decide +kernel))
      (br 137
       (chk 8 4 2 2 5 15 (p512 [
  0x60ee44c14335724267ab51534be0ad18dacc5eaaa28e36236fb45d9212aaf2cccf146c50f764af48d9728d28b2384815e54cc51afb48d2111684a8484ad62aad,
  0x7309173010c95ed4e964842da4c7b918fb33c3d9327d92645a348da3f53212aecbe0aaf2ba84a4e4253d515929196f16b6527449d012e56a82d4e961115ac867,
  0x8c5e95d45cf6335093f87b4259e3151128b0949846ac25aaf467aa62a4451519e4198a49a4ebd45e7a1f649cb54248266af467aa4235f7176491b062af6362f5,
  0x344254b95e905689eca9172414fb4251a3ee5e932aa688849a2b52a58a4f4c53062a4f4cd13252c6e0a455055ca
       ]) (by decide +kernel))
       (br 143
        (chk 8 5 3 3 4 17 (p512 [
  0x90771f92f8f45f3612a814a42644aad4af4081b5327b22d3b0508b82af4255a2bca671b4fb4c5aa020b0c4559a7ae51b5753ec4c549daa28a8f75ac9b2360323,
  0xb934522a12b6265a256d7bb7a5d3f0511680a0694a425760a8b93d404574aea7c151a27656cb968a9f05485010812e602574b55e6224155f55a9817a9d80a6cb,
  0x892065ee6ca2abd1a5850109d80eb45c92a4d8c526c952e53d27aa7e6cb77327645903a7b368316a0b58da7680dcc83518f740d162051b4da3468885345025c8,
  0x1ee9d4452113ba79a2574d14399e2b6b522c49d6d8da062d4994bdac2f50681d3c508652e52ed1a98c113262b44b9136bd1a24a99e8894a5c97b
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 16 (p512 [
  0x70bd2b4c5516128acbc2b59a2b4892cb1515eadaf5f6a5c6d9249c5964e4f89f57cfb45a5f152d617afbb2a5ecd89fbdc5c5cab63ee2b1b05e93efb8ac85a731,
  0xcdac68d596d761243539ec044695a2d246cbc2be4f1511a80c5c93a961c62b1b237115e8bd2b4235752b6cb1508d8dad311669152a611e9b4c929425f7271471,
  0x33a791749d5534d051a682a4eb90b559c8b5557a8299e4552f45eb61729f2cea7c8e96ff15d5a99e58d1e22ebd4e95f2e49d416f654505ad89d2e4b9936b6b5a,
  0x11aae9f62f45ed46c3231ad54e77114cd0324709aa9055acfb1f6b0c554b046c548adbcbda5c5c8a9a649d3b29b6bb0c8cb095d88a1252e2e91abc142fb2362b,
  0x62a57e220a38abee2e45c45d094491768dbe9626c90b4c8bdac2d44aabe2a48666b391797bec8a921b7d2c7dc149ca2a2848abec316134b7fc8e865b52725ed1,
  0xdaa616ad12b57b2184882c9d1748652424caa8e8bd2c88868c256151b34909735857dc4b371522a88911b0a52576a6afadcf430e9cc157a4bc64a0a4871abd57,
  0x3099d84b28b3a7cacd96c3294e62a584b2ac3159388a9a2c54a56d2f25e9a32784d3c2b31bad95e91a8e2e4d10d12b49962a7e1227254c6e23552c21a31b4548,
  0x4244fa428496157c8cb09723156157c5c4f99b111594a521cda5f3
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 148
    (br 138
     (chk 9 5 3 3 6 16 (p512 [
  0x5c48b53247da46a5162a695aa916a9f296a68a52c55b89698d33ec6695ac92066069a56a84669856054229ec49ecd326d62b529f7da19912a4628ca64dd6db25,
  0x943255b4147446df64f98b4b6999a12aac952ad29e84d2d1da18ad0ad7dc5ca0ace4e322ad1955df2375b6cc4348a119a52d5d3ed02b54fa5e3ee821e45069ab,
  0x2853e2b682a97d8222b5c3a1212688e1cd338a7cc9058502acaba7182a9a324acd252a27d52fb29ec4a8631293296c3232e2b08fb52a9a64d2e56c52ba2e45ca,
  0xe0a2d682b98382b5f699905a7a12b926656d244a84f99e8d3357215a4da7c67962a97ddb499a9e2b4b9416dac4b4e576120a14f526ef592924a9466494b4b051,
  0x8b68c15097282becb6ccc2df7359e428294d306564d90756ad687491725a89f5683295ab914a295734990833cd328d214fad4b12955214ab53345354a468fb2c,
  0x2242acd0e56194a154bec82856ad533958b97d93316a91a9e99caf2e16b895d4305a65492b45ca95097248482dd6e6fbb6826ca12e6dea38a1324b952becad93,
  0x57434e5684b059d5d41624fd0e4
     ]) (by decide +kernel))
     (br 158
      (chk 8 3 1 1 5 13 (p512 [
  0x381939237233eca299a9c90f8950e2211b4b20a7da0c82a8402aba998484f4e592272b898268c163ac51a21a25cd3d598d9237da9683858bed31476129099b27,
  0x31ee0c9b6ab22e4c122d6b81a549592b91a3e40d4b8db460a90b4c95884ae49b34c2e932528a592a3ed112530b094e686a182c7468a722d492a7cb696d8fa4aa,
  0x67a3e819a28dc142d6122e4fb41c1fc9b81c7ca5c8e0a16b09445233ecc916a9ca467da6e4b4
      ]) (by decide +kernel))
      (chk 9 4 3 2 5 18 (p512 [
  0x86b98fa8449572578576576d60a0e206b54c8b92bc9d21d4ac519e3445096a52c948d1ef1fa8925698a55c852accb92d415da25cc86864ac5a9330362d260b1d,
  0x37250abab32b56eda2c4ccd453992897a57255b44e99a9759d0c185346b72581a4e5ad5929469c95731f09bb684995ecd2d4c2a73435b4a88b34da964a1ef252,
  0x97a5accc526caf84a7323a18a2a76b531415ad39da8695c8c546bafb54c9450d023168249c938cf304b3958b149d736d1a283858c0c9f698b32bd9514b6d34d,
  0xc244ad9a4c8835460a7d99311628c527658e06a8a745c8b13dc9da8b8956a9aa8c4517698f70d181936446562dab19a303adc1484becce92b3f99d62d2d17097,
  0x616658b3464ab6467dc2427e560cd5ad924bc8d67112124268eb515d0b33ea5cfb82db5365b42464c992499ec6db0937033447d99248cc92656a284955c89f57,
  0x9eb5102a515e8d50897102d32fb434a84d993036288d256c534d731fa4c146699252d1b68a062467dab495923aeb34d10cf599a2b58486696b093de223dc81a3,
  0xa7a571fa18af69ae48d8b58fa0e46ccd32656c5b685ca5c8d5749098a167033345bd5955e8669a8321b68b3aecac4b89b66c1c5a92e23686698aca869b059669,
  0x20ecd62d0c56eba66849eba66ad4a52bd8a49cd31a662df48ddd4ada57435cc7ec22d72724f431a66694334e432b12b6698259c1c83846d21b0b127d8f893c84,
  0x93a0e8fd3c84d6eba49d7d2426691a49d2168aa262c1c34c38ae4b34455baecacbe8fb4ac8d24693b3572
      ]) (by decide +kernel))
     )
    )
    (br 146
     (br 160
      (chk 9 6 3 3 5 18 (p512 [
  0x15687925c8891e8db4cbda02b55ec542f51b1452e59a5ea0d498a9ee4e9018e9753343254657c542e622f7628b905edfe36b3973013dc5ec45a653c5cc46a323,
  0xcab48b99e25453e4f1b648a7c44c911b93abe5cd956a5854f1928d972c510341c19f6188a0e8fa2a3641d72b5a6917172b534c888fb8d942c928a40c9f5ca36b,
  0x7b3145d18a932a25455f26cf2a498ab5152578bd4ba62d312646d3234c9980a86d6172bc93668ad6fb1d29e3454649d03324d321ea631503b08bd19eb5152fb5,
  0x3d8c998b144e8d15a901548974849da571115e4fa376b6991b629051a71124c814d905223217daf42f462ae60a5ed5b17a7924f5315267ae45197258b4e2212f,
  0xbb29535166afa33c41cfa689212a4953451e2a4d35ca5711a689928e40c15214e8cd274991330520268c4536b50a14f90520a9d5f54d193119387bc4495a64c9,
  0x346d272229f0b657e8e4992741b3c8db4566524b5a844e840d1d42cf578a1174b1a42cd2422c9f69d5c89d69c146055182a42584d12023fe4457e2297aa48d91,
  0x16109b8dabc7d95e5cc4488a8e3452e47c68d1d116795
      ]) (by decide +kernel))
      (br 141
       (chk 9 4 2 2 5 16 (p512 [
  0x5272a799b513ec80c5d5e59c64e9f9723a5a9624043eac4d33291d40901424c54eaf42c60a4f99ed14d882d3d6634c5196628cfe67895578292d53f013ed5323,
  0x2aaf064d1d7a909a22d4da12a2c9f54a9b121346a69d91f2ca7e0a4c4569475e99252e77651f62f6034d8ab4c27917699033f868b15067d9675ec69ccd3e678c,
  0x20d4b84a2a80c9d6615afb14da7c0552594b120284a0c62c144253149d475ea4254bed36c90955acc95e84868e64af69a2d63a30a3f1ec5aa544e9221b7221b5,
  0x4d13141656727a5d44b698a9b8287f31458a8c9b121a6a2e49d729f2a5f6a11156290345e4e4c5095692758947534406967dcf521203175782d6970940432a56,
  0x459ce45e93268b143c8b54e5f641a6c59a725a98a909a27dd460a16f5899f0517a8b9623f99efba6d1c4754d84a021324fd8539404205394053e51b14598af2d,
  0xca953e1eca528d6b1067d96195abd8a2d4fb49cc5166679f76b24e628d118b6b2d75353696a5a88c52d43f99efb20d37050a95e8a32f551405f60e2a9b0258c2,
  0x8ac05092021764e629531d2134d15e5892727c9b09b80a42a52124d94a3fac69afb0a5aced6404af2cf1e5f59e2cc835f49
       ]) (by decide +kernel))
       (br 169
        (chk 8 4 2 2 6 16 (p512 [
  0xee0b1147852a735b47d723074b4eca5a766d2864e4f44f5f6b4c466629654d353d22254a0220b074bf22a1af488952af2b4325952960a9d16a5eaa280ae642d3,
  0x5c57ca92e4c588abe66fb10583a2e8990945d6a45df65f56b0aec90a897b613460b13938bd2d6b53ec2390642626a3212af6297f20ec93ed534b1925460a4144,
  0xd70513a40a224bd8a8989f1fc7733d3b19e80a12889434fa5c4bac682820c8b88a0a7f26d9a9cabc136bd88aa6421dc3b93c9f33c809014256517a5ab34cf4da,
  0x24f5f05997b274ba753620c4da869705896a9b192c584aa3034e428cb9b6c86b62ca7f3364bc7cb7a4e9cc0c12e5cd864eafc867649d036bc22e0650e4e9ca5e,
  0x59459a070944483a26409424ea12970bd5ee1223e9a8ba7622c95244bd2768388d7c4250642a724b890a5d09
        ]) (by decide +kernel))
        (br 162
         (chk 8 3 1 1 4 15 (p512 [
  0xf4b95142497bec849f64fa5e9a45592314d35ac4fbecbdabeb0aa284ad34d5c95150d7d4ec8cb5903849364e89b50ca94b8aabdd3d17ab92c44c98b01525a71d,
  0xeeb51743167a9f40c448084797288c550117a126678ff155450190a7d2f7d858c45012d6c92c227e2297a02fbaf97b12a908e23fbee134d18a3147b3ed6a5e89,
  0x4849798b091a67d89b2bcb5baaee40d2727669946fb4f8955887bac4b517d4faaafb5c85ea
         ]) (by decide +kernel))
         (br 78
          (chk 8 3 2 2 6 15 (p512 [
  0x693ec515e598955ea6e0a049c158aa6881b253626d7b6191c2462a0a0fe62a04a52126047b4ed519390349e862850162c1480afa52b4c3dd62a8a264fce6df1d,
  0x3d92324cf1924daf4bb93662a4f471f6a5cbc95a061fd015e8bd4cd84b95a90351cfb15d95a9e19eb3324959924aad4bdb089527c909c57327256a7d0c5e92a3,
  0x81c9ea24ad4d545431925e99e1164fad4bd6989f59ea3610e26997a09f255623399f2734d2634d4ab90c95a9165997a66a6e43050c55e8bda68af2f45195e5d5,
  0x29ec927cfb1a6246af2f5927dd84838d32d49ec9c47e4eb3b08c528ed32aa586772705ea56f758d7bb0c8d139c96b2de47d7a
          ]) (by decide +kernel))
          (chk 9 5 3 3 6 16 (p512 [
  0x4f6f14a8f82a5c24c5d243115eabda61a6a798b3b13d82ce45ea8662d24fb42419eb513e67a5e225e8958f6aaa0a5094a9f2f58a2c47b4bd1f53caf69d8646b9,
  0x8ab1511222a9b0cac5884fc4552455472964ead7d82e95a8e9052548f9e91d22cd143a942f68e81a5ea687dac45888f576c2b7d56228091d1636130a8e8bd346,
  0x4e71eb5a224747b93911628851a2b529727316fb43829112c484a2e4b8a52c64e99a7ccf11154a0a6514b4ed262f58a54c1c41547939054458a445522de9f212,
  0x8912c4a529890d85433b16280961445399ddac5e947556be5555d1c52e1c45d2f43d83e478e29752c2d92e9fb0cac8491f4245ec4450c1d3e28c7952b1490921,
  0x55e95f2182a065957516a5ea7a4c965ba8a95195a9f8895117a5ac865e14fa6af51117a53547b1adb8929b2f8ab4c2a4c55f63a484bd19a9e8fa2f4e3610b559,
  0xd256120bd4dc8527256222d48754849d7b652a57716a389532f80893c462ec90afa969f2bcbd2065195e83828952565ec9d174e483ccd92c50bda68b52bc27ca,
  0x9ca388c9c22b654457a4f84bb343ed9a9e8fab50b64595f88a1225c58ad642bd0975eabe0a9b034a2f150715893f117da9a50aa495aa2254bd9082d5363f95ab,
  0x93162a317aaf2d67dc442c638c14fb5e852b34933ed463dc28d9a5ec15033ed3e534484b1a5a57056795f4ed635ac419
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 158
      (br 130
       (chk 9 5 3 3 5 20 (p512 [
  0x640d7313a5cc1d234069e1825cd3c9940d2b0ff1629326cb346f1f094f91b24e9d2de6791e7fa7df624e91ad4c53045896626cc5a4cac2ce367fc4c8dc7da2a1,
  0x6d4069a43bec3f90f1323693c7da229e68c6e07511165ad4629a8b2755e0fe4da74c930484a961d8f6b9132326131b59884c9d432baa516699172b1151b5c7e0,
  0x89a23094492349d134e58a2936b24ec58f86954c91d748da4e47d494c907a7a12895996b19ea69671b08d8da3a609672723693cbc8d842c6c91a4e4523a9625f,
  0x2e42f74f575a7498fb4452ed61f6b5a9657a731b91a2616a22c6c8dad67d93626d6a9d3264e2df279786496aa4c6c48e369d127579276b09f2bd4b8dbed13159,
  0x7673ee463156d2228b2925b569636d74d286b39592b2e51b898d33124c94959a9b2b44e3a3ecb35ac1f78f51d6bb89248d9665c96124c247d96380d9e4e31513,
  0xa53d6b8fc0c848972253680a4e426a644c89c24a7889a06128924648ebb014e84491f4054733ed6a7c9e3653d0914744e12635cacc0d3a4a1285315f657cb5a3,
  0xe9450d3b799f1b275270be459025c85f18a8b2bea326cb656c7fae53b092135d4fcacad98a5c845ab2c9a7ca32c49b2d8a333c5196245b591b47559237394ea9,
  0xb91930946e220b54db24b12bd32124652364792e304854d96c4d9a649b2484909c9ace7d9169d292889497d89d0afb7b049144612890952755ec5088abe12b95,
  0xb5a1289c7449d2e578af27c93bed134c89b226ff1a71b5a91b15efba7c8c5a945a7aba2d763326931f1155756a564ff7d8b157434cc58dbec8ba48a3136b1848,
  0x9d59d130614a9433162683a7280cbc2265f5756b276c25c8cda5eaf27d678d83ed5f13314b98496b63d139cc9c9c89926d07
       ]) (by decide +kernel))
       (br 145
        (chk 7 4 3 2 4 12 (p512 [
  0x54cc2074fa89431d2d6a7aa299b35361fd472bc9f222d11335798abd7dc6c448d37f9175c89b99826e6701445138e9272f480acb173451111b7da2a9b4cd9b21,
  0x7a52d7315b0c0445657111f666a263edfe5c8d13ed6b44cb988d148a8a5345035a9721fd670a3c199f2734d3e45d4f11a8ed44d35786497a66a3a4c9a327598b,
  0x4ac2f5f6ff23a28c69936bd8a8fb998c91
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 18 (p512 [
  0x296549d6b5ac76023ed5d18fa79134ad012cd215aa131d202304c5202bd236b17d8d33fcb909f46cb969a5662ce56a3ee134d242535170d35eabcb38db262b4b,
  0x6693c044862a45623312232baf842a9abdb4c745a88bc9d43b28939fc8d0a393bee9a17a8bb258a57c93df41fe5662bfd6b8e96524efb2ca90a62c92869cd344,
  0xb3b331734693f311fe5cac47dc9d061fe5cc5d5b40cb7caeda2b6b5bfc5aae52f9cd7da71522280933909a24455926668cc6364465620333ad9175ac8a95b276,
  0x53e8f19b4fb128084c4f28195b95a7eb24068e1f71b1732bbb9394c4a6cad212bb475893997d54ac9599898f40d21a28a2ac4c13141feb5aca62bdb091727c4f,
  0xa56a2cb59214aadaaddf490dcc528f64090e3b97949cbd4ad3356d3e254bd4d8a694a88ad4c92f55f1b117b59115f47bac989a3d141ed015ea421eeee1113caf,
  0xf88123d5ea51274698abd19a5eac62e1f6bd445211f645c5ca3a1280a042868b41d3622e2e9793390bfc3ed315ea2e59c8d2c484a9a97d564f1b649332859316,
  0x333ee2e1469595b2622c50c5ac846c46628da4e11e9b90a562be4baf4889275ec6c6795f49d7a13693a36bd57a3c49e3656ac69a63cb199ebda38c5177468c14,
  0xad55f213f9652c28d91ba4d346897b4710a24e5e2f68f0193bec7faca49d1b45c9b28d2b255925aaaa47d2b26295d7c5bccd56c4cab73944e3695bec3ee368f9,
  0x4b8af3dd332d7275e9663fe2e26d2745d3390d7c1624c9036d17b014463616309446420bda8a231b15e68c4c88c5d1a4aca689b546228087b164952748122280,
  0x1214252b212a6a5f2754444513
        ]) (by decide +kernel))
       )
      )
      (br 152
       (chk 9 4 3 2 5 16 (p512 [
  0xe84bb2511528bd5051128d722947b26ca30c599a7d1e8b69c54819524997a2a5012f48dc5c25ebd0ba5ea95fe8b8a84c94a8daa4d115552ae481b049daf6231d,
  0x36ad92a5c8a62a676ad1522a51a2f47b46d3e3ecc1c6d5f172aaa094121e3627d1e2f4b15c84ed4f5cdf49dab47fa222e676a57da2f331928884495b214bc955,
  0x243455851e2c56d49e369b0bda1ada17aa9254a5283272357252ca347a8a17aa949e3617d46eb3114ed9e9f7d87fa4d5b32f3b51c5c9fe126ff9d8bd4ae8ea52,
  0x44757af52b0caaaac228cafbb88f5b445b3ca3468cf08f579475fa0962a90bd446b241d2b2c256d731757d0c8b8c945d26236c92c5472715222d7a4854a2b4b1,
  0x45c6491b88bed2115a5e854af4a592ead2974345a2e52d55282c51064697a17b7b62a2cbda4f178d8b14bc445013fd1693d044cd09bda2eadd7e8a28cb105ca2,
  0xad24f1b16701
       ]) (by decide +kernel))
       (br 144
        (br 161
         (chk 9 5 3 3 5 16 (p512 [
  0xad6141e0a20afb475334250241622294fb54ae483a2647507add16bf6f29a8887f33c25f6f545f668a137b1eed5d6e0a3450956e3a4144da5e82d6d1f3eda753,
  0xb95dec3152fabbd1482882cbc83a5f8f7d95580dee9a1955ca932b4055b8e85792f052128a8b58e897ae501a6a045aa9a7f0fb8aaa6962130544c4060a9d0d0c,
  0x66b44fb2ee48ccf1fd3e2e51d2b5075ac5509958cd4151d1ee699f68745d091f6899618ba135fadd14172b69a2b1a129309357c9ca582905455925c497ae7610,
  0xeb293c447da2eb11f658aee2c577a6a5e5f480d7d2f99899962fb2d4ad8889f8ba3e2b6123a47c9b3450982a46334bb90597847c54ad4fa4c26e5e8aa26cf7d8,
  0xdf6456275b15b82c7c2d6022f4b529b513dca5a735b15e939eeb14ad1e1a7011c493c7c58a5f5b5c8938fab511669a947da2e34caebd0cf7d8a913e6994d2bdd,
  0x82d2c25d3333c9f8abec8ac4c34e0a8a89f4b
         ]) (by decide +kernel))
         (br 105
          (chk 8 3 2 2 6 15 (p512 [
  0x5499405530746e8b5b0a3a837baa95b2934117ad182a371f0932e5a24e9f62b4a1058ccd02c296ab98a851c15393ee36344fb14759d732717283af27dc568b2b,
  0x2eda3ed334bc4f8a4bed0199a8226d6aff5f42f60ea495a80ae62a2f45193ad12842f4f6b917a3fd595a87fa375554667018e9490631625ce060a808958a8d14,
  0x335144aa925ca8b0756c54346965084faf48da96b54ce024148dad42f4a57fc1e931d0c154c8f7da825067256563506962c69dbed414e87da82bd0b23057aa0d,
  0x9c84baf54d6883fe96bd2c4b97dd2434549545f741133a48c92e45c9939183a0227d2316a27ca97fc041f8f61f69da3d5eb95e9071742e4b5a48b9839f501b69,
  0x1465cbec9b20249a8f4b1015ed263faa22c51b2e50710141d7a36a547da95a35520e
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 19 (p512 [
  0x88b9a0ad4a1478a09634964913455494ac7f84ca94ff80a574b0b504cd556b1b80a57238e9413247dc055522e2f4517d8b9a0c5488c7413efb8aa3a95c8e8aa9,
  0x413452e426964e5651464fc55097d8b30554094188a7c5b60a8ea956b2b5cc9c4056a5887dcad1f19a9f0fbaaaf4a68caa528572584652c45e9629717a7da225,
  0x68880c16aa89d2ca0ceea61430552441e0a2d51338d2c49860a8c2f47149abeaa24c7112a4fa8cbd05349abe2a294bd0bd5799a51a0228d4a93a2beca09a2509,
  0xec36d8aa6c5a8cf2f49f26da2345423345ea0a7d93eb545e2a0fb506ab054e90720a27df68ea2f014ac9da562d4a64eb4414e2a8e93aada285ac1c40c7c40d84,
  0xca4895405f63fe83398287fc8c609a266c151114182c1c3fd1b6891b3357f91c063a404a493322e0283bfc809014593e8f0c17d8fb6488095afb5e68a14256be,
  0x54f75e9662d4c907ebdb6e042bcb57d9092d46790e5a94a8b10247a7d4247d6d12457e568d9428f68b34406a61f658af47d2d5fe1f7012553a15f011a2a147a5,
  0xe8fa948da3ebd82847c14b3504fb66b4442523525078eab43ee028396d2cc5ecb33387dc04d11fe83459eebd0c1166678d8a12126320cb3459b42ccbdaaa742,
  0x2d48b99f1d22e0e28122c9727d6acd29a38abc2256a82a9abd0e24c90a4b9531f53e4ac25e02c1292aa932cd8ea9aa12b252a8233c9f2
          ]) (by decide +kernel))
         )
        )
        (br 156
         (chk 9 5 2 2 4 18 (p512 [
  0x99634f4bc0fbacdb54a2357b1718a46d5b5e99a2ef5553c5897b1347ef6afd06c315226818d349d8547d13688b50a514658b4d73072471f8a859a26b946e0b1d,
  0xcbd3d1317b41629053257313efb4d96d2db2b4045aa82bd69c6c5e955404aaae2bda0a572f1f662a5f1747858aa42ce0ab691a19b495896b2368fc05795ead46,
  0xfb25f795b46990744e5e5b4bd95dbc8891a2035919b3bbd854a934d64854af280d3d175254a4148b505175e8fbb6c6d8a2f5795b4b99f6b69625c87dded3e578,
  0x64695d0d724ec64aa4698b1b6a265cad4959f62031b3fe774f1f62d480b4cc98da3f17a4858d25135552f2564ad1fa18a569952b90fb15ea5698c954c6d4244c,
  0xbb5a9ebd202b38dd24b0941525978da4e46cc588c0c9792f5ea2e2d4fb0955eb4c54db6363fd7d16a7dabe48c919f71b5bcb7d7eaab6aa47d8b15185357b4c40,
  0x222e26c52beb08b99a7413ec6296b93d86367bcac89a36a7a0e48c556365753b272b656d535092e9b8085553c41d134aec2b55c92309d4da5727a1acc5343fd2,
  0x2d72744d1b2ca44e36b50452b269dd636aed3c2d6374116b506968b4bc93a828991b45ae4132a0b3b1b4bd235760
         ]) (by decide +kernel))
         (br 141
          (br 143
           (chk 8 4 3 2 5 11 (p512 [
  0x74b94faf4222c98aaa676064aa62b4199a0ca292724f4d688bd40c4053f4da08bd2567f0572c4b95e952af29280a822b5629990140d2a9f1014fa5682a8e2ad3,
  0xd45060ad108ac4682a99d889ad46296d4464e324b929ad19dc14b7731111665ed060a504b12065ec145793e51b356a166a2c15320cb270fe51d5e13d364148b2,
  0x15944c2b6b289b243164e8186d59901163414d840541b6b134d18a9d4fc14136cd4168245511958c922b4f2
           ]) (by decide +kernel))
           (br 137
            (chk 6 3 2 2 5 11 (p512 [
  0x12863ad111628a88c14326127dc54979f68b31e835ea3aaf296958a3a5f4154445682c92965fd5152545a3a5eb593acc3ec3fd6a7da8ca0ace2a4ac80d2e3aa9,
  0xc9294c3c9c44541828c7c151
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 18 (p512 [
  0x305ac7692a0abc292b29fd3e535493069f345462130547567272a440d46961b410252ad63aa69f628cafa394f51e671505cd563a82c44aad443154d82d05a72b,
  0xb645692c9b98c7c74a4d34a49a223b4962a4e27e225b09f2c509a489f88bec84a22c92ee2c4a6c14b7412ee06d93c14b6b3c38b52925ca2c624a58eb2e5262aa,
  0xec5540cd51c9e8e62a0ab6d262a18aa4c568a0c55ca9b05a09452cb49068c7692c549d11111a6a5efb13a848a6c155b3ee2218a93c14fbb5d0488a82c8915516,
  0xbd82d065e312a533d5b1724aafa5f48b628c926cad2f4cf27c4598abe97b8965d6d2c553159989d192a695952e9215e4ddbd475e89f2c464d0553153574593b,
  0xb05579235cc5aa0a23aa91fd2454d6d674119e147bd911b9acf550b74f938cd1a65494a64d5454da6662db5597d14524d15195e20b45a88a38fe51c7f62c5552,
  0xeb4e3b4924e27c9b19ed145c4fa763a8289398a49e2a82a7d724550523a82a229f5e893ad4c52f499a5f4d067c8d9a53d5ba5c755253466af467aa48b9531d16,
  0x4a5ea7caf04cabd7a59c149394b33452c9d1262866a7cbd295a2b516a3465eac93b4be0a9b0991334b5aaa4448c12cca991a0aa124e918c54c9272beb2829235,
  0x5a699719eb7c9ca599b3b2de4fb4c519a733a8d3c15f4b10f338ed6c6264ea687fa54815e840b152752985112b5426aa11a64c9c518d66798acd5b6963160a1,
  0xb834cd3634552b51366161299a864626c51b453369c74295591854b3354d5d63b0512765ccbda579918872657952a222de69c9c69cceb228ccd18abdadb1523b,
  0x13321227caf28ca912768b2e18
            ]) (by decide +kernel))
           )
          )
          (br 149
           (chk 9 5 2 2 5 18 (p512 [
  0x8962d2555b08a4ae68a5b16a5e8a322d7240d429720a41430abdb092254ae451a869223622fb00e35fb0c16934b14d08d5e9c6c2585422e622d315a62b251f15,
  0x7d96d53e0b4d10208da19c59e52ad693610a57d9592c60a2468ea7cb1316134508948d2e578b1188afa796128e22d35c82f54da4ad41c575a482be864d8bd50d,
  0x3e91ad319a89b151da495908daf98a4b8c119b8f5e5f631305a5d245a98a548999174328ca9a7a4e4b89f2c45760a91af43ec7ddb60aa7a478f24654acc17b91,
  0x462a0aa0966b599eb95adbe3a31ab29d4ae902545435c8a4ae60a316831d3ecc944e8b091652bea392e69ae462c0e9a5356f15558b4d238ec4417a66d65055b4,
  0x1b0a764e2641ee3fa4c8b4695b2e50548d6a1ec8b508498f7434ba7c46b3c6897a5a98a4e8ad50e469b09927eaa62d042f53e305895c93a09f7f9676d4154152,
  0x4fae43e96ab12645cacd4d0c57fb32a2bdcad84ec9cd3316de49e8a2c2b917250967592c259d1e3e2f42e6cab389d042f4971542e4a
           ]) (by decide +kernel))
           (br 143
            (chk 8 4 2 2 4 14 (p512 [
  0x862280c8c45c14ac99a14ab327cbd82c9c8aa0a26645a5d4a1f43db4562d39dae42c49f264bd93a06285411052d5022b7595ad3e2b7595ad3249d4a91c063a9d,
  0x2c69d6c889119984b96629c14d393ceda220c4ab4c54c8c5e95264a6c48d9a898b593abd8b45115314cf12eadb4e669188a91a8e9eea931499b3c2eb155e47bd,
  0x24ed10b32f64f4140c8097a3465b69b3b5ae4e818d12228bb4e671d13b82a068b845ccc89cec193279dacc4ee4e99a2eababe0244495525012
            ]) (by decide +kernel))
            (br 137
             (chk 7 3 2 1 3 13 (p512 [
  0x4d2c15e832f48d5e4bca0c9d66058bee47491fe28c7f314af28a57973277da5e162a32cd275ad043fd928b54c545aafa7b96f126bd2de41501a2c54d19da5f1d,
  0x1270bda285985ebed1b459782ccd1a3ab22f5f7615164f0512f46a4e504a
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 18 (p512 [
  0xb978b5a97152d6a58d3a4a236128a13654c544fa4e2187d2e57bee4628a22cb95f567025d1f4d46b342b256d869ab122258aa5f640c7f9f74d4beab154766743,
  0x2b457dc9c12b1142428b1d82882d16d7014da967d8c79f68bd34a4aaa82d145eade404fb828cf5a8fb10ccf4b8fb25d0169ae62a2131d193150ff8ea8a82c04f,
  0xa78bfc452f13ac122b4919b619d94134c54d3d67b5d160217a529425694d2c3490931b5235789f51d2ebd0835e94aa95cc5453c91967a4a8ebd17a3351a4faa6,
  0xd86d6425055240d35cd05498ad848ed4e9617133ec65ee9315544aa99d4bc444e28f2d74f8ed4c17b15a09534748ed2eaa22b4ba7ae45ad55326a7ad7538ea74,
  0xca8c14d34563a149a5aa71d3254541432552bd98a2e57a91d0602415f616b611930922aa091564c04fb8bcbc829152caa2aa3053254915182d867615126e0a8a,
  0xa47f97ac90fb66a065ead5361fec96287da0e2d51aa314a952cebd69a3e2a2fe9b17ad10f7ada9e2d5325fd4f5eb4d238eccca59452c2b92cc4a8bd5caa6823f,
  0x9e2fab6d64cdadbfc3149711a33682a497a5254aa97d814afb4053e67aa43ee22c55a82557afb405a6b91678095f13ea496257e82fb2848094f2b68ac954858a,
  0xc229ec514f7f972a928b0928a5562a970feaf7dc8c918fb0a55a993011594a8a566b14b10c517a58aa56da48fb17aa0d256d16262d560e22ca2aa480d547dc8e,
  0x1532d74151452ea65ca8ad310388a2a5c953a58a09ef4554e0b071a2424d12a692a79175554f8a91552555a08a787b26d464b94f5cc56
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_6 : ClosedState 218 (0x40002001800002000000000000000000000, 0x2000000000000008000000055ffe02a2a0000000000000000000000) :=
  (br 69
   (br 144
    (chk 8 5 3 3 5 16 (p512 [
  0xeab9ff1d1fe8f93350480912812543fe3aa523a254ceb56999b3d12f1566625ca3c44ff698ff06c7f91ec92e4b58c85a9d413da67daf4e22825c9fed34663ead,
  0x1ca9174d325ca08ee259f7192687134c5ad852a1f6a091926af4809f69511936ad69a892666995d82a224955d1dcaea8b059794328c5cb4d118fcacc2ade4065,
  0xb95287da229525f010f63a8ae33d857a770ba428f210b2168292a66b93ed023245ea3f3328c3697ad317aaf5292f0f2b93eca35ac643d94a4790a2d4f2829431,
  0x404291727924a7da268fad466a84172d3b082e8e2af28c7da0b61669943685115238a542a52564a859a42864a54a1584
    ]) (by decide +kernel))
    (br 79
     (chk 8 3 2 2 4 13 (p512 [
  0xc80a5634cf234c914449a94e7d9c50b82888a8c479070508f829c58a89262262a0ae4cd949250e27da3e795e8b91255a974bd8889aa22b9314444be38af51aad,
  0x331b5ac5c9426693427a3e6b3d1462227928ce20bd8a46d333345490ac525f19478fb253614464a4f488b1e55cd38fc1469a132f538cd17218a5d57c147950ca,
  0xa643c5c669014bc97cc51f9a8a09f65d2f62f611fe2f44070246d1e94c1469ad64ccff94a1c69972a39ac64469a6628a1334b923c629a643972538b9194c4fb2,
  0x33497a167d93334e3f3508f669
     ]) (by decide +kernel))
     (br 143
      (chk 7 4 2 2 5 14 (p512 [
  0x351852a32d1ae4bd282179a74326a8ba0dfe504d3556224d4af89aa44897934e5a175574451b34e6b05102488d3516322eea134c914a98923a51a0ad3326232b,
  0x351d5291b89cd451a5e4f52f61e862de51a0288abed310157d4319f2e2d4bd0ba50ca2afa34c53cd046496b2d999414b55f1712d45d4aaa95e8d91746d9a2244,
  0x47462a326999a46a3b0112a6692f3
      ]) (by decide +kernel))
      (chk 9 4 3 2 5 17 (p512 [
  0xaa32334fb4651e5bd0b2bb2f3fe27354b846e268baf44bd7a62cb4518bb1d44885a228e9c488a3c174cd858cd2c2a7c2e2246a547da8c12ad32e99b2f44e56a9,
  0xc66c962e09790ce2af21c10d9a89a3ca624a389f7170b9668babd25a2894945d4724e0245cb92f622a53b817a51a3ca134cba174bd9691b358c88f10e174714,
  0x4096b4b46415ea16299248850ec28127a915ec143dc2c5856a12e6d4a82358a9585a0a2e5255eb4e5f2b1a653e3a46896946fb14446df641cc411d4790e027dd,
  0xa7169a5434c71b2a3abd3786291279334859c442e0a6688f222349e57292d3c5865a5ca2264a167dc5c334c54d4e2314a31751a564fb1749696a2ed5e1695578,
  0x62f9fefb46c5c21642ec32d46414a95a7a2e772de5192e53e0b4b26a8c93546547cbc6c828770e2691d52ad34790b34d8713c073629725a88f57ecf0b99a3615,
  0xd2c938abcfba183b4cd1b282af4b4b39a623d0657a872519afb8585f2bc9795eb90b9b1a66cd3fc979412e52a2559abd1fe14762972792f68214e7b2156b0123,
  0xc84a947354ce922d67a25f1b25ed326653d2f698c59694e6234c62b24a51a711928506029289588b150615e9ac6df62bf3326701494a39319993d87202326220,
  0x197838922b920afb858b3c14c7bee3629eb94f59a08da0abb2f15eafd2cff17150561a394f1b8992f3fc9799a4aa96ababc7fc6c97b4e63350d321ca39a9419,
  0xa3a9e57a354115f1328ec491e10957a9f47535058c9ff1b15e2674b4169e89c2c5348f295f61c43329c5d0951c48d99a0a58c954cd5f
      ]) (by decide +kernel))
     )
    )
   )
   (br 144
    (chk 9 4 3 2 5 17 (p512 [
  0x8869928ad9ead5a600a34a3ad32e52e2b53d4ac4f4aab951927668bd254b508985a028b8dc40912508bd1351d3891d335475511220d6a4a895519e495ca55e9f,
  0x37255e89b2855522f1f2d51923f41050b4ec24bd278cc948c8b988cae9a614b545c5acad1317b318eaa45a97254837a251d23c47aa44a95a8c8952b52b42e4e8,
  0x56a5547170694a488a95a6578a48aea326c7d8e65531eb3a5691a024adf642d018babd9a1192ea946496a8ca3c8cd045a93380a227dd545a9418c8b94be561c5,
  0x17ec6126bd23e92a029503cc7d2a5288792ad5a62c28f24c23e0252a3e5096192a045c9a652d6134d853b912951a62ea233d578a527a669948927a294ee448fb,
  0xf2b461495a64d8e2970bd4b9728512b47d2569ad4f23ec7112b5aa4ad35d54621679294cd2264f6568fad489d045e94aa0a2325058af4b9b396f51656fb57a54,
  0x14ae5e2e4718fc9423c85a5e7fa5da625cd314e1e64b1193ab44ad1f3fc93c05a60e69399a9b4ac7121695a024064a40525504de53b4d2e4941c666929bca706,
  0x994e20423a24a74b8d32bc712d53140469a251e6a43a893190e3314d9342bc558c8894d8b922541698fb95cf4336168090b46429aaf85a22714064e4649b15f0,
  0x11eaf49c971a68928258cff7d9275a94f1919a6992742a73310e211c9b5793369c046
    ]) (by decide +kernel))
    (br 79
     (br 75
      (chk 6 3 2 2 4 10 (p512 [
  0x47da473526296898a02af34f0242d052134b34e572f2465ac7da5a69935299a95912b250b53eece92ae4d315acd95c9c5e8b92f4ad5a8a08ead32a4cd37a4b1f,
  0x7533
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 17 (p512 [
  0xd4b9308e2ad18a5c99b299a8c523a63d622e4c5a2ac24d653091234e53d4958a588629725b5346e4f4b91a51f4e56b1119a5ca5a34c5c98a1d4656a7dc1656a3,
  0x3629b364f2b222131b591f114751f448a93159a42466972592555a4a51d4456a12a229dc89222ad8ae98a025c99a37101309f68f102b5105629731903a214592,
  0x51613239784d1a6a71053a99a91c463e0f695464ad16a54a12b90b54aa0ac526a5ea164660a8884dad562d30de268c8c44f22c5051e4b52e89b2d4c53dabc3d9,
  0x42c4aa7ab512a53a164f6df5f2929e8b16994f2be372d15efb48c172713caf247d2e2e424628c518b0bac97a21282b14bd9ab4c3361652d5b42eb2237819aabc,
  0xd9a2025d22eb133553270c563e0a1621f1e477234aca6b0b2ce3ac15a6424b54148297a5aace7116a7b25285c955e0b9acccdf6266added052668da4aaf88933,
  0x74ccd32be464cd0b05d57a2426644a7a80a555ec510aad17a56c9492ad62e53d054f482a7aaf212415a657c045e824c2ca74a8d73120a9ec7e6a2843b9ed3d26,
  0xa717928754949192b352a4224f22698a5ac5c92a029acbce22246299a2f64a45df6526330b11222616433d8cd1a6504d388c5d3511b5ac163eaf2022e88c8bea,
  0x5ee3f3d0d22a90e4052b258b88f16a954144ce462d56d979ff1911a8897a4acc41856b1f9ab4c4a9054cd3d6293512a5899b1755c3ba132f98862d263210b3b8,
  0xb2668f84a7d8cd94a5ab5cd4988ad1de171709a134da4d8cd31652aaaa42664f91a164cdfeaf8d4a4a4f8f826a528747c9512a5263e80af497ad45aa626296f,
  0x4052d315
      ]) (by decide +kernel))
     )
     (br 84
      (chk 9 5 3 3 4 19 (p512 [
  0x289caca38b18594d5954112a4b55950e4f110c9294de478bd5355f0b0bd969423296b618b84792ab111e4a94234d27b0c2c5865a698de172cd2555f114be5725,
  0x9d4b2d43ed5e5a8ec46caf7d9de6b13192448d35c8cd6281c52a58b4d1922258ad4669623791f2d85881234b117262a54234b166a3c3a9bdf6081669a697c2d4,
  0x3358b2d8bcc434c971019996b2f29a46a8e6b191067f9624043a99a88a940ea6915c6992e6f999de6a2544d12a29622af18acb9a6a38bc7c5044b95e777d96a4,
  0xcbc5c88525d6a44a8e3b01202588cd4741dd9a5ebee6a2bd472863ee8e772365195f6999d4464f4f18a5ed847d97a8912923d9a23cb15ed042859a5e8a321ca1,
  0x99222682283271f6a0d8489478971922e56a62a54b291aa39a87726c7129f175e8c525a578df332d4358a0c6cafad8afa1c5d559796728299a4696b349696a8b,
  0x14142c93a529cae4a08af28d733512da0a1621ca091a772262e5e9634917222f634ccb157858abe4f43163551272cb3928d4d88
      ]) (by decide +kernel))
      (br 139
       (chk 9 5 3 3 6 17 (p512 [
  0x6245014489a9c462d043c9ee220bead334c594880b14d308a7b4bd4a29414a3c97d8a238ae89194ad4688d1c4474cd3291ab50b92d4ca3ba944757264a2502a3,
  0x22af929292f4cd2471123cafc2c3348889a95b5a5e2d4f248d4a27b1111153682af1c51f010a79fe6b29c738d8cd4f49357bec889424455f1f46a045a95a1948,
  0x3d88f979c4a58086f18a3892739c6c39877226c68dabdf6202952245e906448a588922af8f9870fb47c6c5288f2172b4f58a21680a3c9311e94a54e224e62d8e,
  0x65a9b55e3da3c3b91e66a941dc89a08c225f29388772f4b9889e51a952665255f0ea50c25a688888ac646584cd28571a58852d4791a62555e5a91d3cb1434e3a,
  0xd2461680a943354b290e2a0c4493a165c875294b9308bd5aa3d5e49cd312b5aca42d55e8f588453ec5e962a5ad419622cd2028885d5793425f2b5aa6266ca41f,
  0xf8d83eecea599a202d320cc5a08d3444a5af9bc1ce0292cbc324ca3ba3e4e2f5292d43a94a1e4e250b4c2b592528ce5a65f1b23e1624c43244269743c9c4284b,
  0x2a1618b090b958a7afb24a62c45010f28957a3c5c93546d0b23ca64bc474486f56a442d602979421ec851e5095e8ea528628d38093398bfc69a6a80cbc629f68,
  0xd3444a70833c94f3fd6219c6b2c4799799a930ff1f6349e67a2bcff3ec2fab56226288cf63e13479978af1e53d66a343ba6a6
       ]) (by decide +kernel))
       (br 94
        (chk 9 4 2 2 5 19 (p512 [
  0xe335111933329e3e0be3a92ad355c4a972af44c3a99b1b2128cad48dacea79785dcb184d1cb08b15868e34e476515e466174d19a49cd3588f7110d384cbe4b2b,
  0x5f1ba389746c4d91262d653d16146d1e57c250b0fb478b0a9a8cbed094455eb9216216b557c4c4b8bea79388f2bc8285be4eaf57cbf6522298c747d9138e9d4d,
  0x31699f60c28492acd15746c61424795c91223c892952a75232b55794e0ba4ab4c668ea44438ab3615156aaf0eab3d3cb38af34d62a592d25cb966ccc1d509335,
  0x2d6c91c45ac8ea9666778f85a9f6af25c3ed09578af25e4e212af8d9de264244b8fb25cee5f22225d4f6712e58d4b2264aa5d1b3bace750b93bacecd98cd4585,
  0xc773fd230f6a523c91c14a0a3a4d8278ee5b5351b3d12e5d6ce49c8d2bc853b8771dcbe02237473fd2315e095725a91b53cbc1748580857d9e8259d233d8c8d3,
  0x74790b1f68f1bc24cf23794a2836180a17670e77ba7c9cbca0aa29fe2b2918df33415253bc7c47a9e2eb4f3fece2542891f4110b5790a4ba04479c4ee49c7659,
  0x47378ae4794f7b24a56d0a6695e0d87d8364fa38ae778d8a2cc5398599b24ab1594b2c646995f0b99d3c34cee28e1b2461de8280d9d5e25c4d94e37d9c2e95e7,
  0x48cfb29c98ccc46cd34669a46cd382a3453c74b0aceb7a162bc57c2cff698d35bd672be6656c899ff671fe778dd1c8e9fe28e77578d31
        ]) (by decide +kernel))
        (chk 8 3 2 2 5 14 (p512 [
  0xdd3d2fa68b110b30922b92d55a2d4c942d9b2906f2de9793816b27236ca8f51893a3cc58d8cd415231bcb92ae31636fb19ad188d42d729e8b192ad55e3363f11,
  0xd51b7dcc45c9f61b4b98290923d133ed6ab114a56a8a28420aa157d84a2cc58a424af11aa6b4d055c857bed2d668b12e56b0b16a5c9922e47db14629735d4687,
  0xb3b15352924e5f68486296746c16c28127a5299a5ca440c52ec14cd2cb352361211a378743cc25397da8446d924
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_7 : ClosedState 218 (0x40002001800020000000000000000000000, 0x2000000000000008000000055ffe02a282000000000000000000000) :=
  (br 148
   (chk 8 3 2 2 4 13 (p512 [
  0x4d3e97310fa979462844bd16175461f53e8167a5a609924bd252164fa62589225d0833ea8c32b2451a06b952925504572d492a82a291398962c9226a4b055b19,
  0x8485cad352928494122d425746e26ad296a4aba8196325d03a1903b68a4d0503605110cf5069681d0d6d5aa47252ca85a5e93a9e494a7b420089eada090326aa,
  0x9f5aa8440a925ca94b5ac6938cf3b864c2e42335499ac4ca1b1283866a84a1c8eae4d63625f55535494d6972b16a38a5a284a32b852c5746eaac92b62bc8e565,
  0x1414b5051525260ab924e2932d4159a204408ba
   ]) (by decide +kernel))
   (br 75
    (chk 6 3 2 2 4 11 (p512 [
  0x4cd23a3ea5f3d1925052f324b14a8fb2529a9ec0442c7f47d7a22963190b69f10929e4e2f4c1858e213f351c4a9918af27c5798d0b8c8811830b58d091ad6ab9,
  0x1f
    ]) (by decide +kernel))
    (br 65
     (chk 8 3 2 2 4 14 (p512 [
  0x9518411a45c9b47d07d305268d83eabd22bd15e2f4913d89251a9632810a72557a33c6728d4a192750712c9825e94a6f8d8bd2a4cf474711424897a52c2d028b,
  0x4c91254608e29f24ebd13e5394a4490b216808e34b828894059345578a747c8fa2f352128b882c7e6a6740c64c2c5894aa98d89f33ca513e6785ca02b59a9c4a,
  0x4a2833542c529231906f1fd2a575e84917d1f17a4663f03588bd0a55aa0aa32bc4647fa7c0c56cb529e3f354f8af27d6d1923bc945ecc62f1b182859521b47d2,
  0x4992a082b53353e2d4cf254d249d7aaf2465894a9a952a30915e879528488fabd578a551c6447d4d54a320ff3d4666a4f485a2519a485ab34538cb355248fae5,
  0x12342ca9414
     ]) (by decide +kernel))
     (br 64
      (chk 9 5 3 3 4 15 (p512 [
  0xe1c438a7c95578959394640d0b4ac97a173503f4d52f42d9a42b248ca029592b4666a9f12742d9ab10da66a6a458cd3d86d4285985a945c9524165689c7636a1,
  0x8b952a3242849a157a0673699ab9232464b3015a9922e4c912b16a7f4152f25eaf9387f18616bd07f19cf68fb352a7912b678763d85f47c772d85b2951d4593,
  0x4292f91a94c91928594a97c9552b528aa689f2e4a93684fb3cfa21648a42a0b247d282b51120f90a379054d9231b2e57a1b47d0b92f65e1f53e85ad54b192228,
  0x8853e1ec8719e52a3aa32bc3d8cf2954657c9d433189512a9f504a0c051d14a4aa02a0a2445e7a254a3474a527e4f1b3f84955e81a54a513e45ae51b8594b28c,
  0xa6c3d90ea711b15f2f5e94a85a54669829f081af4cd4a93d44866a56022568f90593a4a85a544aa924d9530120a4164e85a2636c915e679162571397a3a1bc36,
  0x2168b20252
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 16 (p512 [
  0x4e5ec923280acaa508922d9a19259528b582c2c3f9722d4572568fd649ad060a9f24e4b435414ea26ab93354a1d4b94fc744aa0a172858c87d48d3685ac5431b,
  0xa55aaa6962821b5713e9534f0495a89ed3c294bd1ca82b515ac98c88cad52554d244fc5c84cd64621c395644a90a7520a54a329a8a94d484a26ada0931405554,
  0xb50a55a9931951c53d7a529034059282d245ea5eb68a53ea5a0afa39930993cac1c57a5287f64a5a32617170ca24f13608a3c4e8298cd49a88b85a2680880b24,
  0xca7b26920bda7d94a52c48c9729f95c142574f47c3f892bd1352b50337b3d2a42c64aa4a745895d3ca4c7c65e9e5263ebd4d901528571fcb94fad70e61559414,
  0x92e57a3255a20281a9cb55289f5048294b2f9ac66e64c503524a48f6899631f13593ab6959355252ba3a2f6f12585a5693a32a4d3c52a264d5724aa02202a09b,
  0xb0fe5390ea9649275250b13d212b6cbd1f95a03052729aa922a5494d54ea792b8bcb445e4e2aead993358f95b5249aaf4a4b36634113d4b59224f494acb59924,
  0x88a59a95258942a30a3528a9a086915e9aaf481c2ca582a2c2960a588855e82f4753ec155e2f64e20aa551c642f52a5490e4054a2153e2948ba5f3514a8c8ff0,
  0xb595c144f94335142a920aa3c2c4f8951124a8713caf44aa443e8cd3792a5aa7e0a25542af14a27d6a3
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_8 : ClosedState 218 (0x40002001800000000000000000000000000, 0x2000000000000008000000055ffe02a2a2000000000000000000000) :=
  (br 69
   (br 79
    (br 70
     (chk 8 5 3 3 5 17 (p512 [
  0x2308e63041c5fe5293c98972608b988cf4f223694db4b91e48d9270941c2ec5c34cbaff9789746c5c9828fc5cb0a962ec0d0e182ff314608b9b06327dc6d46ad,
  0x7c3fe3280a22b5111958c18ca03053c91709a8bcbc8da070526ac5439c46088290e2e906b52f60250839a1d8a850e218a80ad4af3e81c606579531945d06a30a,
  0x3ea5620d5e73628c52045098a81ca4ff839745aa3206e39ad4ba18a8113594974bd0c533cfb9a97b1b1729734c8f82991d02378ba49c0c8195e41d8a80c460a4,
  0x8bc26a7a5335ae44bd0580a6c47d03134bd82a0ca10d64d942286068ba1c0fa418b7015a9420e640a855e464a14aca7a5297a2e958b54bc931b0fa5395e81232,
  0x2943ca028ba6a0d408
     ]) (by decide +kernel))
     (br 75
      (chk 7 3 2 1 4 13 (p512 [
  0x89a3ea0241af5a625e83983214d449b4cb58c849c651f818b90eab5414e218ca517a5299a6b20d52ff2623ed319d8a5a4a69cae5e4cc60b3a66c85034660f29,
  0x58e260a66203194166a958b52173520a9a94b2bb0cbc8ca0a257615ece71f15f90a069da569987d1c4ad10b57c1440b4e5e4ccd323269933959ce3f451f62b49,
  0x24d3318238d848
      ]) (by decide +kernel))
      (br 65
       (chk 8 5 2 2 5 16 (p512 [
  0x10a99090a71262792257a13c1193ca0b615e9c483a8d72146a94d59aff1fe7da5a3581fe4235cf43ee429ec1d6a20244af4af2e426b054a6285ab4cb93154717,
  0x3d1e4648293350c8653070d34cd6a5798a8190518266a67352f636414a11e51d1b4c50faa3305725ad1b4148da0a80972bd314cd39c7c14735486768f8a90fb0,
  0x11920b0b27a49533299360f25297237af4818c9a682c0c57a6242c82cee073514a37a0a42e6a54beca5a065e86d334bd5c8859
       ]) (by decide +kernel))
       (br 105
        (chk 8 4 3 2 5 15 (p512 [
  0xd1fe6d5a862d14ff3054a810ba9693528d2f45d8a23ab514ea530542182753147fc455b2914a628518e2ad202b52423caf5fe0aead1fe8ba4a56ad440b16527f,
  0x294642d33a290942c5ea1682d165e0712d50127ccdfe8f2062b5268f84967a7d936bd3149090f1120305a28b510597c2cff479cc5095223a2b84a3a974288f67,
  0x25f433ec4057a892849b2322f60209ce21f05ed26768196a224bbd24ae404b599933292998ece24f0a4a431f24e768b92199e1c8
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 16 (p512 [
  0xf0712d8ff41eae4f6825753d8cccc1fd0b299363fc9ec7ccd9aa2e18b051e4cd2a4b995c6c1fe0a3c91b2e8e2af16a628b91e471579172a53526cff8dbed02a1,
  0x24b91fe5cce41b948c516acd478309ccb92944f58a2e48f1fc9b528a0a133d3fcb93ee6b1b05cac32ba78510b637c6e3f03828731c48bca421761a7a0e8f232f,
  0x1727fa4d7a1f54b1907114b1942d7a66a2497c04f25d51d2569aa248f42c38a029b079244892f8ba4d88138abc5a8e2a4c0cdf05182628795c824972c1335fe1,
  0x314defb18a40dfe404c58888c9f4a71fcc509aa06c5b0a3250d5d33693292567f9468da3d02204b90fa20603190fb0b2029b52871237014285123681c2d3d102,
  0x89accd1b2f5fe1fc9a8c12dc6c2fabc90af62e4948153cff111304eaad222349fe8daf424e9651a37170fa809024da94f211242c84792363f95ea513390a7aad,
  0xb4be332908bccd392f6028f93d9a90790883c0d1792c4414a5b9990b4452b8d91128dfe948c1585254f4c58bcb418262cad469e97a52c99a523fa56a5c84bd83,
  0x5cbd486831d2024064a496161f4fe2e4bd40632a51015c880cbc2695b218c880c74bda09192b5012c32b518ff0767fc652b10b019ecd481a4a49549486821ff4,
  0x1011c480d644d9bc48632ff27a11f7d8385cd6656404a97f901174ad23e9cc
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 73
     (chk 8 4 2 2 5 14 (p512 [
  0xc8a5cacf2712b5724a464a5acd1727d92f64c4d522f42e57b054a8cf414bd474494715ea04829f62a49567ae46699329908669461e4cd94b262e254a94854aaf,
  0xf86688d4754a50ae4509f59e14a794142e48190a522353367cbc3891a548bd4b66646606ff53a5c628fa7da0a449053ed134943891a44cd54939846b347911a8,
  0x40d176099aff0c1568fa5499a629fd4a12b0567a8c17afb6785297afb7f8cf518cf19e7fd0c8291e0645d210dda6a72424086b0cf2f3785cab4509338ea06a57,
  0x1728d32464aa441572a1103469923349554881a42c1335433304acf62bab4c1204fe2e4818ce
     ]) (by decide +kernel))
     (br 70
      (chk 9 4 2 2 5 15 (p512 [
  0x223ead2bc3ed5ac10ff4a8d634cb53e91b41a0240a95464f4b54ac30ab43ed8a4c4b5949fe6d18a5796a5c8b93fd1bbba3a21c4ba592a97a941ecf24aaf54f17,
  0x29797acf2b54e1446695a9a9755e2225e95e5399eb919e56a52649cc2e99a810b92b66a53bfc2e95a53c0d2ea916a25e5d1e5923ecc952862974bd294794097,
  0x5a87f56a8cb9095b3d6a8291f56a5c1fca14051f6490167a9e0625c691c51b0350967139abcb90af3c94546cc21e62238ab41c5fea75ea5446e0288902568809,
  0x6370528a206572f15e8fa5e46dff1353af455505267a344d82668a1184ae294af2857233c52abca714e2d59257b146794a9b8d89739841582a52d482867c6cff,
  0xb3d4154a2b592970711ff014d9052443887b1c5231b25d5e444fb0f27125d7223e974bc4da5e38a966b0e71356845324ad0ff4463e349e42e461228ff388ff1e,
  0x414ad2d5013241fe8dc654a648204fb1926cc55a81b1feaf84ac956a8c2f92ba58bbb14c952841d152b67a9c418d347c8352ae41333ec65015a8b516a698b
      ]) (by decide +kernel))
      (br 75
       (chk 9 5 3 3 5 17 (p512 [
  0xdaf59a0678c8a2bd2d4cf0a57db3442d6a5645261697d14ff5e9745794b135482e8fa1f45eb51723e93642e0654a950e202cd4f4852f45aa0654bfd292859281,
  0x2f1ec8f1907d2255f0b34c1a94e7fa6d7a04d31a164dc648cb4c34c7d5c982222b92bd015e90b4ad1f81c14168da7905e9ed5f1352885a6a9eb3c9b0af3188e4,
  0x953d8b93347fa0aa58c1698fb3355a89c843d9317fa0f030fa4a9366995ea95287b4850b4bc478d316a7397cad93292568585d908b53ec1ed722e50100d4e5a9,
  0xfa2268a9b13669861a2972a5838a5266b52b252ab4979928e86f69a96bd0d31bd1d1f57a1f54aa97f84157a4acf6a091985d1ca3c1e068f12a9aa421f4cd222,
  0xb0b4acf62d452e02aca5689a12bd29669c1442d0141696998c94f5a74507b266a0c657a5a867c66028e92b34e1234caf82ae65e0634ac7b8595347152808f6d3,
  0x513544e5e8eaf489a92c916a34ccea50ada0a3a2950f0354bfc24280a82bd1520632b44d4ab93494b15e898694a98c578de1996a4da945797ac98594b07db4d7,
  0x342e0acf43ae49092f648f64d420cce3ec85035288f9f6a5508506331f0835a9c59e40ca5c64715385b5242f4b54bd1d5048eab6672114a43a6650677034d8b,
  0x85348af2a4de2a482a071f41d0b2021b47983a0a34d059a8d395cbc19da6549bc4163e83c754a1a6a51cc47c6f6995ebd1a69523f033d8a91f68e90b2a4fb529,
  0x23e952243245d578a92549b679d42284d9a689cbd9226d9e6f06f568cf5a9ec67a1c699f62a4ce4295e29c
       ]) (by decide +kernel))
       (br 77
        (chk 8 3 2 1 4 16 (p512 [
  0xac754a7507da0a6f5e95e2f5922f50a5192120a9794e198d6476023264abd388388fa3590a52c64c560a048d9fe232969f5825698a2b44a55b2140c696499e87,
  0x3829a71d20231cbd4aff12b0e647c8446e02cd5e8f28285ea3ccf578af5184bd463c99a511b55a2f45eabd054a8ad1fc4456a5ec6c3799eff105858d28f1115,
  0xaf9f642e368192d4a2b4135124895abd2163364a47602a5378713259e8f0ae40d3d11e40cc614e5498c8f34d944060a90c744cd1b37cbd7a304cf1339092b651,
  0x4cd536831f0c995cbd7a12b2b23f032b46797a33e1637a5e4163a4952c6c1455a4d5030c62a521378fe67a066552ca44152f3ecc9a3a0e349a641d2f17b1b40c,
  0x3ec56889144492b4555e99e6f0e240d5a4ac54a3a6f16a578c542d2a66d1c4f
        ]) (by decide +kernel))
        (br 87
         (chk 9 5 2 2 5 16 (p512 [
  0xea52c9252415292959e64a864231442d42cd1f68d9b4978f23f8fb48af48590b7d94660a962e284c529f0107132464c4d2f5ec6442c5d23d9a89bec7da955281,
  0xecf68e9133045d9a94b534fb95831c15130de3c9ecc1528649069ca028f1f4c1175221ed1d4bce201f63280ad525a2a52a504720c795e8cf3054aa7146fb19a5,
  0xb99a8b5284a51492e4558593d4a4ff4b23e2e45e97343858a52845eae529a596c33e86fb9087d9e45a90b8d8a119afb47a962e2e45ca4517236a5379ec479823,
  0x324a94849a92585a331b528c915445d922d57a1c4a5156664650b8d92c6314a4a89531a0d1e7511b41d47478fb399720874b11e628e68dbee561f71b33452ad4,
  0x8a94d43890682ae462952735e9172a46095a2b6422b63b29529bc2547133df68296a1f64aaf4649f6a910b6496b178d864ab42e97a9539889852ad1c491948cd,
  0x91424a9fc64885994a14745e2f632770d2284fb3bccc85a3a97c6c0fa88c2c692d8c91f42694e8ea0e665cd2f8d98d1ea51174bc653047126a97a2682c6d4248,
  0xb2e4c1192254a925a3c47972242a9254b525cd45492a5a8f2304ae679cc2e60a6496a2d48341d2f4796b4acc93998c1f74b18e2e548ad909058e831c5ca98d86,
  0x10
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0x4c89ca59267c8464a3e53ca519df7171fe83c0d0e1ec388694be7a0e28f224a127b35668679a4fa1747d33cf64063ab5047a5682cbc7b3e88fb4d058eae502a3,
  0x892d4f67f0fe968a5c1cff2427b6992182c754a2027d20c405218c952750b629ca1486327b14a9084a942419766ac1678fb4a4ff2e4a51a61f6ff47d72568a93,
  0x908ff81ab4cd3d8ff1728f19c5c8ce4788fb292c958d6415015a8f234ca5c04576430525cbc22eb540d1b13b69a366499e3e219ec7f9f6770924788f2583cab4,
  0x9fe47819ec1ee365287fb24a545c8bc6c52a0a648ad2943e23c0e96266ff7d890a9e3f97497a95a68712d5a92f11e3b95d5a26aad6689096a9540c4bd134a535,
  0x8a515e9617321425a6678a512c5714b4b8dcbc4094a2965a404cfa0852e5703829054b4cf5090540da71d23e3f8bd4669609567d5df653ccf4ecff45c6485e2f,
  0x51e66633c83819a63250333c2e57a69a06678cfa59e43e9453ed7a69c845ec4c4857b05a0a047f8333fcce6090544cfb25855678b9194a78fe4b0f2cfb2a949d,
  0x8da06ff0ae2e4738fd0428952484c15056a314631fcf210a54a3c7f2369a87fbbbfd06691172a6562d5194f4c
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 139
    (br 71
     (chk 8 4 2 2 5 16 (p512 [
  0x220283d2d5f97820e7daa64a5c942cd2b56252cfb2c44ab248eae464a0cc55286b4ac54b34c50fafb4f84ad6a5694ac919a9f12a56962a90a52a59a58a051aa3,
  0x293d14d7a409098187916229a36fb3242999321192468a15a94a810c95eaa45eb142d57a62a555e20eb520e5ec0cc54fa0c548b52b45a95b35314a59f68daa68,
  0x614a4b91925285d46ac29497233563277dabca125a9f40c468e25a8a50cd4117a5a8b152bed0224eb533456a0f034f8bd03c91afb5e98aaf40c5e9fd4e7b0ca6,
  0xfb216424532d8c52b652235
     ]) (by decide +kernel))
     (br 81
      (chk 9 3 2 2 5 16 (p512 [
  0xaa565723e838c129512ff0fb24d1b3fd5a83906731317d8c15365683ca434a4644b353e1014f94ab52c55241c7b404891016495258b343052a80a9458a85028d,
  0x249734f4c5f727948cd2e4b50d35ac7422495698c1939f502a525635a1253cbaa672f8d8c12b4a77f9493165210751c834bd1f248f2c12bd4a4b5230ea7f15a5,
  0x5a8ca7d5491b24a60ad6063ec314ad2bdf65c9a71b25a3c93569992ff2223152f27cf27d4a864a5441d317f8cac51f63e92aa915a8eae498a56304b5b2973350,
  0xad493ac4358fa9f66a044bd5a25ead4b652408a92b5622a4891d47d21495204794fa4c7f9823c96a2d5720b97da031b18aff41880d2c21c896291d41c6cb90b9,
  0xc8fab5075a9f6314d33f8ee870515692f0ee43438b51a6418b52e487110511a56b1d4f83e99ab5588d344aa483a52608218f24141d3e405252a5920893395e43,
  0x56a54b10938c12ea556a4acff6988558862b4e3a1e4d32465234d1d41c5bcff2e62294b14b141a7c16
      ]) (by decide +kernel))
      (br 83
       (chk 8 3 2 2 5 14 (p512 [
  0xf15ab103aa53588893e2fcacfb0be1e464ca4b97dabc33c0d26294a916253225063ed632142e5622eabd0311b5e9627f3d8831ec93256438ba255925ca95428d,
  0xf2735e8ce2f562224675295e112af2369515e8d912812c696a369f14a0d3276095e7f7d8c507f6096a5c95ea524cb1509ec6483f92b4fc6cb99e8875892b9785,
  0x1e57a52abc1cd3e7f95ead7da4c4a8894f95f3f8b11bc852251127c4a95288912ad39840b24a5314d6162fb424a10f2595f7452de2b4a557ca5272b24e494fe0,
  0x314b7a1d1135a94b98762051b4a5f69f2822056a588795e88da028f8fb1ae7ab53153e1825ca7cbd13e4397a5317a891942c49f1d89635a054a831016989f1cc,
  0x13129e4495b414bc8da5218d5a4a542b107f7da06
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 18 (p512 [
  0x197210f01284b96083e902d312a50972c11a6859e8bd1ecfb2670b2a60eb51822998a448d318a497f8c5305025ca9417a0794a85b052a3050e1fcaf5aa35069f,
  0xd582790a5a58ea7f4a9359799a8d11a5494a588c54cd037f972a1499251ff2125a9512a1fe953b912791821c57215dfe49d831ae36fb0bd969423590ec51012,
  0x9e43ed23578fe69ca542813d81b8f2bd2042558a52a4b293fc5e92a589029494a629851111d4bd1ea546b37931294f2fb0bd3c849e525c9a691902af1b450501,
  0x18a14a568868fb05a65c8fb2b51d47d075abfc1fd1f7f95e5c80da3ec114ab93a87f2548558a8457840e0f295a85cad54a254f24ad0141d9a334b52e484bfc5c,
  0x262cc45a95b259487daf4b12d44383c8babd1d4b14a8fa0f2850f2699f6950de7d8d9cc57911294f215e3ac44a55aae440d6a6986099a732e4529e52a3152329,
  0xe9427904f692ad3ca34871233c8e28d8fb7f842cc6b52471b3fd623046d47d1a95398b5202c50f252a545ac79209cd022daa11dcad2929518242e924bd8b2b28,
  0xf22d6fb0f28da2af52911262b25029324e25e793790e3ecc542cfe2df332572f31895ad52f3142c6569796d4b2b94f0fefb18dfe04260ac4bd04f1f693ad4ff3,
  0x5ea3e2f64a811421097a548f27312ab958a0c3c88d1595ac6eb10fa4947548d06795c94a11294972cd4bcb15482e4e68d20c419e4a50b95eac52a3ec3346e1ec,
  0xa50797d94a18a588f23e848cfb9cb3512a50797da45027b0b910b408de3050b8d972952a57a5089512a3d8753ca054a46cb90caa51751a27ab52a4284c92356a,
  0x254a118cb110b10d1b5ea5212abd324a1468108e295325127316221263236bd4a9fc18d02
       ]) (by decide +kernel))
      )
     )
    )
    (br 154
     (br 79
      (br 148
       (chk 7 3 2 1 4 14 (p512 [
  0x922248a8d8a2bca35cd3c828c52e5f6aeaae2bb054cc7da0aa3a7c646094e8c8ad7d99b31091b3519292b6c155e0c182a469552da64ccfb15e88a12b534d472b,
  0x1472750ca4882c9d3b4cc56d6482d84a6a5b4
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 17 (p512 [
  0x6dfe46e4ec512eb97d91b44446d1a8ed9c3ac14404828d89ec052d8c8c144656b51f661559a29598dab498b346792b56e5e4be8aaf232808514b9f641ae612a3,
  0xd5b4b6764b441b04d6699118d903958ad22282ae4ff13dd69066994b1b23a2be7b011012a5064797256a5b19105296364092f47961445732b5a8ad2547f1674,
  0x52e36a7a66ff7d85ca774f4bd271414456a5e84ae97274bcfb39a071b4795d4043d9fe8da572323647c80c9f1297b4c7fa3647a634118f57cc593beec33d2322,
  0xc14ad52c4ed1f81a5f19b78d34c4294b4ccda653cec69d2dfe0ecb8973abcbca0ad6998acd05195a9334bd7369c7c20a964255b69cc498a064260aa5cae3667c,
  0x82b56a48ae4ff17a569012856ad349e121529792f7fb4e5a112bd2b48c9fe7dad43fe5ea925ea58a72f6624be32465067d9cd038da3c20d1a49d31464f68f860,
  0x65651f0fb28476953366215ea560456da65060b1f1a6a2a97312de516132b97c6c49ce621cc525482a43272632f24297890c9d2f2956b6120a979333ec9eff69,
  0x2a93071b596f4764e18dfe8384ae45bca714a51829f693ab62b6b55058149cd6d8c5acec8292d9c8ad2f683598f8b54b4892b59a535493354b0adad60a66c7e5,
  0x9b52cfb13b5e96a56a967da5d0399bfc9588d8ca0a538957d85aab458c5a9370231abc39954f64cc9998d6b23237b050624e80afa7d9ff8120a6686698f02b59,
  0xc511a4a952cd23280852b14b50a55ac1480cbd1a25ec58e87b66a044ec4dc7d8284a624ec5a97a464ad2ce9b9de04a52c6fb6987f24d2350d2f40ca7a5890a02,
  0x11f0bd566929511d5ac0421d1a8ea22524953a92b4c5192fab44688d4aa3a888d659d0e
       ]) (by decide +kernel))
      )
      (br 84
       (chk 8 3 1 1 4 14 (p512 [
  0xe18c775c90246d6a19db3ab4cd16a62c6d9229d133342bcc63b921698c541ae49888ca63675698b4517297a271b5e833e3640b248f24cb923298a0256af60741,
  0x592117b013250b3789b3fd4e13685dec5ca025e99e634ad6b2f1925e8cd254668ba4abed5e5a8811b441af54e3ed2f33450a0295678cf2028c95ab5335468d2c,
  0x3544ccd5e90e4c5926906f19b2b0cd95a33335799e29253e524851efb465370b12b2f5a65092b34cbd5a85aaf54e29650a22ff96c7491a029694264ace8c8b98,
  0x7519a56b245395abd172668
       ]) (by decide +kernel))
       (br 144
        (chk 6 4 3 2 2 12 (p512 [
  0x42d4c93699a336623fcb99ea544a94b34dfe47cff0d63229c42e324d255415c88cbecc9988d3465613fe7abd14e8f99298941325314a8579f669c6498b257aad,
  0x29cb53063298a3ea53245ab3
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 20 (p512 [
  0xf57a8f2072966a6c9898a66905424fb8d891d96524b5054bd3367857972fb52850a02b523e2d505505829515a52ccd2b6363ba52c90c9608b9465015aa9606a3,
  0xa0c157a8f9e8cf2947523298892404c5466f656c53c64859fe8ccc6ce1c50126280a54eabd2865e474b5324ad4382052aaf1310e25799e3da557a2d60652c6c4,
  0x5d63e2048fa6256c6cff26af4989fe416362b49a4a51b1fe56cf2363f9fe0fe8146e5641606a54a86267650c0c53612bca7616d2b40d1a40e824c63b1b10124e,
  0x8d33068a53e533b12f2ca4699e9d90a7b24d2aa153cac8f92747c7fe6d1a5151b85927a085acec750b59da3ec5286062b4408eab3cac405317f91b4c55e2347b,
  0x4c91115ca667d85ec24fb4aa5d0369857a54b91612e55e8faf45ecbc698f629a8da3d45939651ee9e4265e183272bd1b192469f64b8fb3264e935ed9c2f60a89,
  0xd94d23ec3a673b41c6d4ebd1f62b57a818b94a4a13ec4b92b33498753342b99efb112b5172669277da66930fb3087315cde968ca955789d8fb42ec22566288af,
  0x2a39c6c4466248869a5cde2bc954edf68f568af24e6325c82c0c31a06c90c18195e7111a1ccaf3194f2467b818af25d0364a4c828c6818c564a7aa6a0c81ace9,
  0xcd3b418775046942cd34ac6d5e15e67c2d651fe44ad4888838f9268086b8cccd4a1bc2bf0e3dc4c85cbc4b8feff033d266b2551a2bca2a267dd9e828cae45c9,
  0x23e989ec8090a934aa9c7f8a68c8fb0ee3ed4d42d09489267b266711f6950a63ecc52e47363cee1f698c9d474becf4522253467a29195856a49df68f08f849f6,
  0xad4cd3b2944f48d294b58ca028f90969a5c2960a64880a3eb5192ad438a088d64ad4c511f404d682a950251d4f
        ]) (by decide +kernel))
       )
      )
     )
     (br 144
      (br 148
       (chk 8 3 2 1 4 14 (p512 [
  0x1543aabec5c83a9be93411623494aa4a9c88ad52a41cfb2574916a3bae53e3249793ed30a1525922853eaf548fb256898fba1d5449df6a12869599e89ad6c2ad,
  0x226d24e69a731d52ae441d9e668b51f464b352a324b55487d1078e8753ead483b353e41c60ad4a70926696a579834907d60ae453c4d4aa128634d4183864c1c5,
  0x2d46496a324b5a69b4529fe7d15ecd1a683857b34b14a95214349ca95056b071dccd1f697cad3e2a50b0fb34e
       ]) (by decide +kernel))
       (br 79
        (chk 9 4 2 2 5 17 (p512 [
  0x12322893c9987dd864e4965e4be56b569842c9305742cbab569c9d030b524ca7204a12b51169a065899f611f64cd2f5aa06ff2e4f224eba9e47da5697b4d468f,
  0x945924b19a08808ba8cad54127b25408c12867b12a56a4c18d7a3b96a1dce2475823ecb556c9c5ea0a3bcbc505193dc7c588863b8ad8ca8d72af20a7d87fc654,
  0x29cc19dad6323ec4cdf6d31ad524cc34d5a5e90a3fb040a23d936f6b094a3ed116081dace39b4cf2b54dbfc8285f56b05378fb415264152f918ad8e92747e224,
  0x3ec238e2794b8712f575305062a4568bd3ca5d034987dd8d013342d4fa2c55b192a546b90fb56a3a1333c92efb5e88fcf4ad5a85d34c9da9c5cd043d9067d8bd,
  0x9e4830628090b4ac9b3ed41202a760c9c8fc0c1f7276099aa317f5e94ec1a0256d2b8f90b97b4c5887b28c5d1e51d5a8cf3054a66a048c82064ec13999a15ab5,
  0x83
        ]) (by decide +kernel))
        (br 84
         (chk 8 3 2 1 5 15 (p512 [
  0x4c733ed06bd3251e3352aaf1f61f68cae4bd17ac9058b347d5193763338359f647ae45d2c4c91f65a91d479029b23a172349f51d5a992a3698419a664a3d5ea5,
  0xd19e26da634c1b5367d5e9454c59a1fed34aac425d0619b55465263ed9e32523031a6ce226cfa44d12bd20e8f84daf4c9ab8d35cab68a08092e7d3eda6499673,
  0x251d0ff23cd64193b17241d16823fdf61b475928555953108f13c8169d143ecb569bfd3667869ae4ff3ec898975cd04698975c95b25498c91f66489bb199d4eb,
  0x972d48084ab4c87568aa87569ab4cda2b
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 16 (p512 [
  0x3bfd4e1d485a5ea0a0abd02d5aa0ab127a97a16929f6a0a048592f2b21553ba0a5f27141565a6ad5e90558946b901e4525ab4c7da0c808ef055e8cd52a3d5e95,
  0x46810c14bd4a4f430666a09bc6156891dec7da956220f6740cb15abfd36414d320616a7b50440549ac90252b064e08160c9d03a1882ac48f4bda7450a340cc6b,
  0x1732552892ae542185851f743568ad3054164b4d2e4bd611f6b2a823e972c107b23d6a229491753d494c92b54ad3518ad0d3aa95abd24c5e9d469b02b11f6a09,
  0xa8ea5ed32c5fe8f0eaa490a389331f6d37f858d251ead16a69a321f471214579a664a3c81a2c9536bd1413fa06172c124e6f3ec608c685a0c5c9f642cff1fefb,
  0x30b94755e60cad272716a4b9061123ec1503a29fe7f538a490653c65310af524a72c632811a63eca78c84d98805b4ca529d12ff27aada623ec971bc58ad6c216,
  0x65fe9356841a03053ed0320618d034b92f25d1e2073b47cff419414953b12eff1732f25f3349c649582a8c6af4790a11e634b8fb1f76715e630e63b4187d8d66,
  0xcc4653d2255f4107d1928157869ae54b25498c11721ae667d8b925e588574592b4c2e4e6515614794a18c5ca22b0a3ca53dabc009f63ecd3464b15c88eabd1e4,
  0x2bd2b7d86b2c43090a52a0e661e4939a6fb1a657c664ab90d6858f67da5620c2185e3b9ed5e3f9f52e24e20ecf8ceb995abccf15e4ad3d1a6919e458c65727fc,
  0x29a1ada63f936a740919324ee2e51f92a9451536cd1924cd197f87934d721a6b9478d311f5c9fea71fe9319a9b36ab49e8449f444a4b45478b506f69a241fed3,
  0x60b3cd3324679926d2ba99a6234c8ca9d724cc3ea8c9b
         ]) (by decide +kernel))
        )
       )
      )
      (br 84
       (chk 9 4 3 2 5 17 (p512 [
  0x52e62048d648fb465315896b34e3e2d4699927559d2552a8c6797a24aa533c6794a95348d319e94bed11589038ea6c1f4816999a2228fa4eb5235469f4be372b,
  0x4c4a99a9b2d41a73324669c455f4719a3ed2a2c4954d8a516ab169d3c14a4fa3da6a32bab9a3253aaea5cbe522f492c4493ab2a5d34858954669ab19685895e9,
  0xbd5a8952061f6cd579a62952a931113e93ea35c851a328114e3e9025292ab125eb2cc456ac225562204b148cfb18ac99c8b18c866c2d2f98abe8a2aeaf15e58b,
  0xd5ac64892b636a34697352c4f92ad31622776f34d3e3391951a0c255a627ccd4191951a3469a5c33d6a6291aa147c0c6294f42d477d9421a6bd14d85a9632444,
  0xa51c2f6471941e762e51b929f45ecc48c993335288351cc38d3a3ad5071ff331461471941cd35699b410ce99c96522e4cd10a568fea719c9892acf14e49a5c14,
  0xd316362367fab4972d4d38892319cd38e88fc6c9f24d7a20c699f4b53341b4bda6a3a668849512ab399a282a3c7e36635888913f012e4206365cc946987f34d6,
  0x831941d1e428fb58c8590b9398c7749c4c29a18d23578ce96a0c8d3e85d0fb41c6d4592a62b123255463234fad312a6289b282d35699a338b9a32a326c5194ea,
  0x3509f41c6cff1fe931220aae47da8b3120e5cc9453853a
       ]) (by decide +kernel))
       (br 149
        (br 79
         (chk 9 4 3 2 6 17 (p512 [
  0x6236738889ea321c612d3978888bf9328464cbe9dd14b98f8c118d1b26caf9024f519828d3416225151b8e9ce4e1593da8525246828bd62a3b451a660ca4fea7,
  0x1b93ac511698a687142d095ca23274b8a512384a0f2920e5894ab929e94c6d42514516b285dbc949a65ed2d0797c94818d6498f623648d1d8191b82da43dae4e,
  0x4094a88c9ca7a671f5188fb4da10adb4eb28cc265f1b0e614b275c8a6c9c3cd851137858a53094b493c6c38abc1f56294a2262a8c889236698a9b5a86d0b5399,
  0x4d852c655b16ac506fb6a54f656ccf5c8248cf509fc40abc8ea0a4154a9b444d39386f1453ea5aab99b29379acad6b54ce3e11ed323499d9ccd23a8291d414cd,
  0xc50a2252a6d6a57cd346427af6b7cbd071615aa132751869c9c58888974a55aa8e5a8f0de5351d2c50216a95478524ea50d6ce61027f4cc389494c4c54abed87,
  0x954d8c9a6a3a78698aed2ec298c2484ab252abab597ca45c98a2c2a2c260618749e6288af5a62c56d2e417279a6a77274be3211141e07090e65864e564a597b4,
  0xada5f238490b7d86f474a7c456a733d8fb41488c2456c64c551ae42eeaf99a0629682a462c6320ac8cccd36af18a1bd6a16a52b14b1464a140b4c46543a59ec6,
  0x1a16b059e84156a7d8c99a304a5449594758a8113982a2248e3a1cc4120a7925cb138897c8d195692f21253eb288c1457bec4660a4265e4bd2c158de218ec414,
  0x2322b56b84d3d332c298bec5ea0a8c94941df646666c116217c58cf52a56ad4b3a3ac513157b345a9
         ]) (by decide +kernel))
         (br 148
          (chk 7 4 2 2 4 15 (p512 [
  0xea3442d2f2bd4b4d06494f4758a1647898becb942e9e578609730942e5ead698468ba518de47b4c7b11a609454bd096499ea7216970e29788d1f52f58a6d6a95,
  0x4e8683b3c7d90314f3fb154e19e5c99a82abd03182a715ec514b0b4988d11ac951864a36fb11b7da9467c14cd14e64b14a1c8d36324b927253a66848c23250ba,
  0x34c4d9092d5034716283a3ca4a362
          ]) (by decide +kernel))
          (br 141
           (chk 8 4 3 2 5 13 (p512 [
  0xa33592415772c4a7ab7672b67516325292cd5e87b1a7775948f87b1da5ac92e6cf1f6b1019cf67f33df6818a782a952a177698df4f33e3a14f090d384a565e9b,
  0x1e6b1925298a7b28d0223c69a4f4f47d2f047ce7474bca4c15a6b120acf0fe579829792f358c12c4c519cf6a54a97352cfb1f767163255ea9c3f91e1fc8f1bd4,
  0x2b63aa4a8f24a669253ee32629ec1cd6a1d57a18d4a9529ea398a23c7f293273143152753caf7d88d3ea4aa5296cf4aa8c64962468c53d8731
           ]) (by decide +kernel))
           (chk 9 4 3 2 5 21 (p512 [
  0x9a0634d4612ad352d4f4f2164da0ecf14649462a55a72f0c7c1c92d1f0e4f41ca92718298f9c8fb414d352e9e4e65e07f1f50298b4c28d0248a94b14aabd1f45,
  0x616a5ee464a5c5024950325456d2573092669ead6a7853b4d235ca4b39192b2cc4409a68f8a3a767d28e9d95b652074d5ec65622545e92a83c2442d1d40b4c6,
  0x22664aabc4a90b46499ce5252b2ad0e29292ea75ea9a34d4b6113352a9284b044acc57215e69ae5250d39da464150b398ae34d729529e83c0c15e9798d134aa,
  0x45ac4c9ca9b255eabd030d35a95e81a8c5794681893af7124e5034245357b612451a24b09978c58ea9c3d8d34d92e3ed4e565052762f67a66a4a62ce52a81a95,
  0x746526af12fb395e9b6092214f57d952f9887dabc7d92e8ea5ec11f731538a706e52491b79fc98abc519a64157b2f649091333149d8f68ea1662d2469a175b46,
  0x75e89891e56af485a127d8b12b4e62f4b147cd69704795a2c56f315f682af47db3c60aaf2357a4c49aea7b4a9190c14c5a693a54b151ae420a7da4c7b26d5e12,
  0xc2444b147cd623d0b2b4e62bca514a850d658ab526425233ec33df68d3da5c469f64788d4b90342858a0a88abd09938af25caba07233ec82c9c5788aa6c6526a,
  0x87b58a96fb0f23da12585f7052966995a53ce652f17230e2898f24e60a216b1a6c65261a4424fa299230520aa6c643353b41c14a6327499273dbed1eaf22298a,
  0x819031c4cf5395e2554624a44af5362bda61ed4ab520a508d3538de59d255eb144091f09367d852e33ca50f66792629562815388d21292a462c5f60fab12aa3c,
  0x9ea0693af4cd19a22285a0b274cd4f5ecb426d0b9289753bec2bc4147da0b652c64e496067b20a9b4bd7b1912e4da3288a4a568959892538b4c
           ]) (by decide +kernel))
          )
         )
        )
        (br 129
         (br 71
          (chk 8 4 2 1 4 18 (p512 [
  0x329507282ff8c8ff42d075aa5c4756a12ad34654a232b08b54648d8dd3cff4f90715a4f91a5294719254b958a8428e9e3789e97a5c9f56a1ed4e51d7d5765305,
  0x3843a771b4ccff358f608ca3b0915f99a76791a63898a8087d8cc6d6a669112950b4f232ff4f89f13e8ca14cd1fd263145a97262c6546830ff9da160964d9e4a,
  0x3898b254e42d4c7a165b8da76d31ac69a369e1a7317fa7c34cd61fcf6a718a14b8cc6d6aa316a6999a17a62cf4cd4f86990f3d28ccd5291958a6c4
          ]) (by decide +kernel))
          (br 81
           (chk 7 3 2 1 5 13 (p512 [
  0xb4691920d052d44658258a354a812228294942501055a59258da945ab143e96aad12e5a8b5315073b8c8ff41c41cec3fd822468ccce126b246828c58cc6d1a9f,
  0x7fa6cc527a66929aec944999a62c243054a6698a7d0c5424b57f933a288d8d88d325055291f67a5410946d9e5c9f5013256a668ff0e26084b9f56b1919a9
           ]) (by decide +kernel))
           (br 75
            (chk 7 4 2 1 4 13 (p512 [
  0xf2d43fe468f9ccf67f1624c5073594e47da64c4a748d1f1a6733d87b4ec968d42c838d38f884af5024653115a5296a7514798cec60992a17f8a5277192d6529b,
  0xf18b0d6d391a66b58b557c679ff4741e7624ca5a947d41423ad65319202a191f20e733d86d1e492a12358b6b1568ff4ec6b16d2a710ff6991f4ecd650cb62b4c,
  0x2b4ff07b58a0b1f23e9
            ]) (by decide +kernel))
            (br 77
             (chk 8 4 2 2 4 15 (p512 [
  0xda2cc44f853982ff16a5693e60ac6320d34656262ab2ff98ca4b3a7a8fa0e524839ed624250253456959555673357a2d4bd32562194812853152d3e364ee5325,
  0x36362c44a90e58df6724f539266a0e7c4fa1c9cc6c8150c7c8c9a6232b140c1c2c63284a66699674f6822c42f5a68cd04a0a321a68cd3e76a78d8ff092b14f4c,
  0x3c27d6b4528e50429e0a9e9f501a78a70a77fa8b3b336a0cf4608b5528c6b127646c93a7a7e4627e67192c6193417f94127ab1d16fa2c45ecccea669472837d3,
  0x21d3d69b2eb6d
             ]) (by decide +kernel))
             (chk 9 3 2 2 6 19 (p512 [
  0x829517a85629ec6489f0ed8a698c5244d6833f91f1728893e5e8b1324871da0c13b8dd163259c5f6991934d266b13b5163214a8497ac53f9ed1a3057352e86a7,
  0x8a8f9fe9f172bd16a5e9a6628ed06182315224290f1923e43b4c628e6649a693358a786f11ca18d94c4990a4f52ac52322f4473150a673d8630ad4a9ac5e93d0,
  0x428588f2bd33cc5389fd0617250d6b19283079482346e91246a19cc4664699d1409ea834b91d3d438cbfc58aaf0749a7c4f88fa7cc91623b3991d0cfb4d6a5c9,
  0x9cc2365cc65011a682c7c8f8f6ff41d6a564a5af5053c9c469a3e24a98c2c490b58595cc514b1f8da0e2f47b315fe8517a34962248b12b8c51624a96c2f6370b,
  0x6034a34b6c15c88f8824f63242d1f69d3d578d88dc7dfeb50b94047d5a88f882b52f5a615c810b9209127b306167905b5a91b3349a2f4f22351f11f80c6d0760,
  0xe94b1928b0b379394c498931262298165fd314f4773d924b59015e982304ee42ca6738d91d3168b4f2475f0a616295416b71f2729e8a1ad4b18c91f80a05a61a,
  0x32462f4ad8c95fa1cec182ad9d9ec1ac712b47d0e67f98a850fa358b138925858fe8111f41d231795a85a556a494371fc3a9625c9cc3ea122e4f281509315145,
  0xa50a58c9ad4
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 83
          (chk 6 4 2 2 4 13 (p512 [
  0x6226a5912fb5c923a2c9c5a8f61f725399614c448cc94689ea39fe2c5054dc6466cde9d91f27b3c6c6285ca032324e4e9f2762953649d1b11e83318a2c6d3e7f,
  0x44d4f47c47d72a29fe26c9e9729
          ]) (by decide +kernel))
          (br 90
           (chk 7 4 3 2 4 11 (p512 [
  0xf4f8b3a6cb5a7d1e2044793e7d2254b1b141b1a963ed2d505479990520b01256862be2629e93c8e8a2549b2328faae425019394a9f2b293a9a312afa3d9e3761,
  0x53d1f2053b4743e90547d594aa4ab1099c1d1f4adc431837d9d362d6a2c650b07d9ce472720b1
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0xdabccf4754a41c3fcde84cc5612455a49c7712e8291b416ce3b9f6af58899a4e8db3482d9c3da16a52b46692eb14d885d3c49c9ccd12a0de713fd313cb4d3e8f,
  0x3459e7664a46588b3cee7a66dc427df68f8b1aa99359998b148e4b450ee5ad1b298a5d9c770ef0b12e499ec4ac6cfa12240d84accc485d064a1edf64c4094fa7,
  0xa38b1beeb2568cf2728e24eaba3e9f3c9593352547d47b5a271ba0d8483a328291f9c91b2465eecaaca762e55946d3f272e3317d931848b0a469dd2c91ac491b,
  0x91a58c6e9e314d32b32d5964a2328fd1d259c846d63831894fcf4968fb52c8dcb5635942cb399a7fdc43ed253c8b18cd96663ec89a172547ca3a3f331f669a46,
  0xb2747c1c4675791941d1f4bdbc4bbfc4a9a71b588cd254c10b7c655e3fab292ac51f3fd3626c7f33cb93fd1d52a049193d5ca3634c49d4b4f96257c6cb97d8ac,
  0x2d2ab14d824a989fe93c250b69a7c9111a235fe64a169b569311fd1d0fe492e4af52c6caca0a49682388608e28d15d0b2162833b494f6918d8af1274f216a6a3,
  0x629d9013a838e648cac53141bfd0b1a6464d33ee47270ea808b18c95982c7d3e3350519a82d9c3ecd30f74f47c62bfd2a48cff59e0a66a7c554fa92a62304634,
  0x3186359e8e41eb24fdbc24c9f4bbfd621ed0b12f7b19ea6a176720e27ed641507ac8972be8f6fa08d398ae4a3a466491f42d063050b34d2a0e691b4c67a67192,
  0x10920c3aace9c90991a3e3ee76d304907dd3d014fceda666ccc27df68ca0a2bc49d3cb2a3b2747c
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_9 : ClosedState 218 (0x400002001800002000000000000000000000, 0x2000000000000008000040055ffe02a280000000000000000000000) :=
  (br 89
   (chk 8 5 3 3 5 13 (p512 [
  0x6c9e161ac8744d111ee848bab923e808931e612cd2568f8f727d1f5a93b051a27b81634b68cbe12ad388750e22e932b51ef115484b1015264b1f05b37c9d3697,
  0x29b0551dd0abd2e53e4948ca4a21af4b915310d7a5cc05138fbdc54a325ea0a2e4bd4163e42ca98da2c0e28c91654cd5ee4ae362d4b93353f1115a5a96f4f89,
  0x12b4c410e6f295369a9532f24a80892a0aa55e853a257217a5aa124ec64a91f892c249a9
   ]) (by decide +kernel))
   (br 75
    (chk 9 7 4 4 5 20 (p512 [
  0x2d24acd4c9592fad8d32be470910a97a47271a32d1275c913391fe4da4e69a168f5e8bd212236565eae45ea253e34cbd27c6993693b4497a869b93793c064305,
  0x722f6322e4e22b5a69f9293742c8ca028d334471125ca7c5250a4495a1377f9d4b54cda290d3517092a63fe9a4bd5b9192f2c523938cead49996842c64892029,
  0x25aad3a96a389735b11a7b9a72308d5c9130116a2d69a2d4ad91c6438912854f92f2caada6e999a693cac4bcb958a225944726cb5ada464bd3726e9b11ea6bd1,
  0x8ff4b69a91cae43110ea668b156a22234445a6b912696ab6b62b456c66462b45c94f5b2eaacad3015349ac66a649c9b9a64dcd397936334ad446472b688b52e4,
  0xe69b44bd1fe931fe37cad52286b54c52d2d29895e478d33ddfe37af4439357ba5aa94585157aad08622cf756ad43a96a2d64e7bc946697a8510a894f9230d39b,
  0xa1bd239386f9693523e3786fa68b67fccc54d2ba6a47270b5afc2ca9a5623c6f93a8b370d1d891213cbe49ce47fa027baa68994e4ae6f2d5e8cd172448ac96a4,
  0x785ec8d2d3345e932651d4eea91a2909a67b8535ee9894d4329b210932d44d7a5aa2c2f4b52357244a7c5c8a6b34d390852d352527d7aaf11f3fcad335725356,
  0x6693ad44684da946f428f64789099a46cccee1315665e3d91e37a154d267250de68a9a49e4a77a989d23d4db3af42057211a44ae4bd23f5359c26c891f8b68f2,
  0x11aa52424856754e
    ]) (by decide +kernel))
    (br 136
     (chk 9 3 2 2 5 17 (p512 [
  0xf25b3107b9e69e5363ebd256a1a3e47ca73de629f3d854a8c8f8f2f715e3c9462f55a7bcc43ca2628da254a95128b091d9eb61a75f3fc4b4d3af95f4d48e5721,
  0x9896af79a9a3971469332f2b44aa41e57a6696746d2b4d4be4b51b1395ccc430a6a899a2669023caf41de6a68a361dd26a919a51a36309133357a54cad4a3fd1,
  0x4652b62a8c0dd2b62abd129f24a9a9a22bd2d34c8daf67f95e3b8bd344ff34f2e2b0f73ba4d4a59d1f27e463342e54689a36a548e563443460291ad4898406b6,
  0x19a7fa6f1b15e66cb468ce662bd24a27a1546d313d91f46c47eb257d4fb3c8c9baa6928eb316892d46c51cc4d31a7230e262abe563dca79a9354044c5234b459,
  0xd2747a8c29cb13364ea1a3646da250d3d9582fa3c54dee959378da1449abc795289317d1f26f2b919133dc9aa464989b24ce6852a627abc959a22d51a79448d3,
  0x478a548d2b2133d5ab4c5c8cd7f9a62d4d347c6c17d23225278f8d346
     ]) (by decide +kernel))
     (br 152
      (chk 6 3 2 1 3 10 (p512 [
  0x4cd352a44e93346952cd2b269a6e7fa4654d3d34d2352e664f591909215d65abd15e494995492118aa92f447c6e6e2f65aa5
      ]) (by decide +kernel))
      (br 145
       (chk 9 5 3 3 5 18 (p512 [
  0xccbc38b0a96a7d2107953e8aaf9873de6ed325e4dcd33dd3e7fa8c9797aaf84cac1069b2797220ca12e4cd4f8ee0e2bd44890932f72f62d4997fa3ea32bd4aa9,
  0xad84cd4469011acf70f2d32be9213780bde6abd8ca7c6249ea7c812360eeffbdace34d3e1a355a6af45e9a6af2e603211a62d4c52f65a34543909458c9750c53,
  0x9a81be6e38e757a1469b841a8da2c54cc9e02147094e51b0f682e1c26652d8b01bea6e8dcd48daa2a09019a9a2bd9285ab4c828b980a3ea316a9997257480ad4,
  0x2bc8d95f271258d9ee57c16cebd066b4692224710aead4bd69b4426cd310abd5f5377bcd40be8d264a59fe42a6f35629125ca8c9aa9a4cabc4bd37388c5344b9,
  0x4a55c9dc8da6649d6a28cee1ccb582d9c275a62372f47c84bfe924266a1e48c926494d182a03492133521280a6a11a80a15357b905579258de8cee65d4911b1b,
  0x9d23e7310ea321296899cbd4693ad48492746d193fe92b113a8da4e4bd5f5189d4e74623
       ]) (by decide +kernel))
       (chk 8 5 2 2 4 17 (p512 [
  0xd3155e2b440af4215757ba430108f9fed15ac144ae4ea5a728cb169a04e3baf4b49215a57a5aa2c10aa949d72a32bc31546938f72bcc526d7a49c9b90c154a89,
  0x29520e2bd2e6024052f899671363149b248ea6f11a7709b42a3c9c8c5428f25ca7c08e6f1857aa97b846d37a590a27e0b2b44c46c04a951838a12aca5aa0a72b,
  0x8d8a1a64bd2d45d96aa45a825b2f47e6630a36d162a42132d14d4f74851b1322ecb5521ac6922d892151aa3236a4a6a90932af24a464af8bc9e02a517a688c58,
  0x5182f56d4d06ab5968a3939513dd275d4a48c3392157a4bcaf3fe42172a6c5cbd16a42cc55ea2e29ed12d4bd45c6c62a6a4dbdc5ea172129a26abd485ee18b37,
  0x15d68c251f27a97c0490cac8090147d3968a42484d12872f95bfc9596f42d16
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_10 : ClosedState 218 (0x400002001800000000000000000000000000, 0x2000000000000008000040055ffe02a282000000000000000000000) :=
  (br 75
   (br 89
    (chk 8 4 2 2 5 14 (p512 [
  0xace22323940c3b8d6931be17094e8b9334939ee8485d9b96d022e440ad4494e29d16a6695a8390b50e4b0994a7c42d7a3453a9498242cc1344608e254a2d0299,
  0x711196a26ad08143840b44a7276be24a532564d82d8d74b26ca70929e5e0c49bc8c7bc463eb10de5190b2856a5e8c12145b1c4448fa494e30502a2d90a1a25c9,
  0x4a1a4609bc933f8af57d1f85a74a487fa58579830b0b67f28a9b829132e6460cf2740c412a631bdc37916609e5138ca04258c61e63247d4b89939444c152e5b3,
  0x18c318638f8de8515380a8a216
    ]) (by decide +kernel))
    (br 77
     (chk 8 3 2 2 5 16 (p512 [
  0x34e4818c168a0225ebd182d1a9c9c2f48122e02202ff50c86f649483404ff25e2048f4a64e90b442bd7a609a68b163033b824af49b8d347a52d108f68a865b05,
  0xbd345fe40ac491b3f2a33c4091e398ad2c632344ff91af4cd3b8b512b5a90120cea3459abd1194bcd13357a8b96c24206a77f923679035888cd142c58229d7b0,
  0x93cbc5aa6e266c19693791a953a4842668f1cea64093a91af59a5155f010194eabd6999aa092b5a8405eebd2c63229cad2829d16a8f16a329234e8b54783c232,
  0x2a562578855ea3c6899a5495e5ea043dc99a9ca9065318491965b375e8cf4954a10a4cd213fcf74de5ebd34d1e0eef7409230ef972067b8a92d642450d67b8f6,
  0x3d8ea44af42f4cd3a96ab10e28d1ee3c9a64d48c8e72b4c65b3708fbdd215e97b4b45a994ad5293d28ccf958465eebd28d1a3452140c5acad62ff1251c503
     ]) (by decide +kernel))
     (br 69
      (chk 9 3 2 2 5 17 (p512 [
  0xe4485ebde3228745968b51075ac84bd8088d2f50b0cf95a0f4120e94a032d0f2408812e53f198484711914dee96af471050cad0185c845e8f75ca0253a360aaf,
  0x4d0360811e569dc0c408c2809a28d1fe4991a71172d38290526a8d24c8c99515b2d95af6121333de3290a269b8f796af43dd1311d2b8c8c1698b946a9622a719,
  0x3193e4e912b5508a18473ba5abd16a1d4ff609721fe39506321ac93838b99289310d0a132714ea7d5b0916920699c653729b2d5e88c8ba632068d52868c64713,
  0xa3c5694ac11fe405199991eb596c4442e0a4ad3721638cd4448fb190fa8d5a88d274711ec42c858c91a388ba7d1052f63268a0e831192e57a4ea253e20da627c,
  0xc814f8732e4a944c818bd20dee89a943dd032a57a609264cc5cbdd3ead8c845465032329ba42f72426893d406828c8ff818b9205ee9f5a8a1a56ff0ce56cdc69,
  0xa29452892a571f8582ead4e21dc5d46b3c3056a18c7123572224b95ea7e070506f47d7292906478ba276f74848f4dc909ee2ea949ba655a24298af4875485e9c,
  0x8bd20e5e9a2730e246a765a9f05491e5cd35077b9554d642d3172508a525685b3d4917244a7d7a0b97bc2c528a55ca02d390844ad4a50e227da6d10b54fa865,
  0x97bdc4d5032e4ff7b94b90ad442d4aa10d19ba5e4bdef2d103608f71ed7a3044f6d268b26831f41754a68c1d6a29473204cd5
      ]) (by decide +kernel))
      (br 132
       (chk 9 5 2 2 5 16 (p512 [
  0x107bdbd5e935e8cf28abd4144655a8d26ecd106b517a11b054d4a14996a414f6b90adaa860a4c7b8c937809015464a9d19a2d4b6499a620b2b405193da053f0b,
  0x6a60a65024b41f46d68846a4d113cae43188e3f8af3ba04538d6328fe9d05b95901445072051a594f76984b3fa3d7a7b1724ad2767869c9469a4266cd449d5e8,
  0x9aaa651cbc67824e334b97a0e235a6b168919334b516a490e23c9253a8534a5423e9cc3360a58ae4809052e4da6884d3fa753e304b513a3bb441c47f5a99a9f1,
  0x4cd398c1414cd2f53a5cd2c2287d1fd295a87f6683e9cd1aa31519599a9297a08ead334ea19a0aae4b12f60a93359a69f1055dd2949d9e6985c982ad274ee52c,
  0x118c6d5690350a4c4ae6e94a8d9e2c4835796c124fe1a283ad4e22f4cd0ba92c14b1498834654615a5d15a42b34b10e666a0a4696a3fe5aa39589bcd40fab541,
  0xce064d6cf4b5ad063fc256bd97a063fc9937ab42ea5acf246968bd3455a4ad2582a9d26234468f2b15184d1feb11a2a333cee6b095cbda23b87f0e25e8ff4b0d,
  0x2bc96ab49b95a8d15e2655a469cc40a5e494b9678b92b55e3454e93027902b168932a30facaa5a40c97cac5c98c87588ad3053224a9bcd4d317a4
       ]) (by decide +kernel))
       (br 136
        (chk 9 4 2 2 5 19 (p512 [
  0x9a469317a3f93ed395cdc56da28c893d4eaa5adfe42c9a8d3aacad5318229d335e8835a9a22b59a733fe6e17c7920d131a25ead449da254ac48092768b351f2d,
  0x5893a566b1e57a132b51a627a065f09679418b10cf95c64d3518d11a6790f78c99a5aab4f68f1068991916a8599b279a8cd688f748e4249d212a4359525d44c9,
  0xd1a2b343459e48d414f82e53e5b12d0213e81c2ce67f85ca7cbd344939ef19173233d834676813fca9cacb9103494d1a2a572312740e7649cff95c6546b50853,
  0x64a813fc49e7695a9e320b981a433b1ee46a52b642e3224abd698f740c999ef190cf81a57232164ecd3344935892351c9c379074ae47215c93350d6b4adfead0,
  0xe7a0f6d129aa758a267fc6440d219d8f72307f882bd31279c8854a06b946893a3eb9286ff20e92d16aab49274cd0b5747b49493cac23e8399a56858f62e4a334,
  0x6b1ed352144290185a0457ade408d14f68a7312b5cc8490bfc859331e
        ]) (by decide +kernel))
        (br 130
         (chk 9 4 3 2 5 17 (p512 [
  0xe9013454a50672b90ba68cdc5e9624a6069d92925404c128ccd4c83185e9bc647b1a22f4b132a947ba5a2e4bd318ff81a354e2e44cd145c98c378bd92a7d5e93,
  0xfa8d8190726e6687f52c9c5cb4e42a30d31f57258852b057a54521668bd8ef274693717a5899a739689d1422347d3447b564ff4f9a6b9172a329ab1a087b89f5,
  0x3da167f9251ac7b8faf506564a5b3c6f1744adfe4ae3e49d1e7b53c0c93a5a0ca47a34d305b40a460d62da0d2b52c9da24ad254642e4ee2d4fe3e8baa516a608,
  0x258bd3045d172b11723ea74d616249e4a5aae42749f5c97a7d16a5c8b54fa846093a469c47fa4e5897a57da68f3d858c949913e47d82b5053679a66087b8fa74,
  0x194a6e73083a59a68f96b44958ff6099e50c92a83275c89d33cbd3e87f4b5a249c531dc8913a399febd0e2358f696b450617a831f45ec2d2b69a7c5c892ae47d,
  0x92ae47d28aa99ecb58c120506ac8f65648cb4cc195c9c9791229d7321292a99132d0a5218ee276a734d062d85ad2c7b34c295a72b14a5cc1e424a45a96229cb
         ]) (by decide +kernel))
         (chk 8 4 2 2 5 15 (p512 [
  0x85a646a3281ae453a92699268112f539a64e9728f5e9ec5ce4e4b477225194f92752535578bd25a3ba329f0e65eabcf630519499076985aa4a49d2cd34ce6f0b,
  0x769f40caf498d1304468c6939514b55281a945c8c14b6964dd2d306769f5196c46a32608d11a3251a2345031b9d481a3436a644f9a2815a83fa7d9a20ca71fc4,
  0x4dd724e9fe4dd3ebd13e96b35260ce47aa5a66b24a819821fc7118d6a508689fca91c44e85ec9d4b9bcec5293a548e26b4f8712a48f13e5eced5e0a0bfc73a5a,
  0x3464a4c98218cd11321b5a82740c18d7a68a073b538cd2f40d95238a629d3fc2eae53e0d191ae44f88d478ca5cad4a8972cd518275524d50309d81a6b3b8cae4,
  0x1fc8f152af33d031251a2b95293260a8c5395e33e069313d7bb4c
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 89
    (br 136
     (chk 7 4 2 1 4 12 (p512 [
  0xe8d138a7d02334b92044d57a67a42f71362ea5b271ee0b65d40a7e6e2a7414ed3d4dc9bc4c939a29e95f2b26f4f8d89ba7a651014dc814486592af440b0532b5,
  0xf749d030c654a041033d8195e89af4464a7459033dd4a3dc8cc0c81946874f87ba943e94a3dcba9f9388924e3f8f749c4344e32a5232425a23
     ]) (by decide +kernel))
     (br 155
      (chk 8 4 3 2 4 14 (p512 [
  0x260284a8e322c433458ab487093049089acac4090e1280936f726a42656206031b1624093233cbaa3508668cad12122760256ad484c6446612809054ea865b27,
  0x64ba2f612484425a22ea427f46c334863135946d6ba0a432b0f219a4ea7c991a2a52ea8e0a274bd14e4dad48317a6889d8084384881424cf21260d3e967f1a25,
  0x6a20b0b4189320aa5265428b090ad66a4ac9b8286790650933358491926b014165aa321259c68936b52cf254c4aba4ab3a62a1858cd2845ac95239ac6c6893d2,
  0x3f8466132b4e52121e4ca29429690120a80cb53628483103019a96c8290516a56d25012bab5d4e32548434b45e903019ad2c5297a2a49b17a5c9324713a4d96d,
  0xa7a3e13623ad4832785aa7465
      ]) (by decide +kernel))
      (br 132
       (chk 8 4 3 2 4 18 (p512 [
  0x912b6693ab946e4616b6697a41c1495a8aa1c8d591434bd27829274194591a4e4ab11015ee164a5673889b19f0115b2ba09252860a405299692516a92c6e4699,
  0xb194d429f658ca874b11982d768b2310617a92c15725694224e9195b4965690c1482a853a40d274b65293071508a149ad6274b5a0ca12b6321ee934a65a1071,
  0x9d8c8cf2f65b350fe535120722aad5054e93641460a161a27f1c50bbd86693a5cc960a07f2bf1e9a886b58cd2d3e811415aa4a274870715a99a9f232bd5c841a,
  0x274b93a89d26c92c152d12720a668f34f2bd3a56dad7a438449271a4bd4153a4157249e334b4f9bc5c9552ab5b958d11a4bd46e4a27cbd406822f42f5ee518d2,
  0x49c9b0ee9690f292f44ad7d828b5
       ]) (by decide +kernel))
       (br 130
        (chk 9 4 2 2 5 21 (p512 [
  0xf25a90a72af49a2c5aaa67ba8a3de361c4893053a40448602205a254d4b46e4abd102909a2a50bd9ea4ab51a3299383c98294abc2f93f03a18bd17a811953699,
  0x6c751a23fa328d9214ea94ba47caf1ed1313a4d90a15c8689af5024b43fc6c46c815169f0325e8f99eafa6cde2366f05f4bc7fa586537a950e1fc2150b95bdc6,
  0x494e52d2032157a4c8ca0224e6f4082d4e2a4dce521035f1bea649c93cac97a9e93c8e369b07b3893626d7a2e49d2bc485ee57a064b2322e4793293a7b5289d1,
  0xa75ea2453a8cca850a18ca528590ba48a79089f57d0b06faf99f272869393e37d3e064f54529495a43273dc4959a2b86f1f53b2914568a04fe102609e52919b,
  0x490c047104d52ae4c12f5021430320650889284fe12ce2a717228656a9c944ae4e85a4b1b1624ad9e7d4e8cf0cf4e96a4099b2714b195192b1bc348de908b29d,
  0x6374d14940d0290ce54a8921614e9493c670555aa960653e361029f13e67b34669a240a94fe2d49dc64cd51a1c7ba321dc875d4c12171b5092129c714492552,
  0x448311b4aee24ae7a91c9c93a7695c653ea30bd3c86712d4e518a9a572742e360da3faf50233c2e8cf2f4de2f5027f0658ca025a9c53a465210d1408ba52d724,
  0x52c04fe1255e9c47d3050214f0190a741fcf6389a21eecd28668c9c8f9ee1e4c15cc0c68a0289c6d0648c83484b12053aa11621072746490a948119eb14e87d3,
  0x5d10caf1a25b0a7918de571811ea72819012e59a3e87f1dd4a17268974e2810715784110b294f63de97191dd3d818589c49192358a8260c64
        ]) (by decide +kernel))
        (chk 8 5 3 3 3 13 (p512 [
  0x32192323283ae4bd4291948caf27ce21726140c85334ba225321ef1948c91b342e92366a7c9326542464669a3250d1928d18ca1638a7c9326447cd666af50681,
  0x68a529725304cd09f519ef8b0a154c6e4649d7ab917244d7a7b88b224918ba52879929fc564c4d55255e9c438a642a6c146d255ea6d6a50a741a27b4f97a458a,
  0x2ea463d88926d325ead42a6067b8678dea924e7bc6457942625520de9ae26322143464a9fa09d56a6
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 84
     (chk 9 5 2 2 4 18 (p512 [
  0xf17a2b25e95e58ccd5d345a6136449944f91f975aa948dc8e5a0dabd17ab93341f56a28a8c2e4b517a499b646a7091bdcb15e99a52abc7b8bd4196a51a251b11,
  0x14bd080a9d7a438a365d4ab5448d316a69a734523267ae42075969b452b9185caf493869a4f3750e565c8b989ad6421a295c1c4656a4fa24479324490134516c,
  0x228a353a2d9e172a323c9b2bcb12f428c9b22b2eb52aa2db191a30717b3141a4a0ad72d326a2d51910a5aa7c464b59a8d395a8c8b371ee588bd2e4b169a4d4a3,
  0x931ee5099a45d1a69abc2aa469b5a614627cdb0733d6a28d8a26d4a990bd699131465e96257b4c23dee9389910d463fc514dad60e544ff4dc80c6c9aa8281856,
  0x845936bd40a2440946c51365c8a33164a4297a22c1f482224b91090285103345074651e2e8393345d51937255a8852e51aa518a13ed35e99e26d4a10a5d2f51a,
  0x205553456a335429f0a73fd6a5087d10a8d51936cf22618d1b4dca99ff074c5361eed32348d9fe5560eb52e53e679b40de7f8e2918cf53af56a508a346
     ]) (by decide +kernel))
     (br 87
      (br 139
       (chk 7 3 1 1 4 11 (p512 [
  0xb83b044999a27cbd5656aa2d348c8c54b53e4c92d2d49983a245aa26668c10f31934c51a323c96a9d17a5ac6d3e46d4d304a1528a2a3669ad53241d315368301,
  0x16a811a6628a1acad6465274b2969685698a9f2f6323156
       ]) (by decide +kernel))
       (chk 9 7 4 4 5 17 (p512 [
  0x3d112232b3dc80c4d6a52ccf304b950c1caea672f20a809052d48399f7d378bd4090788a6e42294892224459e52da433dee182812e53f1948460a4280a866a8b,
  0x228283dc24991c511408a5ad483a0d1f53282a894a96839a04c1186120e69cc662345256a4951504c14069e9790144d255ac6d7a17284a2698c2c85a022e47f3,
  0x69ab4a488148e1252481838a5336020ee835ca84938814d4d384cf42e60e69c4499cc6429f28a9689b8d8c141c50e84a9d7e1224ab588892c2483cad394cc4ce,
  0x56a4ca8c5a8a320ca7c643dc8d721ef6ba29192563dc8d3b091025c8f7172cf2956a69c4469a2298a4b1b9a84da363ead4b68e20e30714d015aae4d31324d982,
  0x32934c519364ca4a0935cb052384943145c7c664e4a5452a6a2d66821735948c94a6d422765b050a9a056a919a71119e6994118b4b34e0a88c6e5616b4514a4f,
  0x8d2452a032744d071b1626086192a0e1734546e0a2d505334a5809251830546460a944f4f78c9a68dc46a631449937231024ca46514812e5464dad45ca8440a8,
  0x8d068f212caa26405a6888938c662d6467a6cd38291140505101379029aa629b262d3a0852a43012b5134c65a4149b34c53ecf254c4989ef214d6465053124a9,
  0x44cd6029d126ac827b4cb583828c65124945ca7ad30b654d6a69c662212f27a7602132a5a4a5aa04931a690926a58292711993a95134c42054a49c1c24ca7939,
  0x4bd2531462905a490597d4d3622707224908438492b44d0782d15261ec7f5293d2d4d3405328124a5c9327b88124a4cd065696a422052113640c9499849054b4,
  0x27b1f18a9ec2505030613494d97f1bd1329d27192a288c9449d0548cf64ac4860f0521295a229ac643c9ee4d6224ad414860b4549ae446923256893d909
       ]) (by decide +kernel))
      )
      (br 77
       (br 69
        (chk 8 3 2 1 5 15 (p512 [
  0xc99a909cca694a8f20626b3795c6d6a20635984713047928c83c849898a9913e90982b55686297a56946c11825aa944189f3454a2d4c136ddc4ee0695c1d1b11,
  0xbd80a658217aaf94596a832b17a5a93f4383866ad44650741a6ebd1069f19e4fa9d13090a36297a08aa50815298a39b042054aa769840519428d14667281bfc3,
  0x606031b25b3724281a8d822f4c51ee90a368190aa52068909f13e5293d8240d1227236cf53c14539214143595b9317a348ff34f2640a7c46e0acf0b55099e2d4,
  0xc533c41e423fcc99cc619992151a064b636c114ab48b529582a10d32399a19b2183823a951233ca5485370f74854ad314b1b40d7a2d461604854e4a523e38c0c,
  0x8d34c5e92140e0eb524a
        ]) (by decide +kernel))
        (br 64
         (chk 7 4 2 1 4 12 (p512 [
  0xa0c1379064f1fd7a1827917a34c992f6ba7f2069d1325290646c445289d3d90a4fa6a34e070162a9c41b346893a2950723723669821ec1854a83b343eb04eeb1,
  0x13720da23453720e22a511f3d91e3f84ec1483628833baf4a114
         ]) (by decide +kernel))
         (br 136
          (chk 8 3 2 2 5 14 (p512 [
  0xf57a52bfc730d37fc6cda1c42f5feb10caa53b8ff46d3510a3c9014dd2b8d8c12d47939cf45a9238db353e2029aad4c50bd5a98b3d14a83b34a31195aac51e8d,
  0x4e7f9534ae6ead1fea5699370ff8187399cf4a30651ccf2b15a85eab4a32d4792c51f19146608ff58926528ff25a668e66f23eb12b44d5ee58a9d7a132305754,
  0x3528f7574a39a880a3cff838d114a48d3e5ecdc9d95a9e98aa7958b11947fbdd391417fa6e95cce3e2f43160e52a3d3792ad42c465529b15e830562bd143929,
  0x4d52109a49498cd4997b8f220ebd90ab4a30873458a36a9c1ed073057ab111f20e75545fe2629f3fe362f48528d1ea51ee4c9379187baf5124b5
          ]) (by decide +kernel))
          (br 140
           (chk 8 3 2 2 4 15 (p512 [
  0x4c0dfe2d4a5948d307bc054a83ad467ab51e9f13e40c1ee0693b4d6a4dd9d5e8a7608c111eb5af6721832b4bd070f268a662f537306ba93c8c9295a60a4e12b1,
  0x57a2d5423dc60a4a9d17a6516a8f80a942cf055e95a5a8519e846b0435a0a98b1497cb66e30450ab43fa9d4110995ad47b8879aad648cc168b4c6094e5e9238,
  0x21ef491160a29ad130439d267a414aebdd2797893bde5a5ed3b0e64ea6e0cd3b6099f052a22d48d7ba7b0924f2f24684ccd4e11ac156af43048f1826d1de063,
  0x1050ff4de
           ]) (by decide +kernel))
           (chk 9 6 4 3 5 17 (p512 [
  0x6d3b4dd7a4ec844f8b537a8a48d3b035389d4dc4eb449f30e99a5a3b8bd18b374b66af71069289d525375aa463fc9d688c110a66ad4a190c6c60a8c4fc0d4b01,
  0xd656692182d3818c15766a2367faf420d3f039193b1829f40c9bc8e42995a91b1dccf5183047b4cb1446ad49d1539387f1ccd6234b57baf42353e5e8bd5acd44,
  0xc0e9e48e5f1b15309e82ded2da88eaff10720f2f44a3cb497a20a5ed4c5ec85fe9a9274cc6899a4f60690c6c574c54f66a90bfc399fe7b918ff838ff47a7c388,
  0xc47c0d622471b4dc5896b294f92333d32a192c253118a4290520a2151a48492a64e7238d88534d1e1fc3f913511d48290669a15fe1835304f40d8283a469d03f,
  0x6ff1a65e8bd629a251cdcb294e9ba7646292bd0c14fad44f97a8d16a589533fd3ea116a9ea244f97ac5838b517aa8c1c2f59e49c15371626893a8da6f230cf48,
  0x329e52a4e67c6d375ec948296a4c91a34438a6eb5b388d264a3508304855693a66a84bd6783f91a5aaf4a320aa8a9d123dd03103a7d6ca7155b389f5d6066894,
  0x9c5d5fe94c0c949fe39a4e3fe0626e38ad4b18da7e561825aa524ec0c34606a30993794b278fa842f6a548d9a4e8a1264a7a4e4eded6a2744c94ac533d4e23d0,
  0xc148c892953e5e8399fe52b4460a461f48d5394a9f2f63e2f60ec517a5ed27688c115781a7693b4656838306a30349c5a6832b1ef0714e60a7d133d1ee19b1b4,
  0x49c96cdc969a681a3cc98eaff20669c6c69b2b2919e40c93a06539bce62f4b57fc7c304a54a5a211a
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 73
        (chk 9 4 2 2 6 18 (p512 [
  0x6314b911e6b12c2087130a9eb04f2132c162c14608f6a13988d314815188d0d6c50a15c98a3162269a9446b3c7b8f2bd0b91954a678f75e87b33cbd46c1516a7,
  0x628d335463059f1119e7f8b94a58211941572452046d106c1358428b92f54b052846086f2063da357a677b86d2044f9825ca141bc8f4945782a221bc8f359e5a,
  0xa8a68a52c14f962ad46a8c3f98262842a8a7f9cca524a9b879479febd315a65c91948c60cd4458b97b8f33d172cd468c12e45ed1e23d3f6f3fc17c71568c1529,
  0x1a2992e4a58088c93ab930460b14d112b62972116b990b4c4e92358972a182847c142b9028191613e31b448b40e021a2a120e45912c52c612224a58bb041337f,
  0x2f7116919accd568428ff5eb4ca11a269909344b9306321ccf7838b9508a593793cacd11725ec0cd392c15629f02da7c752148b569320b93464ab122ccf508f2,
  0xa305469050bacd509cc3887919e7fc16065edee8b5c83451a9d0f722e3250ae4bd1a6688f711b4f34cd1458b92764b0552899b0527484b929291a0e8c9595e97,
  0x8f71fc4c51e3e9132d11682b166e3dc7ba66426565b11a1ce066b1128b7f811e3dc14a16688d484234711e613034e96c3187d37901334f70c118319848fa42d,
  0x66c152106891703485725e88b045c660693ae43caf60aa52648c9421c459494bd29450c860a9d0d12f4851fd1aad20a628d13153d4941c63247a0e4ec168a8
        ]) (by decide +kernel))
        (br 71
         (chk 9 4 2 2 5 18 (p512 [
  0x749b98c9b9067f0ba8d5ac04ad5284392b4f9163a8cf22c7ba7e0e44ad4d307d5aa322d4d34f8b9458d14855aa50a5225a225ad1224a72d503628a566a3622a3,
  0x714fc9c389421747522e03355a9fe1a296a3282ac4334b940a5a8c9fe9f838b9988752349f2e51211ad14942532b4652568a06b512768a06b916a34d73213141,
  0xa59ecfe0f78190aa50f71748552ad41754aa1020719a6af56a50c240fa6633ca541abf11112184855299e5353b07c9da0e0705013184b926f1152b4d16a70202,
  0x466620cc26b270e4c53469637a3617a36c14a14e9cc833d83e8815c98a2568dad4ad31622a5265a613c63445273dc21c0c88a06d317b3122429f0349c939023b,
  0x45ecc5a626b371ec5be773d1a23890ab18c8b91ee8393581a5a8ca6e4de6618d4ab51774ddee90b4d1614ab50bd98b4d1b111ee18cce297014e8bd428819cd9e,
  0xbd33afa6eb519e8395a5ca84d3848f73fccf2f4344a12f4b9a5903334f630a946794a629428917a90c1e0a8b1357ba3681831a03033dc8da572d3d8b50815aa9,
  0x167616cf70da5ec149a8e67f8f752ad4f63fc5ea94ad4c5a7190f75c873107a5c2c68ad2633149aa0e715a907294cd14ab9509316990710233e1662881388cf5,
  0xff2952114abd18a38a7a3b8b7ae6af8c7593fe57030e2628c57f9072e4de733d86898aa5405a70509e13d3a206b5314bd18b09207052d867a12829ef038594b4,
  0x1ef4b5ac1c0e262c1c85a6aa698a83c956a7b34c7b96d4d449cd6859ff070817ba947bc6c9a8813fe0e40d4a7b34d6a20e41d3d3d9a6b550c046899e7b8a5818,
  0x2f4
         ]) (by decide +kernel))
         (br 81
          (br 136
           (chk 8 5 3 3 4 17 (p512 [
  0xb9a92741cff69c847f99a62a461941eca55aac469a65a2101464e6449fec50e6388073609843ad140c71418d1205033ead47f9371ff2b46ce6ad0c50eb353e8d,
  0x443d8b9958ad8dc9d6a215270b568a04ff69a7c33d193456a698b51a6ad22433d6b675d45696b3d106b93353e344891fe40b044dd6a26ae4ad52cd44493b9395,
  0x116a5172679629398ab502e6069cad52d2b4c59d9a61728d97cad33d1629512236c14cb445c9fe2e58a0fad140c1f60648da296c6499a5a8dd
           ]) (by decide +kernel))
           (br 64
            (chk 7 3 1 1 4 13 (p512 [
  0x8a524e9f4305a244a360a24ed1107232e6029f13549d0522e91b4cc15aa646889cae4fa2e4ca2e51222493b448689868a0cee49e421726693242ad47923602a5,
  0x2072341d21304ac8ff4947f9183fa2e7fad4b98391760c242e5590f6219f56a2324655941ad49d13a891276
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 19 (p512 [
  0x2a0622430a06c58494a1a35d4e46140e0ac14ca2c4f889424a122d820d29d09a2f9054e9014150e9920ab962858c159a27ca15688b132458b1305213cc154a77,
  0x215a8c16987fa6ab5348ff4d4cf41d1a9f848ff1727fb044f94a294cf8db446084fc64ba5c98a304609754b0320e405a65cc860a20d01107072949a98a8911b6,
  0xad14f4d7010e2adc5d1a45d0120d1220d73099aa7c2e54a45d031fd351038c98a9a9d56a508b5698ff46d031fe528a53153ab529d1a232469699aad419f3526b,
  0x4852260b2b1239396f2e55340d4980cee3207b35b04d311a4c9235a8ada46b5399fe832245a93ab927a1c442ab656688d1928ad698a08d2b534e324ac5ad0613,
  0x2a0c8980868c8cff1a32d0ff4ad8b1784b042d5232e9fe3fe0ead4682e505528a2c25019183ea0323819834cc5a8c12e54a7fc062f4b10a48ccf274c5469a623,
  0x50f6d320269dac40d211732b82a94a793d41cd12425c8f70534e032393862c8ca531241e068bc04315374051b919ff0914a7f846e4652b442cf1b45cb6a2a0e5,
  0x8288b5960a0e16d372031740dfe20c9d2030303fb0541346132b91ad58a18b010a5266364eb4460a632110a274fb2b246ad6992540424a5c9a2b5959014a6970,
  0x2582ac41f53a449722e420ca29d8c8892348fa76461728934c8d82a948d91f6994a46c9b90e4ad0148d1ac11f4cd2c4a582a641f6026895a484d1828d11011a2,
  0x49c9d90503e8e4e6b52751b231372751b44d6b35083939a656c8349c8da6e8d91ad646c5ca374d16b
            ]) (by decide +kernel))
           )
          )
          (br 83
           (br 69
            (chk 8 5 3 2 5 18 (p512 [
  0xfaf45d1066929a4fa051309137999ee20c3c90e90ccc9dbdcb48f78c8fe81a956a47d3110260972a569862972a52f4628f65ecf513468c5203411cd3940e3711,
  0xf51a25690a052f2144ad1f81a5a90a95a7052d20a2736994213345d6a818ca022326b4157a16b35679031734d57c60af4cf3d899a362f66acf4689f1355aa0a3,
  0x9e294bd3da3460b4c5c92b5ea424e44952b4f97ac58d99e17403ead54d275fe52d2e569dc645e9fc41860a565ad3d1f4f97ac5818d11eccf07b07e5623907032,
  0x11f3fc3dc4b528bd4490c4647f4b4c552a8429642c654ab525b312768db3c19c852d54a46d
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 17 (p512 [
  0x288169cad3e0f2bd3448711b1ed7a1ee3283448810f79e8d143b14b12b5321fc9ccf50327c7ba066986d27d0a17a65124fe8329a52a46123a690e7f819ed1b11,
  0x9299462a054a14a91ad57b012064c9625e895af4c5848d110abd2469980a34fe7b083819a60ff031cd1b172389a249e363d8811ee328327a98b4c8198a21a364,
  0x27c689b48e46e46a11273053a948f2909a24ed255e881214895292330468a262f3fd326f2469384e93eb513258a86562372349e4b0916a829a2314a14c882a74,
  0x90a1953258a844869657e56485034acde0f2bd0663c90a9f2c56a10a4ca7cb150c9ce6252918c668a7ca509d5ea243056a3458a48c44a957a7902d6296a4e8d1,
  0xa234c55ea7521123818d140c7baf6370125613a90cae062028d4d52518cc58dc24ce31417e5692c0c5ec0491a3e525392f58a53686314629bdee11e37050815a,
  0xa19eb55d54d304d318291aa3190bd67c9467d6c629215e8bd4c93792c6e128324e8282156a3c9069f7f919948bd13244b044c942854085caf4d10c181d34628d,
  0xd33150e5e9ef4f0fe2958aff8d88d3146099f272f2a69fe89a6e1ccd31a69f1fccf9391b1cd1396b4461632466764963e93852d3d278dc0c2f4b92d5a244c860,
  0xa2123959cd3f0500ba7f60b458a1cc90c8d3e98c044e90a608bd214872056a1fd1a69850523278cf030f749d234c53a7f1ee4b34e762948926e7f13e11aa59e8,
  0x50cac1ce568c8d19b9724de37230993191f2c499358a5304da2348746c7f14a315324bd0e6b1cd
            ]) (by decide +kernel))
           )
           (br 136
            (chk 8 3 2 1 4 13 (p512 [
  0xac7d3c90f3d485a68b216504d34645acd50616ac52e4bd4590726268c8c62a2d9a405070b946e07231731910160a0e3457741e328b23e8da469893795b4e7a8d,
  0xed620c12e4d381cee7a34e571917a5c98a7b8bd4845ea563fa6b1b07d2e4ad8593d62ccc67a0e7107d3dc0c9aa0627703545394ce7b195a82054a98bdca6a624,
  0x2b969ec3d9311f5622144c6167fbdd5a2c50b17a369ecee15b37206562b6421f4bd237314951f056a64813166f2b9eb4c39a065e8f60bd9b95a345025cc2c5cc,
  0x791f52326a83bdc7f9fc306825ea5a34677271a29ec6c2f4c58095a40d72689273dc629a31b9191b3fd
            ]) (by decide +kernel))
            (br 69
             (chk 8 4 2 2 5 17 (p512 [
  0xe54335679050ff4d33c6899e7d1c4bd14d8599eb93d87f973052851252d1929695bde0f0917292a0e566be4666e4c895b0499699423dc21d2f8ca0ec146912ad,
  0x565163f3d2bec0a825e973258184660695a42c12f45e91f41a4aa569c1481897cace2485054192b4154206b1bd6a8d2848dc1446a05724d57a20ca10d0ae56a2,
  0x8298b4c295593fe56294ff5e8a1485724dcbd18267a9b5117ac50bda7a6f251824494b2b8d89ddb54914aca902b91495a99a20572a111f60841a934f52b143fe,
  0x2f67a2d5034d4b97b85ea062f70ac199c6483a669e8b98c89b9fe8dad443ae62e4ccf79a93722642a12361cd9e66ad2838b52d3338c890ad5432d121314a12f5,
  0x4ed2f12581c1cd14d481a373d19e83c8453cc5b4cccc9ad25a4cf1f4ba62cdc8199e8da67410b921e76a0a6a182b5
             ]) (by decide +kernel))
             (br 61
              (chk 8 5 3 2 7 14 (p512 [
  0x2ad4b118aa19592b305a2908710d321a84699f43f9a638a4e42cd166982b18483fcfea131519344ada36d3808609b4790848bd195a8f25b0c1628b5389cd7281,
  0x90ff4c9ee43817b2358a14fa26410e7134932b5568ad5c92b3fc30a7a8718299062c0d275ac149ea3283c046299ab9509cc2771949466a856a2847d5883fd236,
  0x465ee83a3e830c2248da4e9c484a02629a27d5a8751432b41d5a232d3304cd58bfc5a8a53fe32838b514b0543882a0d124650542442e9f1b3fc18c9e87224b6b,
  0xa54c4225823e92358903304b138a42093c14de1a66f1a735b79058daf438871628fab580880ad441d6a6f4642b7553456b351ee93c8e129d20a42490a368bc04,
  0x283050c63c9a2b527a688a7c8d355e92358c9482cac5e9a295912
              ]) (by decide +kernel))
              (chk 9 5 3 2 6 17 (p512 [
  0xf2426f8d8249030917e5652c9aa0d7a588b11ee8d5693712768a7a4157a404d1505334de4b1b18a53d2f1a305399992066e4ecae46068b06329290a8352a62d3,
  0x9a68a956a3152705f1c89ec15c86b09e5b1d453d27919cc5ac0d7a17a81b153509e4297aa592860a86631b202508b4a0ca126aa6c6441c7e161e4c528521266f,
  0x9d20449e4b0511ab6a824860af79d89aa469db3ca524652af49194ab10e64d5232956a28563030a52c53a39bdca590981ad6ff3f96c8b8968e46f1a2a8a43231,
  0x123a79ff4b297073325ec942f69620f4b5048494b450f29d5aa470111f85ab65bd2992c16064948390b56d0728c24a5c0493c8448ccf4f56b357b883a66c116a,
  0xc268f291c0442e330524a8097a62a0a1a20dc153585c9c8cbdce64145ec042d4bd80ced0b17a62c0c60bdc2d4ba7ba467317aff3f9ac839234d59e4853541e16,
  0xac6612f71014153a484bd2c4e621298a0266a745e9621b81927263214d5ee7f0aa628c5202ac8de204c2c1082829129918a9aa421c57252bdc9e0ff8ca0f2345,
  0x2d51922498a3244a752903646582988243075a6970112140d6a5897a62c148d080a0ec11b56a58a864e732329089
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_11 : ClosedState 218 (0x4000002001800000000000000000000000000, 0x2000000000000008000440055ffe02a280000000000000000000000) :=
  (br 85
   (br 87
    (chk 9 4 2 2 5 16 (p512 [
  0x51133de6a4ac2c49d8a699ee7b8895347d0b1ef2f2937725abbc8e0a119b0af46292a256a619a6d858f711958a94e52708e4aaf53d2d48c97a4ac14d344642a5,
  0xb47ba3e172b12972f3b9094b6569aaf47ba3e96a7e0a1ec585ee69a7299a7e022f552888d328f1b4e5198bc8c858a99381ee32f728d27324b59a85be4e69c5cb,
  0x2566abd0371e57a66a7e1253ca0a13350c95064e6987125666bd0da34d52c588cc44d9a66284da54c52c2a2cac34cd57a20c4beb67bcac56543a7a5f354f8f74,
  0x57b3d4a84a89541602bd25e2d4cd4a9532b19a829a66485ec7d09446b7214da5c90a9e9792a152509dd1b53d924c8951365849b4864e49d4b979495369e24513,
  0x4c950a2c89891699524bd1f338f60f6338e27da046d1e59a27c615a821aa4b110154b34752d51e334bd62c669b43692788cac650bd859a61c4d3ad8b1a6c2440,
  0x1e4d3324cd23c668fb34e42b93141d6424866b011722f4b9274cd4fc245c8cd50936334aa89b3541923050e26288f0bc4d4092220
    ]) (by decide +kernel))
    (br 75
     (br 79
      (chk 7 3 2 2 5 13 (p512 [
  0xca2c8e2d4e30b043888eea90d124f051a31f4a8a19e52d56a162b622d30bd4f5724455a5bd2b42c4ad72f734e9a16ab92b6464252d17af7598815ac59c464f19,
  0x97a3f3349d0141493a0ab30ad5aae45c97a254939eeb932abd88961809011374159a5ec24aacb45
      ]) (by decide +kernel))
      (br 143
       (chk 7 4 3 2 5 13 (p512 [
  0xa34d370ee54d0eb122e23332b285848536bd988bd95fa9a66bd161a9c84a9af6d18886f51c5a8d1b49b49982882ac4a9a6ca91ee2c54182dac584adbdc2d6727,
  0x82cd42223da54ad178ad2952f27952bd2e49ca92344790d15857a569dc3bd4c82aaa41501c3d3531908254775b60abd96b4c5285465ea9a6cd35e95322d6
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 17 (p512 [
  0x4c2c11d727d95309b05445a254c669a4bc4a9a24bd43a9c24689351525e8bd378be77afc466242c85c4426c9984af654a0285a321e4b54155fa690998cbd6727,
  0xdf116891915f103b128d1f115489d1b466b4448549b0afa29d9757d3750ea7090ee2f4f616ad12f42d5a29b02a36aa4a896a968f32b47c44849114256f4a95f5,
  0x4cd477bc451354a3c34cde4450b34cb9336be2a23690421682a3e5626cd3216795aea70911997abf010b534cf747c457a1b49689f2f0d3351a197c6497c4c5a8,
  0x280af4d1a6b4c689c6325941ee775ee6669c046987bda46734cca4255b192329ba22809a69cb4536484b50298da5d3dc4cd6997db57b1933485a5658cfba39a6,
  0xce22b44596a1472ea729bd86024455abd0fb4157a90ae4958ee56490c455a4be0ad30f75a9c616121809ee266a5cbc88cded226b4ba6af426e68c25014457a22,
  0xc97d9a885af4cda493526a90a1669d351634529a9c26672f192116331ee2e9a4459ed7a1a53388a0251c5e9932f8283dad4c902ec25014b65e4bcfb406674334,
  0x4982a56569634ad098c952b97b86d265630bd3443457a64da523959431272b45c25a6414ad15b0b26ea6c64a9079525555ebdc6891684a32d39693526b1929a5,
  0x64828d13c9059aa524d6162d468a163caf41c5a2b38c84ae0b4317256c2c52992a090915a809c50ba6c648caa642414ad254a94042cc908cabadb60a84952bd1,
  0x88c8c999670b30ea5b16b79119bcac858b92f5ef1308b7ba569b92399c
       ]) (by decide +kernel))
      )
     )
     (br 145
      (chk 8 3 2 2 5 15 (p512 [
  0xbd4b1f5488709982a22c54642b5334bd3784a728dcd4a923f1711142479205a2344ee568c1c251b47d17444f78718af74f92d1a2a79854b51934d3f0944656a3,
  0x852d5a68dcd49b8f7314b569cae122035911faca02f72b21ed2f84a36d34e41a6d12ce9295cb60a4b5333de229f0764cd4f081416f680acf2f2792dc391f8b84,
  0x97a83355e94f12217d2a28b2f2c57b09446568b82c63f114652f54b4c68a2e15d17b2a831b14f8d9323dd199a8778b86996610ad32b31b5e9334918a9baaa948,
  0xbd84cbd5f44ca923e26f0142480a82b09ed7a315533504a97a7984cac3d84ac165e414ad274ee446ce0f2952749121253d1f464eeb3d24af909
      ]) (by decide +kernel))
      (br 152
       (chk 8 3 2 2 4 12 (p512 [
  0x989f8dcd57a19c9bcbc9f59c24368568debd488bd5491f4252d21da64588b2944588769a5ad1999172671f12d20d0993a7c1864e849a27b29546534cd505ef11,
  0x4f215e8f74844ec2e6a9b1164a57222647b24b126ed16698a1a668b14b14f85f2929087ba994f51ec28dd94499168d8853252d6992d325374d26e4f842cbd216,
  0x17a64921548c938b353511b49d9a9790b5a541192a0c9e2e34ca32951f3de6b4f0e63352f2
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 16 (p512 [
  0xd85ed3d354f50a4dd4728e2f6835380c7c4d4812e60a9f8d8a8c7c5f405092d6808b93365e415010719aaf42eae53ef7938a08b92a6421c50b173214fbde22b3,
  0xb67729d7a464a95c9350a7134912957a66c15091f8cd19a1dccd80a6ca92e5138f91907b1dd7b350d62e4b6814f83f21c5b10a66a2c5252b45c24586f22d9ee4,
  0xa69ef2d11762a8c5a8b516acd8d972184544931b5e4f75e8d35bc85336430513734ca39987bc84f685c445182a60616444f6037b460b53a6c9e3ea52124d44da,
  0xd728f24e7bd3c69890d3469d6d1f530592e4b5368871525ebdd5f26e7ba2d1e1ef3349e9f0b08fa384ac85eea79461eebd25453939ee222d2a94dc9bc6cf711b,
  0x44589cc2d3714e8b47c6c5493346d7af7266adcd422d1f172a68b9ef2714d4f49d8c8a9316c52e4d20b98ccbcf6a38085a9b53d1a6464ba22c5d649ee5552156,
  0xe2e485a32a8922bd7b92b237373dc89a932f1395449b47d3e5a4bc612444f52da8b449516a5c92b4d93893c2d4310a51dfc51aeea68d33dec693cbe424855346,
  0x22aaaf66a49c8b28296a32bd9092f95bdca3a3e84841af4c929f4147d458d8b9334c54254652d0528e64c6c88a8e5a26aa5aceaeaf4cd7bc049c88591e67a7a8,
  0xa3a3f8323f1b9082d642bd4a46892264c144864e85c466a4b5218bb4ca792d978779392f9586729f1b13f278484fc9e221cc85445278fa8c2a2889a6a5a32c52,
  0x79162ace5c9595a849352e5094853e5ed546054749e3e4792d4ad41a788ca8b4f51ca7a2e131b0b584a2231511968aeb45533249ec457a1372f27d1f4444464e,
  0xbd20a371925e98a
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 89
    (br 141
     (br 76
      (chk 6 4 2 2 4 11 (p512 [
  0x93466f1f0f75ea7c3899291abc22cde4f95e9b0ee5e86494c77939522f45e99f3748d3627da30119e1929b42d012d4655e864af52a2f53b0916a255356497aad,
  0x42c8b1061bd7a688c
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 20 (p512 [
  0xa519c3d1ca2a5252e629eb269e4a5479187f232c919f0b16a40ccd28e0a9f12a42e8e4890b33af4b3a4256656b19bc244850321735648b548cc0d3e521857aad,
  0x88324b53fd2c830952c4fe855e8c3853cd53f05147829015a87f20685d589d27d4ebd14782ac49aa624ae7ac9939452b34b1275153e830a5cf60a85905949bc4,
  0x27ccf93cf44f94a40e6e91a6d6a33cb92728cc154254d2145c2d9376789b8f95c8364820a5eacf1954697473dc49e7a3bc5d5f0113a66949c3866cad35648cd5,
  0x4d47ba9e3f99e9f919474d55e9b2de1071f17267c64acd449c8f29b11f41afea5a4f5324f67829272a45f4798589f2764e54b4434553828bda0c644296550632,
  0xcce1b53720c57907419392d2f616952922c4a58f842a859e4f895d248b23e6728e526f2959ecde24f7d62c6d0de9e9a18f99d750da4fa1458a8e6e10a81acf4f,
  0x10395cd045397b512444dd23b0a7a8ca866a2f4606964f94a5ec9ca0893dbcf7351272dabe561fd6328e7b8a6e04a59aaa3612de67c652b90a74584ca47d2b4d,
  0x9a814fa146796215d46578a15a97a284a3528a5a0c6d0632d6b2bee453e3249f1925ca94bd53c9c3893d245412e4cd29467a82a8a7a1238593af4818189ca527,
  0x9122d7b350fea78cd5094e1fc4514da7c6454e7a66d44a5c2e9222c910ba18c711fd0232a84da3447723eb919448af5060a31fd06a4dbc7b8fea10aa7d1c4369,
  0x2574b48ca54885ca0d3ebd090d84d153d423dd3e4855ecd122528a53b9a247d374f87195890d2ca3aa248a9295b34335426da6867972551b481942b53267a192,
  0x27d0b27a53d0b67993032a285ce4484923d9723244751891102328fa7b0fea31e89da6f4d14f59d378c9733d819193252d42e72a51021c88e1fd4e
      ]) (by decide +kernel))
     )
     (br 132
      (chk 9 5 3 3 5 18 (p512 [
  0x727424d03589916496aa11476795ea79034d89f9a89abde872356ca42f4ad678c63ca5e10325cfabd0fa42c9b5ea550215f3540c2d5032455acf949352f53a99,
  0x340a84a7053a04fac90da3d946408869f5a93540c28d9a82a7c5cac52a40c9aa4c3ea0681122679615a9a26692e9f2466455182ac53a58d4b192888cf32ad49,
  0x48432a5d272d588978fe584914fc143468634632b110a3daf42bccf4d5ee81a6e469d0fa16f3fc0d425797212350bdc9aa4664972af3d881a6d352e5461f43d9,
  0xd265a8811c4df052a290881344bd5a8838ccd4829725ea5d3e1b4368344fe67d3e6e838ad8ca8451c778289bc16328306d82840a7d658ca5c509064b84de4f2b,
  0x4c949cae368c915d7aad16a2047b1023aa27a112116a7fa5abc4de4e49e066d13593a2681a0e0a2145a906379053d9054292e7f16a829223d90a9b5e88519a20,
  0x216245b3c287057bcbc9f5c8cf134c90aa4189f5c893d3d2332b3427d025ca5547371368ca6e96857a05920ce3da0f032bd0642c2559242d195ea04b95ad142c,
  0x492a5bccf25c1b61691aa6a16684992ab79fca3a157a17a68a6af79787d07b9b4835087f58b349506d1be9e1222baf65e67032a84936685a8b150bde8e48a150,
  0x551e53e2149724e3395e3d98d7a27b2708531af52a52c6f0f642a0c18dee3395e4fa5e3207d82a84335358292788a7d6a17b1929f3517a8cdf45ed8646b913d6,
  0x12b13e9720c41a8ca3a7a8392751e5625c8b97d2c8594613eb5244952f696af08b2154253ccf588
      ]) (by decide +kernel))
      (br 140
       (chk 9 5 3 3 5 16 (p512 [
  0xf4a527d5f27958b9504c8a832ba99632849494b039a8712aa3c94ab926e24e964db3e4224555344b90b98296aa50a52457a295729f80a74324970b57bca4caad,
  0x6d1168382d2c9ea42968814d91195905a5c9d7b3715113e67c0dee5741f6ba9ebdc19f03a2aa3115aca44f832af4f233e52204915293b2baf72be5c8a72d57a2,
  0x67ac49f9389f51c7b8fe45b3cb5b24063aea9a7d82a220f72ea7ccf9eae52d25a93992655a83c9fc6f15188994b927c26c9f5a86d515634bbdc9da5a27c7ba06,
  0xa7d6a444908fb052f52b17a2a9530315240cf72ea8d4a1264fd74851bc4993e830de4f8b69711129d3eb52568195251a964eb90d1b194da789ed2cc98187d518,
  0x69626c679a251a9435a5e3cad4ae97b0128ea8c464f5314b215ee909032149127d063789f5252b20e42e032140d2e4150320a889528b07bc8e963de229aa7290,
  0x12e8b8f72f5173456b110c940
       ]) (by decide +kernel))
       (br 150
        (chk 6 4 2 2 4 9 (p512 [
  0xb53dc22ca36892b4e521669114a92f42d5322267c9ca5cad7b0545c44ca52262457a66d0656296424ac792953649c3360a50c84b53445ed06029d
        ]) (by decide +kernel))
        (br 147
         (chk 9 5 3 3 5 17 (p512 [
  0x99126deea886726ec7115a96d0d1669949127481ce54104eca66896d2bc2c843464285a7b1f13b90ad6859229b137012b5425a53158c51c14b1ad2a6a059337,
  0xa290d2c85a9667996a223e59676c5a9785b18cf19a67994a5d3d3d17a67a9b2b19a48a6d3a4e521584485635353e67ae4299369d11f42c9d68a7a4dc0428cbab,
  0x38af47b8f32b26c528a55e973014ead464d425ea9a19c91136973e87f28e022d3614f68ac91a24a8ca5c8b9a694f47c3fa04b92969f2234d33dee2065ec2c1fd,
  0x8ff0119f412cb512a2a0abea74b111a083f92f4b256a32c6344f30114711a9836cd44a94e25485a046f4d53e1f54b0513e388cf33683115c82f41c29a0e52ae4,
  0x929e822945f1e4a190d7e5627c39264bd17a589fd2e57ca50f651b3c972f41555e94a6f25ec651d4d369d0cf9092b0a751c85130f72cc2c4f99e5e9c57256451,
  0xd0e26f12ea712e1c50b0fa7a9f5e8791bc3e8f75d50d2a2be37a148352ae42a75f26a5e972430a8a73855369f03858cd4f5073569ea0f5f61e760715e9bc5085,
  0x1142585a56af5449d93b276af19ebe4bd8c25d9a678b150a8caf90625ca120d62378318aa791ec9728d3e25c0f2915792e7
         ]) (by decide +kernel))
         (br 156
          (chk 7 3 1 1 3 14 (p512 [
  0x42e54a9aa841735f4e89ab341f4aea6a42a859e9d2f485ae49aabe83d8c5248352d4283d3dee19aaec2ca3d0d634ee4248464b1f035bc95d2c91d8c81d3e6f05,
  0x41ccd21683a6e0f6858aa9aa04519729d81ad
          ]) (by decide +kernel))
          (br 87
           (chk 6 3 2 2 5 9 0x217295849aa0f411496694b514051127a838b98894b2753b20e97955294aa94a9da5b349a9361c53e4ca5e0a4159321 (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0x6911223513f952a5a03358189bc7c9ea6f011031129a1ef372e622a920a4dcad819ee1dd014f4a14ecd64219f052d4949022752982a022757b13b018fc0d36a3,
  0x5ea14631c60a1756ab99081fc717bd2d510589c5721c59b212069b10a40d3652d031c53e34533014ea5c4ac4d2b6a24049ea6f052b45699e5a8cd80aa43b8ca5,
  0x43032169a8fe9b97f19b29a88bd137458894b514b9808b51a26488142cdf372e49baa25c8b980a8b1f0e25ea7e060f2589330516a5157a54c3cc0696515ee810,
  0x622809fc9ba52294995aaa5064f433516334e29eae49ba3e4f5619aa872907f85a7a26ea594d4453e169190b8f87f1f5629d27a27e529093a9b0a55c93b012b5,
  0xe12367cad1f53d3d5a8792d53d4dc153a2c30529e550552c49982a22d11a2649dc8289927d6a6682454f3bc153a710a7b3c354dd3d328ee2a2b0b25232d467ca,
  0x49014153e819b866c2c1e59a2948554882a7ca938ad5723252321647d3719b3513e9bae8d11a2a5a894326e7b059484d8e2bd2e4388ee9e95f5c86d0e2bd334d,
  0x429a99480a656a1dcd11729ba143bc05428322e4ca225297a9186f2c6a8d7cafad426cdea782f9e46f5dd23bfa7b050953f90b37895294872656a2f4b56a5056,
  0x923892319d371c6a25044ea6e68c8432d450a4153580a848f8715ca522424fc2d4913a4fa3f3513a949feb21fd4941d1fa7923484a724685c450111185953072,
  0x10b90a8a5694e8b26e9aa5452a6e2250452d1452a7452ae602445450e2b94044150742c9e9d07b444349ad2b3fa16814f89ac444a8e2a2af532b513585a8295a,
  0x59c85ae45cd252b10b26d0b2124221cb95297a26b4b4e87b
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
    (br 75
     (br 79
      (chk 9 4 2 2 5 17 (p512 [
  0x90949f50167ad44ae0a5a872cd16a4a9fe120ba7d17c175063e92795b3c45a163fa02cd2145ca0a668fea516a404fe38a56222549d20c8b4644e99ab12e5a281,
  0x3a17572b541e121a295ac499a06b533a6899a40d0795a6a8fae6232905ad44f64991615e45ad4858c8752c4772e4e224c953f85c9053e8ba4ead45c95ecd808b,
  0x9c96ab9828419fc8b1ec3d8d12e47149a46b10e24a9730515a1f59a5ea66129d1a25ca564d672a888347ccf34e062e4858fecd0fe9d1d49a99a951a2978b1345,
  0x256a1c8e221f43c8da0e4fa54af45a8691460aa520ab1162ad2164ee0e4ed2b9b90128cf793c4632b90d2548b52a54a344b54c97212abd2c4589c44ab4cc2955,
  0x280bee4e07923c1501202848ee8320e818ee49d03318722d4b1849ec58ab6160fb05388bd5493542c2bd2a54d041e4b599bec93c142d66e829c4939075a9f72b,
  0x508b42cfa56af63222d6552d052543f8ad54b365628c9520c5ea2da20be29ab49940445a631169cdc999058f84322e6e23e9083c974a395c143460f0108283e1,
  0x1334be9abd2d50705f20d1f12747d5a419d57a48d9a2f4cd4a93340d275ac444c99b0117aa08bd458888febd3355a08c359f67f9e93
      ]) (by decide +kernel))
      (br 129
       (chk 8 4 2 1 4 15 (p512 [
  0xb8c923cbdb0d7d36b52ee3d89d3253790891a9ca54a87b9167b42d6a4f442c9b45ad4689361229b9baf42c57a22e7a485a2b927a4d9626997a4f5729d8295b1f,
  0xe6589732314667b2622ad1273d8a1a570b62c85a92bea0c859ec3584edb541525063dd7c54c73b3a865ad0b41c9d9e23d054a456b44b912949d9e47c25461ec7,
  0x84d7e0e1fd333dc9ca0e42ec61627b254853f97b2a4df5f4daf4958de1ed9e0e6c9265292e4fa11ebd32527a182867b4dc61afaf42c485478e65c885bdd9f190,
  0x1f49d938a519f272c51e9bae4256a1c6523679334152313a5cb4ebe5383f11e45d7c6f9b89d2163da3d3123220d4a4c992549094eb3c4992b3da9e4e28288972,
  0x939094ea7acf1194ae16918c648ebe
       ]) (by decide +kernel))
       (br 84
        (chk 8 4 3 2 5 15 (p512 [
  0x5698e8eaf83a3c22df63dd33ad858ad4bd52cdc9b8fa5ea042057a67926b9908ad3eca395b6117ab692d939a73716a3ed1999a0434eb329127678cd5eae65711,
  0xbea9a3f352c42c56a6692334e3ed199858a2668d4e5a12669cd4668b56890254e6a2f4cf5ccec2d5a23366a40a6e4e49cb52f4cd15a8993b33e4e4b5ee324950,
  0x1ef4d40c854126690a77358c890a467ba5b4d5060e1ef4d5043dcd235a173509a5297490a5e998faf4d12ca9a8c9265895944225a9b858d14d682b516a2d27da,
  0xc910693926535a6c2849cc990a3d3649d332ee2950ba688f27592
        ]) (by decide +kernel))
        (br 69
         (chk 8 4 2 2 5 16 (p512 [
  0x9729bc846799ad199885cccf70b53245c91e16264e2324cf4dc855e23c2951e4daf4c90734ccb95e9931f698b51730b2db530b649a333728f0706f47b4e5711,
  0xe64254e5a52ccf5149319e66a64b909b47a8a5165a3249b9990ba5af434a56122e417a2699a634c471478cda2c8602af10b5e8b5679722d71f5390b33ca70d24,
  0x5e99f8f0c667a4e120bebd2e42fcccd344e3ea709e1e51e1372f1ecde1366f0756990b99a3c95a7592948bd4cab42e57aa889b08f4b50c7d030d8cc638a3c67a,
  0x3312a909ee828bd09d5ca9b215454a8493250992d313a69ac64cc9a93aa9d0e0201c83c048099a5e90ef75aa6c38936698f74ccb533c7b9a653677058ca2614b,
  0x1434dc0d14ad6b052664271106ac8b58484acad43172aca02a52d65ca84c620a4aa02b5334e2f709a96d6a2f573
         ]) (by decide +kernel))
         (br 149
          (chk 9 4 3 2 5 17 (p512 [
  0x7aa693b4c7b0e572172cf084ac4a5af932a329a679029b08e23d72d30cd185624652d67ccda241c5bd09205361cca353d7c28e6ecf2bc9b9022d44551ccd2b11,
  0x215e9231a24a95f2d58a6d6a19ab141493a6a8594748c82abd352b5a651c813daf42c5a651a55730913642cb11ec4d8f656d851e1150b07f3991ead20b199b8b,
  0x9b19250cafcb4c9ac99a94ab47d96523e5a82823d5aa764ac42c4e64d93a4099aaf1375157a57caf58c8d2a0d2d149c4d52f3dd27c7a9caf085589024aa8c1a5,
  0xabc1ee39ab72f48da693868cdc919aab42c4ca2bec20fa32ab48f9b8b1408f734d43a28565a282ac53a9b34e2b7213251e4ea8a515260e67b4bcb14da9d7a56c,
  0xe869523233eb25754d57d1341e4e2d434d7239a6e4daf54d33642d10af4aabe6882bda63c94695346c217a5887f26d9e954e9219bcb44e89b48d9a344a291e31,
  0x733c7b5cc9c8c8fa41c7d56d26126b956da61ee699f537212722c4b5324acda4cf20e6796341938cf15e2c4a50f5723693ad316aa319e69a6e422a6b799f2148,
  0x565371724ea6f4b2d215ecf3e90
          ]) (by decide +kernel))
          (br 154
           (chk 8 5 3 3 5 15 (p512 [
  0xa3094865eb910b26e1290cdd7b190f793a668c9434dd5a49d5150469c85335c84d2e4cf2648faf4698bd93d05a20db270bd5abdc5ea863fc2442d7a52abd2b11,
  0x4450c939bab4579dc198633d8ad85ae57a16b534dd3159434c5a95e27d4c9d348ad85853d4cf63b8815caf52b090a54e95a194d11214065f5328e99a436129a1,
  0xe429572648b915e484f7678c9a690591d849183ba75370f73da5ea58f8af2d4734ce169b4f57a56d23099a6cd349d7b1f68c044e95a4dd532a69b13654d3753b,
  0x26b4419e6e479812bf395240fc852abd08123d7aaf2726889d344a5b42bd90a
           ]) (by decide +kernel))
           (br 64
            (chk 7 7 4 4 4 14 (p512 [
  0xc29c53ac50b1dd7a4ea4c2e420e76d13ee4e8ca8c58858e7239abc84d144049a9d0fb57a1258a3c3d94a855e822a6612b3429dee1ee4625ea4bdd338caf5a29b,
  0x3ec32a0f0b1f61dc6523c3bb3e162667d98c338a6478caf431b447116a5c8630c67b8fe4aac49d5e9091ef2f47d3b6885e99e28abd7b98d4e2e501579e
            ]) (by decide +kernel))
            (br 74
             (chk 8 3 2 2 5 16 (p512 [
  0x32d43da9c1cc9d5e9929b58864a6d0f090319cc854d8f61fd2728c31aa633d7b93a6da21fc85c9c7b9ec4cd279ba6c4dd367da9c6494aa32162c53652abe4311,
  0xed0b246d35c8cd1f46497b213456a23c752955f01031a687b18d6a4bd230c939a474d0c6a2abcb9274b529c514e63453a9b5ea5218c175235ea4242d5e2f4fed,
  0xc59116f51e4f411625cd24938a347a6e94b44a1a3e938773450620ec6ae4b1275a634d4e0bd2e94a83578b55192717a588b2388f29d4dc844d92310a3dc7d4e3,
  0x2
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 17 (p512 [
  0x7888b12f5190b12a65192e8e37c242432f4cd4a51a1301276348b11a47993c441e562678319d4798886798e4608a63379cc5285652399a4eb12472984a7536d1,
  0xa98f6d34e922bd1d43391e13c479724eced4e2e546a507f53a66020daa513348d37ad8b923e76bd1a69183d93d539d8b699d0c968f7190d328d1e2c57b54d732,
  0x8fa0ebd336422e45b4dc4194669cee4e34d071dc2dcde5a0d3670772590e37926162bd1feb66b0a333cee59c8f2794334c1cc8f69af4cfad9ee1209e5a91e698,
  0x2029d84858a3d05a489d4dc85184348c24d0b51d4af478c2399f421420aa532a753734c6482ac42290a328b188ab6429b1a6bd8d33b866ca537a8841ad46999e,
  0x4855143995a33cee9bc85261ec9ecb45a5633388c64668cd1cd37939a634c838b5859014ea6f27829370e65a88f85ccc66a0b27888b52b4b124e69cdc97a0f45,
  0x39ee2750169907524fe8f29b4520a415412c6421bd232474b42e12b93d92142c919933334c9d8c63b93b534fb90a932705c93aaf1fe8eafc1c85a4291cdd0642,
  0xc2699f439847b4d23a6ab6134908f4186324d5a1dcfa11e428ca48622ad415016987b1f4ad539fc218fb4795a09c424de85cbd011fcd62b47d40437da5233989,
  0x3193a18d5d5cabe0e4247d907ada9ad39e83ea878f4b41951e5c9ec5ca4c939610f2b923d376983b9ccb949c455b211a634c83a16a1c85725444bda685ac4a72,
  0xcdec2568af33e1220eaf33d0199c2c415728093911c8098c3ea0277b0842da6b94060e34c39c255b271f615e5c93b011f493859371dc5cd3531698528fab9274,
  0xb9172b117223c6397a869bc253925e58a3e82cb5010a5
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 79
      (br 64
       (chk 9 4 2 2 5 21 (p512 [
  0xa4ec838cf9ca3252c9c296971b13a52d2366973092324164f11958cf2741b8cf41d72b5099858fe265365556acd2323f8f6a59086299b4b49d1f24e7dc462eaf,
  0x3d1e55d81aa233c68a6b3d9983cd34f793ad63214662a6ab57dc443de0a5aa32466362543d936a109baca7683679294ccb914ba7a5f0946e46222a1b14a34054,
  0x7921641cc52a68253bdc23a2e504a77b90b4ae668b2828ba4683868d153550d297b9ec4ad523fa8c4ad413d85d5189594a839eca366abb275a822d06c52c4791,
  0xb450307d8b67b5a93608681a32b541506cf25266c1d62296429c5031fc4db34589729502975938b452b40d6a66a7647090715198a4585ca06cd3c866ae4de42c,
  0x4cd54c0428d7733c718295950c6893a8d9733525628d2f4f497a576193a323f820c8768a4271074474047f202439ab3c9941c3dd036792ba89a2b0a0f295a88d,
  0xa3dc91ab63dd5b5a9b44acf420cb562a766a06d67ad50534532154c5242b56687d27a314fa8b2449b0b9628d15a9ec850fa5ca8c3f87f82b354a232832849aad,
  0x9a688fea50cf5091e40d8a388a53e9ed075a88f20e5294229507419f5728b1399e9352949d14a478c8953f8479a24643fc8c872eaf6b538a8c9086d1f56a4e98,
  0x8e2d477344e2b12363e883a46553159a24e551c452e3652a47033d87924526b9162284612523c94a688a9a859ab51236693ab13d9267f10611f1909eb09c47f1,
  0x20c911a2668431cd0b2745b6288e2465341c2db3cd1388733341cd9ad11ee8c9a246d0391b14471ee8d9a27141ad41a2b53d879245361ec
       ]) (by decide +kernel))
       (br 145
        (chk 9 5 3 3 5 16 (p512 [
  0xf53282a12293054254e67c0c14b3368d9e9e20b8f1a626d4aa0932534b1848c5544a898a9b28e0b039b94b4ecbd15184a33372a66a334952f6a55045ea662f1b,
  0xde28d6a7dcac62b4482a5e7b8b520cfb9bcd6120b0d3e96a895180c0c81ac29bc25451ee80ce4849f7338c8d33ed529d05eb160a8c90513d5955182972bd2a42,
  0x2b45d1958cd39c882cad3b16a9d8f24ec5f294b70334d4610333ce69b3ee673712a5a8b518a6b4c94a7d94b2733525248962a88712c4d64a4b93dc0d2d829050,
  0x6823da128316a569e546b90689cd369da8a2d5059593b2a2a28b5284da18a50c152626d067319a3c85346506b981862909111adc0cda03e88c265673698f7415,
  0xa6692b34d0740d6b0919aa18cf7ba7a81c14e72908cbde0a7d93b1ac8295e713ed063d85ea0d051272b0fb20d7a5696b190832be974325297cd6123dc3da5440,
  0xc4b54f4bd7a8c9f65256a95c246685b3ec628e29b18a179a2a334d6a34d4e1f4cd315521ef1134d5a28b0916a7da333547d1757848ccd1f53d6745d2b0ad1f58,
  0x81a5ab50f6d33e
        ]) (by decide +kernel))
        (br 154
         (chk 8 4 2 2 6 17 (p512 [
  0x499a22d724cd1f4dd0e46676b53ed9e465052a69baf4a7aa281ad45ac846996b2714653516a8ae54b111327d9a61a27d9457a34c34eaaa0af602424bd3ee2331,
  0x6c669425ec851e28d3a40cbd275722755e41481ac29baf41856a7da0b3d19ea8ae4829f61a2b53ed3dada745a98aa180a944890a2d4bd69a327d885464a6a7a8,
  0x5cc05420a12ead4952bc144e2a0a74848a5c9d3747e0a7da32bd2868fca44f5095aa6506cf0cf5097a4a98a1b4bd2da286071915193a6e49d375e92a6293753c,
  0x404834ea9c4ea365c8d33ecb980af4a7ca4689724a97a1c490a54852e83ab44bd26413d46122063d9468f2e6022d47509496caf06d1c56a8b254ba4d9270526e,
  0x1cedf1b2744864e49e36b90cd5c8a10fe36af18a5c8c5
         ]) (by decide +kernel))
         (br 152
          (chk 6 3 2 2 4 8 0x45c9910790a5ebd3349b9f6698fb1f690cb57a11b5eb4cbead6fbb28d134e530926610a4cb446d45c3daf5a711 (by decide +kernel))
          (br 136
           (chk 8 3 2 2 5 16 (p512 [
  0xe95d9ead422e32a916a829ee3c8f72e95aa33ed4ab91075aa0a69a6e11999a12b5414d3689334dcd353e5629e83a0ac53343ead43ed0518a9eb95290756e2f29,
  0x6a8b12b4866e8bbed4a8f0fa0ba3aad505419f64993d03199bec2d6668ba4e7dc6495a430583893a54753444acbd33e4e81c148385ec14a393c64fb3d882c64a,
  0x49c6f399032786892abad14b6b52ea910afad46f81a2cf633df60e2b52b5a620cb513c828a9ae84dcde0690bdca29219389b21d219bb4c4185b69a8c4dda6419,
  0x42c8b5a9f6cf22e7da3e939ec4857a49eb243b4c8289b909f73712145d2b57ca2d043a96245d7b195a8a9c9e0a4ac389328b1213444aaf47129d6a82a0d9e1e4,
  0x2beb53ec
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 17 (p512 [
  0xb9a72984858b34a319a2552183ab64ac714659e49e0628d4ab91726697a22cbd678e7370952c4cd7ba13290b9294de66a6e69884ae4bd4de425360667a760a93,
  0x7ba3c7317ab9346fb070b52451e5395e2453a5c89b314a70d23ca74b980a94f66f0a1819a245c359f68334d7a6687d927418fb83d34cf0419a74d5e99ab120e9,
  0x5aa6c5c90a4788f2a447964b94588b4dc054a144489724adf42d6b30903993ab52bcb92883d2bcb918a5ca9eb3054a45e9215848f1ccb94a60a2be0218a991e4,
  0xa8602a5084a3cb95e942948af17a68df60a11e5c9f6bd4a42bd7a688b92f6b3054190540c82b347ba06bd4d89d2e4698a72d60622cc266a3c1f4cd4793a85061,
  0x27d2f572095ab72169ad441ae4c514e914e8214a99093a3faf45ea4efb18a155724ec14af0c21f5721371b216b9ac97a5653a54ad48293a792b26285b11e8b5c,
  0x12e921344b1518b117b771650a0fa689845b0bd69a446994258a1490836a85ee19ab58d8b581a2c1a67d5aa8c458596887b3154258a0d1e28c5acf449d199096,
  0xf60f011292dabd8498a80b4c2f5062a6a48dab5334172b141af69a2c4fb949334a60e042d1e39d95415a9f669af6036b27ab39290fd7721e9e8fa4e3443d98aa,
  0xb4959a25c95e484d1a192117257a84a5a0ca3938af0715c93b273160e42d4324e4eac27b07bd0d3b90ae419b2185abcc5a6c148289791b22e0ab53eca12659e2,
  0x2b61695b3c5e98afb10b5a9f7370f64c84194638a3c9d93c
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 77
       (br 64
        (chk 8 5 3 2 5 15 (p512 [
  0x69ee6f5e90a2f440e46c93ecfe2547917a65206835887350881b354614141e0a6f3ec849ef2320d5e7b2322654e09d3d91e22d0705236fb5e883335621ed42a5,
  0x66938bd84bed5e20ca925420d7a35588fb284af62c1c44503a08a317b375165e2f45ea56cf58c8c54a4629c478cafb20d7a4293a20d8a0bd5790e83285626d02,
  0x651c454a4e6b14e42ac7052c418932833dc17a549c4993ed5e20ca958b342bcb1828b12bdf6950b18297a42a747da022769587ca1405092
        ]) (by decide +kernel))
        (br 82
         (chk 8 4 2 2 5 15 (p512 [
  0xc916a782c6c95a062d4c93ed1e46c8fc0c9523681ad4c582ca45e86d5898a2a4d103352fa9d3d23648c9829217daf49ca06b52069c923999033dd5293cd6029d,
  0xa3c150b5acbe3210336b4c41da67d9fcf61f50334468c15628f0f642c691ed7a3ed0b1ed1e11ed140c7d8fba985acdc83858bb9fccd214f6bd0ee23da24aac43,
  0x8b4c947011275ec150324e192bd54e0e192c524e7bc2e2206685b447b8854dcfb349534de5ebd829052d5018185de0abd24cfb2b45aa029999288c2c829350c9,
  0x254cd15a5e8fb4ac84939a72b24e54cd4458
         ]) (by decide +kernel))
         (chk 9 5 3 2 7 18 (p512 [
  0x8a73034b41dc6d5e9419bc040f6c9819a2679332bd031ec855ec253a0c9232bd16a6f819a267d3c24abd35165a4a065268e40e6f091469e8da4c8bd37c063723,
  0x466a315472669cb44a913240d4e18b033f8992f5a66d1069ab3ce621266b45394cc99aa44deb7039487b0e61eebf03192345032d5622f46597c268a2f494935a,
  0x68b14cf192af19a819924aac44a896c849aa555a25efb20d2d538956689358af61234c64c0c3d8af668959aa06589a6bd17ad188cc4588a242488d4539959032,
  0x60e67c0410642808d118d7a46d6217a9d83c248390334613291275a905949f7114a9eca689949c4c9b52f0f67da9d7a5155e3241ae424aaf66a24297a548591e,
  0x2b520c1984e9115e9fd2f69906b11065ea36cf68856b24d111b5693abd1a656869ab60651c1c41b3c23c368d9ee57cd39cabcee0fb5897b551e46499f1b17a2f,
  0xe6698a2c6fb32eb3a56479bc830b11a7b13ed1e46c489ccc091ead848a780d344c95a3246f488d33fa07070e216a713152b838af41cb580865604c584a757a22,
  0x36af8088090a5891ebd17a68a76120e67bc84912c4d15690b3ecd112a3f97a459ee3de6a1628c9f664a6b6722ce7370a922d927da3c336567b9a32988b3c838d,
  0xbd3685ea06c912a81ac46a9d10923e66a2a727ba0a515114cd7f47e072911b23658a6e10b1b539ee7123d7a20da246cb12bc939948528d2a23c9095353c6cf72,
  0x4b184d4c90a13455e8b52a45695257d4d450cd5e95e0d55299458c505a34af4b181a3c405032c52b1a693a328498a80d4d455e9522b2484a38df53828b52c612,
  0x19a62c44b11620aa022c4a0c4497c24578575a9b457cfb88880b4c7f289111bcda2b
         ]) (by decide +kernel))
        )
       )
       (br 87
        (br 69
         (chk 8 5 2 2 5 14 (p512 [
  0xf11063528bd41ce24c9531f683c847da33333de22a929a97853ad446d9aa11d59e83866b24cf414b541d3246d4d0f66341c47314999f65ca37315e8fb41d2b09,
  0x929914b3ee36a2a9414b19336c2d0a6283cbe421727b295319ac0451c9aa3262ccea67b97b44d0b41cfb13b82bdc7d993339092d464a9bee56286fb32439cb62,
  0xbd17a8f8383da847d1423e8c215463a9a3c52eee7ba3f1b5284997acf5cc84679721c496c1ca55e8b941c6d296429514a988b90de40926bd11f3da62c9262679,
  0xcf2953954429ccfa59f71b14a3150b4ae372d05090681678
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 20 (p512 [
  0x54c850df6969ec1bcc995c9c5cad695b4e231719a0e6833dcb2926cd908f72566a2164666a91a0cfb45cd30ad699337d99e2554b211f6938b9294b169cae22a9,
  0xd324c992f60f051055e94269962a52769593b829f71190a548da4e20e69a74b94c46692b1b49d7a2364eb34792845ea0c9328c8da46955284ab4cc924647942b,
  0x24c967dc8c5e9622f4c51b52651893194a13ed9e2bb094b6462f49328d4b0514d7d88f28e4f11958bd2e45e9332717a58cc4216d33ed7a2d59b011263894628c,
  0xa674f27a48e0a8cc6c8293a99c7e6a830c642491cd4be529091f73526a8598d263ec52a0f05424a984582a17490cfa094a8591f35418b14a4ad49cc517a17ad3,
  0x83c91e40a26910a54252d4894f05a49310d240a9469a164ee0a84a76424142c4e321216504b141e42634990944d3314a184ee1ed419ec9c3354d93a869da7291,
  0x1b36022930724649e0e4ac631eccf4e69248e6a41e42b9172628b9316569d82a4c2e8de408c54e89d5392718a3ea948ca8307829270f4cd1ccd310b938c29188,
  0x4438a12809014466252a3c5760e918e67d4c88394b051e4489844cac4fed30e6669f61ccfb5c9020c767a29074c4959212c5a63cae4979624aedb451f69d8483,
  0x22809230fe6f1e60a5a905445f69903cc9d72425532b5358d837a22b926291c6cee0643d53d2f122242489ec6382a02246230710782a94730f280a23314791b2,
  0x90771023b96d9215a5b318e2275f68f14a3c8c60fa52ea206d2384a22c5649f62466f1e511404e29103b4247153a02226a7d7c3196d1e0f28f2b5227f0fe23e,
  0x771c60ac542d
         ]) (by decide +kernel))
        )
        (br 81
         (chk 9 5 2 2 5 19 (p512 [
  0x51495a92257c839388f3fc0ca905d3356a4652784a0b0710a49d9a1547f4e882c6493688cd8b9ed621ed721ec8f1f420da23e8b533622b122216a6382ae54a81,
  0xb2f348850ce5b12a833d92140c40d29388ff094e90141480a5e5d20a6927466a0a8492b072829792b231354a9064e9ed9233c40d175092acd275322b233c250,
  0x9ac7e664dc9bd45090b669a67072e43466e5c9a6a51ec54a0e678f60b12b51ecf1ecb91ccee4f1112a329114148623c37213292532f444ba1a30544490d8c48e,
  0x9693714aa6aa2b52c4b923ed320e14a8f1cd6a5c95166aa64229e485924f4419f664ac54a40e628f15a22d2b5aa462d6329ab3c698b12b56352d4c91a6e4de42,
  0xc644c88bb254a334992956a53572a90b156a6a1925ccd414ad15a8a79ed8a2768b54d142534564a0a9b92995d46064d49b8f24d4b1315925ac0cd384864a3cf7,
  0xa06b133d5b212063ba46838c916b46d6541612d15884e83d8d28dad643c14c945ad4ad6789e98a5d13d68aa248c0c40d725a8b968c841a2b98299262c04ad52,
  0x542462956492d41c83c2463415324149b937939a6978cd24e0ad158868b35721fd27334809a219ad15883dd1f83b4d270d2d15c87d4ac154a30b314b50341c5,
  0x2452a68c8c3fa0a45b3e132b1239589d4c899424405923353225684a02cf45c0c28b448091ea55a880c15724c4cf56cd46893514b1b49d6a3ed731712d68a0e1,
  0x41429cfe8fa029920aa56288288317cae67c6c6794a688a582cee4f031920f669a54d15a99e5297258867b4495264294cf4ace64e58464cbd2929e2647ba0ec5,
  0x4dc8987a26c14ad4049491e5c856cbc7f84a02d33144156252a0259c772d905295018d852c1677270d341ca582a64284cf32562808b529f09
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 17 (p512 [
  0xbe1754a7da46b55891149c93a0721111a2849cdf534e91ebd1095ea0640e468114258adeafa1249e232b649fc82a128b8a57b8529fd4f4c48e516be7da2cf6a7,
  0x8d8c58199c4cbdcaa1055e99e7338a7480a2223c9d1a281c05116291113b232948f246405234e91f055e868a2f2d27493bec24e2f4054a68a12bd4c8fb5683de,
  0x73032c9d233dcc54a99c1b4bd19deea51721f48daf58a46d1740c55314819eebd8ca14a7a3e4adee8b8a6a62bd45e4e32482a953148e0640c8ba072709549d17,
  0x12a45c84d12caa9a5e7daf42c5a62c5136499e29487226c9629133ed7b1112a288da4bd7b019883caf46115a0df0346cfba691b3145696246d9f2748d2a5090e,
  0x5a6c04819a6314b510a3092cd311256b2a12106712a51f8190520b37424fb8db3d1619c5ebdc5ec0c1ce06cf0de20ab92f50a2c522a510a4cd9e8b498c92c4cf,
  0xd17a6d29ea3aee3c9f63446d588bd0ca409925c9a60211f03172852fe8197b3b3ee22a523e938ce9d9f6cf4185f1e4909774b55152def2f20a8b919979032e48,
  0x3cbc24f058197a40c73424773eca1569ec978969929540c5ac1511588de28ad13253225e58b4458a545a9725898c47887132439ada3115291f1fc378febd2829,
  0x1424e89d42ae493ab43991e849413ec835c9a433533509929
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_12 : ClosedState 218 (0x2001800000000000000000000000000, 0x2000000000000008004440055ffe02a280000000000000000000000) :=
  (br 150
   (br 89
    (br 85
     (chk 7 4 2 1 5 13 (p512 [
  0x6cbc8f8c8c06170553c54c46368b123466020a9415930126cbd4663e17f4254180cbe96ab8bd44485a0a42e269e8a6af6332f07182a331f938bd3445a9c53e97,
  0x4e82324d15065f0114f11119485095048c9523f8085494a4dad49912726c9e66c163e1e4752249105aa6e46888bacd4fbdc52e0210e9795217c063e334bd29a6,
  0x26c9924e9519a4ea84a684156a54d
     ]) (by decide +kernel))
     (chk 9 4 2 2 4 17 (p512 [
  0xb93b51cdd9e2d53d13a3259b094155e13a974de5e25c7ba9f05424a18e285a0b2145c85d260e19a57142918de4b8cdcc8f6d12928dcf63e5749ba273545e3329,
  0xa3614b142d4d2173924d260a4bc2f4b53359ea7a5ef70b59aa32a316f85905555632712716a4b99d7a2f53282a7613370a55260a1532d60a415119aa93271117,
  0x9719e68a164ae4e5949f45e721ee85ad4c95e91722680ad59b1b8889112abd3351b2968fa42889219591f49d132432b8db448daa2939a33d13985a6a669354d8,
  0xc04b10ea2547f5ea0a4cc252e0a25a92e534795c46984962bd8ca745ea8ea69193264219a98919a6af42d54a48cd53a2a6335eeb1851937653dd0b93ad45e8de,
  0x4aec844c99a5ea0c790fa44d0b48e962f49914aa28aa688bc7d938a5575531f672b5286021fc7104fb0a9a4cc9ca124f058489b2823053142c5a9a29b5e8714c,
  0x88b52d88fb0e9b1fcde49ca0ad7494869627c3bc7d06bd2bc04a794f405064849caf4a51468991395a6a3dd1354a7b115ac6489889c9d4b24e89ce65627a4aaf,
  0x4e5b527c3a6e57050cf5a866c1692909054852a3247b916b51d4952da49d5142d6b494857a3444fa72938a72a49b485925153288ad4334a92656a8290b90a548,
  0x4ac8b97b311253d2a6ab9472b689ab53d95ad41bd990e3271eda24aa7a083a9a969ec9d2f899473164cb45114e48fa8e116b5285a3352
     ]) (by decide +kernel))
    )
    (br 139
     (br 136
      (chk 9 4 2 2 4 16 (p512 [
  0x4d8b350ab6291a56aa52aaf2623d8c52d5134c6b24c4c92d59a32253b14c92f491a6313322536b28994d54cc8a268d52cac68898d157a5aac5565443dd163327,
  0x84909cc3ed4eb6d74b1ce42fa0ecd2df134596f4e41e57a6099a7315c4498a66aad3e20ecd484a9ab7135492b58d13051a34838d92944d56294b547b1429f754,
  0x5f7b5b6b7311f72b54847a355d17a62aa45e98a1cca9449532354b2b13151c666626e31662ff4ac38a6e53ade9f69aac4867a589632aeba9c95356e26668a34,
  0x2a490b4c9ba6669a35195e8bd6689cb15352a49e94ad32c23066e38cac629470718252a5658e67195aa7c2729f3fd8a9a8a7ab34d18aa5959393448b98862d84,
  0x86496aa5192898da3c22d4f1ed4a2c4955a9335e84ab248daf4e61268b34eba314ff53cd14c45bcfed39c8a7c8c8954a9c46582ad815d06a323d5212bb7c6e72,
  0x13ccd11695965334b55295a44aa46493d4c63695061b78ff8dabe2db6f0a5326df1b6299a7f28ecb97556468a56b53fd3c5a91912ab5958a545
      ]) (by decide +kernel))
      (chk 8 5 3 3 5 16 (p512 [
  0x38cd98a645591e157495a942b14a8790f691a7a83ad43156a8ca74b698a1bc831b866a54b5464f2ab4a53e25249c4d2b17b073354d2564660e66a9a98ccd16af,
  0x1e94a554614d5ec6466cc498a32a348d3f270c14d54d8c9616294554d5a2329895a8d316664c456b1462cd49ead64e69822556234c5919a6bd4a4449822ae268,
  0x62cc5a61199aa5253d2f05f4687f609cd6b4b20e3153599b35469f2569884c58b4ad4f20d7a4c9926f4bce61fcd126a5f4febd18291a7a95ad54e4a4b112f559,
  0xcd296b57fa5e2523fd6b4b3fa652a2d460b24a3a0eae8c2669569945a8c60a26689169888948c8c992459cd6a24d7aa7062af5292d8a1498b5af48924655cac,
  0x53491ade48d6f52ed694b4c48e969485099b4b589715052919a2ad6ac9
      ]) (by decide +kernel))
     )
     (br 85
      (br 149
       (chk 9 4 3 2 4 18 (p512 [
  0x8e3e9bb460a34c57d1d23534ff889532117a2e2bd988b52c623190b54ba9656c51a975f0bd2a64f11479fe46c8f49e0a26a892475717b2718a5a97b114155f13,
  0x6ab18894d56c565a6a2d263f0b17a13291b3491912a36288b1bc9f68aa47f875504a3c2c68a6eb626e4650d0b668d342c68c8d6a3249b34c85a944da16a11952,
  0x3d19a19b5f5a962d111a234d34b94abd1a61c4d34ba7e6e2874d4c44f4d14a95a8d266ac94fa6a62c513e82b4d171114a98a9a15e1fb143155e38ab69bb344a9,
  0x314ad5a8ac99a9519a2f9ff3d0be38ab482b157a2bf651312947b47b359368868ad4bd0c57fe4c9ed454e4c462abc6899aa30a7a698a98c9c99adeff4f8c9315,
  0xb126b5971e53e334a1588ff9cc8c6685d2b57a688d31c53e54d47988a59ee7918a5689717ccdb5af4a7b448287517d7a52d6a66a7e470906b5bcad668991bd8a,
  0xc92f49c92468a92314d13dd342f9532f589a4a94448971eda29e8458ea972f66992eaed6ccd0d146a96931f32e3d
       ]) (by decide +kernel))
       (br 144
        (chk 8 4 2 2 5 17 (p512 [
  0x44ffaaaf5051555e9ee829a6af80825da2b533412aae9dd7a6495d7fa8b018fa234d202529629b88f15a9b11f0b155a6a7b015ecc442e9a534b2a9a9ac257b19,
  0x73345494f4bb75226ad227115e8b53353d2b438a1656c7c4aa7a2a6ea56a22894fd6ca19438286497b0946c5ed8e028895189c8c526122f5fe26c69a367b9fe6,
  0x2689f63dd3669c14ad101097a9ad5924451347d0166882a1288a167d83b34ea6b56896d33447c45521a2a4ab3054d480a3e7d901699525d1c4345131e612829,
  0x2a4992
        ]) (by decide +kernel))
        (br 84
         (chk 7 3 1 1 4 11 (p512 [
  0x629234ea64f22d6a890de369121f6cd5649f5aa2627d6214a9193eb5ae83592a692348ca5c628f780a275b26e80d366a25ccd2c4adc4ca512e5299a89cd57b11,
  0x4347af4d12ca2ea720eb1f9a8b568845af4d1a6a94baa724e627312622f5313b8974f897af5418da27232e2a08095065e5062
         ]) (by decide +kernel))
         (br 79
          (chk 8 4 3 2 5 13 (p512 [
  0x2d27809f6bd4484aa348294d939058faf4cd4b826603095147d98a84a02b5056b4612aaa0abd3351b91cd4888ad5557a629353151213da9af662202752d52f19,
  0x2f593fe0a8595929a4b9be120bed312f6119a17612404fb82893c063656d264649c244fb44a624b93125eb35388af4526b28497a88909316026693947c4e54d5,
  0xb508925e0a6f20294932404fb82847d469392e58c1453c26bb2324e3d91253ebb11155379fe24e6f1fe2ed26361
          ]) (by decide +kernel))
          (chk 9 5 2 2 6 16 (p512 [
  0x92c51115580a228914d9ca4e5dd4da4a6a4f50b44e22a514e45a26488b8da54d14a44884a349b47bdc2ecf513808a74f51388a5c9b9475343267b11a9cc632bd,
  0xcda79fe295234d4c41e4d1b08c4ad6a9d84346c22eddd4b0527282c4d0905723531999fe3de1689c44a6a628591a544c529692295318897782c6d16404d15547,
  0x1329a2944ba723469b018f8d141509505659191f8d9533472389cd440444ccd989f753579353ecafa8e4aa3c5f1bcff4b825c89478df533cc44ee5c5411a2668,
  0xd2a62c9c91a3e15e4ba5498b148fa36a5a487319b1f25e98c9ea7010898f94a7d8b193868bed1f91c144a89768a820de68d244ba4e7bd4e021270b11e57a3613,
  0xa44666a525e4048942e3e898af88a5c46e0284a4e8fd3449d5e49ccd50e9e8fcc425e2289a36399a6ad2028f91f44d01528950e2a8b4e623ba98a0a9a7dd2454,
  0xab112e47d1169911aa8f734c66a731b0d3918d11e52e52c14289a668c2484a3f2729682a130ba48858e2d129e8491f91a9a93c044ba9e47aaafb9a9114e44056,
  0xd311528348db0524e8d11e9388d9ac45124bc82aa645a271f22684c9c80c64938df114b90934ca2c7d1191ad44788d5352382865a291146484a334911f4bd4d6,
  0x9bc6d2780911236328f0c9a8c8b82a1629aa549d238088b8994d8ccbc9187b529234c8a51e4cd28c52c9e0b1f236446328f83089b20cd234c8b36c151911a53c,
  0x8b699bc49e2214a
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 154
       (br 140
        (chk 7 3 2 2 4 12 (p512 [
  0x284b14a7b2a6791b2df453fc5492e7fcdc99d3e22122ad40589848c16254d14f425ee2ec065e4dc3d8ff4dd09a5a36cf898ad0af4cef25ab04a92c656d3642bd,
  0x72a55170acf23644c4daa49f0f78984d44e6ea3528d144c26a26a9a2c441a2609753e2b593091391453fc9e345534d529920c29f44c26ea6dd54aa91ee89ce62,
  0x9f234d110b1528f3fd4aa287f91e54a
        ]) (by decide +kernel))
        (br 144
         (chk 8 3 1 1 4 16 (p512 [
  0x59b885a132f51c4bd6f579364253e9d2133721626ed37d9018f90999a368891f89b449babeaba8e84ab6b611e7fab6b08ffaac0511a68ff22680b45552b646bd,
  0x41749a4eb454a1a34b444ff2b67fa1699a96aec044a95d80c7d3e264b6a8b5b48c2949f68c4552b519e579426893789a3ecd0973fe2684a0a7d9018f9016256,
  0xe61e87fa96023693ac1051c0555202cfc291fa690914526c615753282c04a14a84ac15a20cfc2c
         ]) (by decide +kernel))
         (br 136
          (chk 8 3 2 2 4 14 (p512 [
  0xd2362a667a9b8f9b893cde9f6195b445e99e938b6af456d4a60b162668d545299e46d373fcd13165622c5a8cd5451b1eed3273fe262b6bd3448d31468ad5eead,
  0x3e9ccad82c511e57e2625343a38cd938335f733a7854a4e6691ea508967851626809354a66ad47d99a89af489a4ec19b8d346d1315b8d99e60866da57133e6f6,
  0x6e0e7054fb0466d7a54d344e656549ee8988994f2b20a7ba27432d65397b37113539f63eca744c923de675b529393eccd2a43366e7f905b0cae9a2345a87349d,
  0x217373fc4f89f52ad4af2264f8a795ef751d1e3ee6f5b11a296
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 17 (p512 [
  0xf12f505a257c6e26c119b246a7a948588f52ad45a83192f1fa9a9e0a34493a6ec50ae5be92389326289514a51b15823fcc15388b5254f57c7c2d5a3094f95329,
  0xfcd1075939ff099596f574ff34cb7885adb85535098284fc2e97279b845c7c4fab6a5b142ff2768d45398d9010a3c2cdc80885b4482cad3a20b2b42e6f27256a,
  0x4518b5357c2489a5617a25e2691dc5591a5a25087fd2682ad1a214b0542484aaa5563e9f2d61472f41451a0a9f8fa128589f52d2f93a740e6d149e3f45808a53,
  0x285af451a7d4ab68bd27d4db7a748f95289d155f0125668945334688cf48d4d3ed3f271a3135a8976254d2967fa0323097b137d22d4f135e94d284c518aa0a03,
  0xf7baf69a3fd9e1eea90e65487fa6e975eb3e2642c52cdc85a762951f2c28fd170ab53264e415130ee5493ea50a55488fa955544d7a678cf5abfe4644ca693e31,
  0x6e92294d197c8d7a4dc7f99f2b0e66294aa4c7c7daa28fc8d4e9f123b08a7d86a2a082f5414a9ad4fc6c38d1692af14a699923dc97d3d634dd7a2758a294a90f,
  0x515057568a6d6a26e89b4446ede54697492a33913b4153af4a8a9a14a2ea35a2345414a9233340f6cf3363691d24d1508cf1fe4e99f1f12b52a6e7d88d67c6c4,
  0x13950423d4ad12826799214b7119f51505a2b511311f4968951628d11
          ]) (by decide +kernel))
         )
        )
       )
       (br 149
        (br 155
         (chk 8 5 3 3 5 15 (p512 [
  0x4927679393353e9b82c6ca3ae26991b1922376f5a95166a6cd38894957e0a344344a5b0b34bd54c846789333ca9aa2a30d1224a697c795282354aa362dd62319,
  0x941ceaf11424af99e4eb44abaa547131a2c4aa2254ac96a9f23d8a0951e4d3aca7d132c57a0a551a26c5226ad5493d0f24fa959a31462ce43054d88a2d491a2a,
  0x479364fb4427e664c95f27da29733d9a0cfb7ccc31505b7aae9f2de304e6d111e4f827d828b5466667af433ca5544c599b367b111ee425054988d42511678c12,
  0xb499e2d5890a3b5b060b0953424ec18295228d332772742d6a33d051cc6791f3b588a3414aca0b4d14628d1e7fa94539594f8ca7fb058a13eb5254bd2c55a2b4,
  0xc1
         ]) (by decide +kernel))
         (chk 9 6 3 3 4 17 (p512 [
  0x9d3e6795e15e4fa555b4db34568a344d8a3ed9a116cf5a94f18a954851352aa6231b0b0ad57a51c60a9c6794b1cc2c5834753ad4c544eca1634f15393c4e2319,
  0x9552ab6c517ad313d344c57db0e69ab6731462f5a6584c55368298c9c5464e1f6c55469eadce416ac5a7aa29eaae54d31939514f55b3fe729f14aa8a4e989734,
  0xa514a67a8c314f666af521578b514aa72bcbd4587529c9e98a509173914968b35214d8d11e4a152460a9a6f31460bfca493969a421a7394853693a953e55444c,
  0xc4d6a22d2124490a3cff2a6b109f53d6f17ba55b5a648e863dc9b34d1ed11798fada84cf489c9e0a54d144c99e528d3314c168868c9c6798a1eda2a153a425e8,
  0x8a5cf75eccd512a5fe5045056aaad0c255925ea6d054ec84a5a7a3ea9254d595055a6887534e4625e2618f3fceb23629715649eb25412c4752866992f232de83,
  0x7f2650a9c51962224c55e9a313066b1696a08a7a1c8c29e96ff4ec24528e6518cf292ad99f594c68eaf8a4c14ac9a65a8acb44a18294384c1ec21164f93d4248,
  0x56a15a9534464ad73114ecf14798ab6a790b44c4452e4e5191713a98cd5949ead4c518a13f4328def237f87b16b611c428d922bc9b6257a304ad58a54a38b09,
  0x68a621bcfba7ccea6334bd2ee0b14baf5373d12b310fb5b52a53b15ff112d227cbd14ec9a095985827d2abd2b4a7a9e223245691149af48b899131a693c445ed,
  0x49c5394b89d053a0977fa4f4b47cf4d10d17d98a3792e20a9edb5a633458b448299ac52b64e335052b4fba7862c9d3353cfb24ead5a839936698d30f29751c9c,
  0x247611fe23cff4f96f56d7b41029cb18fbddff491438f8c55053950e9664d13
         ]) (by decide +kernel))
        )
        (br 84
         (chk 8 5 3 2 6 14 (p512 [
  0xb9122956156483a32a7a4e89ca6bab5688a509f15c8f34c42aaad43fd3727ccf5a95e5e82a7375ebecc9576aa33da2ad90869883478caa51b4698a789af58b11,
  0x4ec92aa69abb4d5e8f744c7b9f71b5943ed4a8f071999f6cd5155f210faaa89b528da9888b8c88b448af56e2644d5a0ee4da949f11eab8ca14a4d98c8b1bc9f4,
  0x97a94c5a68237753eadab5a0d249c8ba528d24cb44699461a9328393616ab0d5589132448baa50d23e913751ee8db1246d199b91b4668e29c47a5cd3a5d944d9,
  0xa72769712ecd44c89a0c3ed31324cf8da4e9b0fb4ced2a68a53ec8cccd270fb8db353689cbc47d2ed30ba3898a175752c24ca94c5b88
         ]) (by decide +kernel))
         (br 144
          (br 140
           (chk 6 3 2 1 4 10 (p512 [
  0x3aa9a378d2c927c2e983010c15351255452d94aad3696ae9331f668ae21a26947a94b54b94d4e8ff274a1a269bd149b9895368e64ad458d7612bd
           ]) (by decide +kernel))
           (br 79
            (chk 8 3 1 1 4 15 (p512 [
  0xcda6ff0a52549d69cdd7a0644cca4a1cdc85a0282a74ff5aa5c8f85a97a35808529170747e8612e5796b01426164044150139abc536031b4d89728c56abe22cd,
  0x46838cf34d1e7f9843ee468091f4dd073789b7f9ce0a136ff48c4cc050784ad442d2350e0e0b54dc6ca32bedf110c13993a414fb42d1121282a7455531133510,
  0x4a22452b4422caf1ce027d20e5be3e15e7ddf45fa4a0214b019da560a2bc47895aeb4c68c1612bd1073e94a46c8f57473b291f41d01274ff0af34e02295a34b2,
  0xa348c4e94a28ca568b044e94b236fb4a9
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 17 (p512 [
  0xed0723d2e44d073fd1baaab444ccda9cde2219b9526f652ba23c9d5a9f6af1365b56aa6a9c6891e66847c04c15788b2b691a974326d4f0514e5755a66c44e2bd,
  0x8b7ba974315e25caf84a0a12f1f424b57b8618da6d4e44d613fc9b4dc25da6536863ed31858cf26d5f455684bc1d1b51c5b60eafaa2699a22a2f746e273d1f63,
  0x52364baba2953266861264973360a18297336125269ab520aa2882927014791b586aaaf4d94d2d46993668a7a9512b3104da6561688fb055883189e45c04398,
  0xa6288a6d62cd0f6406169993a345a68488f46c979ee3ee361a6419dd3b012122137d4eda6a8cf43a92a80cc55e34c39916af498cd2463099b333dc689f68099b,
  0x126da29788ad42259e00b05405422667a40509107479fc8490680a6c7157894a9b5556864a954d888b51362529b42d33090a520e9b9ec452a195a247c47c9782,
  0x119e4194b1c5a34322c80a0e212fb41d621170552a6c405826789491ec9212b14ac2d2e1f62fb4445a7a689463ed367309b555a256d743255a19eaed0d0b4a87,
  0x466795f012b6961422653653b054d21ccf398211460856241d4b0514652c05a242c4a48f69a1634c83a6ca339b24a48a184ac4136699cca384847c060a994a90,
  0x519454cb444b99260ac460abc8f9f65390b07a9711b1fd0b32b458225592a514a4aa741f6021
            ]) (by decide +kernel))
           )
          )
          (br 94
           (br 140
            (chk 7 3 2 2 4 13 (p512 [
  0x727ca5a664f9334ba2c60ad24e69a9b0b0d954d5aa6e62c265e3dd2718227916182ff23d5f88a6284a9c67a62af89d4c6294b2e2a6a3d4a5856a30b4d3161349,
  0x5c5094444dd9e5288d9c91b42cf6224a56991134c7b4052e534a729a53a6e792c45dd2722b2f01a596f4cd3b2729da668314aa78cf7bc050919e88983379e8a
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 19 (p512 [
  0x4f2fa5913989275459b7113e538cd5b56a6289998d049c9a666d346685d4f94e32497d449b217396789b29666d6cff5a4c3ad7395289789fa7ac70191c163749,
  0x4bc8d598fa128592f898d347cf77f89547c1527a292f3dc7bc4ca5c9c2d69a4be267fc248fc166e19a7bd1d0b11e99cbc555133e951528a8a96de49cd35b50b2,
  0x635325e2c2b531612203414152f14193a5e82d4e261171f22662a9c4ba944d9ee14b010c65292e9b3ee4689c144d931629f682c25fe3dc91a5f131f689d6409b,
  0x212ad0c120a7ba977d297638090b89cde4e4e4cd14f99a369c885ccd1b66939316b311097a595e84c4c66c7c3a90b4b84b9d4d3a5aa2ac84ac250115ec966c9e,
  0xddc9745a9c5698a45a3e97abe2629d134450907d424cd4d8caadac119e8f1829d5394b4bc9733d3e23ccf12a97a6c7b52c0466e02a6b1428b1f4252f4da7743,
  0x8539306a26989d326b614f4d93f1b0feff88c04629a2a0c7e7a334f741434ccd25dfe8586999a977dc466e4dc9ba9e66cccaf848f72168323ea58733dc973d86,
  0x99d363e46e2301aa91f18a316727ba5e669634bcaed84c5d063f0118a999ee315f711a796f3442d68b7bc047d8f785c468652cb1d0446d3356ccd52983110a55,
  0x12275094f95b2ef0142cd38f845a9e273720a19b4d2b6128f09f83a9e93c444bd478da169d8c518b415145c54d56e6634e8e27683018f94712f335fe7b8a7a38,
  0x16d3344b98b092
            ]) (by decide +kernel))
           )
           (chk 9 5 2 2 5 20 (p512 [
  0x325d5d54d323ec7d8ee6693e8cca4518a33f93e2949726e9ec644bc4d6b538888caea48e8ab533427c8f8899e9891133505a6d4c29a91c159b5d19a9d2b612b1,
  0xfe859232865d2353e0cd248baa6c6d4b055a95a60a3244e1349292368650f46d2528dc8c930f246d495292775292a299b4d2488f11b919269b91f4954d293892,
  0xc9bc14fe65608aecec47a6e970fe4f91e9dce446677275aa962244d1f2369b23e4ba7d09668cf0f6464f75a99a49ccd528fb4cc455b531a6297232960a28a46c,
  0xaaca7ede34d272d52f1f24e46c5d5654612cb54bc4e0a8c89f0b589c161212ac1109565824bad48d90125d6aa3095073628ca3e92aa360a649d939458af93949,
  0x938c46524ead4217273dc5ac7ca59ee85a2c809592963e9f8290533e13371393168249cb894f399f658e9693c6cb98f79b8235825ab3351136a193852a9cb52f,
  0x990b688a348fa9c9392e53a944c8328e2a3226a78291e8c93d41612c5334528e222c9ea3ea78a596ce69f23ca51f624f074f91614a8b8c95
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 154
    (br 136
     (br 89
      (chk 8 3 2 2 5 16 (p512 [
  0xea290d0481c6c2d6365591b8ca7d7a4a494a364dad4ab282af956d12e59b3d0b57b9468dabea08f71ee4fa1645a373723741558971ee45aac7b8ae55c6d7aad,
  0x3681854ae4d1aea876166d042acb91b69a5a94740c8088146cab459a24dd5f53bdc6790aaec4c42c9f7ba5d7b192068491fa892bae83deba819ec7b8b9818f74,
  0x929710b8f8bd4c5ee26cc94dca98d866bdd1b4faac2ac97489275856d688635c9132e6362e65644d579892b23eaea56ada86d12541ef5d3454355cc44c44ad16,
  0x3699a1ee49da2812e45cc6cafa981ecbd688af5cc7c8fa4f2b4fc1446e168185eb44812e59a1fcf756e0a30a5cb342e4d18fa57054fcdc2053e4c86b264bd829,
  0x11b172
      ]) (by decide +kernel))
      (br 102
       (chk 8 4 2 2 4 14 (p512 [
  0x33117a2bcc946851bed6a2672b2bd133dd294b88dc7c8dbecc927c9b91b7d93395d4e9a102b52947dabc529328193ead2e59e2bcf7087326ae8b9f71b40e633d,
  0x72367ba4e8b88daac9f5e91b5055e46c8d91b3dc971b55281a2ec9568a549da249cad2d2469b4a51274c841144613d953416297d1171ee3684d04ab9378dbed7,
  0xb53dc2be0ac52b4c9529ec9392768868ad490b255a50d41116baa6626cab5eb44af32493a0ab6a6656e82b98f9377d8ff49c938a0ccd27b6ae45066693b46569,
  0x7d9268289527c93b6ae43a8694183a27cfb4157a22caf23682ad2fb1272a48b3dd5737628fb11647b24af56a94a18ff27d0349cc99592b3eca0a0a20edab9678,
  0x2b91e85b24b5216a096a9540c9f13e
       ]) (by decide +kernel))
       (br 158
        (chk 8 5 2 2 6 16 (p512 [
  0x623719819572ae8bc6cabac64ac0c8ba3e89ace9dd757b312be2e439dbd4d6094aada06304534c1afa343062e8fac7411216994f7d8d3505015aa7cabc657b33,
  0x13535ed348daba3129f5056a40d1b5291b2e51911f829f68ca7c8daae3de6e44d2b4deb7415357ab2b3c27e3e7f95755541c2a2e25555848ab324d31a664c24e,
  0x7da568baf6bb5b1712f27d993818d91fa8a124ac9587b4f9924ae062acc913f7942c6c7dade7ba2e81d458a1a67dd54b54648da0646e7684a3446e3e8ca5690a,
  0x64afa7b909aaaca4dd6554d47b1c6c23f6d40f02caa9ea0a135709f8fa568b92b819735148455d519595f4145c6363fd13a8a069dcad01b79034ac
        ]) (by decide +kernel))
        (br 152
         (chk 7 4 2 2 5 12 (p512 [
  0x23450311f69a0664e1464aa5437b9272a626ad1034f90346ca79a254a9dee3dece344aaabf6793d34a090b46d9211e9b9092bcaeafb4155c9c2ae3f1b89a06bd,
  0x13f272148b3024590b411a221546d340c57b243d8c11b451b450a27cc9938a72e6077d1299395
         ]) (by decide +kernel))
         (br 86
          (chk 7 3 2 1 7 12 (p512 [
  0xce869f8f952f7127305a254c4c8d867cdc9bc5e4214ad155464d0c952a4ae9525569a67c863e3048b2bc979587d9ec7da36559097bd6cc1898ab33c9744e32bd,
  0x56e6e9f45cb4ab7332a50929b270ba1754e2641
          ]) (by decide +kernel))
          (br 166
           (chk 8 4 2 2 5 16 (p512 [
  0xa49c9bbde16c51f684a4e15555c7d2726f1b18aa1ab66892aba8d1406768d11934e3ead9014669e40519aa91fa195b9bd4ca7956ae96abfc2dee1557db4642bd,
  0x657952c911b53e3e9ba56324fb9992b59e4eaba996946445c0c9bd4c8190e42a34c6aea8194f3ecb536c1454a4f6705aa7c2d70e99b4cc94de3e515578cbdf5,
  0x93a8d331336094a64956f746893a070559cf71455a9724a8f7369f67b1ee82a568c9f68910644905068a7c0d1a127b5a9d333687ba9f1a29f19a29f6a50b5406,
  0xa16a654d9b2142963f274251ab91675188fb1b27294adc0e0a2548cb04a54ddee3dc954151216a7dc15030ab2d6d6f74ccda49c0ee4fc7e4e81c14304a59ba9e,
  0xa523452a124658513e954685a927a9a7c15d3e41a3582d10d14fc04938e64ba120af319569514669a94254a54fa5c52
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 18 (p512 [
  0x2ad83064e4c95684b4468a125ca075b468fb1f69f42c8f9169596a7dd045293395a267d93320b2b3ed135c933808b98bd6c49e0a5163e7dda429c717bc657b5d,
  0x3a44d1f82893cde02c12824ba167d89f42ce249cf79b93747e02cf2668195e7d94127cfb42d9eb94a9133ed0b14a899f75b1f6858d344d053eeb6b990af42d6d,
  0x50636346135b89889294850af31acf412568fd6c84a363ed41426b7135c8af212d119248ce55540d0120a4152257a9499a569723e829f6be91b4acf747da3693,
  0xd8265c5f528d34dc6b22c58e6f1b1ccab4f8894055b13e53b44b1a6ea09169b4bc7dee46d011ee809a29ba82a70af256a73d92615e539ec83d0b3ca0868dbca9,
  0x7a7cabb7c6c47ed2c2c9da26249f62895c6d034e6b619eb5a7655e160219e52cdd532ac22e6642ce280838da54e13653ad2c125ca2b3e6f1956ca29220ee9b29,
  0xb51b04899272d31944d837d1273dd5b40d4a24e4d9264bb444a8f753da281a8284916a312aaf6089f2064bd6d7305147b4a6e678cf2944dd9e60a24718d80f66,
  0x2269caacc92e5030fb57cc99c8c981869b44c925733b4a943452
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 144
      (br 86
       (chk 7 5 3 3 4 11 (p512 [
  0xe91ca4648d38b945112a78c88ca3e865c8a1d4c9f9e9313ecc951cacd4c4ba7e6e3048b15e8d98c919fe261735b48e82564930c285089478c268a2c47c4d56bd,
  0x50d1b3ec8daa6284e691cc4a691659a633d11622e26508c99889b2635d50e7a9919
       ]) (by decide +kernel))
       (br 158
        (chk 7 4 2 2 4 14 (p512 [
  0x656c5bd4eff3dd431015a9ee8cccea634d01324bed6eca044bfcab4292e5ac645aa32d324efb4f8fba089f5066f0917a5599233d3246d3726d277d9653ee62cd,
  0xb93ed3345c9bac25caea3ed5d5d6caa1c8cb8a06324ff8bd34a9a065962f312b6899f
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 18 (p512 [
  0x7d4f5d3ed3608b46c612e4d132a154d11246d032368186a20a250a5cc6442b2434b0449df66993764a644d8ee958494d0ab2bd42c91c4284955789b55a659b31,
  0x870b5c8c29665eb445569ab91a299155ad99e5cd063e17b3755468ae468b125cc4e12cd0af49df62e4ff34c54d57aed54c92ba89aaa53aac64abb37b9865d324,
  0x8cae4348ba5c8c94a8f74cd0a4ccaf3dd4aab0a9b2489cb9a22744bd17b689a890d2d18c9530815c49b195b4fba18858636d2db715cc269abd29aad946508bd2,
  0x69dc05098c93746cb94648ba4eaf152977da7c7ba67419199511f8c9193ee5eff31223ca58c92f3ed0baad8469a964bdf664919ae8a932ec93ee675323e34caf,
  0xe9d8fe4055e7b14e7da12297014263221255c0434c65a258545a1859c05199b849e03054dd1b0af80a13195ccbc414b54dd557f9274bd3a415722aa951355613,
  0x6df60e637aae5d55d69a37058f8612cc84b4d4b1f71b9b88dd2d4189b4480aaa40d1b8290952d039b84ec1539555a642682b9ad88cbfd612bcaeae48daa3090b,
  0xba9f1a3419b8ff3ec99d4c8b9a62d60a4ccd3575f62966f6109f81956156c93ed5e69dccbcaba84869d4c7733d1e5299799a6c979a684a168b8d39984fb4d174,
  0x3e134952461b91e751064492a2695521275174e29f0fb5e58d534aaa534d3ab91a2a0a0a40cf74ccaad1e322e505a19031a25c9fe8dc163e46df64ed2746c594,
  0x8c884c64fb21257b2491aad429d11f4a8954654e324c18488b2bdf608b27d9e649356b4d2da46c5996b0bac8b5c0b44528b5346321f6b6a032fa184a94ad129e,
  0x11e208d30116b1931a598a5ad6b6ae92f1829f294b391860c24ab2bcc93ec2cd9e60e3432a035d
        ]) (by decide +kernel))
       )
      )
      (br 148
       (chk 9 5 2 2 6 17 (p512 [
  0x2d5e26e8d2e864a84d111ab9a68a9b255a32425aac91abd3331668a16c4c4b4451e262e93369106c4d6c8996944da255662cd22e4ca2658caf22ec998b167b09,
  0x52d03aecaeaa89c8c4f8d18991349c89afeba9172acc936d749d4a8ad1fe9922e68aac4695a9f51cc58a31491a164a972ad1a22855a4cdb45c6aa68c4c5091a5,
  0x3247d492e519a79613132346c8fd6da22e4cf3448dd4c23f0349eba8da9e9f9eacc2d59e4b9564ad723684eae4a109d1b656c1266aa2e70a2376d5549944c574,
  0x13bb4ab70323f4f9ea7c938d13156a648a15794f345235c85b5a262ad4c9236af16a8dae6562ac9748e26cd13a6696122c164e285a75725b6922d4b59165aa76,
  0xd191ee516327da4c49ec22495b3454f57468a374549d8246cf72bd27678b93452f6d468c124e8c860922a5beb14466ba47e4e8dae53a1a3231f71b2d22bdf727,
  0x57b849ed2a556c8da4ecf24e97b6b4468a56b0956304b54c84916a6888b67b044ad825a92e9910e4ea4e4651f819ef12302a5b055ba9cf424ec549ab22aaadc7,
  0x793b1b16a29d8a29cb54654233cff19ea2c6453c7c5a94e22c5aa9d9f6d468712468c90bbeb14950c55396aa119e3b92ab94ec0cb499e6091faa9551a4a10e2b,
  0x524b
       ]) (by decide +kernel))
       (br 152
        (chk 9 5 2 2 4 20 (p512 [
  0x323ea7bdc3dd234de3ea5a2e3248d51c0c648f69b877254649a6bd14e1dd5654a75321ed0b2173760c9ca9a6e2f5039192f5048d11a9f2f63e25f2785a6d8b01,
  0x2640e8f372264fa9eab5eacc2257334e968b95e2e484a3e8995644e5f532e63f88953ca7a649b4acde4e45d4b819272ad0354cff9e8a32bc46a2e5e95f232971,
  0x91a64c9578ab15e9350c23d3ea19238bd35720c2689125ca14b686c636fb45d23469934d13e995eb349784748cad2563644c5c86b8ca5d1b12a8ba32c912a4be,
  0xd926b1178d9533fece2fa5493a2e52d1b458ad2f92f54ea3139eaf4918a324d4345d9226f751c446d813da6e126469911b45d374ab24d15587da471b54c46df6,
  0x653b252a15a9315393abc57a4ea712f5ac8f9395eab0994bd3728c6c57d37a5a368b899272ce691a6992fb410a78d92f45e32698d35c88ba377d544695591b45,
  0xd2644cab68599c4ada65b64e45a4c4b926605275388f34557b126e939a7173588d10b4de4e4dd4b8d9653fd3791d9c2446130682534d2750fb8d9a68b12e1055,
  0x1b245690a22e3fda6a197d5b10aab4f88da2e9f254b1b4d3245d7d54d933d1658d8abcdda621442a971b0eb2755865314a6aad5e10aafc64b995aa9c9d2e0ab4,
  0x2e40c918d340e2f5d5b6861179f1ac57a551926e69a4e8ca8d269f24e818ce27d56538a1a2e9f40d5a1554faad3a52d2709b5194e2fd752a9910a2349d4a8a78,
  0xd145c8b9240e46968ab471214224d15b6ea4eb1a29cb97f8723888b2bd5b0d63faa2ada8c9540e
        ]) (by decide +kernel))
        (br 140
         (br 86
          (chk 4 3 1 1 3 8 0x1ee64c8c48982a094d305811a4c95067abd (by decide +kernel))
          (br 153
           (chk 6 3 2 2 4 11 (p512 [
  0xc12470921242646b4a745c9235d4f49c9395753d25f4f4ee463058918267d4c91aac2faa4b036d60b12306472f19e59cb957d4945cf7b4cf612bd
           ]) (by decide +kernel))
           (br 141
            (chk 9 4 2 2 6 15 (p512 [
  0x2a9abd5984490542af44bd4d2f582918c52f6de8d19e1a2551d57a3058a3150a9d2461379e974c50be67a468d26e42a760a304469f669cbc62cdd7a3b4fc24a9,
  0x969ce1682b3081a2d9e19241b052306891f6f97d357a614c9518cf1a21254ebd4d94d48c41b12a6d1d5e2de9eaf523558ab48cb540c8532497a0616a31cbd134,
  0x8e369b7a145a9f6a0a8a9d1da7c2ad63a689f2449b2ad7a17a42db43396bb4cf56a0daa51a2b5a5ebd26e8196b20c6d42cf54e4e50323e2ad3789a8aa74e851e,
  0x2354a1a7875e8735c8b6e168213a62b045288546b4460d054e4bdf6314a514e8f0d12858220d7252d3929cfba6a345c862b047a142731856b3d1221bd1abd047,
  0xea62e4c546a9c4ea7b4116f5a9826293753936234b7ad423516b9678a6dbd56d11f6a090333d3919d363ecd15583da8297b0446a8acf5387bcbd454ee46bd28a,
  0x52b04a12049b1164ec294478fa2
            ]) (by decide +kernel))
            (br 129
             (chk 8 4 3 2 5 16 (p512 [
  0x72345a848b051a9f10145a958aa32ba205812fac11833b30255cf6aea854e102c130260a856a55e8229b052828ba9abd33e124dd634ed4d48d5d29691bde033d,
  0xf750a9d1a2751f2f46097ab69669ce1683050da4e8891749d13aa15a86d598d35c8528b945a7c45906a714a9b46a1c2870a2756622c49a7ca5608b5648a55c87,
  0xb919e52961606a6a7182488812e47124561a190949a7c5282f9272b67a3d3a22c9317a29eb9182bd458c12056a9f0c15a89745a6c5d676b8961245160f649cac,
  0x5e852acc2d63e9714d9ba8a9b858a5a2c7b4ec29d7aa696a9708b4ed7aa6a6ea631460af423c5754a849b69a1836933d7b430a53690a5ea4d3e0a55adfc2694a,
  0x8d504a726f4f5b49b8b327d124e89f479814d94f090f6458a553d454d93e404c184b14295fe244c1
             ]) (by decide +kernel))
             (chk 9 3 2 2 6 16 (p512 [
  0xba2e2d455af4c59785d414c54eabc4995d9191e4485124c97cf60aa34f8ab0b93890a60a7427d824299227d563055e0ca89cbc9f2466095f052273d4baf56709,
  0x8529e0a830b582a846296ba6aac4f56a4483bdb53d13718289405ef4d0ee82c8d7a40b4c68aaa7b8a2499a6224830ab2751241a14b52e57a972569185eaac817,
  0x26caf0d583232a622616918f75754b0b51ddee69b44d2845dc4d1a5aba8f978d12c72f45e7b4d5e88290a45a346287123d0ab51364994b5a88946a9c4dd2311e,
  0xa8245a9e67a740e36948d7aab59c144f4a116f5a9265c8a355a3485315a217d538c92d745579a6c1102489a62e89b296a734c6868a97abd8297052d4e5fce897,
  0xd3051a2d502134a2a0d14a0ce53e534c11076d53d45167a5a9e48e8a45af460a463f8bdca8bd4deda17b6da29459ca7d4e5145a94a9c8bd1b52e294bd42a04a2,
  0x33067214a46a7d13a2b143052e28c45a968a6287148d69112c129ea0ce4296da5fd49b4a47455e8bd12b7f902314d2b50cf2beda85a2c67d045e5a2aeac7370b,
  0xc4954918994b855355d4bc5395644c8c53523559a64bd65574a75044b3914a5eabac08a7cbcb0c8d1
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 137
          (chk 9 5 3 2 5 18 (p512 [
  0x6d7a66957412a24e572389812ad429d5996f51c0c6af5e90e47946cf0a36895e2bcc91d48b5e98ac1031c9c7f9e8a12749eb24ab6695a26ea39fc8b5eace131b,
  0x9e22a6f3d03dd46b667af462a554e28c0f0b4dbc5ad45596897aa5558c133c33ca53ef0abd57868973534bc979515b5855a916cd2d254d2f56ca1a8cf44c9855,
  0x84cae96af2d65acaba08b93058a19f0b2ac3b8f655acc5eade17a9dbe8bd66ae4b0a56a117ac5828ab15741315ef3919262972528b9338528cf5acf4cd2e5a21,
  0xab662aa6a248d011694060b2758e8a18b452e4ab20a172b55990545ca9b48b95ad0127a56acca967c9c5c9751dcaaab6122360b231454f491aacb90415ea0b89,
  0x2464f4c918580d8418995a16cf82a467dae484a3cb48c4c14c94be13532123148bc250591aae4e20ad0c9cf72135b3041de4e7bc8c91a13170f685ac67bacc67,
  0x2d3a40a5d667f15f3de128b28eaf8c18ba4648cb333cd113d608a89428d334ab2e5a2334b95984c94ab32352f4ec1484a565a523425a254b164e2952b2a5eea3,
  0x2355a5485ace12970b595a023452341882af526425272130524e4e90538af445e969d9f6835392357d1f11216d069189d1094e8cabd2956a2470550c9c8486b4,
  0x9d296c1938b511aa72ac2d4ce60906d11832b23e4f4b9b4a46b3828a7112f710167a5f0b25e3da021d4cd49a344dd274683db3d2f5e92f66b445e85ea3d2f25f,
  0x4b25e848d6959174acf63ed06a70bd97aac48d4e598539ed6a2d45aaa5562aca7468b56292313a15a5aacd7a43b3c67a3e12f7336a08b38f92319e91ac2f7166,
  0x1
          ]) (by decide +kernel))
          (br 143
           (chk 9 4 2 2 5 17 (p512 [
  0x657a62e164e6154d2725492f5288d9d82ad0e9f40d3723091a754ac92bb412baa689f1897fa6c64a829194aab2aa8b7b8bd93f2332427e4664a6c8b97af66701,
  0x9d2953632516f70ad9eca527d3a46a8ccbaaa52a722355313ea9aaaa0d64506beaadb453d3deebd818504d185c146096633b8d3049b97b59bdc5453bc6a72b0d,
  0x8512f54ec645a94ceafa54a457a2a6c09a45ea44a54695d18a8d14e9b9a2bda698b34cadd0491a5ea0b1672234d11a264d343053e52992a0b168a5754d294514,
  0x9d55e36aea8417b8568aab51ad85e956b92a293cf5490d1668d11d4cd9395319aafd654fa8e14aca8620775c291bb4b3caa95d6697b5b59d0454cb7abb59155,
  0x4819a35124e29da281a9249cab5ca5ed242c9d3435d5444e96a669695cc6c53850cf56a669732709f93abc8d8d1246a266af468d159e5749d099514cf8da06cd,
  0x66ba66a3656606a7a7ca68b55aefe54c55a369f53c9c53e0656eba93af58b5114246ada4e82af278da56d8b2ea7cf56d4f96b344955e8d12f4b5c0d452da4e9d,
  0x9166a9a2bd1a234cd93a7d42264b55acacb049153c4693a40d2767992a116a6097a2ad1b5fd5d9bb44598bd4894a81d267a1cccd19a52c6c459532349953c0c5,
  0x7b451662388b0cb4513e53967534dd7aa68bd574cd2d51a122bd604ad88ecd8d89b2aca7334c28b366982aea9b7f93859a06cd53453a745195e8d14e235a3270,
  0x5c8cd4f47b599a9163a6dc56156c5b6deb8da56a3458556ccd1cc8d4c96b10a5d16ba6ad33d16a6795e40d728d2f54f1b16a6794f236d16695b2cd232551b295,
  0x1373fc5a94e9eae4294cd5e873214cd
           ]) (by decide +kernel))
           (br 139
            (chk 8 4 2 2 4 17 (p512 [
  0xb16a649fcd309946a822d48d2bd3e4cd03282579265388d4fc8c46d351242c21608b52acd122c9329cf60aa8593566478b3c2c9f52a545594d57a7293cbd7b01,
  0x324e4a99223775324ad66acc1ded6319a24cd0e29cc90ca8d518b5068a474b28d3e9795e8d608c14e56d08d51a5e9d529593254b0d1ada86b0ccd2fa6893c0c8,
  0x4dc29c2f51eafa594199ad466a84525326989534c8d3257ac128a5795d2f5a72
            ]) (by decide +kernel))
            (br 141
             (chk 9 5 3 3 5 15 (p512 [
  0x7d5e4dd2f274cda34750a0a5e5d9e93a996295a64867cf5490953a90545a7caf26e64a9d7ac104ca767a4a86892ab53257a568b98c94ddd4ad6688b55ace132b,
  0x7a5194e5695e2ad729f0af15ebd5a942cd17a6891e3ed3e296a727d161f64eaf4c94d885334af2b54608d5ea2ccd1a2a39bb3c27c4f9b67a4684aab64ecf5322,
  0xcfa08b52bc9d116605429933cbd155a697b39609533dd2f2b2caad6c3a8a4be6e54e8f4919e379325593d508ea66d05663149516f54d65ba95abd18a5ea644dd,
  0x9feac947564f6b967959ad8a6cbd371f6a6bfd595295ba296f24ec525e2f4cdb7ae466ab6a6a867227acaada9bdbd2f04e26e81a2d4e3453d519363dd2f51d5e,
  0x85398b8142455d6d47153c2b3654eb3511612159f415e8b96046994f4b18f9ec9c54e7b2f24eb18b52f6a2adcdd3f052a49baae3fc89559923349bd65693fcb7,
  0xe69198a44aac5792333ec64bd2751c91a68af091a6a2497a8ecf9e8ad2cea72ae6ebd112468731492d6b32f0b5aca557a9f12366a4e448b93154a4bd3267
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 18 (p512 [
  0x5d7bcbc80d066ebd132688931124ca069f3465624ed118aa488d3265f2b5057aad09395f495eaaa4bcb3bdca340ca889f5aeaa2b5a337296ab95ab995b361323,
  0x51a4ed14eb144b89b5388d2d53e29262bdd03959f62bca78c168cae8a24e97c052b34556524d10e657c047f9272bdf6954152b5c8a718a4045b93ac681a7c605,
  0x63455b0d12e6bb2b09b4f9a27d8d127c68932c129e688be559923da4c4aeaa68d0c4f8c919271306aa6dae899112959012e9558283bc052b1c5329f2aa64a54,
  0xc915ed4b4faac9e93d5a92f27cab5388d27655a7eba5e672b91724bc62b1abda9e9f4eac66880e6c1d854597af4a1156d1a89519cbee4e4f5392d49ea738966e,
  0xe27c5ab9a6c2414b3154ad113d4f93da8ad44ecc652c9b4fa9dfe344b327e6e2b29ba7c53cbd56314a5af29baaf49958bd27c9d851aae4dced3f3717d9795e4d,
  0x344ea658a2d2d15ac755257ac127a5c9a20ab9eda5852e57a182b927aaae16d652c9b95656b36aeb395855ae53709d2ad7a9f7d97b27c4f57a66993371564153,
  0x10526a69bad4ab3170a4f4c4ad61a6ad6893da4af468ad6cd15ab91264d8d12f6a6a48c92d66e2f4ad5cb3c4faaa688d11b19eaa6859a3575aece3444ee15422,
  0x9955433cc16898a274cd2f4d15cd04aa92a346a2a0bec23d454de0a274becdc1ec9b5eb3c21aaab3272273056789b59a570b0
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 158
     (br 144
      (chk 7 4 2 1 3 12 (p512 [
  0x7afec9172b1a6907949312acb55368e6248495f652ca1a892c980c9c8087b54c614b5a6c2499c45921fd5f54d2740493c5df66554d32ac297311a084fc9e4743,
  0x4aaf4153464a9b0129a52c4445aa64ed51958bd848b0cee021f711162a8aab3340488abf238384e95e849ec84ac541a385596a953463e9b189679318bb1e5f44,
  0xc
      ]) (by decide +kernel))
      (br 102
       (chk 9 5 3 3 4 20 (p512 [
  0x9a1499911b0b0aa997d42d0c45e66b1a02a59ef5f1174aace81aba80c9c4ad1134556c5a0cc48da6eb6992a19632274b26d375544dcc94a9075ac9c98b161329,
  0xea9a2ccbd6489f53c3debf5d4ac9994f55a8a8dbec2ad1b95b26222a31b4ce02446060a346d1aa1a07233ec564c9938fe5460648d2799c04a9c262e23711156a,
  0x2744d5f9b85369246aa71b44c7d91a3fc5d4a594b156ccf12b4d98b371079589b1625e98aa533e6f333dc46d8aafa863f8b3bdd1b68a57231ee8db2623391475,
  0x668d557aa2949528b364881923575075aaf545324936180c9cafa825c9232469ba8662ccda28d8679674148e562aca320e91a362f1f046e2f655352f52646535,
  0x4fb1a34d558588b32f6828bcad9233cb32fa62d25035366e2e49b9f625cb53ef3ad8af4599238bb244da2eab0a1ac91746d1e2cd3a26d56a515e164919579524,
  0x94b983a2695b154388c8c9b8a395188ad4c928257993173ee12207373fc06a41d160711919fc4ae82a684acb3a0b3d4d8d97234483a9a9d1131b7d82ce568bd0,
  0x9464c1e663265e1115ad34a5a96361919ba831162c5c226bd5050aa6881af4c94cebe535074da86207452ad514ac16a5cc0e8a3ee662e45cc0d2ba8a342be2e2,
  0x52c0499a6e528ab19e9b446a2bd7d8a08b2d058533eda9b31455aa25a941629923229bbed4146c46571b1a229765446567b855af6364ad4162c4c839010af80a,
  0x254c94dca694a6284994b7554484aa29b3166e83ccc4dc8daf98b032662aabd5350326e81aaa9ba889bc44
       ]) (by decide +kernel))
       (br 98
        (br 148
         (chk 7 4 2 2 4 12 (p512 [
  0xba13374f860c147f8b982a95091824150941d6a20b1941a7d47031533062ea394faa91791a0a416073909f8f8b1b042dda5a28395d30498956d140d0784a9327,
  0xb45c4ad2a46caea972b4f8d345e0e29669a54d15751798c242e9194149b48e224dc9d2c69bc450920a8490747ec64266e9b4c923255571a709257052571f23e8,
  0x41460b443fe56a9a934
         ]) (by decide +kernel))
         (br 152
          (chk 7 3 2 2 4 13 (p512 [
  0x223269b452b0d346e2e5065645d2b092ff17a9fc9a15561a68dc5d2b2be46d19469a76514fb9abe69d4c9591757d434aea6b2b248caca2bf6548e667baae7311,
  0x8f174a87b244b09329d58d7a4ac95dad7d4fd048f91b958732f682af8a745c53ae30323699a767b946a510653a26bd8c9452e42367ba353e69c0e4610abd45d9,
  0x1634646055d49e5608252c51a9922bdbeb2420ec92744c9924ea
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 22 (p512 [
  0x64c8c111395ce6ca1569d97b2b59e822548dc651397829d652d6361acb52f6771914d8ca3ed14ac68a37414f89504eacb2bacafa9f13f412265ca5f0784a2f27,
  0x3e9f0a52d6362f453e36a714a46d3f378ca268fb44899532328fccda246d13535538baac9b8a891f3747e369984f8c94a8a751a36da89cae2339103305a25ea5,
  0xe3ed2357d5741e562f5478996b4645395e53caf4ac6c60936539234cc0c8c858e9a99a0f19a98a746e2ebd14553e0623699d4d1748d7a45d33838a72d5f628e,
  0xc14538c108d9bd5e0a3050726e995ac444de227fc8e5629a00c9d4dd4ea52f6958c11769e9f07b91ad24de9299172525324fa8e3f032c646d3e91881d3d7a7da,
  0x3364f8fa4997a46cb92f4a7a2e9f8888d13b53c9326ca23ea7cbd04fa95239d9a25a8499a3232374da7a2f114266e13e4ee4711998254b991c460e147a4982a6,
  0xa6484aa15074647318283a3222c41d171f4650b1729e27ea61772df534fb063291a2e1a64cb04a545e3ed12b6538ab34d720c12953e37dbe6e5dca5afcae2333,
  0x8e9644cc9a2cac609a652ada2da60cdd41958c115163e9a60cad234292b2bac105a9a707306829bd2c55942445831b84c5c6097d292998b8acbed3745c8cc1d7,
  0x5659bc45412e488a944a91a84a65822ac1095a94337105acb4ca0a22409453ec139dbc6091a648a8a3f4d3044aa7e22858d941212c12954d2821470730613134,
  0x524a48c139c6c34cab8dc463ed110709960a0f572ae28e0e60c4e122ad3705399cb9145564dd134d0d2204a24151129d32c1282286d615e4dd16b3c454a082d6,
  0x1f7514654d2ba2569a83c7cada133711f29644a471b4260b4929a609050a6c653f678d8adad230612426bb052165e2baa4a274b446464dd53
          ]) (by decide +kernel))
         )
        )
        (br 129
         (chk 9 5 2 2 5 17 (p512 [
  0x7e3e9ca776306f25e3e9ca7687b4989214470bab0919b28a5a77194acf67f2568f91f4c94a9b598276371911b5aa343d8812758259a9423646b054244a7e9a8b,
  0x9173546368f88cc7d2bc9867a37470823d88d4ac7c226321ee3e9f53ca799e5ac9b51e3e34e57936085ca7c8caf4234bd528bd4d8b92353e25cbd26c9f5a96c2,
  0x7c9194a4a51b609a6504c12cda224652ad2bd13eb313ec1448afa46c15092326e545122952ac1112a4b52bead426ca523582a10bd91982b12564dd494dace3e9,
  0xa491b2c4b5af495a365f27e8225c8da8c832cc6091aa513626d2baeac46797249c8d959369f5094119e60a9c67a8ca6a82b314a588a75a5235e94959a6d6ba8c,
  0x4acad62e9a9b4c9ebe34d5fa4cac2c42fa8ca7a7ca78d8c13453609baee4d7d14659a576b949191a667969a6824b4ccf42ad431267a145892726beae42d632b3,
  0xd982b51728d50a7c50509938ff4d84dacc67d34ae56cb34dd4d136889a7930cf3458233d662c4cf4456a9514e679664fa2460cec28f2784a84da9187fa6eabc4,
  0x23239d892534514faa1cec58a856a525664ec8d126a560a6c5366e29b37a8a862f45e9a65a9f4b98d889304a69ff412474f9d8b5534b30495ea253629c3d8b64,
  0x7a33d1121e825287f20ca158867d9c67a9e60ac541a58a49071b3d87bafacca0969534c109d5a9826d312a6d254e18365504a517ab15985ca9551274c151cec2,
  0x14d3059e53d4553a6ea1d2c2c48f418c133ea22f937534cfa4852ad4c133d431b14264d0248d1b275822d4679724b982811dd6252c3d9023ba0ca8d254aa31
         ]) (by decide +kernel))
         (br 164
          (chk 8 4 3 2 5 14 (p512 [
  0x5465662349b92f918c9abb238fa32bd17a214fe8cacdee10a89cbd1984d444bcb5af3235ea5633d67295234dc48aa25895134e034f14ea88b5a7af2b34ae3739,
  0xada71b1724a91b3dc975a8cf44d195e8cf2af139595f464abd366e0bd42c65670914b215715a852ad267a1467c7d371014ca969b89f1fca742c8d7a0fe409568,
  0x858cacc4046985f6c632bd4acb391d2c5356942825e4fe05665e891b44b5aced28502d6a726f26d142d36322154b10a8fae4ad885266468faf49794547d47c9c,
  0x2c248c1c649721337b5e95dafc8c68c64af8
          ]) (by decide +kernel))
          (br 149
           (chk 8 5 3 3 5 18 (p512 [
  0x76892748d119d90952d394585aa9c5756c53a648da3e11b6094b27aca469514aada229182524d82894fb4c2ad5951c51edec7c254d93945918d3888a749e7343,
  0x73594fc9c60851dbcaf14a671f6365063e9191b23709564b3d04a29932376d4a91b48eb6892b617d67a0ae57a62d1f15c978fe8f91f5c9242d90997b1649ebf6,
  0x854091a953454d67937275822acb15ca84c9985acad36714e5ccee8259c579378dd94b3d355f9c8626d2abc250747d3b2c28d89323c7f0b31e4b5b39429b84a,
  0x85c0c6d5d23f45169aba224dd7c2e932b08b52e4449a24daf59e07f4a9ecd12be4ea34b1609932cb595996f12e5591b584934752c
           ]) (by decide +kernel))
           (chk 9 7 4 4 5 16 (p512 [
  0xb8812ac594ce7bd9e4eb33689b98259d452f26e5dd69a29671f182ad962599634dca529cab2c4b3b3c6c89855d452991ad226cab4a42cd2f80a531bb3c9d32d1,
  0xa6a3ea24dc9b8d8c116a60cbe4ea508da265b47ec28891b49e6e49c25e13535756aab25e26cab8d855c9d1b3388123693a9c9342ac4a5a5254c4d8fe858d8f74,
  0x93b655ee4df272329a5991e67daf164dc26d6bc5a77193ed45afd9e4e24e3dd274bad4938c156caec8d361237b96793a373753af4918492f46097a4652e4da04,
  0x53b2cc9dca4b960e1447d66bcda455a8259821cdcb30c1399740a78dc8d4539a153e1831926d9e1695299f194796933c7dd349d9f6b989b4ee368326e94aa269,
  0x4a8a962e5017b9452a29bc06bb234195922d6925f5359c9ba323fd37ae9235cecf511193fcd3aeac2a2d2c26d2f8cc26be62cab52c9494e55a84a8a533b0fb28,
  0x1a5e8fd4497c25ee34c9b29cb38d8d32a22a2a2c8e32979535463ef708b3dc31acc9b8c94d69c6c820cf16dee899834b28c849f647c6c898c12ce362a71b7bca,
  0xfece5956ab987fddd5ba89a6327518f9630b9ce6ee67c648fa02adb4e9e5bccf2035b7d8b333e831b2324a972546b689c24608c11567fe155b7bcdc22d5359c9,
  0x599835d2ae223045995689a8c7d4b4e43
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 130
      (br 70
       (br 69
        (chk 9 4 3 2 5 14 (p512 [
  0x6d1147d725ea7c4fa8e6e27294ad47fa7c3492a6d2652e51c7b27c53e6e4192ac13344651f0fa94a05a2b52963da529c93ab90f630aba126d12e4c595c454b03,
  0xfa9ca5c5ec1e229f23e50d0b5a89f1729317a8da9c6f958a70b58ca172b9c86d314509465f0ff205114fae48fa72832825ca5582182498decf19ea73d8bd1194,
  0x4d8fa5ca94304ab2e632948c11cc6099f4b5069a66b44bd8d85ccac932f42bd72629421ff1b28da25eb042d47d8ca5e122f51f257090814acaf8d972a51ee174,
  0x44c62a64bd84a723046d2f45ec2c6094a9b8d8b7c6d092baa0a9a9ccac8fa36bd88a54505a25e87f8ae4bb447fae4c51febd8c8a2caca2c661613626d827fa04,
  0x636cf0d34b9474ac949725aa9636ab15699068c6d37405361264dbdc2452f578813fd4f1b26f1f6788547d110cf306967ba2688c252e47c5cc460ebd0a58fa96,
  0x204b931529444318f62d5464d99b1b05ca5d6a2d45cbdca384a168f85aa8ca72e
        ]) (by decide +kernel))
        (br 74
         (chk 9 4 2 2 4 16 (p512 [
  0x7ccf94c2eda213414e4c55e8ff50545a68c129aa72f49f2e63793e3aa6e362d4bd07a5e96ac52e6222d485892264ea28d435d0992f8c12e4ea509475ed063f03,
  0x446d5252e132c52e5235244ba46304b5a2a92d112ebca92bd7d92728c5197ac11563057a890d12f55651a5e26444b149e9b0913934d5f918c14a4cf858a2852a,
  0x5aa8b1b9c8418f64dc1d23202c113b1575393a46f710160a471b88af45768a948a33d8da52d4326e85d05452ba85a64b12f58246d4b5254524660a22bd448af3,
  0xa5599f6b3fe734d8d8c50c162d353913e34556b928238a6e49d694e69b1b88cac2e6d6a38b9248cf8d92746d3226c9f608a716aa392658cc189a47270cf304aa,
  0xc6c5ca722652991a9a5b5418f8af182b12ac6297249dac60d1ca11025c8c1a3c7c60860c2d65aec4c50955a6a27399387328a26dfea38fb410c1939fea5856d4,
  0xab6d147da16b08c18983ececa18f90719f13b689351ca9972a3c7c3a94226547b6c4e821465b1c54d5b480a6c5192eab88c9ca2a82a48a32ae2649c93c454ba6,
  0x4a48891f69a864469
         ]) (by decide +kernel))
         (br 129
          (chk 9 4 2 2 4 16 (p512 [
  0x72474915d722e4a71a253a94bd62884a16b928c51a9c5cac54223c792924b8fa12e3cc253e68ae45c8faa5182b11a240962a314aa699e3d94633c7b4ba9e3293,
  0x8519d4a6b33c528d71f4186892eff27c12e51bfc9f9dc645ea52a09631f4d867ad4c50fe870f2710c5408a136a746797a5ca5cf6a71825287f23d62a489f344a,
  0x3263aa8c7b67ad4c52e4bd8ca3c48d9e528be5c8b12954d1eeb5958b92d63e2d45f368a34ca5c48c760beb9264c53588d8d65a92eb1264c55192314a2b17a368,
  0x216289463e94a832863ea6e32508b51f51f5ca7c2dac17f946678b54f8735c860929529329b33c5aa7cb98fa1c938a4a95364c97a27cbd628a3509721462a8f6,
  0x304609124cad4a104d20d825aa9494a9e49cc53f88d8e2cf2963233ca528f4116252983298f889284155422499a20d826716a7f40a8c445396094a5e8b58f87d,
  0x2f4ff
          ]) (by decide +kernel))
          (br 79
           (chk 9 4 2 2 5 16 (p512 [
  0x8bfc3044a6f5e8a499a5c857a8cd3146565ec8c4d95e51a2451a5cfa2bca2c8d2728311285491416294267a465151168a92fb0b6398756897a5395e51c652709,
  0x7d231564788f9dc9c0ff9db448960a471b88af47faba48e8a34e22286ff5bd271bc5c96a818c92325c91b4c512864099a9b2862e6831111e44a8e56085306328,
  0x69d146998b3b918c11833718aa72e42ad72af2821736547e9a66c6e232b256808098c8f72ac831fc9714e2d52b8dce5fea091903e9ca3266caca094ef74989bc,
  0x946a58c87f982d12e4af8f8a115e3698a4d9571929e4c82b95e55ae4c58c84ba0e3995eb928ca7a0e864e3ecb51f45189b28d12ff1a651a9636304d12d4c5286,
  0x8a7576832728a2d4a32acb92a6a4d363266949a0c6c5ee764d9672ba6296c9491e39a6c9192eab938cd53494a4f538dc449c851956ff06b524575c95e931724d,
  0xd4dc6448d2f42eba42e0f2904dad4a5ae99a5c95b13651e66a31f2467b9a68f923336ce47ea62e4a720c9b25e9bc8cab05b1ac9e2e4e62952e55d9c4d957538c,
  0x91897a4685ae5265195
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 17 (p512 [
  0x36a791a4e13c9b83b16723ecd128a919458ca02b51ee609192e65691abc9ca46a72724ae46ab13768919a8a72264b1344b529c8094e9b15eab9394184a5e22bd,
  0x33238d8a7083d3cfa2474b53c64859562d657a6cab4ee32216cf41d722bcf73056919e83ae65691c9c4048f4dd2b5a87b256c148d5e5592300f514ed4f1b2262,
  0xa4a14c116195840d848556e262444495ec18c98b411a27d89ba56c10f732a163215f474be27458484cd044790a16cfb2566f3db3c2029b8ca8ac10596c242d26,
  0xa142a36167982918a719e60a832b545260f6af24d061068094f5318291cdd361611c95f20eae4af42cf1a3071365a8de1cda523a288548d57278c8a5d249116d,
  0x947cad462d4b916d33511958cd3bc252eab085124c11834715e4b98293101344856793260c4c4d9560d449264c1a3c7e4e4ad37313455444d9a2c12a2a298283,
  0xad25291b41a743a38a3899433b8cd49ac612971454a5531ee88d748dac54653a64979a624ed318a3bc6e4608fc9da684d351246c915290949c52d4c508b52f88,
  0xa59d2ba59272458b4d8da9c679430f65a98251b3c5a9823050aa52e6325143ba94918f90709e3ba96224ec9b4dc69cac5a98269973070cd589b64e48c5ac645,
  0x83c4467a4e52a6c52a4d62629728f1ee5350906742ae646106851752944424c9b7b8d31fe2294c9d4a19c932564dc9d9e05751b3ca514a5897247c678f79b405,
  0x304a4a94c513633ca523323a487f41ac6360bf9b22695ad45a951a2a5217e22b184a8c95836c651152a12212a35898a5ca4c2f94920d4a524894d947106a541c,
  0x111102399ff2333c428a89674ad0af77fa94a98b5428a6d4442cee8a2c5510ce3f8a533e8a811416788152cdc18d07a9ca64e
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 69
        (br 79
         (chk 9 4 2 2 4 16 (p512 [
  0xf106cf28d3a273114a49ba52294fa49c649b8a594c7d8a33495c449313a41a1662a9441b045e93a975c91f23ecf1826791f33e9a6d19ecd2e4678715c9f54303,
  0x789d2e41bd3ab6cacd16091b2e519121215a2c15e88ca534b1724e9a2710732e5ee7d98c97b4d2f090889f59e608c119e49a24971f57a4446120453a24c15281,
  0xcf42c9c99e7f0de629572b4e945244cf09ea51773054a850de53a3e2148f5299e9b1374e49e309fd0b3157b1b1fe4e99a335129b8464731fc8540a22b5136cd6,
  0x4287d9f55111195b14cd0a70b3d83990b4d136cd678215a2b518a6d60860a141656a7d4a4cd0cd1f56a42d7260c842156a609366698b2b07d5a8c5959b54a2e4,
  0xc2947d5eb4d2e1a26793c85106c12ac2749e30ae468b35461f441ccd5a97b0b126be8ff1919a42d7255c04949722643514c5d66a8467982a557c84688b928d9a,
  0x511e42c1d7a0f6854e4612e54a2f4b533c834e95646497a962d49d404e640672c10b58c85630982a5698359025c92655c64205593fd6a429567117a5c8b538bd,
  0x702e5feb53e98a5a4cf41d7a17a4bbfc5a97a7f94b459585c98b2b9c8d1314b6b3e6f1909d5757266939508b919a5c9f5a32926e23f3b4dda31129a33c7b428b,
  0x20ed12f49
         ]) (by decide +kernel))
         (br 85
          (chk 8 5 3 3 5 14 (p512 [
  0x3344b93eca1a16699732b25e859f739a694d598b4ae5011666986d2f56a528714ec644a8bd11f458cc2dee31a42c648c9a6d113a5ea54689f74d2327bace1297,
  0xcd859a7399091b0b56999a5cc84ac8cd90972d195d3417a4ea3f192782a8daa505e37af49d2cea48b95250a47e522934f9ca6f0b8dacc8c8c94a8d347d0b5c95,
  0x23e889198da92bd34468895ce57a232bd7b8a4cacb5344fb13a0f797af49d28ccf190ced3908cd276877712f668e622612554cd42c51b4cd12e45c8
          ]) (by decide +kernel))
          (br 87
           (chk 8 4 3 2 4 17 (p512 [
  0xdad46688f5eae4409924ca84c5978aa98b2b94c2442cc522636609720c70747825d7a8f1954a3144b9f4ea1c47d175294988d8e7494c8a514b1b23c992ccda95,
  0x1280b057a282a4a565eb344657a6690185ce566305321212f67230c6490a930b14ec552c6c1571ee8a47a5d4f5e8cd11ebd5c890b3542628c146c8f0bd4794b8,
  0xb5508216a138a04750f61a1a19c54ebd5c82e60ebd4a5262d436c0532147192023ed14404c98583dd7b19278c24ad9a8f2172952c8426d9a648911fd0b26c329,
  0x54c73a78158e72ba2c645c85c93c5ea5e325255f20c978facd110fa838711f4a0c1e8a25d1e0f34523d120cf38912811928f5a8b519f458085d3ec949f6cf252,
  0x4bd1e
           ]) (by decide +kernel))
           (br 89
            (chk 9 4 3 2 4 17 (p512 [
  0x6b249909e388ee42b3c4850319a36d866e878d8888e2cd264c293a2949d2f6562563f0337a6c859198489321dee2f4c9278f721c998f864c2c9b9378fc0cde97,
  0x646099e66c04538cd2d4bd40d26722f421ca3529950115c9129c5e8f66085380a748da024ea549e7f14a2959a4097a4c8812750a33e72464a52f42dc7e0617a6,
  0x4f978a52f4cd233033791c14329445ee90885cac5e90b2047b529261dd3a9b87d27547190ee528cf3d851a0a8446e925ea56062172b44ca78837b9462f4cf81c,
  0x339394a4519ef374384ea84ee41c339d47b0f264a1c9e42c64a04bd24c276322087ba48da5b2f89d254326165ec0cde2745f1bd32710a697a85286cd172668ca,
  0xc4065e9bc6c3e47d4f4dc2159ef746d0633495274c92645a9a26692b0337881a6e6719e8729e47d394ed3781a36832926890a274cd819bcab0b03e102832545b,
  0x28ca51949d11b4de9a5857a1753a37c0c0ad45678c9194832785937ce417cb6418de8505721c676787721ca4933372791f4d
            ]) (by decide +kernel))
            (chk 9 5 3 3 7 17 (p512 [
  0xeca52760668c642e45d23e428192f64b4c498f63dd69304c6bd538bbb44295fe4e90eb52844793b7f8c12f6562d4bd8fc0c1bd7ad31a664860af4c667a9d3697,
  0x304691ee4281c7c81a423d83da232140cfad1252fb5c9490c63da06b93251e11c4b4183e91f4aeba7d8db214a52aa5698c91927b24c529262747b29493326961,
  0xa5202b505c903497bcac5a98241a842f4b91724acadee6385828a74a1a128583ea431950c957b83da3e949f495a166d27606b5389691fe0f6949194adef2140c,
  0xe067baf48c98a484bd7d861215ee48606a53da9c284379431918d7252862c0c6112197ae4cd5190319e1a54b19192d33154e9312b5a9721732b8189ba9280972,
  0xe5f06da6830b4c9b9092a0652e91ef70c2693189b67cbd4a28450a325aa13211464d9a281b3c2e64219a950e27440e569d92b466734d095d2cfb8cb3c3ed8211,
  0x910251da6629ec466429d5ca8c648894045b47d8cb3d6a628734e432a6c84a8a4186918c834d8453fb04c52561c420c649560c0cf75e91b136319e43090a8199,
  0x92cd1a27d2ba80a7480a664234c994a867b4420d9e7d3249d14a9b3160629501254c514a5098a2949b1c60613e029d6086311f90b4cc50be4789518467314c66,
  0x2a524619790134c0988eb57b8c129e5aaf49d16acd2b280982858d81e6335352460a0c950f24a63e8c96a6981a9481899133035a9eea107d33d0a66833c644d9,
  0xc91a4994e50917a42c6c8c9924cc0c4ea1c5e8cd215ef072424a9834d1
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 156
         (br 164
          (chk 8 3 2 2 4 15 (p512 [
  0x6a796a172ff57cd353e570317234cf7a7aee9d83eae4d33345c99254d7d46cff69a56424648da0e95ad45c94667aaa7ba9d6633ca532491142c526e7fcae074d,
  0xc648e764654ab51ee2bcb54ee324ee86a7232b95e850d6a7dabca346d9b212362bcc3a6f1b5a8aac647b9627f5381337d59e8af7ae89b46d9a06aaec669eb313,
  0xa9b93b46485a268cd1d2f4dd6a48d134c95b33c8cb253753c6c3fca14eca198a9991a9e336372b05ab24b91724ca7cfa103453fc296772b4dd0123260545466,
  0xa74dcab41c5ad4f19232a2b
          ]) (by decide +kernel))
          (br 98
           (chk 7 4 2 1 4 14 (p512 [
  0x3d1122353142859ef379394f256369fa688dad47d66cac9d82454324d4ea53069e0fa9f5356a2b78d574c126e23d475f1614a67650a7ca78a129d679bd365703,
  0x11926415701a7ddd3744c136af2649f93c1c1b6375b2768c95317252af288a26aac1cb3a329db064e13a2f6ce50e36361b49d2ac2864e9dde4ac8a56
           ]) (by decide +kernel))
           (br 129
            (chk 7 3 2 1 4 14 (p512 [
  0xeecaa72e4fa34c609a6bd192baa8ab2a7686b50c2938ffb289d2f5573dcbe9d89f5054f30247d966e85853a5c27ca54ead57242cb12b24669eafd7485d35432b,
  0xf4cf5393e3025ea8aa719e7d0ee4fae49a46c6f1f4b15351e9d17a6797224caeac40fb1ba7aba7b0d63da9eae8c29f53a943897246d0b17aae93b3732e2f8bd4,
  0x27c975c9f4589120fa44d4506158ae6088327c5723d0aa71233070247cdc2
            ]) (by decide +kernel))
            (br 89
             (chk 8 4 2 2 4 15 (p512 [
  0x3a1e89e6f25d5eb90b14e94a6695d53632558f728cc12ac7b2bd72a19385157aa6bdc48def4357e964dcb7d3d4515653e6e54d4e2bcab5c8cd2954d50c9e372b,
  0xca5a37375a84ea6e7ba3646d83014c8c8a6e5385e98e8f19a0c84ac8a1a784328d43539325047b99260cdcafa76b29567ba9c28d3e678b51bd2a3d817a5bae9,
  0x2812164ba7637ae44baaca38cf226afb5913406825169f1b1ee89a372f16342e4e97a97371124ecab1829d5763226c08af249ebb191375b24ea592752d4a94d,
  0x44d012c63dc951ee
             ]) (by decide +kernel))
             (chk 9 5 3 2 5 17 (p512 [
  0x6f674ee565e99114b5d1732b2f47fa3d6a20cab0ff47941aad94398fe7b53a76325647d0a58caab4d10157a36cd0fa334a712aaf306aa42d5d8c9198dcad429f,
  0x1ca9a42a8a7660d049190655a9c41d7a41dfe30280c86460fabd3050a60502b50fa18269bec5cd74bd908bd4dd3b9595d1827f11ed353a945294125d5d5c99e2,
  0x5e96a274aba1abccd9090726e405123ba0f212b28daba3049746cabaacac13d3aa094d33656a794f5e96b0b0fb2ac7bc2c2d5f67190893aaa55c84f795d0d724,
  0xa029d2ab4d2ba5748dd345799f0b14f49ebb43aacad42952164e9562de858a74f5063697841e4e8d9a62467faf536b512a5aa8c5e9f6a6a944ed3644a9c5eaac,
  0xa34a745ea9423d6aab0a75e9435aabe42162fb2d44195f1b4a5232820cafb41e4253cb503e3eeaf5595c9caaa86a096a1f5619594f33c975ec2d72324809b4aa,
  0xb5787ba3690abc6992134d2b5a55e56d566fa08f715e2bd41908838dc643da3646c97b4a472753ae44b89b5394a55a5e294a733e3626ca18bdaa91ea728d4d0a,
  0x1d1b656f705953a4ad5f795764e7bc842bef25ad4f57def4b28a075515299e90a571b5394744d6b1071b4dc4ded688cac9b8fb210655de8a3eb02a7a0c6441d2,
  0xac4e8a1abc9b8289c4fa9b07d4da256a26e9b247432254e2d5572115e9595159c3e94b210fa46e261f66f6511225c9b3ed156a544c9ced7b2ac9d8c12c6cb2b0,
  0x23e229b226a708325eaaa50ff41ae619e4ec9d4e69c6ca7cbc52a5e93a
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 160
          (br 166
           (chk 8 3 2 2 5 17 (p512 [
  0x210b68c9c9bc66062e45c9fe5d1f6cd05d305722e5fe9d90a4c628f64b89f23e8886f689434fc9d1b958b53344aedaaac444ba4e423dc46d518fdac4dc4566ab,
  0x60a54b568c9cd315d93a8b19404bb112329583ecad3b8d8b3c9c59d3b9399b2b88b1458a228c99a3149bac3110d32bd9f4fc2e56444cd29e8c9fea5cadeea4a1,
  0xb39b8b3959bc5d09728c9b9589d1816889794f194ac9741cfa4ead44b93ab93353eff172588a2c6468d843453e589d56a26e41ac427c558fae50166829d1f958,
  0x12ad150d071a33718219d66818cd51cac23ea12aa856692a2d4b33eac48c9a2838
           ]) (by decide +kernel))
           (br 89
            (chk 9 4 3 2 6 20 (p512 [
  0x6c855e9323646d2b0fa122f501344b53e92b4ec3da568146d9a19a5e937a1b44953f893a065b63646d56d1255360d120657e2e4e31727959672a76d9baf63311,
  0x189f25e4f98c48616cd2752e44d0b4a44ea6f2b0be4ac8490a0c8492a3e860c9d4252d06f70f72da5c9b92a2f633033f885b1260c9c4ec6442697491724b92a6,
  0x8619b1b2ac49c9aa104baf5025584f956cd275431f41c67a5449ea6a4c0537591565ac7721d9e49c832f8632b25b4f85b17ccf26c9493a6f1826798533d3b198,
  0x50d4f47d574707f8f9ee5792140e7646d039b84a9a36119a63304bd0cd2f4ab688cf5cd745e9a22f4c6a79381fd7a66b46a21ec634dd0b24e90cec8fb16a9cae,
  0xcba2a2bd284cd20e3b0b949d1b5e8771fc91589f4b4a0e67b16a99039bd0ca493746d4914d7b01428b5254b112e2396a853045d4385796729a12bd275325243b,
  0xa60ac41ee9b4663eab136274bd3f8bd33449c5b408ea3f85b1bd7a58926c21a23c84ba192abd60858a6c328cd28a9d2484958d84c1518aeacea290bba9837114,
  0xbccd15f93a8a2be365d16793a366f9594524e5b2931b58e6e23ec5c9c466931b9daf40c64da0437a3f1b5e93a99236949328717a28d0924884a6e9394ef72750,
  0x670832544eaeaa324895a92cd42a044b9362551950e0620c9752ea62
            ]) (by decide +kernel))
            (br 129
             (chk 7 3 2 2 4 13 (p512 [
  0xd3347f51864d7ac14dc7c4f88ca128fb3d6a1ed0b31633c9b516cf2b2333b5e869ae420c64b5aa23a9431f4ea5c5e97247cb92851242c9b23e575658caf58337,
  0xe84254e48c9d7ac117a4c8a714e9328c5391951ad45e9bd9e608cf10b67ae55b4e85393a13ab53354649b3c3bb05432b112256b92f6b234c94d444ea854e2549,
  0x1ec2493b2948490927a
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 20 (p512 [
  0x3a774908350d8319326ada0e4ae3212453aaab8d9d7225d5633d5b9b95b9da4d7a30460a849f2f43068e5c8931f53f194e92b2851123652c5aa25a25cd6d9b21,
  0x568dca69749222215112c56a5b4ada0e6f11e9ba37110b547a6e9706f3991e9b13626d1b8fa9c41aac69a1627cab24883c44c1b4d0bb3a76b92de9b95d17d67a,
  0x3dd1b2f68a1ee8db46221a25c9432746d0acf1364f90b26d9e47d2b2bcbd7b8bd84a5cfa951135e93e2f427c952f6da66b3d698d88dbfc2f632628cd3def32b2,
  0x98b54e368492488a2644d01a9885ab28498b2718b1195a5f67316ab90b47e0e6091155dee8dced7a2169f2172b0bdb1d4c9d13e16e564e9575ebdc958bd249ee,
  0xa8892b6850a1f6959cd6354d712ceb1d744da571960c9c669571b9baf460849306aa1270b34e8a3145c98b55ae87b927445732b041ccfc5b445ae3e88aaf5393,
  0x9c7bb368a424d346696b919a3353b1b11352e0ec59589d4ac809a2ab8a5e2ca9d5e0e20ca727583272b31b9d9272b6898be26d9b2b54567978afb051147cab2c,
  0x14c12aece405855541bc9b67b34c1156b5a86aca2680d9c85ac6ae969a2d46a61452fa2655c9c15a2217d5f60c646996d5942277927526cf0d3b3c1e4e49cbad,
  0xfeacd2c19a4eb3d02b88c560c6c5a91f08f589565cc9d2e13e4ba4e27c872c50a2e90722285b3cb111167c9ebab517258b34fad12a210669ad253ae47d936b4d,
  0x574ff47d5919a33622ac8b5508c11f53729d8b2724e3eb4c8c9
             ]) (by decide +kernel))
            )
           )
          )
          (br 155
           (br 79
            (chk 9 4 2 2 7 16 (p512 [
  0xcc9ec2304b112356d7a6f285224044490abd1cd569b1274669a948513e85a93a54440d3582478b551c6606247495e91923c994a48891993a4c28a8c91aae56c5,
  0x3aacb6a162860647d0b8d91b1fe7f1ce325741ce431f5250b4642d8e72b17a256cd5092b030e6818cd40eda859038cc6c53656668cd8f866c86024a5424ad3b8,
  0x30fb90a8a4ca3684cac7dca64e34509236889fe1726b3fc8dcad4a7d07d4056a84a7632a30f79481daf54d276324268603c9719a95d345eac28c8cd2f5a3239,
  0x2e54f29d498185b25c2e52e47af4a7a7632091af54f7d993536572714b5ec6494a324bc2ce62232713a4ad0b5ec6485c0458becfe9316a4e99a08927aaf2154d,
  0xc3fbed1f448ff0fb3b42c68a92b6c6c52d03a68fa1fc978594d8da949097267a7490982889031cca4a131b2769742ec2bd8ca0c213279594e24f0b344959c52e,
  0x629f0354e22246a6c0c52d2c81cee4e40d0b52d2f19081294aeb3d5344632243590858ca951193cac909272225b42da2a7890a374b1214a5a3277d91b42e3e53,
  0xfe449a3273dd1b29b112a648636ad9038592b1f0a5a590a21e0
            ]) (by decide +kernel))
            (br 98
             (chk 6 3 2 1 3 13 (p512 [
  0x49c5752752c64992a684ca4304a54d8a515d52a9ca38cc0c296528c9921924c8ae85c0cf72331b223274d8992e44ca5ea74991114a44b45572b23691a22bd
             ]) (by decide +kernel))
             (br 85
              (chk 6 3 1 1 3 10 (p512 [
  0x3dd21136ff0d18ccbc528ed27236a48997b885bdc4b8bd8ca86b9978f7a7acc908a6c65eeab88fd34bd23e4f530b38c9361f69b8da96464b393cac95a32a3
              ]) (by decide +kernel))
              (br 81
               (chk 7 3 2 2 5 12 (p512 [
  0xea31b668c12125aacd014ea6c5a93a9516a47d09a98cf162a50ac54cb95299e83264fa40d2b28495a0765243532472966859c6459a132b2322cd62a9c853b27,
  0x630d6b32b70304d5a868b3c54c46d6b2b68966a53e8c12126794ab34ec6416259b454a4242863e84c0d631424
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 18 (p512 [
  0x5d0e5e0be8cbdc59a5e2f51e9b858bd2467ba4f2b2064ac53562d142c4da170993868ac622b333cfe2743fac459cbc5894b0cac2982b15e93b1925e4cc2d2e93,
  0xbd8cac4a123233da288895276124cacc525924c94e5084ec65631b48a6c466067b9725e868932b329cc134860c645f23c6091e9b2cd6214a4ecac33e5659a6ca,
  0xaaa848ca8a85c04a2a421fd0b7d8c133d4d46d0b8f8a9c86022744eea2a2af4485455ea9a6717a8f17a4e94ac18c92b4ec3463f295348496b1950d864e2069d0,
  0x264c66a6162d1324c130a86061668f9f7214444ac6f20da2335436d42c2d58519ca53048f8194d17a6496680d1d0a33d3b198d95d3356d17a67aa6528bd58c64,
  0x5212cece56c344b6cf958b6c450b2bea8b1685c7c3e99248434c8cb35e87d0d25891f47528c92c2a6902a3d4d3b190c12f50b2531f68a54649825658b8f92918,
  0x32967da068d88dc05662027dd852f2110b8dd24448b54e9652368953860d2d0b4bc657a52cf723649d1b5e8c6a740d1e830bd4ba8e47ce633d1947d11598cf34,
  0x9da23e85363229b191cdb452a45424c8b133c359f611c7f0ce7d58a954e2647f0d1259f6a71f6cf4b85714f5890260932b333d3a3ecd12124ea9e32acd2a4250,
  0x3a49fc8c8a3a47213490985919978d15bc465ef2f1a31f5883192d92972063590b1949d4ba642861690921534cd8d8a544606344c92652e8711222491172851,
  0x5e8cf3042f4cf328fb194e89d2845a8de41119509214ed7c6d428a728485a9435942688b68144893cacc133d2a217272427ba7467c6e0210a66a04bf8cf42c6d,
  0x1010f29d25481a5e6f19a
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 157
            (br 141
             (chk 7 4 3 2 4 14 (p512 [
  0x84fab3ab2d15ae8abd14e518fe16aa54785a9f53e2aaa69f69f0323e2cc1d5a2b51a38ca172129e7fc0e9a4bd474a59a2dab5b1242c657b49146a499a2bd7b13,
  0x7c9b8cd34cd1458f8628b924e7f28d4a58d363233653530b33056a335a234d7210b4d25e578a52750ab31455293a2d51fa6a7e33211825f56b53c59da3558c84,
  0x40421653a
             ]) (by decide +kernel))
             (br 89
              (chk 7 3 2 2 5 12 (p512 [
  0xf9a3191830794c9c8fa464c8b3ca51916a57d192bd7294c843f92113268a5e3e5becf539392759e076314f29a5e65f21102a699751d6a57d2f53c9e3294a274b,
  0x1fd110b9276bea7c652911958a169790b1fcaf07250a8ea640ca747c6f23e8594eaf30572287012d65a8fb194e8aeb444
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 17 (p512 [
  0x32d1223215c90747af429ab99094d3047dacab91fe3210c4eb4cf753cae4e55c2d61693a236f57ca1bfd4f09d9389398b4d2f45364f435a9491732ba7c66069f,
  0x4e9725325f1926d6a34d777dabc8c9a25356a5c91f66a8e4248ccd23f4d23e47cfa7dca41f69a62c64538fe4ca0227468d363e14b4d2a23ea76332117d486322,
  0x2e6bb1f688b919ab6b44669835194a96222309ec931068895da19fc49c2c5aa229b23e959f6a48bd48cc24047faf52ed32474b25e3fc931fc8334d2e8fc64808,
  0x5369e2e48c88ca93217f96794967a2a6c17a49d956f7faeec7919a784bbfd6f58a9c8ca2217321446b65169a17a9b58a3c7f89916ab13e99a485194ea8e57030,
  0x51e53a9b16248d4d80891af54d2e4fba48bd304b98fabd2b2114a17a58bfd294d94607f7fa6c68a8c4baf56a51ca6ace94ad2a1a46ff53862d351e2aabd2e549,
  0xd6c3ec7dd6c9d48c93a9d2e57ae57a1ec58bec9d0ca47893d0cf635a9c5296a34cfa4e932a317234ca353a4c588c110a4bbfc653685b23e80b4d5714e815e8b,
  0x6c528da66d3466c8d62246b11f48f4c8a726cb090b1914e4db4416f5a9f7458ca5626c93688a9de4fb4055d346eec12ee1a52b7f9514053b2323e9592b478d38,
  0x8fea528aaac46a6d18c91f41c3e99b670cd8fa335394c9c24ea35c9fe2168f12f2569724da6b93e842a6c972168f1fec1368a36694926ccd20c6d12b23d6a66d,
  0x14941cbd034cc7a6ebb1f688b92bab6b46534552c47c60ad353688b91638f91f41d62d1a682d6a379585552a64b88160cac59d6229cb2cad7208369
              ]) (by decide +kernel))
             )
            )
            (br 151
             (br 89
              (chk 8 5 3 3 5 16 (p512 [
  0x9232425194b95e4851953d0e974924ea4883b3466a4e5b1278cd2c2d59a4eaadee2334b0bacd49d5e3352711c93d2d46136d1081668fab50da9524284a752f29,
  0x143174faaa9b19a585e93aa686728d0b19516372b242a9a32485190570b56d725b509465555591f06f48cfaaac64409569b212cd8d829a5d1b19d5b5555eabb1,
  0x9929d0915eada16b912f532ea4ca3eaba1c84859072ad0baaa3e16d8db4495575074d8a715e3c94f01156d1a18d184d1484a8a5144725c90a325ba1909515365,
  0x52d43a995627cab1ee4894655a969a28c3392ebdaab448d8b9464a747eba2761216a55572ae91b53c655b12f1f41e8e0df0729ca8c04a884cc1eba84abca3a58,
  0x52d5d5554f50c
              ]) (by decide +kernel))
              (br 148
               (chk 7 3 2 2 5 11 (p512 [
  0xa9512b464fa17262cad3a668b5334aaa4e68ae68a4852b0cfb08beadb342a98a8ca76869f067dbd4f7ba363fc57a967d09b1464dad4faf7ae9212b6d13159b49,
  0xdb347d244c524e5889b3159aa314ac109b19e711744da4293d74fa2949b66895b3556b50af49a9652c5897262d54909a22bd4a3ed9e2bcb94bdb4fa182b93153,
  0x4
               ]) (by decide +kernel))
               (br 162
                (chk 7 3 2 2 4 14 (p512 [
  0x29190149cd35a89f538a5688a749d621e460dcd8f24e699a253a4c698fb93956a548e86b916a34d0b5e94b48e9e34e865749198259d362e616bd2765642e2709,
  0x567db4d5147c9199e9b5e91b49d9a2f4cd2145ea4d23a18d346d82d108db44c95a95324667a6c91d0c839a68d92341d1234d1b52a557a3454366d24a4869caf4,
  0x19a4ead449e86fb192a6a548f872255622
                ]) (by decide +kernel))
                (br 144
                 (chk 9 5 3 3 6 15 (p512 [
  0x194a2bd1949d2669ae6960afb09730b2334b1ee4ca1293296d317a6892a9bb18d349c66b449f1555f4b993c8c6985cb469a1de46a556ca6a465b60295d2d5743,
  0xd37f8858d9f47520259d6a679b49d4da544e97a576562e47126eda2549f1015c89f4ea4c4e94da9a6e4e5ecca85cdeedabed757749da615e4b9a62a3274ed849,
  0xbd12e39d34959ee58547308a329cafa5907398a527cc94b9f442cfb536baa593e1d56795a4da634468a0eae9f63469a3468f55939012362bd2680d2433192292,
  0x1f6a5a92a752855d547d0fb5755142c99aa8fa7134c448fa1f4935ca034d4e9010a383c9d2b47c9b2134966a7c1ef7d4fa1222468d34a53ed562acaf49825f36,
  0x251ae4fa101919ecff202ab1a65c99e47a4c7f8ff8399e1a6ff404ab9189b585265cd257a2e493bed1b4045caba858bd2a8d169d2c5a91b5e97234cb92c5ff49,
  0x8c046991e55a36214d37f92333e13494d95b1366994aff2029d1a234eb6ab19eada0e34c77a58aa99a81a4ae526bd1f636aba2db4d16d52dfe1ed1ed10e6aea9,
  0xdb344484ec654e2752e112a72da975c87349c630e6a7127a3a5d1e274b90a215f83264b1a4a8e97698a4c655134ca4a9669d6c3454b8ca92339a723559190f76,
  0xab2c4ce28d34519f41a64d9f51e0bb4d5580d3c9a8cfa695c91b1724d9f5621346d46d82a515551a160675ac6d274
                 ]) (by decide +kernel))
                 (chk 8 4 3 2 4 11 (p512 [
  0x585fc9961a8d2e92bd16a628a5d355d0a38d92ea5314fa0ea5096aff13a5969b1b2bb09958a4aa7512462eac260c2448e931b5e94311b25e9aae907a9b464e9f,
  0x8c808e29b3ead47b9828d8c1286a5acb69a9893aba4917d5115349f26a8d2cbeaa343aa8cf2d453dbc48e36a8a14678d384d7458449b3ce6af17121612972125,
  0xae8fa49953a884d94658a974d8d8c1055dbebb4d162608fb5193a9448d49a185191ea533c870ab46c9a629b69a3dca4abaa9a
                 ]) (by decide +kernel))
                )
               )
              )
             )
             (br 148
              (chk 9 4 2 2 4 15 (p512 [
  0x59a652caf34d4a1927d2956a628579f490dd45996a99246a8a4252ac68e6dae94716a40cf768d0c908918f96d9587baa24cc7d6d68a6cb92362965689b159b49,
  0x6abec65674319e649a9164b1326eac48c9302cf1364bacd2a2bd1b40d4a2eacf236a525572628b31670b2bc58966a52e47ba425b5216254b95a8ab528ec50af8,
  0x2650981884ae6438d4e889873a9a06d10f740cd15ccac56d074ada284c859a257092654f24e4b87f25c89906812ad9ad121628b033dd278fa261ef4552e56b91,
  0x6ba9d8c895a071910393a168ca74cd0a5888e24459b6d5cd14588b0aeab540da2212bad85112b6679c57249d07629031074fa063bae4c54642e5197b825572b5,
  0x455c4d4f938b5206b087d5ad74959829d8c9031a2712550746536b324e24f134aeda5a8a52c43ee4e4da576d3e8b329caf3245445dba881b1311606bab52061f,
  0x51191f6ba66a95622e51912b56eba3ba127b16b8fd4c8cac53b0316a628a131469ac47649890a06a9c9caea1293db4fa34cc54aca790393d553a95236a58d12c,
  0x29835314ab118a8f972839212ad27b792b49b3441d9a49d1914a9b5a98a465727d04a2d4c5264fa6682516a628cfb69f44db34f649caead71fa98b90cf3e99ab,
  0x94939ee6
              ]) (by decide +kernel))
              (br 149
               (br 161
                (chk 8 3 2 2 5 15 (p512 [
  0x72de93a3e4bc0e8a0aeb794f57d6f5ca931948696b31a6578699675d29a59cc52854f278c847d5f772cd2724ebdd3642484b35a52717268d368a24f195be96ab,
  0x32ae826c650ba6ae45969aac9a2a72a684db6ce2759b4520625c855bc8c8e303908a6a436125e4e534b529c5c94f214eaa62b25b48c218b697334688a754e332,
  0xc5b36a9961acadb215c893ae503486974d1230eaffaea9a1734d3355d2de3356fa98a12d4d35cdb50990d245664eb78588a4b456a7d2744f87d499a6b93a884a,
  0x54e3241ccf12a53d85a223e818af5aa7c40cc6334e2970b52f9424ea9ccdab285a4c5e8b652926d35cc848c88ca235d478b692a90c9ea6445fe3ec5299ad1254,
  0x14b49c4ea844e84f97a9daeae433d626698227527
                ]) (by decide +kernel))
                (chk 9 4 3 2 4 16 (p512 [
  0x73160623234cfb3354a67c6e9a848b99088c96155d2146d9e24d574d5648cd76ca46cff1fe935bcb4aba2969b191279099a1f69ab9588bd57468a4f21336a711,
  0xf6b923246cff16293ab361465a3471f63256a3ed5dac9fe61d5d3fcfb5291b66d249394534d5f49eba5756d34547b387fd24594d1b0c9d42515f6a790d343e85,
  0xd64fad1b38b53459b450fa49d661626d344bbacd4eb694f14f51e367fc0e920fbb0aea7d0a73e93a7de644f94f5d172d1a282f98f6899b6d25491ab247ccd689,
  0x92124284d74eab94e8cf5a485305752367fa4f1315357aeaa7058af50b31aaeb4e8eac884a338d28f6dba97541d82b92de5b527466a6486b234d19232b6d4c93,
  0x3c67525f212688b92c5475282fddca391252b444fae56a2ccb13242e64258a942e432b5ae9d4fa16a3ea37473fc3d93ea71093ef1aae88cd1d592168ca13932f,
  0x2d238cabc83a3ed31193ec93a32b1a394716fa3c6549b287bacea4be51d535c485c242be335d2e268db48ca4e6992724ed3ce90b34cafae907b696f2130b49ca,
  0x6d5bca3b3c33dee6997d1fc9af48f9fe584ff344d31feac9f6ba3276d51cff5ea9457a36cd90d248cab6486de42c8c9736fa391f918b9ac8ff232c15d41bcb54,
  0xbd5c90b15e6164eb966c843d93e599035d5775285296264858bfcdb03426ba5555d204215a98497d7a2d45a992b3162679665c8b7d656b5d1a67b90a34d194b9,
  0x60af42950a57582d117a584c15ca2640d1b1569d2954eb314e49cc1ae9270bf590cf57d1e7fd75a22f4c1294b098257abf5d8c85ad74a714a7d10a4ba1249d4e,
  0x6356542d6d0aea3767b08f746d6203aa7
                ]) (by decide +kernel))
               )
               (chk 9 3 2 2 4 16 (p512 [
  0x38cd345692cc9d80a6cb3883a469f90bee8a2cf4512380962a297321a591923252b443454e2549f57a9f2306d8ca8a3129f2324653ab154e434d06d8facd5743,
  0x9b58aa76b8cc0c29caa955b4a0f534d9f62c48f23e67d4c4eb3658bee420fa66859c653a47a0e9b058dbe42fba6853825f165785a9f4bd41dfc68af6a78c92a8,
  0x5c90755697217da7c5456f8c8b3c6c4baac4fade26c58a9b4b594fb1968885936b51738ca9c58b448faae42b317227c8f5e4d128ca72af9b1695e9665a94e9b1,
  0x33483a3217d233e919584954e99ab518291a6455a9691a9e42344b2aa224cf71fd4e5a96726c8f46d533eadf19111296a646eb31f5e849d9c809a2465075e923,
  0x460d4453ae57a544cd2f34d2acc9abaa699a7968d4ca5a16554fb4a8fb2accd17a83a26b1688538fab78a75caf42acde2f4cd3cb46a767236126a58c90141d9a,
  0x1d6328fac4126f63b8fb5ca3e246b16885a9a3073ec5ac7d2b2109d80853a2624df
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
      )
      (chk 8 5 2 2 4 14 (p512 [
  0xd8a45e8723236918c953e2e2268baad036892f371a28191b15a54d3cafa4f176494f2b48da6645b455649cf74b92724646eaeab2464cb257b411178dbee6311,
  0x424ecd1899338f9f7619188da27273ec999624f91b91967170cf4586794b6d8d94193c8446c32a956b039b899c5c8d95e53c57c5cd114a9f93899c5ebe156af4,
  0x3b7d867a2f0147d13242b6ac22be93b45618f9f649e02970d1584cf8fa2644d7a5859246d5d3dc809a33955ace8215262d6c9da4f432c74f46ca78f72ea8d81a,
  0x26e59a971b47d5690d3493a5e5753749d2fb08fba6a2e3ed171f681a2f4d29e59a077598b241ed175599e46d4f49d0398d0493a06b0a421735299f1b55ca9ccd,
  0xead48f8b5346424dcfb8bce4
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_0 : ClosedState 218 (0x1000004000042001008000000000000000000000000, 0x2000000000000000500000115ffe002280000000000000000000000) :=
  (br 94
   (chk 6 4 2 1 4 13 (p512 [
  0x341828a5aa54fe0a35eb2c51593da16fb09199e734e626515ae669c4a99137da72232976b99b4115ab113f22723289092468ca5f1358858c4cd78e88bbeeb2b9,
  0xa54ac895591
   ]) (by decide +kernel))
   (br 92
    (chk 7 5 3 3 5 12 (p512 [
  0xb2d1911d2c48550d7446543495291967ca4a7a5e5a4cf11e65c3e3a2849712b6b9f73f33cc695b69948931f64094b2b1f681a9e469f042b44ad1456240a3b59,
  0x44d4f425550ee899a39d10944da231aadaec648bc0c2129768cbc274a52156214a3e92666a5c834095d14920632958c532e46a550c74ae902428ad7d85
    ]) (by decide +kernel))
    (br 159
     (chk 8 3 2 2 4 14 (p512 [
  0x39aeab10eaf1f6658cb5791b6beb5022154b5bc5ad232ad669bb3459acad768d0494a8232505506260d35099aa0b463a2c529505055dd1d5788ba1f6b3269f39,
  0x48a999a89956a12054a475ae35d7353cb129e6bb460a85226212b3828ad9484b247131669ba1da21665693f09167136b8a122666c75969714f66a3a3351d35c4,
  0x424fb5851b2262952f6bb25170b14dc9f4beda1666bc24a53da9f051375092365ca453e0a959431d1294759a3331d899136
     ]) (by decide +kernel))
     (chk 9 3 2 2 5 16 (p512 [
  0x3132688a555a2462996344cb598d144a4c879968ba5c4e69694862c64d14e54ea191743e83771a65ae5665da46995d3454e3465e7b895946d1576de8dc8d431d,
  0x97ad99ed121e8292e4150facc4c335a3234c89cc14894aca2ada43ea6c7abe91c64975293920497a462823999b23568554eb456235d1932c528f7b596b34556b,
  0x4be464baac1e54512e9968a5264ab59a132cd05d314454159a4e8c554ccfd6a055f4108968897abe8795e9d214cd40a0a09d40da53e2b59e50443d05224cd21e,
  0x47da851940d7466a9ea2d259729085314adcc862d654316264c5ca5a8e8bd4d0e2041554568a64c92323e94256a5dae1424149720a91a054568ac4c506d5ad42,
  0xadae923a3a56a19031f481a842794281acc5995652e5ea3a5dae6143edae57a04b1a28a526e95a859a35cb119ad68a9c25634654f508a7a84fa81079215422c,
  0x1123589a2ad2bd9f471ae35c62a849d22642a12d1054d02d73455691cf448d56cd1375995f4f8291321505147b2ab2cd588a12b4a7ad36503a2290297295932f,
  0x85409a3174144fa125b59b37a9856ac46899a52c1435ce235d02c9aed6443d0b8290550953588335f71734d59325051967d8c9566869bd7489a1264cae46212d,
  0xcf3ee8696a6f2326e91b2489abe919539690f53e7219b231635f06bb26db539bc14828c543c9727c28945898fb57ac458b262e2acc913732566d78185290f21f,
  0x972949bb348994f5bc
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_1 : ClosedState 218 (0x4000042001008000000000000000000000000, 0x2000000000001008100000115ffe002280000000000000000000000) :=
  (br 75
   (chk 9 5 3 3 4 19 (p512 [
  0x91618c97f23e560393d9b44156895a2e8b1ed4efb58884a2c9334d2f13e9aa2f614743588b32cf234c87b2cfb2cab484a4e82ac48786b29d0b458b149c4d42a5,
  0x49f44eabe4e5276b84f99e22cd34cab4a92724f8ad2049943a75a20cd44d234cab4a9508815c93913a3a92356b45631d054ae5f6b39ae2a4fa2a53e2754e2750,
  0x324ea32ab43d8ad3a8a132a74b08d73ed3e41562958489d0d72e4adb7a7c9365a1c102b92b5f62a467c147f1d4ad4f8ad33440b5c56a8532504a90de97a4eb36,
  0x3c941324689ae95968d720c7b3ed9a2e4d12169f1f649c3ccf4591315a5cb5c2b5ae7d9725f172a109f7d9ae689ac7d84cc3e266ba0d3a33c32b44d713256535,
  0x49d4b5021354a93a81688cd15ac927cb95084f6bb3743c2b6bb27045acacad11021153a9495a4aae41a88a398bd879055664ecd58c2433d7244c652e46993e85,
  0xf2827dc2c65c5e8a28b2f898b187a2ca28ada09424bd39898b31063224e56626b122693ab2d1226a15ca74a094250456c9e268c864d15672d252565296b9722f,
  0x8d0b44e96252b11bc9f5c9195154151d5f6be1c584a164a324c8ad46515558955e89bb3cbd5cb4c9ba5e33cd132d9a52d1910b34e972f142a0d1dae22a6bd1d2,
  0x44c32d138ba468596948d49193134a61ecd20a5895a5eae433682689634525e4
   ]) (by decide +kernel))
   (br 85
    (chk 8 5 3 3 5 18 (p512 [
  0xb8eaa16babca3a561924594b1334e1e3f8b7b5d3e1448d8e228b5d0f32cb114734d1b6ba855e35c44daea12c65e19b5f18159ccba08e2588b1264a550abe4f15,
  0x5f2913d8792f6b8979b4958c9f78121eafd8542a52262961e93850a9523123a094b1322e284a52063289cad8a47447542a514245d4787c8c8bac59624e3385e3,
  0x1c324d633537256168c935414648d11a2a4d6cdea112b4d517a5a4e4acd1a2d065ed726a46489314255968c98b2744e1e112fb3f90525e9525e2252b8ea0487a,
  0x9967f05f65a7c84cbe46cd23a499164a92d9c9ee4e45d3f8c5254f79792f19ab308344d29aea2ec532cfb91827a74629132cca332d031d3251219668cdcfb4fa,
  0x1352f4b09376889f7dc8c378fe24f414ad0618b0f1fd261bd16126d19785f4a52a0e64990622f416285f5980f709c5ab53da1c3cfb2c689
    ]) (by decide +kernel))
    (br 79
     (chk 8 5 3 3 4 15 (p512 [
  0x86f71fd1649ddd42d722e2046bc5e828786baf4992c49da95a62b4a0af424d7266ac499152669724c9628141835d0f94a8245d0f43d3d3b1af2f14158c9d4315,
  0xa78eb2c8e83c91d0f65a4eee23a57b2cd119668843a1e8b952cb346d2612c63de773d1176594eb9212fb91a843ca0a5d5172bd1b292527031d27a56ac33514e2,
  0x7f6588109d5cb44cb12a9e90262a954e0b0d76df0946d17505f7231968c8a9a1f0932c9db43192be5213940d195899acb8e8fb1972b29e6a1f7190864dd17538,
  0x14b26f0f058903099bbec7d854ca53537919414a1b4c50d378487f3cbed62a508110e5cb463287917424af2e4549729a95d87a2e9327a
     ]) (by decide +kernel))
     (br 151
      (chk 6 3 2 2 4 12 (p512 [
  0x72bd42d74548c9aebd33c476524d52949d156b85a6928ab5d09c8a9494a128a896c5d1346515a0b246860a8c919504aca8266a470f18f48c8759a85a2649a6b1,
  0x20ab32248e9129192366b446892
      ]) (by decide +kernel))
      (br 88
       (chk 9 5 3 3 4 15 (p512 [
  0x64cd87a2e2148f93bec8e95e1266d4654313ae90f0939ef2b9ca1253d134663a3ed1994a85025490f25282bec899f615ecb53a12227618c89dbed1994a852aa5,
  0x4ca299b17658b950454e8264972af93c548c92932c7dce4fa54c57c651d56449ce421e8b508f2fb44cda45d27139425268ca070f23c45a8a8c91eaf1094e66e4,
  0x89c3c95903659fc5059aaf226a75085ea831332c28f5d82a5309196a09f6af344425965395ed30be7b94e94afa69a82a14ac8c878c92b422e8eaec4d3b7d8cd4,
  0x64acc8b9133350987887678850fa68a74a9084c3d173ea4d9645ccb33d131265994e89c3c4194e65abd72184cd22e8319aaf33df628c9d29d922e53709340d96,
  0xab91f69599643d427d08b28d9a20d2b0929e418a32a495a0a1d022848334425572438cb3450382a3c2e47d65c3d26284851c5390ad44d274251e509f456a7287,
  0xa72c256889a540aa3ebafb10222e1e2160ad113b0319e50a5a44c9540c5c974505a2ae9e4264da5492afbac8c7a84a9252284a34292
       ]) (by decide +kernel))
       (chk 9 7 4 4 5 18 (p512 [
  0x768a64939ae5698a2b45f5f682d657235d9a19f053248c9922bc44a3ccf7d9ec3ed195299e8ad4d023dd054548aa471311228d5a4543db1502fb226d733682bd,
  0x5f5990f49c69ab4af95e89acc8999a51a25f662c2c53caf2ee9b8f76987ba2f294e702a56b91291c75422a43c8de429420f31d0f2a15699a2470554a1c414ded,
  0x722e52a12a40ae4ad41b4445553878b322ca32a487a4e8b9f423d5acd15a2cc9540abdf62b5056b891966fb35c53856d044aacd237d8ad6b95c4592615e56b0b,
  0x98594865accad20a66d2466d0f031d52a842a55a56c7f2a56d1f5422b6a12469d2150221649ab6a1116ad14240a1442a3259543156b8c933466d1c56cdd9f411,
  0x8458cd7dacc9d0fb66a26252cd8a93b918598112b9ca92b316d4aeeeaf1092cb2495887ce6c33522e8790f5988f3dd5a45cf757ca469a1e2cc87a4669abe7284,
  0x4d4919653cb45b4fa3dc14cafb0afae87b8790e4e9298b9495665a79529261146ba748964844a74b92545f505858fb35d23414f6a59aa04a7a2e1f76f56a2a91,
  0x4eae47508f24d662466ba8d5a44b2425572948cb0cb49cc5599730b2320cf0b82ab254e5a5
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_2 : ClosedState 218 (0x100000042001008000010000000000000000000, 0x2000000000000000004000115ffe002280100000000000000000000) :=
  (br 62
   (chk 6 3 2 2 4 12 (p512 [
  0x7912312b4b68a62c4cd3a0b444ed66226a910689ab41d55937acc95a9e824fc6894653d1d6291828acca73554afb0da4aa4e48d5e52ca444da31d
   ]) (by decide +kernel))
   (br 150
    (chk 8 3 2 2 4 15 (p512 [
  0xb445392a4bd3fc976b888a82d731551538d72233d3dcb115662c4d5a314d325e3a44d1b1124a95b110976bc754a4fc4b92ad7315664fc88a827d92497515a32b,
  0xa97d9aea52bd67530fb8987da2687a4e951fe8d9a687a4ec5a088dd2ca0a17131f6a35e87f9a74b2a468aa3553563a42d392a52725c4abec43d8a7dc4d4b4914,
  0xe635da23ee9e51d0b3dc7b56aa452a268d8d327a3a95b5e95b8ed54a595293d149ba264ba95ae236a8d15275551d689396290b3ed3f2955f2bd56212fb09ed70,
  0x1134ec752268e9a29709f475ae294d75f56635d8b391ae7d852becd73aafb27089b16
    ]) (by decide +kernel))
    (chk 9 4 3 2 5 19 (p512 [
  0x307722e26519bc4a9e40e8f2c090b1ed5a254654488951a94188831bd2a9186f20c974490a877d87b90f4298b136889a8df2f17d3f025a72a99be5e9fcddaeb3,
  0xecab6040de3db48ca890ca3c8ab898d32ae6ead528d7127579af413543b8d52266f28d13490d72be4f2b0494aa26a55393753cd54ae46fb0515593d43845a54a,
  0x589529f226a34393d56c229250b22a3350f1cd16334f689ab55e0e69ca4eaf1465ea7cab09f1bd56d12fa34c7b27c8ac444e379136151a10e3799b3528ab5121,
  0xc7914516cd2b28aa4e548d7334d149e164253e0a3dfd1f13456a6731622887333535a188354cad5a44c8a8513d8834b94f1cc6f45ab4688d13d9aea92368aa4e,
  0xf2daac41a2c871068f0a2a49129fa4d8b0f13f559464f97a15654c6d0b2172744c39a724fd2e44d1b45885518b147b35a21ec8b27a4a9e513083bd93ba791550,
  0x22b48920c97b441cc8da528e913569be5e9f91b11268c2c8da9d3ed79baac47557418be52d3b22c2aecebb98a7327646a1ccd0be5051dbc93b2b68c8c458d586,
  0x6d89a5407350d8a4ebfcaf898510ff89a4f4318a936ba2442d1d6b897b5d13a1ab43fda2568931a25f1ed15228d1286894ea0c223274751b6b84ebfd0989a9e8,
  0xb253093c895c454620d0e4a8954dc8723a858a229ca30beb34b17a858db5c286a494f1d4246294f2925695071288cf1b6b850cbe89b5d2b15946c68a227b6b8,
  0xad29e3a1b4a594897bfc7bc4452ebe57a5f
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_3 : ClosedState 218 (0x100000042001008000100000000000000000000, 0x2000000000000000004000115ffe002280010000000000000000000) :=
  (br 154
   (chk 7 6 4 3 6 14 (p512 [
  0xb4f9ab291a25384eb44ea0cd46b5d3e6ac7485a2a3dd4e4751b9b84a89543d66d52970b1729e95e9f7d90f4dcd7161a19aa5cca2b8bec4bf0e5ce6ea742626a5,
  0x3e26cb29c4a9538a854d049691bec85a1250466c55276b97221c957da7c209129588904d288a9a091549c46aaea0a773fb8b35f6d51f63eea62b5371d43a952f,
  0x127411b469c244487fa262642cd39592f91b444
   ]) (by decide +kernel))
   (chk 9 4 2 2 5 19 (p512 [
  0xee363ecaf35d2f5992f8aa9c9eaa695c265203a9da55491497d98a53dc6262564a5716b8d72dac29b4c58c92d4dc36c669e8b2326b8654691335d2936a9e3aa5,
  0x3c32d264551ba7b5c0768cb4d2b58a7a339150ad58a7a6d24e9eabe866a83b354b92ce92fb1151b52b0da57ac495cf5f67d19a3cb1412ab68fb5d24e95bee323,
  0x3b54ee291a363ec2d9672b8c95d424849f65c6ba2eecb81c643690ed71f6628d7a8a7b1b12d7dc2c1e497d6ee2288a73ee3685cac87a4e42d534adf6b1a68af5,
  0xaac539625cc4c42c64538ea4f962d146c74629a67f90929c454c5a09d55629c7f91557d046aaa74f35cc58c8752ac8795684d1c9bc8cd57dca4aea928a91527f,
  0xaab6b9d46aa568c8cb27c08527682ab899d41b585659a2b17f9130d1356267515b659a2b19184493a3eb5410e3ed0626754989b8a93457545557416b88733453,
  0x9cb946c644ab5dfe1ae6898b41355260f74a98a6ac649bbee469f1f6226d13ed155580ff474547d0fafb2e695b1683136a86d34468bfc355f668c8d6246d1522,
  0x8aaf21e91865cfd2f8995eb3a0b544e8398be8d2cc5796668d34d52e4849724de46fb4a8aa99b4d196d5428465968d3562ab122a4aa5a336d62bdaa12b6a9412,
  0x267f9825699653c5454a14628af1f54e12b2cee34f8c8ab24ea6a366f48c5245498371a3a47137d88d13d22c37beccb89a1c7d0fa4583d0e6ab48df6cd08d899,
  0x1cda22fa54fb1
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_4 : ClosedState 218 (0x100000042001008000000000000000000000000, 0x2000000000000000004000115ffe002280110000000000000000000) :=
  (br 62
   (chk 8 4 2 1 5 16 (p512 [
  0x5a089e86f2e53e45562fb94941162d14663a6a8a9a56a4843cfd372bd49949aafb44c2c9971d52854bec65a2632d2a518fb32e568aa06b105e5c95a6a9c54e8d,
  0x289d30432a94ad29e9595ab10dea3ca4aab45f60ad52a5259becd14b9d4464a3bed2a3ecea2a46513f4528a5159a4f8ad2a49f7fb4423cea3ed3ecb0cf1bdf71,
  0x1e54aaf7dca45644e92666d3420e33454292b3ec4501cc8c938ca3633c8a89a0d2ad11a2314d1898354a562c65a60d562c645898a68c4d06116a532cd14bc746,
  0x7953b4cc11469a10f694f35d3562627f1343d1b2468daa695d34a9a57192b2657d8c1256fb32d490732a49fe55f75996a9441853a56a521e95aa7190d558d04,
  0x13f10620e571932cfb19a43895305063ed2eb3159424af7d84a91ea693929c73a392b91bec25a46cb418659f6853cac4
   ]) (by decide +kernel))
   (br 83
    (chk 9 5 3 3 5 17 (p512 [
  0x1ca64e55c93c3d139b8918ee20a95aa12aa51c45695f6b92757d049b8ad5292784a7cb99a86b95e5ff2727958af29452a24b917727d414a64e87dcca5cae92fb,
  0xbdb1ab61174323a5e9cdfe254893154b0f13556dae62895214d135eba4dd0f34692465411fe5610aa559cbd571329615e4aa131122aa6ab2a558909a0941454b,
  0x344cb5268f0f4bc87a6b519b8ff0f25452f4996861314d755d3721f410d6a0b3c2f52b515155cac442a32d54192b25696a934b50c91ab2274c121551a1d9d470,
  0x18ca32b268966b11bccf16235d7a931262764665a1ea54b8a53542961e6b17a9aa22918a5659ae68a4c91a82a38d135e5e578f72b4d1879aa8b1a2a3468354de,
  0x13051125288d75098ca955617a41bfcf71fea50aba5b2c3992f3fd624f4f72c53ed1918ff0c57f8ff53dae68d2ca6a23391eea927b2796cac24cc532d4a6797a,
  0x546d1129a8ea23190953ddae84a222951a9f14797ac4d56988e9a45458a688c5498b12f4e7190898e8ad4649d4692f2557ad712e25dae444e64f64f0925e2544,
  0x2a84cbc0cf599793f1b25e4448d24e829bc9d562ad3749e5ad72228e98a5e9aa1c547444579ee6bb2c4fb451a4bcb1614cb2a4d54b94d2e49d1ae972ccc55291,
  0x951ec9f4f49e96221f4d4a52acb81a9445547a58cb1b4894545e91a834f86119635a5d4a4748ccbcf744435c6c8d92a7ba5e4687945a7da60a597b5d8c8d322e,
  0x1a29fa694d214559eecb46962214c58e97a6a8d132c4298b1d2f22ad96b1222bd354e6ff14d428ca8e98a5eae423596af11a4f95a8e83487a8eca48e984c1628,
  0x17b5d0ab
    ]) (by decide +kernel))
    (br 89
     (chk 9 4 2 2 4 16 (p512 [
  0x8a469ad44569993ca83299bbec3f8e254847ab2d128a8545562225aa444b11aa58bec859a256cd144a470f1632f438952b2fb424a2b45724bd294b45f4fdae97,
  0x344feb2b115e5cca46686f4a8d553529a282fcfd564a4b13fa964e21ca532c3a94a7929693b32a08c6652eeafaac4fd5fb6ce4354b18dabaa9a168795396d6c5,
  0xb9196968858f265cecb14a86553c7b2c52b5c88ad6d111ec3da2a95c2d1210b354612c67695226145aa893fa942f9524e8afa92892554aab9f9151552152a8ab,
  0x35497c8ca514b2d95884a94cb3455f35e32ab14a67a7233e6a4a692588cf0a5bfcd55b25349a5949a783da5458a8c3d962a9162549466a8651bd2a872bc56506,
  0xc4c6a9625c91142443b548b8ca0c44535848b1688ad152d11a2cda08d122ca59691d3444ab3484a961e4f4a8962d19791d34497a4f5f4b45f4fca56b93f4bcb1,
  0x19627a95033448499e5056268
     ]) (by decide +kernel))
     (br 65
      (chk 9 4 2 2 6 16 (p512 [
  0xfb459e1ee9f2f4af33488a54344cb4aac46ba8c8a8a227caf18e8696ab51a44c89abccd2963de3646e6ed705f43e8efb13f43cff35e8ed109d629f6569fd568b,
  0xd239a7a28d3dcb9ac56972f722a349fccd4f85f1b41491e952331527c14c7f7db344f8d37b85727cd14261e731967dabc6593e16c9d475a2ff588b154c8ca127,
  0x8cb561248c42ab251c4294656d068ad11f62bc934aae4d515b151612b5f68f89ac49a98a2e4c58e9aa232c535c95ae68e12aad1a67fa8cd78a8ad1fea34f4518,
  0x3fd0a1a451686b9474cd2468e9d656237552ea8aab41fd234aabc46915222a3d548d46ca3c652a1e5430eca34292b91ae5f624c6897a659a46d0c28d1437d9d4,
  0xa1a6a31d6887fd0d2d25a33d4c62b542f4753552a56a7e7fa8c449aa66a4c3aa74275ae28b434b6a66aa346b8d7948f7336a2235854b67a9f84aac3686d7f90f,
  0xd19d37898bd53487274afcddae3346695acb15ed70cd569973f11b4de7ea3d4cc195e9f355f651c4acd4899fe6baa67507b7f9ae66aa64b5514fa34349353351,
  0x545798235caf46cf40f33d579527f7da7c448bd1d58a6799624735072aca7da31d1157d95e42495a131962b54629aa5e90e9b95a43cff274498c22b4f7ac99b1,
  0x51a3529a9b3c5e8a92f6326692d48d0f13735e32f71d45195a5c8d74667aa8a35a22468d12796b5d29464bd848a5ab26b2b2cf0de91959a9d443580f54d7257c,
  0x29b194b4cd14728f3f4dd1e4fd5efb1ae8795a35e6e464d7af9192bc84b14ad4de8e2bccd8ad043345ed652d1fed15682be26fb15a3ed5e
      ]) (by decide +kernel))
      (br 71
       (chk 9 3 2 2 4 17 (p512 [
  0xe19656904b106d88a4e87cdccf52852ae4bd14a3199e6b1e47dac48ab351613a1454b4324f2d07539ac4d5848d72e51d1722e4ad5291d58a2c2e5f684b2e2697,
  0x9f56bec3dd4a5ec661e2151332d628b0da8e8ad27c4f94656a3446ac48499a939d5f623446c644292ab18791d235a6d110a958bd1b5f62a23cbed9a65839beda,
  0x9d28c9f146795c8ca194858f68aaf436a7d5a42d5e15aa5354445ae2e48ea94d527e32850ad978a3cad0b518a51eccf4ac543ed724f8952955a7369814d722f4,
  0xab42257349162a7a4eaf51bec5ea362bca51729fa4e6ba8c2095f3d7d8a53545cc3e2634cd527d96282224a2bd18a658c26aa9493aba388c28d8c88d58c244f8,
  0xc9ea94668414a9ed135695212aa5095529bc9f65828ab51913a4694a1e513288bd388c26d17a1454a4fd25721ec89ab634cfea55781d2b4528f2af1056214a58,
  0x8ca26ad28ca932c698954f89527
       ]) (by decide +kernel))
       (br 149
        (chk 8 5 2 2 4 13 (p512 [
  0x5cea6694f57a8e4e28251d094ba546689242d622bccd38ab466adad19f8a7e0d474250b0de52a248db46924fca914a446eea3aa74b0f6cd216a38a593ac572fb,
  0x24399fead4685451256bfccd2aa65cfe3a2544b4d34a90a8d2e47513d7f99a42e4ecb4f8b91eca2a5aad17c6b58b44a089f4a69e29e950cdafafe68962ab1ae3,
  0x46aac1bcad55a47132122f89f355169dc65961094490b1be26751431edae8b22654b34305ae57b4d8b410b6a6a16a989fd1d233a92d34c39c4ccb0e67f8f665a,
  0x8fe91b4e334f236889279692f27f2d8995b2c4d532e33090c24b55a224954e9525748593a37a542a55696d253e4bca7a5f5b2d656a5a69a3281d1d7a12ad30de,
  0x12f2d69ac551119662a5f231964a52e558c532e4688c649794652cf70f73889f5692acb25e6a
        ]) (by decide +kernel))
        (br 125
         (chk 9 4 2 2 5 17 (p512 [
  0xd12a4fb5c4446f46962d1226456be216bd2c4aeb99f8bd42cafb44d712a9ba7c25c794fabeb99a86b97258cfc668b15c9af27578752248d2164fae437b4692a3,
  0x269e8a9a5445b36b3399f83fb2c9e94a37a34659728714a379562accb3fcfc56616949734915555a825e93d4fcd64eaf08aa175f3174f9392948d139b86f21cc,
  0xb915a65cecadd3c8a894dfe76afa36a7cd466a76a790e89d261eab8870fe2082b4ef0b43b2c3fa165cac4658531ed1b2c54a55b34216771fc9f658cb3d962a92,
  0x2a52e4dab1526521720e4df4b48cb1a8985354a915a55973591598599e55a32950cb2e54ab18a887e0c8d9112c47f848cb1fd4a67a5493a7f6d9ea7c3f9192b4,
  0x4d726aa49a30f15a529a26b8a5878a5afd6446953528876acf512ab15aa9a92849ae0f75927e29ac64e12a65a94a92863d952b912a4441acdaa556d649fa6e23,
  0x927a569a24257b0a966b2e833514168d261e0de7735c0da6f57d9623ab49390e334d7bdb440a5c2c2d474a9af399f8cd22c9d29421ca556a733f3f88d3551b29,
  0x94a90a66b444662a1b55f5293f15a2cd0d594aae5624fc8948c2e4d7af953c5a144fe226ace53a8b1271a265d653d4a93a2870b56cd114a9ea2666a4ecb2a33,
  0x65a730f33cee6b9ec4b8b98783599e350675c9ae691ec9faf69ba762e627530ca1bc7f569af0b07f33ea6a48ad4261689529aa1fd6d54c4654a32d1a9525c29b,
  0x2162f9834550b1bcd587a946791119652a773f85afed30d12193f49d72528
         ]) (by decide +kernel))
         (br 155
          (chk 8 4 3 2 4 14 (p512 [
  0x65d45ea3a8db4daf4f2127b862c3cd133c21eab6886f65d1c32d5343a5f0b898a19265ea7c3392626a9f458aea537325ead3787327da2ab2268da765ec65af41,
  0xbd50e1268a7d5657c8ecfd4924f09968d146d3b42632d7066aae222a73589a3242d196a90f4fc9f5893f21e8cabeab27da21a30f1a6a9c64d745b2c8ea52a9a0,
  0x9fc45350cf88a6a77474ab97a4bcb14750b499464d44261e8b28cd6b9045d650f2226b4bd56c52ba3dc5ecd493236a34f94a2951d15a68a3a345172f2b73f0
          ]) (by decide +kernel))
          (chk 9 3 2 2 5 17 (p512 [
  0x25093a916475a6293754bcb5ae15e9da4ecb1525eb5c8e91d21245a54c56591d194c52f5af5d0a965c0c54ef24e945214c54385593eff28a85659136bb463341,
  0x868d1154a8bebd19a25d26336861d55a2242db5f2be4e7fa536b2371d19cde2b249a5449a24a3ab42be5e7fd0d1649d0b46c97a4e8da347fc75a2ab1a25e893a,
  0xa54ad37b2c18a757f99a9e84ebfd0f42e3a58b45562ac48c6d22556589dc5f1a210f35515566a8decb468a305f46a3aab2c46899a87a12cb4b8cb2249515e4be,
  0xa2e9647494a364693927a9a062768dae509344cb2324ec6f2554911549a8ebd27e5e84a36475a2d36bd3c5e96208737a25734f4cd12a4e97c919264e833a7a34,
  0xacb4bc248983fcfea62da8c972d71d53e678469a69521467a4662e8b135656256c8d27c751125693a85c4ccb8e897aac87a5f2311d2e51a88b5e6ad123a1268e,
  0xd62c641ab5d444cd5585ec3c6b465724bd1b2bb193352d6b843d2355c4c48ebb196593d42c9ea32d727a91a1e8cb2e4e4d51948c979a596a32d713e9fa1e8c9a,
  0x6aa52f5722ad8b0f085ab53d979154750b9db5c2534b23ac19ee24693a5c4d721572231327d1aff658a6a3a14a34ac69657b2d2f87891aa7114755a1ae89a94b,
  0x12f55cf732cc50b14a89523a476
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_5 : ClosedState 218 (0x800100042001008000000000000000000000000, 0x2000000000000000104000115ffe002280000000000000000000000) :=
  (br 103
   (chk 5 2 1 1 4 9 0x8eabaa9d3d0906f56d49575052d94b43c874251623636d1 (by decide +kernel))
   (br 79
    (chk 8 3 2 2 5 17 (p512 [
  0xa45ca09170531f3d658419ae7f68884ae48517254b2c348fa8349a5c1cc3b95a362e5a25588ea76a150cb7ae487658b79ee7332cb791b32d2653ae47ba1d0723,
  0x2458ab493a064ee233d0da9d87984a2e955289eb5cb10d68b12b82a3b095c91709c8b1827f43b2c414c524c45a05ae4acad3149517283398433dd0ed10fa5290,
  0x51a3a9da948711d52c25a6424811124092b9c90a8b0fe4590244a4d42305562e4871460d62d9748113b1d5c9093990ec141b142b5823484693b4251d5898aa12,
  0x12688902c10b2ae8da5ec1422d5a3e86122f114687d828d328d024e453b4c95a4d1750a9454942174a152a145389329d82102c125e
    ]) (by decide +kernel))
    (br 142
     (chk 7 4 2 1 5 15 (p512 [
  0xad10cb60af24ac51c5ccb35c45b45265dd85142a0e2c8bd6c4bd0f25d0ed114acb2d2d725e56dee58d7efa1a35329c3fcae22514658c15058b5d12f62d9e46ab,
  0x4a5630541ad991948a565b54c6839c3d5f23cb965ac445a766593bbeb4229e222eab32b48b96fa7b0542d71ae5c941888b1446965050959676adaf44bc975060,
  0x934acf24e88b40b147bc4c5e6571121e479812058a5ca8428541a
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 17 (p512 [
  0x923505314c118a60af5ae2c4c55b47d344d70c16baf6764f5231969ec24628c5a6966b2b5e4e257230fe478c15e956d70bba2e8fb7a9f0917a5595d84d7e8b41,
  0x4d74879422a87d8292b45d2f919134252b10a4a96c43a1282a2d2e4144165e93a1e8744497b5d56d118a31434b2d1b43862b054d25d2320a629aa4ba1c7d848c,
  0xa508f43d96b14681e95a518a5d3cab4ad6d6b8c193a9493ac65248c4aca94095a558e2d724697b157a4bd1722c5955328d6d49d4aa290a54d672b1515365eab6,
  0x594398b0a951e2961ecb588b156cab1274254a58d348291358df4a796347a98d733695a46604ccd4442348d7a6acaa52c65e35c204c16b8a398255a2d0929e0a,
  0xf21d0244552a514a3065e3051abd6b8ada5688b1484a4e8b89ecb27293b5c69895d351651a2443916c11969d927c7a2232d6264acea74f0a3a4651b128152aca,
  0xd22e54a1c5dd02889a48489ca974945d4a5ecbd8a1722caa53795f47c5c2cc2ca228f52a132b172a905094ec5a344f43d4ab2d2596292c12cc93860cbe921fc6,
  0xb8616a93d515924151ba6c2452851e266bdbd0f8b93d48c47cac52d2553849452c4589175269a6ac24c09ae548a793de6becb0b395a925e893a26a143c4a9027,
  0x7d0320c89a4e59606c51112854a3e92b5c8469667f2c72f094dbd5f5298b2b15197aadae1aea58d7544c547dbd5fa2ab717292182c548cd739a4e23cd72cd234,
  0x5
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_6 : ClosedState 218 (0x800000042001008000000000000000000000000, 0x2000000000000000104100115ffe002280000000000000000000000) :=
  (br 149
   (br 145
    (chk 7 3 2 2 4 13 (p512 [
  0x2132979fc9f6694144ccda2b14a79116293b27666b14b0a7a8bab5f6a50829f55f4f853ede6f4fc9f7d82b4fe2627cabc4cc597ae4a098150456e12a0de5a31d,
  0x12aa2a6b5527a8b8862b68ecd0cd13d092582fb35324fc7355888b34fb29d3ed10b18993f15627c4d9acb2deb0a5
    ]) (by decide +kernel))
    (br 159
     (chk 7 3 2 1 5 13 (p512 [
  0xca12d135d3d93dac5293d1428f13d88a5252682d7bbb24258c92836b46e4eb684f6230915bb5c74848bd2ce0a476db416b92d23a4f59a5cc44b690593dada35f,
  0xeac2a694b53cad528fb53d9a49cd14245299a62a7b7742d3e3ecde29ad14a509212fb34d73111f63f91d446de4988ea36d719a3f9a74f4f8fb3784f93259c2c5,
  0x6096313141426eed71a284a52b910b8e94d9caa2848d794a945
     ]) (by decide +kernel))
     (br 147
      (chk 8 5 2 2 5 13 (p512 [
  0x5b05135a6df4f20ab294666a7a4b45553bc9a7a65946c1b78c1a78425114d58305109b586bb054d9aa8425dae66aada2183414e4a6cd5f61f6d0d25394454a9f,
  0xfacc39aee899852ce9eb5c2b4a72acb139a367faf972c11397da7a196a12c49d4455d2a709478d715f7daac7d9aeb33fa94b4a92a0a9a5055d5a6be3021a293b,
  0x4442c6de1fd266ac24c1a7b2d27288afe8da5b4d17232449b355f2e51e334c91bcab3
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0x254a4bbed135e84ba3b0525f1309594a72fb588c146c974750b09560a92bbb444e54b88a128d93b5394585bec8b90b8eabe9c95fb58cd2566a52d1b7da853eb9,
  0x1444cd1559a6ad88c741f88147a222f8afa73114750b8291b415294750b5092f23c21237d274285a9e47a8626117459466f20a5091a8f7d884a3c5f223051115,
  0x529814b51bb58bccbd5f53e6a18b81644ab27e12a12be3168a8dd05ae2c46ba7cbf9494269e2375baf8cd4253f6b141adcd5a2157d0d265235ccd19aa5a2669b,
  0x34c4ee7b1142c162a125d4f47c4d9631446c8dd25af35424fb30aafa6a30ac9b5ccb9e96962c4488a764469e7da132956a942858253e82505962d656a6ad3414,
  0xb88b149ea24a295746e129dbec4a92f4158aa7c4d4e237094ec4e52d85a3646e9e9db5c6095162c4d425442865e57c37aa32fa4b5cb787f53d9a44676fb598ab,
  0x491b236a6d144b53cb7c4e6ad73165eb30ab4bc46cfb4b583494a9294449ca22bd2528dc1497aac84a523987f27e2240bec6b9118291f136292f46d49236828a,
  0x6f668fb1721235c8388a7da227c1836f4fb5d1365a5c849174d4c96690b6b8c91923262ecd479112073b46ebe12637c4cc90dea9b5c50992cda7935252334ad6,
  0x73848c956cd13ed9a1ae6aa236f53e268907f89a221331144d82ad8ab9831334d4b978b399aadaf81fe7a66aff1145df620a58dbc5b5096ba264248b66c44213,
  0x2374ba7830dbd0354517af8c92370522f292268dcd494d2e5ed711346e825be5a192d7949f4a88a7cbca39aa7ab694b9c8a94d53d506365b54d53e2244460a22,
  0x3152f222fb29eafa27573dcaf92d45d3ed11054b6228ba8a1bc933f896c151746cf7
      ]) (by decide +kernel))
     )
    )
   )
   (br 137
    (br 158
     (chk 8 5 3 3 4 16 (p512 [
  0xca499a1a2b9cd51746c87aba8bddc96a0a68b055656482d24c954e764ec59b459e91cbc4ca0a43c9dcbeba32c8796b59983699a92f919232ba9ab459ea9a2f41,
  0xaaca29ecd52e7f1b273271111272254a5591746d5b8319ea746961305aaa9cd42ca469967e1567dcfca727ecf9c89fac646ddcac87f58d4eb1a88559f7839ac8,
  0xa1545492924fccfa9acb4b052b54d7598b31165087b3f43d56254d158ce48799e254d12b4d25acc9468a134562972973b0c16
     ]) (by decide +kernel))
     (br 80
      (chk 8 3 2 2 6 13 (p512 [
  0xd4b843d2f2b693694fe6a2ccb909796e0ca7a9cc18e8b2aa25855155973490ca4753faeaa2c59ca949f8c915a5caaa8d3566a8e91714a5cac2aacfe724d65f23,
  0xb468ce541bb8cb18a5cd3c5f5561d4819ca82d14d67e1d4d54d4aed05825048d27e992c55b1d14656972aa8ad16656b45554c98223d3f64a5cb7a4e49e12a88a,
  0xab27153575829fc14878d19797922e1cb367e64c659a309609733520a6b9923e82c35385c9e12a8cb46697235c49b44b9bb9a92ba85aa7272e67f390a4b2e9e4,
  0x3151b4fd172
      ]) (by decide +kernel))
      (br 75
       (chk 8 4 3 2 7 17 (p512 [
  0x25651d2a2ad52909649f45694634468c15115592f24697d1c5c9af0b5e89fa1f0922ca4972bd33d1a19749292c14e45caeb11528b90ad7d972979ccb7c8d6295,
  0x8d6d5255aa519a4e88ecfd0f2355a246b914760aa30f23d4acb11d48d722f9a224d2d978fb344b951e1e1cc8ea1eb94bd1e8b1a28e98256a827d8b33048eab53,
  0x3ab5c5e8fb33cc19aa9214f35689cd5b2d0b7cd52f689731725e282cf2828ba6a7f7d89ab3e772313a668ab4eeca16c6b45d728596b183495055b1d292525462,
  0x2936f1f63ed4b6895b3f2c24e5a256a747d8b985b0468972525559aa769c93b878ad346af2f28a4251a4d4
       ]) (by decide +kernel))
       (chk 9 4 2 1 4 19 (p512 [
  0x54448da4efb25f0f5e86d13b8eb3d0620c4e8fa689528ba4c879f652a9c4bcb09cc8552a2d1a4753f11a8ea94235f6cf4be4619e91a0c9fa4697ce4aac7562b9,
  0x56478c9a78c197c5d4a4744c94a60b15612548e92a5691a67d245255a62c5c60a24faa723a1119aa3761305f64e5615260a46d1d13a4a94e3350f499e4fb678a,
  0x7d151a49f6a5468b15943fc5d5d165aaa8f4116684a8232eab351a2a0c7646ad12333e823456297899192599572f23dae5848d292a8a22c52ba546925258aad1,
  0xaacc91af3597867aa29fd2d0926b2724f0f1324254b5267e87a5eab1ae87aa484ad6c9968c15049f8d12f692a0aae3a21cd732451b3c20d92a499637a2496a3a,
  0xcd727e24cab4ec67c8d5260b455546891cfccf58a54515519f844d066a4d612596921fcc954d09524a099e608fbb089968a933593949324aea8264953618b839,
  0x5444d13c8b0acca9272a0b1433d46d18283a9664594a66c2c314b38597cf71a32f5591b5bca3c147baad0665c6aa5f6f3de463dc1f56665b0561156d1878a92a,
  0xec21d8237952a3c3c4454abda7945354ab334a29121b4d722268a1d566a97b3f0632ad3249d3a2ad0f49b042ae7e4169f2341b14a08a368aaa4b549344de5053,
  0x2967e87db72e1fc91983051170f23a166871fc939fa1e3065e4be46ab688609e4d114145c93d4e7e97982ab0f30f1a282c8ee648d3f1824e9e443887518c145b,
  0x962548ee871f68a1f6d79aa74a2a5e6b90f4ea0a24705498b14593f16254c148d51a145255155911424bc94a6a97afb9f91e5461e304bd2a428c73295574911d,
  0x1270511b2c526b32245895697c8c2ac871f5826686d58923678ab2c52622437c8ccf1f5528d166589566b91d0fb55
       ]) (by decide +kernel))
      )
     )
    )
    (br 79
     (chk 8 6 4 3 5 15 (p512 [
  0x53154529d7229c84a8cbd5284fd565ec244ba7eb9146a59ac9ca0aa29e8b96789fb5d093f8954f54f1b2ba9f85eae516528ad2c535294fe2b49ea0b3545d4f23,
  0xa4d7426772d1056ba124f4a4a7ad74265258d4b4fe2e534a72d3294fccf5ccd4569564f4d13549e9a3590d725eba9f9bc14e959e9428127a4697a6ad26122730,
  0x14e9da12c5212295722e4ab4a94c255ae3047d4fcde5c8b098ad329d4aad1534f61e94a7e13d88aa31714b8bc2c9f9fc32d7f8ba9c69d4dae2234b2
     ]) (by decide +kernel))
     (chk 9 6 3 3 4 19 (p512 [
  0x2b0a9e89584868992b0d066aad08dcf5619aa0a41672a1668c512a84a2f114d49392753ca458a228bce54a22cb32ca46a944e6aeb10b167a9c22d1a58af57323,
  0x9229ec3299ac9caa98a6885098b0529e3fa54a7a8ce62c46d27e67ab468a844cb150e13d2a48d41996ab2cc68a5c1a2831f4de9f966a313f5597a5989962a54a,
  0x2da48659466b2be7f0c5344febca7b6b25b4331e4e7261a2771ac6897d466597a4a69655c2e7e4b43fa9f3d8d8d1296479616a90b46d245261247abe42e7f412,
  0x562a491a67d3c223854d54a5a6daad5cca485856aaa564c92956315fb7dae7abca16a6c24b097243d0614b0942d8b294e6ba2e50b0d553d3da0c253914b85a9b,
  0x4d714e51909558a527f1145c833d0e677628454d485982d74242c48752a6a6d20c6994e9a853a953f4d6124fd358894b8bcf43a88752932c55690933cb10d21b,
  0x79f9092b66a4d4509a29aa92236df09878bd149b7a7f4b17a52aa452ce4ab8b8add3e372d0b184a8254d3f88a2e1bc5291a9ac25174154242c46a16d7a484cc2,
  0x6656a259a56ccf27b91147a0d256715a5ea246acd61219e66c444454922e9666a348bac5725948d4fca491144ab3352b65999e449af4154c6c52a9e8485deded,
  0xa92ac68a54a5cf45289e2fa8c9e9a22ad494f6825349e5eb34b09595299ab926aa499326b5114a8d5050a19f3f51c33cc59fa8eb39a311143351
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_7 : ClosedState 218 (0x4000000042001008000000000000000000000000, 0x2000000000000000904000115ffe002280000000000000000000000) :=
  (br 149
   (chk 9 6 4 3 5 17 (p512 [
  0x6c450a089b691b11204a1143398a88bb5ca0c9c88a8e91cfc8aa12167094e64e424d79f8d79da84668791f4a553a249388d54e2a8d9150fb5f4fd1b44d25f6c9,
  0x5e8989ab5d134eb04b7abe213699aacd4d93d049c95a44a222da96af689c45494a488a2449a5ea1529094ecb7a5f1314b89a775b5266a15e0a15a46966a1204b,
  0xa6bfcaf424fb8d8afadea3b5c6ba0aff88a46446762b4af18257de435d2e82a744795eb312e9191757a5eab15e3e99ad58994b1057f99ad13ed624d4d5415131,
  0xa2c7fcee225acfb6a891c46a235c88db4899f489857a7f133fe2241542a59c9513fc68a5ca89ff4b1472860b271427d9a33958cb4534b3182d318b2d6b9f60ab,
  0x497acd4b1313faead68b92fa8917314a788911545323fc7fcd54553505445a24fccd7d951445479dc8cd4942b0a26a4a36918d70736b996891fe44cd752cff4b,
  0xf183178495f9d9795349fb45ff1112e5985cd1d622cc974c9699f84ecfcb388899454b31a25c9673fa49152233f9c8d749d2f058cbcff458be424992dde462a7,
  0xa5358b860c25452e4a2a131b68b4cafa8a12ab6c15395364e4567e07d2c60b2727f290fe29509608d72950955d268e27684d7e6afb15f82830aaa4b90625e0b3,
  0x994a5091324fc9c9fc542ac6d25c7d2ce4e1f4b9a4b453913f456d69aaba848a3c
   ]) (by decide +kernel))
   (br 154
    (chk 8 4 2 2 4 13 (p512 [
  0x91aa9b349d14e4454a4e9415447132d9a8922e9490f4ed1727ce2ad246264956694f4ed538a909528734fa848986f2647156541204fe284815051753c9d5efb,
  0x535929e22ca16b8993259b1719aaca4694a134325214ec923622a55688129e2acc93f93fada84adab494889d4c7b15e7e67a1e870952b4f66a92950a95664444,
  0x8494acb8784eb5d09222a54491b54cc4a1e9912e9d68852a12455130f2a294cfd4222b2719a52cfcfe4558f4fcafa7f094f9634252748c50ca484aa229d134ca,
  0x5e4919435145d094454ab92364156635d3222487a832745c306822ce0b2f48d5648c87a46ab33e8605b4693a2359a849549511a4295a2b59a9950b4444541378,
  0x4fd274bc45a764553f50c1460a8eb5a8646d17ad8ab8ad0445dfe5be9245ea34b282354a553a2e2aca7d0646cb0a787a46
    ]) (by decide +kernel))
    (br 80
     (chk 9 5 2 2 5 18 (p512 [
  0x69562349f29e4e29d2784a948b98329cb12869fabaa0dacc99386ba94b33150f9cabc32ca757c8c3146d11b4954d4a579092bcc1614c78af87d264e91cedf729,
  0xc94d22ecb0af58aa3135cc8c6157224eaeabd495286aacd43c0a822345269e8b89761569b8a95ae14a6ac5c27d4b5d5058a13264b049718a3153f93a370913e5,
  0xa8a7efb0d589b2cfa314204958baba25f2740e0b19528adbed9a2ba9fc4cd13fc89b2c4567e43d9662a5e4b53f15665c4d19939fea51aa6899230713455f6cd9,
  0x8fb59abc1aafb324fa5ca764e62443e0a649f402ceded5b8c5d2f899ae6487329f2f25d0f829171658bc4d1993a965b3906a92b198ba06504ff0a0abaaf5864e,
  0x91aa0aa593844d2b05194d51ae8999656962a54bcb454dae6890f294458c555c14c93562628eb7db41aab2db5057daf665c4c559961cc5893e6d2deab528c944,
  0x646a4fe0b1352c9c316da232d53254a1098ba5ec123243c5f46596355177da94a9852ab668c4cd78ba774b3987d1926ad246a99282cfc3562ea4992b3292648c,
  0xae8e13258a9afb11544eba81d06d6454977f820d2457c65054241062ab2a0a1f50ad76489f0cb0918a355052c5663ecd7559711aaaf42482b0457ac597192324,
  0x55295aa4254145d9313082c654944c8cb554e196d5414fe27d2f2c4d52368bc4d261177dd04399178aa7eb11966299a32d5ed505789b133ed82575178a9059fa,
  0x4314e2baa76557945dae56a941168da9daeb30d7166b8c154a58ae429cb35560a4145992ed1588b345436b14d115d49a867fd04b1558b8a1260aa3055288aada,
  0x4143b292b693a25da2a70b16898b
     ]) (by decide +kernel))
     (br 92
      (chk 8 4 3 2 5 15 (p512 [
  0xb87923888469613050305444a8905565654beba8bc8cac902a8a229752857c146794a25e87a2cda8d232828296a29fd751791a4e972a25ee7e8ba4e8da0d6313,
  0xc657c9d0965ac49382aa349d53966cf0cb24e0a345629c8b992ed750cb19791b0b6cb2969da9dfe888a6d3d17116cb106c5948c528662b2c7d91a7c59893d2d1,
  0xae65a0422ca760a2248d975d0c535d3988ae230862a471110ec140c5c65c249c909a6d44ae945a1911358a790687a156628e88a14554792a534a522e59c8c81a,
  0x6649523691c448888f2cc79b8882dc51111647a35
      ]) (by decide +kernel))
      (br 137
       (chk 9 4 2 2 4 16 (p512 [
  0xcd3982d44ad966aea2f41628951234aaaca8a6445d5d55a374110587846c16a2b1282cd0c24295da0ab220a6d2ad8b58a2da231f052bad725a2cd6267b46772f,
  0x5398b77408c22aecb29d62ab9392d234a294e939594aa5ab168ce4225026084ba2b413051622b41668c922559304ada894f45c8784ea94b31ad56c124648c919,
  0x9614acb35c1955143ea66aacc21f537d96529d326ab1453a1e224951c5966b91114a8162aac5290f4aac65a28c8d2c696a7eb1293612c22bd232253f4692ecb0,
  0xa7e1636520a88d76323fd0f4fcb1a891942a9597230f788a2aa090f3ec7fd2c7fa5ea6a4cec2567ea3857c5d77355516284498b3f0a5bb9635121e45ac69fabd,
  0x788cfd8a5bd4b162ff0ab504b18ca235d2a33f27ecd68866d055944446cfcaea32d512a20a2e234cd1e4da1569557ac4a8916354fa18aab43858c459a9308da7,
  0xbab2a50a58c8a51f5ae56b2692204b1324a0c54d566c9c6695b16645d3c53966af8b99e2b67e2153fa88294d5b795efb2caa095e6aaaca8acaa09ab5d0a52ad7,
  0x4e812c54a971626aa7e594c94262eac8ab282325661fd2e5954b190c134547829933fc9941282a399e52c24659f6af87862e1e9933c7d9470ab51e8315c9b548,
  0xfb56e2ea9d3c7fd0c888c920a649fe54d1739ddd5ba88c145d2d3f09da2a82828b143cff33d2a254458ad36933111
       ]) (by decide +kernel))
       (br 125
        (chk 9 4 2 2 5 20 (p512 [
  0x1192c1097119b7a9c27cbe45a8d8227d56d71453989f12b593264eaf9483063262a944a48d3554e2656612960ac3634254a2649f25252d655e3051964c9e7749,
  0x454551d6316268c9d0f9c868c9e76cd09ca128da04103194e54ad511535682a6d645861e8dae646d7366d1c66a3660a722bca521e32c9939455048d355059697,
  0x4a98a9190f1630993a94325612c464963412d6c7a1f2993a9eafae95b53cc508fb7cb6a6455af3b15e19252d84b1346122244fc8d658a52653f33d2b11919174,
  0x9622941d2c52a324992c7525f3130f2722fa1e9f162539815852914eafad741b388aa9e1e254ff5d2da304c497cb13facf3f93abc2aa828c14f91b27324cf444,
  0xd0f9c9392df0f5151b29f2796a94a796f9f96fb3c8c9c93996a36196327521fe9ea8ab656ef61674f50c53a2e52aba3696c5d3fa2a12878a09636f16389146ab,
  0xd15aa308120a64c907b25d3eab94b5c9f93262a365843062e55984976b9192533f12a9fd9d0f182ae8c52665258612812da45d29568972cd2ab1938b99ae69c5,
  0x15924c93f4f8a18b4d9d7760a1f5d3983fa8f3f15a55a5c3facd0f2707f51e7f1b04154629d92c12b44153e324d19faac84a2e99938a8a969cc5d279691711aa,
  0x254c54fc9f87362ca51912a4
        ]) (by decide +kernel))
        (chk 8 6 3 3 5 15 (p512 [
  0x2265539035455a43d2a445131712948c56a34978ba1e9da2d9620440b4c34c8b40abcad2c51e246ae95da8a04206d743cf71115657a4f172c566304c554612a5,
  0x38b196c242ad05275fe1564eb064e9d8939274ee06a7103a7aa349252a8a22445571722e29a69a8646d3c93a5f1753a05ae48d27252939af032bb490931ec9f2,
  0x7d27c3251a4ea05116b8a0a7cd554ca7658d70e24fb2cc90de6baac6a98b5b8b86d0a72391e9558abc1ae62a9cb382895589923fc6b94165d7458c5ca6b25499,
  0xd14aaacb139891c5cd12c50e10f234555acb1264b62249d056483eb1446adaaba6832b04b495aab4b864abb274be2a12ead10256aad66d71669193a5593e234,
  0x2cb4549c36cbc59562939ccca8409f5453564646e2ac51624e98a274799398153652
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_8 : ClosedState 218 (0x42001008000000000000000000000000, 0x2000000000000004904000115ffe002280000000000000000000000) :=
  (br 80
   (br 92
    (chk 9 4 3 2 5 18 (p512 [
  0xcc641ca3237a3695a2cc78b1958a6837d8a722c3089558a729db2c8296249d4efb91a7c4a90b7d861414fb8988b45cfb1f70bb08951c4730814169246bed3f35,
  0x4f1f66f44ed61be462c5fe575234654f45e5f2b9ca944b95d5291b7f88d0d61cc6145926a50d620a43d3d1658c54529f4849091b51565a54829ae978c9270ae9,
  0xd34b38cc76564bc9da7e95c7527095c65798ed46265e42c4da40c648b93f45e267dc8d0b29f2949c2968ba2d3b6b829d169dd751720b4f89cbc5767e8babe939,
  0x92f43c81426771d1264a56224d1a32d3b8ec9e322cca7a2e59cbc2151649a344bcb1a692f598fb85ca49792928f49a78b14652f9da4f152d6187b8d260a0c2ae,
  0x1664a57541491aea82a53197d89789a54b09f6b684b5865224e7fa3487e8633150a1a9e539487dca45395d45dae58cbc4a52f459268d08b98a8b1ad5b9799691,
  0x1393ec9d0af898811651a4ec8c9715589a2e7d87f8b31dc641ff134594f554a4da85
    ]) (by decide +kernel))
    (br 82
     (chk 9 4 2 2 6 18 (p512 [
  0x5a764eee32322f2f29a5364e2065f4920a4be7648d4f7f9052ae4f391f653af256e2e24f4b4be9b2d29e628ee3ecc59d8cb2ae4f2907f605f632d6297acd2b19,
  0xa762c762622cf71175897c59c4c29aa74f9aac52569792f5f5238e897d44b1585434ae262be4f5d23a3ed27c28ca4b96709166589ae7d4093b12b50d9655c9c9,
  0xc120a8d50cd52568aaba6710597a5658d447da2ea48c936cb4194851969791a6db883a0b13698b71ae92335cc5a8ce4a88da596924152bae91729dae0c22da2c,
  0x8d732d1dae9171818e9f62c64f5d11e4bc270a1d192b69051e59649df66515e589f47b8b1659927dab424c858e88ec3caf1bd967dacc19ac6414f71fd3ec5368,
  0x1458cb588cb21d2e79212624c9c2a240af37b2ca745a34879960955a8511da5962116b1184851a98a21cb19c8852360a5f2c8cb1aeaec752f1163f9ae9f08265,
  0x5aac8ba4e7d86b4ad512251d5594f53b1673131f6a9a723c9565397510ec597897d747d3ee0a4be121aea4cbccb0a4a1c772ea2ea2ee31d22e848cb438cb23a6,
  0xd48ea5a4b50554d0b65d2414e738eb16a225e3066ab2d24c58490b23c8729c7d87d90c7f368928b23a26a3d96a565864e87a5eb324e9692d49d2fb9881448c99,
  0x1cd4b95ca442d2382a964ad9b39628a5ca55afb085cae3a32e6a32d2f4d61e4559245df62e29abed0f938d51b4c94d443d967da967326a64c9c8b94e7da5e5a4,
  0x4bcb48ba1245445b350919a6b91295aacc14691b4adaa1af2b9d865d2c8d334a5ace94a5b6d2cf39938af15f2b29c894f8939aa49e5a84d24828d53ba9e2bd3e,
  0x1053250b0af2aca782c74829a73522e8e98b510b33250b82a2e6994b4158a52d5b2922e9391549d1752d8b3920a416923c9eea88a7
     ]) (by decide +kernel))
     (br 62
      (chk 8 3 2 1 4 17 (p512 [
  0xb9a2753ed5a9927e5495a53489689238c88115a68c8c897d835932ad4ba7c0da4ad56826a8813049395a66ac48292a9f7d88cca51d415ae4ad2744d473353315,
  0xfe51c15a22cdae931054a52a6690a42c46c7459c6eaa2c4b36884aaccc115e2ccc14b6575507523b0558982d18997541493ce482cb4579672916259b45f63447,
  0x7dc8d622a5922a5ae8709558864d25f612ea96b923689d459962a489cb544a9ab197d8b3194756b905255a2811023edaa344cb1d4950a368945628d0b358a921,
  0xca3ee16b33544650a3ecd111685369aa0bf232cd2a3451935448d3f89a14c6574466464ab44bab11f60cb898af
      ]) (by decide +kernel))
      (br 140
       (chk 8 4 3 2 5 16 (p512 [
  0x4354f236849aad1a1037d20a89b5566194659668713a2cc736a93e812351221562214b13552e29d0908d27cb17fb4459996345624fa1c658a99595a59abe471d,
  0x8b45d0343a4c414d57f8d7498a4a83051ac9521e2a20acb29e469fc09542058525e0a126811a24b99659ac52a414ab3ec951056895e53c8c894697d5685162c2,
  0xb568268a04378c1354c9399ae4485d1ad2f354ab32c4ade62a8d22a608428cc5995ed52c92a688d5166354ab7dd04d140860aac893551a871aa46864c54b36b8,
  0x3558235c659628b10a2b55efb5e62a22b2f3042bd67411f63798268cec32cb50e27485226d5448d7274850ae9791642836b5d926aaac216a2aa8850667daac57,
  0x224c1162d1117559622c49d7dabc504fb6a8b115efb344ab4a83792e8ac4d0a8715a4295e6a96249905
       ]) (by decide +kernel))
       (br 132
        (chk 8 3 2 2 4 15 (p512 [
  0xce5755648c14fd1b12a96b144d692fb112325822b54959cad324146bcfc4ae0a56956fb4bd3e09596a9ad158c9c5893a35caac4cfb1629d3a8fb32868ac52a97,
  0xce5e19755918fb414ad344aaa04aaad29f9f699236c99a93520a992c4c996c4c524d189a560bb4112696a060a4b541226a1beca0a6b2b469058ea5227e608c12,
  0xba8d8c927c85d5d2d39b04cd156504c2b30618299296cfc59982698cd91891a0491a7e6a204b196b44316522cc898d89ab3646fb1ae35caf1cd566484cb14ad2,
  0x4c9cc264c94a6
        ]) (by decide +kernel))
        (br 142
         (chk 8 4 2 1 4 16 (p512 [
  0x1498ab2b4438755d14e810b62465b6689743b4456b5c060d262f6f4fc9796a0b0b0de579a2b34c887d24235499a98a918c51d53258b448a9663153258d3e7313,
  0xb345489a490baaa049686168a2ead5594129c82b45623444d50545692aa94eab46859a2ca727e7fa5e91846b5ccd1ff4119a628eb519586f21cd544aac6890eb,
  0x6b4d52328291bfd3e3344ba477919b0b2cd321548d1d562d115e48d96598a0a5a659674f4394124675274355164189d2cd0ba0aa32b2a65494635d0a6aa24628,
  0x66a7c9f8ab2927b8f32d4f932ff22a608ab6588d2ac992cd4e93156668aba9ef74bccda4cd4629231aca319b352930546849b5cea0e6d70cb17e822ce92cd409,
  0xa1a82af4fca715a8598a25cb3bca64
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 15 (p512 [
  0x29fe57a64c91ae628c54c9a218a4cd564629e57acd3f315238b955344c5264b10b1368c4a496644a4662abe4e0ab62d2ba0d5491a1ed1132c51a34f97b367313,
  0x3c2b555918b325f492369fa5e65d544cac2a4a2ead66cd6a2344416df5115e4fd05659a256d24525aa64aa4a097132468a1741938e65596965115629f6d51a26,
  0x4ade44c9156ba6b550fb9faa64ca4697868aacd527e91d54a49554c9a2b0ab66a55497a6b1514fb5a6ab31329782b347d93f24f6b5988b4b8c5355836da08935,
  0x29ab36923355aaf93bec6b99214fb8d1d53938b3325154148abec8a9668b915938cb3465656e5e3252ecd9a84acd4c522b051439aab4689156284ccd575234b1,
  0x831420b5e571543c6bb348ac8e76252a5a0aa092b254a3c09549f8d14156d3169ea194746c23e3735a490b3152359d059cb349593e668b6a3687954235922367,
  0xd9a94196891b3672d1064c5413f156295b292a6a0a86858649836d95a6a45513814b4aa53d415442cd0fa4868c5e9f3519645c64d3d3542e57390a0d869f2366,
  0x38a0ca52d628cd2647956c5c28a2e1028b6692f4fc9fbfc9fc9d563050520a9ab24710aab34b53222cd315645e04a0b353f1b19a166cd8d8d748c5995658646c,
  0x3356b1ef3b12db699b27038d259269882ae8a5947491054f1514b45442db4aa10a8ab259a3352d9
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 140
    (br 74
     (br 148
      (chk 7 3 2 2 4 13 (p512 [
  0xda4efb5894b3dc539f64bd431e95ac114f7dac62e0b2c515d9399efb1f6519f47d92f1f45962c5d02a51f66786125e3e8b2812c54a1f72745d0f1aa831e55eb3,
  0x9df6204c162ae47d8a623562499aa29c8b94efb32e46678fb27d2f24ccf2ae2aaf0a3adb81a7a7627653e9682bec7d9f47a3ed5a4eccf0c220a2c629f6a78889,
  0x117175043da222aca34fb147d11619e9da8b4745ca2a1e9f18235962a3c
      ]) (by decide +kernel))
      (br 89
       (chk 6 3 2 2 4 10 (p512 [
  0xa49d0362a4c4996233d723555e12eb12ad0f2312e67862b5493579172e50908667a2afb43841b54b125cfa811053c852e9afb22b051f6e255962a51565797311,
  0xc8aa872e42ad62a09a
       ]) (by decide +kernel))
       (br 62
        (chk 7 5 3 3 5 12 (p512 [
  0x720daa4b8d13ec2e4af2f9159d9bc579624e9468325e0a8109323d625198222c7da2624917055c8b1539aa8d1391728d4b5135882cb05052bcb10dec544d02a5,
  0xfb2e45794e9f1f643c4ae46a6dcc91926574733ee0ab94194eb10308f257b058a58b547d9061f6a
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 20 (p512 [
  0xa25697ae513162a52bd1e32cd1184889725894368c8c32e7234d62a50f63455f4be468533dee19f050b15c9fe6599c57a8aa0d0c5ea86a510f6599e62a4e2a8b,
  0x5cb119669a946890265c242d8e24ec4d2e8f1a2182cb7f9f62569cbecc54bd722c4ab1aac51642cab50e18a2c9cd5e0e63957439a7630c4446ac41ca2258a5d4,
  0x87b2cad2e429d176595a5ca348791769a269758a94588d12c4815c87dae59e578fb196629845c98a65a0457ac43f95ed3528b1162a50931b54e29abcb98a8fb4,
  0x5eea3c5cbc8ab6291743df6a7888d520a127559a74d416bac525aa4a2a5255d11582575394b61e67bec49df6414f765c246594b4bd136291343ca37dc5d02276,
  0x260962cb2eaad05f58ae46a89f2fa1ec58b857b14b924658a5acb24efb84a1ca694d93a5e18a65d365a32c5915b454b43146864efba6887124eccf1132fa1e4b,
  0x9aac5112cb1a628df665a9d022571729c3793ecb2b495ae489bee222767da1ecb1277d91ab921f1758abc65897c4cf74b4c56890f4b4ab27c96a4eaf7d8fb1a,
  0xf72320a4686aa9c762ac8d379b428d8a56a9a65a24e618a7d8d67ba7c9598244a4d722b482b44cb0a6ac686b920aff4bc24828cb11a7dc1456af44fb558245c6,
  0xb14994632cf74f90f0cb1ae4e9f13ea37d8899f63ed3f1129aa2ac62eb90688da6149e465051232cd10d328efb53906354ff5193b49a5ec129a354bd6295a59d,
  0xd529a8aaac20a8a9312e60963938a291e46d12225e888d04d1a2b141be76878a0c5453a834562891aaccf15658a4c3da7c69a5da269226678
        ]) (by decide +kernel))
       )
      )
     )
     (br 66
      (chk 9 5 3 3 5 18 (p512 [
  0xd02a7913ad7324d50a33c8b6a5408971468d9841bcab5292e6b1721e4b1194c9a7b2e930712e50f97a5291bdc37879498ca7b9928f1ae294de329564b9fd0eb3,
  0xe8c9222b907958a22a514b29878a514a55c4cc90fb3e90f5c8a947ac45c94aa38b92311e87ae487a94c92adee226294f6c92adae2c45059252b5c3cb44c59786,
  0x36ac4c51295454a2c62a29c52c5e46ad1625c8b11ad4a4ba059607d24ca77fc8c50d7243a5c4b8b17fa7da28b1725286f23cf263c52d7d298d8a73ed41226d14,
  0x1723dd135ec45122e4204615ca94b10d6204fb5e962971ae5cc551e35c87222257516b9f6a50fb89c8ca0c555a3546ba27114542e69a91a045c95a87628388b9,
  0xe2fc8c8f688568a3412c458b453e7d071454a56b89d10230a9445cde87bec829f645d2f4ba1e8ac4d720539b5f6b13e87dae4d710f899ae974181c57a52b5cb9,
  0x228c1d162fb29d02a51f63eccb0bea55c8932e58a3eccb344ee32cfb1b4c50593ca5d151f6a5568ad1a7153451e8702f8dab923d622c5525047d8dab15698a09,
  0xc847a1eb13fc7da8268b5c558e25cc1422e49ac5726bc4d3a972be36ada3ec3ca9a1d1636d48e221b4c24744ee3a7d96345162658a3515255a082bd2a51d1851,
  0x73230935ca827f8a0a5ed71f6b98dc54348bd2b4738b94e14ef728c38cbc81c55ae1ee89c45728912f2b5452e51d6ba2e345fe3fcd717243d634d29b79172713,
  0xa727d7a88b5c731aed110253d0f58ae417c591b4c55388d34462a7ca3418d12c55a29c9314e68b14e62047d97c6d14e14e477fac5
      ]) (by decide +kernel))
      (br 151
       (chk 9 4 3 2 5 18 (p512 [
  0x2a2a89b5e8208305454af58882b3c49ac5a28f15222d51528d52c4a5162528f4589aa102c552c3cf22046a91687151538c2a5559152959215ad71f4d52e52eb3,
  0x5d566788708b1ed722ad3b54a360a15232a36822e48758b444b97222c9733c52a2a22a8b5f6ba84a2ed70d31e69a43a2ec50a56b98a35d2f514094922b134246,
  0x6ba7d1333d8212e811031321e34c9f40b1456d2baed56a2574b392eaace55158ae434222d4314f4f5e517529298ab5c94a92c5609153168254562ad14e234873,
  0xea5309262a4a52764ea715658e2e3e8de1e46f45c4c5794a269dd02c5212be94745a7628c8b8983da2c8727d8a102a4a9c8a89480a8b4aeba8bb5c22c8929d17,
  0x4e23ec1496a72308b294ecaa26c114e813e912a50c15394d0fa389828d2f6bb151168986ba1e924e912156a929254b5444a92bda08a493a44b0539a884e95213,
  0x5eb046088d2f
       ]) (by decide +kernel))
       (br 157
        (chk 8 4 2 2 5 15 (p512 [
  0x5414bd1297fd2e061f66bc9d15253750c57fc15132da8ed2e93412565be4e33e8e43d115045964ea3d14ca12eff23c524399164bd95729f2a60a1a4814158ad1,
  0xad27848ff415131aec7c754b46ca890f3fe965decf29a7d249391d49cfba699e8a91d8992765a5243eb618a6bbfcbd444305237f9675364ea3196b12a3139597,
  0x415463cd3d136b8d73249ca9aa529a64d9c5958259a5b0993cac6494a828a59a70528d4e35c204a982946a743d8b031925288128c87a5a0a89a5641513a3882c,
  0x44cff18a44dfe6ba374f03794a45c4e1efb0a8ae4af53e1f29197270b1b79394b482b26a6dee9e59c8a97a22b75
        ]) (by decide +kernel))
        (br 69
         (chk 9 5 3 3 5 20 (p512 [
  0x4a38a3d3e56a1a8289a722472944d397f923678ff87c548e90f34562828a2beccb438a77f9090e21263ed2e0aff6b851e972b4b496c3c53a8e8f2568bc8e2697,
  0x9f1743d1d197232a2a9cac649a62cac4659662ae267da043fd0fb8a9252d232c488a0a44a05eea398432c251b444d7251184c5888cb3ec35c4c87409627352ce,
  0xcf969cc628ff1627318482ae656878cb1053fd3e58ae47fa1c5c9a3131135c9f665abe463559e4aca33547f91328e2f2333d12156c51726ba746a9856653cb6a,
  0xad235aec93023fc6b3dd2647a26561056b9968d31462ab6521a3236794b2e513091d769af73fcc928a4ad0f23d9662ca54a354c51fe6b98b4d2864798a7da94,
  0xaa4a965623a028fa56a9652227531a429657055041c6566546d74344ca6a98a344c51a22296256b044697a588ff2c57fa5d3440857a4c5f27c65468c1569aa71,
  0xa79f694caca6a522cccf48e824a4529fe3fd732ba1dc452a3a7b9454165267d2435d1a62b4462858ab46291d3fe8
         ]) (by decide +kernel))
         (br 67
          (chk 9 4 2 1 4 15 (p512 [
  0xbc4c8ba9727658559948b8b13eee2a4a955a2b4a515252cb15294556bec52b5d66152a514a3eb044e4658bea58b89f3ea0493c258a2048d09f8ba1f112c5a32d,
  0xfb47c5c48d4a6f658cb3ed2724ed5598a2c5dae6888122ea50818baac2962f2310f59d5f27102d110f48e3a28e4e9f62ce4328715595227caf304b10609954a4,
  0xff27c2ad3c50d4f88926c51f6599455f64ea58b91781c8c3162632e3a59c678ca0fa8d60d14a2c145193e7d926c593b448bab651c57c9df62bc2c5aa2a289528,
  0x47889b04af11e4f8fe57bec89a870965823c93629622c596d522e2ad4ba19f6a518a7dab567271277d8fb65a82182b3c9d41628a1a956624efb4243298b41568,
  0x43c29f4b2c62e7ba1eb315a2b54a6a83d62b2c53e967b853d8a6ad2cf7a8afb4322e8d8931465f20d8a2bd4d29429686a2ae48a94aad7d88d8b1205f6b9236c5,
  0x106519f4a5c5c5195a5594f2a3455c95efb
          ]) (by decide +kernel))
          (br 75
           (chk 8 3 2 2 4 15 (p512 [
  0xdab4b91ae9332d4a5251d17a56a0c54b2d1e5051d2a68ea961e29d418ac4c3ed4a6a82ea04d12a60a17287a4e261f66ba94d50ad4f9aa5f519f46489d6b972b3,
  0x95ae3447d941288e493354becb4a4905a3c264e294d18b92b3ee46a30b95e90246a122e63a3fc51d23b7a835159e8a2e4539962accf24ce28d106499969d8287,
  0x414ec9c93997230ab60aa2d114a286b92b612545a2b123a408d72e68a4ad272745c97a51f0a512faa8a4e0a6a840e15052745c93a82996652c4ad529e414eff2,
  0x64d67b792629dfed717a5291aa08b95061214f79425
           ]) (by decide +kernel))
           (br 71
            (chk 8 3 2 2 4 14 (p512 [
  0x7c9d2d849052c48ea957215ed514658a9457a26c98bacc5e86bd1c5164e6bd850224e82166498a73ed5f278988d0af93d04199f6815190f2a7272cf2b58a7315,
  0x54b1314a4ad8a659514455b33cc989832a22bd234d53c927354a951a24519628e8cb0a540a22a0acf2743d5e3ec315aa8e9f488a3aa58986115e6494a41513b,
  0x930518ad524e82c24152fb8db3c3dc5cc5cfb888a932d6235cbd152b95254651c84c9d1b2568da2ef72c47da8d02a52727d8612c44699293192469f6a32c651a,
  0xbd1ee69b14b11f65c8b94f9
            ]) (by decide +kernel))
            (br 79
             (chk 8 3 1 1 4 17 (p512 [
  0xa0c529656d77b835becd742546890de468d520a4ad2369a0479236ce105a6b5c8bbec49a36a20beff24ccf07b17e568d8a37dc8c9194658b531541884bee1e7d,
  0x98ad13982b2d5e2fa31652a88fb95d147d86d2758b395cc8c20da946952a0840bed6215e6bbed471514982905358790cf7da1253a047da357228d5aa514aa89a,
  0x1ac11f6cf09da8a1e2e4a899668a34b16099e931ee389a284962578af549723dc2a305a2a34d52c451a7582274fb67a048298a17c495454e3ec58902315fea73,
  0xd10f2388a6688cb3455258a0c1c45693b114185bece94a563fe0b45355
             ]) (by decide +kernel))
             (br 68
              (chk 8 4 2 1 4 14 (p512 [
  0x249d2d878bd19630a9453972c0a47457b8a4a831330a67e4c5c8bd524e75119689a5a7bc3c62c0cf2931aa48e221fed51156ba34a5a48d72e502234ab5499ea3,
  0x1aab324bd1ae5999745328579ae84aad8a15665c5c6111d48e2e476128152bdc296fb35cc55e9aa2acd5468f729689af461529e48ea2e52917424bd3248d296a,
  0x563ed56bd1f42aab4598bd2a4ad35d5635d92474d74acb941a7435c0b538fb558a732c6baacb92e8ff35a3445d4514f6788827317c297b11a8a9415aab4693a1,
  0xff0fb2e4
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 16 (p512 [
  0xae9229c6b33c689aea325af732d143ed463f94e28caf2ca92a5182a08a7588fb51c555a20a295aeaf0a92c5f66b9a22fa0c295ae87a4c20ab1305a26ba8cfa8d,
  0x5b09388a90e23c962a73445154e548a72a65694a0ccb21e14a24d465694a4c415f6414654199635ca2c5d2668ce572344a92e491a5b751f66b851b3c91aada22,
  0x6b99652a04529854e182d71a4cb1af1d1af0941853b5d463fd2320ca32a4931566929cd7688d1156d709d579262bd562d1962be2a679a2691aa2c4fb35e56196,
  0x55d5059729117629a218aa745cd7344e72d2222cca56b8b1275962c5a2294c518a835cce6a2286a535494a82c50cba0a5b130d52759662ce61e930a57d8690c4,
  0xd237b8a0cac53b2d17314d19c8c52a4f722e9d272b914e5ca96fa2bac532c6286bc0d3a3e87b5c9626a888c747b354b13254b2b0a7274b9a5a0a294736b8a520,
  0xe414b36b8d7246653463a1aa58accd719e38a9cfa22629cf744cfa812c54a20c5594ad7344c551865315733928ea08cb35d290d541d0495d260a2f4652951746,
  0xc4589f4d720ab954a0c528f744cfb5596615382a2727a0905389a22cc59c14b1162af1aea33dcfa29c8335c57a1e6bd043d9f47154a043ecc50ca0ca0cc0a055,
  0x412c6065f4d75497d57ca4558d732c539972b54e0a1966897d6216652cad5389c9c9399e9496228c629a27b324fa4ad1345d5e1925e8bd609ecb36b871282512,
  0x117162a9162649567f8a535e0654cac7da062a2c52bcb33ee57231fec29
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 149
     (br 92
      (chk 8 4 2 2 5 16 (p512 [
  0x989dd3ca7b0ce51d89ac415c59579665e9671627d2cc116a74d5fe9fdeec25558a33417e8f3f7d94547539272ff688574750511d4e4fa8320aa70539fbed3f23,
  0x9e8da1242ed618b1146c28cbf0b52cfc425395ad4b271675951593cd49aa9e88c5df69f0979f83ec744ac460a2bc5b652a8cfd2710b4093f8896d52ce5f612e5,
  0x52d1e817d89aa73615262642d1b45c85a0511a8a944fe121831d7f9099a93514a8b8888b1ed4e2554d5151d0f24aa167b0cb4692a976886b5ac5552a82835dbe,
  0x4fe522734d1150b40a22445394546088588d3c94a72a4a9c4550bb09f60a5b437d3c62cfd17116a78a58e68b25ca737b043146db39174594f12f3f2f8d323539,
  0x40cbcf72549d08d5392a9f92e4ec14b88a7d356d88a12415355754b29ab6c449fc250227ea326b4ba8bec29ce288c4cbaa964ed2f
      ]) (by decide +kernel))
      (br 86
       (chk 8 4 2 2 6 15 (p512 [
  0xdd2d82888b32ac55b2cc58989aa97112c34938884becbd58888871324e67ba934b4593f48c4fd2e64c4cf749e76157132c4a51629713551dae44cb352d2ea32d,
  0x2d82888455928591da896994b0511698b1315f689a943f8abaa98a1753f92a8be44a77d9112127f829cf251c26f31d0ab848ffaaac33568c8c629f6524c50fa7,
  0x66cd6c260485a368b9d485a49350c18ba8285d2652227498ab2450e128d9a24452745d06a2a2a2bd1735c959496145e6a4d452d2a51b5c93abd4efb11526a8ad,
  0x629ae3351159c5cbb9112cdaf431ee3e885bdc8da2a5854994d1c25e3a8d9128ba2b35157116bb4c84af24491156d41226cd9a91ba28aa95588d0551141899ee,
  0xff182adcd5291ae899ff111065989d7f927444b342daf6f0cd
       ]) (by decide +kernel))
       (br 104
        (chk 9 4 2 2 5 24 (p512 [
  0x650d5b91889c8d5b4c9091137faac29dae7f8a1d153295608cd59981425552548ea12426ab5b5342ad853a1eecd1a4733fc8292e96d6ca4a5b4d19aaac8d5335,
  0x539446aa5045051155b347d22696a22aaa0ab1b0841c254d14f414e48999a429092134fa2c5c46bdcc88c52154e7da7ce7230e67f94d56cadc5d2e1ff1746cf,
  0x51d2ed742516223052a482a64f72c44b962b0c4e762d6b4a9ad7a8cb454612a09053fc24e8a6984ad760ab116251a7cfa62c669957f94e97c754d4b42c53f66d,
  0x15669c74698cb1f60a42d945890b514fa5c6695627c9fa4eab2a48d84cd3d3b88b3682a8a9284909a28a6b5d3f49e72fb28e217471564f94e8d275ae3e839956,
  0xb7fb0488a3685a7220e0a69cfd569f1fe50d1734d054a9524753a25417c5be828491d9a49ce70534d6223a88b5ccd1792ce3a42a2305222d34c81ca73111a717,
  0x2598b314655a7e35d67410abbc9671182888946c1225a634ea29903298aaab354534d573908ea22d76088dd05110e23c8df3f2222554ec1828ff04a9a682890c,
  0xd2ff12a5391144966d7196599ae4ea3660c9c60859b34d79f91b97c4c5893a4a84ac462e5fa08a0a549d6990918230489a0bfc469127f39aac4494e4fccd35e2,
  0x42511214a728c4fcf68d088b356647511a6a0cd32de2c4a98e93f8884184ad346b29cc1224
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 16 (p512 [
  0x49d4098283292167ada241b4814493ac12ce825044251123d5646123a0a2eaf08e9794e7f2833f9c8892ccb4aaa8bb0b23a89415dca4b0439d448b96aae26c5,
  0x7c3bc8ca58a5d252913937c44a4a052aa507f49e8e57a2e57e9627284c9d1752a9df61168122a91af459a2a992f2a4a945ad669194a389e4c116648cb3889115,
  0x9c9a73b2361c4c1a5d465a12ad716f4455e274ff050d79fa2f290e2409054fca3888ab1112babd0937af439b541ccd73787322cfe99212556ce40884cfd1788a,
  0x5034913b88ac28593f93ce60a2ac4aa2427d2a1324eb4c651e54e57b046095634d135b0894a9966989f60cfe822ac6d28238d2ca6aea7ba96732a4446728b282,
  0x4c159bec9f8a52654182a5a6086690259aac85a94c165c4c2d2a52136b8e8a38a9559c8b0ad769948a78884c8b22ac4ecfca74eec3291a655d3427d5342ca7dc,
  0xaa16a582d844b966948bd4a50246da682d048da2aa69419488b2953b5166ac11823063682a8284a1693cb4a5884dd505a0a6a51d0bb8860a9ad749d4e0a6a0a0,
  0x5f34d3b3347ba964548
        ]) (by decide +kernel))
       )
      )
     )
     (br 137
      (br 75
       (chk 9 3 2 2 5 19 (p512 [
  0x463a554d197ae61e584ad194714791d4550918481324fa0fc8f2ac334733a97a6f3fc55b4491a1eb91fe97b251243cd14149cab28ac8c7d1f691c5c97cb52a8b,
  0x585668f234b46b6890504e9dda2aa94e56c8d174b5fe2e4bda7696b45739792332c7da46b915a14572499dc5693a5cacc4c9727137823a722b4e6d132c9aa2a3,
  0x82c3c368734b54eff55865902d12b456b3d0e0f21ae5b1a2889032d45e12ab2e4cb33d1a25a87d2452616812eb115289c8e6d1182848ad918d196a0cb358a546,
  0x2d276848a320a83689f6475054b4a31cc3a90ab3304688e638ab5324e484c151d1f687a4630ab54a649f456946102b929cd75e86b15d0b1bc205056bcbc73102,
  0x275156736b9111fd0f23596588fb4ec9a8ea9daae4d61f0925f51aa871264a514acba496f4ed5115a0be87c194e196559466b9668721e8b9cccb351ae43c15a3,
  0x39733f04cd04ad454bd2e67eb7c9df628cb30ad7d9a254899519265996c275a259aac7db2e460d6b93ec7daf47da647d89d68aae1e4bd92891568b94a608e221,
  0x3f13c7f7dab5061a27d96c4b5193f0815653f9a8ea7db45561fc4988787a5ed12e567231524e88ecfd0f0ee8d5692317c4ec3c8f52b2c939ae7fa5e275a20654,
  0xe87a748b91e445391a31d82a5e49c38a4d093ec68ace1eb91fe8790f93a5e2acd13ed4626a60c9d1d4ecc941ab4538a283ab129c52cb61633f7dae4115b38ef,
  0x1452a43b8da9928c6084729d39559468d162851f6195
       ]) (by decide +kernel))
       (br 92
        (chk 8 3 2 1 4 13 (p512 [
  0xb29d1a273051a28d8e9119387dc9d1b1a52347438a224560a214ad91a3438c3c312b2aa7357d88187d457a1dcd117a9513b67d1515111aac751b2728dc9d6283,
  0x4fb5e8544818ea127949c3c57a3a879f6b1112578cf1a33b1623b94f230b153a130f4989d292a512a5294e2bdf66d10a39c3cc11619c8c13295b1545a34498f,
  0x45ca348c6441a6c28137a948ab3c4a8ca3c94e4e860c74694988a99e814457a4e49ca1761116b0d254b0526aa8822e3a539e4fba49351a31d4bd9e2
        ]) (by decide +kernel))
        (br 74
         (chk 9 4 2 2 5 15 (p512 [
  0x3c8c4252336835d053944488c2512ab16244a4ccf0a94499ea319ec11aea768945294bd0d19ac24b10a9aa89aa5b6bad8ab85d04156831518232d1252c455a8d,
  0xc2b3112b9c54575439f9661325ea246d49e1e46e2b533555613faa97a8a92da9bed5a1564b54136a8a67b4562830e21c4c128260a25ae152ab20a9aa94c1658a,
  0xc53449f92d7b94a34511919b4a48aa629a289559e4315020fab3166a94c8b3678c528d7a23749344599aaa9828548994497ac53461e3442293a891b42e912872,
  0x889824258a28da214a67a0471116c1346921a2cf1a32330462a9460a82b0acc51c460a35425ac24495ab313252a2c5048962a4e1e2645f29432cb3408e22fd24,
  0x4c2c8d8a5987fae62f692b0d047fb44a08ff274a368aaa62a040663d9f9fe35cff50d2368c45121f6a0c9cff46c32cff56cf79fa1f2d1667dc8c68cbd5aab0cf,
  0x714c518b332e9f41a48992f55a68911354713450b45840cb52f282408bcd0482c5132d11a262a8c3898a68a2e0a6f05d1d5051f723368cb237152e2a53469241,
  0x2f54110e10eb34c97b49146d128288b3c29d82a50a32f6822cd122987
         ]) (by decide +kernel))
         (br 62
          (chk 8 5 3 3 4 16 (p512 [
  0x7482a153249acc8b0fb599825899ea36888aa5ab10d1589154cc3d5a830c120b4151916344659a2b126439b0ab0d44939aeb0c2465d255a8d12fa28da22e5ac9,
  0xb4a57d9bc6699e938a52c65a24ec508549946b12bca7274a5828919a282d05492952d25acb1cc5394a476968b24ea4a4e1e7915210254905b9a64ca48c7d9052,
  0xc110a628635195a39a6487b3c14f414e64e91b54408a0902992969e08559a65a222438902990b34cb4485a
          ]) (by decide +kernel))
          (br 86
           (chk 9 3 2 2 5 16 (p512 [
  0x9e8a9a90944535aa9a2fb418fb2467db045f2247fb5d56132732bc5f35d1629296a2248e3aab65828aa4aed0ca1d84a0997498a9510cb88916af1aea8d254a8d,
  0x647dac61e46ca0cd5531172c6468da4f61649411154c90a7bb34669fec79927324e3ed46875592d49cd133c2cd325eaacc9a4a0c48cc17d8fb225aea484b51b4,
  0x354fd270bd9aa4f410a728d124394a45cb55622ea0cd44494e4ca832d64d24678cf5799a11ecd58847b351734532264b122a679628f438546aabd15162941aaa,
  0x96f3feaa7f0ae9aa827fd0e461931122b41939410c5a0d54d1978a73ed1721c9fa82a8d2c588ea21ca72950b84a83270fe629a29922e5aab1a21851639996197,
  0x2a0a3cb17da8caaa5e968a519a42a2f234551b4b5f64b45790e52982794bc6f3261e8b1325051bb0a2a8e851474cbaa8cb3ec8ecd48bd04659477d98b9716f7d,
  0x29c872c41b46f225f664864c454a10efb35c9d2147da94ee294fe282309624b527aabed1eb310e8ba9653843abc6f214b6982a52f4578c
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 17 (p512 [
  0x695236a4635d326781751282982ab116a326a0c4c9aea74687da0a87274132b335e0a9312f439414bd1b58a2c829ae54883589124999e46a8c919126ba9d0ad1,
  0x56458458c59389eab51a1d3a1944d0657f90e54511a2d0cfb0da27293a250e9d33460a4635d129928a21c353bac42accaa307548d56678ab21ccd44aa421d826,
  0xb34c88286746d6691962a9204498da51a649f9411d54558a2c89668a327e7f94122481584759a95727f2d8eaac1ae7d88954cfc4f304889f723062cfe2258c9d,
  0x2bca091791a3a52451d2ca949e5a1bc2eabc7f9caaca5927a4a9e3eea22bd830f41a2448d261fcff14645c75124fcff1067da1e55b04549ff2321697a1e9d916,
  0xe978dac11235e94145d531122e4b682979119c860dceaa1fe97d0692812f25b55396a928d94945c8548e3a97d455623a24d7a2f4c3410ab8eb04f2132b32a4bd,
  0xed564648c29dfe7da6454932810fb5993a871325793a5ea4c439024293246cfb5494d074f099a0a225e94a45c6587345cb5273792748c54a926115e7fdcc7fa4,
  0x92798e9491498a8fb9fd05110f2c1938a0845def0e6f978fb305551e42bca5305f63060b3f0a55994645c5c505f682897c16a3499686a8a559bed051aa59951a,
  0x79a0c8c48e83151115293224e54cb5232831555d149faaa91a1e8aa928dcec6691149d23528a8a22a548cda8ace48b88acfd23a0a1e2649d60cbc2a6812833b2,
  0x56c8f14a3d21ea919a4454a26583271
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 164
       (chk 8 4 2 2 6 16 (p512 [
  0xb9397351d4f346122cca73461f2d0c1528a52bd05a78ab2bc6aa16a543cee51457c9c43d838512d5f48d6097d51e834f4a83ca4e60a944f99e15c834f2357329,
  0xcdb09a2b99ac9c1769660d6793ce4314b90da6aa26e643e7268973256125c4d19acecaca362f44f94f4b2b254a96a3294ad8a554c6d056b9635cd4f3446bd2d1,
  0xa0abd2a545593357317132264a5438a3d05462958251cacae2bd294a0adea3d3d854a96d2f572177b9d644c97ac5849a214e8594a6aa8e8112e59952d1584564,
  0x33e8ecd514d70d74c9892cc68a1468a9e54b5c
       ]) (by decide +kernel))
       (chk 9 5 3 3 4 19 (p512 [
  0x614f2c3355c98b170cf45d4566a77239c8d14ed3f52e5a2bca5102a0879506ce95132cd13f4b0439636194a82ad22e4feda2c4cd9ca1e84ae49fa5a84b464f43,
  0x1e82ce64f4f19aa0a8ab0945296aca8e5a6da584628ad43d2c956ba8b1794a7619644515aacfd1719a19a7f9fb142ab11678a7d862e53e8eb91456799a84b464,
  0xa82ad0beb915b35b0ca44396266a3684941aa8a52bc4a89541a7d8a3349ac25a27f21252972314d120c77379292b4d14551f47312a0a7e314d151d9a345622be,
  0x4a32962f4b0388a3bec5dae43e7635ca35688968aa42a5af3996891a9b6f4d45799a1063d8d76f9f8a9334b1688d14fd6f56d04a2a82418b5d1572294d50b19f,
  0x28a91a294c96b8ad8488d325521b46ab1458ab2ada38ad414c534d6d9d841b5d09a09594166b61948b0ae4b4905236c252d1762ca6722eaad43d3b315230adab,
  0x3e4556567ae4cb1fc254b932edf45888cda8cfc9da12668cd19a5bd2a65cfd5a68d045c99a2a2cf9fcd64622a54cfd0f5753b45c8b8a2e0551b48d751e0ab90c,
  0x55515bd6366858ae4d18f6b69724fd35578b94ec2ca6c3e4f390354b193c2539ac9aea59092de57a730f35ca3c6ea615b592bd839acb4ac827d1b3f534b36881,
  0x62d0462c559a1fc4a996ad578a2c45515ccfc2bccd1bc264958aa04b0a1266d748aab49fa36d1a0c9ca5868973099f8d5a38d123656d064e2e453c9e473515e4,
  0x2129dd744b8aea5d0e162
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_0 : ClosedState 218 (0x42001800020000000000000000000000, 0x2000000000000000040000015ffe02a282008000000000000000000) :=
  (br 65
   (chk 9 7 4 4 4 16 (p512 [
  0xbb3c5e94a678ce5f409012948922657c649510a3354a4aa84524d1a790a2955914a9d2560657c14de1dc899bc5f0ee47cbe2170337c144a94aa110294b3d328b,
  0x223893a519923ec9447c9e4fa2460a560a19c8528d429910b4c4ca47d3123325288af0ca5d09d2f94e852584f17a5733c296329d3a8859535f45c2d8a72750b2,
  0x6f17a276a5b3c9f819528117a3e8de93067a9d2581a9417a4096ca329697174e8223513dd4ab909253cf71b27c4146740d7a5ca750b192023b8e228c85448a31,
  0x49d5097a809dc8299e285933d92a63410a35c99252c5ca7c7b326062e47b8b8a5122b91139da968114a2952215d3f1b5e8819d4228be6793e0c182c9d03346fa,
  0x45ea5277928a523685c5d12c94c43254a2969e988c91926f294613b8c132457275122148168a842f5a29e99246d4213d8da6ac9808a9254428bd2860a4eb4421,
  0x9e9a3274fc29d7268af43da946793e276b953c7c1c6521ed4a4257a274bd296a2244a31464fa15a26bc51b44279bca53bc942f4ee584bd126529f
   ]) (by decide +kernel))
   (br 140
    (chk 8 4 2 1 5 14 (p512 [
  0x46488aaf4c90c936996361bca50daa15c8430430511437af4930be5144524692244dac927d02851091f4854994a40829ce2a0af4b90ca49a7ac117285379429d,
  0x9c8b40c4499e5c9bc81a8502a5103bb99e3051507f51a7a9b2928faa687226361c4a50c13a99f492cb372a2a0c9460c565208744cf78d854a1ca394b24d150ab,
  0x91129152e365046d4bc7f25e9b9bb244bd926787ba857219ca926e829427d1425c8ca324b995a9c53d379dc963622e81b0a8a99e652e4195253d972a19483da,
  0x8a91144a9c9f244458a74246d449bc5054e4daa64884dd15
    ]) (by decide +kernel))
    (br 160
     (chk 8 4 3 2 5 14 (p512 [
  0x8ccd2148764a0a3246f27d331b0ce2e93e3249f4292a8150cdc4152a28ac95682a4af6481dd2b2eacac9415424ab340faa964ab64a98ca42bc999e8f25e9429d,
  0x127e84909408a34bc8dc4d5aa487d205019291b4ecafcad014967a12688b453d2369e92b130bd215a24ac946097a33e4a899be0a57535214b5926648de994742,
  0x609bd330517a4a84a936bd304de508912f4c144d3250c7d25493c4cafa969fc96a646cadc4e8a0fb2502ec9535a9a842ea448aa6a92af42c884c6d42a2a15928,
  0x2c94f2707b29e4e97c4ca48cd44cde15a50d3c5ed8697250cd2166a2b6933d2921fc8b29e2e52c6f2d335445532b2e62f4c12e889254c1379420bd2ed2c3454e,
  0x224
     ]) (by decide +kernel))
     (br 78
      (chk 5 3 2 2 3 9 0xb914a49526912128117a4d4bd4ace25c982132c19e9bca1 (by decide +kernel))
      (br 55
       (chk 8 3 2 2 5 15 (p512 [
  0x830b33e6f1b10392a6f290ca5484cc057a40d0a816491f4bc8fa5e5799e52c6c137a8b457a2254b031126687f5293c4c8cf2f6065c95e9512a52b6249a160a8b,
  0x85669829f4087d1364a8c9415831b142649132c982812b881a849511f6493193cdc6493781a4f4b26e98b3e527f2168189ea56c398285a5e42c891fccfa582c9,
  0x57a066090342c1481cdcb6a1216214a5828a532542214c93d88710a4a94b05182b18a132636334d181cdcca19aa52f485b2447503669a2a1236a5a168e9927b0,
  0x608670c15ca5226ec68dabd2a081c39ec87151445278d89f9bc0d0b0510b1ed0a5484163694c2d1d818a4b355f14a46c92cd4a566c14a95787b4a413e44b3495,
  0x15c579874d9524394e1366721e6ea5c6c4057a42a049bca44d94a0a7448fab9264a51133d57903
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 16 (p512 [
  0x13355089998c6e5e334c1262c290222d7234532a18e9112949ea1288ae45cca44a9325394a42a043190e198751a281294fe0ea2e95ca52e4428ba812da853f37,
  0xfe8123e23f3f92ca424a9a95a576487ea123e3455d2149b56e7e4953fa59254a4c92864f05a991724a4243f509924149b8fbdc848809373d212ad64905324b1a,
  0x8d9114d6024e47f53d690fe4da0ab3a6b1b19f2792b2493a0a7b8cd44e3e49cf74169e0cd56a628d9027f2e54a4ca86161fc8727252ea3252246690e494894f4,
  0x92b4551d44d733919a295729e91b25e4f8cd40cb95292b4b92881a949f8fca5430517a15b2b49453a9e4d64b1b4a5922647f5094f4244cca4cf5143dcfe89a3e,
  0x119b519289514c7d8fca4f23256529e9fa5f4b23a97dcc9292a40c8552ae44be975326a42864d2c3353e4cc6d02255730925e2972f92a3e26b255ce375114b66,
  0xf8b8ab29323f115e8bd14ca71f48522695a7b112e89f52ae42385f29d7a3a99a2153e27c22d5ebd146a511649946855c93d265251730916d2a810a55c864d2c7,
  0x4b50c6d450478588a7142a04508a152a5e5693d1422854b250fe7bab6572910a2c31b2652911b489027d9292761c5ada22f52b2b27a4ac7c9fac2344ba52c944,
  0x3c7f19e978a716e568fdcc4062a4fe6a9791526a84ab6564fc9fcad019e88097485a774f92d2ca5aa6af9154049ac9552488cd29626ea7015e8af942471365cd,
  0x3db
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_1 : ClosedState 218 (0x42001800001000000000000000000000, 0x2000000000000000000000015ffe02a2a2000020000000000000000) :=
  (br 80
   (chk 5 3 2 2 4 8 0x911469783342e77291f6a4a72214cdb8944439464547557a5c6d03995f2f3dd8a4959a9f (by decide +kernel))
   (br 150
    (chk 7 3 2 2 5 14 (p512 [
  0x7a523aa5ccf578975391915a5293b1308f679ad262f53f4d89b3150e29475314dac911d2457a29c3e95ac9295168d0ea4ad170d28f404fb62a62449a26791aa3,
  0x11332a949f0935799e11657a946f26a37d049197af499a4ea0a4a569378888b26d2b8c84d89b4d53f32913015065e3ec99494a715e8b89a5c1244
    ]) (by decide +kernel))
    (chk 9 5 3 3 4 17 (p512 [
  0x8a069d22644ea6515264d8b93dd3309d7ba269326e56af4b8b9172cf2945c89f568ba971ee2ea2eaf17a6891322a5290a89a2c4f9d4d614a652ea4c34a8d1b19,
  0x8a43a6c4558a5ca8df64cc930c91254f99252a4e5612595a666f29cff4dbdca58ba0eb5317a64cacd17b8d1438bd89a2c26c9f44d1629c5e90256992f744e566,
  0x8b5e85690f031232b8a8929179788aa31ee89abd4a4546790f034ac81a94296572f15f1749853cad0345cda44c4499ea721c9f0de22cd622eaf8990e931335e9,
  0xd9a9798a80a6cfa5044057a9f8d643833602bd1f516505014994151b3c51066a6ca32be023ea94979018aa265050b28c51c4d1e2f50247c7d2b53a9792b241ee,
  0xe504c55262a29d2e12f615048d94ab546146c51164451f11138c059a51b3c26b2f33602a520240438a3c816694697292388698f8854566a81a02874d8a533c25,
  0x21f68f528a21d5014b84bd8a5691a43c554e15ea7678939f6ad1f612938d85415696f62abc4599e4b88d808871b58aa7498b0c450125f291fe45d2b97a831514,
  0xb9999324f95f114ba2c9fa2e5299e22eaf4fe5ea58af27f3b15e7589867abd2a1753a25ca727c334d689af42555a2eabd168d07f23cca4c93e46a8c898ba5265,
  0xb4986329d1306794aaf66a264b17a93408a531532073225114559a62a6cb91354ed9a958a597a2eaf14a9f378b92bd2951d5713f57c4c2f4d28595a4f95f150,
  0x1b0b903e679f94e4f8e61a43b25f2b14a4cc5c9fa5e89a5c4fa566f57837a5267abcfe1dc57cfd2b14b174ea4c388a52f4960ea31b34954d8cf538cf1fc529a5,
  0x9719b310af6693a62c9529057a7ecd95c440715ed14a56690f15022af59a17a52b3469254cb
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_2 : ClosedState 218 (0x8000000042001800002000000000000000000000, 0x2000000000000000000000015ffe02a2a1000000000000000000000) :=
  (br 149
   (chk 8 4 2 2 5 18 (p512 [
  0x9af65aaf13251d3aa6a2216f4fcdd13449715e54d44498c245688b25cad84cdd7a44d1124a62a729d23688d355f410c4a05616295a204ad4965e8889722682c9,
  0x75a649d1da688b226bd96905226b92553d2be94e7c596ab279bc445c98a84a224447da9ab92660a6994d4bca4a4a9ca230534d7a3ec84a0a69c458f4f89f1258,
  0x397fcbc3458a2e6922aaa8c9489c5448cb5315ed1c3ee2a9688fb463aa89159cd342d68b28cff4f9253ed4d31e929f6b5a7d375cca41c52a6897a4c4957d8b94,
  0x4ce6284aa25557911e2b89bc15fe12e9bc16d7495447fcc5a234cf74b49ba5a98aa2ff4fc748294a314a54e434d5145539b7925a2af71e4f42863a9ed25
   ]) (by decide +kernel))
   (br 139
    (chk 8 4 2 2 6 18 (p512 [
  0x2a3b51506f632469a4e51847cb9ac1791e93c89130fb8a89293286d349ca39c93d2844f67249579351ad3f25272cd852dac8916b44a8cd39b929159b5ce65b1f,
  0x5e89bed5e69894beeb6574cd99d0c7fa662e4752054a669920da4e4ff3097c66ccd165947da8c8b8d85f4cc9f2f4459266d69cdc6884719a97af4d117979584b,
  0x9f224c934cb08eefba4845d94891273989abc4b48b116939465f27df6a59291a494a5b474cc62a059212a4e9924593efb1932d579a65ccf418539455f67f8336,
  0x12f1ecfb266a3095cd9a22c34b2bb4745a4f1314222ca313c9f7da0222481454fb4a6821f696a668b5e9394a5725ccad22b414059349272d32ca448
    ]) (by decide +kernel))
    (chk 9 4 3 2 5 18 (p512 [
  0x8c912f8bd4b89793a2498a0262cb4a6937c49118ece5a22547ba36bd0a31551d5c9119a83366711203355ecdc6994662a4ea899a4d52992abb0520a62cb53f1f,
  0x2d89a36bd2c715a098512f091c4ad505932526e2a3052a6c923a82cde4a224f719355999474ce5a25c4b9ecd32a666a8a8e8d31ec975e87b1a682c753d5ce442,
  0xcbea305137bb85717ed71d27d7a255052b440a3a56a7ca51167ba663de6e4e4f789a3a699ab8daf66a948cd12a52884a2669b08912553641502bd57851cf6d11,
  0x91d4565e7baf44ba2acd15eb9998c9c6d5149d293dc5c94d4457a9ac044b8bd99bee6e9f0793687b5c87b2e63a568d352d2d2124da2b2f11ba4953b09534dc89,
  0xa50a62a32ca88a0a8ea263ed35475055ca5e4ed122a80a8284a527d9434c4d12027dcd47da04b7c549a9031d0f798a8711939012026b22235a529adbe36574b3,
  0x3a72504872854657d171317b4e6b699cc63a2274b22624ce48ea2651d33459a6bd968d32e4bd0da9a9464c68282937c8b342366251937c89174b8d97b4c44269,
  0x1b4c6c244d5b0923b57a0cdc2562a84a225642be36cd2248acbe02282b3c542ea36cd4b6623363a445ee19b1b474f79bccc52ca9ce42d8c52b54613d172f8982,
  0x8a4252747464a3a93cb692116b0c4d1b08b89a4e24e5d4ea5c89d9e6249d1b12f1356d0423ac1cc6261167dc4cff4765a405114c4fb938b299c8b8d9312b4989,
  0xa0a89a5df72725e17a624bd355253156cce4588b2b6b795b5791245bed4b84c6c7da5e8d88dc4c89cd4958493525e8dd6c9ad56e246c9cd55610fb97a4f67535,
  0x22c975dc25e229a8977da732d47482836cd9f656889459098ea2b2f1924d54989a624049310c8a
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_3 : ClosedState 218 (0x42001800002000000000000000000000, 0x2000000000000008000000015ffe02a2a1000000000000000000000) :=
  (br 79
   (chk 9 4 2 2 5 15 (p512 [
  0x4909889337da5519143a4a3a50e9b051054a95a47663255c93108b2f4fb82a4ab9052378e29557882c7d271414cd7a5c9f73520a7d8af4151f4bd7a66cae2a97,
  0x44cd95c541ae6e2d9114a91992893a3e952b2a1cbd2598848a24ad1dd0a1a66f11c4ac44f617c85415352cb0123e809013b91f4951195a54ba2630922cfb26a9,
  0x579f685d0cad0de4be532513988cf462c7e2e23e7dc6c8285d33682af1055ca8c8fa027da2c4aa02d39a92924e315469edac829494a5315ca9669cd482a2e93c,
  0x4b4a0c9cbd2329692d5e972ff0a32558a5ec4488b365649c88a4e51a3b3710b47ce607a4ebd2367d8cd2f64e7ba3eaf12ad39acc47f91f3fd2a66a0a49d3325e,
  0x6a4a2ec52850a890de7f8a322c3dd4e221128b28e3a4750b4e895475722829511f4ce375911b4252a3593347cf26f1a31111b9ba4e57b349991247d1da4bfd7a,
  0xa12abd3dc8b8deaf17a911357ba0a2569abdd3d4149e8b1116291aa39c86f42d334651f22eb397b2b25684a6af718ac5a12a327a8fa12d19392f1e480bdc8b25,
  0xb17280a6a7dcf469d0c45d8a4bd1b3dd7a22d0a46d4f1f18347e3647d46334bd7bcac4457a1ac4da9df68f98f445410e6a79599b2717a8e9178c98f4d6562e47,
  0x4bc8da3b4913a4bd7a1aca78b8bd42c642165ef
   ]) (by decide +kernel))
   (br 87
    (chk 9 3 2 2 4 17 (p512 [
  0x308169cbc8d93346cd340cf44e48928cfbb9ac2928cd9ed062a13d2725a698cebd2de49b341953d39a72115a619443a0c54629f65dc81234ba2f4e24ca252b17,
  0x8d022f4cd9a8c522e7a4bc9ca0440a2c8891b5dd16464d340994668fb458eaa152840b148d2729aaf451a262f64ea50f240d6d1242c45a56509274092751becd,
  0x8ca2696cc45358a8c88dcbd1349ccd98d065649d414044b501326127dd6c62a024aa94a3a5e4bcd34b4da84cc450527a3a1695a3e97c564abd19a1d4c5458c52,
  0x62b1311b97a2a99aa7192161464e6688ddf5354649397cc68246ca4c9c245114bc247b9f666a133312a23c892552e26688d34e651d134be2a4b6368b12f7dace,
  0x944e3244e5b31266ada6221a26fba99333ec66a0a89d5449df67b9133dd170125e456674923aa692747513a4c24939a7319a95b24e49d1d454cd80d25532a652,
  0xa5ca4e8fc4493a82992622332f44c96cc61246df68f90b4be7210c9342cb49dc4a98b099390b5848f916989f75525f1912f2d99888ccc5361252a671944c8490,
  0x131314cd14a334b92291b97bec2860a948815ca826f14248a82669f696a2c8a99
    ]) (by decide +kernel))
    (br 139
     (chk 9 4 2 2 6 16 (p512 [
  0x5172911f628592a34084f256a321cbd1432f04f9792585b24fb4588da3c8fa4a17b1f80ae22e542d34a95b2872f1128f2befb0ad47a5f2516f3fc7764cf68315,
  0x8b40b4c9a8b94a91e4090ea329622d0a22d1e7fc6d4a8912a5e9631933d50c3165e4794b1913a96cae9b270736690197880a3ed33ed27101978c53267a34d0e8,
  0x34cf69994664dbc28d419791e648c92e656516324658b4b09512abd69946649335dc2786e2b62ce49782f61ca4a6a4f4583493d2a85a68279e49525e13d164a8,
  0x9723c862cbd0ed31f71b08b4949e47a8d021223cb4c888fb34d725699aa32027f866dbef71b4aa942f49e325fe2651f4448f0d2b9204c95188f9fe6493c5e8b9,
  0x67ad309e2f99a3fd8a8fa8c2370b5095a3493346c48942d30c285bba9a2851b34d115dc61628898f2a114699c0446c457211d8dc0469a45115e85c97b3946462,
  0x2548f0a0a065e47b14b917a62a028f91f4a91f31
     ]) (by decide +kernel))
     (br 100
      (chk 7 5 3 3 4 14 (p512 [
  0xa8c949245118a91514e7dc6511a688ca5cafa234da0cac84a361d485ada2a4ccfb425112234d2271580cd4b4a1289a3219b012454a5062a404ad15a974563f25,
  0xb4543dcb48d94f27119b291b4665e7f9198fccc57e2a9695b412d293889a6f2d465274790944d199791b23284cbc8ccdd27a68a6a23338fd4c4e90a458714455,
  0x3bc65795acf
      ]) (by decide +kernel))
      (br 149
       (chk 9 3 2 2 5 17 (p512 [
  0x24a4458ea94c152a286cda2c5444bd514b97d1a4152ad15c9114bc1c4cef723256e0a8da4ed11165be3693a9c8cccd7a414d14cc5290593a72c54f65a3459b1f,
  0x5b29512f714b1b0a78c9a2888d18dd344b6328492d8dcc57a46c3463a88a129cded430692128d4b84bd2da3194dd72504d126e88a36bd11d88ae666ff1313d91,
  0x9489a9a24aae52f43a59470cea0a549891219d2ab922a528d11ee8ae6caadbe6aa3af6372f1464c4a54a54d8da22275a22275b5a44ded31912a568611dd4a213,
  0x3148495d92a8a8eaf5ee5bcf75191945541344536324651d314689125298ad39ba2a49515a2a52930a8c7519092c251d4091dadaf4954b91d529718adbc4568a,
  0xf3305b42d7a1f6b951c9c5e89519a8991669af52e42d1324ebd52cdebe8f11214b6f55d2a23449515b7aae955c8a4a9a974c4a54751515129545b7a2b255e925,
  0xa3455b4452a42d19475110debbd6d7a10256d22bd3354a6291117784d6ca51114752e5198ad14489734c34c31a3a562a4f5672f42f46e4ba5a456df4b06e4bad,
  0x27a89a4ca5a276f14d425675e97225abd4bc9c344714b9173720
       ]) (by decide +kernel))
       (br 94
        (chk 9 5 3 3 5 19 (p512 [
  0xbd445f2268d8be8b5388acbcf72a24bc152726a8d927a9cdc9ca4e4152e98cb64a26f532229caba2b697aa9499bbdd192be8ccbc8c83b566df2d2a64db36671f,
  0xbf69202a8951b4a9434d279796947a833192cd482959416924166a26f5344dee1ccbd822c14e6972a64ba24accc497ce4a999b1b0be4492d2752f276888c93a4,
  0x6922c8da034d9b8f746dfe46c8ea2b2f1a68892f8dcdc9bbec4795f3b95f9bc9c4a95f23e4e45493d14afd4e965257f8dd066254595565132831d216504d197a,
  0x9015bf1f4d56d1d44c8d9478c94b9b945295f73114a47662ada672597d4c93949292ad94b1b97abe46e2215397c754d8088f51d2f8991324f5f4be2a4bcfb237,
  0x1ed28d91b9891b529def6b38772f93d2459e661dd139388b9b83b9167b93138d1c34d12b29ef3707925e5a92a676f1a75f09eafc9d1e26e3ed4b1946c49e3284,
  0x2cbca5cb51514b2523a2ab5b5054b34e5e59d5142e6f318d88dd1d37464b3dbc2964a7da332f3fe6625c3b1670fc859dd2e19e368f12e668a69ccf725d2d2945,
  0x69626296d1e164c42df4b2d8e2a69ef1942d1318f68a3224c84cc4a56994122def259784bbdcd314b97a2698868a8282a5c85cc4a58ea2e6e2948e9194769a5,
  0x5c8e92e4765e4be734d04ab4dfe46d0b4791b97a673109d4b8e62630b4ccef271194c65e23e6e0974c63292cbc4a90b98cdda64bd0b44519999091ce4f5d0f75,
  0x34c8c9f689a
        ]) (by decide +kernel))
        (chk 8 4 2 1 4 12 (p512 [
  0x4d2739a343692a34c8b2551b394b803e0a88a8c829027b22213c7923d2e8d4491b49c8f19b1f23e57c66b62acc7ea62668b3ecd385c449a8d23c91292c7662b9,
  0x2cdb3109934d3a1dc5112c9309f1f23d464e54b12fa1a92a9cc5168912f7da32077468dad346e3e1226507382a22444d295222ad232479f64248b20b692388b4,
  0x12f4b5114749d05d1a6223fd2f8e849d1da0a66ba216499748dc76921ccea23b2f09d7fc6ca329a88c7cf62
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_4 : ClosedState 218 (0x42001800008000000000000000000000, 0x2000000000000000000000015ffe02a2a3000000000000000000000) :=
  (br 139
   (chk 9 3 2 2 4 16 (p512 [
  0xb45a543c94634cfb8da1609ec5528a511b64a8d134589fc9d7a1dcc1234b390b7daf52a27ebd4f4294654f5f695498a310b24df6c1126b90f645c6460af53e83,
  0xe67a66a7c294998d949948996698a5c942294492741fd024e88dc54e6bd102b9265a63049929529274b915a9f29a4c8fb3f18a4e972d3498378a78da7e4c94af,
  0x5297a893050228b5f1424785627a3639bec94cb516990fb628a1236921ed722f4b9928bd515012e45cc95153c8ad13a8db15252e5464b51929b0111151b1445a,
  0x22a8cae51a8b08d3c9466693a257133343c99a899274567efb17289c643cb4d7a0e6c92525b4fd2d0b966bed1693049c9c7356a02272399eca334cc913d669a6,
  0x923d1b3db354a810a3294c3a5a8c93cb633492a52c929453e2a66c6c66902d5cfdf624acd1f603a95423ed1315a5e94a96c6d333783e942c14e46d294bd17a51,
  0xd3489822448f3c91a4fcc1466262259a7b0a73c88d22a514653367a895198214e48a127b5e8bd23260c4ca308
   ]) (by decide +kernel))
   (br 159
    (chk 8 4 3 2 6 15 (p512 [
  0x37d892a7227a7c455f69ca66bd0977da7299ae49ca65a627c2228fd854582af4c1968cd44c4c497495395ea751120a88d368225e8d9c51342489ab448c95932b,
  0x2af44948b5e94209f0911a8b4f84f99a60ca4bd46c8e13a0b6934f92b6f4b888af49f20acfa5e27b154e4974f840a6315495114aa4c3153e669fc94846ae6233,
  0x1e4a54a8b5a83314d62a26d6b93bec22cfe8fa667da0c4ab4e36404d322666a369392f69cd51d0835951f339262748f46ea30512280b248292a97cb489a37419,
  0x1272f11549c9c4bd2288a3f0522ad35c8b7c4c98a0289a3b272033947d3a22a88bed1d47c80a64899f64bd1d47c715c91f80a2d0222d1f14189a3ec90a580972,
  0x22c5cc94829464abecd34b44bcd39883dab4c520cbd9f68b898a9cc5611f64ca277112f094a92727293c4c9580856ea713
    ]) (by decide +kernel))
    (br 79
     (chk 8 3 2 2 5 19 (p512 [
  0xa668cd2746697a8dddd4a254fb5044a99a5ccd52d98849ae49d1f735678cd25297cae2b250b99291b254a37da82609a646e5a11ab90e28fa7460a5492b357a83,
  0x754a314a52138f18b1166cac1bcb94aa7a51893a3655c8b46e568fae422d733d1724aa860a46c8292f1f06f4aaf5012765a2645d415a623eb966cd4414bd5c92,
  0x38a552633f053ec34d4682c6c8291b34e3f291a73d8889322ca31424e9ec49a922646f4a8da3a90562b045c92a9711b459277d8c5306331522ad34082558a812,
  0x8c882a2cd320a990f68593a978fd4c4598a5e9a65c8f75b49512e9ea2cd33796d06982b3ea8ad64163ab911a2b88d2b4fb5cca45e87b25d729d2523983e9cc9d,
  0x1191c5310f61746f38a62b91273dccd45495414df1b29453e363352f4752d98a4e2e471173115aca5
     ]) (by decide +kernel))
     (br 94
      (br 65
       (chk 7 3 2 1 4 11 (p512 [
  0x334d3392c7c408935c88f389121d4e64c51f19b1b34d3326327a99e4828d34151aa091e112339366f3048dbec8fa988d274c19a82e9ccb923d3322a8dbed1695,
  0x4049897213c7746e4efb25a9391b8c89ac9d1b92c148d8291bd472168dd4c7dcd48d8f6a793c4c8288993e9219a82d1482ae4414df1b45a662366
       ]) (by decide +kernel))
       (br 69
        (chk 8 3 2 2 5 13 (p512 [
  0x794f05324f21ec2f8ca608e3194051a4aca19271949501a0880b351923289cbdf6810952929ab3ca77d92510197bed0529497cc59a29280a3295dcc99bee2b1b,
  0xfb4662a9ca44e2b925e09e9996cfb19a97d3515649014444668e324c7334b93145425a33333dc973ca3c54c8e19b452d8891eeabc64c94b8c11ecb9132713784,
  0x32454fb38a634929298cd44a91f4bc924b662999ee7dcac92a260be84a248a5b69a6f25e8985b8c91345448c15192322d9f7633d8fb19e53d157da329320a998,
  0xfb465132327dcc5252
        ]) (by decide +kernel))
        (chk 9 5 3 3 4 16 (p512 [
  0x6d4d53e2234d2f49c5124f45988fb49c9948a3c4ed8a44d2f98a748c8f66291281262b99823ecb7c9ccd3d9a71ba084aa04a09035b18a5692669a9448c564b2b,
  0x563051529e4e7ba4e2624d1b4d460913475454b99a5151b98c24b88e2608cea18b9464fb4989d46cfb4da9c34cfb568fb4152a999794d56cc124f3112ea6a6a5,
  0xb293339115b0915488a738d260a22ad322a62983a4c1449bdc25cc182cb52a1724d8f6b691ba49312064efb3259a4c51515a173192b54e4ca5c93a8e5b20a8cb,
  0x42c4da16f72164dcbf1e0de9b16cb942c1b9139d9054de3e6a9329a14f194b5091cd39648328eb194b52e22ab929c4768a3ed09445725f09b7da9e29cb988cec,
  0xc53c7d015c847d84425927dab4b9213058988dcbd2711b4aa6c46d1f4ab4e6213a8db24fb1228089b4a89156a5c4aa02a525e255a6a0cc64b351364edee89a16,
  0xb1393da04d31c4bb89734e3e33ca556e5f512368ecc420a4aa6d9ebbab698d064b530505534dd252a47561254d380899414a719269ab4b0c063e4bc54e0a669e,
  0x5a69a54cd25b2f8d85cc9c4151b6794984a672f3de3226c25692998f83792f0914a993ee2646d671f64251b699372f12f55e36cd2327d8fbaa98a52c4e6220a9,
  0x4beb295414d309b66a2a939ddf646469ccd1d277254c43ed4f9799a7b9193253727b3c6c8a88d4a931204899789dc64d347d3120a8cc941bc814892efb3dae42,
  0xb38a7093ed27226a724e1dd0534d67afab22347b24e8f9d889c650534e3a12e44a0491102a5102c14c65f450ee4653120a378c67bb98c0a253120b15698
        ]) (by decide +kernel))
       )
      )
      (chk 5 5 2 2 3 8 0xd28f22a8120a46d1649a5ac111649b3452a2227b05126fb1bd8269a64b9 (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_5 : ClosedState 218 (0x42001800000000000000000000000000, 0x2000000000000000000000015ffe02a2ab000000000000000000000) :=
  (br 74
   (br 80
    (chk 7 3 2 2 4 11 (p512 [
  0x46824594b050f64fa3627d174ad324ac52cf60b2960a9c3b9062066527c92863958834fae54a6899a9711b4252d1177f92d4de3735109a0c148ba3e17ca582a3,
  0xc2ff2562460a7dae4d10f645d1f46d4a05e9ca9499829150f6a54089940c9f14a98a2b2b948ff0fe458f7350ba3d87f1ee6a990992
    ]) (by decide +kernel))
    (br 75
     (chk 8 3 2 2 5 16 (p512 [
  0x59067d8287942468a0c689ec948d12b66e4d41f1e64e7317a5689aa0e129d14628c7b5ca05f623e3d9093ecd1519cca52743d8839b8831ec694e9097faf65a9f,
  0x28ad68a1c28c323e9720967323cff444339163d91ea71a6b95e8a3174f72e54a304bd0db0581a34304e64094a4a51f494f60689fea094a7b958b95064b4324a9,
  0x390f760ca47da7a569731133656304b92d294972d317a245a667ce606a51092157a274cf40cf6699465c8a734cfb24a5c8a76990b445f72b1a70352a04414c15,
  0x42c67c9cff47d130f74da27110f73191f495111fd3628b2b22cf6a796af4889ee40469cdd1129c8f3288f3b9394d90522b33116a77f8c111c50d727fcc45c923,
  0x304d11467503d8ba37c7da650d1f2631542c9b91125f433988b44bed5a82881a2c6f0f27b2826924e4dd164783ca23453dbed4e
     ]) (by decide +kernel))
     (br 70
      (chk 7 4 3 2 4 16 (p512 [
  0xb7dab445423bed16a707d0a5264fe2fd2e3627e2a222339548b42417caa849173d2960a1cc8120a88a644093239cadf6296063fc8107f24caa529323ebee2ea3,
  0xa4f26690b3dd0533c893f839c15729f1162368aa6c81c1420536fb0ef1760a94448379ccff60846e9299a128ab05365c89b037a52bba229f33d82731267f0de8,
  0x309fe4c8617da0a38931024b04aa84912d31
      ]) (by decide +kernel))
      (br 65
       (chk 7 3 1 1 3 15 (p512 [
  0x92947f0ef1f2125cc960a9f02cb04e67f9030c11fcca40af54a9b0894f81d8fa9f829a61f4205297d8ea5289ecfd1f82a7c45b3ca082a3a94a0560a69a6582a3,
  0x29417cc21cc9d3b9125288f0c2008f23b99e732e4892947f7d8c08ee732e48
       ]) (by decide +kernel))
       (chk 9 6 3 3 5 18 (p512 [
  0x45094fb05464c511262d31f6699112573140582651495e9823053169bfc698459bcd35ea3d4a14b114a448a9699916bd1354ad4a262733fc8f2369b5eb4d5b2d,
  0x2e44ce5a64ad3f31549494cf47e0a2560934b5e98b1b262256735ec9c46d829298aa68c19a8cf316930503452b4d4929da649360b4d4e0f29b8ff69a0a67869a,
  0x54d958bc872f4f6a7102a49a64bd8230606a31ee316223dc859827f1f4a340a6c5c97a18a8123d4e2e4fa2464a9f52c1437a661a2c14ac612249290b8dd2c8fa,
  0x8a0b45594c9e54e345030f2935c8c517a2f4c519e9b379a6314f2a70deb91252e53e934e8445a28488fb4c794c8d167b0492a2a1ecd2b951845a065e92660830,
  0xe737d93522b498f8cf928608ec7d2b667182305ee62a069323e7d8ce368bd3f8e2429ec0e72b3ec8fa658247b4c1eda2699f6929942b8a0d24551a5094957a62,
  0x3cf644af44d912ad4c8be91529ca39897a9c9944084fd648ba161031740d3e7bca48fa6294c55821257a795291b0f23e9031723d72d306f93a368a91b22a8d99,
  0x1183338d87fc6c9d0f2929ce3e6943fee27923e2abd0750ea790a583294f8959a24d5298d9298f935065bca6f4b09e4f9ff172aa94c7d46c102e8ece63186f2,
  0xa51d48115c9d95a529bc4d995827f0f6348ea9495a256b952888b44a74c8b912f5ccac18c9e99334caa32368a9260fe733d91f2124d44eb04894fcff8b892c2d,
  0x9b92b45cc54ca9cb91363d8bd4a4f29f0bd27ccf3146299d4e2d8a4a6aa72b45299d371b22a4aca545c8bb041a44f5ea2e79538b6378a733c990dea54da2c3c8,
  0xc112b26d3a
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 75
    (br 79
     (chk 9 4 3 2 5 17 (p512 [
  0xe4891a2834157a56d4c1dd7a5c8c152cac6097a82c0e32106d106938a6268ae4ad92a74529253442ea3424e567127a2388b46c648294aa12561747946bed7281,
  0x19152b4fa5081ed728fc159a0ea9a972ad33546730fb5c8d329441912bd414b98e875294ad1a25c93542e5e9ebec586129ec164e4cca508544906bd414b98f82,
  0x212a09a25ed246d14a285725ec75114988cae5473795bfc5ca5a08b46ae4991b60a17256af64a26ac12f48c9f643ab62a17c4d0d32f89b373fc358bec121cea4,
  0x50360a2c569727b8f91528ca515768ad684a2ab90d64188920cb945a76bd8c8305292863a8fae445972bd15a52868a2d095c89d9ac8b5ec6451a0a5ecb48ca22,
  0x879182fb22e331510e2f4f2848531c4d1828809a31d14b0517a296572f14b298cc949a83925236b072b4d54aa10a5235a65ea5a5c8a134c569064157222b2f41,
  0x4a59299597a2f6033312b3599a3d97a17a668f651cae1223288a34894247b09acad26889c517050f246511959294fd278291108b099abec97b4e1ecb4cad357d,
  0x14b2f52b44
     ]) (by decide +kernel))
     (br 69
      (chk 8 4 2 2 4 16 (p512 [
  0xcd339788cbdc8288a25a14ad46bfc2ee56a9aff1746313dee3daaf1f5e93b08e4dc5ca9288a3b2b82ab24de7aff133678635ea3cb5a565299260a7a3dc7e06a7,
  0xf6069b09d8c9824cc4087246873678f61cc5310c6313dee2e519276672f069206967b8bfbdcc63da3c4dd4d499028a9377b9319998f2333b3484de3a8ad2c630,
  0x31a3ca59117ba2a359cd7a1ad0b1833d81ab460932649a2a110e7d90382949223053ec8c9726513d324bd8c8b94960b0352b3c1a481184269117bab4cd5e8ad2,
  0xf723c7b4149589ccc511414815c87d2e49597b392632581a94c92644bd1f1ee17c9397845378a1cbe3eb91378f868cbe32ff1117b912
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 20 (p512 [
  0x4c05f652d0326cca0671eccb19529193ec958968e9064569abd0caca8c2929139c9ee1ecd381a94a128d721a232c644eda28d1d47d2e47ba942f60a52a758281,
  0x4ea08e236a742e54ea18291113b050ba9c8ee82a94a093268b067a111234a54159eb93250e2e4295825c8c13e9a24c9dd47031269590a21505324f620a7b4d84,
  0xa9e4b2f33536bd1471fd06958e685919678cf2b47f9cc56a24d6264bd0da92974959ccf6047ea2d12e49ba34895e982a71825ca94528bd2957264c9495a4a991,
  0x418a7224d113799a565291114f01244893465a47e0a29ca542d059291d444b3a8688a66a729632f70733dc9a3ed4a829354dc7fa6e634ad4e3dc47a949d0e69b,
  0x482a96a714e568b7191251d5ee2e54a1042198d4e8f09798d2b569cc23269b45015c83f1fc8d53a74f644d051728084cd9e631ddf6a52645ca6644c6b3ec9ea7,
  0x94e92b20a791dc92864cfc77898b94de5e2452d10b9292f8cbdda6ad1337d8d62154d1cc3063337324a591a9992cfb95a9c1a633b45015ca75264fc2b65ed341,
  0x926e4d54e3a942993344dcff7b84509a2fb24de4ac328ea790f26b3989ba56859acc60ca42ae4ad0795c8fb5688fae4960f2b9264fb494de6b5282e8de23ce6b,
  0x1cc888730e67b3aa6aad274a70f67d91d4687b13d4e3ed3ab
      ]) (by decide +kernel))
     )
    )
    (br 77
     (chk 9 7 4 4 5 18 (p512 [
  0x5aca13b053dcf413ea527440a658a389126889ba65190d23da949d9e87d4049d43b0460ab420c996095aa31116889b9a2a0cec6491a8b8c9514d63e92af606a7,
  0x584890a1bd023db14790449030537af4134134de9f2f582314bd98a64225ee45a347d8fb0fe45b14bd4fa965626a95c6c2958a92915a4a6b056487b274912643,
  0xf74687f418399225693ac118a5e9a63dd1b190663067626f510f73b18b498fa4b0568880a949d042b460a3faf66a102c533c23515828ca999eebd0bd4166aa54,
  0x54982af506545310c9669ef012027bc6440cc9508bd98ab64aa511a11a731f4814c95a234a518cd10a52663e7f9dc15cd14687d3453a87028a2d92ad81a8c828,
  0xf3e8c12f5054e65b2b2563160a6681b0fa2f68f4f4e6062f4509a68cd744f5825eccc7d4f8ee6e4655927c3ed1610afb669eebd8094f24c7f1f6408fb2ba7dc6,
  0x2a7ccf2628caf62aad1a68197a2660a183032f6321fc69cc485584c12b499c64b2a724c69e4c51999c0c4c57a6090350cd433503628a13049d0d67b946de3049,
  0xba926489cd7a1ac931e53ec119a08f5e8eaf71e5a6509b4b623a88b446d1f6c1324245823daf4fe1925ed74870f73ed7a609b4cd458c911162cf6061ec388d26,
  0x4c9cc8f3d9bc67919494993898a4488b1fc8919a0c44b347d95d4b4fb4c9110a4a6a553993534b04cd4f89111ed349c851820c25519488cfda6f75e8c93dc9a8,
  0x931827f87b42873185222228518512f71a244a021c48f49882a32d145531225fe8d20a3dd05448554c53247c8ac15310d6fb22b25c98f741448a3c7da6416264,
  0xcc8fd2535494
     ]) (by decide +kernel))
     (br 80
      (chk 8 4 2 2 6 15 (p512 [
  0x512351639c163b0303da1d2f4554b170c14fd1a52817d1a8294c52cae6e10e8b7dcd57230f1540cf722a8510e7b9fc8aa6e1b46f0da710a5829f67b45ae5029f,
  0x40dfea514a7f932a7958a72b469a1d2d4166b2960845a959a20a52bdc234a57b8f266a2c528e67b092cfd15a49154fe720f243a948d0da6299a4696c829ce520,
  0x990eaad07b9bd5a1e535184959ee6d52c6c296361031be96a52628cc55161ef3345cb622ea51347129cf6ff25e314a58ca3e9e8ad15a874151f2d73d818f703d,
  0xf662a2643a948923493409322ef052f24cc74a314a414da3fc6d2663aa0b04468f28e88143ae60610e21cf232851c747b98b15a2a71fe7b8174daa50f699538,
  0xc10c18a9121043d91aad316068b2043ece65051d8d916949fe818fb23b1b0ca8b468ea3ea64b91265290a5c91a
      ]) (by decide +kernel))
      (br 79
       (br 65
        (chk 8 4 2 2 4 17 (p512 [
  0xa0f69922439a752713a46d16b982a7a4396f0aa732744ea044e89d3fc5c4eae535519171a63fa254e24c92a33053150a09ccf26a4394c3f9dc2990e9ea254afb,
  0xd19daf63d903346371919e68c960a2e45ec647f34c40e0a7b9a68b1ed12a712582905314c11833518269c5d4e26a7541546494791825ec5d3552cb41135924d7,
  0x3caf4a687921d825ec5c8ba2a7d8c8531bd053b8bd08b275731934d12a510e46da21fc60a2c6097a68c6c8da1c3049d5c98a305a28bcf4f71ee321fe938a0c0c,
  0x90924cb99fc960a1a32566af44483146a5216482cd53a223193982a86a8ac6475409112743ea6a929a3055ca8c4960a0a282a86248a68b0791445cc0516c1182,
  0x22ec5454469ee8b274689163c93a2328b8f8cf3464b050ee448853fc934963246c68a13273fc67cdc9aaba4cc7c4e
        ]) (by decide +kernel))
        (br 55
         (chk 8 4 2 1 4 15 (p512 [
  0xc9f52673071525155e91b47c8b5c895a367340c206c52f6767f2e54e9291b1eead15aa50f74bc7323d7a5694da652d1b0d64f20a2b4f32715a52927629fdf67b,
  0x748f05b1848b829f6b93c99a93111628c57da3616d0b11a795684342ca7478fa2b48f0595691e13e2b2b3ed163344890aa70f26299a8f0797d88d29d1582ae45,
  0x60ae46163e8cc560a4cc18cd68593c529fdf68b053c75a60e2a4a6e92af4a7829720a0a4abd29e0b033ecd6232894140946b7f93ac109d22e0ab97b8a52f5292,
  0x4bc97af40fa3c29bfc60915828f797871279251c4f209d60bdd3d56847912bd3054a5b0be45d5a42c4f262f70a57b88f2f4a5a491592cada62326291ebd14a
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0xe4499ee889d535608fb67ab4414fb0b67da4c8f5c9a61268b34d1156c54e61e417d152969268c64fb1fe94a6a710ae4e89d9e89322249c9e121c50243a25468d,
  0x5d45c6460817e56f740ca52d83ee2a204aa9c6067bae47d45c149e9ee42ab42e9fc68b352618349404cf0f269a3c30511828aa465352567dc1526b925e5c9112,
  0x2f917105c2a2f19115145f681a322449a53344e2b90a5608c1295118c8a57d8fb34cbd2332f8aab48a888c54e27d172cd4581e5a6bd2e45c94a186060d6b91f4,
  0xa4a45424e2ea37dae460c04988274299bb4d055e99a892221472b829f54a790ff4157a2e94e529110ff829eebd404a52d8349c44d206809f63ee2a3ec8728705,
  0xe334a4a457a08a9129d3ab90774c92222632c10da40c960a0d12697292ad624a91275264b53788af48a97a3aab4811252ea22857d8d30bd45bfc4988122b1145,
  0xd1163dd055e97ca74484794f113ea945284593aa72958242a04448ad22422d5a6124c42d26215257b9dc4666f115e8fa539113fd2b12653a22849a3190f644a3,
  0x58ad3d8571052baf4492b6361f6465ee4560abd28d1e232f7414c12b53a891ee47e3a4ca2a7d05710a3d24d156295aa71221fc475393523c2f4c260bdd5a1eeb,
  0x609d546ad1823d89d132332155a3444cb051582a7a2447fab49d21546439dc3a9468a9321c501444978933de7e7b4c482c557a8f1a21058ca62223194c4a6bd4,
  0xff28c3da6251a74992144989d349325e8ff9f89d21442c442748b
         ]) (by decide +kernel))
        )
       )
       (br 81
        (chk 8 5 2 2 5 16 (p512 [
  0x904f0dcbe3f88d34dfe47a944d5254647f86c1da2e49d3c4722593034589368ab4888c2144ce439f64191e01f4590ed31dcfb23d021f5250fa4588b82a0e06b9,
  0x541a2c294c9828a513268a7506778184159e8fa0c9eb244488b1fd3b24ebfa9238a3f0367a344f48740cfa7ba56a540b0421493308f609f4b2273525ea0c548,
  0x653fc6291b5d30880a962a1068f85d24e328d046d2f4ad3a7d93e964c44ee37059394f0fe8f91b0539a65a211f4cc145288964867194874688d11a3ac6429633,
  0x22a8b119329fe1fc7fd1ca7a588d26a
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0xd172382368ab784eb25134165a33af40d48da595a9ec0d17378a57d9fc23cd109d8ecfe47c0ccfa58a510357d7ac91154c57a52a348e2935723d177da2cf6a7,
  0xe6119648cf2b7b9031cda29d0bd3dd03314ce398810b93993abd82897af44053146ccf5e9cdf6851634688f17a17a3b8198f5164f2b45e9623639af43c99262c,
  0xb3c67af4c946a2d0621c46c9939af481837b15322367344c14949ee8312f19f1b39bec8c9263ed8a3e94a8122e10620c160641423e5f4964f2b0c9a5c0c03c5c,
  0x8d12368184b3faf513410529ae064082751267c157a64a343f90512d1342867a3f034ccc60968f3fccf1ee89a0b1d52867af4c520a7f91e13d0352c750264c82,
  0x4529124caf48dbec39892c0e0a898d36895c3f97a17a67d2c49d1f819ef054dd2d34c69a2b17358813447fa4b058dc748190305ea7632629f66f1fd82202bd8a,
  0xbbed1640c910854095ad309e21c678190519c854d4fb678854cd0328a7dcc57a10388922a556867ae4958b89c63298a026495a7daf42b5927dc5e2a8b46862b4,
  0x1b8b880a4a2b50f4b81b2411c890c9408c6795e965274c51734dd7a679e6067b91f6993525e8ec6c184c18ec0d4b0511997a6e26acf23e360cf2f21c932ff1b8,
  0x3182fb17a4285f345a634e0717498871a4438d22586b338871a4ff1713397a267b8b4b0452a248dc55119593314a8aab5259a97b25e672b4349fc9789f3308f,
  0x1ccd221c4e54b1d50452831a94c96286b5cc5d020e69b87f1ae3645d1f4753a36b05a21ac60873224811ee855ecac9b879479fe0f28f19e7f91e730579b99cd7,
  0x653dc41c74106c12f5058c9930320612842bdc7f23303649f6ad17a245133ec43a0b195c90356a7429682a963a
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 159
   (br 85
    (br 138
     (br 143
      (chk 8 5 2 2 6 18 (p512 [
  0xaa8c3f174bd2351d0b966a433511280b4c2a54645a9a64b16222f4b34860a5345cdae4e2a4c522d27898a9314a317aa6a4e3358b1144e4a56521494c53355b41,
  0x875565688a02c51479598927e2280a360a585712445ae9e44ac3015f65a24251c452b29eaec144055d82cb5a6416268b17a1666498aa96684baa477225462024,
  0x3ab8a6a91ad490c9517163a2aae27a61494b5b097b586d6958d32fb3d484b124625e9b25aac44419362cd72628b34492a3364305222101a7ad6aeb134347423b,
  0x4d55548c4b6
      ]) (by decide +kernel))
      m0_sub_0
     )
     (br 150
      m0_sub_1
      m0_sub_2
     )
    )
    (br 150
     (br 155
      (chk 9 4 3 2 6 20 (p512 [
  0x8c90a24976999e44d21a19615550124cbd33e6afb0cf7dabe8b93324afb26d1f5b1625ea4a49d6a6291a7d9a624c9734c8b3ed1e2b35f7fcac90ab258ca622a9,
  0x86adce4acc9c25e3a9395949d1f2b88b4c524b292652af4c52ce3a64865274fb11324696b5a3e8b18aa19a94b47e9a1ef273fca1a4e68cc453def251fe8ba2c2,
  0x9ca34aca0a9eaca9c88ea229b10c2d62284a8d1e4153b27af8c91366d222295a2ad0ff848ff88b045293ebd62cac3dc45d2c8fd6e3a3eca1a668bdbc3ee2e68a,
  0xb2a4a16b8ec244d895518a3478cd304b50cf6893e8fb2c464e2b22c98264c449d2135d4e44f91d5191d5b70acd2664583a9368f2752e426ba1feb522c88e159a,
  0xd39afd6c8b91349517b6a02475211137db3cb3a18a6a53092cb1d9383fc2faf6e2cc865b9a9f011014fb1489ab48490589a2e8e88b80b466b4b16f2936b8eaee,
  0x358c586534390a2e222a9d0c4fb145b5364fa5d7a2c4bd44e4e3145ad7a9333ccd9abec3160a7d84a5117d91e973de862deb1c04d12bafb9a9098b84da5c5ac5,
  0xa898a02a9af4a327d1e94c451d0d194865326031f111405ef3323a98bfc80943101526864698a68c163e4c5fe4462e1ff01496be4066a8b1133355788ada19b5,
  0x10127d594c42deb154d7a9
      ]) (by decide +kernel))
      m0_sub_3
     )
     (br 155
      m0_sub_4
      m0_sub_5
     )
    )
   )
   (br 138
    (br 85
     (br 89
      (chk 7 3 2 2 5 11 (p512 [
  0x7b6f8c919212a79acbc4bce2a0c7c37a028f91f88aa5171b216332712a4475172125b359790b29c85d0441509b1a5b2f282a4c7c5cd2b858e29f25e96c764e97,
  0x92a62859258b9134c50945d01979412c44bd6382a73358f84899a26d6b0523f2d95852c641
      ]) (by decide +kernel))
      m0_sub_6
     )
     (br 89
      m0_sub_7
      m0_sub_8
     )
    )
    (br 142
     (br 85
      m0_sub_9
      m0_sub_10
     )
     (br 146
      m0_sub_11
      m0_sub_12
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_1 : ClosedState 218 (rootR_1, rootB_1) :=
  (br 146
   (br 152
    (br 154
     (chk 8 3 2 2 5 17 (p512 [
  0x2a79726584eda7370ad9bb5c9ba1ecb85834e6f69286a7290a2aa9092bea6146669455915d554a2acc4d721094aa26ad2b36153dae35c9f3ed4e56cd733682bd,
  0xe4a990f34ca2cbb48af43c7d9ae57b4c659665cc746bcbd42a51ae5799633469b5cfb0d7859eeab1f644abc6b9f6a91eea74c8ad184a10d728d44f752a7c50ac,
  0x5610e6690ad115a59bed524fd271a656a9ed757869956d73ed4e992e63c8b9289134c91b2cf27a4953b087b42cd329c9baa6979594bd2ad7042eb6fb544d728a,
  0x659ae57aac6683dd2f3d92ed36b90f49ca9e1485d0df61ecfb35d660d197a7ed743c39a1e85bed
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 20 (p512 [
  0x28c29649558b2d5a2847b1e4508f29f08a2755e66ac47d92e34ca727e58df4f21ae9354c25596539f542a527e7d9036b99b41b08a55053709fac49f87b2e9f29,
  0xf24ba949faad96144fb1f69912a254b1659aea51f6a1c289fa6485a3b3728f410ab264de5888da96a9cfca98e64fcdd4aa3bed2313e1ec9f0f228984b930aa15,
  0x85b44cb0ded72bc6596740e46b11856baf44bcde2d691d047b6695e9912f1ccd757d3742da22bd12930cb44899224c2da46b9e4652855aa555c7423a4612a4b0,
  0xb5694596a525ebd699412bac289d49ac43e8c5498d191a649b88753ca72259622626a55082761e9ba7ed135cd31af0b112555a29f9a66bd442b54acb4b889aa2,
  0x2cd58825ab4a722697926d748ccd5ed044f83464649d6d625e8d12cc7d4c856932c5143335325393ea8b44f213a68b2cad07bab4af6ba6452ca34bd0350d5a08,
  0xd0e493147bec8d7266b44116229cc8948d5a519524fcc53e91b4bd134fcb5a6ead53d036b94954d2312a89a9ed757887a4d9a0e6a9b44cb2c2549f465aa6af15,
  0x5f695683e8cb0b27c2a6ad1dca926616bb9070a2e47d1e4544f2b4ab56243c978ef155e951a7d743295b51cfb54efa21e35c830b9691356d1b2eb155ed2454d5,
  0x12352c3d2735cbd02a4c5a5a06a89633749e168a89be3d15658cf898678a22cccb58c2d1b53e5b531f6208c548d2f3b885a1e41254611a689a2a652177d2
     ]) (by decide +kernel))
    )
    (br 168
     (br 154
      (chk 8 4 3 2 5 15 (p512 [
  0x1409238291d10f2855342d37b4a0a815285095ea51428b9f72329e849273f4fb2c415ae678811d49f12e870b35092e3db355619a334731da2e8ea655a21572d1,
  0xacbd35c145325e8acb34d74251764aaa7156840a56cd15a6990a991234fcae85aac84a7d42fb07de34d740843e264fa954210b899ae4fa06aab91429481994ea,
  0x8e9a6498cd44ed2a110229e0a9b8cda08cd274e219a712855ab309f8485e9cc44d7b2951d95a7b6997a8e9717aa08bd84a3aa7cfc2bd3a35d7a1cc87335122
      ]) (by decide +kernel))
      m1_sub_0
     )
     (br 159
      (chk 9 5 3 2 7 18 (p512 [
  0x688735e8e7b91d4b6df4568905256ab24633d975b55b8983fc4d059d87f938bd4a443a068afb0f24c8ca3e9152ac9f50b5c3f889a0556cb2562a49565ac55f41,
  0x2ab165836a4d2343cb7aad5b1022cd23589336327c8d90f9aa4737167b682b6b71d2b6cd18a56aad6644d1d6590f475279ba1c2f8fe2acad59cf644d2ed72ce6,
  0x33d5b450ad7da0a508cd5597ac58996722e8eab4bd07ba64ab2f94b3facc284ada8f2b8995a971925e93ba28fb156b91d2a44ae3a4752943d02ab0a93e95a439,
  0x98a5c99a4dd13b7ab71d21e329ae69973359cb4456b2e5ccad8ba46828a3aac5ea547f938c52b4952f517a29159d864adaab2a456d9ab31563f87f0fa8367ab4,
  0xd34d43918ece487a5a2a6b1162953160a09d3da066a142ab1029fb0a3a334b32e45ca7c9931e4f90ea913e4cb1e4ad8a1ee1e6995b1da492b25b1743c35e96b3,
  0x2b11a619b6943d054f89f35d131636ba9e9dca4a9872bd2264a6ca35c894fcd44094245daec9b0895c1434365414b98991793a76fb2c25489da8652cb58821f6,
  0x1b45ea645d2b46d3e3ee2ad708b9ecf215e952ac7f50b2e536116fae92a9e9656597a15a50d7495d08bd3251dbc8b0a12a52bcb91025492a254cd58d3bb0b2e5,
  0x76a78ca4ec95b5e53050a5274a127c4fb5c2bc4d02c48a12b450a8ed7648b95e85994f8da1e89c148288143cf6c9a4a6a14a4089f4bc24b69a625c813d8a5953,
  0x4be12572927b94965a271d2121b4a93247dd2495a373d6b835a2f6f24d1d65ca47da
      ]) (by decide +kernel))
      m1_sub_1
     )
    )
   )
   (br 152
    (br 76
     (br 80
      (chk 8 3 2 1 4 16 (p512 [
  0x7cd456a9f41089e65a1a09ab0f107278a91543c5994e69cd48aa1e9aceca4c2d4a4549ecd4d54f9153556254c8321cb3106a9cf41f52aa32c652425134ae46fb,
  0x9e42b44de8795eb305f2ce7f9aa97b14af89c8c0e92a42c87226a7a4e819494d637374b5aea509da54510ca56a77358994126a5193856e6a5134e3635cb3428a,
  0x734e43fe97558e9626acb43aaba4a94e16c872c53568c3c4a4c18589aad7854b63642e4e10b5594e3463ac5554b11a335072968faad35627371ae24d4f4b55f2,
  0xff2268db440bec6d7286379270b043a171d0ffc2c6daed3035e9675628899a2
      ]) (by decide +kernel))
      m1_sub_2
     )
     (br 80
      m1_sub_3
      m1_sub_4
     )
    )
    (br 155
     (br 140
      m1_sub_5
      m1_sub_6
     )
     (br 158
      m1_sub_7
      m1_sub_8
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_2 : ClosedState 218 (rootR_2, rootB_2) :=
  (br 89
   (br 85
    (chk 9 4 3 2 5 18 (p512 [
  0xe4e26f4f8c930e4f23b3f42d5727e96a3282912d11ee1a33f829923249f4164e414c94fe5b2517b22deea78f94144444a1422c8122475898f244d5a82b453297,
  0x164ad274dc878497757d272a32f92c767e068a24e2454ba2261656cbc4ea3a9697b52d2d97c9cde0ac714145e8e4859ef1117268a042f4c2389742f481a48da2,
  0x81172859a2254ad2fa2c5e9a264a9e9616c5329c848f29697e4e49c96a4e6488b899258acbc89a220ba88a2a5faf89392564a0b1345693411053895a15a4e97d,
  0x20a3da2e373f1725664a4c90515d9294ebd9a85ea44cd8883d84d96e4acd40a7c648c94d4ea3250e22ca7464ba24a53d6d531f89324ac94145d09d229ee858be,
  0x615c5d45e3e5f1928285722a82905ae9a31f44c9e14a3dc7cbe871725e888cac338bd9a2484715cc293459251a217d2f238ba4cc148ecdc2789d2f97b24a9b41,
  0x29a2998d9190de85a5253974a9bde4f1f09d19c872e4c92791d0cd9a94a4f23b1f9284493cad4c8568ce5745c4765e8984e95e3e0ea3d95d2f44c88cacce4f35,
  0xce4d6aea7153264ee53bde4f2f08b29e5e669454b63a56cbdab692c752fa4898a9b35a98416ba8b959012ba852b5320bacd2a482a6f25224f71163465ea714e9,
  0x5b1f89b992850c231122d125717192991659aa564a5315a6924cd0498a528b26a4cbdc2449527696339054251722c45a2ebd42898a568ba2e2aa78d85c9a3912,
  0x282829255e992212bbb26322a6a55c8851dc67095c650a4ea9c4f69295c94
    ]) (by decide +kernel))
    (br 150
     (chk 7 4 2 1 5 14 (p512 [
  0xb66a2e93e49841915523a8e2994ea5c8c9128087d1364cc9c4cd2c5ec94a95688b264aacd48ca22a0cac95c5c92c929e30454a4e57a491b45e7a22ec933e3329,
  0x166f95d2c389069e8cb391054d532569a24ea8452889a22bd093d2d3b1752507192260fd0b1a23fa3e98c746f4bd7a2bc3c9d47f26c3f9bc60a4a68a7c858771,
  0x504cf1414fd833d0fe48b44125a2a48a0cfcd146c5669f49928a51a2609
     ]) (by decide +kernel))
     (br 75
      (chk 8 5 2 2 5 15 (p512 [
  0x547c49a06688711746f35c653a9f2266084527c0be37a046b68af492a752982a644590936912488ea05d3aa2b015e8238fe4dc2c45212714281c4bb251d4fac9,
  0x7a5444d4b9389d24e89c755e16c9126cfe4ec9b0ba7ba6e4dc6f459378f97822dee888de68c747bcbe3f1905d2f60a8c8b93042e83fb34958296d19408b91732,
  0x4bd1d0ce2ea226323a2150b175725050b448d122c9b2265e810ba2d92f1fd26224b94745caa72f40cdc92a742e525959361fe96476066f1724086747d2f3
      ]) (by decide +kernel))
      m2_sub_0
     )
    )
   )
   (br 84
    (br 65
     (chk 8 5 2 2 4 17 (p512 [
  0x94a850b25eeaf0fb0c8cd8e9261bd1f3fc31a9c9325ccd19d7a2e51a655191f64519ca34082e5f645a8c53334bd17285528ab24c670332357a9fb34f72555e89,
  0x691525c4b9a5f624e8dbec1f8df411f4ce53c88c9d1d46d1e404b91f63ecfc9fc5c85a3a2449d24cda4b9c48c9198a91b55853465268f8986514a46aac32a3cb,
  0xbd8ca9444c8e1bdee1731d42ce246c37bdc954289abdcd14783faf54e206a521433af53618af718a71214cd2f53e6d1f6464714f84cc4d7a689924da5c8592e3,
  0x511161ef0b1a48d9ee44cf764dccca1a4fb3b8ab1f63159269475461f68ea06c52f5360d6ab4683ecab88a268e8ab8bb14bd968a34f8458eac9a8c2e546b4c5c,
  0x5050bb0aac62a72c91dc5ec6453a4c28e329f1412e6774655614262b34a34d881214b92f53e
     ]) (by decide +kernel))
     (br 85
      (chk 9 4 2 2 4 18 (p512 [
  0x994750ea8e8cb190873dd1988942a0b14628e29d28d022566525680a931917b2d116464c52e4a65190f1711e174954598a51bed4a25d171f65d184a33451a89,
  0x6f21429a3e2741202466623587712629abc8f0e66f89bed7a5544585d3ac4d1528222c45a3e26518389d50ec518aa08ea95056d7af7379f6474b914d1685888a,
  0x99a4e578579a48d47c5c3153940923495294124a29371a3898cbe52a6cae2b19116688d13991321e86245012032f11948a03172029b9373594d4fd577b8751ac,
  0x31497254a188092a439f92e9a9941958a9a97b611424b92a42a6e83150c56895e5e9757d84ad7a651d49d344c94b93320299cbc98c4d2526e4de667d89192cac,
  0x2a5929a32d08f4d8214a9a3412ca349010ee8fc5ee6236a1495294465625d254d9314a45a5722e51f650af93a8f0b05d57a525e88744ca347a3428d8a5ea7df6,
  0x14d93544485a22b927e95cdd2a4443292a47a35a29709944e6223c451d4da26c4bd7afb1eea58f752ec23dd3733809171152f1a46d4a8c95089892ebd13f80a6,
  0xaf95cfd9246cf70862355e4ebece66d0de4cd2533946494871bcd64751138835c4d2b42c889c5f63b84ad4ab92268891344602fb324329c51e08f19d9a439ef0,
  0x17ba6c80a224ad726292b1948d9ba54378ba4fcbd2566f2564767f25265ee21c62cbc34a3c3789b284ea468714789523cc53babdf622680b1462a023ec993b8,
  0x97c0444592288a335bed4b2233711a3ec8d958eeb9102324ee05e7d8de46a04775c93708b5a50b236c30147994239
      ]) (by decide +kernel))
      m2_sub_1
     )
    )
    (br 85
     (br 159
      m2_sub_2
      m2_sub_3
     )
     (br 87
      m2_sub_4
      m2_sub_5
     )
    )
   )
  )

private theorem solve_leaf : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H1 := by
  intro c hc108 hc121 hc217 hgap hdisj
  by_contra hno
  rcases hdisj with ⟨hm0_b91, hm0_b93, hm0_b97, hm0_b99, hm0_b101, hm0_r107, hm0_b122, hm0_b124, hm0_b126⟩ | ⟨hm1_b91, hm1_b93, hm1_b97, hm1_r99, hm1_b122, hm1_b128, hm1_b124, hm1_r126⟩ | ⟨hm2_b91, hm2_b93, hm2_b97, hm2_b99, hm2_b101, hm2_r107, hm2_b122, hm2_b124, hm2_r126⟩
  · apply main_closed_0 c hno
    · intro x hx hbx
      rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr107
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr107; subst xr107; exact hm0_r107
    · intro x hx hbx
      rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb99 | xb101 | xb122 | xb124 | xb126
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm0_b91
      · dsimp only at xb93; subst xb93; exact hm0_b93
      · dsimp only at xb97; subst xb97; exact hm0_b97
      · dsimp only at xb99; subst xb99; exact hm0_b99
      · dsimp only at xb101; subst xb101; exact hm0_b101
      · dsimp only at xb122; subst xb122; exact hm0_b122
      · dsimp only at xb124; subst xb124; exact hm0_b124
      · dsimp only at xb126; subst xb126; exact hm0_b126
  · apply main_closed_1 c hno
    · intro x hx hbx
      rcases init_r_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr99 | xr126
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr99; subst xr99; exact hm1_r99
      · dsimp only at xr126; subst xr126; exact hm1_r126
    · intro x hx hbx
      rcases init_b_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb122 | xb128 | xb124
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm1_b91
      · dsimp only at xb93; subst xb93; exact hm1_b93
      · dsimp only at xb97; subst xb97; exact hm1_b97
      · dsimp only at xb122; subst xb122; exact hm1_b122
      · dsimp only at xb128; subst xb128; exact hm1_b128
      · dsimp only at xb124; subst xb124; exact hm1_b124
  · apply main_closed_2 c hno
    · intro x hx hbx
      rcases init_r_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr107 | xr126
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr107; subst xr107; exact hm2_r107
      · dsimp only at xr126; subst xr126; exact hm2_r126
    · intro x hx hbx
      rcases init_b_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb99 | xb101 | xb122 | xb124
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm2_b91
      · dsimp only at xb93; subst xb93; exact hm2_b93
      · dsimp only at xb97; subst xb97; exact hm2_b97
      · dsimp only at xb99; subst xb99; exact hm2_b99
      · dsimp only at xb101; subst xb101; exact hm2_b101
      · dsimp only at xb122; subst xb122; exact hm2_b122
      · dsimp only at xb124; subst xb124; exact hm2_b124

end OMA.W315_121_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H1 := OMA.W315_121_R2_H2_R1_H1.solve_leaf
