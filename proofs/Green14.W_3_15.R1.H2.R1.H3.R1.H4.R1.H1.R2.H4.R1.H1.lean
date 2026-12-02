import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1

/-!
# Proof of `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H4.R1.H1`

Credit: @Goodideax. Builds on reduction `R2` by @Egor-971 (@Genbox, @minimumnz)
and the 512-bit-lane SIMD `reject3` propagation framework from
`proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_R2_H4_R1_H1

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

private def rootR_0 : Nat := 0x2001008000000000000000000000000
private def rootB_0 : Nat := 0x2000000000000000000000155ffe002280000000000000000000000
private def rootR_1 : Nat := 0x102001008000000000000000000000000
private def rootB_1 : Nat := 0x2000000000000000000000005ffe002280000000000000000000000
private def rootR_2 : Nat := 0x6001800000000000000000000000000
private def rootB_2 : Nat := 0x2000000000000000000000001ffe02a280000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 99 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 122 ∨ x.val = 128 ∨ x.val = 124 ∨ x.val = 126 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_1 : ∀ x : Fin 218, Bit rootR_1 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 99 ∨ x.val = 128 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_1 : ∀ x : Fin 218, Bit rootB_1 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_2 : ∀ x : Fin 218, Bit rootR_2 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 107 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_2 : ∀ x : Fin 218, Bit rootB_2 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 99 ∨ x.val = 101 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem m0_sub_0 : ClosedState 218 (0x10004040002001008000000000000000000000000, 0x2000000000000000000000155ffe002282000000000000000000000) :=
  (br 159
   (chk 8 5 3 3 5 15 (p512 [
  0xe5bc7f93a76334af2e68a2de4997327839612b4bd6bd7c29a5d336221f7134bd4d1f669c8c6d5e82b626fb34daa33456a9ad550854b35072cc2b5f650c4d32c5,
  0x4c5e696a699e19711b082ccfe51a441fdf66bb36d6971aa54a0ea196866becd72f4ad6490753d13a9c9c9892aa78da91921534cf0a341aa6af35d5a43daad315,
  0x44eb6a3cc420d9a5eaeeb3d1432d26a3c3c43a76a7c441ddf64aa9e56b5c6a96fb5859b34bda387f51ccd4
   ]) (by decide +kernel))
   (chk 9 4 2 2 5 18 (p512 [
  0x993e53a553145d2f878d324f0f3ec23e4e98c5c89d25aa52d2f334d52b6520da63204bd23c4a946276fb34d3f53888cb22c66a2e9392745d06fb34c66a8532c5,
  0xd73a87f3e87d32daa2f49f4aabc5e90f45aeb131aa588b1c0ab2a116b5d43f89e897d94220f0b458cb5d5a69990ab44a95e899463ec83d4d176991751d0620ca,
  0x2a63683c0c8390781a5e8baf5ae2a4b922c8cc1d0b21e96a4e3258d4f4b932cfb57d4d1b8997f4bc4aae442d9a334d7a2a768b0c92a92743c7da4e64c1c64916,
  0x1a6508a1445294f9aacb2163254697c1d5e43cac99b1708b4fb2c1bd7a5888b34e23075c8a2d1cc949e3224f0732e948c9479ad13c58a4e8f2cb29c2c5ca7919,
  0xc4994b51c965f54d51e9e24e3640e46b9090b5cfa54d035cd1442d7281a44124815ca5632bd20e509f68d84f15b5162e8792b5359c195524a916cb66894c5d67,
  0x7a4214ccd1dd217d897b4d2d4b9f4648af27da6950d3a7a5f2315e4f883a427d2e64e45d03a1cf5ae28693bed0b41cd71f66490b45c862610347a269c8afc0b5,
  0x6d52af854c3e26838b32852f54c4fc6cd3938a1264699428cb2d5ed52143e83692a90a2444a72a786f2044b7d8b1879212bd53075c8af46c8b25e90b4c839529,
  0x138daa47da2665885c5d49969174446bc2d16324fb1f688dbd5e7f32e4785d53692a98992c488932cb11eb5b5ca2d5452e42a9c4d5e132cbbee37271f622efb4,
  0x28efb0af7d9dcd719681d8497c4c4c9968922e978b16b87da270f284993255e2a64ab2c89284d719187d24a1aa7139697b35d0b53d
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_1 : ClosedState 218 (0x4040002001008000000000000000000000000, 0x2000000000000010000000155ffe002282000000000000000000000) :=
  (br 136
   (chk 9 6 3 3 5 21 (p512 [
  0x9a9499146668d3528ad4caa47daf4a9a1e3db482f52afb34cad10720cb95ea8eaa29ca922444b4c4f5594250f4a946bd05567f3b7da042f4837d87f69a665ac5,
  0xa20f4d3aa8d342ca96665aad3353e21cb93342381a4890f1b5235494e5ca952e2e4954986d2a490963554b442ca97da544aa4234d4a894cb2c41d035e90e3686,
  0x52d3d64a1e28e95c2df627ac96baa72d598955150b43c95a4ea7a7e91b5d72ad085becd3568af43c5995e6f1664797244aa42a5124388f5cb4d4a2a4952e4938,
  0x4994ab346b93b1a6d7a1cf65a2148b87b27e0e4a9aeaf15e2560e6b89551cb44a961668af3360e6bcfd524fd092950f0af43d4785bec9faaab4b5c51ca96bc8c,
  0x7b78a24854fa1b5c4aa425acfb41ede3ee86af145a18d3839af3faa93b51d0f0fe51b4c162d712a2de9734ebb3bb6aa70b27e8b88595e9561e0f4b09738883b2,
  0x468e9fbec2bd9a9084851e4292ac92424aa949fb68d319269a2f0f5f2165893e24f438490723c9f45a7e9727e25c9f69c8dae41d3149c83abb092420a395a434,
  0x59693350b32884a7e7b34c7a5bcae8cb3f51d0ba288b28f0b4a9092bc484cd5790e9dd0d0b3f82c54b8b2bc4aa1e3fc9c3255e45c2e0e28c34e669da2e165b7e,
  0xe454895325ae839720fed734d0717ab952a9c0084b994648cb2d548c94890b123073ec7da052a5c89190942e0e4ca5457a1ea38872bc892e552fb52acc69a128,
  0x931ec1952d5892283192698d332506bd12622c6f20cc95e90b578a542d52951f62a491b5c6b92b9fa4e87a9e28af6aa66a
   ]) (by decide +kernel))
   (br 76
    (chk 9 5 2 2 5 16 (p512 [
  0xd9627327c45b34bd1a657c1c5b54a6ab2c69a7e5793b2c449e76c9555f65b4d52c59649d0b22e27652ca83a9389568d51aaa1cf43ecc93555e4b94345ab56721,
  0x29288ad58d542c4d54a59a3549534c1ca94fa1b55aa110b878aca1d136a8d52b5632d98b2c2c59a9e83d946af44d4e2c2a10cd44e1ed52546a8fa54a95962969,
  0x2a369aa25549292d52167d9a729b0866d645699a6d2542daa13692b811f628616698cd93d85620de94d858115ac0a5c54a4ed0b02834886d129569122bc7b691,
  0x24e4e60f6144c5099a89cc6b220ca92b652c5296a3a1e44c6a90b312c552324b12930f1aaa79387d2c45192750992a5216879521f492ad83852bed2962acc4a5,
  0x41b59ab1508b124e839b53f254839478ba762f44fcb14cea68da546692a89aa6cb3110e57a2658b02b0942254b1c6ca55afb1a67d9139c961c4942142bebed55,
  0x42e6258b4d0f08b2a4d3989624917a17a7119495588cf49e262bcd551885a9
    ]) (by decide +kernel))
    (br 150
     (chk 9 5 3 3 7 19 (p512 [
  0xd043b4ca1529f40cea136a549da2e6987f35c879ae83d2464a56b2ad58883212950a5899926b96245d275255319f47acab4acb144aa866b91335d5262a9d7b31,
  0x455f3174943d1753ca7cec93d4eba28c9dc4c39276a9a924ed473fab75919689ab22771356ca3aed95aa1533b5253f45c8db5d92294d732c7506554a9252922c,
  0x6ab2c53c548816697b17acafb9158835d5344ca9a2e69aa54a6a97b59058aa54a6a97b65b0ce42a4cbb995aa7862c9e8dc2e923ed2733ea654ca7c5d3b4f8ad2,
  0xdf68c99a71127315f6815e8254a183a9e66d6432cfb35eb23eca16ac9c15b0bacc4c569aa49d1352c65636112b6b4d5ac8d71651920549216cd2f4a4b544aab2,
  0x320616cbdd69215ac59f625d0250d24142cb849af2f52c12e50d6692cda688129b5d19a3364e42e274929a20471a9a57196a893d350b0a52a4ad6ba5cbec6435,
  0xed6535491b4d753f10b28efb32c99a2ea7a8e51d4fc5a36d704f528bdaa8a7b5f168da5587acd240cb97d76caa4c6446d737d9968394b4ae334dc8ac49e96f15,
  0x9b078c8a392a6ba0e23d0f85a46a1d2451d4f95aa7195989519543eb25be9b4925e95a92569ab196585d27ca5595852f4d52469785ccaf9dbed2f35e4e62e164,
  0x14a33527296b34919a528569076b86ba0f7b61f2b591338398b61f2b4da489dc9d47292d72
     ]) (by decide +kernel))
     (br 94
      (chk 8 3 2 2 4 15 (p512 [
  0xd554ad9788d94481d65ae172388a73b8b9448b11aecdb49449f9132a759a3a17557d8b483d53972fb297073161e294a914a6baba22471b2a8aad0d738a9d9331,
  0x63eda6339165f5479dd94d58c8d307d3f20e878d797a8f59216ac84594559c5d96ab2100514c6ba2c52a263fa24855693d35d2a66b242c4ad314a2aa8314a37,
  0x9592ecbac4629f681df44bd223ed0258d7633610977da1e246d7148979c885a1eb95163228f4d4e559b0d54388fe53a1eb99122e4a52767da0e8b28a5c94aaf1,
  0xbea328325c34cfa2b2b99c83a8d73ece28325ca6ab6d21ae879a67d25491a12ad1135c92a56903206a5d35ae4250744cd74b9ad69e8632b12129184acaca9cbc,
  0x1191f6
      ]) (by decide +kernel))
      (br 98
       (chk 7 3 2 2 4 11 (p512 [
  0xf94a8410769488a494989a4ead4f5428cb548cac23343589a66a942eb54669aa9350866a8428626d541a048b95d2b456ca5a621d69284a3083ae96994c3dab31,
  0x42c9f2d3610a28c8fb48c69aa691d2466ce6b23ecb922e8ca1f0b19aaca2f530da8ca1f2
       ]) (by decide +kernel))
       (br 64
        (chk 7 3 2 2 5 12 (p512 [
  0xb07a28d36424895517244c85a15a40fa8cd8566d53287da46cd1f46d0b0a526d1363233d1712f36c650f858871f4cd6ba2d42284cd0da1f5169fae43eaa52ea5,
  0x8643c8a3fa85f64245bdf685a0e93a869ab1162919728391387ca4939168ca122855e49d4322cc4ce42367d5895266c4c3eb0309245f6d510b464a93ea7a6688,
  0x117097d35424ac84246a16b8fa5ca1e2c28f2ccb91f4ada
        ]) (by decide +kernel))
        (br 148
         (chk 8 5 3 3 4 17 (p512 [
  0xbd0b98962368b14f92f2c4459665952b5c899479795258b2c589465561633c9f549818cc1d42ad20e87ac236965354cb2aa4fcc987cc4b1585522452332cfecd,
  0x2ec943c254a521592aab4e62192951b46b8daa4a32899978d535810849ae9544d4964cc68635485a2657b2561548511064bc652234ca1a1254cfc98c3caec5c4,
  0x5d32662464c94890b2123ecd729f6d36d3442df6919f43e9132daa4b5ec258c6542a51aa05342d928ca543252a36a3285e354d12a2371353e33610b38158883a,
  0x2a54d1667d32caea9aa123264451368fa14435cb385953
         ]) (by decide +kernel))
         (br 166
          (chk 8 4 2 2 5 16 (p512 [
  0x6922cd0fb2e95a83891516339158852c1c7da06d71168515a6a8a54299aa111624e6bac458a854a66a541356b296b5ace4e5949519a54ca75292a7b7da2642c9,
  0xb2a515a34d4b1905152d54354fb939ae03fc9ccd7da1f6d4654a1f6a3a94d59da855e2aaa50510b0db562a9a854afb3550f9fc843edaa525190d7a489584ab45,
  0x5d29e939ab2b0a5589ab45b0c64aa94212f838a11452f4b5142865e2f99e5194e554d74992c58a767f528ad6a91934c568d74ee323ed0750a9466b550f458658,
  0x14aa1ac4d53ee461b48b0a24ed62b0d9d3db488d8a5b393319b6facac6ab490839424ba949185b41ca9d0d4a6ad2456805528ad41856a94914be456229453d63,
  0x155162a14aa94d50fbc08d514a51b49435d058c1d4a6a866aa6a519a6a8d5336d64fd0742d9eb11633d7d90b29e93ac61e
          ]) (by decide +kernel))
          (br 100
           (chk 8 3 2 2 5 15 (p512 [
  0x78fb458875b67f650ead59090b4ec44d079d93fa3bed1b35cb69168999a54d5e25eaf83a366bd6662ad15a2544aab4cdacafa5b57d4e549508af41cb1356433d,
  0x914a6ba12355593344ac24a4c640fefb41d2a42d0720e9235633915894908b32a8425c833a92a21c835799a1f70b43d13459ccb6a245654a4bd493ed3b0ead75,
  0xaf311ae93842caa54a84d75792f45c842862e1f6a146cd79897557c7dd0c509ae8dc9e9241c21d66419ae45a864220f314846463683aa52b59083a2566589238,
  0x19444d2743d07a4a72a10af24e9da16b37d9
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0x9250d64d5ae8acac52f569b45893941d79accf434c7b7da1e14256bed0f6acfc16250d65195694e5cc2483a123ee766b8cf1aed343e1615a6aac44d8ca2d2ea5,
  0xa729545d64d5147ac9aad31665c9aaa9988954664efb27e9e99b070afa392f939531387842d5590a0e142655a6bb59354678cf56898ada65549196a9f443883a,
  0xdb4fa272a4d667a2c42c46b9f721b68735956b4c1ab6d576cb19119ae99a2567323508ad4846064298c9d4f216938d35754f33457c9eb28ca84ba85b447578be,
  0x56956cc45b4ca57632aa8afce5274cc3d20f5d556b26a95d645555655a9ec85a6354678adcc812acd2ad655e84c2cac9aa8dc9c2c44acae95e5cc2c58c0eb26a,
  0x7310ad858f691236848a29f1123e8ad48b54de1464f916fb40c466ba4541c56ada2b5ab0b27a57432aab59292d53ea1c5c8a92542e4a7beaab5d3e8556b2bc99,
  0x33344a94643d64d515e848a4d8521599476b20ecf589332c4b9224d52b26a8a7556ba7d127ac927b4ab66249d7d6856115ad5465225548b14745d278586d14cf,
  0x235694e97489213355d2a490d6421d5f0b5f5032b22a50b4395d3347d21f5989afa4643593bec6994915e69d6562378fb4653e245270750b5493867be88cab52,
  0x425a60dafb41a9cfa43c57a1f0744d230de2c6b291a2652531564eb6919691c655a3eca708f32ab519548ad08559448cb15a53898ab4a737856aa4a741bec5a5,
  0x14754bed0faad64a48aaabab0bee8e40c81c64cd9190918146e132750c50aa684a56424ba424b9ae85d9eb4c979a70f0d3849f723acab57d084b4cfb1f687acc,
  0x4ed270a4c9d5b50aab470cb54a4f0f272524a9a1c8c549438b90946e4e49c9652591a3885a852f5d61e5a4a2d0e46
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
private theorem m0_sub_2 : ClosedState 218 (0x140002001008000000800000000000000000, 0x2000000000000000004000155ffe002280000000000000000000000) :=
  (br 69
   (chk 8 4 3 2 6 20 (p512 [
  0x30e295106915e8354bb1314e6b408a7284ad648a512ebd1f448ab5630f0a395a361bc6b972a10e30b197099799e2042d8dea5838b1484539633114a58ae61e9f,
  0x29aa355660c3052bca720c1b54aa162a042960e204975e89541cfa56996b1099ced8b1cd4f24248a5e5d242aea9e59c4c99861244d23d857bed4385a554a0bb1,
  0x5bd2d35652a10ca59a454b0712f41e42389220d2a5244d5828a509152c1cc933d2a7b0ba51857ae489038a7428474b8b90da19d439ca5a211244846942d72855,
  0x6ba2616d4eede5ca85211f60a34ca184898a423eae52e15a62b4c18dae975e86f64cbc414d26aa7acf0972535d286a2a272105d2b6a69085d075216a9132e616,
  0x29c7dacaa51bc574fb52e265760b0b17b410dea0d3c
   ]) (by decide +kernel))
   (br 101
    (chk 7 3 2 1 4 14 (p512 [
  0x1262a112250c9e12a511a96824e87beca746abc2a6337dcb450c254ab11096a8999730f424ce9312f5496218aa9414b16b97235e122448514287d3c84a4e4e9f,
  0x7b53d1d0921c284da1434d4cc98887beca790a355e11aa6c3cce29cfb2cc244a12eabe7a3ec57a85319689
    ]) (by decide +kernel))
    (br 80
     (chk 6 3 1 1 4 11 (p512 [
  0x6c2592ad31496898b155ed510220ad718b092b5069f12d56902429aa0ad4b4e657becd72e506b10d62bdf61ae6642d723ed0784a945294d28ca9628a929d7293,
  0x20cc90fb04a3
     ]) (by decide +kernel))
     (br 72
      (chk 7 3 2 2 5 13 (p512 [
  0x22ea84a5483a5a3e90a56995f65c98ab314a519665f47da0ea32ce5a971ab4b45e95b277d8bd2b60e1c47b1bdae62a0c628a52f53541cc5968a51ec58a0d5f0f,
  0x1091525295afb14ac931462a0e8d86f41df635d92a321
      ]) (by decide +kernel))
      (chk 9 4 2 2 7 20 (p512 [
  0xf51a514146990743eb69db544691b6b88d24e129fa081ac7b998671ec93354fa4f94ed329a354fa2bc6d3da350216d4d29a2da044253193a1e9f0b635b5506c5,
  0x13070fab9528848db272bd2f41c2045d938a987887bed0583972a54a92d49ccf109648de3ea5b0756acc29daa29d0f9a935438ad948a71f43d98431468979091,
  0x2be169383857a12bd21cb12822548782a045e8bd4192ea30ce3793b8d84984a4e26b9087849525788127665224174872c4a93282944c3c32b3c20aa74b4ca3ed,
  0x9ec90a1e4a9094f99e588b1484469474ac15028314a212a515e84af4ad93a8df629453d4a4e418c854140b4c5195a4ac24468519077d5eabc87909295059da96,
  0x46fa7a6634e16144331046b1bc46a3656ac49fa09050e64b906b124c41a7e1253c34c9d0f24287a16a5296cf14a678731b4de19f3b43d2e12a2112c892b50f46,
  0xf9094925b073ec849f64ae5aa35888751d0f21eaf0a957c1d06ad15e07184a363eac4a93d94628e612c452a26a09630f33c2c52d52c1d5a9520641423561829f,
  0x95122944f52f5eb4c3e90b3ed7a82c6d0ad7064a9d5b518d743a2641d5b29d133093518451bed1341e823249a8fa6a90728a947d893bed072ea264390b3ed46a,
  0x9c892a52a4ca24c4ed06378e62073b4992e4faf4698c2588612ea944091a490ba4851359c6f4194925cd352aa4fa1c51325e35a262532689890d2666a787b53a,
  0x17a7d0c9484f6a524f1331e426de1c4408674d93abc529a61627b57c3c27c2aa9c6f5e90912144cb1
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_3 : ClosedState 218 (0x140002001008000000000000000000000000, 0x2000000000000000004000155ffe002280000800000000000000000) :=
  (br 89
   (chk 9 5 3 2 5 18 (p512 [
  0x89652536116562a114749e56aecc43546d7d85a55a043285d509f54a204832ac91628d54d452a6afb1f4a78c9839f64ed318794f4265e33212255137db3d5b2d,
  0x43095287b1f6b1067bed0358c8c6b9f6a53e8c512f4259255b5c2e9f7072c4658872bd2a4b9230f45ab442458b2d0e83851ecafb2722acc92ea442e893bed07b,
  0x57a122144ac1c53b5cfe1f68b42616a115e458af18d430f5292e7d1aa4399e8d98211243abcb1355f60da9aa84d5224a31629529a918492746c255622ad222c5,
  0x481534929ec254a22c21635a2d1b1fc6350a94c5428af295aa6d142418fb41d6228489a572743c63e7a20e1257c1daa2258a51c8b41c8925221c9540a126f10a,
  0x24a8ff3d2041fe9e898cb1ed5f5d0f65894d175224086743bec01cd7314b9a78a68923b19250d0c064d72e8926733eba50cfb1059ca9a2499ccf9e87b40a2c28,
  0xe4bd0b5087da0f3b49d2aa514ac5065a84c12bdaa182a0c152a1572f19e839ab2110719683cbcfb23753b8a42a12e27dabab152cf4939968395e2a58a2445892,
  0x29
   ]) (by decide +kernel))
   (br 69
    (br 101
     (chk 9 4 3 2 5 19 (p512 [
  0x3468a9a667153499c860e97ac41a452cde5b52890a9450c89529aaff4f8af1a49129a90821a8ea7c4cb6a52e92d4a4820c2ae8d25b105214a95d484ad355630f,
  0xbc9a11a3dbfcce1412bdfea125daa11a36ae41fd42af098cd521268ffa9ab53e871fe6a8c106f256b95294e8d1b4ce932764b4ad509062b541414a2cec8295b2,
  0x8d26660a9453a160a2b4b9294d52e26a93546883a35af2f1aa54e7699c14d62af7f48d071fe1fe98d753326cbe429f29e578777f86b25a6f4cdae3fc91242b92,
  0x9aca1a5a95988c102e9422292b794ae5e9ed352214f6f3543560f2f0fb9aabc3fd3b534aea6735b7a8641daa4d28e6790a9429d4a46834a9448a349a3545c94e,
  0x49a338651245103f1252a28a564d19d1a1650a20e7fdc4732243385d1046b17ca21c98c969aa578ce289bc2568d35445378e7295092f4a497a9e304b916c9a33,
  0x2eabc569ec3d8ba4a52b41
     ]) (by decide +kernel))
     (br 86
      (chk 9 5 3 3 6 16 (p512 [
  0xdb54529ab290517f9aa97a0e9f077488e2bd1220ea6a3541d4d4572d519310ffa6b04911825c922bd2ad2a1ae912e46b9724fa34d512d3561e3ecb989d4d0e4d,
  0xe89d14a244c722965235c294bd85c4d2210a2e87e244e6a7a945c8d76267a107399728d90a7c184652154a288656a9bc389825288d48af4d616d4d553b7a947,
  0x25d62a583a5487a422aca56b97235d3e099a166b1de1efba998a8711a50a16106716254142d7a1fcd75590728c1fa1f0b289073fd622c55343a441bd42848892,
  0x20ea513e90a82b97f844d4afb41e1eb10e2629f635d7206d53539062e4ff83a8c234d615e41a832154c58a2638d0d2d2829493ba6913a1a5a57c3df61821fe8d,
  0x52d50dae62a8b130e208d5394a3fdbc52c3df72113e224c12854b0708986e3f1490c90a6f5282b8fce629c38b5c468e2949cd3e4843194a37af428a35726b107,
  0x16d3141c
      ]) (by decide +kernel))
      (br 74
       (chk 8 5 3 3 5 15 (p512 [
  0x990abd14d5297ac553c3c5e8cf3eca197289a5ebd7f98a1bc84dbc48a932d2de84a8487a16679f44ee9aa48b74f13b7d9945758a909fd4a3146733d3b29d2707,
  0x4aa114a2bcb1468da5eae5fefb1563995e414bd2ad4e2f4ab89b14305292c54a57890c2c1583a3ba34b1508bd2ad8a0fb338fb60a94c92f62634c8d0ce552248,
  0x13d1075d5045886d35cbc60a8a5e860a62a52c5722c4c126a8d8b19195629a5d124aa2ad12a511a2352e55af455962948c911490ac5
       ]) (by decide +kernel))
       (br 98
        (chk 7 5 3 3 4 11 (p512 [
  0x72f14d9da62848a35c88d4f6262e51342ca293e29d7a8124c8297289df6bb070a54be7629c91284ab182184b6a58989a9ae622e42534f5754a17d57131dd0f0f,
  0x6abc5e9fc9e98f51e3607f338fb4d1354098379958ab0669f51d3c304d703ea969f4d0fa9d9160a0ee6f11a69af45094e9f5c8578bd28caf37dcc50c8c53aae2,
  0x28244e16a
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 16 (p512 [
  0x7b5c3e842ce4215887d89946b916260898a124b53899a77054857235e26a1082b05427f14e4f47d5c8c148542651425c8fb5ea254a2c5051622c54aa1425ab07,
  0x29c6b5297aff17b0f7d84baf47f991a7a950f89a350ab926625e94a42b15c9ae0fa9f1fe4f91a3fd2227d2eb90c8a05f6a710b4ed72930fb2e8d6895e82f93e5,
  0xaa834bd46bd2722353d60946a51825ea52a0c3e260423486d40b5c3ed0518ebb131629095d89c3c90a461c5ae25ca561626242ff4bd131bd023ee1ebd10e21c,
  0x528b10afe1c5b2729d9ae0a58bfc2c54b0f0b6a2a1d1a10248af4650ce29d4a8d1f433867528672f471469ac2673927d4a8705f69a8dae02aa0dfe9792637922,
  0xf97aff27caf3e9428125e3fd46358fb89a254a0de4494e14e671f58240a942354e4b90255af45297a9f42b5c5389113e6727698a8dfe878ff0841a6426728cc1,
  0x78891c444cbe26415569125e558de970fa1ad121f5229f5e87b1752130426a5e9086d4f4a74bc2e90e60a360a14f2f1f653a3626a11823095e469422f4ce7d0a,
  0xfa1747d5289ea5a5b468051c6a6b11131f54b217f87d3fd3514d4f5136095621562a587a840daab24cc150841956499746b0aa0be5d448fa1f526810d63ea349,
  0xc92348510242a364692e7d08517626895ebfc57c653e9121acb17f898af455912a517a9e9f6264887d2248d1132e982a557c3c2c54a27cc12ac60956a5292d50,
  0x7141458a6a17420a247d25d4a0aaa51c4c93551a2948d2ad0a2bcab2c4
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 62
     (chk 9 5 3 3 5 19 (p512 [
  0x8492bd20e67a957224498a0a6ab4c609228d2525c66248a0b030b9c08af2451a8110a2053e6aa0d8a14a5b57c838af468d527d06c5878b92542e99ea53554293,
  0x3c6090e83898a55345e922d728489ab65a9714f9d93b4ad5d14e58c0c579813fd0325e7624a057a29d4a15e7133c9f12489a548515e8d83890b1341d4d9d8714,
  0x8d1c546204d5418978a92b5ae535febd354a4972679425690735e66a51aa4bccf52a9da62e4ad14e56af40d57ad71465395a6ac1c5694e4ee0e50a96124bc653,
  0xa367fae420626cec3d97d7a62b5c579626a8af2e58a3155281418b93fcad14f37902419ff074ac219062951ad71aead8d72199f2351a7c5c95a29cad6b8cf15a,
  0x9211248d95e3597e0a15281152a12b499a5e42cf642c8139b5c87a36a72472b6991a25a8dbed070ad254c57da56af1f6314bd2b4b1938ff83c24615077d98a87,
  0x1408592f485256891093fe9a85bedaa276ff42d9ea30533d8ad2c5063ecad314d58991b56c589aafb266d715a2b54a6a86bbee66ad90d0b33d46871215ea526a,
  0x1489698a5329211a63052a114b113522bd41853becc510356a44c290517cff6ba0eb10fb2c69a41e1690a951a06382a3485508468351c572bd2722e5136ba94a,
  0x35542484b154a0d1a29434d7b2144d1233ca38be87a348287db3c7b38a0d221dc859cc5897a62a0d2aaf1223490a25491828412154a2e490982a529c52b0a26a,
  0x3290a449ec678b16a90a628588fe54a34d5568d51c56743d7a830bd4a95a469aa12a732147f52c846a838a42a70b25ea425697c7d9730f0c22c5054867687905,
  0xd50589cd4a9518c89040d34717d91a
     ]) (by decide +kernel))
     (br 86
      (br 72
       (chk 7 3 2 1 4 12 (p512 [
  0x1bec8d5ea52710954b92f658cf41d470b0977d8d712e51a8afb3130952a1c4b6127d9093ed4618ca553ac41bdf63fcd746cbe9692f2127da35423ed2d44e1eab,
  0x9509a52a5267a8c4b95e9e8974ab2c51846a954e190419775
       ]) (by decide +kernel))
       (br 67
        (chk 7 3 1 1 4 10 (p512 [
  0xe1ecc92961e4ce4eaf2962961e93c84508c14b84ce364d40d563eccb12aab41893a42fb519bc9aa5ab08cf32cd73258225ca31f73b17d6250c7db24a52c54309,
  0x2851aff1575326a142a54d4b62853154cb42853bad8f
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 19 (p512 [
  0x1578851926ae043995f31518891a655c849720c0aa8d57956a313e4b9ac8194a4b906b1999433548d0b16b95f31a086bcd4b1103af891a06b14bede67d0612a1,
  0x62855297227c90a662f5214d50aa5608528f641a3414b81a1952891964cd0654a555e14eb10b6c14c65b0f2ba4f65a588b18d8b135c60c853e3545d33d2e20d2,
  0xa0e659fe774314f2d4a8b94ec6927c94a6684a2695418a325c25a46a717d332064a8a53fd3ec146d0a3ec30a8cab156128832ae870946c44e572d46ac47d8891,
  0x29a1ec95037c4c9f39a968314ea3578cf69859e9a4d93bec3fd0331a274125ea3cce772113b3d8165219d9ec5f3886d2acb38be251f67f01dd4afb44ece29c69,
  0x47fa07239dd044190a234aad1513085146babca94b9b78505f767a18fb20ecf0d79994f2f08925483b3a7da641c91a664cc5b51e962669abec3a2fa5767578cb,
  0xaa8c9a86f29d0951a268d14e85254be40c699aa42952a321295212a297248d271d895a1b047da0e6b9725121667cbc2d9468595713b388d25f4d12a536a6a4b2,
  0xca94d9e869687da3593659434b593326cb98ac2324cf49c9db2c23582b9898c90fe7f992ab94f292523095296cc60e9525e6794d33c469a5fe23572235036b86,
  0x3ee36a91539dcb54653ca5ced4311a38a9c54cce5331152608e25b438a350b898609528d294d52622f4d538a1713099a34976b98b2fb3d84959fe2e4af12864a,
  0x4490929c4d31507b38d79dcbc624c984c4c28e6b29044a9c97418ff5587125e6792d595359d95f2fa5c84a4e59e8696aac4b6e229e5e9f3587dcd4bd1fe6b933,
  0x13511a154a2d34b92946bcd6de4d4a596a8c
        ]) (by decide +kernel))
       )
      )
      (br 92
       (chk 8 4 2 2 4 15 (p512 [
  0x5ce27b22612320df70557c854e8d182529422c57a4245b126a4a0e659c46ba6687468c52f68214e38af49f5d44853110a9484a26c19a991504a0d4d354869b3d,
  0x983d8e30932c6f2a52e21c4518a2b88a8312a318d625467498e630471419bc41c71498cf094f98f091829c4c51248529a1ace22491b42a4c584c51348d9169a2,
  0x8987137a45461bc93294295461bd271b428cf282999bc1a89251c252ebd0de0dc635e9622f4e23ed823ec26a44c5424f6658cf2f46b17b410cf1bce64895f094,
  0x8712e24842ac561a6a944a8952460a87889484b120438a444fa55061bda612457a9c489125292a6f4984a9a44aa04
       ]) (by decide +kernel))
       (br 80
        (chk 8 7 4 4 5 15 (p512 [
  0x79932ba90cc61e7f905938ff3fbec21dae97882cf46d34e4f33558839aecb06f629ae44a9c4a8d753c0ccf498534b1659562c43632e0a5127a46a9ac920612a5,
  0xfd2735e0e0a67305e3695e85a7c2f235a34de0d74d5e50a2164244a9c095b8de52b46935414b19e89f29e5b3329a43a7a97658ba9a6852248d0771fd1ac535ca,
  0x43858437b78ceaf28c6baac2adae932d8a7c3a360b0910e44d2930e2adae8d3160a9109558a4e1fcb142d5e10ac14b84499e93bed0335d4e2146d24e6b998953,
  0x61c57a9d33468c12c45588258a1c2c5fe57a665853d20b2dab6d14e21ccb15e32d0e21cc12bcaa8d1f654a2695cb5ab311562ac93a093d29a2c59662a544f95e,
  0xff2bccb6a92a3549a414da35ccb46cf49e8823059633c9f28f4b
        ]) (by decide +kernel))
        (br 72
         (chk 7 3 2 2 4 14 (p512 [
  0xd6292f53a24415fe4fa1e518a5205051b4a6a0d8a950d62bd0b21c9f194608932bc8732a347d8892550f214c19aa52ab26a0ca4a97557091f653a1232a5d4acb,
  0xc1266bd0c930493528e2a70bd518772f60a2923dbec6ba0e87c2c8705f579dc42946a7468c124cca29aa32bd06c525e212ab24e2630f49293335282bd06b
         ]) (by decide +kernel))
         (br 68
          (chk 8 3 2 1 4 13 (p512 [
  0x58a955eabc9598a538956485395e8d2166a29d395e94910f9ab2c2f5af33065cf48d24d5e5ea9e421ec4d51ad735455b142bca73daf50226a8d4f4bd20612a5,
  0xaf13555562f435cc5c08d72f2553e10b3051ac551c2411a40c4d5525aa90d74ccfb46a8d8a8702dc24fb2faaaa7d1a96a9a226fb4244689489b142a5f646a9c2,
  0xf651b14a71f72d05ecd4d34b5f6659a441a3633a5a5551346d3da289709ea7081dfcd653a7c8da5aab9889f4bd132a446a4c55a8d8ad71132557a4bc7d996315,
  0x1
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 18 (p512 [
  0xeec551926418a314a49b150307578c15d432502a090593d3471182a0889d0571938613054197b14505351632d0b15289b4d9db2c2f58a29acb204c552c1e1295,
  0x60bec49a9d0229e62c514e54c82c864e97899a948353ca79d84cca746a961ecb1393058a6584697ac505d46a9aa7a285eb0663411622945b468fe294bd698a68,
  0x4a53965cc450cff43d8269860a353d65c842dec9484f611a69a9c9f65ac42f34d114f6558bd234ab62a054a304938b17da94204a9a08fb99b150e28d0f1062c8,
  0x659754b45383d90a814c556205314fb144ee0acb348c511b13e4bc9c4bc3cf63fbec7d84bb2c931fd1a24f790e5359e9844b4bdc499259252104c117a55bed4e,
  0x785a35461026d266aea9aa930428a84aac7f9acc21964f90661608614e4c198a350e28b4d067558812f5264f946d71263b9468742b145e869d15312f58a15705,
  0xa28152c148383d8926aa954142531538a54c52b65cbc3ecb64b43ec935295ec115e53983310aba9d06f285c4d1a0c1504e6378b24c4c14194e3494928b41a690,
  0x6d5585891509484c14b8649b4cf40d0749a9d4a6507b1acab20d02051989b45155255b0281498d52f46597a53de434d342884d541bca1781408af5061213b338,
  0xae51af4589565e926998bd20a2683a84b5c693254e6a899b05968d14e4ce8a8490612ecb60857b2d5211a5890aff2da58b2daa0de8d25cc124c589ae22921658,
  0x9742457a9a42b2c1952ad0a831270bc428754e24a4d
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
private theorem m0_sub_4 : ClosedState 218 (0x60002001008000000000000000000000000, 0x2000000000000000004100155ffe002280000000000000000000000) :=
  (br 85
   (br 63
    (chk 8 4 2 2 5 14 (p512 [
  0x5cfc4ca6aff968ff262c542e5ead0c994afb2658a246a510e730d6438c529d4b7d24821df63fd3252b144c532ad0e6a72f88d2046f1822fa1d4218afb4bd1689,
  0x12a125e249428b3288b26446d422cd170995b14a0a3626b4f7da1629c6122d1b7f8438bb6532d4f1f6848b72352c46d2742c8b7d98b419f8a5d3ca7052bed16a,
  0x3799a84994198d6399162349146c4522cbe53864ca99fa4ecd1d485354a53bbec4c4be2729aa5a8eb05319f8711ae5e18241a62539028d282931f653a
    ]) (by decide +kernel))
    (chk 9 5 3 3 6 17 (p512 [
  0xc14b45f791c67a35ca5328a595a0497a1e8b102b3628ad3ecc53263169f0919697a1f2d18aa7c6e4e20c911ff4b12235ce27dc6c17dae878ff7da2c45c851aa7,
  0x124266217d4b3ed0b19aada0cfc379672b54f598a72f056a18af16cae49c3d8a8b21e7f9ae4be0a35d7a1aebd1fea7d1686132ff35cad1fe852543489552a8a0,
  0x484e20732b9be4ea1a16fb012c54cab42b4ae389492b4b3858af1a42bd429895aa5c2c579fe0e27dd0d0b4a8ff56a35ae2167d8c15c65a4154724d0b9c8a11be,
  0xc6b849c64e26250c2421d4741628439b4979cca2bed4ba1941314a318a16d96449bc67e132f8590f21e51cfd2d27f1b1aa5ae46969f709468389fe8923439a44,
  0xd50c6c11b4162942a37d82f9a46f18a85a9451b54b34c8cb06bdac334692f4cb144c58abd05d28e5a5e91aa584a2496a363552f8493f27e97c2496c3ca7a7e4b,
  0x12f4528834c541328c195b1440a82ba90550499629791d5f6a146c246a8cb57a364f4bd29e9f8cc83196528b7a174954e5a32d821ad42731221ad4a468552a48,
  0x9e0be7aff4ac37a958a991321627114a5ec2c4c96138cf46b9961c55e97cc443b152a1969a9b425f6193a169a92750d0b7d996cd0da4cb143ee1662a95421c4b,
  0x2fa161c4a942ceea15188d294525fe9ea4e5796662a54a393f15f2e60d4793a8636fb0859dc294ee49cfc58cb5960de852343893f858cd3fd1afb5093d065306,
  0x4085d1b542c50cd97a7e62c2c9f887182859dcae42c5e15f3d0d6a3a16cb095a0982c51929090b578371bd0b968af1acff60a84e63fcaf1065290a4a8e2c50d6,
  0xd749c5192a
    ]) (by decide +kernel))
   )
   (br 75
    (chk 9 7 4 4 5 17 (p512 [
  0x1d2f5ea3e1620a849f73542cb128ac3a5e6b8b93ecd717a514b66a3ee16ad14a7d041d5a6bbfca0a132f0b95694b0fa192f8590b3ea545e9434268a95a9d1a8b,
  0xe4cb49a3484a0a2f5f627a3295aa55c8c907348d6264ab45699335389071f6529bcb9162648a52e4df2f13213f41d2f31ab4a3a5eb1528b11c4c94a8415733f4,
  0x7da46b99a8a39273f5ad2f33c3ec899f99f0b25e678b94f4999fcd547091ae15cd77d93235cfb5393f162d741e1210ead304a72923694ea5658bd1f46094e42a,
  0x264ad7d996414fb32c3890e4a94a5e9ccfe20cc615aa52e45094a93132b385897abb6f5245e9274bcbdaccfc49a94599968fa194324c93d244a9f6a0cf49e927,
  0xaa91fca7529f4448a35084b552509f48929d965981fc871c50659bec438ae598fb43d9664a0e43292194755497a10f4141c3fa1e97b2c97acc632d56a642560a,
  0x690b4aa8d4a0c138ac4bd15b3567bec7d86b9a8ad388ad2f4a53f89e97a950c99da1ead294cb96a9c12d464b4938594e608d724cfe1fc9328ca74b59e4fccf25,
  0x35c41d46bd33c938815ca7a989850db0b183435690a2b454a0c814a83598cc11225ca8d7a27f0b1a4c1042eea635
    ]) (by decide +kernel))
    (br 69
     (br 135
      (chk 7 4 3 2 6 14 (p512 [
  0x65e9624c54a568873ed72314b9348cb4ee5e14ec53ecc9264bd2e6f22e4b12b4ea286a52f4c524c629f66117a64de47505790e5ccd43232c58ae5073aab52a8d,
  0x1e7124d3258a847d86aa64bd2e4e22cc48a94979264ca8434bec4ca825ea558a6f1124886287d224c6314b940a9c5795a8f2557a244c54c962830ad1c66ac912,
  0x715694b3526aa0b14598c52cd262bcb3408fb06db890294a5ec5528c51
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 19 (p512 [
  0x966afb1357dc8405d3bcd5477da5f0b13116260e167e424fb295aec9568918e32f114fb41c6a97a2f5f625f23a2d0c4a898af4e222cd47dc84515fe97b254e8d,
  0xd40c2c560c1450d5e9932457a0e7d972bd14ab1132212a5324fb608629f6af5e9625cc2d2a3fc8721265c8c4395e21cfe25b3f628c2a87314b5413fc5135c62a,
  0x35a94509061fd0b52926af146bd6283ed6260a8421d5e17c6b5eb141626741d42a28814c58a20b471af2f85a94fa1619aa16a52c4529632320afb5c8fb1f684c,
  0x8c55050982a4c5795a3999a2b58a1fcc17da654215a5e895c28cf315244794197b5d930b0c17f8a56b9f63ec2b8eeaf41e86588af35d5528cb18583f050c14fb,
  0xaad314b99f84c94ac52e425444ab4af2e67efb3792f1314b4cd242ad144899f9214fd2fae92f848a4c152f83a941b4ad7da0e97ac42bd4a35eaa62972810fe37,
  0xf6cd6a932810d559a4c7d8fb2b5fe47a5e83ac54224415cff7dac462af50632cd70fb52accbd0d7509061fab449966204914c54a4c97ac5379fc25452932a0aa,
  0xf4649426a95a8338883a947121c9335448e7efb62d0c21ea6294a76a9052129a9fe15aa198ad57d8874d60a3ee46a507dc846d1c487569829909241c4395e2b1,
  0x7d86f4bcd621a950e0e2509bcaf4989aab45994a60943050defb4cb1491ade424fb9fa8e4265e1fe838faa13246a99235cfb2e4c642526cd162978fba9ab47da,
  0x56a5b2f099669aa334d53ed66609723ed2f568d72e464cbcd55e9c441d424893f32210d472d982a106b51d42489bd3152891204a51aefb1414167e835e8a13ec,
  0xfb1ae609f6a114e518fb4154ab913f3594e3268ead12350912
      ]) (by decide +kernel))
     )
     (br 73
      (chk 8 4 2 2 4 15 (p512 [
  0x8cee6b98aa118a9d9428941e123148d8b1506761727150c147fc8c9695258b2d215385ec248929d922a4af0c15c98a2c4a52be9e7d25a10d9657a9635a9e1e8d,
  0x2d3041f23d42cb0b3508e66b5392d64c3c4a98a5c9465099e2ba8da4e9fc14679632320a2952362845295974f3e86523c5e94ab91dcd7172b11626b8ef230914,
  0x5292a6d9693109fcad425ec254925e35a9c50cf5aec91524d59e5797a938cb1aac50af2c50649d434f3e84b07350b2c5497a3799652942c54c8c518a54a840e7,
  0x94a65c8c3b87340a554e4fd0712982c9cfa2940791e37b2c3f8a55399ac54c92319e529143f95c23d32b1848b15043791e990b18487f4c86d47c1616a10d5254,
  0x2545e85d6284292ab930a7b41132668c7af572910cd9385e932811c466a442eb058a4ed652c4a94a9673366a830c55499e5c88308aff18a52c1462
      ]) (by decide +kernel))
      (br 71
       (chk 9 4 2 2 5 17 (p512 [
  0xd0c27da547120a7d6b8679634f06658ab431962248e2428699ac141bd7b0f0af215352a60a1bdf68d5c86f1f495cfc2d8e212e1ebd28212d4b878ad50a658a83,
  0x6b2f61ea927e35c9cb1166909fc5899e1752118ccf1bcfa33e1257a355a49ca91aa58a4ead03d43a34af508d5242ad2854e1bc8495ec9152a10962dace0e2c48,
  0x5c9af490439967ea7abdf61626bc1c538a721d5efb414c5468629726f19e58c245c90553d2c1633f6a8ea4292a2bd5a25489354ad46bed42a30a91fd2a6a8a78,
  0x4a7a5c1d921c49395251d3549cdefb1752bdf6c925a57826a5a9e1eb30d26a896b14b946e9642449d4e84c1d92237475bc1930b0adadb545caf67f752624a94e,
  0x4cd1622c67a66a543e90a438ea3695e4cab421e4e890529333f98902294d5254ad548a5254ad429bdf64f493831d56ca2ea9e9eab4244719886393a168928626,
  0xc4152905e3bac4d52e5f6254a4a7aa7a94d53e8652246b53a344152a13f4aa0aa937857962cd31462c151a1bc7f1d44a8da65224c550a643150b255021ab614f,
  0x1312bcb90b97d94ea121642c142e87f15e38a424b54f2742d0950ac42c4d57d8fa37a1
       ]) (by decide +kernel))
       (br 81
        (chk 9 4 2 2 5 15 (p512 [
  0xa9232855ac50ad7d98aa526a85b243ed8a57a651235cc518a35d4a67b047daa498af420df683ab52a4144d5fefb2620bd324bdaac50e26b9927dc2456c1d4e8d,
  0x7c2c6099a5d49f9fe83568ad4bca910956b2498a95ae56d4515e592127dcd41153560a62a51f604a6456891ab68238a62bd628c914a50b14d718b09838a13049,
  0x455249aa5a26450e46bac7d2c4ce6e4e18afb03bbecc9598c9569726f0264de43d6df615a4492a5c9dcd50de87a5abc7d962439aa3ecc54ca867e2b499678c99,
  0xc527a538a3bfcaf0de5797b3114e284c638cf49f8bdb08bd3567a3fcaf52ab5f61fefb08da9cc17f9052867e97a647da944190abd628911447da94a15ccd44c9,
  0x43357a52c15722a56f29c42ac48719a990ded514f2f256cf50c9c488a4d04c14c94a1bc60a943291220c6f9fa65f629d42414a548ca114a82d6d6f18254a650e,
  0x11b3ed4eff2632f0b8a830541eb73f0b6cf14e56931354b17da0a3ed436d2568d86f2b4a38ad37cfcaf0bea77d941828a79bcb129
        ]) (by decide +kernel))
        (br 83
         (chk 8 4 3 2 5 16 (p512 [
  0xf4a154c147db1566950af4b4a92e8892b4913b858974fe484712c4d6112bd4147da0ab90ba35a4ec504f2c5f635c3d0719244b5c245f6429928784f90ab5068d,
  0x8a7a0e368512752852accaf0a949daa9acb44b53252ab425a4535456bd7d8fb0715b5fea7a0e36890d652853294de0e699295215087d9fcc90fe10a6f1fe4e1,
  0x21e7fb14a19e8eefb0c57fc6d06991061bc62a0ca16a841a0ac538992598a107f50accc952a44484325217da0e834cab43ed326794a2cc3e94aa11214c97a836,
  0x15e3e99258b542846f398989426f3f8ee2bc414a1379f56643cff2cc
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 15 (p512 [
  0x8723204cd50856906fb48ac421df68387521cfad51524846ab14b126291d767e2bc4154329938aea52fb416124249fa9e6284a90b6d1a64efb143053ea94feb3,
  0xe23195248ab427e0b2193549e52354632a5278782fa846f65a1c1f552609222a4852460e8306f7d843aa48507d2b4be9141b1532102a1050a560a56bec35d062,
  0x8310f1f8de35caf41864abca943a851210e3bc14ad08166b2485992284ad3ba94648ee41952b11626295a3ed4b09054ac5063a9427d488859f4ad8a185952a50,
  0x1524395e2a60ead4190b2a41564e85953053147dab45794f5498a58a0d2a1f68720c3a9828dab43260a568b141a5453cad46df6a54282a46532442992777da94,
  0x262bec284fe5c9f71b04e318cf43ab5223142e5f6cf17262a1c33df62d90ead4aa0c314b915e652b5f61bd923ec54a12ad196a5508228ae8ea04b10877d8fad5,
  0xf51d0b50836a54c505ea58282d94a58bec5fd4f2d8e72d12f49cca3bc151a870875697235cad42407f9ab3d9a33d5afb314d506f84cac6a9631b508c50cf5e94,
  0x631ce1e254d782d1c378c70b469dca78a11fe9518c91588fb18d0524626873979fe31a845750b4a5424a5f641d0b17447469bd327f2fec18fe588993543569e7,
  0xde5720a7dc2c314de950e23ec9943d4a890fa2553242df62165f41c4360c41e166f96821d1e1e8d0fb2950b18cd5378a195a39c3c0d45915a
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_5 : ClosedState 218 (0x40002001008000000000000000000000000, 0x2000000000000000004120155ffe002280000000000000000000000) :=
  (br 152
   (br 89
    (chk 9 4 2 2 5 21 (p512 [
  0x390b354a337917524a76492750a945689929d92498a1528a5a4d0e0e14b3f57493a171b14a282cd21e168490742d62a10e23361285aaca19162b6be976bcb4c5,
  0x3b46aa8529333f43d5e2924aa9488a82af53d52225a342465ab2b12643495a566aaa593856d539f8cfa5c2e760d53a9096487d58b344c8af95a2e47732ad14e9,
  0x4488b56d1507af8539fc66d052f9eb5c54a1622d3fafa96444a1216ada089ad3c418da3b935a7cfc56d0ea7c3c2db619f8a78d89546d0952a1e60c9df6ab18b4,
  0x582b112a5ac91555611aa65a38fe0fe6a8c542196ad29d5e1f61229e3629e65dad62a593bec84a4e5395229e96124a122445a7e839292bd3fa4ab6ada0885b34,
  0x4224a7cecb966852ced4f216ce92aaf22d5a2b6430f14e9d90f50596bd90fa7cf66a33e85959a0ab43241b4251b66b5424942879aa9914766a128d8c93f92a24,
  0x22cd142d5222ad9da9f3f2ca2827d194a132616afabc5255f56d9ab68af21e2f1b548225aaa111b8b8bfa24779f8fc2b7179f99e29451a8652ad0acab54b9fd7,
  0x9a3347d265473f0adac9393ed2d5e222a53546ace48908952946568ad4c9bc6a99aae8cb568eea10be974392b19ea7d5c5ca7244821d74649622a6c92c6722e6,
  0x96a0abc1b95e5064f3d1754fc8bae92724e54d7e9e2bcd5a0c3c878ad1b45894a7f25cc392e8b15a66a8c56a9244a425c99b0f0aa24547459834b9d85689522d,
  0x45c8b94e84a9466a445199a29e
    ]) (by decide +kernel))
    (br 98
     (chk 8 5 3 3 6 15 (p512 [
  0x68d34155cb44754a28ccd4c9aa34aa52f47f94b42d4a5ecbc4bca55c91ab693253a8ca08a5266163886d94a55a60b78f24450a825e9774bd4146a549fb361f07,
  0xb27197845d0b4251155a348b916a5094a228d29556549b50ed317a3052a3888b0d29f1c546294bd858a5438ff12b594254150852c2d772b29eaf4a599a85c744,
  0xf48d5e87194ddd2a0e288a34a54f454ab223653772231d5189ea34445464ade4bda08c117a52d1d178589323ca522c95a54469fe9e8ffa0ab28e9395ede45ea,
  0x2b4568a70d29588a34bd15a88c2c459428511a5eb4a304851c4
     ]) (by decide +kernel))
     (br 92
      (chk 9 5 3 3 4 19 (p512 [
  0xf12e2995a875284a8dabd15a46a94cd44846b34a722c5492a6991690af44a93329cde9f07dcfe22b11414695269a4e1c732930cf4cd214a88ec852758a960f0f,
  0x2a50a7c288bdbe9424697d28642a59abec468d322d6233cb122d0e909594866a21657ac48d668aca824aa429a89ead5e90b2b53527225c3d2355a4fa5456ac54,
  0xa38311cd5acf12e5196d2988bc2d2756a94051419d53b11a8b56a7c444a56755a66a250e1ecaf11a95256a3484194537f96151d7b53e7ecf15943a42256a35e9,
  0x54154a16bd22222c9185ac4b09632715251d5b5883967a359a0728d1a69394ab116193a0e8ba76ae95a14b0b45cff5897b599096153c8d49c85a4ead0b18891a,
  0x727ca79d89545ab41991a11e8ba347d4aa92236baa5588b142c952a41e895514d383a5656d453891185af4224c63d96542cde5f52e2c51132a95462a52b07155,
  0x9c2d2a42d212169590b45af432a95470715a28285d0e222b52b9485095a4fafaaeaf222a9469af4528d2cfac88591e3dc1d2b33a710e21c60e95d8423cea2169,
  0x2c51aab1147516a525e4a83dabc974cc8f8592f388954595d90af48592f2549ede57a43d04ac8a7af83317c4bab499a42a515a52a16a7a2d622cb2114a5e8a14,
  0x2344b94f674ec951fe24e2e4694e3fd1145ca73793d235123d9295dc8bc
      ]) (by decide +kernel))
      (br 83
       (chk 9 4 2 2 5 17 (p512 [
  0xea32561ed2b22cd33b8af25f0f65843e77651fe8b860c5e4ea1af419255a54bd2c62e2c4ff9da944eecaa9cd5f6325350c9555f681af51d22e27e067fa95af21,
  0x5c5794b0f21e8b569411a6a095f5ec25af2f182578af6993b9691613346d175491b4ee6aff23c45d1a839a6af1123e85f1f57a4255b277d8449273d96254b25a,
  0x23485589c48b558b107f1c686324ab9a8568d27b24e4e9511a38a257a0d63d88d3f87f1a767b282f4fa5406eafa4e7b24ca16490ab152b5c5290f5892a5ecd32,
  0x15e2c8c952a856224e30592fb13b43cf6594e245ab4235277d99249af52b0708d11a234693d894aaa7b15d16c94a83d92e8d1b427c9759eca469c5622242f234,
  0xd7a950ff424fa2baa1aa646bfc39b24915695e1fd27069424595694236b254a25454a864695e714257ab117a648713e9421c48d109389b4912f443ce2329a67d,
  0x2841646d2f55a609427111e468c150b248ba4e15e8d49f1e2ad921fd1723446a2eff30b0915e48a969e91a71569352bc578fa84a3438992a5c9
       ]) (by decide +kernel))
       (br 62
        (chk 8 4 3 2 5 14 (p512 [
  0xfc8d7f8ff33c96b10da6aca5422852a25a28d64d513eb12b26a9823589f1ccc125d962544d2523599d16a113e57ab54a2345b037a0c9691b6b33dfe489c57afb,
  0xc65a33521242a587ab420d6227daa354b115e2596c4c82e3ba1d2111a236526a9c496862548d523431438b634c8d9099e83568ad13e2b5323a9aa355474106ac,
  0x2c4bd899c8696a5152259264845b52c3c24f0b4f4b1aca3a66cb49f9fe979425791e11aa53fd46564ff588774582da1638a8ccd21652a
        ]) (by decide +kernel))
        (br 101
         (chk 9 5 3 2 5 17 (p512 [
  0x3527a79119e83b9fefb216699bc8b6b84fe770b83a544a90e13efb34d522a52b52d56892f212b592c616254b1057c45f74342d1a2bb6b1af4713d5393ab65aa5,
  0xb4698d3085cd4d3a9a85555693d55952fb0af9c8d29e8af2a60f0f4744a90e4d45595b111a5f60d2fb87a351256446b34aaac436cf46baa727216939621dd112,
  0x7d888aa435c5c85a4e0e8d4a90f16241ce62b507358dad310e398b1334952b3217da1f0b053cd666a16ad216ab7da573506bab439a673d305f6a9c9d420d64aa,
  0x5f645d112a60e2833d41e1e8d11a1d48d888992348b58cb55a9506334df6242839ae6b2c51a3eeaa21f0b0613699a27a6699c7b552529aa06444c10c29aa2ead,
  0xf6686d4844b568cd2b5219ebec999a645a1649c1d62a10579dd1a95a52089286433544494c1d2b4c895aad0f4f899555694d445c6f22da62774345c7f9ae8b2a,
  0xb15b214c8894683ee166f83a562acfb6b89f41c932144899a1feab22c9f7da347535866aac1fe9f56891234754a55629e3881290ab4854cbed0e50421d56ad14,
  0x55119690941c3ac451d4b86b22e611bcd5468839bc668da9092183ab4ab4c841daa8eab52211a3a9ac87608d308d27cde49b34ab19b2154a2415e36cd44521f3,
  0x90bed0e165211228b58a345894f3fd0fa1871548d71fe4e5fd0f2c61649cd709727d52a4b353d10e669ae83ac67e21cb2ac51d2a49fa1f0baacb4444d52887a3,
  0x5899a8b15e93a1c33466abdf63d0c64bc6bb36f220c972ad0e3349f2c457b5d2f1630785d04009523ecab49c4fabc8b2883b1ed54048fb9092241e5e1329e877,
  0x1ac41abc
         ]) (by decide +kernel))
         (br 80
          (chk 9 4 2 2 5 19 (p512 [
  0xabec5255a192699f76d4381351ac14ab5d163043f8da45a552605f3fa929391acd08dadcf40ea542648d2b616a9c843792f234d39c8872446d5693942b5d56a5,
  0xad8113b4c953351524cd05f6950734a8d6588c1354b1968b13695a0954f91e439fc6d07d97d62636b9210972348f7da560e54c268ce2c4c1a493911a94b04b14,
  0x9ab3642fb1623249f24437a122459ea30c9485fe1c5aeb15693b2768eab4a1bec11ad72b59235e5aa310b37a2d9b071061c909558ab2a46d4688f21c85a1e99a,
  0x88d60952d5048916652359a5684d216b6cfe6aab1352acd556ca44e493b259a56ac44ed9a9951865132a98a3579af350d7265feb10992b5922ca44955533248d,
  0xdcd46d41845cd48d38ab4c11271b84317d0e49c7fa34c935aae7a0d52b53d39a724f9c42b4da9919a56994419aa7515a852726495a8d588a918c6f10a32ab4ad,
  0xb5682a95e8715e8d264a48e2479353248356a2c2b9062b516488229967227e7117c56a448b27e48a0daa20d5f4ac1ba57354686d11b5b4caad9a5dd412642e2a,
  0x5cc325570940c252c9b6a1c1fe618b94184ac4a1a6a38ac2569174e53322f2d506161be06cd08d7f9272baab0628b09a2bccf25c46a45074
          ]) (by decide +kernel))
          (br 107
           (br 150
            (chk 8 3 2 2 4 14 (p512 [
  0x610f0b11e9f3788bc2d43182d3458358f6245566f14c489928e864964914aa2d5a1535b2f42233f7d822934678b8d342d16954485b616ad3047fdc444c7692a5,
  0xbc298de5ea5cc93d8b1325462f4c927a5193ed30ea5ed0c9e8d351a3516524a4ab67d8dc85922699bc4a922468e28b55ab4649561eca32b25895e34b0e452adf,
  0xab1921399f9148f1befa55d093a94342c6f4fd2b9d8ab0bd5925d16951562349992f6542ce22ad521c50b25d221924baf49f44b344a96209afb1a6531
            ]) (by decide +kernel))
            (br 160
             (chk 7 4 2 1 4 13 (p512 [
  0xa4449358af422ea94a9122a51124454af4b17db342350b56869884bd4d51722e3395a4389166cfc42d5b294a84388784a4e85ab45e9928ea269211a54a5506ab,
  0x11d4442d946b10a1964891aca1a6a354591b153292c69240eb6c913e3794323d16fb15a97899bec7dc2c45b252
             ]) (by decide +kernel))
             (br 85
              (chk 7 3 2 2 6 13 (p512 [
  0x5d2e86ad0f64292610a95524d62aa712164234d0b0e22f9443ed934307a42d2f64c5c3ee228d5685ea22d32a52f10f0b0fb88a351d52a24669523288d448e283,
  0xbd0b338889a4913da944fa5e4cc8b0e309445a625e6f27e1612e25469a14da99db484d2491938fb27a97c5d4b4689f9a6649c46991695212669a664d6cafd244,
  0x10b4245950b6493546bed2952c3ee7e1ccee0e64597cce4b90a3daf43a88d4
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 17 (p512 [
  0xdcec51864a54ad5e8a324d4ac114641d0b6986f64abe66097d0d82a52bcbba3a4f9f63ecc906eb2234711fe85b24d3a1ab47d92f27da63ecfe51d2f85a25174b,
  0x955297a1ee1653d172668bcfeee58bed9b5f08952962568ad39a7617a58a949f0973892aad1fe893d8ad1474ed9294ddcb15189f22471112cd418cedf483d9c7,
  0x458c92f53d90959147699926d85a548ba66235f6235922b4bd1f633a5ec99e8fbaba2461cc9459f65a4c9574fbb69714767349528a915e8911345424ad28a266,
  0x647ad6c945a544451a4b88b4bd928ea8ca1a2e4f8957d88d324fb1bac55a3246996251d6c9eab25788f5897b4f8fb34e661fc7b07b5f4be8d8b8d332433d952f,
  0x50b4a4699270910bb2a5264ad651e9f3393d549ea5e6493d212b8a6a8d163692b21e8b127d1ab4becc94a90964cfb22c9ea5ec927c469674ecde3ed173d8a2a1,
  0x69fa8e4fe76112a50c2aeab5168486d2244f6b2ad2f6bd4766651c2be662bd093ee8f7f4be165b47f29f2942c85cec85d1c5793e41d03a78a3bee7f335493f52,
  0x779e96238a3446859649223246a134e28b5684aab685ab44a87522d5a4b952bd0515ea7c64a1c569655ea164f53e8d17742c9a1a4494e48b4a939a4a9512fb25,
  0xce4a57da795b9dccc4a8a34cd8756a2c51857b353d2c4c11526095e459468d5284ccb15792e8d294c95e85ea353e0c73b0ea244973892a7b0a521cb1b4992a31,
  0x84a54a1a2ead29450efe19a
              ]) (by decide +kernel))
             )
            )
           )
           (br 131
            (chk 8 5 3 3 5 16 (p512 [
  0xdc243170b1fea99d8ea62d9a6f51cb450c6538a822beff2bd0b2951a15e8d20c713f88d2c4731dda61c4d5276a0d0c4a99a970ff52a7ea7b4e5a4ccaf2461e8b,
  0x2ea34bd5e48d0457a7e909655ac7dca53b99891a093b34c4aabd330f0de424ff27c87b4c8314a4f9fe57a652a23c9f12a8ba929720d9a25d175244b91e995889,
  0x614a869b548d19317b88babed5594c245792e849f65250620d6269857b24fb1a69f9627d9de423eccd20c3fc24d327caf4aa641aa8364851932c927dfe42caca,
  0x3aabcbc8919da9e1ed5ecd2965ed0b50cbfd3cc2906c10cd4192727d46af7d9695541ed5f6769ccc17d4a5787b0b5d7d2aa5336f648c5caf8311b5066146d388,
  0x12128c9f1a673286a521691146254a3
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0xf4c99fd56b21133f3fcaf12abd099c2d4345d2aa54c873614c923487192cd2868ba95622b76554ca18e2b089fb689dbfeb6af09a18ae228a9426906a9b266b21,
  0x9496a86188a521c717fa2e8d4a858a764abfc51abccd24506254b12443ba1c1952aaf2164690b26a961e8b09dd96ba27638a2e52d957a2ea892ee85acb5d2c22,
  0x37a0d0e08e4792a972bc9aa86a9a0d9a12a8329e9a99b3f51cec9691a3fccd2ba27e6a4d51a4db688bbfd4f1fe43e140ee47b0b59b28e62bd7b53d171a6ffa99,
  0xa5c64abd0642c479522bcdf3f13f93a1657c5c39cd546cd012d1f0b27d4a648a3922a5a5864bfca55889ac3cff1fe9f9e85b20d5e21e4aa3c5790f9aa864c88f,
  0x8a524e529439e9632d0e233d0637abe1e13e41c3d32871814a87123d5e254712cb3f4252e1cc9f8de7127e87c9c264e27f558a91fc4cc9cb11324aaac2596288,
  0x7aa64b9ccc97f85352922b10737f89552839bfc4aa944191eaf3aa8c519858494a378712c41c4d29385792effa5962832ac558954194c559bc0266a548dea33a,
  0x4241b5fe9a94b0f14a3fcc28496532441abc3b8f634a7aa5a9485a461e2649f2ac83424af3aa543a87f13e8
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
    (br 71
     (chk 9 4 3 2 6 19 (p512 [
  0x75c90540d2118a5c95e5195f49e0a87c1e3aa10d388a062e53e58a42166a54149f24eb119a438909539aa955e8911a174a5095968831c55e428ff2758a85f6cb,
  0x62cbecc52e2ac8be234911b507070837da0f2156893a1f0719a4a95a45bec212a535471204ba1f67351871315163f146419a66310669a1d5e4144588d82a1f0,
  0x2e93911475a6908445a6a4a4f051a6939124159e4153e58d04408e2889ab4ed118793f1f4a782a360eb913e42491838a1a4ecd2941a8ca52a0ad75893540c1b5,
  0x8cd87c1c2a916276a494f213d90efb57a249d92e0b4d538896a7e84b2425a5d059398a0e23fa54d51aa52a245ed2a6aa9c4fd0fa98c92b682505ab357dacc469,
  0x1a290f286a68a7879aeaf22e761a68d5053f2156bec699174fe22819554b4c527c5050f9092248622ad0f645a9e0e14a53b5c4ee4213ca353ab5f634c1ec5f69,
  0x3727589ed4e212426228799a445461951669a5429b3b43c8b58858a2d0f88a9c5e5419d9163e9112c59a3255e2c46343a0ca0909938fe9119234d0f2bccd9391,
  0x5e52a229910958885888a0c9e42c93624c96248cb457aea9f911419a645c3d5b070d35057a20d62294418c2b1469462c53e2bc8b2c4a534c14a6bd0c3f92e96a,
  0xa610aaac455ac908badac927cb1889232d17a505271bc8b82a5a0e33914f112a74114e4582da04991c511699412966bc447146c14a090534e230f62992242a51,
  0xbd2c488922c52222949f40b4c589
     ]) (by decide +kernel))
     (br 92
      (chk 7 5 3 3 5 13 (p512 [
  0x118a952223069e486ba13d4f0f18a35c952c516538fb054689ca948e94349eb30f27e6098a93c154218d6b22432ece1dd16ad15ec50d399a5e93c1493c3e8307,
  0x45232b51a93a7c234c582a06a1326316fa5151da58d32ccc51a69398b7d8787d4bd1d1825765659cc53066629e5ed349e0a1aed342434d62b0ce6d223a6b8fab,
  0x4e555424bd40c529621cd2f4e54f0525e8bc8c4
      ]) (by decide +kernel))
      (br 101
       (chk 9 5 3 2 6 20 (p512 [
  0x1bfc60e2e2be4e50eb29dc3c3551aa996ba0d3c49ca7c451aa99ab3f109568ab6a94f88899a82569a491468af828ff49d0953899d4c2f311469a50552a7df735,
  0x9a96334d349c62cee5a296c51fcd3276414d31fcb1ac91751d2188dbc4b66684cfc45e732f6bcac424c14454bb788d54c235532688b6a95755921245094454a9,
  0x4baab3f43d3314d34dfe998aba9d6f4cd4b279090f304b30a535a4289414378a7242a56990687a543564e41a0aa149c1c4b91d14a8491d425635515f6927f276,
  0x19a82a1e2bda7339c90f0a52c52ad31a67fd05272825894b09978ad2f244942a53540fa8b7fac438af2506ba444d59fb14aea82a4c9c66a0a4be4eb39694b116,
  0xf4388869a08d74eca0c9d9a2847f96c69c454b2113f46a12a0a0a8788296250abd0f20b4f6994152c7fa835d2973f9395552d1d574ac9fe50509aec9e7622ec5,
  0x1e7f2388a34256226b9593550f69a862b33f91ce482a4663d5743c67528d541487c4541ae86963c88a12aad35a72b2a2c8e7e066a1d4f969a711a9ccc28b1715,
  0x45414fd53a1859ac45694a9f35443d4e772d1418b8c1574d52bca3b0b499396f51ca3d267f2314e49e9a48e0a60450906a9b34939826924682112a5244cd16f5,
  0xc0d6482d04d53026a95f1714a66b0a6ad245269a8ba8f3f29ea39626b682624b8a9682a956ba48adc3ca5a2c53e4e87a86ba2bccd29ea6444acb4d273567e4
       ]) (by decide +kernel))
       (br 89
        (chk 8 4 2 1 4 14 (p512 [
  0x935ca0c9c6bc84a0cbc939279d9170f07f88a826acb60e62d0c474fe49d6d42488a821d21229f4733e924feb649d4e372828514f2121e93a1288a42a9cedf735,
  0xc425562c4d254a34f4153d3f0b3abd454267749838d52947dabb07314d70d7ac93f33d07589128ec265615ec92c5413049fa3a60c1cd790c9c1ec97474fe2bd0,
  0x88a948490706f4ad4c915292b4c853a1ea59d9aafb212264ad57505a08cd0ad9f99b09525625b5aa2
        ]) (by decide +kernel))
        (br 80
         (chk 9 4 3 2 5 19 (p512 [
  0x56badd05f6474b13254d162529464cc995a59249d1d8795996d24ad8b11b50741838c90fa5799a831c47d8d4b02d37f99252c1c2a92bb6b5ccdaa6a0cd642ad,
  0x3e6a89520cd7a1abd161fe52a12a7498cd18257a64cf5192b4244e54a34d272148d2546bc150634d5f4851623546fb58c1c4696281858932529b4594d4ae8c96,
  0xacd0e725354128693ac4a1a4eab2a6a0cd446a6a12739ac44930458b25356995355a9642fb06bb34d557862a942e98a6aabc4ca5da6255210a53558a7fa9c9c9,
  0xa9a1ab0a41c9c354a595a760d6475f2470519a49cd3c08afb34c74111a50c7149d9a52c25622c4ff53cac9aec50cbabed523495588b12bcc56bb4c6489fc8d33,
  0x282ddc45cc96043593b548bd4c829aa9f26a4c84b67f054f94a26b33a9c2449ca7244cdbc8aec9cffb5d0406ede49cd68290e2355384a827f558bda946694ac0,
  0xdc8b2651acd0994693e8718a3893241c14529324eeee4cd2d08b99cfea6414812653f0910e66d055e304a09aac914e5052a40a654621f354146569a38a04992e,
  0x13f20a60ab28e8814f963094853940c4aaa684a0a1c452a55051ae7fd04bcc24529278292735b054e2940
         ]) (by decide +kernel))
         (br 149
          (chk 9 4 3 2 5 16 (p512 [
  0x1aa6bda062ee51962a6b5cc5a3cec5e59296a6a62b362247427f4d93bec9399251c9fa18c9b79335b67ed71273267ecd1a629b3b445f6194c96b8fb91abe42ad,
  0x1e7214efb41e427d0c9192bd12b5d6092212a7135d623066a2c63a244469624b95664b5d23a488b16db39162be5b0713329ece06b32581b7db516d727f1d18aa,
  0x7da0749088db5af39a6b141dca6a9ccd7d8d315f838fb5e67e919a5a3a34bccb5ae295072f51d09f5e962d70629c6b252a9e120e2a68d79fbed0319a56dae53c,
  0x24f2d8b94722282abe7e2aa9514929717b796d9f9099789fa55272d93922de5ae415552226a9322353e711092bd1d88a72a7838d74153b2bed1d544fd274ed69,
  0xe2f4f67f45888a341fe87774bd9a27c459a67f0d69c8d28d0aa09557db4bd29e220f69515ea34087f34e42a515e1fe4248b3512d70c12460aa3a6a606924e511,
  0x7538a1dbc34ede97e4c34eb7670c984a66b3cfd7a34c7f1a7932dea3d9c9395e97a9c88a6b33127c9c5d4a1f7474845792753d7d2f9d8308a52f4a788a345294,
  0x24e4148562a5244b5a2e9f16793a2f5f33c5191745abc46855a554a519aa89127c9ace15ec12c53f8492757c6991b6
          ]) (by decide +kernel))
          (br 131
           (chk 9 4 2 2 5 16 (p512 [
  0x112aa193e90a0aaf6b9432829fcb51714dbc8e20f7112c42dd065a97a3ad329a12a359f74d16d1a4bce29727e2bcd7a18998feff295a7211334767697c3d5a8b,
  0xac1292af6b82af89a1c454196cec234654855f4a9a634c4754a43d0557db4698af3049946a0a951aa2bd0922f1d46a9d8a2548318a0950392f2d4bcb629642c,
  0x42504a0a972712157b361e34d419795b2926ab350f4bd4196ab425484a9287ab64e8e95d414a0c9d1d43d8a3ed4314193d7456d255e2bb41978b124e49d2f64a,
  0x62a9cb4aa6a69676996734d92536aa42593a096b1ed5d50435d264e59cc28faa329c6487752b042f8c28fad349d464fcfc0ba7b2fabc49d923288927ca39fb36,
  0x51714144696264a5adb4c7da2299895a9a82aec1546c5109528ff424f649cbd51a1e2f44f0f69528d124e50925a69a734b11a4c9468bbeca0a8a84a4e17e0a7b,
  0xc296962950527c92930be4fa8c50c52b4ca37dabc3ed3e1a64f8e651bec498fe7b5787d8d68334d8289052a54414be7b5790f17a6995e87a55262233349ca0d7,
  0x7b41499a944164e46a7
           ]) (by decide +kernel))
           (br 144
            (chk 8 4 2 2 4 16 (p512 [
  0x38952270a3b127b7d0cb6927a190e765bd231af17127b7a2f71a28a532488a9a9aaa73f2c452a6a8b6688b34c45a1e93a76af33429cf6a54c866d0466d34faad,
  0x7fd2e2eab89ab4c9f878c12bc6993a554aa70af9393549caa0c956cab8796fb3bfcc8b5eda5353524e7fd9cad92ab7a870f52834d6d2a853dbd4aff4585c5419,
  0x14a4faf4ab30456d335049f698cd3fa542355e6b846d147d2647fcd512116af34c57a6a28a
            ]) (by decide +kernel))
            (br 86
             (chk 7 5 3 3 4 13 (p512 [
  0x3231fe3133b5ac87b4e22b89aaa088b33453d062e2e24697a4ac4467a2e5b28687a984a9a666c44d59fcb454c4184d0a4714a8ff45d1b53a36220bc48d6e8335,
  0x7e775d27643a1e8bd0423622aaab229c95a086995f413361e2ded3564acd0c7faab41ae895234c510f6451a62c44d39fa4f33033edf434a9175388b2bc66c5e8,
  0xb6d340feb12
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 18 (p512 [
  0x3334874c8bd29c518d66f132831025394a8d4f8c129453814d358225d22771024894ca9d052a45c5797a5290f490bd4f94ad729d1235c870355f2345b20d627d,
  0x4552c9d2a1355522c48a1288a94a34494d1c4458f6939273b8d349cca9514a48a261ea707f53882a94cd355164290e1aa60a348510471518a2af4a72bd2217aa,
  0x4c922837f9419387122c9f3584890a46bfcaf518ff49ca3214829de9a2a6a4ccc38cb51b14b350d79193533e374755c648e2324cb172825066a8ba9216248b24,
  0xaab41579050bd25622891055e95e55a4482a042f68282a1420c9518288c25452f5128d11a4152a448af9ca953e57d2708d14882bd0f6a558b5c26419aac9113e,
  0x4a4af489528c55dc17b3625484a250248a342358a46d27b5aab4155911146528fe4b6ee7b1174aada4cd055355d4d61245e720ba891dd6129a64b0491a4a34a7,
  0xf11a895589527e5794b499383fe469ca4e8da28af59c5ea5b0f0a5a4c9e760c12455529f2d12b5357e7ea0ccca096bafc9c93ceca4a7eadcd6129f0a311651a5,
  0x1138d7c66d3461693234e4bb8ce91cb4d512d3568eb7c9e7e3fd2724f09506ba14a93d253f56e6a19b2d4d432d2457ce49a8c7418ba8c8892259d0f578952642,
  0x2a4d4a5106294ee951093fd564ac151a1411c6663ba3481222a54383d94b0521d22af02fa9666669095155e156cd8b8a4a961e8b06329666918a56164e5dc889,
  0x3f8e6cd2824091138a4e22a544691217c891788aa50714a93526aa0bfd2746d1b0911a529020dca5398890ec713f90a870e6aa8714a8732960a99055c44c1505,
  0x2db115141c4ee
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
    (br 161
     (br 149
      (chk 9 3 2 2 4 23 (p512 [
  0x28a6c9df691a9d7321252566ee0ed5e64a762c22f44d26aafdbda709484c942daf2f14f4feb290a5e16309446d253c1fe133f55e46a58444b184b350b52e5acb,
  0xc951d5d458aad1d4ed71f72356858becb327627f6d4e5ae59a46a5354335af550c9a493349dae24f597da46ad5088d4fc5897a81116a519e998ad32b4c6bc8c5,
  0xcf2934d29e9c894da54fa6ac5a6254cd0b15793f0918aaa8a2b3d9a1c562fb91ae453529325ae1ae93a76a55395524e53b24ac8e693927b0becb32c234e66554,
  0x935a49114d65a35e476122e3fa7f8166b14469354a54db693f304655a452a86b230511a593511154af59a4a54d4ec4ee9a9ca9284a4e950caa6a7ed7588452f4,
  0xd594958490342e722dea7e44d348e52d7aaa845585794efb48d1a3052d1073055e8d4588126a8d2b30929b27508fb48c53dae83d66762d62aca5bcbed2327e52,
  0x8b36aaad0fb9495324f4b1f6549ae4986abecad40d56cd0d76693f93a764ecad35e0e41e068487dd6616b11626694b3365a55a46b3a48cd0b152ab49faba5391,
  0xd32c6d252c3aac51a09f84a92cd52e5a3352d52d16d7b08c158494a234b1f63edae8e883a9f294b55d1b483d247184932294fa294fb4592956676b10c948cfb5,
  0xbd2ae81a9619b2952d35b79612972948d099fb5c6b99a55acc32464c9d3b589222968494eb12444b562a5dbc48e1299cfdae212cd0ab3ec
      ]) (by decide +kernel))
      (br 131
       (chk 9 4 3 2 6 17 (p512 [
  0x3c3ed627b52835e96d34985ca94995562295468cd4bc7dae45288a2d8e29508a254e2a115a3ed9a4ab5c47a4296e2c7dced2e15e5c98aa7c749525a97cee1e8b,
  0x2d52a822e9828885d90b4c58a4238a855a142cf2649f2f4d33540ff557d9a6ad4189dbec9799ab9554968b966b145e8fb285623ee42ad141334a17f8b14847db,
  0xcd0d3a5a171d0837daaa35aa72750c842e52a62895335394842cd1d35e926292faecb5420ca5c8a23165aa526433c93529aaa11f68e972a769890c45413544c9,
  0x9d899b4d0b4eca9b265222ec520755a0cbcaa992335662bd4e23aa525424e7327df68790f0faae8d24f415c8aca4ec943c9993e2bd3fabd543294ab9568ad166,
  0x5f61accf3152a2127dab412e57bee922c4993eca9568fb5cb346493295419494e46696c324d696ced661332d8590b0b32d8d69527685b14d549a8457d6969992,
  0x78b142d32ad21e2b4f649a9c4c99a22eb152ace92504652440a44546952831265a541a688ad31a66084599a730f5c8a08f5294b4b68d343e9666a358a95052d2,
  0x2441d5566ad2664461e16288a5d5a6285669288ccc88c3c3fd6288ab50643d6652592cd132539115653384888c250394959a089399249e5abd2a499a2ea50d68,
  0x93beca6a17492da64692a530a3250f4ec648f60faff389ae92192831ec49cdb5311136aaf3faa93f8590f3
       ]) (by decide +kernel))
       (br 144
        (chk 7 4 2 2 5 14 (p512 [
  0x20caaaabc5d19ac92664c933266daa5568359739717a56dbe7f272daae8a6c9d5db088d5c8651dc8d29b41162b96686693224ecb52a475921e6bcd493ca55aa1,
  0xd30a33424759b0d54668cac2ae68d5c84799691a2eb3abcaa99291b5c32d23acb2264b355b3f1062aa5c9973f4e55f0f2924495b3b2ba5299ac28bd17aaf3057,
  0x224468ca609a6abae4236c2a
        ]) (by decide +kernel))
        (br 67
         (chk 9 4 2 2 5 15 (p512 [
  0x7abc48d6266c242c51a32aa68b5cab4aa895566122a45c94a58a55450b1565feb3a1eaba489f8b8ad29256ccd17578a52c4ab9f81717c56a8ecb0be39aacff27,
  0x147f54c1b4d733509b6888a97355549a71458b4a66b15049fc8d294a8968ca84a5271234ad99aa2aa43fd3e6695ec51234ee2294a835541865555292c233e9e4,
  0xacd352d55a244cd594f9294b5234cec248d334eeaa554aadb4a5a664cc1acb18aaaa772925aa5a6741135574e2a092258c24f613e7b45c84a5ac527eaed55565,
  0xc0a82c294b18565aa6aed84acd058b550ea588a5334fa19d333145866691a94ca53c82b913348d2d122a5628c5508a5a34a55c92d564953344191a7b5484cd23,
  0xa1ecd282424abb09940d733669aa770cd28265b9a542985d444a2ce54a194a53545094a8105d2048d4a88d2054b112c3455596d5143e89520d3c4b5567754b14,
  0x354af42499
         ]) (by decide +kernel))
         (chk 9 7 4 4 4 17 (p512 [
  0xc62a82a48b0a92576aaff26b4f99a7e2e555526522925754952aaaff42e5a4a46b5753f4ccb08a532529c1d24314f65e555cb9fc2b4fe60952524c54aa9e4f4b,
  0xca53d2aa55ca845295d56aaa34caf5c94d5045657a6494a3170b490b931541acc5d2a2c42e8f641a3cb0a9517668aae5d675bcaab56b3adeb114dcbadecd9fc9,
  0x499693506e9dd26464d4a69ab4929339192b08ff9ad06660ee66dcc504a60d6ab0fceec54a841e155d0698ee32d854ac2820ccd2d66d2562234208cab13143e8,
  0xac4578ca2c55a2bd12cd19a588cd2c612aca734f99a7619ea92b4334ad468cf54a5456a9a5253938ac646294aaab48d09556aaaa4ac652b9152a795a282a6b15,
  0xb8ff115055645d328b66b1458a522b2668cd566e695a485064687a7699ab6ba5357529a62a92baccc53c58dbcfe67c8e7f55169ac88d5349aa9aad1fe5055a84,
  0x63291245d2d5e9234b59b732ce4a5fe2132d25aa0cd55366ab48599753e662f6b7bfd474fe46506b22345864658541998992a642d33115065aab0ca14f99a468,
  0xcd224cb29c858d
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 92
      (br 149
       (br 145
        (chk 6 3 2 2 3 10 (p512 [
  0x6af1bd034a42c52f6998a9a8b125e9fc153f090e2698972448d198d358946a70a4c26bea7c5ca496584a2ea79892bc53a7ccd6293f2bc9f334cf548cf5ee6afb,
  0x1a
        ]) (by decide +kernel))
        (br 80
         (chk 6 3 2 2 4 11 (p512 [
  0xe49e67071524249f2c4d7468d733d9a2558afb34c554954a539a684a53945c1428f6f45d1647bec5e561a6c1d1a34c948cefb1396991ab11acfa414a4c1e3aa5,
  0x424a711a4aab2254cd9aa7c3154
         ]) (by decide +kernel))
         (chk 9 7 4 4 5 17 (p512 [
  0x99d8b4a7e6793efb14a35c9335890a952a41d62d31c44bd173588ba952a3ed628d4587141c58911292392191a19f0b235164d612fb6689520f0511684a7d9697,
  0x1c13d2645ac5a6cb17f84884ac4a59f8834f84a97b0927f0710b37a0ed32ee589ae20c7b4f99efbb38d319e2c5474e4899f9824fcc133d4a3053efb2925ea0f0,
  0xfb9a93541c5289fc16b2a3c8460c464e524fb1f711222608c14d511469064448d305f69f16d9c845d25616092747622a562d2c5888d45a1213f338388b24c49c,
  0x6fb8595569ce5628d27e565455edf66b9055e458a9b2929a5356dacce423d1d65e0e9fa8f21445a641c97a7f211a7391592db396ba9f610a7c15ae416b349af8,
  0x2fb669094d547252a511638982d314a84c1e5e14e7d23d3308f29c8627d57296d688bee421f4330fa8595a38b4c9994d4fd4969c1c1c55e2bc8547916fb1f611,
  0x9a7e3ecd34a90560c9c5e8a232926a983a0c6082f5164fc45f641cbd20e1ad7aa72a445899ad357839357da7c19c853787b7d893838c11ca12a58289f41c4455,
  0x44c895d82a3a7d1f66d1f68394ead528714848e8fb070af4a922fb589948d92a223559f8574d59ea9987588bd8b8a916282c9d3533d174f82c52a8ec14b4ab46,
  0x222f4a517b213e9493163a53d3308b298daa50da9392753d7a6786d9fbeeaa2ba81b489ca8c73294a70a25284983a4c678b697a2d62d319a4a88b9f8b2dae0e4,
  0x9da9d330663592a1f48b4753e182c552b5c56882aa67b5957a1f41ea0a60a5484a8d4a1223ec143d4f8bd0b393d5642fb1390e35db0a
         ]) (by decide +kernel))
        )
       )
       (br 131
        (chk 9 5 3 3 5 17 (p512 [
  0xf5274f0ce3d9a649a9e1e27ccf2166792f53a9433d2f06a38c14fa879427dac4a7897285f6cd2427d87f926b1304ad285a63ee160b63051143ec2a562a55168d,
  0xf69715e69a2e53a129314e2bc837da3d6233465a1649abb0534c669752be0a69d242560a66b15425051d252484ad3064e8ed24a09827dd84af95e20a834f8509,
  0xb3961c58cf3ec9727ca51c87b2d6fbab93c9f8cf7db36422956129244b04525f6304fa524c15868a5864f2119e3ed3e4b89f52a052a41433a5456df669a9c6b9,
  0x16122d673eedaa48519f60a879952e5346d4e44ee168290b8eaba93d2419de542a51522227b11e93222a925c32eae7da7c7d93e278faa52221ecbea782949133,
  0xb331f6a72421036152488a557a204fa6f82845b4c58492589827d12a6d116ad32834d4e12485314a93e97b050a724da67d9961e27e2f666539822c2bd1f51705,
  0x2abc1f55e608ff254ad7d83ee52af87c9d061615259a4ac144cd9a4aa4f0f5090515a24c6382c2d0f1c48294656aa52e9f2f258927092429f49312685a2c484f,
  0xa643e4e25e17495ea4c829a628c91ad89312aa32a41e92a82a5e6fb0b1408f2a666bd2b5469087519a8117a3aa444891e53996499467d02a8d4fa95828cd2b48,
  0xad28a9daf6920fb668d35857a811beb70b0fb4259aae9215055d5e8b19f8cd1feb12d27faf6921ec5359a8895ab127e50692bda7c9c67897d0493a170516b52d,
  0xb0a5ea32bca494d99a5e9087b4857a67ab44855a4092126690d857a24257d256143c40cbd9e951214ce82b086f2843da544bda68f67aa419f336698f4457a162,
  0x214516669c921
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 15 (p512 [
  0xecb14fc9e9ead024d055227ea923c566676111a57d264210645abc974a94e25c5693342e2240a1d210d6bd17a20d1a954f8429bc918a5691446524254a354a89,
  0x277fa1e32e7f21a090f889855652128ea942c90c9e5219eb1282a69454fe42486b266c9c5e99ea99194d34c6796233d53292672312aa0cd49f9352951e57899d,
  0x8292a2a49541af4418da3e90e21ca5548951b66a2946d9394d3e26a4e622a53346798aaf46d3c4a87d52c7faa617b592954db0cfd45908b12f559162aead7271,
  0xd86926508b6999e504b1445356698a54c692c458d3423da63053949cca549f54a0a94d60b49445550e3452462a511419a7410b169af6919055066a535e8a50d2,
  0x93348d7a668cd485523146d3364f5515d41565468da25c8d5ed47588a96788d145aea9425d9a46ac6c230e10e42b133cc14d45899b4120a3051a2c48d66905ae,
  0x28539304c55046d0eacd0fa66ac4a0a0a9aa42bd14a36
        ]) (by decide +kernel))
       )
      )
      (br 80
       (br 98
        (chk 9 4 3 2 5 18 (p512 [
  0xd83a646692282aa62b73fb0953355674147f8bf61948ab2653b35e72174ad15a8d266121ab792bca91536114a6a9327721617c2755994529022355654a269287,
  0x1a19df6d741d1622c1dc710a68b20d56fb41d9a4a50b45c6a8a7498af45c1e5e45c6f07710d5652bec49c1d2a8112a3991a4ac516695a28d7907a51cb48d2b4c,
  0x539aa5d1299988ece50953a94b5865ac33933509529aa8d29a8599a18329426aa95458afa4ea72a436a3a29d1b0528c24ea752a552707083294417d926838295,
  0x8cd4b4a5acc244ecd59f9af390a54251aa386adb50b5367e8bca656fb1aa448631ac548da892547112a854f87121473538334de9f3f88494e5e4fe44a95a6518,
  0x88d335122c2a515c0aa8322c911060a9f1561857f82a52a593e2ad2a8d12a27f274ee0b41122d5044a34d555a8e9e19a4f8a305354669053347f558e669a9460,
  0xb28c242949f29d59a793385a0739097a352aa59464244f9c50b8288d91ca452846872948a26aaac2f2ab339822ae166aa94ee4f90526a85a94d508b21556a332,
  0x4fd64cd28ccc89f4755d558a69474f53c14a4a3a334a
        ]) (by decide +kernel))
        (br 86
         (chk 8 4 2 2 4 14 (p512 [
  0x595d4855334e4e1f553290d349d4a57c3c6987d2bd0665a1f41aac1ca686d27ecba0851aa46d9496b43c8d0d52650eb3ca66a29a486536d54d0924e84a0e56fb,
  0xb54657c4ce4e6b9fe6f2643b8e66b95e52b4c9fc3e425ed0b265091923a94a4cb4cc894951a5f2d25a3688b2770b21327999594ca9eb111da4a9e97869ccc998,
  0xccd28c2348f589929ac245561285ca434e672113e6453343e4e25d2757c4ba4e4fa1e711a6c925a84acc6b86aa9c2d62604cd15e669bc679622c4fad316264c,
  0x4
         ]) (by decide +kernel))
         (chk 9 5 3 2 6 21 (p512 [
  0x549f5798252c9c99aa44a53b5055e498a53061e2965a2d6528a596a65412c6162b26b2563aac4af698cd54b2c3eab2212813259a57487a0a3f90b2752ace0f55,
  0x39072821fd0941d628ecfd2907f7d95ed50af4b4ba6a88558996b2a0e6ba964eb324e53e06858cd4b5039990b49c5864e85b3612294b142caf14f4ab4c828cd2,
  0x53d0f3ecc91c55e54a0c2969dbfd96d554ca593c1c8e9178595210ed529f354849fc244ae9aaea523355243e6b3b7d83255fa7b34d72bc2be3a4a97b52e770b8,
  0x4b5625388eac4958af998a6ac7423eea6474325632d9ca95a62550522e4850565c746669a8ecee1611acd2bd0b34c3353e27e16499a6cb2528eb5d523fccb04a,
  0x2b2d4a51b0a27e5d32d9a4fc4d294d35783fb555211a9532cd5615824b4a527c96b542bed542c9552b038359c52c85576d1563fade2351e8393bec6b884bed1d,
  0x350b52c5c46a1666c3c669aa334d547a5219ad5b087fcb682a90ff4684d668511accb5948542d535287fa34a5949aaab9a9811f4b10a3a38fe6586f32d1ecd04,
  0xd8a3a2f4f15e558d78bcac9dc8441c8c896688d0fe4a95669cb58d0a3324872adaa22455ade9faf74f46b3446b5c9096735cafaf9a685ced524cc27d4a94bfc3,
  0x8d216ab24625a46db54d196af69bfc7f92b85a5a2ac512c51b095284b562d36a895a9495c2c415332ea82cad4a6aa346a8b6cfe574d12b53d4a1a72bafa175d9,
  0xafac4aca430b266cd0af3373546a17054fc85a6a2b2ab2c59b091ae48d2b53cd72127fac4157612c5339fc2d1a21c3fac295ac4a3c2c414874591231996
         ]) (by decide +kernel))
        )
       )
       (br 149
        (br 98
         (chk 9 4 2 2 5 17 (p512 [
  0x14304d6a37da7c8888d34d2a97af5ae1af790925393f5e9322ab3f4fbec29daed30acb04acaba2f53c53d55f7091119fae283ce65a52434d57a794f9fb5e473b,
  0xbc82aaa414239a646a554a222b39068d2223fd555f3f293270ca4cb35f628c11a956095a65a2c51a5e829f47d92fa6a9c9794615746a2c7d182579be0a14e60c,
  0x7309532cdeaf1465399614ad74252a66a360e8b21257a0a2172909ad84c1bcaab391028494f4244fb06ce304609026f23d16d3213236bcbc88ad6609114e51a2,
  0x17a489114d51a294d35199a524cd8ba7c82871969053353e254deab09544547468ca2f4ab1960a1fc8f445a6332bca94bd222ab96cfdae23c6597a4fb5c4793e,
  0xc45ea67f7d84fa34832122bc399fdf6ab9683ea3517177a4bee46cd0af6687725aa299a2f70a51502af9f846abcad105469773ec7b1944ab4cfe478d3414dea5,
  0xf2d37f24e56ca76b95b83b4cadc8d46126559233ec3ec15074f9054787b20a8f9fb5c1f74d2f5ae414d383abca69a67dc9d2b670fa838aa88bce4732951a44ab,
  0xf24e52860a229f23dae4a53983a8c1f60aa594f9186ba2e93a7c529fdf64e60e950a729e9f4fc53a3c53aac916b8d78e94d5e53f41d5e1f7355364e2348329ca,
  0x49c4694a3eb5c2f53f07222a9212b31ae8
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0x44ee35d591f62f94e6bc9d924bc5325297a2367698fb91a8eaf1339395f6ba962949fb5da691d2491ab25664e15d4cda67dd55af61326458a4c1e9691b2e42ad,
  0x84a78b184a5e4261688b4c2ac9f66a962448d42d632d18288845ac52f69c1d96192a392f69952d733435c837dcfc69a7e3ecb341d3f5294d66c9c9f9595ad294,
  0x15e3b3891da6961549118590797d565245c8b116aab051122e93b225bc7d19aa949eaafb22e549f723212127296b309aa8a4b2485aadae33257d251183cb5665,
  0xe22cd52cb1212425464453f55562978a7425f6a59351628892a2236d45d654b222a4b365a59c84a22d317aa94d646d7b082da9a9c51aa4a16d741c6ba0e20f6f,
  0xb070fb2c8c94ac252f085b5e664caba6692d292a2d651d84ac44fd532361ed36b2a58a94744fe0e6b9535923b4b519270a738b5c0cb2d4aa956311aa9274444f,
  0x436d7d956a593acc4150355d275299a414ab4269e9f8b120a4fdae59a94cd83b2c1f69e998b116271848c919296ac6161a63eb5c52da69694b4b6f2c12460e23,
  0x4f216688b42561121113711b5f683916d328ea7a13271f6a99fb5c5352d2a54f9fa2e4d59a20a85a2e37b2458a5ca7aadae276a525c579aea98395305d264c0a,
  0x2964e549d69e2bca7a1290ab2bd30e486da82962a5af96f2bca6c9d070fb20a7d5297b4f9d8579562bcab326bf0b1569aa9e7b1828d458bd11a64a0454956912,
  0x13b51d170c94854b274242c284d1d622f25f20aa39f490992829a75d0b14d5053acb54a2b293c5d0514e34cfec1d1d355e9052a5270da4697a294bd9a8fb
         ]) (by decide +kernel))
        )
        (br 131
         (br 68
          (chk 8 5 2 2 5 14 (p512 [
  0xbc8b5694ebd15a659669924e69902586164fa96920a53954c4c94ad36296d1f664d5c66a8a33545abd246d2c2b699ac509b0915a40a1288992a51f63da9d1a95,
  0xf91687b345c5925299a90a1f490815359a264c12727128c5f6990932d410e2a323acd46b1469a1e446f6505114bca6ad699c86b29695233253ab469a166492e1,
  0xa914a56527515f664c84265fe64d044c94a5196f5059296d5c6d42499a5e132fb9
          ]) (by decide +kernel))
          (br 157
           (chk 8 4 2 2 4 13 (p512 [
  0xc529a9a6499a9e56d22939534c9aa65212a09394267e41529a999a29caf334a3ad93957e9e8d7d849a7c3791aa53342cd3f24d5d8299b4f1262460a66d6e1ec5,
  0x8327234588a763582c9a4ab4a09339faba6093324d5da78c1246b65e433a7f112443892ac14694f0da54c144aa043e92953d1622d0256d22a525a93af4ada9e1,
  0xfb29a3e926a51f684922cd14a8299229566295970b1419fa135f1334a562a0aa43fd3f96a3a564b1306521929699b27848aec9d2906dac952c9a08b15061e1
           ]) (by decide +kernel))
           (br 98
            (chk 8 3 2 2 7 15 (p512 [
  0x6fb5b2225691152db44c9f62ea9d4620a59282a9c9e1e12f5794f45424b6888a8c737da7c1f4d3b0a129925214e59586221ed02a52a70f4a89523c9f43d9a8d,
  0x13550a5424afbe8fb66d6e7f2d13e329394bc69abc913363a53459d055393c3ca0982264a556ee2408a52f4d613e49abc4985f57a94a71968ea2e0a424498fb5,
  0x45abc84a6422e0a97a7eab412b6254cda79412b34d2c2a0d3da65854d50509ae8d72736d4244156d2177bbec9c265f6cd0955b4b0c14de3554169d3c4aa7266a,
  0x5351199b4c267115292f8ea0a652be5395b081a7a2ea5265a6535f645ca6bed0599ce42f8c9c9d2f22e0a12aaf304a929da6264ca4cd2714f2f24f05bc8ad0be,
  0x14d0c1446aa9521245d3f94a8c998a787d3fccdb0cfe528ec14538516aa82a9456a66523051784856b0481
            ]) (by decide +kernel))
            (chk 9 5 3 3 6 18 (p512 [
  0xbcffab8a9c9e1259ca09b4a6aa50b53e673f15b69996ae94e879451b65227f593fe8296cbca0aae42e5a2426b8a53ebfc8f53c2955f0b9992d978d387a2eaaad,
  0x5e0be51a9e6794ed342d62484c905f4b90653b4d821a6ff42545566822b2b15765b3312999a830f2ce5295ea0941264a517d5d93a5a5359aa7941282b1334da2,
  0x2c59269a3c4b916b39692724e90982a515246a444a99aaf8794f264b8bed570c1a4cb4609a66490b325af1dece42d6f514c93eeb3411fe5283dbfd290ea47d35,
  0xbfd09a094a32c59d7942e8359296a59389953ccb5cd334867e3fcd79495706b28dae66ccca5a829fc9c85ca59242d7156ccd12a5889128ccd2c52e64b5c63e4e,
  0x72d41469a0aff5145795285a3509528976689f25ccd6164ecb24e878ff2a50914b2743df6a7282578d7858c912d1754d7daba57a1287a949793acc5ad1ab48c8,
  0x4cd174b42dabda68594d42c933264ebd2a49986f1ed924fc6994585ccd1a11ac12a4b19683dbec6128c858f64d0f669a064ea50b12bda70526611
            ]) (by decide +kernel))
           )
          )
         )
         (br 68
          (chk 8 5 2 2 5 14 (p512 [
  0xd6292d182918a988a4e564cd84cfd5a952e2066abed757a0a9a49d0b296b9ab77124eba90654a1d5f55e7e0fe5154f2791983674991fecd998cd174bd6169321,
  0xac9f30aa75e94f1524fa169152843a645d334810de698889223d4f9324454920556bd1552ae2240a94445395268a8494a29696668a48ab7fd04a2a1311295468,
  0x4b68288cd54666a34878ff2a50e193412222c9523fe9687152a39f84c8ab3255551a0c28e7e9ac25110995568227687b14a9888558d76148a1e9ead2824c88b2,
  0x2449914a2659a264a55244cb365a354993ea8c889321ec99669413369a27cda264813ea1cbd1552b6590af2969b492eb1715b
          ]) (by decide +kernel))
          (br 62
           (chk 8 4 2 2 7 13 (p512 [
  0xb27c84b344f9328724e21d6b33ec20c4bd848b128e52831465899e5accf2361271a7ab45899643d4e19a99c2866d14c294b3f24f290cb29e4f231feacccd5b21,
  0xde29d1a775e86509552582488e2a321c4fe1252acd320e243d8541152828bd5148729443aa69e534fb142c69a17b912c2cb164a7a08589d4a51b4a921f539488,
  0x20ab1504a928266c9c52a0a5994c8d15e51952668b15292361467335963fd4e77091234875188d0ee9510e4a961249aa60a054a2945787120d3c408af29c
           ]) (by decide +kernel))
           (br 167
            (chk 9 3 2 2 6 17 (p512 [
  0x12c260a2243ea72909392b9791aa74156d548d8af4e5234d67e14162b362e314954d462abe9acee1e0d562d1c8f0adb0adaa4dbc62a14505233167ea3d564eb3,
  0x9c519272350f32e83350a9ac8b146ad21528d5a6962c54da0ca6c2ad2767f99649d1b24e9da467f2476f4ce7e2fe46ca6ba2c4939a74d575450a952d5d96abf1,
  0x39a1f352a456e6a5ea0e824a52d4d48d1464a55b5293291306da46d0f33484b4c45d0f88aa4a98bd1599fa8a47aa55f88ccc3fccb4fab6afc8c2de41d067eaec,
  0x55b0e24151d857a19a828a3144853898f21c7f35aac8b90e38abc55a941ac348e2cd25556379aa1ec672ad2343cd5458ab56c955e9327746b146094d2f535888,
  0xa66a8c408952a6222a68260aac5192a4f91127d520ffbc8ff6f27d5699968a688b20eff111ae93d0448a825052a116912d687a7f413bd2496a6a938a49bc8b26,
  0x613549c37bcaae821b4953349112252944b399b410a5255566a9de9a4a448952244814392a6dae8691ec3052a2bca9379069f0c152a2c57b34529aa1c4954ec7,
  0x13357ca0cd4a927e5299b272462bcab5e8bd668b1529dc235395354a48a6a3368255d8593982cb1239fa76272a2ccc87cd6a
            ]) (by decide +kernel))
            (chk 9 6 3 3 6 16 (p512 [
  0x4982a6929294bd62571aea5a30b215067f2728a20d0e5199aa90cba08bd2dea3b2e4614711968acd06669c941252a094ea352eba4b44ce127fcfd0fa9b16c355,
  0x45b2c8495283438ac9524ca54a30156b254de52a519dcc51964198a87578b2a6493e44b166d055a4a458a43332430f2126b821d5f3f51d970b2a69fd7cacaca9,
  0x9997193d143fe229388d29582133a5c9e42a98ac9ff113052187ca46ba7e90985144909d54d7f8ac952953fd0920846a9aff2c9535349fb1aa6b5ef2564a9212,
  0xcfc8d98a14eff2a7599d9ae3fc49c992952a66cfd5d84cb47f9ae938b9ab6ff1ff532a48648d0b49d5635c6bd642c8ff14d354b99c8415b859a6b6c85094ee7e,
  0x453a34aca0a9caac46a644cd0427e8b43e5a66896c44b3a9666a051a2354d33499a08a094688c8d7a254852a43351a8112d9fabe990956b95ebdc29dd8a24e99,
  0x688d4b6c2264aba09950e0e28d06146916810ee32922a516f55a659ac517a669024854e4fc54c8ccb42c66c3c3fa165394b271215059a506ba3365a65b991130,
  0xcd3b7f8ab13e54abc35ec2a527254a467e134a9282852947fa5a99282b6a6a22e5a65518c12b284d049118248e152a16d4d15e9f88db08b32f9474594b879dc4,
  0x26a53cb4b35744b5fe9fabb05192a0b34b38a32ae468593f2a4859390b48d276589a952ff51527538af2aca92c466b2c90a9f0a772be244a3a83674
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

set_option maxHeartbeats 0 in
private theorem m0_sub_6 : ClosedState 218 (0x400002001008000008000000000000000000, 0x2000000000000000000060155ffe002280000000000000000000000) :=
  (br 136
   (chk 9 5 2 2 6 19 (p512 [
  0x464e9197283a1ecd262bd4e8ab13a43947552d248c66b4469b2c6ba07073290341ccb4fcd15468aad13f69a1e65ae44390f50e7a575511a2932a56251c654b25,
  0xb32647568869a1f5983ac45e93222883af50a42503a2cf45e93e4cca76b9a2a326e2c4cf8c9562ce1e875682a67ead345071a30f0d13f952ab668cf27c65a1c3,
  0x9eb5c489ae9ed15355e8a71fe1a30f99cf44ad2d4cdae85916b10ff6ba1d4a1a27f995072149b92b68a0ea514ebd51c644fd370d7b7a17075c8852443f91e9f8,
  0x41c9bc8d0f5c9070ab288ad529729ab349fa1d973113d5e97248d2d2f6624249922ca71168494e4cab60e68a244395542cb499691aac37b3cca4f44fc1c51428,
  0xa8d19f35689071354788b9fa94b133c6b9095290a81953235ccac9b8b1538a9478b2cdd356697d20eff43c96a0e87cdc9ba0e2965a87a9c3feca9aa0d5a25733,
  0x120893a953f40d3b35cff83848d0ad73fc5a4e99634c1948569a46d79e89fd545391ea50aba1a5a668ab4b54a7f1a652a5a4e99aa91651d6aa2caad32c8f5299,
  0x8a2c5094eeaa83569721a2b9528aad2d3b53d0ca58b9858b5996d116256d56cb371325e9721a6a7286bc996ad52cf4698d3296da21e8b15591a9d5a852163d99,
  0x58a9ccb165538734253b4196665ab42
   ]) (by decide +kernel))
   (br 130
    (chk 9 6 3 3 5 15 (p512 [
  0x340cb935e4a32c1b48558b34a53f8599825cc9c51cb45c982599aa65cac35c5ccfe0e77858cb1964990a3ea946d8c8b91fc47b5ccb4e9190b36a93b0734552a1,
  0x8208f29c9541328fa9d6b86ba7ca4a5624ea5549ab2f1096bcdc13a9baa54a8f658ab3556629d252a6b3d453d0d1496a6a0cec9294ecb83c640d73b16eaa9e8b,
  0x5c9f55223c85274992acd559c941ed4e1cd1e4ac53a56213051a102b79447d2564ecab4acc193a943064e848bd3ea341832742484a357218ca52354e41a4ca09,
  0x50734c7b9389f1f5968d2b2b5a066593784a670b1a23445d9f93aa95ccac8192b4e50727e8190f83d04cb5caa20da55c9c264fe6991e5ca95a232c0f54a36b44,
  0x93743d1634ca949cb353ae46b9224783048f265a646a9d4a3e88d66896a94ff3353f5493f49c93c1c4cef6d125e47a66cb182818c16888f838d123d076986f34,
  0x127106a928cb3149a687760952a51f44c87b23ca75888b24d828d182a6a52a484fa72bd2c49da0
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 17 (p512 [
  0x11d47d196d52f52243c4cdae508a72783db5d3e67b4c558a1344a56986b942ad919fc6b84e92636b454a1ae65569ab190ad2e48f9bc2c9190f48d9a6aacd6325,
  0x7956354bd8c89e90e51a949781d4b230d0d4a67ab4b308728d4a66aada22946984f4d16995334657594a54a6786d21ccd4cab4b329c9d508508d121e86ad2648,
  0xb332daa32cd10b93d9a6459a2659bcbd042344cb349033d27695ac50b5285891a679949ea94d54394526a7fcb47d0ee05f359275b83a9456af4d551c643f9078,
  0xcd65c90f4aca18fb233d8c12e52634c6345a9c97b2d4a184b103a30962412245295b96a465bcb1d46424dd23496ac1c9799e0d73fd629a99e9797aad328b14ec,
  0x87512d91ab23fd2d0f69dc8e8aad2463aaf493058b4c8d12246d155a99328479434d2569d916c10d31cc9f1228d13e3997cd625a919ecfead1a6b90535ca4c1c,
  0x3a355a555374b523034eee7356a3ccb52b44a687f0d348eb2a1ac4ac8de991628d0cd9093a4f92b22d32ff25a1752d1172358834eb6b7a5b4922533455687d5e,
  0x9a9b55d2a29aa174524650851d553e7d123aaa6b430b13a9425656b50e932d28ab688a2c5353aaf455a6a2c4eacd0ab2c49acb44f9624be46d326a7fa465
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_7 : ClosedState 218 (0x410002001008000000000000000000000000, 0x2000000000000000000040155ffe002280008000000000000000000) :=
  (br 146
   (chk 9 5 3 3 5 18 (p512 [
  0xf98b310a1c654a915383794e7f42d0f0fe49e161e67ad107bd3d0f5292319216d70f7878fe9f87ba7eaaa94b1274cdb28cd264d7a8aa5662dea7cd4a0cfe26ab,
  0x9657cf753daf3117aa08f732c91698fe151cbb2cd793cfc32e6e57d4f1a73340e9a4de4635cc5266d19fcad5a48ca78f6d701af6937ccd3748dee3ca942155a3,
  0x10ecb4aca32574d48ceea58c851abc4fd963da1c21d3d314a965a94bd44985564938bed72aa6b98a6889ba4e6f1fd0f528cb44d3435e9e7ba6f2313750d4f505,
  0xab48c88ca4499314b97b86d2156235cf210ab193a9da6a52824c5529aa569e9234cd370f691cad3d6b941283315352313a28d32c50d73ba95a21ee4dcf791b14,
  0x6d31721bc8b6b98a18b274f53351a0e3289af49ba4e2a49d1194ad3d2f58a28da28f2ca9598a5452333e32b916223307214d7458b9244854795e42523519199e,
  0x3c3d32ad1624c8a9839416888f2cd073cb3448cf69b93349e7e98847a7ead103a0ae48190940ec69149c93abe0e282b93161e2e4a1aba95a6a35d2b378f74cd1,
  0x90d18c87542d2b69a265746b88b3f99ed30f2698d18cc3d6216f4dd3f7ba7a58b5caf32c439ee699623cc3c3c9122156254c653e2bc8327c6b922578ac9ea96c,
  0xa70ba689522471940a0c28c876990f539669
   ]) (by decide +kernel))
   (br 85
    (chk 9 4 2 2 5 15 (p512 [
  0xfa2c9fa36215168d5693115cd73fc919ee6b9667fb141fd4a10268b15fe2ba247b9fe315313f837cfe1646ab53253ca595d27521609a298bfca1b5c3fcdd4f13,
  0x84ff26f1b688378fea79fea51ae3058a8308714a5d305a246cf7a79aeb30af2958a25a51a95a253cc559a251628c4b50e8db449118a7baba3de9e7f8a521c913,
  0x6b8d7538a565d4c52996a5a166bcd435d4658cac87a466e3448b2b487868d3e9640d0f9ea949159c6422444cb58a6b96f18aa284eb4ecd52cfcd70aba56a59fc,
  0xd7999a245a56c50874693a4886924656ad418a50cb7b9620f2a5b18bc93927529ae32e462c6574d1ee43c65bdd27528f29d10f7b962915389f43c266f749d4f,
  0xb528a566c9cd724ea70a535d3d9fa46a78ad52d3d274c528cde3149d3353f3718a66a6aff68cac49dae1ee9eccc7ba7a3dc87379a2a5065588de4ce7a7bab596,
  0xe9fa46cb21691d0c3169a59a9c32dee68a7e217534fd3ea793f9acdc3fd5a9e88596690a648124c8965862a469f1bc5bd3e37cf66e48d3d4c446a24c5538a50c,
  0x13318a5e97f96a0d2329
    ]) (by decide +kernel))
    (br 137
     (chk 6 5 2 2 5 14 (p512 [
  0xb29d72988af143539335d504a1cf53156943688a5cfccd3dd8a1533fa794b26b4f14b4dd96a724644982bd0a54595ab12ba6894e4c4c15e8a52b5632d8ca351b,
  0xb132a6a5eab4854e4c519627a8
     ]) (by decide +kernel))
     (br 152
      (chk 9 4 3 2 5 17 (p512 [
  0xba8c0aa6111677689725755a5eac63234d072b42b6329f083a5aad20eb9529324b58af72f41dcad1b54a4b5ae689e42b50a1fe2f0ff3752ac462a325ea8d4e8d,
  0xecb4de464f4aea2c7ba6466b461e4dc488ad30b2cc510ed11355698a0ce6f3fc83c3d728b087689162e5916295d4b4a956a7c4cc799eaf42a55a629a253d359,
  0x528859fb4dae7919322c52a0e6b9973f69cac1069ba8c87146f7629331ae8b116d15c8ae953332c49fa8681c1d2b2873d56844b5c41da245a8695ae4839a6a19,
  0x8b929c915298b074e8a9294ad29c56cdc850a0b15ee58c1d3222c6baeab120ea35eb4c9a8556969d9552f507192d6a596b52d7268b4c5cc2e0e2ba2f50a4ec8b,
  0x8d74b45191eb288f24cdad10d24293743e33331625689322cda42a9d4a1b426b3750ccb8ca0ea52c55226634b14b12e42ba655298b0748845b2c9ba3c4fa9c58,
  0x2a6aa9a88762891a1e99a733d5ec643dcb156
      ]) (by decide +kernel))
      (br 155
       (chk 7 3 2 2 4 15 (p512 [
  0x687852d164788f5190f4e47f698d73c9334ee7aa507934e1665a7a4ce969fa994114aa7a970f9a90b52c6bcd57a28299aea4d54da5a8c234d79690aa0ac65719,
  0x988f197639fb4ca199659c8c8498a23c41e7aa59a2c51164cc51dbc60a5aa6a464eb453e0a368a0ea547893a9642a94919fab428cbd47962b9172cf69caca5a1,
  0xa552d4322c93a87534fc49aa666b1457d96a59556888b23d0fa
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 18 (p512 [
  0x766614a5cc1d4d246cb5053353887a6643d3353ced4b286cba9860c3d233fda235e6a8d8c8b7c854b4fc4790a28d8a242a53149d2155a345214ce7ed33fe573d,
  0xaf2e50391a9c6294a5387b32e46894689ca674348ca088f2cc99b4d8a50cff68d2c52aaa6894f1ae62af487ab50669cec81a0e4ceee29a499acb141b2c568872,
  0x3dd8a246c55ea0c1949f2c55a5e9122f45e98b91418bd3154e8d51c6429c5294356c853f3153969857b2c849a6918c5a0ae4c29a6b788332e46ad00ae9f03878,
  0xd0748d4e315161ad7a4f8b93c9a22867fb2d0f4b10f68a6621c4790ed12e59629cb94988f5692b5e843da25ca948545ac51a0d74ef176d29d2b0cf174b18392b,
  0x24cc7fa959620d6687a583288b29ccf5cb4c6baf420e9e49e0e6b822e96d310a5ea0e860aa32a56d320e5aad58854437a1ebb90f3d98248d3d9653a94bd48c32,
  0xc5a2ad14aa0ae4546aa346ca14356d54a0aaab9ac8d12a355a5c9cb2868ae4cbaacfc8390653b15a72b21665a46314d332c5393e4294a23d722b566155a27917,
  0x46462941ef0a1ed4bb2a16d1316864848f28c20e4e65a7e32e463050387ab451996c50ca62893a76ad3154a7fa9eaa8d0346df074feaa3358a50c50e42a58a52,
  0x2bca50cd41b44b92a4c5242574d14b68a1965e98b27a0841ab4c59f84fe9654d16b117321a1b4c595a254eda1ae62b
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_8 : ClosedState 218 (0x400002001008000000000000000000000000, 0x2000000000000000000050155ffe002280008000000000000000000) :=
  (br 130
   (br 137
    (chk 9 4 2 2 6 17 (p512 [
  0x2d4e50a7e6095629c5141cc12f61e8da658a236a0932d154949504d10a13051b52b15728d252bc89fd0656264c115266cfc59b3da23449ba7254d256d50c2d19,
  0x5ad155849c1d2307d5994e519a2cf1a2b698aab50aa49e92d65891a64c10c15593ccd688a7ce48790250a7230b049ca9c43c836085f294934593953aac47af43,
  0x4f2458a244fa28c9c907a0d3d2b968b328c918d8499969692251a943ea1e28d0f5299a99688990812649134566c518a5e9f483ae5062cc2bb2e0a335d3e365d6,
  0x16d60853b12a5293234ccb42054a43acd5631a6693a59a04912932d25a294c1a7a7aa127a32923305325ea0cb8aa25998243d3f5267aab9cb14a088f24c43927,
  0xe10a84a88cd50c6c68cb54a25aa143c34468a924fa5acc399964eccb968b38da9d321bc30a828b20ca09414ccb51b5e8a124ca529c5799a22d4b972a260b031b,
  0x107182d127e68c6c498933053f2ce8213a50a9c8b968812ce364942ea4a791944990
    ]) (by decide +kernel))
    (br 155
     (br 140
      (chk 8 3 2 2 4 18 (p512 [
  0x633c37a94d5a295d594c549d4b52672b318a6850e35cd110e6b97c50acec1918c535d6648895b06a99bd77524adaa6314b332e12bfa972f10260927689fd4aab,
  0xe5ae3b95d0a7489021ad1a9f3558a204d12461d9266ab150611a4ea4cd527a2bb09a695d9ca94a6a7295c8d42c118a54c50b2d2b9394f25ed0bde961972752ec,
  0x7ba4ea541e9629a91a4ea2c254b9d857527529aa431dc50a82c565a9c3558a35d62a0891b1522bd0b1a7a4aa086f33d2399a4e31452b2c83a0d3aa905290a4ea,
  0xd511649da26ba340f5413790634479284aed254a1264391ea500d689229f2baa114d68a93a113e459972346840a950a19e454eae4838a6a92a5145b79ef23958,
  0x4e5966ba4e3b90aa10f25090a83a74
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 15 (p512 [
  0xb996b333d070a5688aeb44a1878d199b1432d4214b3368962a99498124eb399f633dcbac6c1a36d57d27b59af3fa094b42d5d2a6a0b2c9e9275397aa0b5e7325,
  0x5596b9eaaac1252a55394d59566d1628d132cadc24a90d152612c591cac24eb32ad4a2cd8a2a6ab29eb2334bd42cc548dae4bd9933295a4e62a9523658cb35c6,
  0x13359aa94d292949bcab5287d48aa5a22844252624d658589fc1cc1b5a349394e0baa6a933f46da2a95c8c14fd29142205555649929582d711e1228329582838,
  0x42d42912be97a7a49d3b4f56642c90c9c85d2493cf5ae48437dac4cb342e8c12ad3390a945ae9a4c8cb5598249d0959c2c49c50b054a2c4a6a7f9920f7fb5d7c,
  0x68f5c8cd50aa417450a64a9a7f7f5299a15b42eba26542c0de6722f682c5129aea92316a3524b3858a30b2a71847d3593f524b31a32d2730f45854e9ea0cf549,
  0xb4b19a29493a76a0accc150949345730b14a6092142d272178b1068f5c897ae45cb0460973270c1529730b50a344c91e1494d4696f56d0b6688d20c67acc3790,
  0x52a7aa12e4556533b2b
      ]) (by decide +kernel))
     )
     (br 158
      (chk 9 4 2 2 5 17 (p512 [
  0xd5154a58d899994d27f6b48c60a9a59b146093fa6a965624407ab32a8a134c698feab36902a5929792cc7d2f28d05e59a4ea5122438c514e36d452952c9532d1,
  0x3240c9349d3a304a524d07469b5961824ec9c1025d2758a5c4a593b5c2758a3564e99b2e56a11824890940ca6a9c93b2d1a326d314e2e954313091269a35d826,
  0xe524a88ab939516293aa0b5cb99291919f0724e3dcaf8c91949e0ea53556620e7342452874294e693a04a99143fa4e4ccd58ca4a8510291a0e92a7419c8f24e,
  0x212938c8a52744e829692d349c813e972b124eacd064a50452682c5304a488d5298a52d234fae656cb1825294f14e45a94c16b89da929fa2c5b14f62a830f49e,
  0x2c5297535260e156c51ef531ab4907da896248a12a58c8ab1ef0735c314b1246323ea94fe17262a132795accb8972296929386aa049990a6d26697d4c7ba1349,
  0x62060e24a3da7e8395e8120e52ac5ae2c47b33c4890fa096293c1cacc95728f1259394b49d3f5c8c125230612b9123c0c94494b952e0e2e583416bcac3194b17,
  0xfc1c2ad2352d27035c0d4f3b50632083628caa72bc8caac818a521455274fab12b34192b5c22a9a48c8b4ed09505ae29cc150459d163ea830f49e0e5664ab90f,
  0x4cd3b49c979ff535249ca9687a4a2f56b494af9
      ]) (by decide +kernel))
      (br 140
       (br 89
        (chk 6 2 1 1 4 10 (p512 [
  0x3ae8af6585f4bdae9d0a0abd3ac518a6b922ab24e84853a565cc9d09409252e485172813142ea44f22926d13a54a04915592349d0909ccbdee4ee4f4b2bd42a5,
  0x12741c4089
        ]) (by decide +kernel))
        (br 71
         (chk 7 3 2 2 5 12 (p512 [
  0xb28c1c9a253e3d1a1cc61214670ec6ba0e8b508b8c9cf710ab12852f95a945393b3de0e1a2b9678425722e54e92b4442ac436a854a15b42f1e49e56a4a959693,
  0x49c49e0f7d14d56d07688d129a2ab1485408c5488c532c939a2b92b6a8af44ea9c53a44de29cc
         ]) (by decide +kernel))
         (br 80
          (chk 7 5 3 3 6 15 (p512 [
  0x22c4d541d2667a7434457a9c734699b428af2150e18a5c86741d96f7196578de30c2499a15160baa73041bd1a43b2cb94989ca67851964a4c2579ae6724d56a5,
  0xc8a732c674f8af3dc5b2f8a76792f2bb278398f156d160a3493a5615ecb3045d918d141d02174b1499b4438ff16255b5cb946a14919ae40952305aa839072e56,
  0x1071a2488d583881a929dd450927e4624460aaebac51f49
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 18 (p512 [
  0x20f72330491cac6292542562a0982d706584916cb0ff58a8254982b94e8f724e29e9f1fd499d956d7345334ac48cff3d8ab29d82c524e998ff95a9243b2d2683,
  0xb08162822b5cc55e8ff3550a3fcc5102535622e59ea7151306463145c9f5029f468bd0bc2475d629634d11a87558d13144fae45c91aaf21d525348762cbd3152,
  0xa090a4e5029d53a345292f4cd9613b550de3089d60b145498262b44184d74ad8a0db5535da2a53b8bd2c440a94d112f4ad4a07bc8eba8d62d343398232a754ea,
  0xa2d723446108b19c6f4995ea506f22d722ca7d962c4b93145e48a5289f33c7ba12b9a6974ada924ec6b56ccb26979c0862a8a5cd349152ce41ef4d115ae65a14,
  0x54e11681162b9195969d17a314b6a4b2783834d820d6ada5633b4c9352946c553a44344fa1deb629ea0b5c3fdaf03426923fc2c4a53290b3b8d693162a0a1299,
  0xebdc29cd7629a2839e4409bce632c5e94a204def79c8295ae65bdd0a8b282408ff25615e459be4a813058a41c83abab130572129134790d6d322d8a812e495d0,
  0x9c368eecb52a4c0feb141cc16b9aa0daa8982d732d4a1025eae54606d528f2b14fa141dcc525e9db5d4a6aa1c1a45c98a7d1026f1e45d0de6d529aa4bcff14a5,
  0xd135ccb28c3d94ed316c2a99629da6c51e462b545498a5c8b927260b5c839ae7706fbca9d7a42441cd768982b916268c940c25d1a325a6a
          ]) (by decide +kernel))
         )
        )
       )
       (br 146
        (chk 9 5 3 3 5 16 (p512 [
  0xad5687acc7b27c87a4f5914e2a55687b168242c598329114454a1cb596255ab22a64641cb147b345fd27378ee4ed3f46d2724ea159849acc87c2d5653a9532d1,
  0x8a22a9d2b99929524166c5266a997a0e93a942a52b29d4a6ba0e8da4e9f9d8b90ab4254a48b143fd445bea327133ae92bcc91ba492341ea2a99f8498548ce65d,
  0x41e82849654cd97859392b257231262e59e545414fc1d52a120e2135143d27152938a955b1465a56a7869d36122a4d3878a5a4d6f93a965e48c69a1653e4ea51,
  0xa92cfacd0481a466592983848a5641d2b5299e4ad66f743e163344897295d74a894e83a924892995a94aea9248a572362897a7f5135d5920e62d3d2b2f2a7922,
  0xae462a92598b320e59ae440b15ae43d9617ad743c5be569fb1453d6949d7ac698ab91854e9521fd5b6297255acc659b6d62dea9c9d0f524a48c5289225cacc5c,
  0x4a04699293fa4d062a24e88552b5cf2b12441ecab5293f9195b48c832ad964fd3929c9f9e60e0a4bd2ba2a49fa89652295b14a48d710a83a949d6993940d2f93,
  0x10b49c9d354831534f12b528964989327d3f20e9ca56a8a94aea75ae2a45
        ]) (by decide +kernel))
        (br 149
         (chk 9 5 3 3 6 16 (p512 [
  0x690b3f2929faae16264a52128dde41fe8d2ccd5b696b354ff659334ed4f5510746ae48593a8394ac59387d554a495e5caaaa713e175223e92341ccf7fb4552a1,
  0x410893235295254a66b4552b92fe275fe5c55b5be4655582579075c8d741c6ba0f4d5e484c8c948a74252968a0ea520e9d628a0e1c6597257e929dc1c2be0e6,
  0x8d60860a94bd0a5839cc5ad1acd11f03858a0b4d0b216504a77b885c854da4c1d0a624af9a70b4cc344b5d9533a6c850920e4cd5f4f90952b064e27ea4a4e9dd,
  0xf7fb58a77fa94968a533643234cb4435cb12825d14a506de4ea9633cbad3ba9555b4629feb5d0455d3f4698a8dd269a11640b4c7920e9f33caf99e275214254a,
  0x8a6966c10b32ae9b49488b325e8f29abc91a62a0c48a9c2a72140d2da6d255223469aa4a331462a9c7f8cd42d52629573f14ec12cc41ea65193f939274fc5b64,
  0x2c10c1a0873459419da9c356d6aa93b49d4e94c1c938539fe1ccc155b141a9aeb146896a3c49304399023685d468ca5352137a9ca6acc3054d62a1629e4eab52,
  0x27f410b
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 16 (p512 [
  0xd1266596693a9423d6242d5e8d1a2c54c89694a52d5f2f297232ab270e6345224bd271cd4a6b15562865abf2f46a2c546f24e849cbcc187a5a1475d93ced4ea1,
  0xbd291462fcfca48b19fa0c48aa2bca933b6895527f4929eb91a2ff08d42cd1a4a451631442e4f552177910f46d245895d4fd49b5cee82134b324e8587fd555ec,
  0xbeaa353628adaa4c549d72524d155468a347f2a61ceaac5458aaaf2c508d246a294b4493aa29c939bed4c68967499da9c2cc85a89524fd29aa9492962c4a565c,
  0x10618b5947a7c42a7224ca927cff4693a62af2939f4242934f962d1a0894db4d114a28ca56988585d2516b91622ccde3d82e9ac8f46853541ad955a7d45294e4,
  0xaaa05962a6b6b390fa985797e7e1535b30e3c8c146cee5249d6b3fc5e55e59b2e822b6819cb14a496d526e24fd4b514cd524699530f49da22f4af2cca3274c5,
  0x27c8f28d0b123aa8caa92cc96893658992a4cb59962a5304529321f4935498226441aa4c15188326452aa51e8d
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 146
    (chk 9 5 2 2 5 21 (p512 [
  0x12a268b3495a467f27b279f90b3146691243b44509a232cf743c64d710b3f9ae574d78c8d79398b372a221da22949956a447b8d16687f438d11fd226bc8d66ab,
  0xc5498914e8a14c91928502cb1a2184c58ca4e2b469a1ed1314d63c8408f63bb2dee1a22f274659a33729b279ea9d4a2a25458a3fb2c4ad4ad10fe688f2a7448a,
  0xa54ca84568c53443458a328c53fa0c17d8aa118a6a93a48a9c4aca76892f21d966b8a135d32ad918a126e939513465e4bd0310f270d643ab4f7488754bc871dc,
  0x66ecd4f891cac2bd7f8c8b99184709f58afed1218eea52750215e818e6438b334d236b9493027d83ab461d912c66ecd10f48d5e5994e4dc7f3149ea92d33360e,
  0x2344c28b0f7aeabcb90b268a9c91b358a20e612e4658cb589722e4c553a9432e5e7b87595ada29523588d31cd0394ab426ecb3454a4acb156c9c605a54d4c52e,
  0x5abcd70b120c7595891598a5659ae3b162294af659ae7d0c61092b5b48323d626bd0c5999e6b95e870b31666d5894343c45a86d352ca55a2b2918dab124d3a25,
  0x446888599cb19b87f918c0aa32f49cf78ccac14983b4ea2b909323d620738cd753540d961b4af1fcb3838b12ce4e5ca9d4a41ccb2c4cf49c6051e95a0e659846,
  0x5eb4cd72ba958a568c666e2b4d52565e596264ad6b9a234549aa89bd756fa1b4c56d9683c3e46b10aa4de5624cb32bd070934bc4bd0eaf65b4c0d67ba06cb59a,
  0x658ad6b8791a2a533d07af87d50d0b143345a72f87865af23eb4c8120c294d1355a635506938c8688a741d4a2e4d149b4c34ea2bec66aa49c688cbae8cb49ea6,
  0xb92325ea0cd70d397902175646863a98b2f4f4a35299ed127e40a9208732b4d962f48314a818c835ab49f1e48368a44
    ]) (by decide +kernel))
    (br 155
     (chk 9 6 3 3 6 16 (p512 [
  0xded1604609eeb7cb54962cbc4af1a12da7b1454e6aa0984a7c5eb623cb385a8c536ea65a92b1246a092bb39a345ae8c56a86098b491aa99a7ab127a6aa8e4f19,
  0x7a304a15fe5ec50d74f9626bc9aa66a2a3cb341d4a304b32849aa929ea5e9f628ad31507488a525ec535d5661b785d534ad0ab6294ac110732c5be6a6f5297a2,
  0x98517a1a945e6ba6888f66a7a0be8b24d3e4cb15430715a3443dca2a118268a8662aad4a30502294c5468c55e847a948bcf468a9ad741c6094550656a49494d6,
  0x5c4a92afd7657230d343d4e5bcbe2e4d13143dc6f5698b5d39a2c55646cd468328a3194e666ab43fafe478913093d5fc60d564e15b5546839b4d5d3362e56ca4,
  0x1555264c86b48832ab4b947a9495ab63444bedeadab6ba5ed144792245b542952625e9eb0268a94934592f518d12f49147932c56982f8eb2b2ba20e770f1ee15,
  0xf55a6098442cd321634d1ea556d6434edf23aa834ebaab9568bd6caaab723142cf9a89adbe8a57442cc229ead938a139a8c793358ad128268a4e2b50648c398d,
  0x24e46ab4c515956855b0a896284f842c12ce6aa1022d5b2f484a34f9625eb4c9f955adc8c67a7a0b31
     ]) (by decide +kernel))
     (br 158
      (chk 8 5 2 2 5 13 (p512 [
  0xa854b191458399615a62c1eb29a9556884097a58c1ccfbc945294d190cacaf9ae2ce822c4c51024ce0624d4993a9440982449034ea9aa735c939039aace32ab,
  0x8359168d6293567902588c55e8c12f4ad3fe8a11b3b22d4912740d1a1a28b56da6a71353d8c51629328e76205a68f20650c930ee4ecb2cc1ac8d688d1588494,
  0x17a46a4e65a944697a62a4cad88d5298b7d564a1899628b5c0cc52f68a4bc8b32c4bce70f243550f72752b4c6
      ]) (by decide +kernel))
      (br 161
       (chk 8 5 2 2 4 15 (p512 [
  0x4295a9d5a4eb440c2a72e6f2c5b7845b4d3b090a9ccbaaa932b26a6ab0eb7c67024ec544c5b2adeb38cb554d558c664e4b53b2ccb7a2ca889949ade68cad9b23,
  0x465aa08ff18a32d794ad4a314d74adfe5766b2f8caacb3aae87916b5a76525651a2b14865611653a34ab61c4bd4a6ba8ab18c8b32b71912f5396641cb325e83a,
  0x534b6764d424cb983a94c515a555755056290cb6563141cd5d133574c293974a23c902a50524aa85d34ad52ac63234c2cd4a6698b074ca84aa9ae4fc5d59a90b,
  0x20e49f06d3528a6a94c108b689fe41ab51a234bd15d594c546abe0bda9de52b1024ec8bc7a3da6a50ad32da6d54d65f1914a6698a172a53144f96266ded162b7,
  0x4b642aca5e2b4c535d6cc0a4297a2c838af2ab279096f97cac6a9a62e5021ec3db4c3da354a5bc5c95a629cd1649eb2315270f18232daa3055a
       ]) (by decide +kernel))
       (br 70
        (chk 8 5 3 2 5 15 (p512 [
  0x2a4e1e8f0a68919f692aaa94c52660e058b469a24a94c58c90343c6b25b3b22d270c2938a340c5191619b1855a969b192de55a5b2b5681329d9195b2b535aea7,
  0x8aad0d12e48b83a95631914a6284d20e0e294294bd3143b1ae563dc1da64d42bf2f4ee0ea52745254a4495b839aea3095a95729312662a6a838c9653143da946,
  0x41a5aad2f2c505f2e51649a954307116559062af2b256c1535ae8395b4ecc5156d72f32b979553444beb65454181c1ca695d40d3ed70836294b27518b483ec8e,
  0x4849120ca495581a5a93a8c4b6569f05cdbce68b56858a5e314a54992751caca0ade3165e819ec5698a5ed2b574e68b698b93149f1ac62a4c5698a1a4e68b878,
  0x48cc5334d310b2c52f2f5a62acbd2b4c0a93792f29d9182daf3232ad122ac613367ed718215558a9589305a25e58a
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 15 (p512 [
  0xa848d62d11ae96d568aad354a097ac517a344bd628796acbc207335752d26aa2cad965f4c55241b4a240a8422d8a50a9c53d579acac536ba93ace5e51a9632ab,
  0x358858cbd8960d2b93a949d0cb42d6224a0632a10c59fa164fd6619b3f27eb39695d918816995514eaaa941a55a6292128d4b2d0d32455a60c8da224628cbd9,
  0x8d383d54d156885a658a49cc54ec2eab156982d152cb4a49969a9072b483dbda62949d62c8e561819a93520e5bc6fae8651f4c529a35399465e534791a2612eb,
  0x9626aa0d471925a2b4c597a2e12da4a955524f3f21ec524262d059614952b4c4cb151652466acf2705d2b54a4cb16760c583a64b12eeada0eb4a9452b3c4c858,
  0x89127645c1c3e8958d6a732d2642c6b488f755483996b14ac53a0e61458c5439330a7ada762e59695cbd1ed3528c529423d4a5693cbd2772709f21d5a41d7a40,
  0xf24e579169794949d1ed356972554b956cd362c3c5699e41c3055ad35e935408c53542f572344c15693521d22d3978c1093658f2d516f6a8ca2446aa0e46ad58,
  0x23214c90b13e48ab4bd6099e264bd0c24c95e48ab64648447d5497b15aa16262d5490d245695f9088f51a5ed15285eaaa9a99ead3143cad2aaa95732b14a3052,
  0x6ade4d715d49d5b2d1492449365ab7451694b5453aaa34d2423d862d56468bd04a0923a4aaa314d10d6479af49554e68b0c55e8acb
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_9 : ClosedState 218 (0x8004000002001008000000000000000000000000, 0x2000000000000000000440155ffe002280000000000000000000000) :=
  (br 136
   (br 85
    (chk 9 5 3 3 6 18 (p512 [
  0xb4f635e0a89945296ce49b16de344c505d689121665d224876295c7b0f689b2c2f4ad6b996b1a38ad07f56b2ca0941a5aaa518898995344e0ac50de3facea327,
  0x9e4ce56c5226890d72b962951af2154abc6b858a8295932d12559a529370cd295a27f5689f295370f67f24d8a17a4ca5441b44cb22421e42b38d732626ad1612,
  0x6697a7fa1854d9a4395d8b130fe32d0e1fe129882fd95532cd2ba79aea512b628d799a42a6996256ba12a52b14a092a5ecd46292b4366896b1696282a58831de,
  0x4fe62a674329a5eaa59a4cd2364d5d84d1443a9e6ba861c4d19a9170fe32acea5d0c7bb4d5a51d7a1aef743d092f58b311211fca93dcae1fca915acb35ea210e,
  0x4d7599432a4d734c1ecd721d5366a12c565d8c4892b2cc9587b03d52a99629a92b3f89ab156f5447fa0b2d9a4253348daf4f1a662891ccd213dd3e25aa0b1448,
  0x1430f666b14a982fa82cd628d350c66b148ba46254ad99a7dae51d21345431a262c2
    ]) (by decide +kernel))
    (br 147
     (chk 7 3 2 2 5 17 (p512 [
  0xeaced7514cb698838d1419a70544d8b6f0d72cd9a5e8a509795a76d782895a7665b5d45698576cb2b8993b0732b2b59347064c1cfea2864a9f2b6b8d73159751,
  0x3a4aa4cc54c832b9b69d272b4fc1420a936bb4c5987b6b90749a26c910568b3c0c9af92e9534483106ad1aea317a4a952b99584f8992b4f61a30536b5e766585,
  0x4c4a535c689965987120c93345ae4ab346b93a2cc932a52a1
     ]) (by decide +kernel))
     (chk 9 4 2 2 6 20 (p512 [
  0x1aa4b49ee87a157a27668a1266a2635d1341c1454a8a1ee6687b4d2614b4b1ae851961f6cd2f6662961e44cfb1bcd343d4396aa44f9a687ab47ba1252acd32c5,
  0xf683aa60a4149da8a83408aa8a91665a7b4ac458a9274b33dc144cd2d54e76a594b98a8ad3529335d489947452268792d34cfb5a50f1ed2c34e0a41a26514a55,
  0x6b8fb57d1499a9651cc57a294b921523828d75146ba432b3dd23162909eecb9db4c8787b99b334250f2890fa08912e49995e43ab42bd524acb4ea52ccd19ab91,
  0xd2b3d966658c96b8b32bd32ad0ad35df6bd2a615d5a52d7b1354d0c9eace7b8cf294a996296952909eed72be8a2947bb5c51abe62282b933e35d4c99921214a9,
  0x7d4d4a35c969fd3225afb58a446b9a24a4fea7cad5a35cb906b90a98922ad2aa99ae5f64c61e712a64b9067f5e97334496a674514a9acc464d3d2b19228a98be,
  0x99259cc999aa68b510d744ce27d99632c970fec9598599c55e5c8b132c3ed3d3f8cb22c99326df53099a9e6412a15ccd17389a2659ae3f87d9ae7f3de467b08,
  0x9b0f3dc6b9ee3354b3de62a7a26a919a899ee7fa0cd4334717d9962c49d2b4cb224fe0d7a0ae4c917a3ecff09414f789838b5c65c3c83c169e19afb424f70cda,
  0x8299232e668b9ed9a2d33315d53264a98cd4870f0f0999127b7da26c9568d70717d9ae43cf7535e8425f64a8fead3454f414d70d782a444ed3d7daf53e224ad1,
  0x5149f28df6b590f172fb132ad65a573326e5789bb2dae51cb3ccca0c84f79d85ec85474cc9ba5b23a28cd2f454e667ba8e6d98d7c99899274a52e6a621f532e4,
  0x4ed2d44c0e282cb52343d45688fb264c943cf74a972cd1eebd0572cab79c4d1669eed70166497a3353e2f41a51a1e7bab4b39ae
     ]) (by decide +kernel))
    )
   )
   (br 130
    (br 92
     (chk 8 5 3 3 4 13 (p512 [
  0xd17b4edaece91b9ba7d263459e584571a621257d7dae52cac57e56cedacb0a133bb787b54cb11a3210bb411f6b9ce68e5bccf51e5e585392569cc4d073467b27,
  0x7b4c839a241c65504d1242a59d9413343dc1e9ea913a2752f5299a5e8fb9088db5cfb4853e58d4f9c92f46d0f53e83352824bd410aebd2966a51d1b34553130b,
  0x509075ea1e912941ed029b8a15291b4e5095ed8483ad6a3d0490a46484a54a6da4acd746d239d8b15047b21e9e6
     ]) (by decide +kernel))
     (br 137
      (chk 7 3 2 2 5 13 (p512 [
  0x9b35234f5a3510ab25c512bd222e751273612b8d118a68b03519783468eadb34bda0cd4838a3d0507628a0a0ea4b14fb508a1282c541ea20ee3fb34a0cb5a2a9,
  0x8a36a9a0f391ae5ccd7a3d04a09414a94ad128ea486756d47a09a2508509026d2cd390d1a3d05565a54ac51225e8858d973324a5aa6d741e4e4bd4748d3d6285,
  0x6ab3e67d9455d4d2f0d54
      ]) (by decide +kernel))
      (br 147
       (chk 9 3 2 2 5 18 (p512 [
  0x79426694a9ec1e721f70717aa9b5d2f212aba8b145290a6699e242a0aa28db353d254a0cb4bdd1d6241c66c8497d45522cc9728cc519a54a7b1b12f2129556d1,
  0xa157a748da8e50a942bca527e3690af4b5a6f536b8d5c1e5e12250acc27d4f389a6d755d4428961a3aaa244a16b94735c17a932576fb5c1d35a09474f45f4933,
  0x96ade49aadae2cc912bcae854d7e576f8389d294b135d3941e7aa119a5753912215ed5296bb075dd6620eb5ade9ba36b1236af12146d6b58883d2d1b1624f9c4,
  0x9c8d70b307a084a95c52c1c9db5c6b87d9fc934bcd73e8d74ad94b2a734790acc1feca2ea721626493f2b5850651909484a527d562bcb314b5994b21139a3c6c,
  0xe9351eca27d7a0fc4faca7d41ca52555f212a6aaaba1655db2a7aa3ce4121a39ecbd2bcfb4113ea383d92f0934d1b4aaac188fa4a87f2bd2f6b8d72dea9a7b07,
  0x4a89551cbdc0ac43dabc254b0a7695a6
       ]) (by decide +kernel))
       (chk 9 3 2 2 4 17 (p512 [
  0xd18a9ab361207fb7cad299d895b353b999396aca0a774718aa7a3697a564d4c30929ea3a132d0d34d539b0a57216b9394847f0a562b3499ceca79299daa60eaf,
  0x7c2a47f94a9acd83d3c8da1254e6a8391b48ca7cd483a9284a82c55e84ae428d906d75892b0feadb446296668a7264c1c64cbc3460e7d91b598b390a95533b07,
  0x3358b6384a943466e4240c3093da8228f09b6aacb6a12bd628ab345537726a16695aac91ad6a910f55ab7351fd9a0b147894b4cc5adc6c42527234d5ae5448f2,
  0xaccb126ea9b18b148c2a454aad9ab30b3b19af3743b4429283a42a9689493ed0762894c1d2f272919a2afcb4a3a6a9bc847b8b246e52628d3316a36d6b8b11a2,
  0xe4b9470748c46d62545215edb5a6265234bc4bc9f34ec284a7aab13e9eaf66ad720e58cb6aadae1ec266c230b5cbd2ce12c518a599624d458a548db16da17c66,
  0x13524699899c86136341c3ed2e9e9072f6da0f
       ]) (by decide +kernel))
      )
     )
    )
    (chk 9 4 3 2 5 18 (p512 [
  0x4a9e68b364627c519ee90b54938232453ea9b146a942cd9b87b49c93d452115a2b54f98a42d76493d544cd48448a4255a47131fcc918a648fe55a469bb5d7b35,
  0xec3ed234b9a26a9c49bb16534307b1334cab64250cad27c56996d5989534883f1429157529a89313456b1aa1c8cb3d9a262b34568cd6a8c697878d5604d13144,
  0x93294c92aa3ed924adb42454a53d92ad12d939f6d50febda6868d94a78cb6a94a6297b6f29a6a94d59459562a6b2cb335cfe62b34355262265b3fa5e463dd373,
  0x56d536baee97a7a8997a0f6d535cbd44cb61f4bd3542c6cd3fcec354bdb2a9b472de5e8b13469a67d2f6acb49da565adae55b24a9cde4e970710d5d0cb4c9b28,
  0x597a9b2d4de4e48c91b150f18652ab12b2f47b195ae55494b5d4f8386ab34bd2b459b2a5eafa56b5c2c4fa599422cab7d86f65769f4d095285f73b2772f93b24,
  0x2d52ca1ec8314a6697a6bb78a5574d53fa8ea8d35291f6b6a9a0ba9da5ea6ac64e2958aa1262245316a99b0f196899a24c4bd6286aa7b65224529ab4d2f49e8d,
  0x13b48cbd314488b328d3b59e4ea9a4649ea
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_10 : ClosedState 218 (0x4000002001008000000000000000000000000, 0x2000000000000008000440155ffe002280000000000000000000000) :=
  (br 136
   (br 79
    (br 83
     (chk 8 4 3 2 5 13 (p512 [
  0xd08f3892245a760ab91a64c5ae879034157220f054885e9e44e8d399aa305528d31a70552c5460aa5968794149135c34cdaa520a958c8909594ce62d72455727,
  0x841ecde3c9cc69c0e12a509559cf76b8a225ab6b4c7d8a335528952958a2ad092957a48cc427455314f78c8a214b194d452ab4f20d67da0c549ecde2943caeab,
  0xa4a9455ec8c2875d918c52f47d8c58399e99246838f2953987dc15230918a4de0a7d8ad428cb3ec7b91895cb52340c629a6f70f34f18a568f3079d81b8adae9,
  0x2b462a
     ]) (by decide +kernel))
     (br 147
      (chk 8 3 2 2 6 14 (p512 [
  0x92bc53d7223d4f52d9d5b1920a25471415ae2bc8924444c245692ed71ae5698aa2c6484912d1a68d70954c9620d3b3ab537345af0b18a569ae1e4d368cce62ab,
  0x1a9fecad119a519a2388451bd2ad74bcb483a2e1555c9234d6285517aaf4b52a41ccf196912bcd14e82f51ed31e482b5c82d3c971ae7f52899b2d4f1fc99a9eb,
  0xe21eca5a690b98903315056584bab59d275a2242d7344a5152c52f68ad315345cb14a852a0ec52ca9519e52b460a20ad752ca5d15a619a528a54260ead28614a,
  0x1722998b4b1722555a62b2c2169565b44999ae163370cbb195f3318b518392b4cc95a0e795454a3459e152b91c4954bc144b8
      ]) (by decide +kernel))
      (br 152
       (chk 7 3 2 2 5 14 (p512 [
  0x5cdd4fa9cb44b90b4d54f45c4cd034b51769b5c68a3d075689ba1e8f32d8a0ff5d21f4b4d5f6a515a5c8ad8798a8390f29503424afa9ed721e7dae46bb1666bd,
  0xcb3435d0955884b4c6ba12ab4cb1413caf1ecb91e55a2a441a1633509159a6ad0d7558a2c54c869a86ad58ccc549ee25435d55344f6b69a651b62adae89999aa,
  0x1030d339a861ec24a7962b912a849eeaf0ab859522b4d119647a0f0f15a974
       ]) (by decide +kernel))
       (br 68
        (chk 6 3 2 2 4 10 (p512 [
  0x9ecb5032670753cf720640c975689155c243ee2e549ee2b6422a4f79da12af21e818814d50918a41e667b8f7a1c64a6a0e84c3d062a4de20ebd2052eb9
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 21 (p512 [
  0x7a0c81a66315553dd071921f43266fb065ccc933dd067daa64613333ca55693595bed1940c81a5723085a33671537f9987149c1c3895281a330f24287c5d2eb9,
  0x6abc8b841a0a534661e03f3324d3d3ec41666a89ee53d3b22cfb35e328309322d1e7d9e43cc2e0e0c45e93a5490305107a78c685a6a795287341487bed076788,
  0x839c4a5628a308162a3305196499e4a1a32ab0be6b99e83a0d2a2666590b66a9e62c3cf70ae879ef17216629522a61f070da548615297b192768b9a68ca9f2b5,
  0x2c43ed3b0da4ac24c258d5410cf7214fb69935646168392334cfe792067b8b3945439da1f190d741d2e3ed0f4644b9fcf268cb55aa50a925723424bd0d791905,
  0x6ab61235d9a2b5973745d2e870cd34c8291e838d648e12bd628075075ea0ad73152a912527da1e2a4d106baa50f62b4cfb4786292e3caf52a12e35cfb25ca261,
  0x748c3ed193160e63e4745246185074dd5a82955ae2a4c5256918a983a5d9a20e4b5af054269f3b0d78ba1699a1e283371ee99b5c3f9a662c24fb918d1678918b,
  0x7331fc9391891aac91a0e48d1741f2abbab4aa0ff230455692a9766856a5d0715a62c8c9b87b698ad41d2e1a27dab4c5559ce13450cf48cc53466e83899a5b0,
  0x43d074bcb55a3ec4ad5a66a9a91cdc91bdd570921e15a9992a3fb2e462b4c5838a8c145356f3da0f2d157336b90f095aad8aa1a1f2341e124259f4f05ecce0e2,
  0x1e4cf478655024caacad4ab3442d9a4a83f98a83b5d7a43cfb21e7d8d343d2e1fcf743e46839e4859237ba0e286612867928636ac49939d543f9ae50eba66921,
  0x95a670727aaaa872320e4ce462b45490707b6954558c51524dc7b62d6506116990834c93a3f8f490a1e41d052d20e9190a795682a5a305
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 87
     (br 85
      (chk 6 3 2 2 4 10 (p512 [
  0x76285191652b169a7b1960f641b14cb8b8c54265631499504cd0beb14ac8c3ecb3a6a7dd35132272311393cad8a890bd4a94a659125fcb5d3c42d4acb44d8b31,
  0x45b144ad9aa697a950f
      ]) (by decide +kernel))
      (br 147
       (chk 7 3 2 2 4 13 (p512 [
  0x241c3d932b3829192557a9d09d2c60a4152a4490728a8cb4c8cc3d5aa520e51a26418b32d6d733ce22bed71aeb98299632c83a561ecd21e69a0a14682b4d4ac5,
  0x83a62710e68293b4ad4d8c8d3a2ae44c92128e8a484af946d733d9220ecf2f63287ab4a5a665999e132cb878b12f4ad8ca54898d34c9214659
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 18 (p512 [
  0x269f33ae8d3282b6a9e2952341e7ac6a8f4b18acd0cba08f666aa465ac62e2b5ee41c83b4d3d3247d91751e967b8d31841a34d51519072e552ad1177db364345,
  0x2c529326497a893f94341c84a0e65c3ca0c145990682aa52b21226a78254a97d9a618ab49a76f5669666cce0e34d4f41c2e4f654a1652d232a5195699a42e8e3,
  0x4f95ccc898cb2e5524490744ce22875d6982a60e65a26b92273a192ad28c9315a546669ec1c56acc41cc266a95ae20ed720ab32c669a0e7b8d720cd38ba26ad3,
  0x21658b5d058c8cd06bcf6de9da96324c566887a96cd2ff3b54c1c87d1cbfa96a3cc55f08ce1ef687d3ea643c859ef4d19acf2d2d79a8cf0d384972c39af071af,
  0xa7ba655b1712334dae83891b5d07a89475bd053ec8c9f71733c67a2ed32170722e32cc557d4f66a8f4b96cac5699a1c4953ed6234c713d866ab40eb077da5616,
  0x64244ca330f3253ba7cd4574a96ba627ba1e32c5992b2d3dd9a2a50f3dd8a3250f1466b99a7b3dcb15290f0f69889587af4873dc69a1e34d0f29cf67ba9434e5,
  0x7707a58c915afba1c2c69a2687a9683a7619b0f44e8641d13a7d4c42e1232e1e15a669270f44e9619614c9598c3c66c241ed5344c66a8e7bc2d5a9ed76863de7,
  0x343ed669d087b4cf75e99a43d52b92267ba1e82c648c9192a4fb5899a9510f9199e7ba264647d9a63dd2d54a33230f75be47431ee83cecf6ad14744e5a7ba1e2,
  0x1eed710659b
       ]) (by decide +kernel))
      )
     )
     (br 85
      (chk 9 5 3 3 5 16 (p512 [
  0x55365b14688e242cb3d4d41568f762b5ebe1664cb34a74240d495315323dcb154e120fead489275852954d4acb15a628cb3db5e9e1ec5f21e85952fb44d7b31,
  0x6a69d0c93ac7370b385a1269b444d59afb568cd15b0b50485a82d16290910b49d4a3fa12cb3eca5a124dcfb424e67b8fb26e6f1f70fb193732e4ecd14a849175,
  0x85cb5219b90b7b8b185f8590ea7cde12344c548462bde2629a598ea4cab4890875989756a0a52b44528a5a6b164e7f0f64c8a520d35265a27d8e2505475642aa,
  0xd2b3da66d7a68d135c93a66326cb4d152b3054b1327425968cc3c93919b297d4a43d0935c6b9ec99c64b10c587d0c3d862b2e1ea991d3c18b6f7d8d12cd4f314,
  0xd9a2949ad34b31692cd5b431633714a21c73224a5b4b445359aa58aea0b164f0f14e33491878be17d0f19aa9c28931ec3db2c32e4f092b2b399a910b2c9d4722,
  0xe35c7bc26cb230d78ba6e59c6ae16d11eca5c664eb316951cd148cb35697a54d8a9b885a9523c58972944b84ac2e9acb2beb3166c548c859693dd6632cc591e2,
  0x3dd2735c99a4e52d8b0b21668a2e9ba5c2586b9a32742537a98d7858659ec3cc2c205813d8ae773459a3dc6ba5c89a0d346b9e
      ]) (by decide +kernel))
      (br 167
       (chk 8 3 2 2 5 13 (p512 [
  0xd0f2a524e669193cac6963445e94a29b1441d5a41c65170f1534a94b4ed9a08f2cd9a98a274b1533b568534f65186f59a472b0e684a668b16f968b199cedaec9,
  0x7483a4f5307f8c8aa79172b152907344919669917291af43460e93aa6a512219a7b8f49d4c97a5ca0d5305047966832c4a533a4aa32796584995acd07b5c98ab,
  0x2243ac422d9d5560e59daebd24e899aec51a220e9d29d7213a7113a66891499fc4e9e56224f531516b98b2308ecf5e8a9ac4a716562c8c315226bacd322ccb92,
  0x1ec389
       ]) (by decide +kernel))
       (br 98
        (chk 8 3 2 1 4 15 (p512 [
  0xa66a127d8d7335093ec85a94b3b4a62425319193121d0716641cf6bbc151e26ac099b0928285cc44a9413359685c9e1e2955f20c5054e5690ed316f53becfe99,
  0x3e832321f312a6aaa324f4cd8788b2ccfe2cc25b5f93a8f538290f14610e7b97b6941d7f57d1e23e1f0b1269a9355a53141d1e7b14e22c8724cf67f69a9435e0,
  0x22c849168f1fc9e8d322c8a49d132e6821ee912e4f66f0a949da6879f61a7274cd0f5cab21ee6bb4cfba2d344
        ]) (by decide +kernel))
        (br 63
         (chk 9 5 3 3 4 20 (p512 [
  0xa8d75391e995687dcdd6f35d0ea908f3d91623c8b4889da1647ab44a94a54a4c839431aebe4a92614cad479ec379328324e9196f95906a7192296de66a2daebd,
  0x4489529489159ef09399ec1ed4a83a463dc4b992418aebe47a655aa70a5599264c883254b3389961c5a207368b3485274688fb3da960a0966bb24751139693a3,
  0xa510769916419213dc4f4f7485a6d749c4ad210366ea39ee93c26be2151eb10afb5d1358d044b92764830992484f2d7344648f2989f7072254a25485294f70b2,
  0x32c570aeb3438298caa514af71930911e8ba423248720eafa4291a95f6cd4592740c65a2e3d8d7484ea528ac7d9211e4f730a2c8f4cab4296be12ea55893a116,
  0x4c91a264a3c18c7b44d2e599072cd92d73a885c1cfb23c6b95f7dacc7d845ebf0714d2e0d3c5904649a6a9adf0720e89479ec58a16968af9e4f6479666d528d7,
  0x6254425f63ca44246124282ba541b4823cb344b5f691418d10fc5759a5c245062cd2a2a90a8f588d741c50daf5f286c933c64acc20e8bbed626986164a3cf616,
  0x831ecd132c545ae658d11268ca544aa94da3353b051ae22e4732df69192e324971269121ce26884eb3454c8f2c52a68a947da1c7d8fbaf8fb47a460ab316
         ]) (by decide +kernel))
         (br 86
          (chk 9 4 2 2 6 17 (p512 [
  0xe294914c50343c52a554e21699bed1624484c3d5f1927da956620f0b14aa725d232cdae1ed0b1a2cf1a664c0c43ccf2a5f622d929509729cf798a46d71591e99,
  0x92324aa950cf23ca369d1428d1e35c974aa8a87cb64e324d333c27ad74eccfb7937a1ccc67bdd1311328d1e4ed9f2d05534d1e8999f27079a5c3e32a50fb67a1,
  0x5161687a2c679629728a7d9aea30ca8f04d224764b8ca878651af69479467b6990f1464c4da99c2c7b8951ee68a3e8652cf78b9ee6a25c90b4cc912e34d1ed71,
  0x91e8b4889728c83865214c642d528f89af42566f21c90a1f557d86f23d4511ed744d076484799a67bec83b265a20e8f33d0f21e679966ba0e474b887ac52d224,
  0x67bcec47c9caca17318389ea5c951313a9524a8d342a3dae43c6b9271b51e5c907519d45ca2498a561212b0921e41c1cd70f742a3c848b79bccf3de0ea310987,
  0xc9a289946cf479d47da068c8fb104834782aa0c4252d7dacca30e63ee461673dbecba20cea97678712a49544c38c243db5d928726e4dd3b99a1e21699bed6720,
  0x167d912838d34667a733790721ea284a59ea321e9723e0ecd4644a90a59916aa91ed73db2433d034b8c94a8cf5c859c85ae28d133447d90b2c47b64b5cb91355,
  0x454865a13a4aa5caea463214e41d232712e41c24cd8790f1726bc644b9670b1f68c8aaa32428547ac483907669ae2cc4a90681c1c22c792e88e5385d47b5c891,
  0x3354719a84973073445c84aa66fb1a723329233ee8261d
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 15 (p512 [
  0xc8698f6b92554a0f785b4c39a0d528f6b9895049529a989ee8f262918b14dcd7485177d893b3e26b91f7091730f1f623d5293a63070d71ae5ca1e633da954ebd,
  0x154a1bd1751847d14a988fa2a836307b8628fa2c6451a767baa44ad2147c2c1bd1ebca17272a685cc60e23c93a170945d213de2654c9512ea910b7da0a25c7b8,
  0x23cde7112e24487598b325cc91f64bc3c49a3d4a20cc94ca54829f641d2acf11382a0eb954b3434d2e8c88921e44d3444cc499c8d3a4dd0f48d315490f255214,
  0x8932cc6f0f685a76070f1455899e87cb458b2467a1e19307389729593905172819ae68838cad3d4aace6a29487932830da970c9598a29ae3dc3e43ac51e2ccd1,
  0x2a512a919384394a9d8987b9622c64ea520ea8c4e5aa90c93ed0f5899e5c8648de87837a1e49b248799ea54aaccd110f67ae6160e2b133c49913678deb914a5c,
  0xe1c49358c9d352e48c8959689334d193692746423e32b31779eae4f6a503dae54a32e121c48c92ab911e4ab2e4e0e2b33ec255628f89a74839625c89d1965996,
  0x1a
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 130
    (br 92
     (br 79
      (chk 8 5 3 3 5 14 (p512 [
  0x14e9a24a53d0cb81a362f6c73757d0f1af2f9a8cb3ec66b45522525d2f483aaa81294839073762c8c839160fa1eaf4958c85e87b2f54a7922c9d319524ace297,
  0xba5ecf418ca69e871338cd9ba429d839bc6885d334de7d92743d063ed9e5ecd4484d1ac8a798a54d74fa2c53a2843169e7d2767a5ea944083d5e8cb3ed2a3ec7,
  0x847d8812a51924e6595214d3a938394131487a0e67a06930a914eb21752a62a04f6831a2564a614f274bd0f4e868a544a9f43e84894eb250b34ac8a6bd0a0a54,
  0x4642e959204ac87f164667b07045b34959229583a
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 16 (p512 [
  0x3893964f35d0c48558893ababf9644ec84dfd622090facc853a5544848f41ca93ec97308935d1628507390af441d334e6429d0820c28f43eb25d27a94b44f6a5,
  0x4c8399abd1a61c8314e5269192ab128e04a8f43d7aa699f214ea5c429421858d214a11447d2069a10a87c857a215a225ca1142514f490af4429427d97835da69,
  0x58a1240d09b0af65f2321693887a4c515895229c90ad253cbd231bc668a32c51efb11e1f4fb51a1e53c1c42d3549e1287c4c9daa57a1bd2f33ca92c52a58c49c,
  0x121574f66784aabb2b0676b87b659ef2149a75634d20e0e68190abd2aa67a2668a5435d7a2bd0f4e99ed33356221e95334a794f83a1ebd3d91334c4653a66ac4,
  0xf204c62bcb129c9547c1d7a4849542ccf19e20c651e5270711e24e4e59b07679bd3a7b0f6504815651993933a7839b35f66882ad54a0947509414be4ecd34d3d,
  0xb162a09099bbed9e58541256932822173946522bd1a6b1839410635999eb120e67a122ccbd33e4fa190a746989341d9a24e7d20ecd678419596993343d213c8c,
  0xb893a1e838993b2da9dcad5d226489630f153b0962a089595c9c85a5e24d63331ae4dd3950493938d729eda49eb32183af44a893938e2858b12568310a97a4d0,
  0x8cc4cd111649e26859f67d11689a4e5788f54937438854bd26cd1668390669859a0ea12449351cb1a3667a0f2766ac4849099
      ]) (by decide +kernel))
     )
     (br 87
      (br 89
       (chk 9 3 2 2 5 17 (p512 [
  0xd9f52d0ca95b354a41cfb09cc1ccb6694b274ed5257454cb53225e40a732732cd73ec3ea946a9ae9333a1e5ae659f6994e87114a67c9c52ce496a6493aa52b21,
  0x5e8c92d4bccba98c59ad446a90e67a84605432b93aa4839475464e4be92127274be5616b95c9cfb678a11429527a9d4c84ea666b4124e324cf21cfb41d9a2ba3,
  0x4899b3513a6a94a66a86722daa6d84b6d44679935d8c87d9af610fea107f35ec219a711fd4339052a04c9b09431995c9c3dd1b10b97c4d19a890b106cb3ed422,
  0x21662cb4f748848b150b87ce432cca97a8ea792f4eea629e6a63d3d51c41e96afa2685cbc65abed714262cd4626c2b9a0f53a89471af51122b2a8e35ea35309d,
  0x84ac64c5a599a19a53a76a2711ae2565a629811ae7bc64a79513165a7b93e969110608196d453b32885ac24ecd48395a8451dae103513165a7b87d256cd508d7,
  0x4644bd8acd0c584
       ]) (by decide +kernel))
       (br 83
        (chk 7 3 2 2 6 13 (p512 [
  0x36a9922847d35cfb11e459199d94b95cbd4a25ed716245b2d073ee474d33c54a325dd3b4be4e196d52c69a6788b27461265512a45eac6460fac92743ec854a7b,
  0x1cec8ca262b8576b8991326322d9632c8b1ae2293a6d41e5f231961cda6368fe48496a42d73165ea5266fb2deae8cb4eea632e5e274bd90865cbc9352c9c2c49,
  0x29637b2d2b1aa1bd964
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 18 (p512 [
  0x167bc84459fe5e0ca699cc8b58a94298d75192741a7c2c4da2058a90a4e0e41d9109346cab4f90997b5c195352a542cb0a93e9095092d46daeb113efb9199e95,
  0x770b0d32398b090fb21658b48ce548bacb8c8912c626284b1485f6565210fa2d8fe4197a51a042fada2a9271ab0b2a4de99106b1025a2c9150850c2cf7267292,
  0x4bcb64187962a4e0e1a65094b0709d3d8c92854a24ecd1cd6214a7d31526d70ee232a11f54acb1ae389425be0efba6a3c49e56a49498da9a948a6a864227294a,
  0xe46c5246838c55bd3ecb3d99e830c27d9924ac6ba32cb0c6c93eeee4ec1f8f67d177c58da712967bcbc14a3f938bd3c902c5013bed2f9090235c83194c61fa84,
  0xa3bcce46cb1967b82f632d72856217ad743d3e1429f204c900f58a8232c714f9269d33a8cb54939a6bd8384e97a499c40aa4b4e34d48d3a669f448952093a8b5,
  0xb08b32865664fa3d88b102c51f4ee0fa812328b95ddc4586162da54a1f4ab1423e94a9d0fa2847d95a828b0a53b9f650a1e9a5bc978d7a3cb466c3c4bd6250a6,
  0x22d7067264816ba26a53ed5633495b14fb0fb4e98a4cc1ccf51a842750254881484938caa8a82a127532256a1195621326f21699a853e2741ecfa990f6958fa8,
  0x5112653c7f3784f3ca44813e891879529aa9102b48a2c871aa3ed563990e813b8409522f481b08ee43ea707a0b1414e0e3b94a5343790ba5c1dae31471265f61,
  0x4ad3a66c8c324649ed234ed341fd62574931164994e424c86f40a94838d73ec5e9bc27a4e79488d744c3ca447d8bd34e0e488fba69fd3a22c17d3a459bd02153,
  0x9313248d746d126489623dcb48b27c4f91651b344092795aa60cb39506429d0f652e5e4f8d3
        ]) (by decide +kernel))
       )
      )
      (br 137
       (chk 9 5 2 2 5 17 (p512 [
  0x2544628c568cb462a750e1b47d8712453264acc649277d90ea10c983ac4938bd628c583a9c3791e58b2cfa3150b1f428d2797896cbd564bb447d99668ac54aa9,
  0x75354e9a20863facd074e43ed664ba74cf938c8d2483a5e64d4493d065a43ccf8d8cd1562ac3c6286b4ed2743c91cbcc64b9632d19e6898b1b0d196a5491af52,
  0x511511cccd2858b0f2929d8a8d6c54d8b3d4eeba3153b42d9b2d2e64ba165e97755c9e5e1972f12f85cb4a7c6d0f14e52d2d23cfb5994651d272758a9494a825,
  0x10238ac4cf4a86897a42d2b2f43d561af2b29c58a84870b132c642130b1c65a952167d4ea5c9da8e52e4e49cc55e95632d3506f48d668597b7b1665ed8c5397b,
  0x8d13165e2847da54c54392d49c876b838b447546485274fb488d129e3365e6ab14629fc599af1991aac8592f25f270da429fd629a83eb5d7a10b96c1c51af487,
  0x4cf43c9098c91b33e4e7d4a9410fa992565e52b5989567c9c83d465a314911f6cf35c97a6a4d52362a64c94ea9c418796294e878d73164667af4344c5214a193,
  0xbab3296a0922813253a3eca11027f0fe831666b9968f1928b4a9274bc8f08f0743d2613b194e50f91ac413d9195cfa1bca1213192129ec9daa428d724435e368,
  0x9e216679f4d74e98a35d9295040c9cc54aab649d0b97868b152721417a550e48dae344830ee2ba5e9d215229912d8588523e4e465276a90b355464c895a1e32e,
  0x8392752535648cd2bb276aa84c525619b2b498a5a5a879f4fb67a743e8b1c1d
       ]) (by decide +kernel))
       (br 82
        (br 79
         (chk 7 3 2 2 5 13 (p512 [
  0xab104a8dec54888392ad790af46587d33da63591e6892e50862a45215e84090acb34c7912665b14bd1ec9d53c9c7d99610b2b122215a22c9bcfb4786f314faa9,
  0x35e5e83a9a2f05d4592624cdf371a69d0cb08c32cdb191fc35cda93509a624c2db4c974a93b10a23b5cfb1ae4ad96a10856ba127d9e4f
         ]) (by decide +kernel))
         (br 147
          (chk 8 3 2 2 5 13 (p512 [
  0x3996699ec7d9ae99a8cfab113db794b4ee5a5e8a6865c2521544776f2f4421340fa8f398f2cb0aa3ca36855883eacc612a3210fa968f2b13d92118a3ecbd3aa7,
  0x32b397859996bbcbd4f508b33154f4bcfeab0935095234c79284971a685368a1344859e84b9a6d10db091f739968fb1af5d4f53a2cc32a5647b2c8510ed31922,
  0x667b1a29d92a9088f20e97659213149142432b443790e3fa849e8a1368fa1bd3b19598a8a42d75ecbc658f654e9e345212ef7353c8ca42d71a28c98a31509485,
  0x197090cb508fb5121f7b236a8ce45452d689513e98aa90936b9f6bd040b16c2a8a4248448b15523249caa254a05210c4409f5
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 17 (p512 [
  0x5cb33ee126d4a94b12642b4d0b08564a3c5f0b320e3f97831b5d1e7dcec43da633df68cc241a69329d0a4784850a47b5cfb9da127f3e9071a6cb12ed133552b1,
  0xe2126b8fe5e679b4849f69d8c842aa2a10f67d8a1429b49d3f88508b978fe6d4b5a61ec871a3191964589e9c9ae4b8d73eda72d1f63399646d294e5ae29ca12,
  0xa68caf5ae849f67d9089cbdd0f4b50918a2ac9959b441f5026289ea5ad16bd447d851ea625b5d095987f55c854e7b08f11e67db417ccf259272b508d119c459,
  0x1664a51968ced5232cfb0da4eaccbd212669075258a316a32d02ea916655a5ed70473792e549f5022f4ac99a4c8599ae698f65ad10d743cb34eca99697a952a6,
  0x6b4481246fa4856664aa6772f18a6b9f6116629266d2146b1fda246cf72122ccd7338d196cbc979fc335970f5581b44d1846f628b2915e8329bc970da30922c5,
  0x1d5bc089920ebd2cec72119a5ea9eb6aa625ccd5b64241e932d6b89d07a2140d2d0cd3161228d4b4647f9090b81acc69a928c883a458abd20ea4a32909961a69,
  0x14610d39692e4993aab65883b44c5196838e72121665ca4544ca9598a344c55597b090fe548d132ca910d3d9a2ba606daa7c643c8813450a6687d2f7029ad444,
  0x732b0916888f1ee969a6d120465c8676a9107204f7244a3879bb9fdae84af42669ba12cb87aac50aa21562ad0bb79262ce9a6d05d084ce49cf44bcb5a240d4f3,
  0x21223d966b9098c8b799ea168cdd0719a65c3c8ca124266a35c90b365a35d5d48673470fe32e6e83cec7ba8e3de066b837d1d3b90ad2344cd969534ee
          ]) (by decide +kernel))
         )
        )
        (br 147
         (chk 9 4 2 2 5 18 (p512 [
  0xdaac839567da643c87923d3a42c641fcbad10a681906c5488534b45892a4cc24818a920c6d5591ed113266922c53ed0eb312d4e4fe23e5e25450a74a7489a2cf,
  0x933da741fc5f6b91e95588a11263892ed13ec8c89312a669b65e2fb5d563ec7129e9787d424e22be97a9d2ad731532204932c29513a7d90a585414252ab125e7,
  0x8f13a7b24d9a242d70936695f20f4fb5a843f9f6a96484985498c7b29a933f90941e9e8790912f6d1ed4197b3484903498fb35e8219a109fc8f42656213470fa,
  0xb346b6883fbecd75381bc934f8aca56d2d75e996284d116b1fd2f6592d68b355232c4f5ae659a30943c49afb190cd688a77d9196bd35569718a3ed2b25e3fa5c,
  0x52624d8f3349114248afaa918f42c936baf53e0d649b5cd11a28c92a50aa4bd51895a4ca32049f25a1f6c5a8aa4b153c1c6684792b41d42cd255ae106518932d,
  0x63b9f4238c93eb3449a546992a8cb2c1dd196b84d1c49562aac1f596a91ae62862b5ca63ba9c4e642409a2204d1334833ed522c5420fab3a5647ac46894258a4,
  0x23ca
         ]) (by decide +kernel))
         (br 167
          (chk 8 4 3 2 5 17 (p512 [
  0x7d4c66d066a24d2916468a447d0936898a658dc87a1d52b3119588c511958a5ad791a0e668969034b646d75e88cc24cd2a73519b2d5987ba5b0726f1b505533b,
  0x3732c7f286121af098caac6588dda52d6ba9e463360e1a27b41d4154d34cf123668cb524d534612344cd628953549d1f41f4fe55b5e3235d0f0f73361281cbc8,
  0x30a129f0c54acf32d6baf497a6ea90f75884c96228d8a5b596a92f59a53c1c465ae9599a23695a5ad718a68b2d562c43990a58b5d4e13e4eb5c6bc64cd1ae4d5,
  0x34d1b378d34f91b51cf6d70fa6894b1819ec0c8513e0739ea7c7f3da55ae66ac42747daea5a6587b4bc96a128da7c96a3646cf6ab2c5aea70a746c6f4bc4f606,
  0x18b3732c4dd06cd0c5
          ]) (by decide +kernel))
          (br 67
           (chk 7 3 2 2 4 13 (p512 [
  0x7464fb4aacc978d16586ba16954b8cd0d397a32d71ae65a8646216658fecd25468a7a8cb5d6648df6ab13a5649d286462649133566c50f60aab11664bcdda2a9,
  0x1473ec419a2cf28e12b2f27dae4dcd341a5ccb12f6b94235d373ed2a66c8c2659633d2f142369227dc2c3b99f350da3fb459a4d4aaa7ad
           ]) (by decide +kernel))
           (br 157
            (chk 8 3 2 2 5 13 (p512 [
  0xe5348dc8e6e42cbd29c62bde12284bd6685feb291c1c91a0f3754a7c5998a6894909d5897b211a2a0cb5ae196b12aa5498a2ab0b315278f668698f296b5d932f,
  0x145ea46730a12c5f668a466f090f75497a41d6648458c8c9741e6e23c47bdc7f047cadf623c9751cdede46c5946f59cdd07bfb34ae883d9c5893991d7deebfad,
  0x5e8b156d373fbdc275665ec84b4aa62f5a62f58b2d14d9083facd2d9b9ef6f29a8d8b2ace6e83dfca68cb3
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 20 (p512 [
  0x7e16518e255942d70fe508839755240b444f8dac5668b125a9acbc46e6efb0f785953070a92e8fed11638387f6b90384855b5e329d0654d5ae54a32953156691,
  0x5c6527434d2aa8a336d5893748c918d196cbd562075d13ebd097194a15590b58a5448c975bdae274bd2566e50bec5349797942d11326a88ca8d495eb16122ac2,
  0x90a4aac5ae7f598849095448153c8d072cccd628cb0fb5992e773146598a730a123df627d962658b59549f41264b52e9a8515649591af53e509461a723254c92,
  0x8fb35e9a969514ec8c53b3e125043260e67c2d9a11e48d4e41c7dc8d3e23c91aee83a7ca797b5d7a21f7726e17d9709132484954b50997b5c6bc646586f2544e,
  0x47d92f1fc95b24cf50accbd1a27d8710e2d1b1aa66a0f64ad3a50c8c12cf6a081bc1c6894323acaa43ed3a45acd8acd14248d0769891a153a32ca73ec9b9f66b,
  0x5a84848cf41c67a12b32ad429d0e283a64bd8589194748eb648e6ed12e6fb19625d0748da2732c62a630b2c0e7374099e55bed4211e38a649f68d6552246d128,
  0x662acbd4f4d1316132d97b5c40926a39aa4f8b3cca821aeb32ae461a24b9797a2129cb5c599464fb443ed2e679090a668a12344d745a046a99e6f0aa935985f5,
  0x17cfeb348e6e2b3071565ea162ae9b3746c56e1205ed65093dbdc53cdebf234f89d1b53d5444d4da9e838a5c554e8951dc8f5e98b092422cc97849096297b6d1,
  0x3ed2aab26ebd0d128563266ba5eb1442c9d599235e8b32c4bd27226b09566477d54c589664ad4da3dbcfe5342c60e2c4a6d1ebf2b46d1e16285dbc55d344c89d,
  0x32c3d92e7d99695196554a1
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 75
     (br 79
      (chk 8 4 2 2 5 18 (p512 [
  0x5205a327035a4e4a929c0d9c99a2cab5694207b56c2d966881cc2356942fb32d070f2467d96b32c3fa673b4bc6aa4e4e17256af43eb545e95aa524640a563307,
  0xb6561f42c69a98ab4a5285f62b21ca94994c5962f4ad32d350fb569964853d2266a2b4473f99b4d4c5562f4cd2553520465a957235cad4d4cd15a7526a95418a,
  0x9aab4995eb5c255214f55a5cb2cb18cb85972cd17a4f59719052a87594b55ad12c62967a30887559195c8cd0cd9993cd12742852d569d45e99a956bcbc14e162,
  0x155a19aa3e93b14c6b5290e1c5213554d96ab4a1142588fb48d034c935958b9254
      ]) (by decide +kernel))
      (br 154
       (chk 7 5 2 2 4 14 (p512 [
  0x364acc35c914ca52648aaa6529326864c521122fb465aa1fc733ec9bc8c909a30f3259aab11243c93a6efb27a8cb5e4235cb9488b93ecd513251a5f6932662bd,
  0x3a32116a15547b1f698a32d5119878fe32d1397d0d4a25e93b4c97c8d0f26e93a1efb143699f691b5d32355431ab4743e5250c9518592ad2861970f48d196a92,
  0x988916590f4
       ]) (by decide +kernel))
       (br 148
        (chk 6 3 1 1 4 11 (p512 [
  0x3369a35165c1f76f33e6e87c2c16f9ba1f5d859f49bb028195951cc997d0ca9aba43cb3b3834ec69dab4b383898a5596d513765a261a239d455326e91d8cfecd,
  0x5742bad
        ]) (by decide +kernel))
        (br 102
         (chk 7 4 2 2 4 14 (p512 [
  0x758c3290eb1126a51a297996ab2f6b248c9bd4c4787eb30f659c1c56956cb6a89394a64a165b1ab6d2c43892a689ecbda69133ec97a6f6f137b7a5f0b544e67f,
  0x9724c96297847345561531752325f653286ab1324d5a19c44b52b4de5e294529330f156878e5965745c9ecb315a38aadf64dd9e4be270b1ae2daa1345625e90,
  0x87bed3b1661ed924999e4
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 20 (p512 [
  0xf6170f588a716290923a6ab4354d7564714c55a2b5670764a54326b2a6996918993e9720ba9548c0f76548cc6b95e85142c713edaa13258992ad438b93554a9d,
  0x1638d646ba055620e6890b898d1afab4bd102464750fb93919839ecb33f9214dd1335d5f858e28f0d141c4d24e85cb6b28c98144d7a2cdab2f2ca1a2733897a2,
  0xa1a5b5968a942e4d75e87507ea51ee9a438a51f4d514e52c84713471210f2124454c6888c5f69a16a51ae4b642bd2ceb21726baf50214a5ecbd0f0a53465e2b6,
  0xc7b29e9a2c6464b51948ab42ce98cbda6cb83883ac4459975354432da74d3254228c486cb072d23eab5722e442d0732ea6ad326264dd2f4b423da63f93743d23,
  0x696a4664d643fa16bd89843cfb211668765a64162a1d6469a86a69cd239b88c956a1d4e1e9383da4ead1f4d5538545214c51942d4d9784f87ab5962f44ae5e4b,
  0xe87ba68bd91ab493acc4655b3b83b2448467af527ac856ac4bd5380e2a49cd6948eb2ad6b92f25f271514c55a58924a383843b24655090721c6ba4683ab5661f,
  0xbcfb558fb091228cab9518b911235eb265146d553af4aa91e1c8f28ca0e25ed342c8f25a3ca3285ab4a70de539fd7a509f41fd2f0fa4855d2ceb2a6a46755689,
  0xa4695cb46d58c1c968da83a9251a5e65a44574cb486b258a1d5ad507319e47d95721d46d2244656289a440be75245a69383c9d69ad72e491a9a4c5225cc1d5a4,
  0x1d44517412c45194e648984398ba21cca7b1493464e06d3a88a731748e1d4f72d0bb43286bea5b2307b3a8398be439d6474d2325995d28ccb4bc484ac
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 85
      (br 148
       (chk 7 4 3 2 4 12 (p512 [
  0xe7b0f73f98a48c7b3dd0e6b86d264c52170f9789948acc21d3d5994e53cd343e5e2b443e5e57c2cc56590f326262065d08a1da8634e5ead246cd50862c3df6a5,
  0x3a9f3540ca1899669aa3558a819b443c7562828b2cfb6a86ab4d03335435886690e61654fb26ea33dd3f2311b4ad6f15f476b8c5979f63eca794e68aaaad3361,
  0x13721ea
       ]) (by decide +kernel))
       (br 89
        (chk 7 4 2 2 5 12 (p512 [
  0x53347f44daa2a298a949962cbc499aa6490232c37a254a1b481439224c54727a8cd369e24c7da94873149119662d3cfe1dca73146295b1918a6a9032d3265f27,
  0x49aa0bf596282dc3e865ed431a2989ab5d21e6ad466b4f0b19190e3552b4d4c554e9e315ee7f0a52f69121e9b986ba48e061c432d4a58cdc5894b234b4c9668a,
  0x2629bb1665c2c2c5a2712166ab1430a446
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 18 (p512 [
  0xae04e6545492f4122509549d659f6a5938d58184c57ac50a75e9aafb12f9aa56908c581a74a250cc515ad513a28df6216cb3ec9e93b2789a94af4c92b6890289,
  0x960c222c9556d75a231456b4606151206be3fd3c62d0e4e18a265530cd8cc9276272f0994c4d1309027b53a943154a9a8fb5e8cb0f4d52f49bbec5ea26658ea6,
  0x65cdc32e6a1feef2706293c6f29eaf658d72f25e93b465632d4f0d562c3c316baa98c58795bb7cbc4bd968c90f4beee43d2d3266327898f7263134843146ac65,
  0x606354879ada44bc878598a6a9dc56e6a81cf497d4e6e4645569a98a1f4f0cd3569aa9d0c85cb485cde4e28c485961ec912ac3caf31449d5a629fdf629ecb1f6,
  0xe560c56692218a7997b2cf7346072329a8589898a770c534d4298d3e5e1aab7c646acb453c77af8ea97c3e8633469a3240cbe460d181a432f43c316b218b2f4c,
  0xd2862b2ad354adbdeba66d369229a4eb548ca267daf4464fb3c92f89ab4cc97acd3466a5ecf717a22673a89032f1ae7b98acd17a7b8c52f66a6a8c54d4f766cd,
  0xed7b311f60b12f4daad17c56b2da61ccad2a2bd2658a3ecd72f4a687dd46b2ad14298b16861f662af4c98c8aca32ad688ad062af6ca50cc5acd74356865e98ac,
  0x689cd4fa38c93569a1446b8ad3ee8eb1286254fb6a82b6db3566a64b2b4428b14da324b10d73caaaad3542666acb1aac519ad13d81ed2a2c4c95694d9bb5c56b,
  0x3ecd753d43568cb35d2a7919ad11966a903569a3550ad17ad732ce668a9c35565be94f354c913264ab4a1a6ea7a766a2c2
        ]) (by decide +kernel))
       )
      )
      (br 94
       (chk 9 4 2 2 5 17 (p512 [
  0xc49c81232a7294fa4a95a534204a58c9ae4a8fea714a67a6e6ba0e4647dc8ab6420f653932529f4ada8841cd74bc82a6ab493a0ea71ae5755b3525a66c4e62c9,
  0x27698c653893a32fb22e0f4d8796f1ae39a06519374a8d589c650f918b914ea999e33d37335aa23ca329cc53dbec7db031911b48cf6d715d1af277da329f9aa0,
  0x8933caec1da6244a6a047d9aa46e9aadd1c4ee9aa398a6ba4e3249c93c1c41d33a6b5c35632a7262c596847a6244a0e5cb4cc535c9e9ab199b8a7262c52e4575,
  0x484cd7d9213366a8984cc84b111295151246b22bd32589ec5353139a2c465f645c1d1356827a4f5120f31628631bcc51193d95345a4e7953c3c3e98a07ba6b5c,
  0xc95bec7d9ae3ecd74592624d6235d4d4648ccd53f37399211073eefa2c531b49658c94d4c4cf4fd744995e30a622bd622b4c54f9b427b6148a632d93b4c56cf6,
  0xbe6235c4c5ae992455a2b491314513e9315a456962654a8915a53520f4d5c986ba0de9aa453120ea520e35d62931235bd374c5ae9f8185665e4be6281a4695b5,
  0x79352326f4fc9c4798b4718a33c6f42cc5a395d3148598a3c9cccd9ba2c628c529a52c664e4d50b216955166ea305ccccd75885112a7dac4839f64bd07bdcc44,
  0xc50529cc9d1e46f4798a5
       ]) (by decide +kernel))
       (br 100
        (chk 8 5 2 2 5 15 (p512 [
  0x70a156c660e9d16251ccd4d415d741cd315699b438795d354cd0d328d5a7326b239b94d334a12b49d939193eccd0b13a942166a14cab4588b14655a66a560ea5,
  0xbe335670f131334f623d0f59c9df62cc4796624298c9d1939ab45bd6651b360e951231ecfe85923162909ed5a1ec9091651ac4af7d92b1ec931622b4952ea9f2,
  0xacb5c56e6f071f62f99e1a66aa3e0f4d90887a4e7b5ed2319a2cd4250e6253642d79aab4518f638838962b31324a4e2209627b29e97c8d5a2c448d6737073568,
  0xa0e651ae918835983fb0efb35d622cd272b5088b0fa1ab5d32cd1425359a8194d28d3d25e32b5d19262a8c1c3348b2cd327d94622c9941916ba4dd272cc96966,
  0x1070f299599f52d24440a4242d460aafb19e918b348c47916fbb2
        ]) (by decide +kernel))
        (br 82
         (br 80
          (chk 8 5 3 3 5 16 (p512 [
  0x9ccbaca7d5a197373ed9b3515e818af9e868cd46591622d22730fb40e6e6592f4892f1a33732d034f6563b31ac0a0648a569ed0c3f9f55a18b3766839a7d4f29,
  0x897942c66aa72f9592f49c93a44a8cad5e24e2112a4f4839a32f48e6e9f53b14a986d2667a2650349c22c3eeb35d1d95d2452ba1c2c54d962eb5968cbc368fb4,
  0xb12b70b162359fce6669133eccb938459cc334ca4b53395c2c66d0c659a72724e912a83fa4f5d336a20fe8c8aa4bce68b224aca469aad12341eba1b4e69388b4,
  0x479fc2bf3242c47926b12aaa224ecb41d233ecb3546575953469aea22c8f27ca3c2d43ae92f1ac
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 19 (p512 [
  0x3252fb9ac8c20f210fb58ac22c64f2d6747da75aa112cb162fb20e939434b4aab2c32d63492bc68a46a892fd0c1da643d4749d3d7dab69a1a2d33ec812466b19,
  0x8c2bd8a5312b04324f135d30a06cb0459850316296866c61a296ab69a079b4a0e3eab4cf2e427ebac59ba9da6669f626e0c530d7596d33ee8619acb09134596d,
  0x24ac4d10b195aa78956853a458a31468989314dad315a588725658a73ae8204b14852b85becc566897a0ed33ec7da0489cc4c4895d0a62b115ad193cb46a8af2,
  0x55594c1da651c98a16a893d69ca42b4f21e4fbb4d355920e66aa293d4ca3c8498a4214356cc4b965cd61e12a459225888b162731fc7607a9fa1ab53d68cdc578,
  0xe66604cd46e6a27c4495a8ba18a6dbccb27ca39398a02bae827e761b54ce693ab4c51723153153445ab65e0c35d29f0321c5895b274fb2c56596959035769a1e,
  0x5646868d92b3160e2cc3fb34c529a6747f6698a350fe5397262a764e2b4c0cd4cd162336923366a5853dae9914c4cd4ac3c4c54d1a9314aca34ec9e8efb28a54,
  0xc64e2566596229d2b0cb2f49c7610fc6aba93d5591a1ab53d688bca7b5909365a7aaddf4589ab0f0f224f33aad343caaa95ca60ed31a6a498a9a8914c490ad35,
  0x5315a4a9564ecb2e449c73488c2c50b92ccaf3d8af4893f0b08f9da665a6564d533878af2569eb140924356c7b22caf3c96932ab65e2c55115356d34a695a58c,
  0x15a29c
          ]) (by decide +kernel))
         )
         (br 76
          (chk 8 4 3 2 5 15 (p512 [
  0x95aa3ec6b98a7db4cb49f639a1ab42d232b54879f743568d5575034ea9e6206539ab59e21e6babc1ab312859634daead13efb91857b2c87a46a128e53bed6735,
  0x3d3ab12162b5a64dcc534d421f6b321e7d8451e8578e691b4cb340d42ad216cd369021b56d4f4a121ecd2c41e66258ab52b291a67d90f35442ce6226fb21f691,
  0xba4bcb333e4e5744593ead292fb43daa4dcb2cac4ae92fb0db0f6686a99a142ad3360e20ead2ed6466d1c66a4e422b2d35941f6732bdaa41994a14a92124e66c,
  0x41a8e614957d8af22c62c3cfb91ab4a304ac1da64188311338a43551232d12a3e8cb909955a32d5ea710e49c791f6872be1eb3083dbd4342e921aea3a272333e,
  0x1233ea5ad3037b2da6
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 18 (p512 [
  0x8ab5aa668a113d590f2d52741cd0348d421b59ad12da538a1355f60e66b922ad6982ce6e9d9a35924c3cdd495abe175d1a650a556219e2cccf48e56a120d0329,
  0x4691b08839b5552d335526a224e539124e94662c5039abca3ae83ddbd030c2791a6a156898aaa554fb5d1663c95e81a74a88a7254e6818c2556620fb43a07694,
  0xfb15a879a60618c9224dcfeb128df68353b54114b97d885c3d234f841ab49513ed31671914666b029884e9464ab3566fb6a8eb350af43cfb276449074b50f3ee,
  0xca9a1efb44e86835683db2c28e164a89d254fe334951e46528cfa21e9528d0efb10319687274af8c90fa1a0d6607d2bc9165ac45186558832922b128ece2c626,
  0x1459474715e2bc8b6588b28df613e45b4e1f230d33d93e5bc96a8a98d7451cadf626290a7c9121d966f1969b9f63de7612b23486320e6d3247193f9195468e48,
  0xecd29e8c89327d0f09369a54658386993e7d466462aa96b4e620f6489070f0ba91b4d5e44883ac483ad241cf21629dc1cca22ca699efb44ccb25d643caba6993,
  0xb4fb286474d10f4dd6635cfb9890f3ee4643ccf14287d361659442d95228a1c8ecb2b5b54d0cfa394d9bbecfe54c555a3654dd4d0f6989074c4b33fbec65c3e4,
  0x5d1cc4f698fba1c8c508792860e4a8479226b9ec67a84254e693cb49793aa2a5a14ed3a4879286ba4bac84525469b5cb3bee8e11445aaa4f9554ab4caec3caec,
  0x34c3ed9f0b08b33da72f24e3fa76244bccb4a1679747d8fb49d9e6bab7471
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
private theorem m0_sub_11 : ClosedState 218 (0x40000002001008000000000000000000000000, 0x2000000000000000004440155ffe002280000000000000000000000) :=
  (br 140
   (chk 9 4 2 2 5 18 (p512 [
  0x948f26e459f6912057a2f55143cab54c5ca79a253d5259a722cc346df69898732aaa9a9f1329d464ed45a5cd4306de5a69e35ce62954ba896f14b139dcad8b11,
  0x9e53e629f1a653e9ab4a62bd1f644d5f1fd2727d0f68aac98937a598253edf33226558a5a887a53c53a350f34c4f0f498ac69f262ab9c8ab2ef4b60e4e15a3da,
  0xa96457dd4e8a2951314689bee6a45c8b0aa4891e52a261ed9e08a7313d4efb4a88b2cc22df6cb0d146a5468cdc3ece627a4e34527a7a9c4f5fe24ea56889ccf6,
  0x491304b156bec9a88ad75ea5c2094728ed742cad9883d912730f2478f72a52744b5c5393e85a56899074f6aa9bab54a11ead35d1313ea5266a79ee4ec8b12e54,
  0xa8e27a8995afb35d7a5953115ab0af58b27071659026096263495ab5f62eaa4ac456a5ecb1f6658cb52c1f4a41c83cbe4e3ed664eca294a9a89a994c6469aa4d,
  0xea394d183356baf4d115a9a92f4d582226a568b1460a842d2a568856becd72c2c514d53e1ea39ae5858a735ed7450cb397b064be0e54c979f65f4c9598cccfb2,
  0x17b11358bec55a76578ad6344a9bd16418ab1ed0e2952620512cb0a56591a679f62c4ce8f1aaa693d2930f55d4
   ]) (by decide +kernel))
   (br 152
    (br 136
     (chk 9 5 2 2 5 17 (p512 [
  0xfa16c2a6ea52974527ab5a9e2bca5ae9ae93d54575272ae171320e89aa55a14aa9a8b431ae8baa74728652e8a52ccd4e25691d2ca9217132a685a9aa3ce58abd,
  0x8b0f0751ee951523cd648d18a4a9168726e836baad3ecd10b244ce234f623532286aaa3489c2eba1667251d59939131ed5938852cf50b227272a51211b3d49c4,
  0xa66d7a789eccd4349ebf531162959644e16254266d154a9420d5acf7d96b648468f6c1aa658b441ad2a42d5b415586baa47162cfe8a25454a8a5292a970f6659,
  0x3559d4959967dabaa534445956529223a93a99858991967554d955a14154d2b4fdae1533f89aad0f62858a34afa0e5969ea92267da0eaf227270c93ed5e2f67b,
  0xe234a914a8799f859dabd2a33c712a441e1654b2441cea991a25752b2573f858972c52343e4ea518b4de0e264255f64c9d4e21fd0734452b2e4e1076490e35d1,
  0xb9968f469320f66524c41926d70aa3a9264cb2c14ad114c6891acb35aac324de87a569f83cada48b24973f917504650ea32a455220ec938acc4c90b43cb333e0,
  0x4d2334e574b1336b907be82652b899d556a91575de2e4acbee5d830d74ed5257cfda61ef5342c57c4d2b1d557391530f0f6458ee8792e478659645141cb10599,
  0x5f468aac5195e91c4c2ae7e4
     ]) (by decide +kernel))
     (chk 8 4 2 2 5 15 (p512 [
  0xa42cd744d3d568fa35d4e14e85bec2c52ad7469074fd0f35571b688793739c4d07628ad1ae62862a64d529ecb1351cd48ab43d8a6494752cf64e06a90a559abd,
  0x991d48d4ab5e8224e85a262855a9962b342ccadae96293848d5aa98e2b17d84ab5c5753751e1e2c5af0b0a12cccb879ae3ee474330aaaa0e292fbc1c9d9b4d2c,
  0x50ecb1393b54689321c4890a589a86ad10f4fdf641e86b36a9232342ad0b2b52ad764809556d1ccb48df683b541d6ca83b264e254d512a6a927a394791bec08a,
  0x7d9469096665844d3258b2ca1acc2aca1d962651a16c5226ad0fb56a162ff1342ca3628489bcb298a56ab76b19d967324683a5eba216fb153526fa5ad5555d53,
  0x34d0f1a655a1e28a348997f57cff4c9ccb5a568b887a7e9989c9c
     ]) (by decide +kernel))
    )
    (br 144
     (chk 9 4 2 2 5 16 (p512 [
  0x71568596242d4ad710b35ede69cec9ba7e4faa488a0a414972cc84d7cb7a128f2b284905446fe9f8389d9535f0fe89a764fc2d439f8ab105b6aa5519bb35a32b,
  0x35435054223469b5c295592a5ae7fab4534a56b9f642eca05291a95a1aa3855967acd888b332c9f96f3de16d72a419afb54a162de976ba860a137306ee731a69,
  0xa19ae27e3ed519e95345085dbd3d545f6aed555abd88c4c85869b54cd6168234c6499b419e84baba8b44c6ba261fe9bb5cfb295454b9aabd28e50686cd569472,
  0x68a2e32b2950686216ad3466a32d4942d356a90b1ae4fcd552686ad4d53d5e89b87f9eab483b449aa46849651953750da29ecfca8a6a83b3c4fd094f55a68acc,
  0xd5d2667f94a972ba57cffb7d247db34a1a17115688d0b68e2ad35e8646c44d59e8d7182ad15a6bac25067a973346b9fe5f55d1ae973367b111af055ec1c5555a,
  0x66983fbfd2f35c599af5f42c14eff285f64fd236b8d759a54524971629597a7e29a54a945494252a6454a7d9ad1828a194b50cb0d7d5250d664fe16cd88838d0,
  0xdd3f14b09a4961534588a9cd532ad526aa2673f505519eb34a19ae0d79ed143fe8aacd544a94ea556888cdc43d376994f3d14e9ed261282af452450ac4b33568,
  0x7f15d84cd4d754429e669187faa54b9f9519bd2432e2226a8f68909222d18793329427a6509109ad9435fd3f3f88f99b466e544a9c
     ]) (by decide +kernel))
     (br 149
      (br 104
       (chk 9 4 2 2 4 17 (p512 [
  0xb55911222a4c15622ad23564b124ea0c1482aee91c469e2a4b31af11093c445f48e0ab10b348d9a379aeab2b23162242da71bd4948e0aa59f8b312e54a859f13,
  0x9e35da654c8e0ab10a109734942cd528cd2366a2642ae169392ea533ea6a97350990fe4faad9a29b594f676c588ab43060a4b8a4c153220a7322c2933782ddd5,
  0x335118587f1bd4b3f93aac38824f3732d1f112854aa286689fcec8b34e228d059b3495888fa84c9c08f29d0245a34d388a92a5088db47d5259aa90cda0c2c9f9,
  0xa13369f056b8c50b3668cda6c4435e231b9b9371335e5832cd9a52d3c8296bb2a832342e7e05996cfe4fb34c504de0a4fdbd5f84ddc12e4fb36234d11166942,
  0x229e82c110913d4ab39dc149ba921fd42cd091d252742d9a9d87da949f53d271f68396623c9927d2f6d12a5bca393f6d6694782cee22a90599fc9f66853d9b11,
  0x175117590739e946a5849c73aca8d3d9dc44459321ae296db1114a91a3651a2c8d846c9e12a16090b49cc55991149c2c2bba7d3f93848c3dddedf794f62
       ]) (by decide +kernel))
       (br 137
        (chk 8 5 3 3 4 15 (p512 [
  0xbe2245cfd56c519a838bd41ccb4b935508a56283fa7ecd14260b14d7559070e693942c511683a5d1a35d514f46ba7acd146c51233fd8a6b85ed553d9faae22ad,
  0x7aa78af53ce62bd9a8b14e1b683498290748c60a9460a6452a8309509515045294f91ab6af24e445055de9e1e55e294af3989922d9a7f28288bfca08a3848ff1,
  0x42a0cf49a8ab41485cfc93d3c9a99a93a869245d419ec25112ba66853dbe222356507e7fb049d99b415c4a091a60911574c19d99a5c511305076d4f41835d5ae,
  0xa09af0732c65cd4a92a6a08cb9a90742d52a11
        ]) (by decide +kernel))
        (br 101
         (chk 7 3 2 1 4 12 (p512 [
  0x2a1225caf66c8d321e45690562aab114253e1119ec150958885b34315a70913362869a9c9991a170552844533054249da2282a5c0ce12a114a6aa2282a9e4f07,
  0x7142b10a5534b34f49527e9ea5d9b1129a52839a72c11c6220c525edf112867aa4c1451da6335474f4ff9f93d4e69723109579228b8d30c5829a71128435caf8,
  0xcd27a66a6b2
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 17 (p512 [
  0xbd5454a6a528a54d4528993ed37b2e45596bb3449e6e558ffa594e13252bed2341d9ac50e6628c5a88838e2950b2c566869a94730991c52acd19ac59dcf622ad,
  0x14cd8386084acfd079dd64cd146324a541d9aa120ea49555259a6b9495eac64e41cc51467b9623dc7ba8cb139d74469a65257a9709f50962cd9193520eac9626,
  0x8fb2a52ad7ac8bbcde7b3b0a52cd56042ab388fb2366e4dd0641d1ecd15641a0e585529ca4e14a4cb34a924e84a7707bf84599ad741e6f3f88b143999a598d53,
  0xa723fe96711fe8310784884c9ca96bcdc7f8fb1525ed647fcf5475120a6b851a949ec14d326e739ca968b1fe6ba728385a6ae84adac148d4741e0a2de9cbec51,
  0xb27475099146d760c153520ea550c9c6ba0ead9693dd050a235d073def2388d741d5b51d74e635c7daacb341d9b23848b33ed2324e34a34265ae59aac54927ac,
  0xc5af499184f866d8533371569d94341858ab2842bed6585419f966529ae0a54ab056118255a8cd714707ac941668378ff539662f55e2df594f469a9d3efb9d90,
  0xe42daa6ba0b4927611d425859a44a2f3d59c244fe6e48d4e35c2aa8d6b8e2bda186991ad744c4430466c9c7fdae824de725354114a4fb05ae13fb0ceccd19a5,
  0xaea10489d446a85ae7dc8d0b272698d32ccfb91cf422676a4a462c4ab13a52c1523509610794fd275e99a15658b3543491a61924fd4266a555593cf5ae6449aa,
  0x15b1af3922ca919e599
         ]) (by decide +kernel))
        )
       )
      )
      (br 155
       (br 107
        (chk 7 7 4 4 4 13 (p512 [
  0xf66c5c24d0552882a94b12f58214b055989e97a6293d5fe0aa547969314bd163524c9a8c165e296a4c156d424a9a232724ea90fbb2d0cb78ab3ee2282cd67f13,
  0x515927f39414a1dbd8a344ab254478fe9f93f9aa959a13fc4adac55467b111a2146558de4fdad4384c9c4f50b8489ea5ca933622bd2fea4c6c5393f548a95e87,
  0x305a30
        ]) (by decide +kernel))
        (br 136
         (chk 8 5 3 3 5 16 (p512 [
  0x64bca9ec2a4442cbaa7897577d8b8a87652cb6145e261a49f57e7b3f12e6799226448a94cf7d93f356693534ca312f092a493a2f072aaa8a0e9e8ab62c4d7aad,
  0x560a5c487b3f41e9639b162652e76057d573f5dd4a83b1455d459b3d14f44d3f27cd32ae9619713939135488f10659ac6294a9a791efb0fb629531718a294a7e,
  0x87554171344ca5ea2d4a48ce4a916610babaac9141cb37d8a52cc55d56a7a2e9ade626cd0fb2556683c24212cd21c392f55669c9e7ec50bd4b8295f627e439a5,
  0xd67579f843edb475bd3350c54967072dea1c4d2ecd21643c1fe9ea566a72a5852b354b9a81fd66a55362e22e8d5dc1bea66598254eee2aed34f1668f898d3838,
  0x44c51df7351673f0ab2c48f7d94742d1359a0e0ab2cd4a10f615e562651f63e
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0x56a119e97b46deab97d14a2954b54d0bbeb44c9a887da84286ea67b45521a250b3e6a183978d542d6777629919fc4c2ac62a6a23a34b189c3ca698589c6e9305,
  0x12fb085a72a5c9df68787da97395b56589b1442cc189a1e1432741d0f94b467e4251b179a7c4c59a16679429f94f27e67aa4ab1569f46df6d19a832c4a562b99,
  0xd449567985544cf54c4c9d8a733e2684c3c2a60e5998f4ed6bb096b2129dacb7957d822df09a6c9da24ecb1a1e3459ea7860aa2c521ea8b449eb3f0b13a985ae,
  0x90ec19392758d4f33485beec244c49e9eb0a8eb8ca4899f751b68a5159659852b37762aa3130bbc264e9caa2fb9e85999b3b4245deb223551a796353d5797846,
  0xd530759f99a23e270b16b55e526aaa73b0d1216c1898fbb5aaf3562c9c9e93d10b89a7afb5687349c7dd858abd1912b2c2d4485aa2c1898b8aa2a52cc44d5152,
  0xb53f89aaed19ab34244ea0fb5262761292b156850bed0734420d49b094268aa685acc195a22aaa4992adb8ac465946535357daad9a5dcd532c9f16f58ca57dcf,
  0x1efa41c8b9a6c13a8c2cd4fb41c859a241c294df0f42e522b55b9ad74e6c52aa689662c4a1346263254d1a27baaf5329a94cfca6d2686af883a7e59ca58a3ec2,
  0x11312258858c3d0745d2ead0a5689223ec994
         ]) (by decide +kernel))
        )
       )
       (br 158
        (br 136
         (chk 8 5 3 3 4 15 (p512 [
  0xf2d6acaac44d5687a0eb303792a46956fb52d4c246ab2644a902cb156837d81ad895595aa541e263ed0759cfd8a5b48d316be2acb31f7530229fe2ead576a2cd,
  0x988d2469f94a83b5e721a62960ead14a449434ab5d2ebd089c8ccf2cf0a13e953448d528d72cc8989544e0e38ab491aae89b467e32cd127efba985691a4cbed0,
  0xab1232ae2e4f11a3d1826885948ada41c9e2ad0729c5593cda1eb5e723ecc139b14a2922528fba9846b5c4ee0e7daaaadae88912a38ab4a7314389236b98b133,
  0x13f68a268d5442ae2657855c4d07be855c4ea22ccc141c7a1fefba9a7e0a745bed51414991579fa46
         ]) (by decide +kernel))
         (chk 9 5 2 2 7 18 (p512 [
  0x53234244e4ca6a922a17da0e0d5bec9c9ca93132270762abeb39f89127f612a71b2770912f5ad1a544879cd4b6294f13291a845894bbbb0b51939279fc4da305,
  0x9658914258a14e84a34b127d4b275085516c8f0a1c8ae21e959083c882ddb49584a26fb23d07938a4c4e96c50b5a0d6d939a63ed4b27284b162683b5c272b8b,
  0xc521f5f0a52acc156d1a35cff41d8a0dac557c489aa5298aafd26462268d879cc6a94a972461ab4f23caf27df61af079d84135d564a541274d507355e727d5b5,
  0xc2965ea992f59d4541a4c4c3696b1cc4f53ab622d3b9486f52c1f48d4cd46265c44ee47515061e35c35e46cb3ec89d6e7307628a535429d4a48a34aca0e245ae,
  0x465c3e26304ff49c4ec9dc9d4f51ebb2313ed4c2494ae27f94f45a825061e306762dea5c9d0f4ec48d0fbbd3d2f2d75ba895b5ad7121e97b0497acd4ba99234b,
  0x394852c1d9232c4cbecc52c682cd24e32559569595ad91305f6594551fe2644e8a192ad24481528fb24eb1d058abd0996b966167278794929c305239dc9df658,
  0x2a9229507ae8a514b5d5261e731417d956898a130460d2517161aea7e7dca53223c60a76689435952c9c0fb3464f59528aed85172c44c8d162afa0e55750d4b1,
  0x83a830f12f5
         ]) (by decide +kernel))
        )
        (br 161
         (chk 9 5 3 3 6 15 (p512 [
  0xf220da33f10b9facd5623422ccd46a945bd83b2aae471318289c1d8a4fd23216a8962a5bec3dd3f839626b88591a9720cab89d542ab3f48e267b91383b157b11,
  0xfe8384f89a94c1a964fe2659cd49f93f7d8fb83d15a213367d573f15e43c87d4d3f1974d55834abd1aa548c9fd2c6086895a48a2d4f3fca752893b04a2a1253e,
  0xc59f84094a344c52d992aba98a0bed131a347a4c9ca2a6a4d545559626794a42c972acc92541064cbee7f655147ba9e4fcf715cd6262ac9f1328995d83d94878,
  0x57a94c4d5a2b4b2c1d2912f1f8b149c4d424d455963130e29a9f72368a5c7d9ae4bd1362aaa295a2162d1b2862b368e2c44bec6345074beca94b34bd0bd8999a,
  0x42956d2b54f62aab351a365292314ad6a99b41ae8314adb8d25610c5559262daad524e75d3357b130b16b871669aa5c494ae266a0e48e92b14bc58923294c94d,
  0xd91a53071967d94918287cd4d125eab6290f4bc528fcc90c9b29ab3f1a2a0cd44be8256cf79ad241fe5e6b8d15066a295239f90f4fe92ab6687dd8460a46c552,
  0xd115e55a95413545795699161524feada8f232f4a49426894934646b14a45295aaa846b3692688832ce7e5344bccd628c550941a49a35
         ]) (by decide +kernel))
         (br 137
          (br 104
           (chk 9 5 3 3 6 18 (p512 [
  0xcb3a4ca472f2b6266daa4ac33f0b388a9284a944c96f2a6234566ac40d27bcd5595154a6796224e9ad3c598992cc83b0cfc7d82aed2a08bc7ddb69ec533e22ad,
  0x6ab790b2955741535b0c467eab14a28c975094e7d911548fb284a359b3ca2b3a22e220cea1153116754a444939c4672dacec2d2a5f50f0853220f4f24f0f292b,
  0xb329323142a92fa235356b966972a6414c5a4a8b09979534bcaca6b410974ad2448e9eac95ba4c261e33460a82a492725cb649e8a43d49564a154c145497993a,
  0x4e485a0b11668a31669192ecd0de3f9299d821a8c150f54a94889454e54993a96615092d291a12cd2baa9ad291891b36224d61327a79573346d49c42d4a3698a,
  0xaa4a11228d996a71221eaccb0a9e41c9766c444d5296087dd3e2213d2f11a9332c8b24e07f9793d5349cde24542b324e3491aa725e878fe97828a4d8494a6b09,
  0x8d254314fb3788d20d2e49
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 16 (p512 [
  0x894585becb78194696222cab85935a8d5485a7e35d2a21693a9f3fb29412a68a5a4aecfccf9a8d747b344d54a5e8a9da5564fd3527ea5aaca7a8b23aab1622ad,
  0xc9352251a4ec50b34122fb6ac9cd7b083367ea29430b3153524e55b06aa5844c99a6ad046aa9466ac442e8260cd6922930b4d42954931616911aeb15e93f48ca,
  0x22d665b6d2506460e2c8d94b2a6a93d54c19f8c12ab2346d3ca29324fcffb987fb04b3b69414e56d16f4e6f33f141b6d4caaada5296735a7a2557111416a8314,
  0x27f61aac24538379a48da78b7d550b44853db1a9db60a145aaa0b3f91853a9e6514c59a241c4b3a9af3051228594e8d4c94120f6d27e91d557a3049f9ff55163,
  0x2448c14ca86da354659ae5e89750c2ca78c12b297d3eba5cd2f53e4e5059ac524e9795b4bc9742d27a08d0dbc9760cd69225253c4f49cd8cd582c50c5aca6b49,
  0x8a834f6295948c7da8241ca154accd725e25e65ada16c59fd2449c9de45827b89a9cccdad8911859ab05072b297a0f3f20ea7a7f5d0899aa7f6f33420a46c9d8,
  0xbc3eccaab4692f25f5b33e6a2b72f85885ac52e14e55b2cfb5494f25f7150420e65a835d97aa70b1711432942d96505f6a94a971544adc8d4115e15eb4cbc53a,
  0xd47fafa9ad45695654120e5c59a3e90f4bd7d4d6a2aca835b13b4d582304ada6b4125f51a7885d055153c16682a8a360e54cff42e7f6d1ae4bd9a20f4b20e67a,
  0x4
           ]) (by decide +kernel))
          )
          (br 131
           (chk 9 4 2 2 6 16 (p512 [
  0xb3f1ae24529344af5e4fb2cc166cd2946b8a558a36a2a1166252cd509a2a991850aa61e282d5162cd17a22ccb1ce4687b4ca0853f0668d354132ec6bdc9e1349,
  0x4d6d29693c147b8b366a130f19a3149f889a6848cb4464ed115233465c458aada78d143c62b34d7087b159b09ad8c529a2cb63acc9c1a9061394abed0f62c46a,
  0xa914182c9e223ee1243e724450f41488a7cb32a4996689513b2cc533d895abb344b8b1668b36bc1466c24848c55999a5488899b0558c9da24449519b3319aa13,
  0x646d743c9ca52cd628344c553da72f4ee12aad6c3fe964a9a235c2b4bd2bd8a23d61548c53fd41c1becc9a78c52ba66d3c34466b151b5b84c5c5644ad064e1f6,
  0x4cf59b4452a769994e949395461eb68cd848bca9a4be4e4edaf050a526622cd0a58299ab36884a98ad156d3c66abe93992116f788d544a59aa0854646d76082f,
  0x19f9dce4ff2d67fd054d52c5794a52d2f5393b87d442772f3de83092762474b505828499a888c520a7da9
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 17 (p512 [
  0xab3c9ccfc5458a53a8a6694f3354268aa646859752f4a0b149aab6a392f2306ad1c3362af25e973b786adccd11472d8d529aab2f6c76f668d5284d158c9e1349,
  0x64b135ca79fea5a1e15e6bd650f1af391ff4b9f93f9ab162355135a696667850bfe960a17fb3d523fc56c8fc8ac2a8d3e72133a887b66999508c54abfd4728e9,
  0x510da919125991a6797aa988ab412a9ac9d8a57426b0f49d4ad126a81668a520431440b364f3f1aa48eeb5d5196f575234fd2724f7133493b456219f474fc54d,
  0xaa288c8e7632c9546c4fd35b2860c153e4fd630993b444d59a4a9622ba9fb16464fd352826ab34b1938d10cd8bd2cb79cc2973f534cf6697a51cd44d59aa5abb,
  0x3799f8a929a59adacd28d4b9ac445ed9a335ae678cd0cd9ac251191882b5e3616d2cb35559625dd52cd8b82ad4a5984fe6aab2c612cd8796d4d45498b0f26a54,
  0xd3f13f51eba9a8918b6c14506c6cdb7cfd359393587c25172ee609662cacdb08bbb3459db56152e2e1576f5942659a51aa48bd2c18999ae64cd4abdaacb366a7,
  0x15d49d7919a7fc6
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
private theorem m0_sub_12 : ClosedState 218 (0x2001008000000000000000000000000, 0x2000000000000000044440155ffe002280000000000000000000000) :=
  (br 154
   (br 140
    (br 106
     (chk 5 4 2 2 5 8 0x2f4a5304418e64be836f40c4855a2acb381b2c58e2651bec1a8eea9859d8e5e7d94697 (by decide +kernel))
     (br 94
      (chk 8 4 2 1 5 17 (p512 [
  0xcae95a1945691ea69adae628953150346c8d90346e833d88cc4678559319bab42bcca56b0612a58cf59cbe91697d05098d8c528f1b9c9233ecb9909313061f13,
  0xf73ee9b1148d8b4521291a062048921323444cdd358a56d2b7d9233ecd79995d3161f4f14b8794d2b4918490982860c151b4cd216b8a79f74d2b691c150962ce,
  0x9528ffa68ff4254191b14c2a965495b91a86b2a5614b2a636ff35e8e5348d27c90b1256c261e27e2efb14ea0916a68aea9d2382a425361248d651534745df60,
  0x181554711122131b42cc65b6ab6914e9e88f84d3432832c2497cced2a6a5c2e54e2baa713f3388a2ea533615b8118e13230ff445
      ]) (by decide +kernel))
      (br 98
       (chk 9 5 2 2 6 20 (p512 [
  0x18a0d6d2382851a1665d74307133d529232242ed0c43c5c225a650a955b0910f539a21a33d8494b424a961d658dcec81a2e8586757f575ee4aa350384d166e9f,
  0xbead1aec108d4f430942adba982a50f76ba9e959968191b3dc9553c46622ae5ca9642d4b3129b4f05ca845fa7c1403c43d9d0f1824c49261ae8ab2e4e6254a38,
  0x29d032955a2b5034ec8e123dd1b42c4693aa7996c1216a50f7a6ab4919a24491e5754a81c268a48ca2a9e274ad3033d84a36ff212536970f9d83097250d7429c,
  0x6554f67141b3942f7a5a06ff53d3314b7f97299971a7cbe0a15bae9b53d09d0e5ae8d02ed0eba9e87db4465dbeb6c2865b057181a9452a068916f28268d751a,
  0x50a14b4d48cbeabb139c88d1267bb0a81966a6e3422e59c4efaa694f3914a5a4baad1833302bc5160c4ede8194b09a2aac8b8b92246594ec115a9ea95fe4e69e,
  0x4425ed152d8cf70add8d8291a36bb0912654c6c2254b0f898ad274c110baeb1a1aea19a250d755a575828d152569034e9535354a40c7346c466230459a9a6b9a,
  0xba7689895a16d74eca7d1623391032066727b112b54a14a8dd2d336b8ba9742b4d25558250a945754e20d825056fad853941aecde468d08d4158303848286de3,
  0x5b111319e9312a74dbaad25f53d6145d2628bab4c184c3c97860a340d05160ae26d276124f5ae2130f9dabb3308d42cfba68d11753051b6f40e134512b58cfb6,
  0x9e92f4f48d2846888b69ee2b9a163ec8d349039e8d155f3b430246ba8db8971344d31756837b053b092063ee3646d03b494b46c9d1034c6968d9a67ddd67a3ed,
  0xb31fea722c689f6345531b29a60c0c28492c498217421c39b4a62c10c123d4629ca149931174c11cd168dae846b04d11a45d
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 19 (p512 [
  0x4b2cfb25c41b3c89ae5429d1034254a7d8a1524af1b43d142409567da569a4bc911164857284a94cf3ed3a3ecb906d8da0684a946b881678b95291b97a767ab3,
  0x7c7f952a7b3d72246a6b5c65abc7da44919825c8d72e4fb2a4aa35d0a9f152cf388872e42aca97fbed2a1115c922a51b4c933c659f6a90cf5ca5d1e29cab4248,
  0x2949784b2cfb4ee673d212609161a446abca93054e32cd70bb094186094ad74890353d094ccfb4449188d252fb4f4cb0aa468ce5f29dfe0aad7978cb9b88d41a,
  0x50a36429922374b1a309529238190932caf87ba1250b2cdaa50a56b91b4267635ccb89a35822269dc2449c6d5e46d0323684909afa9440d1a4254a426ba9f5c8,
  0xea1548a121235aaa9090629ccb14313979099bb444bbec285ee84b5d568d05d14e35d16a1529413ec52b5d135587d93e52bfd135496d15249a4281a668d5ca14,
  0x314ab93ecaf172bda37136784192eb90a15c91e28c30946a52f92e57646d715b7fbec25d7257a0699b2c67a4681a9d3e15efb20c3ed72899247da6f3b2ba28d9,
  0x4a348ab7d9526d4ad34688cb44d2a0e64ab2d5e4a46bcbd4f0d7b7d7ca6d25335c8d73ec4b8f299ae54e1aec12e43dce681b2c89a5248a069c9095c94e935088,
  0x35c4794e7b42c6ba26a11fe142a51a5969517248942344b9a495e32d0935cda2baa723c4ed1e45b2c7fbec7d9a2a11
       ]) (by decide +kernel))
      )
     )
    )
    (br 137
     (br 106
      (chk 7 4 3 2 4 15 (p512 [
  0x3270a3c3d7b4fd23224cf0896690eaeace62408a388759cc6825cd814dd2753beca08878d721316aabc8ad1295055a95912ab98b2c678cb66ade25eab3ee4f49,
  0xa52449183892b231164ad1aa521e6243d2221e8229e4acb651aad0b27d742baad98898d764618155a4731a09cc98a824482da5653aad23468f
      ]) (by decide +kernel))
      (br 94
       (chk 7 3 2 2 4 12 (p512 [
  0x355b0987ae46b90f6292a45c55912649aca1ced5a48d82615175c8a9d8d451f75d2829b98a5cc9d1b88cc47d85853d44bed419f98256cfb216a9cc498ae61321,
  0xee0afb23618556879799192f56d3f2464fea653e5f5160541828fb2126d29622c511a84a4e49c84a4c9593f93a5c45a22a58284bc8da4c264627f412448f11e2,
  0x26ea0cfc60a8215b23a4c2484a82426930511a9e88949d23848918
       ]) (by decide +kernel))
       (br 144
        (chk 6 3 2 1 5 11 (p512 [
  0x2bc29441aada264ac33f10b5055acf2e44fcd732e7a35e621c566688a52624b96668a1e95132a15594314344a2f4113c9fd4d5a2b57309
        ]) (by decide +kernel))
        (br 86
         (chk 7 4 3 2 4 12 (p512 [
  0xc94a632a6b7a165bd2343e5eab1924bedb3fa1b349fa9e42682505924fd857da3614a54c6c3999a1aca742e4e1672718545e4f3f3fe827d9ee3fc878daad8b11,
  0x74894c92f45d5352c9c5a54a9fa1e9185154b5d20c4c52935cb6a2aae865c55d49c55d062e8d0fb2ae1632491a1e64cbede284c912e64d05238b8c1a9422c834,
  0x5766221d661cd129907397a1e9193d6750f48cfb556baa513148d2f2
         ]) (by decide +kernel))
         (br 136
          (chk 8 4 2 2 4 13 (p512 [
  0xfa9e8bdf43aa6234484a63173fefb413ec8da1242443cdcfb1e90915d069d22e95a373d44aac46a8e9585067eab2e59a4dc66a7e20d730593a5c27b3f6ba0ac9,
  0x5a91c4b3958c2d3d3f14a18ac1469374ec9c7fa7294c6da252c9512b3495e9d1a33718a0754a98b412467ecd988cd2cc3dd1b62b048d9f62359a98a0b3f9e89,
  0x731b45c2cc9fad2a58db144f58a6899a368d130b3da08af1b51a15e7f92b693044f6373f18a14ec52a5a2b08bacfd728d52866ae4d167c143053a2873f3069e3,
  0x51d3f27a68966679
          ]) (by decide +kernel))
          (br 130
           (chk 9 5 3 3 5 17 (p512 [
  0x3c6f49c47a9ea21a2c184a9468b3c2bccb6092e1a32743c60c24855299e934692f20457909418e68d29284a95722f6a7db4bdda47d8b33fda24bd8b515667f3d,
  0x8a48f035123643d095298b49978c52746293ab325c21caf6289d1fcc55992eab13acfa08af15ec125c35a9e398911cda2265964bc9798b0f9192eab2c268a925,
  0x52a1267a4c4caa4948a74995206d25ce2ab2de99848d13161f5d4a949344a72bc57ade6693a83040982c5aea95728d29695a3651d1bad862ad2c133d5b1a249d,
  0x1a2cf2ba578d72728799d5648d96a516d528c532c6d212a555a4d423ec4b9262154241b455554855d749b93aa5152971a2cf5390f0e3852de84a7e8d99c49d49,
  0xd099fb445193214a4b9827708760a0d563448f08b0ba5789339c25825bccd4be460bad13ed3952aac60a658a30491ec484ab64be464267f6f16d6099a1564699,
  0xb2ba6690b52c9e56c5246adaa629f2f5058b4911e1d50649893246751f643927614e94ab912265916508a921697aaca152852c25274b94991885e14ff12f4143,
  0x46c9ccfd2312791b2c529a928497a83794e894ab69fd4ca548cadaa29ccbe9e30497dec6694b1
           ]) (by decide +kernel))
           (chk 8 3 2 2 5 13 (p512 [
  0x5334911a4a8954ccc4266622e96619259cf42eaeaad9674fa08c6a347f3249194a62a6656a10c568aa2508cb29e97c8c1dd967d9b4974c9c55613d7517572cd,
  0x4e0490e9d4c891a5f5d2742253a993ed4b271423ecc92854a67895388288ce1d4defb12a98c8c50a1e7da9450b3ca094ac9578295a2628a52edd499236344ba2,
  0x322de554f791a8251aac55c3cfb27d7452a6226e7da967a2683ed16a51639795e48dee3fa1eab14a87b0247a4d1a730438e621c73418d6c146885a568d0c1489,
  0x1837955487db48794aaa9333d29e4c55591931388be9422edd455a46c15285594238a35
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 149
      (br 101
       (chk 6 3 2 1 4 13 (p512 [
  0xec14cd15a62a2e5aebf694c64f0913766a72998b94e55d5353d8292769c4469a5220a9d2b4abb36128ba732324e24eab84a46267112128599aa6c9d2382b44d5,
  0x315494bc6f1ee26ecd8b8264b39
       ]) (by decide +kernel))
       (br 136
        (chk 8 4 2 2 6 16 (p512 [
  0x8f6dbc8e36953467a36a6cf60a5b5374c44793f1b20a8dc9d9a1a68ddb4b99c90514e55d0b25c891fec1b68cdb0da4a39a682869c164e66d53a7d349eb3e66d1,
  0x8aa35389ec147d9a64164e99d34b30d35e93f315c8cd19a81a13512a2b2d5ca8a4e336d36f16666927a6d3d1b9bb5c52c9d558b3c9d1b5188dd5d4b5067a084a,
  0xad4c5fe3fe129bc6ca78a6b14a6ae53d7fccc99ce41c505a69821f6cd3155a57d056167a34c3fd2abd2be4fb366211b3d060dd4851eef2388d398b148912aad1,
  0x57ccfabcdccdaa2ff2ae27c5cb3c52da42a696
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 16 (p512 [
  0x82479fe67c9ca3a4f4b8dcf5a22d74953d0917984a924a6c24ee72c50bd84a7a9cae426509c4909979092ad3ea1252c58b3a29450b9c49835533612d13ee4705,
  0x271fd671b0a12bb37b78c13dd478dca5ae5e5a124e99c2c35d824b87b525695847142636948f749e176d0d78dad293b343fd59669534d18267846b04cf4f8ff2,
  0x370af85a13271478dca57214d54c9f7fa6f1b49c4f64e84acd421325ec2539156b32945c957182b9314b35ae13695345c8ee3fd494bd4a28e45bfd2f608af265,
  0x6257a15191866d2467db4bb7514666ab5f668ae44ba46988c55249bc8d315185542d9a24f4f33d66d528219c57d24b32a6368594d2829ca9b2729b37628a3bfd,
  0x851956c11276987353966a508f39ca66e2cdf613aa529f5b1ef3709528712418b3d749daaa5e59dbe46174fb08b25ca152ab47166b4419a50b164625d7519b23,
  0xb48d325be523dc93a5c59a2455cf7a4c8d9a13e64b04ab2929718b235ecdc67a6229c289666297152da4668a331938b3949372bf7b91bec20d8246d2742d5a9e,
  0xb9665053161424e624bd6d92cd1679898225d31a4ab62627bab5920eca732556bd15a45ca75e6ba554ab967496696b34b4909aa75ec8c246559a4914f846b04a,
  0x2247ba5e226f2d31324
        ]) (by decide +kernel))
       )
      )
      (br 125
       (br 106
        (chk 6 4 2 1 5 11 (p512 [
  0x18346d41091569414ab14568ad2ce46879512a285a8e87b06b332e4f311515058a4dd1b15acd9893131652a326e62a3656438922954c64f49
        ]) (by decide +kernel))
        (br 94
         (chk 7 3 2 2 3 15 (p512 [
  0x2cf4c0d269a18a519f8992b6622e4a52165ca8e9ecfe0b2716da599a9091b53537295214fe7b17146245414a9659895a545496287fa7e3f27aa792a9f82a2f23,
  0xfcdc4fd1453cc4a08a71b4a5bd94b5853f051125cc249baaa9e87fd54954dd3d9f89fd0c7fd569a14f3d13f4c61e999af432629ecde125657382c84ac891528c,
  0x33cf4a32a54b3344
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0x251b55b44cd93f33cab29d3ea9a844f86d297118d846eb327446122133f534b387b1652625653244ee9a35d32672a74319ea691a3fcaf505964fccf9bc46433d,
  0x353143ca084b8f6a0c1455b3466ab466b2468a961298d664e29aff2ba4fd4b265969b97b8db362e234a71cc2bd1b5099d591663992f49918aee048dab2715244,
  0xa4dd2142d0fa18999384caeac194a2e4ad8dd955342d0988cc444a7e598d782a6262452ab667a2498a8264d94cd97955a345b6cb116685da589907b84a83053,
  0x1729d9b8a0aaca94fcacc24c294a64ab44155f2128ba227f6891156cad224a1b0cdc4cda227e85a64c9106d14ce134310529a1244ae59b2115657a9e5949fc2f,
  0x29a29f6288913f559935166cdc68933aaada624992b4c5c286b246a6e0ccccceb34f0b2d659b4984c9c4fc51614a968894d84a94e8b94244fccf68ca467ac35d,
  0xf231398593e4fe822cca548da234468a7d725353f27eafc8c29e471b9b87f4cc509a351a79050b9b98cd2ada20cd68d370a5119a40a835908d6889fc2c68a345,
  0xb9597122b6835529eb294a9bd24689728d668659065c9554ebfd3f30a5482a5565cd3d3f99a124cc65584d119a99cda345351b4695d1529f99f33a7ac29f82a2,
  0x24555615ca924cc88a1684db5a220b615b50909d8d96d8895584a944aa3684acc87aeaa5d358b2929e2344ad042acc1e15a2b6d959a35ccd8dc5ca1ab2aa8630,
  0x3fd6352c27d46a5cdc9fb3459d535049fadaa233459d068e33c851733927cada229caa33f2db47aa9519bc144c8a5689725689953467c3d47a488d9bc
         ]) (by decide +kernel))
        )
       )
       (chk 8 5 2 2 5 12 (p512 [
  0xb9084ca54b966af4359272a5467b91b1cd272a5564f4a92d69da3685ab4a989f42e6e3dc8db4449a8e7bcfe82ab6688dcf50b3348dace9393766aaca0b4d7b11,
  0xf8991c48d10b56b2464932a19b8a12ad3f0ad4cc9c2251b1ba08ab15a5195e9915e55a3494a36c991b346999215aab3265e2ce45b4d3f25cab4aa46324ab46d0,
  0x8da6485a362b5562ad0b29c4d2b532d312f8ba3693cdc2ad1a254f74bd33231665795a49d17a
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 136
    (br 158
     (br 102
      (chk 8 5 2 2 4 17 (p512 [
  0x650464a82ad20ef7919414acfb628d731462c8cc90d67d8c5264551eda2ab1567d8ca68962cb469fc1e43c993453f84f8fb48d568d5058a11735e8a62a357351,
  0x1e2627db16672365a3448d7225d311ee579172bcd12e6cb433252a0d198a26ab43cc6a572307ab362d044a94190824c99af9f6d71ee9494590ab592212fb32d5,
  0x91e1499868bde4664d168608da2f3f7d97c95a7c46e7f133fc8bc3c27eab7d89591923898fb38abc91ae58a26458890a66ab4a98afb09f55963372865ca0662a,
  0xc91315f556c509f963217da0e5c899bed07106b9a6eb99185b325371f664ccd0309fa629555a46d12e6562bd2326691a1ed12e4254b135df664913594d13ecd7,
  0x20e65c8c7d9024a97b7d28a08a954c97a790955155a
      ]) (by decide +kernel))
      (br 98
       (chk 9 5 3 3 6 19 (p512 [
  0x9cfd039c812b5fb7a07094c54b13e4795e4dcab4c6cf4117739a7f0508352e0aff998aa91ab6b5c7dbfc2adfe556e25ea8c9bc4d23a89071a7030d381d46772b,
  0xf529ff1921e2349940daf3126e98c4da33b1fe4dc98966852268bd2e36b7827ede81c254b00115e4f9cede8d90a8b2fe57d9eae2267fa15051559bc267e2628,
  0xacaca595519bc6d094c67f13053e1e5e87341c852f4cf338ca269b96f2151b94929a592308334cb7b12a1aa74f4cd4f1909f43e664cad684c1e0643d231034cd,
  0x2a75dd1a29d1b4f88d83c3d4a55519235071c48d95345e321cd4ba09ac52e0ea35ecc4529563f93998a12157314dc3de7242a963eede4151e8b26f51a988b2ac,
  0x639a9cb31193689faa7392151ad7558a72ac81ab42551b074c93f57d4b0a1b2c54d57038b8539566999c938d8a5d7c6baa6ab34e671915e40cd1469572315a27,
  0x952c9fc3d034255652c8543d0908d4aa0b074c883a070935c6bc666f29087369ae12624ca721d963f8c0a966d345168dc6465b4c5dc8540e2e68c8d1a5552923,
  0x1cd729f1b3dc8d99627d73030b7a36673fa2c8c29d097d903515078c91940e463fd0987853b5d4b4641cdfe83a730f21f092323fda687a0b0352834902d72151,
  0xb193b458c8a6b5cb90c1a9a2ea6ce63646e7f3308929f934e5098d91740d4b5151b22e2ef3346d4a4997ad72ae333722e9f87dac75f2bc24d0781d3c9ccfdae4,
  0x2da53b5c15ed729ab933927190d632d0314a838cb03d5299cd1b1956d70b7d4e2e7b8b7a94d1
       ]) (by decide +kernel))
       (chk 8 4 3 2 5 15 (p512 [
  0x754f031a25dc91a830324652a14cf1b26e35c49819138da4c5388f5ca77338ca348da4646cab3ed07538a5275965bc9325ccf478aea06a521566514ff44ce351,
  0x6d295a2492ba8b0a568a8b3b498cb14f47ae53b99c6423cd78391b27f2b48da22129fa72d732d070bbc25169db445c9ae7da7e68a5723afa2628b230b12ada22,
  0x2ce37535746597303246839f6bd0cb7ba069d1ae32e061b4af8da0e899039d90312a68de66ea53391b14f031039da26950aeb4606574fb9ca970a172d135c2ac,
  0x29435e4695c1c9fb44fb26e1732333d4d26ea09a225818
       ]) (by decide +kernel))
      )
     )
     (br 130
      (br 70
       (br 74
        (chk 8 5 3 3 5 15 (p512 [
  0x744c8dabcce314b499683947a697b3b124575ee8da2d27191fe33a265347b8d9ee154a55370a4ed073eeaa1bc8f236a6cec249f6cb29e32232b6a9b3341d72a9,
  0x78b23d8afd771244cff2bc57a9cb9588af5595d4f8b948cc15e82c8f2a52ba58ae5130211554a4f9a70a41cff5744793eb918a559a427d727f9cc7f906479f68,
  0x2ab454b8508b5293e41cd723d622bc8f27d722949c9b4bd6299c5e88b5c8c11ec94a42a568865ae45529c62af468ac45c98aa5838d11247517ac589a4c32cff1,
  0x90b44344b960db4bd08f58972212d162bec7fa4e6292b585730713993c4c27caf15f275c98a106b91b4c53492729ac529c
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 17 (p512 [
  0xad4f0762868c9d073ec4eabc53b1468902aeae47da1c1eda241c724ccfb43ac45c98a368fb294d783a7caeaf45897a6ba5e321f684972a51729714e4cc1e268f,
  0xfc4c8490995a3641c97939455349720f852562ab2b9ba95524acc18d14cca712d264cc6bac49f41c1c839076ba067b1a283962975c80f6a7529325eb5c5c97a4,
  0xa71965396235cfb41d4d5c9c55f190b398b4f688c54c94f2bd4e28c5ee14932e45398a4e99a5ca96362ac9bb153b1734154545848a3a8a1bd73275442f6aac59,
  0x649b154a22d5d8390aa7093175a212e83d748a5e9564e9c53e0de45b2c378b13d9261dd16b91966b90730572194fbae8ff959791945b45a0c4ea9a8398a3154a,
  0x6906ff4dcd72f91b45b4425dfe7114ac555923123379feb91f64ce0e60a0cc55e8ab2f42da363993b1968b24c0ba5cd6b918a274fb41c8b5c9fe8318a6588b11,
  0x59f65c97b559cb1453a4e41cb9305fe3ec2ab44fe0be9bb4483a667d90e1ee99b4516b924e3f9fe1ec933fd72a71f66889da4e7f1bcff53972c55293322cfb03,
  0x94a78cd689965a60f339582e6da554d73467e1b47ba6cac264bd2e64f0720e3fd0995cce825d52b09f266a6295374cd07959337ddb49d9492b29a81257712f49,
  0x908d394a8e1ff6d4e6672b529372a457caf6b8c11c50635d1624d3365cac20c5f379164cdf63ddaf074fae42ad4b8d96f3453f48e0e24e68a061849d246cd55d,
  0x5292755a0e54a9c9592b40d453d8932754522ca7838425ff2b3ed2e1f6651dc95a436d20ea2a421f723a3d857a1cc974dc399529c99445a6e4a6c253c1c5856d,
  0x49d9ab11a48727c589525586724c49aa4c1839dc4592624e1224e8a29b6d55552265822a5551fefb21d0935d5683129
        ]) (by decide +kernel))
       )
       (br 74
        (chk 8 3 2 1 4 13 (p512 [
  0x94db4d172bd18238a747baba998c55e8b94ea2d271910f339ee4ccf78c922156d129cb31564bb2c55b148c9a24ad079d8c57f9b69a2e4558af3899258c653aa9,
  0x772320737a68898d38f2ba51d3baa95da0af4958b3c9ebb4dc29070c146e5694bfc41d2b4dd7ab944c67a36af1f66289f33cb15c95d57a269d3387f0de5594a2,
  0xe495a0e5c6d21a3654cc832369cbed073692b4fd395e9132f4b91a50729a5ede5614eb1465aaa538fb3157a2bd132e53a17b273dd3e1a2cf2cf07a08cb4eca2a,
  0x44d410fe83d348991384a6668a
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 17 (p512 [
  0x6eda9c972a9668ab46cfb21229466c9e8eb927e83907a0b157a166a746c6363233c35a9e4e5c4c184ae42964e3eeee838bd5d5652d291aae56505099fb153b13,
  0x3e41956c520e13ea94cd722777952a756d0c5489721af41b6941a2af452d1b5154ad18ccdc425a24243fa8a9f8aba087f4cb444c94a94b1483a7f510d130a67c,
  0x4d10246d097da7449e0e41e72bd629293ec335f73f2f503a893f1dc57e42a2b44a694d2f468c86da9f927aac1c7d8cd6884fb349d2aabd5c89d9dcad5229e1b5,
  0xe06af37d5769e574cf95ccc32cb9538657d8afbc9c45c9fe95907429074ba2d3b190b2b5e566587f0fe5954d95a8acd688ab20c59d04a9ce42a6a52453e41957,
  0x736b44528ab29c919c5ae4cc58c8ca55caf50a2cd07103a7927959279d9534ee0e294af14a65658b92bc5cd745e99f4154a9c33654cad297fbec13b7dae60e24,
  0xcd162e4a74b8a720eb92bd1e810fb06572538794fa957a0cba69f699a941bc999c57213338becc51f6815394abd5492303213672a0ae4a55344197ac5488a38a,
  0x1c57d5466827d8b4d2963669aaad129aa39a22f6aa0cd2f5ff6d5570e81ae5532b093a57394cc95a66d113b68855a9cfb256d136d354a2baa2ae45e5622e4999,
  0x6ba0ebd274a0ab21af075eaaa9ca9a35c2ad35395293b275c891294a99723d9652e53e419574d156a5837a060e9d12966a644ce0ebd24eb7aca2f6ab3962899c,
  0x52d23058b35a253c9c3d8716894e5b468ca4fb48d534f5c9334fcaa9a29fd053929a4e53faab4c13f4f2659b2948d8b070589b533a694153465a9447a659a27e,
  0x91a36b09946ba12c5252d109fccd238da52a893f3444a6db3354d3c58927615525345891e5994d53c9caaaa54a
        ]) (by decide +kernel))
       )
      )
      (chk 8 6 3 3 5 14 (p512 [
  0xb95625d96ad3462619695266978388d03dcfd2354adb3351d4342df619f1b28249ca999a8627dee41d133ee2e81c8d722e44a8c23466e38952918af89aad8b31,
  0xb91b056aae4e8dc4e825045955142e428dbed936124e286b9a54d19184695285a545491b6895aab15f23a0881c5d1b2372742e6e0eeb992f4148c35b2c8ba7e4,
  0x1b2cf337d9936d13f5489fa36426287bb45332ccc52ba4fe428dbeca889fb44b9939ef139194f41c85a4e40f4a79048556d12f4b97d93f41d1b89a3440e47699,
  0x4dd1349c83923a1a0693dbc58bdc2473750df733137b49171733744c4e68ea899f
      ]) (by decide +kernel))
     )
    )
    (br 130
     (br 158
      (br 89
       (chk 9 5 3 3 5 17 (p512 [
  0x9197038c8d149c1032ada26d2be9a13ad744e731924e4e54d8ca1f07528a5a3713087558f62ae825753f97c9c5590fa492f9395f3940d8a09d50a7f274e5ab51,
  0x9c35c7f24cd1354c5959031aa7f18d4287d1c3555e558fe41d9e2de67a1e48a84c52e6ba819a35993abe305272bccf21293cbe3341212818a09f4ab33e4e46d0,
  0x4e90a815283690949d564652737a95a27f24e5c4295eea73228b1273dd4ad18c9670afc8a6e528a5a3cfc2c6bb197da575f11b43c9e2bc5d4ec9dcacd146d035,
  0xa5e65c9d5f1907d8495d5c503212cf2ad3a6a87d1f66b841c2656c933c3ed093e99e55a74d5938872ad8a29d1b1f693b3cc9578838dab12441ed2f4a94327314,
  0x73de5e8511bb89ee49d5d22d2218cb150ce54a1f4cf3441f71b40cde64a94b8a4f1329a4ec244394a5898a2c4a54ea451e1aea5d3cfb0c953916f74247db3a9c,
  0x13ec4264f6722c93cee5627f2714a7dce60ec50a793972244a2954fa183131e6122ac6f22684a4e81b3c8da1241ebb2f4e98a315276a881a974d2367b8bcda52,
  0x5ae42948248e7e818b14bc58a949d849072bc9112257a742467e639ca8489a12d10a3ddcd593a764fd5e4e44a97257b041f532d10ab609a32f0654ca4626264d,
  0x1665283cfd0327e958fb4887d2461232cfb579c4ae8a74e60e1af099
       ]) (by decide +kernel))
       (br 137
        (chk 9 5 3 3 5 16 (p512 [
  0xf3ed6b575599c8a1292c59185dc7d15e5594a5b4688c9a27d58c8c62a82a7d64cdcbe4e54d2f0fb7f91e8d29507236978fb4bd7d5664ec50d79194a62b467f51,
  0xbd72142fb2e6724acc0dbc2ad825654b2711656527a789155df7390a548d8150ae34911a5bc34c9d4952d56d162cfc8d9070fe62a1f4912e8dbfcc99790f5254,
  0x94c3d1ba9989a4857c251b4bc97a3693ae2a541e561a260a928cd752b9194753cc114b1b057c8d7750a1f272de97cae72c5326165a3ab2d7508d72b2a12c5a24,
  0x1a250d642bccf4a97233caf50d045799f3995c9c46541609ae3550720ea12964e14ac0ca541879074646d14a4ca4e40b0487a4f473fe5e4dd2f25ea510730547,
  0xe725a5a2a530430547aea920cbaeb04cf5266f090760ecd54a963162cb2aaab0a765abe1e1626a8d557c8c9741c2c4c16595684a644251a58a94cf5083b1f493,
  0x28c54
        ]) (by decide +kernel))
        (br 149
         (chk 8 4 2 2 4 16 (p512 [
  0x59ec50b3da225e7fa9c9ca4e26f6762becac9fe9389f9ba9ad12728b2069c8ab93a854b1b25e8189cb1491284526bf034c8b940c7ba52c557da27dc8c6b98b07,
  0x294223cb926e55a9da2a50a1608a51f5a27fb2c7f9093fca5a736722d8a27262cfd42678c14bcd349c4a5397d9594dcab84cfdae52cb109f849ae5ca5ec12ce4,
  0x932b2628275087f2bca1315ae5c9a23ecc5274bd4fb04b3a6e2bcb12ad424dcc96b8ab2e4b168cfca3b3c2b2c1264956
         ]) (by decide +kernel))
         (br 155
          (chk 8 4 2 2 5 14 (p512 [
  0x8d4649d235591b48d7b3f628b59622c5936089129d4a156529fca791c9e52fb21e43d4b3ec6597a51a953f9384cd96a5c650f297270cb91d1487a4ea4ced7307,
  0x5774fd419392724f0924ea509f4fca593a36c12120033f2964eab5093f2948d927247513eac45bd0993a36ab6882c35191aeeb3c9d1b23635e4629cbd52a7c4,
  0xc627c52a12ab52e4e54c24d4ea52a3233567628c8b47b142c44096309246b9608a9a344e54d8194d93a3c7baa6a4cbc425233392749a7d4a212a4a4cd54bb2c3,
  0x8d0fa6c54d5c89da8497182932ad4ea529e28d4a609770c141de54fa5903206d120691aa74f506765dc53c8c8327c9755b5c8da962948b52d235c9898494b2ae,
  0x2c44ba3ca118309162559722854e25d1e
          ]) (by decide +kernel))
          (br 104
           (chk 8 4 3 2 5 13 (p512 [
  0xba8e8d5882f62a3c8492349d3e2652e2b252c9c93a473f5191b1091046d93927919f56214248ece2139354446db67f272cf1b559512ae29557b3c9d3f46e66fb,
  0xfc4f962a514d52a3542cb0b9588a6a9ca11723489446d164f99c36972932067ba4ea69f54a0d6b91dca7266266a7338a549ac49f46a1423555236d729d4a6784,
  0x828d2be536921754d5ca944f94d30527109a69835b4a819c7b369734d11b27cd65892a714685d12736d354aa71fe1754d528b94ec873fd4d162338a5359b6aa3,
  0xab0ab634b9a69
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 16 (p512 [
  0x6c97af9279d95d5bcd59788389f2c4ce6ad4c2ed2493dc6fb19232a8a761a74fa494f4e4b92bd039394552493c665f239993b246b905b2764e9da949dd261ecb,
  0x552907620f5f3fea25dd0750c9c096de0ecc5539ab038c85796252dbd470a8a76c5839f6a714e7dd3cb914b53a84579826b8a752a64a7ab7039182e60e304f75,
  0x91a1e6064ea0887c8d29ad9ed6b16191949145a5c666648e1e8b252a5a8a97a6660541306325064f3b83ae4608c52854a35c8b5043054a4e8764bc24a89ee933,
  0xa9464c9d393fcd73dc28d4b938a756d299d8f7a4c8c24e770f83a844090924f4f4f97a53c3ec9d41109504f6608a152c6c46c9797a9694a2c8da833b6b8a09f4,
  0x34cf9fd45ff39185aca325296d0fa8d2c49f156529471b9fc9c93cec2450655848a0cab15ea7296ba21547116a399f3f8dc8c18b5157d097fa4e29633337d862,
  0xb0f6a585464e7b538d7ad91607b2bd5b53d46770791b142354d52a466a8a5426b624cc91035754f231498d8a7498f749d56a512658a5dae21413e91a7951ac82,
  0xfb0654eb5d8258c53c9e72a51639c8a7956a793d36321832756cf783849cee1e09d3d95662539aea92a70b1961b3a762c2b5a9ea32753eba055a0f23274ce7ef,
  0x8f25e2c53991939214a74e8838d4bd25d1a0da8529253abcbd529f632d70ab27d8258c559476b9f8ff5a4a7a8eb2ce5330a53f8aba3c9e36254a0c2446a44274,
  0x8d9198496755cb9c2457c8e4e951591f4679c8424839115960d764e9d8ae94f27919278389741d3948c4e902589450db03918934b88da066724d4aa714e4192e,
  0x9ca96a9bfc4ed5f33424918c1506cea8c9c4ee322a6ff
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 137
       (br 135
        (chk 8 4 3 2 4 13 (p512 [
  0x924e62a0c52a2d7241d3b48d1b2369390762a4c62a2c505a2ab5396d504539fe1bd4a2aa5cc8c276aaa59ca822e52f5d0ff52a46538b099b2f9c907a0d25968d,
  0x4aa0af6a251caecbc66ac44c9512c6bb39095315325750b4117362af692a914f4593260a82294af838b10a5508d662982ab25c60a4e4b8b145d05a223d091dca,
  0x5dd2350d7497658c518acd18a9d0d162d0462ce557270cfa08d516683d0441a458a41d5d0b94ea9caa9f5422376d0aedb53242d05a2139266bac509fd558a9d1,
  0x53a9222c83a99727d2a29d1a2838b346d2f6a94b1230746d3260d0460a0e5e923546ba574bd182a0ded51aa8a553e933918a2d8cd0d6c52e68229c5058a68893,
  0x17352dd4d50d152932cd19a
        ]) (by decide +kernel))
        (br 159
         (chk 7 4 2 2 5 13 (p512 [
  0xc8b9d85a3651f685ce68e20e439ae5cd5459e4f5d0d533caf12aa93edb441d8a49d72bdac89d2a4cd7fd045852b48d2e05d306c3271fea3866d96c2d14268345,
  0xeeab2727235566608bd304cf5c8a5b14b9839614ddae25e2e4a185c9d2a4dc85d84adc6da21a32754c68db57515346da2a492bbae9c28573628c546e922cccf5,
  0xa4b142458a54bec7d85e8fac535cb93
         ]) (by decide +kernel))
         (br 160
          (chk 8 5 3 3 5 15 (p512 [
  0x15465e4ac85b3d2f579274dc9ba4f6b28a6b975a3d4e37390b9958d525d1e4dd511615c9a25ec9d096790954493952a9a744a98abda7d646894613a62cad82ff,
  0xa9d2f58254e0f4f151a794639927418b92ccb1a373717268c1cde152a8c6d271a284a0c8da8e8e59421572355674b24e8c87d68c6c93c2526cf2a2a290b678c,
  0xb659e0e232970abadd8cb329260c6cc1c9e8f2f2325095312f93d751a2557a49c50a65662576b4be0eaf28e84985525639b8cd1726899b85939372a695c9d091,
  0x5cacd5b16746da25ca922cd7b46e
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 16 (p512 [
  0xd54578a75296754d2f4c8af53d774bc8ca0e4cd4e72c5a885595d41cbeb3a9c46bec959968d8609ad7d538a57dae40bf1928f1b4699ad11195c4cd68d468b27,
  0x3d4f0a72645eb06de2be173995811ac11bebb4f296cf2da54e9e67d1caecbda22475d294cd19ea7d1d2f16d53eba2475d54e6e54e5e1f665d754f9cc648cae6c,
  0x2f0b17dce5592ae3ee72a3a5f555c961555370ab9c91b4bd37b3857aeecb46cab50a9c198ab84939196b9c293783d3c53aee41caace58a99a98c98cb2ad4f6f3,
  0xa724e8b95ea95531b0cb35c3ec64aaa32c533e5258cc12ca646aac50c532d65abc66722ee65c64d5232c529e62ce68e15f55156a71574f21747978a755cbbd1d,
  0x168c650a0d1526a2a5668d128c3ee962ad4b316da5eb0466a725153927442db6a229f4b8ca951a0fad13ec62862d3c67ca59ab305196655db5a2629722ead18c,
  0xb14acbb085b57f59d712c36355e6ea3b445398b5594868a349d2f68b511f6d3a9e4ae5218b19554aae34b914f2b17262af672274d11aa498a7cbd6653d51528b,
  0x96c8cbc53e8f612b658a9f7b15b17aa51625ea5e5e9bd5cb7d8e929dc649785bf1b2b5ca520b934557b7d1c62e8f3711f3b8cd14be9232356d55e6e9d8b348cf,
  0x555574bcb695d2daaa8e666d3c59a3e6e51e5ec52ae678679
          ]) (by decide +kernel))
         )
        )
       )
       (br 155
        (br 140
         (chk 9 5 3 2 5 18 (p512 [
  0xe1238188d90d44a3afaa6d24a3982bed1432d4955e9b091030fe4fc9d1ba691b5b51aa7242316129d2da1ae95c0eaea59518dd3d4a57d4f50448acac541d7b3b,
  0x5d1451ca758afa4e9532759627cb153c48cc158a3453b15ae1f48d41cb0cbc84a074f0d76898a4ea0640e9e48e369f5c8c529b0916f4fb456d0b9425074fd064,
  0x4d18b93a167957d3a24655e04794691e2ea415255f528692c4a6a95750d71dc83a68a556d234288360a35a222d0b49e0e27437a12424e268a93510ba469ae8b6,
  0xcad8a595670c9b2cad5d29f4b5992b182a68b7d348d689236bd3c689ae9f5595f142a88b347c24b914e2349d5c8b943a7c4692e5756d5353ea565c9c4acab918,
  0x38d99709246be95b48f2e41d23afd3d7218249956d71dd075ed8c28d82535a229ca3103a6b452b2e63653429a68d752149e3ca6b269629ab2c0ca6906d0d2c52,
  0x35057a0cb81a36a5207236b891d74bd2cc576ea6ad45412bac184b14544955047dae95d3153a46865c8c5288ba58a38db042faa6b3123aeaadae52cb6a349d09,
  0x986d0b184a744eb544cc6da792e8d43837a854d1ee9ca423292145b5c508b353c9f23cdb091162e6129d52b2c95a9294860a3739a6afa0a49bebb3346d3e2952,
  0xab1061ab05235e909292bcaba24caba7a94142a51c5a25e8dac12568d90946caba7c8c63cc18d9568346b5ca5c1c27c8fa788b33247c24539ee8d6b909214b93,
  0x6091b11e59a84972ae9a2174d0aed9cfab92ac41b051a11685a374d3052b0915f305215deba2a34dbc87b91d5f2a67fa795d1e48f2ba9494a54cfe40abf4f4e8,
  0xa5afaa6d25412cc36b12
         ]) (by decide +kernel))
         (br 98
          (chk 7 3 2 2 5 12 (p512 [
  0x3df646093ced4a27c8b5cd753f166cd87ca4a7abe858669494ae9eb1c6d0b7d899a5287b360e2175d46cb2aaa8dcfcaa98299af291a1f0712b60a7e91b5e4f39,
  0x5d60a6659c246bc6e562da9183c9c49c3cb587753ebabe852b5cb34cc27e4f07127b6abafb21295a0f3f8584fa44a714f13aa8e164f072de9fa072b13383b348,
  0x59a8e6bb349fa168d96b57460c2d1bac855b04b31
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 18 (p512 [
  0xfb0f24f0b29d262a49d51493c8c93a770f4187daf250c850b45a3572284b3334a9049966608ae4e17cc111b29b6ae549161939ee24eb99cc8c938d645c3d2307,
  0x41908cd2f4f25bc2f6830b9f9822f50f4a523484a74e93f30673271a24e59a5d4d15268a1969ddb61e4a5499193b49e16a910b4cd3e3b8e65887528432cfb230,
  0x68aa497962b32aaa487295ca459a9e53e93395088d1fcb316685ca44696685a8427ec2598285829fa347d1967da7f29535a3271f61eed14ad49b0ced4a4ec52d,
  0x868c851b1069c9af6b0bd7dd66ca14afb99ae64e5dd3b0f754c8452a1327535231492e52f4e61627d4d93b5d972b06f52d324bd6245966246a92ce52345271f6,
  0xe9fa66d11af492ae9f9f699a92b98592146d0b5348dce4908b316f66c867e8d9554ed3384b44678599ae68d06be35cd10fb33e4283159b098227c73a0a735fb7,
  0x8ebb0946e4f4f1a25c8b95153b0a566a76d1908335425ed24608ca5954745ae453d729daa4a79473356d5854918281aaf3b276a990b46be6b92f2c2aa95981aa,
  0x1c90a924fc6e82d12a284a16af8cd42490a9458d2723899c86ca91cfc46b3da228491292534c168c24cf4a9dca8a129c8afce454d06921a32957e4657491ad65,
  0xc12a6ab24e9daa4fe24e99db4615222cb3f33c93a66a508384a668151eda8d2665764e4ed529594a9a54443156599827f33cb7aa309a2866c849f98233643595,
  0x12146cff5142c938294df5f33d0b32ae46688657c4356caed451a26421c9c21ced5222d9e2c4
          ]) (by decide +kernel))
         )
        )
        (br 140
         (br 89
          (chk 8 3 2 2 5 14 (p512 [
  0x10fa4ed3ca693a3464284cbd079d897aeea73ec7b107315722154e3152a7d03da3c932154e2bc8f659091f4a14a9b45c8fb2e4851f4f23785d2154e55a764ea5,
  0x1cc548a5422d3929dae57891a28f741c62d3ca107e378fea7b5c7d8fb40942af3e85f40c50d34538be3b9f4da1b5038488b1f47d952b903ed154eaf25f094e8d,
  0x47995229d1023ea9a55b1453d215c92f559aa8518a1f44ba3c5f20e2fa4ecf5c86f1f47db3ca4a4267a4d5e1b4210c53eca44295e36a3d0e0f2949572724e57c,
  0x2bc509f49392e51c930fb38ac57242d3b32d093ed5e4e460c25ae2ab2f558710c6
          ]) (by decide +kernel))
          (br 71
           (chk 9 3 2 2 5 19 (p512 [
  0x4ae4a129a5a54d5c9436f938a3d74fb08358d3421327c2da5ae2a4a314d3da346d6884693a54a95962e44e485244d75e9aa813243ee4ea28fe45a764ea960e97,
  0x453e2953a6a8a724d411c452a457a1eccf0fb65907254cb9da955246c53a5727424458a529c93a7a12d714a838939ed4efb14aa10812854acb579b43994d29a5,
  0xd52f4cf09329dae688d1419aa32d33314d12754a6793320df7473d89d5c4a135caf15197a525267629f2f5153ba693aa510b4ecd749d278f83a344ac8b178032,
  0xd4193cee0e9d0935c94e7d94513ad71aeaf29a6bcec4cca75798a4ec9c7d9496b92a62a8c19d1b68a1232e666294e57a4d4a2bd5f2c229d093ecd15169a4ea94,
  0xe8a1a2a0d4c4a9aa4bd4f5ecce77070a26a879354c5a38d7648cb4995b32cb9192b1244c5528a967890942b91aec91412427d2857257a4c58922ada94296fa4c,
  0x7ae43e8d61bcf615e42d34bd49a9ccb938c91549121542a505ea832129264d2dae57d412425e94a64d2e4e1c4c7992be8fb5ec9e665754b0e285aba282b95ecc,
  0xf0956285492ac5244de648b903fa399e4fcac42a9c689ae6f162a6b2442533a3becfa3ecb086f6b9f642a046ba457a1626b95e7d2f4c51f66b98a53561484cf3,
  0x914fa54539f6a39926a9ae7d0e64a95250893d35a2c
           ]) (by decide +kernel))
           (br 157
            (chk 9 4 3 2 5 20 (p512 [
  0xd838435ed4725f2114e90c9c4265e49ed2a7d343058aa69722e6429d1a290a132b658fb4bc3447690b5d07266938b225d4fa6b2c1fd1b4248dd3e9a3ea4d42a5,
  0xf684d345cc7fd6e9ad153851e36d717a46dae5c9a2a71ae8da5e7dd369e1a2a7a72d70a751da27dc85090afb6858a9cd7a3c9e561722e51b6d182bd06ba9c9d4,
  0x33558a3fcaf162a1122aab5d922f2a0d4e0f4d12140d275c98a524ad8ff214a44ce4294c9ca49af477d8bd17aa3becc512790a342a6d73ec5cc86fa9d1ae49d,
  0x9823dae4a9538af23668d3d2113a087217d94795c9c275af2f589276a9474bc1aada4292a54a7cd5121979aeaba9e9ca4f532432b08d90d259635c959a32729f,
  0x419493a2b5ccb08a22e8241e6653ae45c9f43f93e50997094ea5ca78b92bd4940d1a0b0b04af1fe436f4e42e4af1fe432753df649cfb48d0395849d22fb35c4e,
  0x1a98d105ebeccbbe99232e92af17a246dab999c1c958bd0f68d7f8123b7c857a46bfd4e50853a35a249c418fa49df645a82bd6b96d4bc344b9a9c9e0e35d9628,
  0xd0ca116af09ca2ca7a4c6738b5d4ebd03154f0304a993457d9432114e3ecd73540c64e519729f90df53a55c48b152707b3ed4e0b9aac0e9ed75ec8c11ad12f54,
  0xd7142244659bc8b3ed7251a7cd50a781a4248572848c0a9ed74246b9f6912e6fa9
            ]) (by decide +kernel))
            (br 80
             (chk 9 4 3 2 5 14 (p512 [
  0x794db787b99c3e22d092daac538b9326a6bfd1632cfb55a151a20e6bae4852bc5d3e8254cb36b04b90ee539492e5ae49c3965a528d2c465a125cc2cae9f526a5,
  0x9d214246742d5642e5618a85aae7229d0328f09197270c2428d7818c292cab938cb19e134d3695d162608a72e984849cc54547b6a0629d2b4e6429987393b2c5,
  0x1734b4e4cba6c1d1a424be82749909246462460e9f3558a156d72bd79162519267d0cfa0a6662c244e6464992e67ae46097267cac6b9928399e914ec9c839962,
  0x488cf3054119e27c932896261162257232d9cc7dcce128d109246564e54d304972a5f61f54d83836975961f5aa4e457a135d1a27d8c29274b4f9aac114ecf19e,
  0xf0348a746b92b4bd55256cf35eda13aff2a50329e7f99e83ac467a465b5fe9f14e4596267a4d7241c2a8fbb6bfc81aba83b5cfa103a6bfd6d06b49a7c32982ab,
  0x1075341a25d3269aff1924bd339192f090512454d36b143eb54215ae548d73e89312e9c8e2b15c8b117232cab54bfcd7578ab33d230fa4999697849331a
             ]) (by decide +kernel))
             (br 69
              (chk 9 4 2 2 5 19 (p512 [
  0xd1a31b3dc529075e956d74fa144adfe246ff53895a167da94539069d31629c7d95c25ae12637cac7d0c11b47d95c2533688295af2f6584f8d129dff2f4ce0e97,
  0x8f21534a2d94954eb2c9181836f95a36fb3dd4e688c16b8575ff232f5720fb4f16297bfcd7838cd9dca794e3586b1d834a346f33926b91647fa66648f27d5287,
  0x51df6629727707b28a8d5c9ff07529cc2e4614696218a8d538e61628d2e5260b946906b14a9094ac79242128923fd3335cc24cc62cace68d12b84a46999b54a2,
  0x2bcc52e52a1b4c518a6baf522424af2e4d73446a93ec50f25799241a54fa2e45cac43ba4cd7244689f66baac6b8c58398f3fd069f468ff3145e8fa1f4c52ea9c,
  0xa256bb0935c7b864cad4d849ae498faa536843b4417432becd753a946bb040c117442ff1a4871f5a29514184a7299a9ac5469841ae62af4b94092b33c36b4507,
  0xe7f89d255f62f5ae0d77ba6614b4c6f1ae8d52ae4488f75cb14345f638a0e62812b9cd75a63cae4af0ba3da9c588aa3c906953543454a2969a6ab14fa1ee9529,
  0xfa83bfc5292114a60c6d4e41b5c9529
              ]) (by decide +kernel))
              (br 65
               (chk 9 3 2 2 5 18 (p512 [
  0xa4e4d55eb14274663e90a234bd5f45195e6797d724e5410634a487589568d1391c5294249a3ea75ae2474b0cf524beb929e0e2acb92a455a547d215a24e58a91,
  0xe83caf437a744fa34428bd2c4cf7d8fb839f57229a60b44cb848948f2fb20e60b2d5e95212be93a27582a68c10aaa04c16064f394a47fa472b0c193ccd3e48da,
  0x2f9bc27df63392709246a3a4e3d9aea75c883a7c931625e92349b5c67a0ea73ea342e43fa4ca317d62608b94f87130556084b954b448d8a92ae56838ab0cd965,
  0x98c6f21cc2a7ca083317e4e94b5c17d627d12e37926609ad729d1f66b8d70a72ad14549a453c26aa3eccb2bcc632cd71af09124693881d9529f0a924c8727ece,
  0x8af83a7c2adae931ae1e4855c95213e5f3ea5c25e12d532c1c5395055e1f63e99b3247d6441e1f5919cd1460a0f410e3296b90913990a12999c5960cfaa9ec67,
  0x41c3064e07d1fe4f236b
               ]) (by decide +kernel))
               (br 153
                (chk 8 3 2 2 5 13 (p512 [
  0xed4a5c8a74aeba9d938a8d5612cb03a2bc27e4e57b054124e8389f234af60a82b97d9271c42acbe59eba8d688b9424af1aa8d659031a2424af3ed1b6d2f6a345,
  0x2ca0abb2b14f556bb7d93ae42754e959298384edf61214b4f9575d20e81b542aca57dce52b93b142f93a54487076af17214ea5a894715f41eaa7d956da8d0c53,
  0x3952922246a334d5e2ad214ad3f272ce3e9512cea8db54a1dca75447d84afad10c13dd9e97a824acfb0c7ca5397dc1e9e2f58f51ca524251a7c63d472bdf6a7d,
  0x1
                ]) (by decide +kernel))
                (br 98
                 (chk 7 3 2 2 5 13 (p512 [
  0x97ab9a785c857d44b9506aac0a04c1060d44a7d1d4e7da964f390d61448d198be0d4254a719cbd2b52941545655e8a51b48d2f449d4a5057a5f292add467291,
  0xf02aebaff51d2f426cf41182a684eb0468d3d0728284aa6cb14e8da135b97d4465a16a68d195a834904ecaca3a820da4160c9ebb2928e7d852a0e8130427d02a,
  0x32c858b953e9b671a2576fab394b0b3a9d4a3ec9e9b2
                 ]) (by decide +kernel))
                 (br 74
                  (chk 7 3 2 2 5 12 (p512 [
  0xfcce3e97d1ad107b33c93a7caf0be27c7d2a64ea37d88d294b7c9c7da160ba42b4461249274a54142cbe7d83ae44253ab691a0fb93a734d14e9d24268926facb,
  0x58a32ad223252152c9c939feaf282b394d51e4f0924e505f684853b04fb2147da46979553ee4e84d34da25cb117cfa0a73ee9aff305090ab338cc6094dd4b0a3,
  0x1565f15251957211465
                  ]) (by decide +kernel))
                  (chk 9 5 3 3 5 18 (p512 [
  0x307b196657d8ee17c7784865bece2495c84b9a2fb35c28a715897a5f1245385ea9a6ac8d5e29d4a6889728ca9249ec35ca7389aa0e2d7a88bd2947724a4cfa8d,
  0x3494a84d74bd90891228ab2f4a92153a6520e17a5f1a5ae0bd91b5c58996fb57922715392f524972bd0721c4e8e23ca0e35d075790e5f15e27cb1d4b2c6894e9,
  0x6bcacfa0972fa168ad10ce6092e54a0e525263ec972bc49df6554aaa4cfb25c8768d442ac55b468a71658d709a0ea1448aa44ac6b9754aab1562f6a22f94a214,
  0xdf6125261f52229cfb1f52ebd0335887d498fb1f52e0e2bd53a750ab901d429564884917e562ce6bcbc5f167978bea7368216495c84992f2149e0f2f28e216b9,
  0xd124fa875287d0bd4250319dae659244f8cf2964258982871a6328328fa452f4be9112b13f277d9266587b538631c6121c4fa14ea0c860e974e8c10fb909f446,
  0xa42428b219383393ed7354af5394584a74e2cb01d0793ec1d260d6fb1bc91a823c92b3797d2207d518f649893614e52e2424ad277d94932e1254a5c53a129305,
  0x954a0793d84a338294be7b328fa51a740caab1f4a34ea44608c10faa50ea4c5e94a498fa38a5c3043a2f8ab27c7d4e87b52a15aea714e49ca0c243494aa74e9a,
  0x832f15e4fc8c4e53e27d7a57903a7a9497a524ba744e8fa4b89751d495f45f2566a93a855186d1cd560fa9d17a4e8fa97848ab28d221fc91578af1ec176569c9,
  0x16d2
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
         (br 149
          (br 147
           (chk 9 4 3 2 5 19 (p512 [
  0xabfcd72d70ba68ab35566264cb11a509969f83b143ed3f41d8a334679bcbcac266becaaccd722bc62a6533658b34fcc135c7d95d29ec2b99093f57ccd35e3739,
  0xe60e3053f2829fadaa6b5ca68fa66855b34d79fb4459a0e41d3e67ae4aa955658ba7da743e99a57a7e588cb2acaf4693ea590a84859726b9a21965cc2d1b6086,
  0x36399969358841f0aff5850b565334f99351d3b046e4473d5e0cb352c869ab90d7335a235c9f32d72584cb16660d56123446bd544f895b0952aad9636244af2,
  0x4938dd045999e659474ed3fb5c84389f665a0eff049c6a43591a667a0e9fa12a5b095533d790eeaac851b4289333ca50fb90d7490a75825accf46cff0932a6ca,
  0x9829532c59c6c5588d9f87d6b88f27c46b045bc95c893f3f5294b42c55966388e59b210c1296ee67a665567f090b4a8e1f4cd07a764fcb333ccb8485999e689f,
  0xd33046b
           ]) (by decide +kernel))
           (chk 9 4 2 2 6 18 (p512 [
  0x5b4457c1da62f681d754752d494fcb08d79da07396289fa9ed72420be53a775d6ba9ab90936ba422c5073ea9ad1a28a1264c519a172d33de42d11a2a4bed5323,
  0x9a5c93ac111a598b36693b290addad292f6b0d652f6bce63683b142df3f27627e97ac59a4fe9ad1293079084be435d5353915e9fa5ea7ae4534fa4689fb5e526,
  0x4233cb3145679665289cb3d9ab914a5891a950fa2948d5c8389673f2959a3fd451565399a5cd069ad18daa44fe12669ae334a6966a3cfc1567ba6966d129ad72,
  0x3fca2a6666941a494e4e4b6bfccd7dae4b68a514af74fc538ab5f7f8533fd0b66b445b4959f8a525c7ba7e7d2ce59d34cd68cec7d9a24e8d141c977f8d19da86,
  0xa534ad9970b66a95a32113f29666d044ace4aaccdfe33d3fa3860e449f14e5896951e9f41688a6972c128ecf13e948d78190a252d79ca95a71b15ea29723459a,
  0xc2aeac54d284c17fa344fd0958897a8e8b16683cfe16cd2b29fa767f947194b31bcb908b25cd25893ed33e95f5242e9830927ea4d143fa8e998cb4992e53bfd1,
  0x69dacb5c1c539169cbfdf68d5c84a97260bfcaac1d4721212f5d536925c947a08a3525f65349d2aacd83c2d42156d73fc34d627d0e625eb5a8a84ac49f5c8b2a,
  0x41cfb5e8bd389e44e94a679bc5284a294fa498ac9629d33ce2970fa28b07162975e883a5e47a7e7d0fb4ccd297af54a56485d853ad30fa47a161f53f7f93b424,
  0x4ce92af173b699a4b96d334b124ed612ecd276b2133469f76d52ae420eafae8af7da121f64b9f5661621f6a525d7ad7698b7bfd1a3fc58b5d962942ea733f14a,
  0x206d7276a4859cec6ba136d33526426d6292a51f4cdac8cd99b448499a4ca664fd3bb0903166adb350933eaaa489ca7f59424aa9633b52a8484a66
           ]) (by decide +kernel))
          )
          (br 131
           (br 160
            (chk 7 4 2 2 4 12 (p512 [
  0xf526762c4bd54daf6b2a2a290f5b457ada5ed54a9d3e4f5913e2649fb69aa2e4aacbd2713e305725392f17299a5e39a4aab6d2851a524a4a7cd55569a35d3aff,
  0x13b27e87c9d215254f0b3aea92274adcfd2790b5c94a922e61e911724a61e9090b4ee92af1a25c9533155e52e1eaa929484d1a28a9c9e9e2aaaf2e53
            ]) (by decide +kernel))
            (br 162
             (chk 7 4 2 2 7 11 (p512 [
  0x535d1a3352f25eabd544fd6c999ee49e422f6a934e9323688a942c214713deda5751a66d254f5cca49388b3ed594bd5f90a1652cc094a2bb5b5952b2342e9339,
  0xe87f669aed10afd85a654a16b92a2668b11f4cdb090b344a75cc9c59858967653dc529276694cb5ab75768849e16a527c6ba4ed15ccfc4be4258a467b8a92c4a,
  0xb2d2cf75bcaa8a93
             ]) (by decide +kernel))
             (chk 9 5 3 2 5 17 (p512 [
  0xd8a7aa8915b69e3367ea9c3d8a0af29ebac5052d747b87aaeb3d548790f62a7e18b5d039d754f0fb0acf270c114a66a86aa18a5ce3cffb0c8c7fac23fd26733b,
  0x9647906598cb3dc95529fe93aa5a22aed1524608fe5764e34553232aa4e99b0f5087dc9d3324f231530f5c9595ccaec8c48ca73356daeaa7550d154eaab6ccca,
  0x162cd50895275669908d5aedaa68175c9420d1a8aa468c2d9b339095517d2facd217495c92aaac8494d750f2b74f9ccfcc08529068d29c49e4685ac42964eb31,
  0x22c3db361e33469aa62f6b2a6d84ada165954235d2a2853f495542352a3352e499ee5f4cd0cd468d749cbb913dd4a0fba8bfcd71ff274fb4424c7fa4ea9305a2,
  0xf93de47b899b2c52a9c50b364ea7d542c30b93a5f53628a93ec3ec99a55a72115f1f7332a36191d8d4f42d0fa4ce411b6d1eca12e45895e5caa6d325e4eada92,
  0xbe16cd0cdab94e528cd304a568c9e43332baa79fe29e7f94eaf544c19388b53dae53ca7598aec8d0f15d7dc9c93a5e87a9e486ea486ca8d42d7225e85c9d4f14,
  0x8a19755938d15cd7646858a12e527314548cb346ab2342d9a2841c54da48a568b4c6992fbcaa25089f2e4a7286b6a933a688a93ecff5643fd52acb46a2345592,
  0x265525ca36962e4b1142772c2a4a4e50974939275c9628d152ae90a9513e528ff45b369ad10d1536a257452b44b993a9c7b9ff2953c2355b27527a782a5a253d,
  0x7f99b492845b6929916f7faee66ab63124cd74851629513242ca95092ecd14a49a463fd82
             ]) (by decide +kernel))
            )
           )
           (chk 9 5 3 3 5 19 (p512 [
  0x60ccd3f35f135d62ca55f919a71a23d9fd9b48ccdad6346476f2bb33247472b28dd0491d164e57ca9284a6982c5172aacfc468a9508cd23572a893f62d26734f,
  0x952e6373f9c95b0d35299e91c851b145544c52423baa4998ff46da285a36da246d1aecfc344858dd1e534917d11a4ea14c5067ae4ff5448db6aa6522126a93a0,
  0x19aa9508a69a67d334a2ab68d5c8af91b615e8a28ee46db54d152852f52b2129a1fe859a60493ed11ff7390d067e4fe8e23690bfc19b1b4edff615cc91a1614c,
  0xa3468a52a991ae499854a84a89a634d51bbaded12462e6c212f5b68a9b3b908a699ed15cca6c6e825451b13e9190b5583d96291b3466a95525992342cad9568d,
  0xfa0d164e2374114aa699b2199885c9c4864e8d8c529d86724850b46c93a1649c25ce242db51ad1948a50713293e9d334bd27232b145794e294a725ec2485a294,
  0x5d1d1a35cb6c6d0b4ad047f8c14fc9942d4d32e40c6e4e27d7d2764cd4791a175d54e520b3859919fc9e72c5065b288129559516165857329a5993e5ed04b089,
  0x6c84c2c5fe96b9c9c256df239f9272a4c11fe93952609dca699aab99c8455a769987d27699d764e49d23a3ca428e65ac4a993a762a5279984cd1b5593eff42c8,
  0x123151af8fe5
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 162
      (chk 8 5 2 2 4 15 (p512 [
  0x5ab1998bfb2cc50ad6598a619bdbe3225e9592b4bd294c6422425891c3b9f5312b3494be46ad14391bec3d9679d8a37d8a514aab65c647d8fb42d193eacd2ed5,
  0xab1f7413087da2641d1395c8c7dc2ce6c50ab9b9f749b7891ab4cb2ce0623cb30e210ead536424ab2ca33148989d659f6678b1484cf9d8cb196b159c90cee821,
  0xa1b142172b53c5e505230b69d65aae262476113789ab2c514389d249bcc5f63ec57490a36467d9073ed6d89d54919567d87da46c12452a4bd7a161ae97b23182,
  0x13112f27e6e7da361f6915ed64aa9f639ca44c5ee499554c529245414bd5a2bc930eab3cac7b1292835b569825652f629cda625ec4931
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 16 (p512 [
  0x277da94aea7e0a537d76270f558fb2ba66a942e6a551ebab39830f20687c5cb5ab22b3775298281acf271323065b4ad2f52aac4a94ab31f666a573f9bca58b3d,
  0x576c74198af45f60e9581b4de7f96d2b7d8d310f3ec3ee0e715390f59a55322ba9fafa28f5d89c3c344918785b93bec7dcad4a284c134cfb28244d827da7e8d1,
  0x24eaea5ec112b46da656d313fe322d75d8396b5f5f69f0c23ed8235e62292c14c4955f626ab46d04369273ed0f838a9d0441d84b0a7497907a0cdd2234d61132,
  0x34ca11a3474bc3049129ea1839571719a7da071b1512a6a13ed279bc4c20e60d75491f6b3939072ca2ea55498b92b335318d90f0fa66a5459ab7498989522549,
  0x141e9a24a951a23483a5289a94950f64dd6620d3714256a55aec90b14e92e4682caa0ace4ec92352a50c59c9d1352bec7d9131425995a89bed4aab3f86092269,
  0x53f2b4bd4c8286cac938a54839a24e8ac9ecbd2c5f64a53b2c66e44caca8efb40cc931a964e0da1ab5c44bec5587dcc41b556a117a55a05ae2857268a542c4a,
  0x8f2754df6207374ed3149c93a829d855c9c974ed3b2115e2acda2b4e62cc7f09d5f938a52cd2e2751f2f65c64b28b32b52aa68acab490abac92042f5021a95a5,
  0x659672f3de82890515891bba95150c2b59b27aeaa62b4a4e0cb78ad4c64ea8c8c93c6e8230b61064ac6bb3194bec55d2fadaa24be4212ea8ced662dec196759a,
  0x1627d6992f310a1d6ccb4fe421ef2109745a34c94ee6245d270aad65a646c86924847fa47491629da5f31a0ab493ad624f31879274eca495a7d4bacc2cca2468,
  0x90ac4
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_0 : ClosedState 218 (0x40000102001008004000000000000000000000, 0x2000000000000000080000005ffe002280000080000000000000000) :=
  (br 137
   (chk 8 3 2 2 6 15 (p512 [
  0xd9921fcc5a08689167f8eb367e045d763a5dd43a09fc717f8bd2644fca18e97a8a9fc9391d9fc2d223fc7f5044e99a275061cd16c50cd4567e2125793d0e9eab,
  0x822cd93859b8992948b12267a5c8591652b2490a8248a867e0aebd1154599743232c514a4ca85ff351a24c9f68499a2169aa92a9a94cd9388b49d4b454295a27,
  0x2b25e0e0eaa9315fe1fe752f422d774c97afb0b34c4313a8cd3f516c99f8649331531543411924254231543a782f4eaa8becc9182b33143ca864e284fb0fb679,
  0xd4d064c47fa5d1545af422cb298a8aa65424545299ed14bc745194e598ae33490946bd22a68c752e19e9914b4f508992caa7cac8b64c8c106a4b259e57a9e7d9,
  0x2868c86791f0985d4c27efb29d4a6785792ea520cc96688b6288b20cc525d33110c929ea642e221fea8
   ]) (by decide +kernel))
   (br 127
    (chk 8 3 2 2 4 16 (p512 [
  0x48e269a562a14a951e52e54c3ee46839fd9a8b13f4aa8a6588ed149554a323ed4b2111d3c8cb23a794fdee18a7918d3f51895a469997958e9f4b05ea352a4335,
  0xee562643365665a9239dac629e43fa94ea2967b9d4911f684992cd14d95c767eab0c93a94a14a41c75562953e23aa0d2d3d4ca849194d41e32318e2232a329a6,
  0x1232419c64c55188965a944a91d3a8be4ba644b93327efb4ae964adee25cf217a52a8b4b3dd2a295159e92b66a7c5e9323352a8a88ed2d3d246cb336921fc713,
  0x454cd1155194ec9063beaf46993a256c92f546750bd7d867beca287db34bd3acae7e324f2970539fd194b95e2bd
    ]) (by decide +kernel))
    (br 142
     (chk 8 3 2 2 5 13 (p512 [
  0xd3dc9125684a94a1518a52a4cf2e2a1668af9771bd067719a7bacc03a447ba9d5737146849454d441e163fa952e26e9927c4254a972a4cd508cd4dcf734d5721,
  0xdd7a24556424ab3dd4aa312e508a55589d2cca7b3d0b29d47270cf8887f42d4a4c4b333e46314b18cba7cfc91a1237c9d565c542cd0975289a9cc5ea44a57b95,
  0x14a97315194fc1234f559a62954b2f33529b331563e94323398d32847531552f71a64b8a125cea4fd0725d3e20f3f3
     ]) (by decide +kernel))
     (chk 9 4 3 2 5 18 (p512 [
  0x9848cd4251b17a2f62ab2a4a175f3270bd8aa4b079ed047b937123574e6f745612a58631e44c97a692227ca468a946a52567d92a91a163cabe4e29cfb4de4335,
  0x4e62aad9a4ac336228acfc668c92bcbd95c9c3259a56d5f4f0bd57a8b075192513e558ab3486f22d92cd14b2f4999f94b69abc578d2a2aeb074a90722acd49c9,
  0x7da8d4a3ec889572529c445224ca6295156698fb33d469587b2acfb46e4635cf57b27127579fa62a8a25c8a925889eca128a9291637b24939f29f07d9d525456,
  0x28c5192a66c4428e2a92be47c8f24aa7a66a7d5e1e4cd0c92664a42e129719a9ebec12b2533509649f6b332c4a99a509663362225d4b4f5f2ab212495094b956,
  0x7669ef3f888cd4ac66a22a6bdd3342c66a42a4cdc85a4292cfd93451155593224aab266220aea7e6f6493f253e4d10d1888ea7caacfb66915848a12248f0da79,
  0x24f64f9562ace3432221eca36493ea9156c566a12192389ec51942a93149f286ab1257b9254547166c24ba8c5668cd5494b31a6d3c8d9213464a628cd052bed0,
  0xc984b34889f33157cfc534f95c549a5834a174724b4d84925216a69f242e360e7534fe23311f23e51b888c5a9d8d9b372227ca7e7b915a38a5c454752aa64443,
  0x253ed4a1074569a7f3150b8491b1334259229543072aec6cd17a42e9a444bd2169597c65d4e6242c56e165590749523584becd165495f731b183299267a46b08,
  0xc520e7ea544ce0e7bc94a3c549590b50da5454c583933495eea50f7a3a86838a533d7d41d92324496ba4b8f7a3af515a6c24679560df073dc8b648fb7c8f72a7,
  0x17a
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_1 : ClosedState 218 (0x40000102001008020000000000000000000000, 0x2000000000000000000000005ffe002284008000000000000000000) :=
  (br 151
   (chk 8 3 2 2 5 14 (p512 [
  0x24fd4520b61545214c90945484a0b3f19b2127af920a7cc9d57251522849fa92c9669fa4e98a2376329266a87275146698a7ec241a2cd1a92a62c4c7ccf55741,
  0x8d1d1af158488eb35354e49ac248aa9e261f24f424a726aa989129cfecb29268c664eab12748e0a20e7b455922328aab6c9416a62d2a2a95f2054d959250b364,
  0x19475155293aa12324ab2490d84216954859a4c9fa294fd14b1522a9950c24938a918a59644a72269ec9d4a67b446b91d21682a6a7eb5c52a8a9a9fa62a1da24,
  0x13744c41d
   ]) (by decide +kernel))
   (br 142
    (chk 7 3 2 2 4 12 (p512 [
  0xd15262cad3a9928222a95dad09334b5a13275293aa10a11a291a56cd25715048b459a50932a910952a267e29d0927e8dadf4d9b88757e4eab2a253abaa5a4f19,
  0x2442e89bd35a2a520cc124e548f24ac6926f5b3058a56c7
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 21 (p512 [
  0xeb3f558a319c7b3ca958a4443c943050df152a4c92267db15321ec48e7a448cc3487d535f69193d829bc7e8fd44a368335aa110b1ed4a64c643f67a44aad2a87,
  0xd90655912688c92253d508ab15675488cd1223f5568c9429a85d32e0b0b1f6494af4e60af90a63e87f7d9a27b2629392748e4b15115a6a4e7ec254a04f8583d8,
  0x668cd32e4e7b9febe2272b1ed1542440c9c52c8b9584197c9522cf649e2a247113244aa8682cd1064a9169ba46d79f8711f28894d828a58a9fd22ab2c2326827,
  0xb349d3f46588a7ca964e24454d09504a0a049364b3493a9493be62a24f054544527a49e0a2962a954ca842172b668a593888893274dc49d236ba6e9eb349bc84,
  0x29ac1467bf52a2263dc153a257134c50962a0c49c8885d494898ab24795293a62c645491324c45a4a24e5649682c96693a7e8b69317da130b3e54a2444950564,
  0x83272a6a0c4d454e913629be0a1f5250f653c15921247d3145791e18a7d37c149f91e89b252a2227ca9441e270508a4ab262a9911e4881ecfa37916c91822655,
  0x6752a4c92a82849072132bb2a3c9594a8b12752a6a898a83ac9d252a5fac92229a87d529134258a1c4a53146294b270710a8ea6294a4f139858a7939520716b9,
  0x5168288c9d2a5354a224a18478893f9476593a5441d2a4091ea913f4ad064a4d40cd2a47c9d5d2a41f54a0fb274a8cd47c948b8294d00f6694a7f20437a12828,
  0x9a9139ba8e24c22e1649a9434857c1d529582b3c4a83d3e465ac6539f32522c4490593a4a7c862a4f3f33c7f66bed4a7908897d13116bd8a6839130b2a4586ca,
  0x14544d531fd4728b4d212a2cd46299b373e429e6a4a8fb2712b83a2658d459b945345259f92b272f90f9929a3531f63694e7b93c1444e22
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_2 : ClosedState 218 (0x40000102001008000000000000000000000000, 0x2000000000000000000000005ffe0022a4100000000000000000000) :=
  (br 75
   (chk 9 5 3 3 5 17 (p512 [
  0x50654154aa9305a22932f4dca59fe88c9c529fc6b9fe8997d2fa4a34d1652c144247f528ab22c71898692a51f150351a57a525ae3e99e5352b0f73552bf54e95,
  0xe9522acc1528d33f49f4d471306120d2fd34c3f477195567123cc124a3f57a609ecde2a4a530464a0a4d4dcfa12f7fd0c7fbed131faa54584d1b4cd0ee89a04a,
  0x3f87f4850555a964a2aa82d44f92328b0ab1f4fe2f499b5e32232ab4264ea50ca48ccb5293782a763a29aa4b5c7d49489a4e5e54d3ee924be6aa57ea9c27cff5,
  0x17d3e5523f9f4a8a4e8acc445c2422434c8ccf32cd57a1a47b1263d8b263102848fa7f26e68a4e1a27b1f4ff05119199055350315528b6a6223e12bd25e20632,
  0x68f216995484c98c7f2a4595288324c5b2948b1ec529266093e3dd448ca1684a273709383a3252c74fa242209d489c5556bd13d35e8a3e8459f21fca9829a515,
  0x212641b5d1332c65a95fa35c29a7ca232565890b3488c75a2090919979ed961f5a23990c1ed969d99a94cf14ac947aa44547532e49c7f34e7e7e97499448d31a,
  0xa26549512ab07d1469f2ad9a4754a1c437a7c27a947d0f96693a8ecbc529f692c843e9f70506f6694b13658650696689a368faa52744454d1f54a01ccd4ec75a,
  0xcb1aefd4547f344faa50fb3449d4159a4c8669bc7f216379324e8e32f10b1be7e3fa5f470fe42ccd2747f97abf270e282932274cd8e9fad13fcee35ccb196369,
  0x1fa1bccf465a23f8
   ]) (by decide +kernel))
   (br 83
    (br 85
     (chk 8 5 3 3 5 14 (p512 [
  0x486b7711626a73485fe7754e965dc306a69a8cc1ce6aa9d44a2c9424be64e2ab235b4b6d2493a2634d4c6bbe4919c92744cf955450c8ca9a64cd4f952d7e2b2f,
  0xf4d390c74bb85f54e4e0e29ed2d2b27aa1a576f7f87f424713043fcd2294de5eb14b1a4f4311d9ad569e3dc3f8e27bd3d3745c4ca89f29081fe862332cf6918a,
  0x693e54a50613271f2528ff1c4957da443146e1169a9ec62b5c4aa0b2752c541cc3fd323d6285e823b79cc52a4645aa34b7b8a5a754d1172b14a5ed2537829052,
  0x91895232c50d305ae9cc536369193348c8d8f5fe294a794a7fc6d2198d2c8d87f1c5fe4ac62c6e624c525415199bce49e9f24c64654498a46737f89ea0a7b27a,
  0x20c959ae998f7
     ]) (by decide +kernel))
     (chk 9 3 2 2 4 19 (p512 [
  0xb2426293b092d63c8c520f05a8916ff4f8d72bc518c690905485ae0c72584af4249f63fc51abea235c7d92b14f62bcbd4242a48162d25250ca48cc14ecd5fa83,
  0xf245912bd8e87f9253e499479160ae8b44af62a0a298982c52a27c88f7da3245af4274f982916a2b24fa34c6b8fa15e4a7caf52615c31a2499678fb49d230f31,
  0xbd28645a92225f22566aa514a2964a45cae2ac908b2747da0a399af4126a92a257a20e44d04629a5324ac6b1a35f1075e98aff2b844a367daf4917c8c54ac8c9,
  0x6274b2a5fa4153520a9ad44fd15f7d12a3e60a7ec6c5eaa2529fb2b9396d29495c24a91094aa5f2712a51a4f311a62bca993c1452bf64a27a2a74b46c8b98a12,
  0xb528c53ee6e1f29913c9f4ec9e0a790891fce62783f87a732fa45c652a14b4b4255d9a9522a49b92346e9e1fe7ad71a63fd527d12f6ba3ca595313828a523630,
  0xfc99519bc31b4ca1a7c95a0a899f3359387318ad328c6f9bbec8895e9a94d26a9962895a4aa48cb494a492a529f49d4cb140f5fe9092333e273503ea55324f92,
  0x54648d965946797b5320b23504be8bda8a66de4cd5148d2b379195bc62a2a4560a4a8a53152b2f4deff07b7fa12cfa39412834913a47d743fbe43588f8289d3,
  0x811ccbe19c4c939271331d629520cd512a6268f12b7b946182d72369d2552b828c58a92546dfa46c28bdc4a9fb371ae958734ac9d3e2bd9ed30be24aa2678992,
  0x549ad2b0c549d4a7b0d668a8c132a562b2c9199e1ac0e1dc
     ]) (by decide +kernel))
    )
    (br 101
     (chk 9 5 3 3 6 16 (p512 [
  0x7a26125254e8fa9320a8f21c8b1569f628af15e7d23c8287355982c51520b6368e6a942c8955a942832b82a5f278e83d1f49127c8711e44c877d8c555a962a99,
  0x744fd8a66aad199787f1e44ecbd3d222cd1563fcaf54983050faa593a7c2bd2356cfa609564e5274d48f08f37926a9304ab528832a43a9cc7b8e63ca942a60a9,
  0x39a4efb085a4c85a1c8b3bc14829f2609f4f2a509e86382a74a5296795791d0c6ff5487daa7059087d106a96692319a4855248cfc4188635bfc89558af304792,
  0xc849a26d498fb424d107e87409dc929154cd1d345528922a9155842d0e49aac8b126379a27d95e3448143916771253ed528f13949502689f60a21292b143159a,
  0x4c58e83ecf27b3051d82a742a41f315535f6689c59a9126a92a2452d3d22c879f9fe0f6af9a88f7c821c7d44e7e7fabc8f3787da04934246f212688548ce4f1c,
  0x24acd1ccd110e918af0ea98a46cd316223347ec2
     ]) (by decide +kernel))
     (br 71
      (chk 8 4 2 1 4 16 (p512 [
  0xf511263aa909fa2b0528cfa84abda64148aa8c8c889af4da244cd3daa482a2651abd063cb14669071a5a63ec519f669c9e0a1274dd2b37c163a19a7b1b506d1,
  0x2c953f55f474651e485a363dd92328f239c1409cf6fb579073dc8324c36bf51d54a644ae4e8ea2624aa50d6931ec48cad5253d190e69142448a8c8c8bd265ae2,
  0x92a54de224f7455a61f546464d30fa4ab248741aa4484893dda64184a9eed320ce21a4831c60a107251f48a99a55295529f0c91bcf6458829c4953ec894f864d,
  0x18c3e8599286345666c919a18cf61cbec494a59f5924247d3ec64b4c554e8e21923c9a67b1a693448d3295221f4932952aaf0
      ]) (by decide +kernel))
      (br 65
       (chk 8 4 2 2 5 16 (p512 [
  0xd4e9131258aa0e44b347ca74349927d3887d5191b4c87517a89495fa4144fb3466c951317a388ea349b43795e2bd567e927514cd7d9ed8a41c27d9a369a5a2a9,
  0x4499408950a2369824e834a64814563aab498990f638a562da8ecfd3e475570512748ada84927424ff95a8c36cdc488913895b4ca33135eb143e5072259a1f2c,
  0x91ae4f8e29d122cd414669fd56d103daacd2828c14e82f93ed71f50944c8e8e22753766d336b869454731c5feab4c9331f5221c43d882a3a7b0e2af21d3aab2,
  0x335135e869a327e8f27b1054f9c51b4e8c124d2a44c9548abc7e8e2275054a84d53e9d2555ea32262449f389fa49d3917a829f2714e9276689d4aaac4aa0a35d,
  0x12112a90921448a6fb48c4e92b0541c90a4a3ec64
       ]) (by decide +kernel))
       (br 84
        (chk 8 4 2 2 5 16 (p512 [
  0xda65a62542960e4c8a53bb160a222cd2a26d1ec4457d5289ea333c52a7df635c6994652d44cd3eb446987e388ce09155af455bf4cd7d84fb4cfa15155a95a289,
  0xa3d2ccd93a8b2b9281ee3752aacd30de23a2649d135593efb07555b5c1deba398951aea34ada63f93f074cb144a90e488489ac9589a561a4fd2a31d368f61223,
  0xa517a4454a14aff91911156cd9f94f4653efb0fa4dd3f455f72b12b34d0b48d1937c1e660de98b5c49e0ab2d74338fa0cd51623617d83d9a66f83cfc1eca320a,
  0x950ee339073d9352f4d312a4650e454e213a52c14f6ab14a8a8ab4392aa31565191538a7c2549121c9f3d94751c8df61c435c51c1cde9f21c82a94fa1c45e9f4,
  0x20e7ba2ad3324348558e26f1f4a366855a95fa2ad32
        ]) (by decide +kernel))
        (br 98
         (chk 9 4 3 2 6 17 (p512 [
  0x94ae8e723378be4ce7ed707349dae84bec4751ba58533991549df613a52a4e399dc7195bfc3fcbe53d2b4ac4d563ec7dd3d2b0fa38a0e6f0e63ece2ab3053e99,
  0x7a4fdb457a0f450f64ab34e28108b21c9d8293f5244ada63ccd52f20a69a547d518128e67d8fa6f1fe3fd097d848916fb898ff4fd2b83a8d7a2728ad3d271cc2,
  0x939fe9583a7c0872554d3fd9a17a9522ce6ab5283babe0e2949f24c55a2c4ab4e2a03fdf697c14d33babc15e6f928134d6cd48c66a55f64f916ab3d8af055905,
  0xab15e38982688af1f49393f829474f0d2d169868a548b558bd2ae3221d0528a55a129524e288938c668c144ac44de9117d1f5253d916a57d87b0fec11f4489c4,
  0x599a4aa515e9d1167f2a2ff0e23cb346698b88a829a97a828af4589d3fbee562946092a38a1c295fa608e2439e4182688de6b4e9fc669412f5154ad194aa2e26,
  0xd212ff2474112a7b14a8b3c8cd455350cd1d4a53dc44bd0d30506694711348f238a1c246cd4e9fc57850e2284a4a85b344ac567e60cbd9ba2df6424455164dd1,
  0x2f37c144a9223dbec7d91648d1544c4a964de32a8ce2bd0d2848de1c525424593d8ff1a46f14a754990520a9d2950e22a4eaa68d8ea4152a6917a8a8ea714591,
  0x1621c4599a439bc519e424f0b0fd469529a7d57bec338510f5460ee9d4dc529ec3e9466737852a2c3ecde911f41bd2a3e99c48891518d33ec73459ecd20fa1ed,
  0x23a93b453326aa4a56af44c41e663ea4a790953a93abe913454791cd
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0x7111275fa8919a938cda789f53d35264a52170519b274a93d44bec2959a7e9132b272a08cd24871a7a3248c6f19b4f4a93f4e52753d120a2cd19b3997c4d56d1,
  0x7b2ad4a1934724d461eca32ad3f274ca54424914a8fa8e9271323b9bd1d529051234bd0b8299a7b20a6d294438952947e274a5378be4449d2967e14b053f5327,
  0x5050b7d90b82abd1614a33c1405a2652af4c1182c93e8d30e69f32427a9491a7e3055d9a8c12c244ef6a585c142f69652956fd0bd698c17d8fd55ce44995624a,
  0xaac454a51b55619cd34155e60a4c4d5273350b3f5567b17a34d8219a893d8c12f4e283a7cde4450b46c7dc4c42d563fb34038ee730cd414d35594b1510b4bce2,
  0x5463ec82abcbd0bd82ce42d8d61b49d3d90551c9c37a0b15529f47e9a617c9d455929a8859faab2bc5e95f0544442d56a514a877d8135a68599a938691e4717e,
  0x43f9265347117a45bed5e4f946cd23a90921414a246c931ecde24a1ec7382a267b873498fb34d1244cf713d22bd12627e8d9f6859ec5b829fa9d579213f4cd30,
  0x54ea15e4f9d66a2652f52c9c529494d4a5278ab27cbea747d956a5938ab399350a32adf6a59cbf4978d31c5561c55e3ec89abca4aad4b151274e94a29ea523c7,
  0x1351d452932a99f62ac7b3ec99279162bce74b132a0ce45
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_3 : ClosedState 218 (0xc00000102001008000000000000000000000000, 0x2000000000000000040000005ffe002380000000000000000000000) :=
  (br 147
   (chk 9 3 2 2 6 16 (p512 [
  0xf424b342df614ed759c89bed5734d61918c1574732f5238294b0874250653aac84a46fb1a3054ad3e2264894aad14a23d0e305471d1ae48a469d21252cad42c5,
  0x1cd79187f29d2b15a68c2df627abd28ca53042552252a9cd182820d5b09354d724505295429f0a54c69eb3abe27eaca968ed3d652f6aa57e822455f106876994,
  0x234ec746792b33d1d5386f20a53ade3f9a455c7498c2dae42ca907f48ccf42e82ad4890928c56c2c5392f1d52af42b616958b7b5c6abe423b04a79aa56cc5561,
  0x14efb91a742455a21260a7e6ba941e48959ab4a7b55562d6b335e46182b3182831566a8ea911569599e48c24d716655a424fd672cea6a55085490eab25655d3d,
  0xcc1528d311342c539fd5a4fe7aab30522d50a16aa221063faaca9438ab325ae192fd529093458244d3152d2b1aa585f298d74559f26ab069e20b891136aa0b6b,
  0xb2ccc16b90a52cab0d1aca8b3f3044ac250efd1829ec1488a1285966518c9109599826bc2c64d4ca9a85fa82a94a0a7e608ad848174f236acc508fc9e95aa8a9,
  0xab33c9540ca9c24558c148d5a678a
   ]) (by decide +kernel))
   (br 142
    (chk 8 4 3 2 5 16 (p512 [
  0x629e9fa8d133dc1ee53a2556b31a6cfa0d14116a52b542195231a2599aaab03445d2b702ab25d4a6ba9cfe2b5a62aa4ba95521a243952ab34ca135d3a4f57b21,
  0x952c6b45d06ad3448c9a68f1093dc4f56a32b343868b14bd465ae5ad0b14fabac69fa8d235d212426fa7b869bde3257c8c8c542519c2b04afa9f5b29ef94fd5,
  0x95a9642ac74f213176089899f4b2462dea5ab92e4ec254ea12169187edad1342d1712f09508d11ee212ab27d0e6b8fe833f246b1a9e678cf5191744ca909ea09,
  0x65f2527d6b559a64bcd727c53daed37ed2c91b024ad0b4b9faa590b4ada75725e15a994956b0fc53d5598bf517a58b325c7312b1067356a8757848264a5abc24,
  0x122ab34ca7059
    ]) (by decide +kernel))
    (br 162
     (chk 7 3 2 1 4 15 (p512 [
  0xb89a9a4eaca3ed410873ed41246eaaf8ad490c984a27430f789a435d568513dc274fd64a32a553b54818898be126987bcc4b3a09f635d092faa6a9632c51ef05,
  0x4fcb293e42d0944d65be93f64c5c0e68be4d4d55a972f156c1ab69792f98d0460860c4d4aa0cac5052
     ]) (by decide +kernel))
     (chk 9 7 4 4 5 20 (p512 [
  0xd089bdd03559a69d628c920627d03bea94910b5a128948c9fb99114269ed7242485ae81a12294d71c556a721269aaac51574fc48ce6b9d74d78492f81d057b31,
  0xd589bf5252ae44d117ea4aa514a91598649aa485137dc242423690aab242635691327d25445fa3f4654ea954e08f4bd1313445ae53d4d14b52a2640d0950a82a,
  0x85dbca0b36494d5505123ed174fa16978487dc8d2524445cc242b069f3f1fa5488310e52a5f13444859f664a9a324fb52c942249f576127b95d89b555a07ba64,
  0xca29c52edead2754ad5898a527d0912f55c8dae564b0a32bd82c84919ee909213065ec5cf73454ac09222824fc5d2309f45d7b216b86ac8c68a7ca099291a26,
  0x6d712f5bf0281ab70960881ade4ae330941511ab8871835318a8cab29ea7c52d82a99f2d70876aaa67cc4ebb4f14e4bc9f14eb190ed55692f27ca51f6a75e8c1,
  0x45ae2aca335cd14895b33e7b5d1ae1ccd78cd5c419f62adae874fc2467a967c92f5bd031f667ab75184884c8d4b534f96b81432b9199f5152d4e3e47ed444669,
  0x23c59ae3257b4da88fb4ac2f4d7284c597abf19ab93d12243a0c85a56a32c6246bab32466ab049782ad0522528a553af59e11c39c947e98ad767c4ad195e9023,
  0x5e6945067a47dbcfbad889afe9e8b347dbc4658291d7eba22ead040e56a135e5eb7c8c40ca33de5e47acc21c99569034e95b5ea2447a2653966a512e192ad1f7,
  0x45c7ba075f23c8c9fb2f1a229aa5b0aaebf62e62a0a919ef590d23455d959fa8b983296b7d64d712f8ba945bccf95bdea31324646523af9f6479231bc7f66e
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_4 : ClosedState 218 (0x800000102001008000000000000000000000000, 0x20000000000000004c0000005ffe002280000000000000000000000) :=
  (br 142
   (br 85
    (chk 9 4 3 2 7 15 (p512 [
  0x1256334a56892362c9c232d77ba435f378308cf2545c378c2c516641b4462a64fe13252b14893446b98a39c4417a896b98b49a7841b5cc54f8cd0deb331542a9,
  0x4e249fcd326656a1e4e49d4b2127ba9b492a693c46334f119509329e9a24497a24448a962353868b1468a12439126bbf4426dea5c64358ff2741a7c2cc8da42d,
  0xa51424e8ee4b966cd2862b484ace7ebf8d108d79af8de414cd50a4487939fc16d2b514deaf94929769516363de124fc5f516662caa735da614630492516666f1,
  0xa33412868c9ee915983989989a858b0eec5344458de244beb39584e942cd28691419112752b515094847ba8a8da435f538465552867a4ac95acca1908b329e0a,
  0x291d04bd11245906477e86b994bd62850b5da61a244c8efd15a688ad1dcca5ea56c5166669224ad8a15c9cdf3f28a909a246d21141569ac779f890a136f09d4b,
  0x49906d12c67726652933629fa8dbdd3d484898ad34435d1
    ]) (by decide +kernel))
    (br 75
     (chk 7 3 2 2 6 13 (p512 [
  0xb09f569a25cb4eb23f58b12156952a12cc4fdfa8c96e462e491d9c5e93252a3cb388cac5c9ae6690eb184793e679ccd727f13216877e8cd19b0b848ad2f6428b,
  0x5e66464a145d074f8aca0c51c1cd72cd0534eb66b052ab54628e0e899ae112d744d2655c9f91e88a65670b11e8293f33cd115269a9cb3498932cc59a662e5430,
  0x1271137eb043f92659a744989f9a64ec9e4a34c8cbf62e4
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 17 (p512 [
  0x31463153e832863241cd1314a719ea117a3e53e50a8c369071b4854fa0c92ace0a1eec52b4538da479a25987cb149d41c1532264b92163469aa2a92a32cd4aa9,
  0x929294954d5f9e9634cc931648147a94424f7529aacf0c118b2b538a55c8d55694b93a7d431919e9593e33c9f5190e2b64248cf91076295a66a7c9d5092549d3,
  0x41a9c7ba26ad08b918c534e22a35e892916b9244a9c445ca0455e4648d22182c55ccac2e4874192b52d3347d6c99c2d3e5154d29aa29e54952844a1c8494f426,
  0x2749591e988d5264a57b860d3e2635546fd508c0a473346c959f2555452cd4a314bd2568da8a7ca958248ca3284834ec9e0aa7113166872b5aa2252322c4452b,
  0x70e46f33506ad11ed34fa84245aa354c52b53e27d02494f94c8990d522d8a60a44b995846cf7a7a0e13f4b4ce5629612c514aa591343062dae5614b2ba990727,
  0xe90e3351211245a272b55d4ab33150235c6ba8ca989333e4e505074ae16b3166309161bc69a3c7f39ab53235c1ce5641e16314a59385294dfab910b2f91e4388,
  0x1224cda426930b08b84a6685d0c52e9a92aca226516256733692fd1ae5c9254156647c9d4a2b4a087584a270b0cda0a122ccd328d5a608a55cc9c93d0d9e2143,
  0xcc6ba4211e911324fb04d720e91ae44fb4546424244775191ebd06347a6420cf29f5693f27c6baf4ad1168bae53ad312756889598334deafacd261fcc124cb92,
  0x9ae4ea0e4e85af4518d645849d8b0735cde1f2c51fcbd41862a1733346e24ae42c118a3ca160f2a53554624e6f3555d5053a42c528c59f9bc4f106b29ee8f4ca,
  0x6f8598aa524e41d2311ea322cde315069f13f45a6641a363147f35c62
     ]) (by decide +kernel))
    )
   )
   (br 79
    (chk 9 4 2 2 5 18 (p512 [
  0xb2324ec9caea7a154a6a9490a763246d1985ae4cd19a25c9d20d7253aa68a34485a9ed716f42dae48853465432706e6884658f93c8daea71064a9a266d155705,
  0xd7a7895a373d256cd2367d93a8449dae974983f9261f68d9f2bd2754e50946d7236609074e98a2748dd3e3213b2731ae48d91b314f993aa43157254a1d063ed0,
  0x1f69162c9c1ae0ecd3782e5f6359af274b8bd27e7ba42d7055cde3cccd726bd3d1614f27216ada9ed707d939ae8f11ecd0f74794e7309d93a161b582791ae334,
  0xb54b93c91b49ccd29c3f5ae93aac55ab466c24b9a08a5156d5334b907f3f59a849327cab5424252728a93a12ad20423cd788956a0bf4d58ccf441d0b5c8999a2,
  0xd7218b0953cd75e897528a294b1149d095050251453d5a6b94b112f452cab88c9c5ec264a17a6290e52c25ab191567e9aa24ea53344a9327c8cd42aac93b0493,
  0x88ad81c25062f4988c53f64ad73549153aac7e99a3f4a934e2e336121aa52bf4cd448a69aa66c960e334a699aa52665614a849a6a0c94fd56a846289199e6925,
  0x4c51a5645c8e4a22d9a21c3fa94cd6aa5c5e90e909221ac43b45410fd3ca54938f28ba25ae2b4a913a5e944791fa939531b1a3210a9668e25bcf77eb5c959126,
  0x953c91b425234c456b54d71125fce66bc94496168da4727518ad2e4a52827e94a62c94a0b550e15b1790bec8b8a5b08ba2b4b9419ae2f498a4e84ab4d717a56b,
  0x28e231b14f5e9466891b53c948d91629d224392346dfa2f4ad92c241aebd2a4ad21d0992c9c7e98a48852932fd354
    ]) (by decide +kernel))
    (br 130
     (chk 9 5 3 3 4 17 (p512 [
  0x6972528f991aaa9ca764e2ac5dca79caca88888cad234669a690a78da4af919abb8cd284a367a0e335f341a793f2825d5a25cb3414ab98dd342e94e5ca768aa9,
  0x424e4f0b5eae43ee36928a568923b9a0e3ecd118a8caf6265443faab2544495a4a99ce455d044954a20d22505555c8b953af4679f655855a4667ce5259fd746,
  0x52c9c20e4e669ee913faac49caa85840c650b19d93b3542538c51d4b323289a4293d4c4ce9b0b5288519e830be6698a3ec97458c5465066919e4b8fb46e4e62d,
  0x2f8990cd2952593a66c51535054593a370b0d68587da8268a8b0b2566b20e4e9090b9997e7e247214ad0b1f243c4c6284192497668e6284c526553132629a50b,
  0x3529aa2450727167133f891294d73dd3309d8d8c195c9e9e1ae52c9d192261aa5d5944ece49ca964eb3a2a9c6b860c9cf7628c1296323351908653c9c93a3333,
  0x60a5519664acf44893f5194a9d93b044fcc16b90b314954983ed2b379072751af48da261cc6bbec499ae5e94a2959ec10bd3e59eafc6c4193947a764e48d1b15,
  0x2f06264fb13a52be55342c9719ea1488913553d44c88abf1b2729d216a9a9656244b9b42b5ac6314cd354f35d2729d05dacacb3da0c9c53e36466425453d4662,
  0x48cc5272a0a8a62c6d2124685b5c2758a67a331312a5293a918fb4
     ]) (by decide +kernel))
     (br 158
      (chk 8 4 3 2 5 14 (p512 [
  0x8e4ed5a78a5494d515a6891345daaa9bf4d30cd8dc9e7eab0a0c9592558d72e46bd04f9355a62445cb34c90cd7d9926991b9287f55d064e53ccf504d51a632bd,
  0xd27e1a4a152a8266ae4324b19ae697e9aa465099386aa22fd1aa7eb346a99b2742488a4e84d047b8a5285fa22f53506124650993d7cfe127669fd1934c668afc,
  0xa5a948729f191f659c9daac119a69a3289888d95597e9272ea32506fd264d224e7f7c8fd19229acd42a1c9919b25a09211468d91b4ae8235c9c52e271934daaa,
  0x6492e509aa42682cd22644e46a69132266bd6509a091328325284d5a9bf4a09416ac6446daa7c95f19f1b1ac33512b2cae832713a36aba688c9284
      ]) (by decide +kernel))
      (br 162
       (chk 9 3 2 2 5 18 (p512 [
  0x8df225cb364b349891ea794f3251766c4c6694ecf5497222f111f5191930913385952439124cd1b4c485952c933e22cd1923a933252368ca4e4662666b555b41,
  0xc48dc24898fe43a17272166a8aebf532c92be679931959862b3448a12b89aa12ecd3fd7c66a1233509599223f5256b92568cfc6995fa6a334f558953149112e2,
  0x162e2beddcbeae25d2c6f712a891ef4f1213c992872561fe42cd286629a61fcd342d9245ed33127e85a8f1312a9096589c6492c9daaad256425aa7da32355134,
  0x494c535e334d0a588854c46ca46c1959267ddc8bc859a3251115f445336499ecd314be94d61d4a8893b2514a8719a89959335255293f88aac98a125751192a66,
  0xd576ab346a85a54a4fd4f6a9f31b0896a99f257d8688d13f8ef5f46c314cdafd3c494d5489a73f5585394a7d2aecd212fd648d54e4b93265657c3e94ed55950b,
  0xf5991151cf92e59e3e485b337107db1483254ca48966444f92fcfc0e6f988d3c88917345f2859fd560ca3eaa455c2c89131485f68ba564ae4ab36483928e8bca,
  0xa94756493b5cb93148bd7c445fb3f858d72625bd4f8992249f1ad57ca741fb136a8d564844d66d5055c4daafd13962a76161eea7a26d53f46ab268f5d1f28586,
  0xa711424c90fb88925648aba94b9324ee644c9446c256503b9a570b24e22eb32ac8bace81a96fad521621711548c568d949c8b988881a277d089a12a72cefb176,
  0x7d9
       ]) (by decide +kernel))
       (br 170
        (chk 8 3 1 1 5 13 (p512 [
  0x9838f927e6a9f31b27e54e123e622ab52e9f251699291b4959a335533e433cf98de1499a47079887ccc52514664a4b1141e9e29c6aa6692aaf310b36ad06134d,
  0x9f8553e63392121f653af4a55c8a5508acaf429dab0910b5e9aacd19a5992753a942961266b1485a822f5a691ae6c214a919a759444f9688b348ca11926ab350,
  0x9d2312a2ccc9b094ea7c24565119fa0619ad519abd27e84ad689c29414fd113555d54e9f310cd1476ae166268d24505112f67e2ba3eec245c4e4642cac90b445,
  0x4
        ]) (by decide +kernel))
        (br 166
         (chk 7 3 1 1 4 14 (p512 [
  0xb1ee8dc94a3bf48dddd9f310d33246288b8cd947b99b53348bd1f4c5a087eab331464f7335aa54cb935c6a9ee668a535d5614acd35e7ec511ba09f2a94664b4f,
  0x9055b464ad711e14acf519ee112539ee5f21cb30895697a51c2d53216cd928b5926919eed5a0c2440cf72bb333164a1af331f2f7236fd2fe7d933bbb56be1f31,
  0x42c57d4a678ad4adaa6497b25524859fb3
         ]) (by decide +kernel))
         (chk 9 4 2 1 5 17 (p512 [
  0xeebd5ccfe822ac5762e88d64669273358a2654249ccd98888ae450b342f4c98dcc448aac666bd0428cc52baf78499a8c8cd93b54ac88da1e4e52d116bbe69f25,
  0xf8a99394a939674bdac851af573273dc265fa3e5234657ad70f72e8fd11e67c6c5955240c9d9235d0b1fcfd5e87f6ab3424e5e9ab1b48d11669ee45d274c5ae1,
  0x2b4b36ac25311226855a5497a4244a92e51c9c939a687a99a212a51c9e570b1ee8da62b1c8c69c44f967899c44cf0c55e8445572756be5230cd9896384a4ed59,
  0x57a5648dc9d5aa57c96329cafa427b9fc59a8e5f512909ee8f059acab7a3d5f85c9c17a91426168b87bb3aa51ef09afcc457c8f49c3f90e47a452b56966cd6a8,
  0xf9fd9aa12a2b79f624e7f23c99568cd2253b112a6958d7b3435eb293dbcfe42452ab4d747b24b786ba36394252a15a953faf616264bd2b22ad8ad714e49cd731,
  0x44d118c9ecb3910b889aa17aa4b350940e820d5a0942c89ef3f89a4619a336e6a7b54af9ee91867c4cbd48d5b41aecc46492b8892b54c7d99125543afaac272a,
  0x9529c50b147393d7612193758cd04256b32f59a21ccd49eb25c88f3dc504d12e6473f232cf0faa0a847dad645ab2346c65de56cd296d725668a82508a4b54bd4,
  0x19e54c628bd52d94d26a96551e93192ea595ae12ac5ab2ab324bd0976499e12e7554d959a18b2b256a4c6c39a269f88718a43cfccf918
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_5 : ClosedState 218 (0x102001008000000080000000000000000, 0x2000000000000000840000005ffe002280000800000000000000000) :=
  (br 65
   (chk 9 4 2 2 6 21 (p512 [
  0xd07316cba4e8ea77508ab35489b1522314d51aab34c83ea646d27c64850b25f64fb344c8f6509729d5489f2bc5cc4cd707b36aac688ea64932a918a54acd2b05,
  0x817c86b889fafb4f8648b37d9bc0e992ff02f7da7d32a91029f8c66783eb2cfb0af7d8b237aacc918ab94e966608559825cb153523a3ec653d0559e8c125e329,
  0x579ecea505192bcd21dc33b149d408c52548e9a49d19a4ea05fe1464abec6f27ea1a4e2b473a2b347d27424c9d57a9f2515a4fc6f3abf5923447d1c4532744d4,
  0xcfb8bb56329f2265991313cff27e1e5fe9f07eb3c6f9facdf66084b92a6aaccd76491b69865ab4b318a56c6c4251316d5afb13e40bf49550a644e99a1466f2bc,
  0xd8aa4b3333c5152733d5ef909d288f28111746d5ad57d8d72e47d95e69b542ae7a578af44a04246ad579ae6abe5423147e98a3fdf66bc4462a2a3e92a8108925,
  0x589a74a09a62ccd36a87264856b24aa11989966d56283d4644e95efd12351d4b1ee822b4aacf326229507eaad3a4a9721c4629fa2b4fd1e682ab2b6d365827ea,
  0x7509558a5aaca3354de354114d523a11a058aab1aa970fd559726f9f897102ab2e5fe1ec409faab19a7e8fd55bec93578af2620f63a84b14a0b243149e31672d,
  0x55b150207762c743e51d33e4e6aab43fc97569c4ea2ccaf12564c9c474ff6ac6457b4cfa2acd52b47dd3c27a569ef3f518e66f22ea38ab2191d355eeaf7ea844,
  0xd9fd9d2789b3cff568d559a5c698cd7d87f95632464fb45e261ee5534c7f8cd6a9c59206e17cab33ca6154de2ac8a8eab444d1d5698a5d7c8388ba552e4ab11d,
  0xc93d84246f55b14b31f62624e1babca7a46399bc1e5aa9386290bfdf6ad2e4455350f23292766bece2319112ae32698fb62a445c8c903251
   ]) (by decide +kernel))
   (br 86
    (br 140
     (chk 8 3 2 2 5 12 (p512 [
  0x796e2645c8b99f3524b3da289718bad1965b2caa0d14fb938af49cfb99b546294a7e842a6a7ea92a55754245d2f4b923142f75162654d270a9b3cbcaf33d671d,
  0xcd099a87f94aab27e22c530246cd25053317d25a28a344cb384916144891339aa42331227b135289129f52c544bd967d9213edfe19f354bc33e6a97eb490a5e6,
  0xfb2cc1c94da2a9e93a94678a559b249387b14b23494baa4b2f2a592514954bcd2fd0a14
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 19 (p512 [
  0xfb54f90cb4ea16265faa9a662ac8b2a636266123350946e2afb2127d956424ea428649fccfa9acc7c9972309ab25232adfa6aa3a3f51d8d93149ccf8ac4d4341,
  0xf28a9a434912658d66482a37f89c44c92ccbe4453e97bf47d837a7491359660d6d122cbe11515449fc629350d3313ed61889f20f3593ed3e17cfe4965f0b5583,
  0x1d4853ca7df606e37a8c4a8953d8d64b8fb57a12b31914c8d61fead8de32bed471315b17d6635898a5e0b8beb389c6c4b8b34ca2d923547522c9a89d44cb38e9,
  0x5423ca7e66fb16665a4a1fd3e6783cacc971469392e49533144f219e634488953c793fb544ba2a8483a19e579446f25d662bcff3d87f2bcff45a645c99e8b9fe,
  0x33126291a128d9234c5477ecf4649464f89f2acfe28e8e35c9e9e335352a462952af1aa54cd56295354a86ff42c529773561285c9c7f9561fe71214559fe752a,
  0xfb145719625cda62bfc4e94652abc3787f42d5e1edfe99938a53fcab14b8ba468d90b1fcab93a842d916429e53e3f46788abfd3f19f439ac8c8aa3633dfa28d5,
  0x3642322bb8a354cfcff316360bb3f2368a8b39090a142b322cabbf8ab7f8bcfe44d2305e7f1675b2430b26254a6a62bfc2ccd22b94a85c5d5e166429fc92a463,
  0x88a12928decb2cd8a15e4ca36b332c44e3a64a75432313548c91b3d259f935131495236482b933314952350cfe2a4d50b48c918f6cf3fe1245c26aa950e7f153,
  0x929ef3125e8bd14b3c9c17e2e116b34c8fd3ec4c29497658ee14c6912fadc6c8b09e689674892f4aaac1a51d9fa5e975987ea4ab307f6596645a5cfa22e2f3fc,
  0x495114f48aa375911b
     ]) (by decide +kernel))
    )
    (br 74
     (chk 9 4 2 2 4 21 (p512 [
  0xa32438a160713bb5d272948cc4d8a49da2ab18aa693aa92bcda2e4a527caf15e8b1165c94a54c4c62b5cfa53448e260aa415164f3d0da49d2f8992552c656705,
  0x3c2961289b24938d52a6ce2fa84ab8c83248938b348588984b552eb310a22c733b99742cb97d9131a269aac4d2bcb99e89f0ff22ca9629727b44cc11ae89a5d3,
  0x2f9feab18aaf1fab945c4c6a94349c669c67a1ab4149499448c95046485f93a166f1aa2a5924950991cbd5633c7ea4f67052aa4de55a25f63f5432873949d423,
  0x55719284d32953e264a5132629dcb957bec40aba1af11294c526b2f2bdfa465aa4f44897d421faa53262a3547ea949ea244e47f7e8fa4ea84c9498fd0d725cde,
  0xe428823582b8df3f3fc6b3b9a2c502314c8635aa48da2f19152274cd628a568c9c2f8d6fd24e909130b5589d0cf7e8fea52a4345565c99e295164ec44d54b831,
  0x771fa8a9156486542ca1c8cc988aac99304b90f6152ab27c93919faa507b528d50a
     ]) (by decide +kernel))
     (br 62
      (chk 8 4 2 2 4 15 (p512 [
  0x3a9e7dabc2787b9f889942633ed5e3fa654b0503f515a0bed325093e528a514a8c99e66942b309962b4e0a28cb34b81dd9a7eacd9213e67c14a53e4c92ccf6a9,
  0xe99a2cc771f665b355e32cc94e9275c85094c790ba62ae53e3e51528493a7e4758ab34c9274cc7b102c51a2acb12289030b06f0f48ea144299727b6a2a3daccb,
  0x40a945988b529fa4fa149d8ca842f9f6859a635c8a9fb23608d55987e8fe89a948135450ace329711625e8495ed50896ab35662cc13cfb1ed66d552b249e9198,
  0x4c86d1fc8514a3695e9928c7e8235291279598fd1fa8ad3572fb1393f54a6693a3549d69852bf4cd19e294eab3266b97d86f49cfb0a21c9ee1e526094fd4588b,
  0x102858fe1fd0b204514e912af2e44e88b1eccb5299e
      ]) (by decide +kernel))
      (br 68
       (chk 8 3 2 2 4 14 (p512 [
  0x97e917424158fe5d295aa1899f89e284d12e64e2e52ea587b54bf5f69d0b35282a9421ecf95994654a9450b55f62923ecfe938fb3dd42b3648fb32cb33252ecd,
  0x5cfe2acba2cc599edfac907da2efd42cd35092f0fb179fc2e9e51d11d1791d3aa84991b56632582d50fe2bc4963a1a4caab26440a4a32932971aea528425e5ec,
  0x236b303d549a23faac2ccfe54a4e0af32c2c57a7ea99ec9f7e9a2fb0fe1554227c3f9966baac35e5e4fa85fa1092ea4a7ed362b190b33
       ]) (by decide +kernel))
       (br 89
        (chk 9 4 3 2 4 17 (p512 [
  0xf93bec9ca7a14252bf5926a8d5142294d59e9a2fd7d98a086b79272724e54c748e8dad51a2c582a64285325c891444cb14d3d2149eb259a504cd58442c65aa97,
  0x66c8531858f73f07b9fabd4a414c919e7728d52424ab48842d9a84923b9cfd1945c67cf542334549433f29452afeaf3f85cc6f66a167714ad128b3d14252a16a,
  0xee091929415491b7bb3448d0b9f8af9389fc9509ad9af851fa669573d3b8a4a9414b2fa48aefd1099799e156a5cbccfa98a582c747eabe32a10d522a55d156a8,
  0x4bc93b4452972689e42c87e4bc214ba65db526519bc1654ac992885b346f1467b2446bc6c91c55160deb92268eb14d5a0c1482b2655a4619a852950548c4294d,
  0x85f3fc8c2fa4e12745d098ea7a59dfaa53049197c64558de9185518e12929232c27f247272691950415cba4c6472554982c914a519223c99a246428a2a5909ee,
  0x14b14852448b0a5498be4883454a629dca5d0d272266f97
        ]) (by decide +kernel))
        (br 137
         (chk 8 3 2 2 5 14 (p512 [
  0xaaf08bbf51527247632a10fd45946fb0d197a170552ae4344b925d4a508931c4529dc4ba85fa2ac35b14b93683f9b4774c5233e4972843b89750a0a5ca4d3aa9,
  0x8826b5482a7497bf4828e2859fa530fd5293a415231913a5289d3f5f677123629414be323ba7b1d50aac528c507cb54a5a78fdb3a8596142fb3b8fb19621a853,
  0x4ca0a84a84c911d246fd509928b22e9704cb154238a8c7ea0a504650ca3d4e90a1bcff498379a2fd3b8e24
         ]) (by decide +kernel))
         (chk 9 5 2 2 6 19 (p512 [
  0x5ae445a644598a5293a22a52a16cd274fd3fc4e9fa7555bed4213a4090a2147136aacc9284216a514a309467b558b66993213a36aac9933da233d42fb2e55277,
  0x3cff07b3f58a9d7d885a4e7f8a6a51c42c9f618a61369023c86d1ed3a3552227532cb2e55e0fd45a947b8a57f9f25cd1916cbe2945d1c45f378a33f49d3aaac4,
  0x62a9471215561e57222d3349c0f32f1bd3f0f32524709629fa0799399b0934cd13f53a3f49d4282db251bd8a7ea949340aac49a16b96588b1e46d127629bc2fd,
  0x52e20460956a56bc74475aa17c974286b9f6591f66aa054afd20a42592325826a8a94ba7632a10d3628795299222c6f146792047c902d119710b288d65d0d67b,
  0x28beab2e457bf4415569da799432d4a4e9331f26522e99eb5573d0f955aa5f620a9298aa515e3ecd72ac649754b3d1022a74b2a617e2f334250320b27529aa29,
  0x93a2664cd393dc56c5133272467f22a264551fd418e93a65a78af1239aa9491a767b05658529274cd23829aacd1566aa74a5bf46585f3fd565c8ab4e89398a8,
  0xfa3f9969e34c7f2ac649824c94afd9e923274455aa389027c9233e4c15797252817cf948e3a4eaac99294cb4f0d53e556578cd2949d918b69f2ab2be833d25ea,
  0x1ecbe29efd32bec4b88e9e4972f899cd4630bb1d3288eb5e7b05528a92147ea959eb914342c82a7556609153e47caa4c12e4828fe7ea942145d379a638972609,
  0x6ba4c8b1f614d6134505464fb4e9829f0f2919824c857a4424668d5451bed56a92658a711051b53a1b482a74be3c98a21668a8ed73fc6b953231154b8f60f29f,
  0x4144251145d1b4959a7ebecd70f64098217c6f42dae217057da743fd091bd5622285896ab
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_6 : ClosedState 218 (0x102001008000000800000000000000000, 0x2000000000000000840000005ffe002280000080000000000000000) :=
  (br 75
   (br 137
    (chk 7 3 1 1 5 12 (p512 [
  0x28294ecb1157d85b418e650996274a5167151e60a990a7a18fd4761642c7517a5392c8e216102a5538fc2b4b9476165b318d71fa90a2afb4c899389191c60a8b,
  0xfb325051f645d9267cfc649e4569278c9f7090cf8485b318848c65b408ea8307d95a16b307d98cfd56972a51722a63
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 21 (p512 [
  0xe8de538cf3259a3252a4fcb952c9c334b32e67e4a9a745065a94c92664e32499a2a755226693a324ea9453a0e6bacabd0a59f9a64e8a8b2c914caa44cace3b05,
  0x1288af4445075e883c24d752a8e3b190631fc45ce4a5a9dae2f41bc7d9399ed329453893af45d5299a4e53a6308b5299e508a532d3b0b5c8c92656625e8390c3,
  0x28cbe2cd167d6a8fd45d27354544612455a5c8fb41d4665c242e5ae06b18e5e2b52a6d84a2c35c82459969d528569166584e996459765ea525e52b3c1cc919e9,
  0x5c883b5cca4248b8a84eb5d0a424592052a1ed2707b84c54fa25527454d7489074542555a5396709215922a3270ad1957b0910b5ea459e324bd22493a0e97966,
  0x55292748bec93b2467e8651d3f7d8fd45e821e5130956c2c26266a95163a90669972548a52a50229532a117a6a9092e4f22f49397b092e64217a6b51c74204a3,
  0x31710941ca735cf65983f9525194e739586b9ecd635c7145cbc4852b4fd0733d726589528c9591267bf492b5cd532df6117252a5922e49159895ae4990515e86,
  0xcc99a835b14a5994e84cac84a7e34e2235e831564c1c31828a82b92457a3f5351fc5c916659354a14ebd0da45a9502295320b6b314659c24a72942b59a84a2d9,
  0x479387f1c5359597d5545653d7d8f747698135354d393a7eadafcad9226a9e932fb26ac90fb93a0715a0c24568ad2e4d526690d6cf6959092e5164fca729b214,
  0xc94d799835af49d264fd6983794a539af2764c441aebd354cb93a5632464a8250dae699415c8fb598d365c9cbba5664cce7e35d17150e214958d331a59a50e7b,
  0x12b0c8
    ]) (by decide +kernel))
   )
   (br 65
    (br 137
     (chk 8 3 2 1 5 15 (p512 [
  0x8af5528106f5493a4a94e29daa33cbd356321f403a9c5c9660a2a4b950a4c29ce66b8354fd1a4fa355238f0cf18cfa5b7d8b32f4a71662cd3a9135e0a2b54299,
  0x14de1f44895e5c98a53d2cc7c6cb79928ca0e8b0a94e64e8ea6b0531af433cd515a6bb245cc145ca871e579d420e67a9d7a488c92e4bd4a891578c933d4219aa,
  0xa92b64e98b34d709d7d8467d20e668ad53df22f8fb29d096792b46c8b47422c9dc7bec538fa6bb2429c36aa49d93c
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 19 (p512 [
  0xbaf45c8a74c8233d8d54aa7522254465aa64a044e95f193652369594f395e89d245aa7b13a46d4b5e9aa9998c509025c92a750d54765641c8ecacf68da4d5f05,
  0x9c5e98a5d1d46698a3d9267d14e850f746d3e3da5427cbaa123a2f4f69d5c84aae566204cb41c7312559b24bd0434093f465075e966b9265523347b23a993546,
  0x7eaa45689354a3295348793dca92f424e549b47956b34d7264064cd4255a6ba74599ae9506d5693211cf7548f74e8a94a9f4f6c91323491546d4d539466689f2,
  0x59a8524aa2a6a9d15a46d9a7d7c89d20e8aa8a66ab4334be57acc498ad2cd158499a284e3316a818c8da66cd063d5c24ea378cd3f4faad35c2695a335073290a,
  0x457ccdae4adaa2b59e5e45cd1cf993b34354f94f895354cd33d0213eb92a4cd498ad4ca84334461d46357840b356610d076b8ad2f5250ad669943f97a509d42b,
  0xe318f61327b3e4d54e8d52f4e20a24ce3ccb354cf7d82e46935d1da68e2bd8c8d52f4a92cd02910d28e8957d8f9498c64e4d73ecf614f070f62060f196aabc2a,
  0x74889fa5e92b45ae59e484a3455ab192320f254ae4c534e227c8956a8119526f17471232459a64aa12695e881ab456beca33a87141c33cfb908e3094c9cc00cd,
  0x950be4552a3da42b90caaa86f5192a7d5e8b9678cb14e54b5d3228daafb1ae84a3a83a2a2831522b071471d13e4e90745642d714141e4e1a47b849ae8e9f57a4,
  0x955ea7c7b8d64aaa4a312a34a425486b5188e8f63c8eaad67ae42e54e0df073dd5a3146d9386f33d47091724e95a8489ec84
     ]) (by decide +kernel))
    )
    (br 80
     (chk 8 3 2 2 5 17 (p512 [
  0x7a1464aa502204c919eb93a8d749c0d78aa04515ca2d3e32c5285d334534f8a585ae45c84752a9d27050f2318af0ba175f669a2a8b568d762832cc64aabe0a99,
  0xa64bcf7579d5923353e18c5d0ff2b0ba66bec36a427bc648ec1c84ace424fb8cc4d4aad01292aaf2e48533457831abcda5c85942b2d4a174a31f65cb34cb23a6,
  0x15214213550b0c597a1657b2d4a3150b355260409aeb9a6a94d54f8d50610e52b22d7257a948933c53a4ca98ec644f889a9452a7dfa4e8a9669aafb054916cd1,
  0x7b9aac52bc205416693a2054e126cd54b24b91aa6485c95f
     ]) (by decide +kernel))
     (br 100
      (br 84
       (chk 7 2 1 1 5 14 (p512 [
  0xd29442be50b15a6998acc4e95a989667b829becc0a0e6f1843f895928deb36687f18499529ec378fd208c212a389bcba7b8af415a6414f70ca82b3495294f67d,
  0xa4a7a0ecd3f4958a9150211a69685a4cdad719aad21642cfe4286918546a50816688da56cd06f6694a33978812b4a57c8a58582e89a4aa82cd12a529b4ad348c,
  0xf92744866266a8a9a9fa1
       ]) (by decide +kernel))
       (br 138
        (chk 8 3 2 2 4 16 (p512 [
  0x11f71328d4e22ea59f72744c46caf9386e89ab566890c62f60a167051754a84849916d54be26991a68c86952a26668939fc3fa956624c348fea55387f295ae95,
  0xb4bd0be2b5166d8c8fb424b324c8b1f6238a2349b41948b348a2753fa94710fd49cb23e469569ae8506d53a0418d4a4648999a633326a9167f34d5a1263d9172,
  0x1f6312d63d99e349848994457a12424f68d8519a46d15f34cf66a5352f4f5250bd3a8daad15e657e8b32
        ]) (by decide +kernel))
        (chk 9 4 3 2 6 22 (p512 [
  0x3568891647f6ba1449d663e91649ce24e9465e893ab5190da539fd4a1fc24e83b4d191fce666ab46692593ace122cc4f5667142cad8987f29a52a9cd3275ae95,
  0x18a72b45187d5698c9e22c93668a714e829ec9308903c6329d5ed31f60c89e5699a499fe4e9d21611d167b84f8da4e2372549c7e8fecd06d7e84593a891ccc71,
  0x53cadfa2b441c7d30eaf568bd2b50745c9e2ec84242ad3c8b32ecbe4a1a7274fc42c616b8b34f51b93a9493b545297a8dc4e0a9915e3c85395a7b24cfe2b47d3,
  0x53946811ee2784f3dd4a0f631ab483a5644e9618d664ad4f210fa810f2ae9b5aa22c89a1697a97271271853559927171115153d93c6c7ba260c26d20471598a5,
  0xc5d3ddfa1a695a321ec6f1e67ad50578fe4f9099a3cc943199a3da9242d6520d14fd568569faa50a5928a56a83d354ea411aa3c87a7e945127d06e24e7b22c4f,
  0xe42d1719b33464f744daa49ca4b34631fa19b2545cfb938467f24e668349f62ea94fe14b3f46d1331ab5668905d7d81b566d50ba92c14c64648e3dd05174fe2c,
  0x9fa4f35525fa6a9d4daad1c41167f52893a1604d1764a459ecfe3ed0731a945797a3699a750af9397a668dafd11713568f713c568bb2515a52865348793dbf54,
  0x9090434ce6279445b4d519a7b908af1ee6a610a5a66d5909f25ea6a26a317e9a426a61858de28c8b31c4cea17c85a221ba0e3556669144354fd30a2c9a9e4226,
  0x599d44f484c646123a166b866a0ab326859184288c2a7329b4189f2184c63f87f5359a0f57a4d5fa195274c43fb3415ed5908d31ce6b0919a6f3c873334a49f2,
  0x3f4598ba4714e5998c0bafb45d665e9344588b5781eaf54e6507f3f59a1fc8b5e866c14fd
        ]) (by decide +kernel))
       )
      )
      (br 130
       (chk 9 4 2 2 5 21 (p512 [
  0xe29d525793f22c9aa5e633ec1325b1aca72a94f51ca74e8a528df72714a4c9275c9ae24cb353c6c599730b3784aacc1f56657a64cf2e44f49d28e4e8cc6cf313,
  0x7a659aa630bd888726a8fb409ec839ae1cd32309721cd4e9369abc1f49d1031d2cccb578c513a2749eaf1847312257a9d322559e1f4a75c9194d50b2753e7924,
  0x2454e1a2a793e4ccbd966f8eaa44bd4a66a3623a3da168d89d1b5f6a5a94529aacd9389524e8d92795a94d5264beb314a1fd0b6b8a5538204b639af40fa3b14d,
  0x90732cd1669ccde32cd10fa9112f4849d3797a67b34ca3343e87d194cb6692a6f34c538ca699264ca768a122c52149d282485a25c9454fe1614b259587b454cf,
  0x3a7af4815c85912c5557d4957a296c53454b27065ccd2f46e9e28c9393b3452a54669277d82dae4a519aa794e813d925699967d0a7694e285a442955118a9193,
  0x6230a2d4a7b10a2f4953349f838f69d116cf37ae44c922244d749c6b9c452a74de49c4e8da38871499466f5e84e9ec9334d72a712a5e87d2568387d9a4334949,
  0x7a39c9c529231d37b143e91653cfb8a8f667845c1cfb11611c6351527978538588ae763aa50b6859f6184733351665a7c8392b32d0b39885a950a931223989e8,
  0x319bd0b0e47f24c8da16244991c4de9f29e8c922518294
       ]) (by decide +kernel))
       (br 125
        (chk 9 4 2 2 6 18 (p512 [
  0xae4f29f0f993b2234c9e1ab253f44d525569ab3d1f3213c86522c22d7ad72cc56823acd212f64e6bc243cabd2a555411aa790f2579524eb2c7e8e68aa2e2699,
  0x9e32cd62f62624acd28dfaa917a898d6a70bd5190a6a94e953784ad9a48accaf3ca044fc955e95a24f1913393a2e68a8c28d72568d7549ac1acb6c7a54de08e4,
  0xea6f0b31cd5a256cd24e668b659b54f6790f60da45a94955e9526892549cfd29d962a4bd519aa15e4a946bd355a62f45eb346b24e95b165c97a99a8c5e9966b9,
  0x5042e8b213a913d9aa388d2bd06942d4a2b4595e9526504ebf4f63f4712087b368a59993f85c452a16685a94859aa950b95e9666aa74698e61f4b95e94a32ab4,
  0xa8b13aa70c685863524a98ba9e93a942f55ad529e8994acf358b929d8b46429e4e5cccd491aac58d5a48d5998d12cd557ca9546245190b97eaaa8c9192a952a5,
  0x855a68a545ea74ea6522a45d7a9f99e2748d91b7ea94d507b18e8f2724e568e26accc56952cf66884c9d3f29c9fa2e90b2c731665ca2ca3af6264f45495a7b15,
  0x16cb5289aaf4cf1a216d212755a5eb34548939a2a92f54a6b9ac2c8e25499e953d851916859a47b04b348f6bd57889abc17a4289ab414a6956a8c910c2184494,
  0x53c446aa53cd7a0cfc9fb3cd502450b569725d0a325682aacd57b271475395a1744b4d49acccd227ead35ccf1f2688415697aa313f7ca
        ]) (by decide +kernel))
        (chk 9 6 3 3 4 18 (p512 [
  0xe55a65c242bccaaab5e4229c24e6f5693f092a46babd2a99093c557a6281f546bd5783ec547b14ccf354a74a85ec849529d323dd3e16c7b244991f48eb155281,
  0x4e9d8ea44998c61464492a7d498539a89528d153e424e5665cfc4ec1daa88abc5f63a1526594f1d42682216ad1ef0935c1ecda7cabcf232c792b41071f4de2e9,
  0x38c264e51c7b9af352673d28f278c89eb5cad314f98d87b94645af435d7a53a7e2227ef70d63cab22f49f888bb4d42c98a16938bd8394ea30a35e93e17b073e6,
  0x3e844bdc954f885ae5461d45e9337b93e4f52193ab63b091ee0f6ad2f52a448908de448f27bab453a54fad50a0ae60e42e1242d5f6a90b7c84ed046a97b0b146,
  0x234d0417d0a368eb1d1ae7b378a32b449895378444544f518e6513e86f35c83c54734591d4849aa2a1ed2b0e63d9bc619291d3eab4fd29d9eb911624f2b398f7,
  0x1250def726624e9faf6423ca7c9528c85b4ea389d2a4f606d1642
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_7 : ClosedState 218 (0x102001008000000000000000000000000, 0x2000000000000000840000005ffe002280000880000000000000000) :=
  (br 75
   (br 137
    (chk 9 4 2 2 5 22 (p512 [
  0x51a28b9bc48d577e8b95e8fd2f46337c250597831a3b357f8a3bf4710b9295fa389bc18d4a5c923848c92ae821c46337cbc2ad7a66840c64995287156bfe2a8b,
  0xfd414e84c983238a8574fe54bfd3f90a0b1d166568bd264a57e8e2344d71aeb3558ad35cc642c710ad55932648c91654afd091b35fa318e309378bd42cab232a,
  0x3e8d25ea142ad4e56942a57e8d7086a51e465a9664a760a35d0b2b64228264ab4bd0a132d4a1f57ac10fe38c262a990abcbe322ac5588660cfccf918aba8b2f4,
  0x2e57a19e6497b3f3052a4f4cd0fefb18bbca9d4a1fc7db34b92f2a51927d4e8a512a7daf4559673f5062b0514e4495a4d4418653eab4559923a8919d4fa9d156,
  0x5f219efb0a35ec250232442b0429d7b094985b0fb4655a7eb043f93f648bd40c255632cab0fe67865d54a19fbec64a5e526461b5499ac254b151526499e182a7,
  0xee7e67a5f237e96515a7d93acd29e422b5116884653136919a4bf555292368fb5d5497ecd612a512b849f67fa7e5490914f7919f21518a70cf41c25923eccf32,
  0x2cd4d45ea44be2b4a70952828ca74796bbf4919f25eaaacd978ad0f23f6225eb3466a44fe335feab2f27d8bd514c95559a0acda4a14d5f73f33c67a9c8bcbc3,
  0x35649d424284b35661dc7da9d7a6785cb3c66bfd0665a0467897af65665842a6a9eaf6325082ccea2cd0b2f33d9293065a7331485236681fa38ab4f27c97a4e9,
  0x1414f42cd0afd0b97e8cf3fd4e5489a9fa93bed093183e94e37a548551af43fd5a2f4d71f4a17ea8a5049fa5ea2a92fd0774ae13
    ]) (by decide +kernel))
    (br 74
     (br 69
      (chk 7 3 2 1 4 12 (p512 [
  0xefd0e63d8ea0f2a72ccd76483332622712c635d0707164cbca53785f41e7f0b14e52a5e85a56cf0d37f8bd2e46497a7d1ae3e9729d2964220eff29497b5e2b05,
  0x5594aff1ae17a64ccc6b7f8b92acded30dec59a
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 17 (p512 [
  0xc9a2508ff548c959cfc4f9e46493e9d3e8a91b4228e255cf4b1af45ec2cb315627d0b2a5722ad4e50ccc3ecb99f967154890b1fc8a8a942e9a9ecfc369e54b05,
  0xfc37a7450b3c8aa7d724fc34d19269ff3d1f6539729da286b934d10cf27d72345af3f1e46b9a2599526d0855c956538ff548d738a744e9d4d219eb929cd109f5,
  0x9f13ea32ac316411b54d7d93153c8ca17e8fb14e7b0a74ac8e3f9577ec243d8959f6ad284723f9e42e5279289f2a54685c1e32a514e4f4b33049f2749faf5ae3,
  0xb06461277e97ab93fe320de08aa2c9cf2cd304959ae53bfd920e23252393b34b90ca54bf53b111ae8387b2ac6f33df614e609e4bd204fe1aecd548408f27f1d4,
  0x5724647110b48daa648e25f1aa334d7389bc15c6f669227f59a04599ae19b0b3c9527f90b16335e7eab0c17eaf43f4f29f7d8a949c66a4e4317749dfa929e47e,
  0x51bc610f64f9ce0e1947faf5f61847b27ca91c4c128dae325426881126f668d53eb25667513a518c90f6389bc4298455612489fe3ca9c6bb45565092f3fc9f28,
  0xb84fd66cd29c058bd33489268f2d71ae3499a7337859b34bd3e8d51346bbfd551a629cf67f09b190ee2b4d73d85d379c433566509af0b84b2466a2e1e4c23786,
  0x66c84425fa7f99b1711234d411fcde3dc94348f61ecfe1f653c24cd7ec8cca14c6f0d248e049aa0eb90d31fdff5512f84bf632bd0f62ae2e14f15334a17f9156,
  0x85a121e64a5593efb0691c4793d8c3070e6aa9fea728442cf2b320e355259f9fa35c5729c2e9ae539ec5c89a1ccd7335fa34cfe6f1e8fb34c30c2d0707dd566a,
  0x1ec69a0c
      ]) (by decide +kernel))
     )
     (br 130
      (chk 8 3 2 2 4 18 (p512 [
  0xd14e7da168ea94ba41d2b0932e8fa8e8258589393a957241c7dcfcc9548a73553aa127e3c9160e33f22a912155635c6bc84992e53a22c95a824ad4327455aab3,
  0x88633ec3fb5c549aeff1ae5e94a590d7559aa7153829d7ad74186f27c20e4f1929d0723a4e52393a42d30539a4f641aa57214a2650b658c953aa4fa9d0fb5291,
  0xf233d3313e519073ee66bd454654888b2c2294723c9170b25683aa4bca56475553fd52d33e8ff22d0b0ff978be1dc5f319073ed2b85a94cd42ae41fe5e264a93,
  0xfeab18245af435b563a22cfaa720e2ada21f54a5e94e49cab1f63ea967e69aa43da7e18d162f95535c54a0e958cd17e164314e65a2c7d946d3408164fb2ea94,
  0x49d1d1fda2a519a1fccd182cb3baac42da63f9161169f91c7f5287d1fc9941956bd14a6b90aa68691f66b90a4c88aff29421582595e83fa94bd3694d
      ]) (by decide +kernel))
      (br 89
       (chk 8 3 2 2 5 15 (p512 [
  0x25928e8a5becc993c2e7e5f0fb4e8cd498c12122fcac66a1210d094852f0dc2c6b649233ecc9204852a4688de7d9a40d875689f65f558ad1d43c99a5f215227f,
  0x922ae462b4a17dc9d9a0e297c9c3ee4ecd35c0ba6bc2c7966a1244b24fa5c9bc4e8a0c9c8b1569d2859a5c850b34b935c56daa2acae359c47da9691932632564,
  0x668472d8c62b51918ec64745d0fa8490ac918dae42d1507966a12c90cd939226b95231c8c4e922354c949c649f2f1164e864cbd2358c6890b4449fc9517425
       ]) (by decide +kernel))
       (br 142
        (chk 9 4 2 2 4 18 (p512 [
  0x2d792a64e83a12a734a247435553d5264ecb17b52dfa8497ad70a1b2e4a448c66b93a63c56a755333978ff24e84c1c0be56a719e4adfe83102a102352b5d4719,
  0x122e658ff5594b5051192a6a27cd79988b892c9d3318d72a529a85ab427d729d14e6baac7fb543d95641d3335c88c954a6acf4f20f69591655c252714d398b1d,
  0x688c6cd9e9072e4d129c4fcff95ab7232ac549fad751d04264cf3fc91568d728dfa4e8fd2b45693a5cc841faa72b507459e41fcfd56b3416e5641a8c67aa646a,
  0x5a6650f46ba8695cfc6b933668bad56429d54c8c4ad0341d3f05e85c9d5a7e94324415acb35e7e7f9dc2a5ae7ea4e65c8d9a17a6ab4cd1042b4c99c8d5a792aa,
  0x3559fc95a8d4e0a75de5693cbd3f24ecb7e8d72e5031965682acee9ec8503539fc838b64598c90b346b8c63e933a5c9c4bd273cbf53a3344959a2e92b5195a48,
  0x2aa9a2539aea31ae2b5271a6d71fcf6459562b46ab4d9635c698d3838fe7b22cab27e9799acba187932c3fa7eb4b4e5624293a0f4b0f267b4c3d996121218e74,
  0xad354910ba9d093a4b434c53356d2b569fa6b8a1ad298ab67a790a72f5325c9523fd4307dbe9074acf228d7d5a35cb94ec84b4a0e4ad7
        ]) (by decide +kernel))
        (br 92
         (chk 8 5 3 3 4 17 (p512 [
  0xf6683daf47928c98a4e9f1fa4ad46a591c444252719a444a7484a39295d28d2f9a9957a4f892a8c3184151bf54a13ecd091849a6a38a8529e51533466a2d0a81,
  0xb3317a5d2663d90aa30a37e9e5f628c5193d4d64e49e62fd0ad3ca7a4ad472545646a52629f9fe958a524e98a7a69bf4f222a7ea94bd1fe52a1546115a0cfcf,
  0x420f644974ad3287b4862a455473508c9f6634e95a4ada641d2b51a143f69685ab66594d1167eb5ca5a9e4a2f60e29afd1faa9286560c69e947094ce2a42c8ab,
  0x95c9c8ca7c319fa4ad9ea09f618cfd4f9bcc09fb2f2833f14666a832327a518d318c454ae1233e7e2b5171524a9099a116699f62a29d47552
         ]) (by decide +kernel))
         (br 62
          (chk 8 5 2 2 4 16 (p512 [
  0xf11c4255a5eb3c5e93b551b8cf2047f528f93c8158fea52741e54aad7ea9c6492f192cd05d5eb5e4a2b45e95b3f8a8d77e864b34fd4e865d54c95449d3454aa9,
  0xa95a3d8ad33ca1928a6a42ad05e8e55b25858c9196609e52f35dfa344fea51a21ecfb1073fe327da9438be4cf568849fed324b0b5e8fd6ba8c84a4a8a9a64e84,
  0x153a8f94f98132cfb33c9fa5e9ed143ca7e4ad924fd7a174794cc949fc561235495a32cf2f5157f9251aa979e53d454d18188ca7e689ec990f96a9e522ad17a6,
  0x40c83a7a8cc94cd0692fa71344fd3d89f9fac933d
          ]) (by decide +kernel))
          (br 72
           (chk 7 3 2 2 4 14 (p512 [
  0x38d584a22ab304f215ad5509c4668ee0fe99bed0326aaf99ed325f095687dab4bd17acd448ad335430b14a53612212ad12f6b9ff355e851a94c117a451c62b19,
  0x7b695044556af4359233f95211253c8c8b1522241e4a2acfb19648e2283cfc7993893d04a18ab346a99a888d5335117d85199aab33c5199b7d328a19f684b545,
  0x1f727424452c641c52832213171ad3445568ad4bcdad525e14d92a
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0xb196fd939fe1fa3ca94ff98865cbd218493a1bc7f27c4fb34464fb3c9630fd91993312568ac2516a513e06509334e64654aff56885b5c1b59a4ecc5353e552a1,
  0x6335c1ca472518cfc379f6328bd3264a9d0ea4eb459a274cd13a66a0c1bd920c98a9329a9ec8a99a83348e6ad24ed122aa77f89f9bc61264fb3454aa92327e8c,
  0xb399e20cff17ccb1f72727b07a193d4953349c88bf66323568895eb347e926224d6a8a7e20c89909468a9413ec4091265c943ed5a44996558cb58e463ec65c9d,
  0x27452bfd41324ee2227cb2c4446f51d966912b1be7e45d214acfe4cdfe4cc3f9feab10934a964efb0ba39a8245a4a4248b41b243d8de85a2e27517a5c1c7ea4e,
  0xd9a90b24e2fa9cd732dfa3f4919f6ad9299453964f2a525e839f65399e6892f0fd37bec84a6291c1cd1528a56b8a70ea398bd2b54e38bed2b35dfea3242888d1,
  0x9285c2485484a89a45156c642b4d7344c627ccf7e8693f867c552590becd61078c9acfb0d67dc9c3250b3ee6a45d0936bf4658c984a4e8c9275a5f7250f6ff13,
  0x2c67a326b8fd494632ca9c233094cdfe93ab452d4e9599632c47848a76b94d2c828a32ad30a67a9df7212e852cff95a0ead35c378cb4ac4e8da309954e688929,
  0x64c84793a82caf4ad0e25d1e54e68822642978aaa33212332f9aaf5ae15a40af4d51af2f04d22c753455a6b10918a427939bfc5e92b1ec6310a3dd0d5a3553a4,
  0xa6a7e9d55a7924e4c43fd1d3f90831a265e264378fea74c4779288c94152d3d1ad1955a74649558ca4abd7e84294e13f7da26422327ea265ebd8ab5c1f6d5c98,
  0x15a4c9fcfb1645e8cf1349ebf4d1569ac0d67db546799497
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 80
    (br 76
     (chk 9 4 2 2 5 17 (p512 [
  0x5d663f9f493893c94ff53c7f97a967a12aa324eb3ae82ad4a51839a9cab454a52eb147d1215755e35d8a429213e54b271418387d2be570b2a2a48fe3c9b63b05,
  0x2b3c9ef4b1033c8ba2ba36c1d1339c8c0e7351b4f341568009e4f715e7b863378791751b009dccf19624c333f855628559e64e3552c74599ee2e83feb2950853,
  0x64c24175564193e57c9e4a14a8b2247d8aab43f8d349c3eacd461f4f2123a7a0f7942c9583cbdd2f44d561561d3e5467362842da6d742459abdfa1fc7d2bc22d,
  0xcf485992fd52c942554a409aec51a67e8fd08b91a94919a673199233e5032bb350af9abf49ab14314fd3fd164f89f3fd06733c88b2e8a515e79123174a53ee6a,
  0xc55d04459154e52aaf0afa09f66234d2315e184ea2ed06124bc9e9743ca621e49585bec6aa624c6732352bf4255233dc793e90942c98d0459a14c97e8939aa91,
  0x4bcc654d2b3d175b687914ab33ec579662ccfb34cf21a67dc9cff519f67ad52da939ae428c11fcd727caf1f62cca357ce4a0c54fa44
     ]) (by decide +kernel))
     (br 130
      (br 82
       (chk 8 3 2 2 5 15 (p512 [
  0xb3fa142cd4e4ad2f0afa7c662a3dd6b3ee364bc9f4764e32cfb0c6c95366649c73093658ce6d23a4f9f28592cf4938fe15e49c647f4f85d7c842a72b32be167d,
  0xfd1949d4e4ad8149d5142d1999c744892624c919793e4fc6bc84a7cce9a3e4baaa3334fe3b252328591942cda42e3a2ad9a2ac59a7f1d27e4e0fca73ec539f6a,
  0x8b10d3c29e31bfd164887fa2c731097449996339156b863464ba9f42c2be9e4cc9124e1622d3ecd1823fa321
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 19 (p512 [
  0xf8da669070715e669aa489fe4fc79355269acac628db1904cd070745479659aa7d9389133507464a9428ab2be7a0da8ad6436a4c7d0fa3555e839ae55a0d2a9f,
  0xbca09e46120e91669150cb24caa48bfd5d12b5595233d02cd368cd22a398ea3088b48b142e836a059aa920f0b0917bc663a20c95c2c7f354fa27ecd3ecd52969,
  0x9f99e24eb344ccf3b8cb44e9f5d1ae3f0da678ce62a1644e5e324ab484ff2b668550916a9746d1f42a9723ea5445a46cd1567f39a4c549ae3987315e55a2c2a9,
  0xa0daa24493902649f4b918a2adae20d734d4a83b9f5390489c64e8eaaca91f6c91565ca153a7513a3fd561fc49d4ed51b4cf4882b35c913e87d5c9253fcd7484,
  0xd4eaae3a2ac3358a2e8da8319a6288cb15568b0ba95398832bca722d72354cf464b915e66a0ca915e42d130c638abdaa9d0cf93a2a39992953ea04156911fe3e,
  0x92ac51957231251bd0759a14ab9fe11682679aa831562432b44e1654d8a8b6688a99e59b34256b366a146285733cd566a0eda5450b1154594eaf2a25488b6293,
  0xc52e9aa8366865274851153058a859525d15ef98e854eb32712aa942c336565495e3f9fe42dae1fd4e6522b1948aac8a92a0ab4ec9c5a15685315ae49c7f2bcc,
  0x5d1ae4bd6654b3420d5e66a7429dae950fe53893accaf3e5067d27e0da8b2555e7f853cbec52cc85a1445a56428de7f0ae0ee
       ]) (by decide +kernel))
      )
      (br 64
       (chk 9 5 2 2 5 18 (p512 [
  0x6454d529a84a4afd1aa7d0d64f87945c76320fe3bacc8b2ac4ae3acabf41fcab6694e5c83faacd6fb0899b4fd1e51b1668b358a7a2e29e4abcdd4fd7bc650aa5,
  0x26d57c891912b334c6b1763a354cd4f9f47b8d529d2a559961e53e19c793342bd135994e7f0ce65bf51629cab1ac731433559a359fa85a2c578d6891163ca7df,
  0x669aa314b945c8c1c51631633071fa6abec7b9aaf94f9cc08a54a9acd928ea4a93f33ca1c8cc912a16d171be5e2f99f1311632445ab3130ef2759996af6a82be,
  0x9a99eb911d3f4cd559aa0532faacd52bc6299a369bd063551219a91aacd54a90b35442cf955b14426462be2afd2e51622cff3547f49890b4c6ac649792a29dfa,
  0x52164662b340c5a6c8caf6690b1518a4299a2bccd19a1644bf435823b34ba18acd40cce5f558ab2bc9190acd1128c90665bf465b5462a9d3f1d05d0d64612ac5,
  0x908bb2e46454cd7f93d3f6261bca727e4e5557b544fd8a255fa3543d5b515424fd57cd4a68629741ea2b592abe445a4a2748b3dc791064eb355e15ef916627a4,
  0x5e5f3d21242caf4bc1565f4d08a5185f2ed059a3a81752359b349d2a50a48cab2752b250de908fe54e4e12e5e22c831bccf1fdf6226fd50d27918cb1943722cc,
  0x7106f6b9f6a949c505956693a33612fd22a4a93a3350a096cda98cd3
       ]) (by decide +kernel))
       (br 79
        (chk 8 3 2 2 5 18 (p512 [
  0x69ab031f6539cc6a8a73ed4a853c8af1aea51d52a2b4c523a7f95a57b541d47921596a593cd43dd8a314ad1e46b9888a96c7948452cf4d38e8a7314ad2964ef9,
  0x695e16d1b1ab1952a541fe57b56566b92324d4a0c13dd16559ae65c8c5786b2b4569754b19978ff2bc2447291ab27da967a15ed51127b8d67da96423ecb929c5,
  0x2397852c748eb54294d52dbdc93a832f10a6a94afd3c9d48388c97410d5aaf29daa24d274542b4a76ac6449cbafb5288c9aaa5929092ac55c9ca966c843e9fe6,
  0x18a93d246a112cd3dd599c9710864492218a56a17491494e69a4890a6d2ecbc1646db89e495926f78c8c10d5458895667a797da94389ae52a0e1411aa7235def,
  0xfe489a6ab2bcff07f66907628851e4c55580083a67d255a1ef1d1f54f2303e974797fc643cbec488ad2ad9a1cc91358af2b4f3272e24749398a59
        ]) (by decide +kernel))
        (br 82
         (chk 9 4 2 2 5 16 (p512 [
  0x308a36aa73d14e45ec6166f33317154c6d9ee1455a564bd3d93a0640d3d2c727a7a134918753eea328b7946124acd729684c5e0642c95d6c539af2399cd63b19,
  0x93b552b2f7e93d22ec924e6b94d4a8db2f22ad59282734f4265f15354899712562a92cf46488aa2cab4adfe454f748626ad9a864a26ad3561645d4d2a2aaa074,
  0x3990a9c92a8b24e9a628591144aee32f2f27dc849e8ff49ee25369244d27909ac54cb9a68fa958a92322ea495e9cc9ca690a29b534e48524cda1847d49d09a48,
  0x6145c8f3357e84f54e6bc6c6baaccb939093dc1dcb94987cccd1b45516c514f539ae95997352123b97267d0c958f76254e65bf70f1d0212a87a325893fd0a0f2,
  0x459a4e62bec5598a5c94e42463649ac4be9a958a9132266b42cafa16a795efb262938d540d874e65e36c8dfb35121668f2a18cd24c752458a32c2a90a7f3166a,
  0xb7d853cbd391b64627298a4ed53126aa73234abf422d5a44d3153445d5a7f273279193f4cdf62167caa66d0f56d6286d21291a9e93992ad24e6aa473d929214e,
  0x887d99a953e58a0cb17206999ae35caf2b4ca566564ab26161747324c953e46690a4f4cd1a8af9cbee4f25113a4849d4ed59ea12928892144490a59262a6a4b0,
  0xc91f68da56afdb43ecff396ac9d0b31490a92116d54bcd624d2a7c8d52726ac8cf96289110a49b2455d4d2393c544986b254fb908d77c8f9254da2da354d721a,
  0x4bd233ec5994e45c90c8e867db546485b14e4abec
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 19 (p512 [
  0xce5e378fe4a9548a9b44a99a4482ab34de152cd3fb5c7e83fb5438a4325599f41bd9a6a8fe73648c115659b54c9167150e6649aafd3a8649227d27437b15f293,
  0xfb2927ca067d4190aad679d4378fe25644acc1fa4594f13599467d919a61dc5198a49da6a732c859a63faad22474c18c8cb091b054eff0a32554e839bc7f3985,
  0x698fb959125f2b4e624441922791ccfe214ad4549d7f851a7415509418fd7babc579aa2b4d7428fe0ad3554655425064a9cc7e9aa579f5921f4fb15e5186f424,
  0x892b5c6ba6a6d98b1444a4515091d3d8b1d22a2cd131fc7993a3aad7caac10b1d629fa3541e6831d424952255e534cb4552220c9518a214d705e83a08d57d9bc,
  0x402e17c4b49ca2fb1bc36acd9a7f0419163fb362aff25e2bcff418590ba6525eaaa6a6d21516214fe354ad4485f3552a212fd2a5311830b1fc89379cd920eea6,
  0xd5433fa17130e63707f449827948849d0b37a145f27451cf77ea168b23222cbe10a2148b25b343897cded70e2859aa36abc09636b346aabcde1b4472fa0c57a2,
  0x58419f6ad35d16730f24187724f3f37a5e17c4590a4e907233893f4ac73859150ca2897c7b9ccfe1e4418f29d226652555e22a7f42c41c74af0fe65c9c7d835c,
  0x59a2e7a2cca34f64e454855064a1846d15a598da8b19a7f214aa24acd27612fd072304952e87f4485d1aaaf29c6abf46abe5067d1f629caf1464a94efb418b68,
  0x20c7f2bc599464ac9c8b6689549daf1510a0633b8fe5b4ae4e8ccf43293a7b9af3505a45d2f41c20e424ac9c839f67f07f7da0ea96694e0af419163fb35af250,
  0x334
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 65
     (br 74
      (chk 9 4 2 2 5 21 (p512 [
  0xf10218a69ddc733499c3ab04d55782b9aa5b32462aaca09aa2dabc6295e5c8fe9d8984ea7a67c9c3dd9f1923267abc1e526379227f5994d1fe9924c9d3255305,
  0x4d2ea8c6b8fe3989fb5cb946cd2bd1b417a4211cc51cc795c9f53e49c918f6bd1d41bc8b5c946d71f4459aa914e8918611cdfe93b15560ea6297a9f17a3e9a4c,
  0x6aa134d1029d7d8af35c4c867dedfa6abecab334f249488c9cf7056b56ceff0892b8ad3f8af3fe2e6792393bec7f95e5c9a3078ca7c265ae348fa488fb41d721,
  0x9566115e679927d07a67a32559926f59a042a4b37e97a156fd2f4ad15a7ea2c7eaa4e62f4ad17a7eb5c5595a59c24d22a495accbd324933ea64848af6b89ea4a,
  0x5262ccd724a488be324a668aac649ae228a6bd1193ed66cf19254a4cf7112821ed0751893325ae6889f95f4d275195583c9ec932bc55c558a19f3f2bc5c98a49,
  0x4d047b1a48a97a3496689b266a751fa2b4c55eaa634835cdeb319a8b6486b9bcaf0d2c50ce324b334922a9558c52b42464659aacc98c8cd1a4791aec917a7ec6,
  0x58a90ff62b54d2930519ecaf4257a0f6a32be2a1ccaf6a83d256a2a9a3bb558a19a6bacc56b4c2cd92fb3f86f548ad1a4d715a6bd4c4e9ec608f232b55fa0c24,
  0x6d2cd52ab0aaaa59a3e87d2cccd6a82cae4c518a7d1ae62aad7a156ad355fe3246aaccbd679ec3d9aa2bc6798ad58c83fb359235c9d5484f3fcaf15ed509e575,
  0x3583f4aea308aaf5c87d97d8a6b883ae42bcbe83d04d54e848d078ca8c398c21955ead35c2e5132fb14d2bd0691cd8a5994d54ca0b14ad0ad34923195e8ff648,
  0x1a48b35c1f727669aeb3256648d3465133f5f6
      ]) (by decide +kernel))
      (br 72
       (chk 9 4 3 2 4 17 (p512 [
  0xd535521fca913f14ce2bd354a7558558ff3f2bccf5988db5cb92467da8c8b1825e9662ccbd3da645783bd2d3962b542bcde6a93259a4c564bd264e257aad3b05,
  0x231c951306bc0a27355e8b2a825cc4ca6a8e2a2265caf50244c455358b191aa19d7a4981f58ad5a69323149917a67a8c2f4936284f6babce21322f4e2c5214c,
  0x6a8ca6b14e9196626bdcfe3e4d53dca72cca2ab14e7f8d30ff257d92555926678f93ec4f40c2c8d67daac51956736a87f88b3ecfeab33d9a791562acd20a3477,
  0x33cca134712ccd124e9e91b6a8712ce2b134cbec7ca2213cafa19435f5311f26aa6afb214ca22a114ca4557acd548d524665504a08cb939157fb3419a691e97a,
  0x99539264517a3553917b271aa5ec6d4629c937b8a781a7428cb9ad9826b851458c55843169b41348293185693a5c8ad6a9a2a32cccf3d85793a62af453b3d02,
  0x2d2a0b5483af467883af546032d271
       ]) (by decide +kernel))
       (br 76
        (chk 9 4 2 2 5 15 (p512 [
  0x3c89569c61217a89304518ad649ae2b4c538c25fa12c9f28c44cfe6794619215c4c7927ca311bec5b32cfa32ca718a68c8d071275eb5c9584b518fb4f9f60a73,
  0x3a51966d71a26b8f95392652d0717cc959c4cfb0508b44d7a14e8e9568a9071c516ad1a6568b638b1444df664af5fe2b4d732c20e8b33d5a4fb4c44d5a7f3143,
  0xa716653a8c524812a5fac9899f45e95641d4e29c838c122e3693af4752145e98a194c52a8a73f8b33e437a369f9fe7b38a75ae1525194ec541ccb34429c7f5e9,
  0x9975f48cfb849256b89f2b4ba2a4a71aa7f9aec97b83db5ca0c244fb4431612539ae35dfa68bed4629cc115a7f9aec914e6b9fa84becf21bccf19e5bccf249f2,
  0xeaabd0777ba2644c7dc24548d191a831d0be28c7953953254e9553242ec951d11664c4d7a2869ca74851bd4f13c629527f2f27d94e549829f1f6bd7eb5c4984f,
  0xad0491d55afb1ee5183f9e55a42aac28
        ]) (by decide +kernel))
        (br 73
         (chk 8 5 3 3 5 17 (p512 [
  0xc99a1f327505136b8ab599bd3b051725e93e3553a3149d354c115e4f8812e4af92af63231429d0a2e26babd02bd15e35c8e8eab91653e9d8282f502af2cd927d,
  0x14226599a265c9cf7aeb34669025e94eff17ab9027da230d759a2c9d462853a047592c755209f1fcff2adaebd2e4a94285cd1c571ae628aa9f060d9cc541d135,
  0xa5e83a8cb1d1c4408ca3ac4468a1292a74d50e2bd91b341ed331fce244c19d563d8fe35b5d7a6a86baf4b3408bd3350a2bc7f1fa594eb246283099aaf2ad7a3,
  0xae4c510257952d75e8896a8c51fe6b93ebd3550a1ac2eb5cc50cb6b9729f166d54ec645e98a4e88dc4c4e8f2d72255e08257c74697faac219ee3391d3e53a6a9,
  0x13ebd0b953a1427aa4c513e6292127cc5379aa68a7444c40a7a89
         ]) (by decide +kernel))
         (br 84
          (chk 8 3 2 1 6 15 (p512 [
  0xd0c53497a8aa3abe8308fe839a64609292b35027d19653be424ecb1c58a539b4854f8a09f28eabccd09fa04753d88eabcda7ca7c8ea263ed96ab0fac92cd3b05,
  0x5dee3e4c92f6423e48d99e260f6c5344d77f87d882256c5a08a45186d6b997190d2d14f89f1b4b328c3dbfd0a17a2148251b5c7344aac5c8aa90c1486a7514eb,
  0x7c7b8ea379ae1fb354954ec927e7f86f649190ff7d8ea7b1ef071f6f94f912a3044a9e4266946232c53353e29d928128a938f92ce361ec93c8e3a0eaaf1ae6f4,
  0x3fdf7131ec429713e51d9099a9d1078c92b3aa467c834c64f94764266a
          ]) (by decide +kernel))
          (br 79
           (chk 9 3 2 2 6 20 (p512 [
  0x3a2a8c6b90cb579c4a23a9f53b050fb578d7156f748437b34a21bcfb3148e8af38aaca329e0a3c8af18a7ea1323197078c8d707b1760a7bb157219aaf2e51281,
  0x14790fe9d09d3f9fb2b35e46cd18a454bd8e95967836a0e16c309f4716baf50a1e49087931ae43c8795c964c5145a589faf4ab1f67b208928de55514cb579c42,
  0xf94ec843a8819a4b91f63ec6957857985ff11569f20c2ad6a91d11638abcb90d67d9a638bfc3abf4e60679b4fb6a9f2ad2e4fa274d7429e43fcfd49d5a4e9412,
  0x63a698c8a735c4ed04ad2231955bdc7c925224d74548a973550ff8aa4b195e9190a2711d5aa0c146eaa2eb5cad4292734cfb1ae47475699f7550d71f4ad28c64,
  0xb3e489a0bed5a3e499912af0eab94e87d8e2ad0e26ba76321cc4eb5d0a1ff191c48c8e27c9aafb35c7c9aa9d3e83eab51583a8c4ad4e568c5274ad41c628892e,
  0x9da0bec888b92b5127e8bd4e9ab190ff8c93a7d14118ad32667f9125c927be8b93fc7
           ]) (by decide +kernel))
           (chk 9 5 3 2 6 21 (p512 [
  0x597acd0ca3ec2acf66aa32c5104cb4087f324f9474d53c8cd0a637aacf9354e24fd66af0ea2bcb327319408f21bc633dd927d09399a7b41ca22c85942ae60a9d,
  0xd52054e2b516c93e883a8c44c849a9fa3f62666a42fb082359129088ec8d0789c657234c7f17a3a9541bcca55967451571d0791c4ff1fc1b8373b8ca389ecc95,
  0x6f40840d05231fc93b24d52f4408bd1c55664b5c9c9398c8771c47555893b35925e8d53254eaf7f8513045194e315f60a746e7aaf31632810f21fa7b6b87b3dc,
  0x4ad3896675578cb4653944d23424cd04459b450d79f95f1d62822abdfaab1fa66956c9156154d544d4e62af43f5f6598551c493a06fd6b8ab3259a474d52f58a,
  0xc6684499a56d05926a86a99abd08511389bc114f61fd7a69c746697a558cd3c8629a64f3686a9447938be4568da34ce2324cd3c98c7c9aa2c866b24ab3c8f935,
  0xc18aab2ccbe3f890a26bd0e22faacb33788b0d18e9aa316823e4919c66264aac1c5566a9ecbd66851b543f4a71b5923c87db247969866af4e20e2cd3dc79889e,
  0xf44598a2f99a3983b1cc90b355a33cab44bfcd72621a4337d85b4844f3d93183ae50a22a838af5399ebd4085f33c678d329cad3143d9fefb0de3dc657a853ea8,
  0x3f9831317a2f5fead0bd5cbf50a5348d9eeff6aa2422a7eb242a9facd475093544fdf6752ac1b8cd474d53d956ff071378753147166a2d5a5c85585f9f99ead2,
  0x1cc30bfcaf408af568ff42af438aac559fc228692e4ba08a3fcba60c551d0fb174cb358987b2ac1f645af6263d9562ec543c954578f27ba13255685d11b7f99e
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 69
      (br 100
       (chk 9 5 3 3 4 20 (p512 [
  0x6c2c56c6626216cd414a53e8ab11c0b2a634a944bdff0509ebfe33132b54e29cff35c4d4d35393229c5f5699e710ff8a982426aa3ec6456a942b4de67c2ce695,
  0xccad1aefd24d0a1c59a334753053a7d1666b856c25333882ccde3fb5e1620a9a9665194ad7132ad15a3fb362a42c25a6a519662ce16d7216ad428b32f4ad4d46,
  0x8c853dee46ad97c4c42c7e99ad74494e9d15a5e8a28dad52f5051824707fb599e44e174b5286b966af44d5d498473ec354bd416322bccf7e9a6a724ad7398ff2,
  0xd5ed53f47b8a39f9fecd14a7fa14318de7d9197f9cc9aa8615d417fc555a0d717246ff22e0d64695ab69e50491a2ea0acc456324551b448f240a9c335fa42d43,
  0x4ff559825188cd8cd73046ba24715990b0da8590b989fea556a145ea7a7e8ab2be6a216a52643f54a6f1fa42d9aaf598a535481052cf62a6abfd4e52c7f8f72c,
  0x1b362aad1563f5191b4368f25917a3ca243d8d244a054e4c8f71123c8d47bcc437879335fefb0aa699322648e335f6770ea6b569cc859fa0c7431ac25168fb1e,
  0xcca76a9f648509928d51aa92c245f1218cbfc59a4a7fd2d4a4252542c3fa166162e7fbec595533fa167fcac3ed5e525faa366850df6ff0d76b26a8cabc7f9fa5,
  0xf2650fd9a95e7f9aa24299a620f685abcd759a959a1ec578feb5b5c6729c29ca51a5aebd15ec114a28d4353bfe2a890ff0ffacc550953a041fad7455129903ca,
  0x11b4243abf5154643f612859ae989b47e8d2318c23ca9c359ee348
       ]) (by decide +kernel))
       (br 137
        (chk 9 3 2 2 5 18 (p512 [
  0xca562aab18a2645c9bc256aaab18a7c8de619c835a959a5a50a29497d4d5d4ac9c8a5354810e291264de29c712549955b14304b99e93f4bd41282ab5ecd62b05,
  0x7cb5d5e7f9c46bbf49aa8a42dfb2f3994112f7ea162b54a399ae6f25e8e99a56bfd0a48c8c99ab31ae51a247fa5e3fa9ca0ad28c8b33354397ab44be323aa824,
  0xaf2374f3fdf617ad72444a93a40897bf6cecd0af7e9aa2cd9a15efd42ca24bd1baace466bfe8217a609ab354f497bf41b4af6a9fa48cfd8e9863217c62abcff0,
  0x9e4c253cff39885a94ff4294115aff8aa642972b9fa5e3f5a21c4fd166cd5683927e5f62862a433550c713f54e121b7898bf51b4859a27aaa994919ccfc9f98a,
  0x8a529cbe1855e27ea7973475bca3a6ac52de6b37af45e8a72f8fe5787f32c6b2150b3e4d5172a324462a74de0da66a94f28115e378258de651ae578ad3f49a40,
  0xa71f5825699a7f14e5f12caf13553cff1665c90e8e53d6f358b31acfe42521859bc98a6a336128da42792328d
        ]) (by decide +kernel))
        (br 57
         (chk 8 4 2 2 5 14 (p512 [
  0xd254cd7e9313364217a4f932717f8cb12abd0de91a2a3ba6453a7da629c4f9a6ff45d562f49f24690a2a17b218bbec90a2a8b9eeab8c87f9de5e32c7fa660ead,
  0x562e54a629aafb34c52a64f22f4d51e4d105e2f8ab29d8a68c24b914a55abe321e4d71a66baac3c9ae85abc8ab142e97a992e48aa8a1e4aa62a16a582a549a93,
  0xa7914a20a9f294be19aa5449bc27dae0e29353838a9cd14488929cbe15ec514ad129c689ae5f3baac6a8bd3356b344e22ae165286894eab0cf24bedfa29cd71,
  0x22aa50cb345fe6bc146b17acd14e9114e3288e4c972d313e19e7fa945ca7c6698aaf485f613e4cabca723a668fa5ca96
         ]) (by decide +kernel))
         (br 66
          (chk 8 3 2 2 5 17 (p512 [
  0x793ed785c143885d5ea0a0bc570ec5b1c4d2314893ec692ccde258c522e99a5ed753c3f27d9a50c2cc7ba248e6f528a71dcc1254ad09d6b99a7109599b4dfeab,
  0xc93e539256b87947427555454a55c94ebd3549f1211e54a5e93e2e5a631b063229cbd19e14aff8c8cb31ae4d79a85c9bcd55986ba9ca31f4b3334e2232fb3449,
  0x34c642fa426692a67ae42e4c15293ed7378cf29c751fe2592b17f0a46d9ea50b952a047f9829f1fa99484f207b51ae4a714ed51fecf1fead264cafb1073eccf5,
  0x3fe0e4faf4c10194632fa560fcdeb927d7a2e5829d1176ba9c4f8ff27d7a2f5f26a9f412a8cc1d72ad10235cb9518ff4a8b315b453043346917521a2982510d6,
  0x14f
          ]) (by decide +kernel))
          (br 138
           (chk 8 3 2 2 5 15 (p512 [
  0x39f653af448b147f94f3ecdea55187fa12bd25659a4235d46314b382a945ea4556134839f65794ebd0ff28b0537a947f98aab4a8ff246fb34c8da5e839355b19,
  0xf46b8a53f65e3fe425d538a529c6998a52c14b34a8fb144a79fe38b3438a455aab1aa5e81c60a44af47fb4d3e598489bd5e415212421b45d2f4c52ce0a6f5288,
  0x62ae5a60debd18a598ee32a966a1c423a4f9147135d8a6f2cd2223a7f9bcd34c8b335cae9aec50215c9ae53b4c2e8da654ac140ca695293214ad7598a52cd122,
  0x7e8cb5798a5c9215382d97290a6aa551871488c54c8ff504995683d9fa90a94994a994569ae29e7f9f4b935d46314b929cad3592ad31720b9349026ba9471378,
  0x912647e913550631c5463fa4251254
           ]) (by decide +kernel))
           (br 156
            (chk 8 3 2 2 4 12 (p512 [
  0xeae5fa6125e92907859213f8d514745ec61fa85a955e5c9bdf61172f9aeb30d24e9fe2cc999c60a771fa91a5556102ab2568dc2c829fc4497afd12555d0e82cd,
  0xaea329c8394eb9698d50cb29e0a629b469af412d4a6997a7d32846dae4a946bd1ae4652a7f9b42f4d35391b62c149f966415fe5d558ab13f2ce2e88a32d714a5,
  0x67ae4ff98b4c27aaf0e244a7c85a5efd0712253e6d12a448f94ceba1b4b26f6b87e946fb216d3988274bd82a9cd17faac5998a314918c69eae436b2e0a1c4891,
  0x998298ac113d3f54aaf1feb9051abdfa6a94f1725eb5caf0c6ff32e0a6f0fa449053fd4628d7222ed7538a72f4
            ]) (by decide +kernel))
            (chk 9 4 2 1 5 17 (p512 [
  0xd8ad23692becee12afb389e5562f4a529e4965ea08af95b1417caf5293e496171b17a528b2bec559a32f4ae1721125275f665a0e48972173073ecd185cce0acd,
  0x2c2ce567f28e95a2e344c5254adb28578bf3f238b324a909bcba3169e17caf53cfe45d517fbec3fd5a4a89f97c3759c8c1bd2f42c7f2c7235990b212c51667f7,
  0x629fa32a9414566cf0b3529aa8112a52af4de23685cfcff2163f98b8533c6a8b3554cf444b93d8cf354ea952228da4457a04f22749520456902fd12f45dae95c,
  0x4d75e8b953b4c1fcc5529e4fa25f19445230d37f8bd5cccc6297a85c6c1af5d5e8bd294fb214ac145c8a32162c896a5579aa7f8af3f85ea94d524502678ad0a2,
  0xca6ccc8cc848da670b25635d4eaba58476669091d1b696a51d4d50a7328be29cd6bd408a727c35e966f1fe5c8b9378a532ccc37c6cab4888e8e2c54c8a529c2e,
  0x29344666aad3c8d52f4a72327dab642314a51ae5e9f6ff1f6599ae4b2e852bf4ad1ae2f95e6512257c64ff4aaac1697a3691d2f5721bc793591929c658ba3cbd,
  0x8cd657452ab44d1f4096a533ea6689947fa2f190cfa9af52a4fcae9175566abd90bec112bd295ae568ff18a52b5c7fcad4e59852b5cad17a7e95afb51852bf46,
  0xad7e925999aa24aad26ad59e8bd42c6bbf485a326accc5ca041794e7e89a858ff998d53f5034b2168cdbd461ae3ea94d52b46a8a75e95b3d14f3fcd7268ce40a,
  0x890b933e0e6ba8c5183e923075e8ea4fab46a95a950d75195a990914f9025c9aea70208a24fa94
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 74
       (br 130
        (br 89
         (chk 7 4 2 2 4 12 (p512 [
  0x555c9c8d9552964e6b857cfc4894a57c9df61e4d51aeaba087935c4ae3638cf533451190da9ed04de2ba428fe6d1aa9d5395d4f479294c93e83c9f493cf53313,
  0x10b0268f55e48cf21fc7935c9136992304b935cc92445dd253da5ea59e87948d3a35ca
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0xf53268a9ad70d135c99518bd499dc49a7e339ee648f30711b938692ea9cf627c7b2aca7030b14a9559264e5156bd34da28c7b4943fcf4bd14ec903d519e4faa5,
  0xaa4f8b92a4d7a68d74e9d4de1ec936486a932af13eb93c9f43142fa4abd3445ccf4de648f207a85b14a72448ad35454f556494858d242d565d49893af53d0822,
  0x5b5e88124c9933d5e4e8995486bb14d14f8af53871464d1314b942c68b4c898bd33d4628d5e4c8a71324d0f6814f97c5c9ae2f49a1f6b99fc9449532a9152519,
  0x94e9f4886294f350fb29cd335d5654d353d14d4d6ba9eabc3eca793a742bd893558a6894e22ac5184d1a684e64f5d35d3a9ed643d8d13a8be91349b449c3fd8a,
  0xf28c5383c9e4a17caead63ca3690b5d0720eaf13e911571353a746b952578d72bc6b9e4492466a9924f8ab2be7a29d334e90457956b21a24e8d13a9aaab2bc57,
  0x4956a2aa4b5956648d14bdaea707a27ca7378d755a44bb4d0c58389328c199ee8228c62848b14d74f8fe519ec31491558c551c8df641c8d9f690b5c6b8931269,
  0x248dc94aca46928fe304c927cab9fc9c455235e8a760cd5ae264a707b91aada235ca31ae9f5ccf427d7235d562e55e17269a7cc9062ddd0baca8aab1470720e6,
  0x83985464fae4629723252655c4c559462667dabca728d02092a32ad0a27c26a7ed73d9a41e95e494af114b9378a327c9a89956910f71f6af3257a48923305633,
  0x53c8490a33491fe1ddaf3522a1f65f3fd5e1353f27c9f89a416b8af35d4f591263ed07246
         ]) (by decide +kernel))
        )
        (br 140
         (chk 8 4 2 1 4 17 (p512 [
  0xa5587d848349ec8929a551fd4a26abd1b47d0fa9d898692ac558da51982a51f61c5571356b2449d4a67890a4ea533cf24f513104a69f5921674950997a9556b3,
  0x7cfb10946e2a5ebfc9e95a5c57b27528a50bd51bed5e2bcff1b4911fa5ea94489fe8910a46d4f15066859faad89aac48d467f8fd13d89c8d4553462bfd571122,
  0x60a2e7f9bc9ea4a7d2120f6c57f902d532e4962e1f4d593a95462362f9466f34ca2a4292c5ccf123354de3c9021e54b274fbec8a9092457a2f4ad3edaa18b2f1,
  0x18151c1c9f554fd24e839072b4a7578ad7fb5428cfd5c87fb15aa15ea79aa0415ad52f47e8c545d275297a6f2427933cf61cd0b33d5e246
         ]) (by decide +kernel))
         (br 89
          (chk 8 4 2 2 4 15 (p512 [
  0x29ae4b1ae515154f59a693794113d2214c568da4e86287e7e1b54a6b9bcbeab0da9e93d3e9ae0f2ad4f4d7558af29452a244e55345d417e8d538cf455ab5f699,
  0x940f76729cde578c93fa064efb0929924259a9335c35e127b0cd1aa4b295264f4f63f9787b224548c26d1e46b89fa372735d9a1b467424d73a90462952938795,
  0x7848cd48c81174fb2519215a2fa573f22e57a9cde256cf45c62cde678a65f3d889cfca705f6aa22529e427b24fe1673790acd06f1fca366a26c90a329cde3fa,
  0x88998a9a9ea5ecda09bc41e7e49d0b35e8226a93cbd3f91c247b8931ee7a17c2e9c50b6a9f41e51b35c3daa429d0d9a5051535e6227e8db34d74f64e2954e555,
  0xc385f299fca30fe6aa9c6a94d2246b99b4b8b8ae
          ]) (by decide +kernel))
          (br 100
           (chk 8 3 1 1 5 15 (p512 [
  0x6c2ca952cd485946838cd0be7d96153d3d37aac9928c3f93aa76b83c9bd2f4fc56a8c7f0f2a717a93848534fea742c9335c37aaca6aa54b251251fcd32a54e7d,
  0xd7518da35d0938c9cd3538ad294a75482254a7b3fc548aa124f4549a7153793235ca553a4c3b9f63f9551e54e0e217c672754e9f8febd6b8a31b4931267f0a35,
  0x8da4efb4cd170be4be16ad08238a8c939473d1fca69271b50b6694a34d463f87b1fcd353b541a55a0ded70de34d27569c5564241cc
           ]) (by decide +kernel))
           (br 85
            (chk 9 4 3 2 5 17 (p512 [
  0xb14aa94481c5ae56af499294c514a538a5569962a077578d729eaa2b4a73166a1c67a3d0fd5299aa0a2214e8494afd2b5326515a52c54858d5388a5629e4db13,
  0xf4a9918bd29c9f98a7fd04488f257a9e7fa954b18a344d73145e424ff53935605971cc77244af232f923122d508e38aaa25ed729cca3cbf41f6d72b4797e9ab0,
  0x5f27dfa688bd2647e98b171124cc6c9ac5491a83116b87d92597bf54a295224bc8a995417f87fab4c506f7ea94295097ea0438c44f2a72aaa78f27f95e1f653b,
  0x9677e8e66f14a99066cfd23425fa52b44ca0996894afd1254d54a4cb14629c439b54f2fb0e67f8fd919a60cd2950b2ce369333f938e6a79bc9f0f2ff7dab4124,
  0x238a16770a57ea1662c6db3a424ea2452cf41cca64c93f114192649d1c4ee1b50ac514588a7a1778da427b54eaa3f4cda0b447a1ec7306d3b8e6611116697a38,
  0xd3f53d0de7b28234e128597ccabd082689129e8688defd42cca455431952722aa991c447ea46790344f644d05fa990f63ca9a548caa50f6528a53ccac4d48d95,
  0x274c51531dc448be6109a6f1e97
            ]) (by decide +kernel))
            (chk 8 4 2 2 4 16 (p512 [
  0x64629fcff3c88ba7ad74257a46d9e7b5387b1ae2bcfe7f96c3987eaf4b92b4f6518a728c89918da6f12734ca37e94a6a84085c97cd721546fd356f6489e53efb,
  0x72689aa811aa858a513d52578d19e8a09bd7a995186ba4e484de67a646b1411a57a0f438952651e5fea32944c9095f4529af2517c7a1cd1735c52bfc529fcca2,
  0x36a72163f90b0feada2a993999e0f4650471ac771e87b304ca6f1f468a161a539184d132a941ecde6089142d5ad50d51aa628d57e9bc7b529e406132a56bd1f5,
  0x46c1e9c55ed70735795235ca92bc5795256d042d926519a2651aa51926793b8a6990b63795e518f29f1aa1c5210fd12d32af1ac9115e819582f8da84b549135e,
  0xaf328febd33c33d7293092cfd55a08af3290b1cc8124dab070de
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 76
        (br 130
         (chk 9 5 3 3 5 21 (p512 [
  0xa35cff1bc2047f6b9229d1ae1e5562f46d3da9cd103ca427f41d3a6ab2ce21b4671fc7b29c1cc82959a2510c61ee8598ad729cf6519a22bca9659bc6a9e4fa9f,
  0xee8da4e698408fec52e8d5b153a90a9d562148589a4eabc27b27529272a49d5784ec9d132a4c52d6a59f9bc6b922ab0c56897992cbd671d07f204ff0de5f2458,
  0x39b1460a94791f4af0d311b378f22fbc8d390a9d262b61826f3fe56c544c44e3695a9c688c59187748cde5f2b6275218db5d4631462a16d714aa4a4b2b1af131,
  0xc5f51b1427a714845f379a6a7246528ba5498ab38a9f48da427b89d1fe7d08593cfa6b9bd963c82bc6f65a363dde40f26bb147d3d9969d12b1e4fa6bc854e0d2,
  0xd628fea524e1bdf27f86f2f9ed4e4e5232270b14ea531444e4651a747b9aaaeb249298a24a54683273deba7915d9192f89831a466f4e87b52cf56634ca915b4b,
  0xe4a524683a16529bc51279ee7b216730a593a26909214ce46cb5798a25e2fa4b273fc52b5d461dda24e46d4f5072262763690be4399075197c979236bc946589,
  0xda914e9c453afa48a262451318c5526939514790ab3d9263cb5c91388409c426a94d512f09138c8ca593a2b359e8771aa71344dab3093274a53ec938de1e94a3,
  0x130fb3b89ca3688b14632a4f635d0a654ea9c3687b35c35cf63fa0e550de695e85f1fe37a4437b5d8a15f234fcc5196a295d5dd5e5197a127298cb2353b5c538,
  0x489a2a30911bd8a688bd3681235d93a36c54ea4c3eca51953a6aabc9e97a24c45bc8918c654af4d56487dc9d359091b152ff2360baab1bd4a505ff2714691237,
  0x4f46d1ae52934d12468da22528ca09aa5408fec517a0debd
         ]) (by decide +kernel))
         (br 100
          (chk 8 4 2 2 5 13 (p512 [
  0x2156fb41c50e8e8ba9c2eb5e4229d4b554d70ab569026b9e46b9765e12f40d7a6a9954615e538bb2128d1208990ab4569467e8f2a5121b29127d1749eb5d6725,
  0xe8849aea72b497a94855ecf4598d52cca55195a2cc278613dab6422f493102b3294852b626226bd1746d354ff15e2ea26ad0a194e3352acd131509eab66a6b90,
  0x44d4a8956cd434c7f3e8a7256539ecab5682695b27598a9ab4b31e4e20c1579f45246d3e93544a941465f59e4e9d0891f5668509d5798152d27529135768aad7,
  0x2f4fd3d8bd33d024e8fb1ec98b54e210a38bf56634c931267bbf4a30f6274a548dfa6aa9c5295eb3449112ba7d94e7917a7dc846a9ee4c4fb528f7399fc5e8f7,
  0x89ab4a715d22cc41ecd31fd5a4ec8451a9697a5633c2cdaa7d2b456c4489a0a92fd0f2
          ]) (by decide +kernel))
          (chk 9 5 2 2 4 18 (p512 [
  0xc54542493a8b3d56bee4a0a73d8daab304b314eaf092a058a24ac5215f6a507b7d95e69ab46086f4bd8a688d1569cc53a965190a399a22b456abcd7699f5fa79,
  0xad9a84896652c9cff4ce7ad57d82754a56b1462a567f0854eb5d4318a3f95f4114e818e641e4e4f9270da908f6ad57851c8d318487129ca36bb4ca5a4242a7a4,
  0x1d20ec55682b4fa8eabc8ea9cd74e82f9fe8485f1cc2fa16d7424ee59c740698a59b548e865488a7244e6ad03e6fa9d18d275853ba5656c758aa5558ad5540e6,
  0x2348f66f7f9a6a75187b54c9f2275505d539559e97a5995b150caaaa2a15a528a52bccb7d8ba7e2f5472590bec3eaba3686b87f53c758a4250727c7d0a65393f,
  0xe689a6378f935cd1178f92bd3a0f93bab621b14b627cd1859f46287d344a21fe3eb14d1aa9c414b3d424c16ba24a091557acc1ec7d5e8c15e4711ec9d0be9198,
  0x31ccde4fcd72bc7e8489fc4f1bd3a57c9c449661fb276a98b090a3c9dfa3f98b1b18a5995b155590915eb315e6511b7faad4e14a7f8bd488732450ac52bc2f95,
  0xa54c48e6b98a409223f4c51127f454a37d1aa3564e3162a7e8af35d3f84d542bd3a1fe84c8cf92cd8a2bc916a8733fd5a29cc52b4b38ad0626ab00d520d544ab,
  0x44d04a0acdee2467f8be17da25051d4487cc8ce2d75189d1c493a5efd296aa2b4a715e5691cd7196598fe288a514acb2cdaa27aa58a86556c8e420e657bf4a90,
  0x68832ab49d4ad1b53925225af210c58e8d115cfdbe9272881a51239bf492ab47ec56821ccd714f231227f9ae18ad74ac315af7d919941ecf9628d74c4f9538d5,
  0x27c319251c6126ba9c9f9fe6891d3f5ae274711821dd3a38b5e362da160814e8e2a734656a307b1f5aa17d28abd5a
          ]) (by decide +kernel))
         )
        )
        (br 79
         (chk 9 5 2 2 5 16 (p512 [
  0x115a85172569cd4a2159a122cd2941559a4e9ac2e4ba368b94ea9e0a41430abc569cc6aa44e215ad53e41b4f9294853f55afb2e4528e265867a4d7242c14fa79,
  0xa2359d43e9cc359a25349d3e8a33a8e647616910d65389f94b250d4fa1ad462bd96815cc143e55a2bcad29c4895a7f15e6315b034e8ad5c8a7354d7428d53f48,
  0x2bc91a374f6ba565399668944579224983dc9df6045a8a4469294244f6318e6af6b8c514a5e8e27b2a4d35390724d4614a8121596215a26f3e8cd0a38e9f4611,
  0x9aa85204315a65590a9103f90ad7aa8c618d229d1a6244c613a912058a245a31d0ba1022f2758a1ec912c82f2764ea553881031a145d5e946d74acd132c54a9c,
  0x1919128aa048aa4632ab07da74d14085494a811d43a93a9309328d3a85a44de2229124c810939fe889a53a1bd22fb24e49e6707040a746ba15f6cb344e22aa37,
  0x65043992518b231fb1b6b922f70fd6b9fe488d13f55591cbcaa9156b9a684c854e2bc115255ea226aa2448d7a2a4c588853af5111129ed45fe850f72a58a35c7,
  0x159a388d5224ad908ad0a47fcbd3d3582e9eebd344484a95e92f7e9bc3f512224850a39aa4b23289c42a5126b6b8658a46a95a2750a3552240a8c454ad28c85f,
  0x9620547211022154673125424714fcf64254e123274c4a7c243e9a25f2224490a274a93eb5d461154493ad74acd115a6ba9e422b42bdaa9d15a6a97596d30a22,
  0x304d113aad266cb0fa38919233115c9a2244d1428d14095aa305c94e895e91956835a95
         ]) (by decide +kernel))
         (br 72
          (br 130
           (chk 8 3 2 2 4 19 (p512 [
  0xc1e47a328c128c4996460994de4941dcf7378ca3ca8cd61bcd5388ab1442aca31de4e28bed41598a5194a30fb3faac3f9c54e1bc2e9ed720f640a2653abcfa9d,
  0x9ed73eabc1b4929f232a4daa52a9c4758a1dc7d305aa669e4494a714e668a65952acc3685d1fd4a8e8344ff3f0f63fcbc9392792a7e24e6b3f8939fcbea559aa,
  0x899ad8a345ae2e4fa31428d8a68c1cd769a4c379461bcee0c3254acfb09f914f6959bc0f6319bcee89b5432a958a34d0b0d53d9021ec63378ca49b1446e4a7b8,
  0x1bc1547d4ad1338a16bd354c10773799ed10fa7da16b935c19ab95488597238c1c5e99a
           ]) (by decide +kernel))
           (chk 9 3 2 2 5 20 (p512 [
  0x724ca36a8568e7254f43fb34cf06f56b55f61f6cd3540ded54953156b4c2f9f65287cb446f56859a95120678187b1d538ad6a9fc2741fdf6ad6a835889c55679,
  0x112f64aad0358191ee452e91d4e44cf71ef2f598a18a5539ad13068c9d133facd5a5ec742dea5d34b325e569fe6a54838ab57a2cd02a0c5557190714f4591fc7,
  0xbe45f3f8511954a1bb546a95a2b4e3151ee25e89a94d134cff1d53aac928f714f445461fea335a17070c151cad7a166628d6a52f48b9fe1ed0b52a8df610a535,
  0x525668c1225256a9113e62a4c4d7226688d50ebecd3be994e23450953417d1356c2ca90ae3f9132f85f44ca9a088928c8c19a428f4513fbed664bcf74249784e,
  0x865549a62828aaf5ae688f70f94447a424611bcca7f25f0b085c9d1546d9a51bec06ba1d3c30a625f3fc4d5a354411f2a1ab45ea24d10d59e909a19a254c8c4f,
  0x35ecf42b47f9355c98abd14d1c57a19b692166b52898a7aa0ab660af43ba955a5c9a26f115629a25690b274f9be9941ad7268a05460de2be26a533d4e59bec4e,
  0x9d359aa931ec7f2b4605aa27e9895b92af60e15a5caf4cf1aa6524e678d541e7e68d06566ba8c14eaf305aa1ae6
           ]) (by decide +kernel))
          )
          (br 64
           (chk 9 5 3 3 7 21 (p512 [
  0x75ae2a50b24e6b9eca35292519659a94d127612fd1ae28cfd194511666b889aa59651c654a35d7b1d1925e8ca6d109538771eca7529671511d528e2519d55689,
  0x26c91462cca382a94fa9d1524e9aa1ec1ec71498a719d3aaf28cb3648b32a4bd1aa5ea9c7e9aaa37d867354534f9598a2cd1ac32d5e539954a35c5d1c484c942,
  0x298d7539a2d30a22f632094669465ec8c7ece5f614eaf35da62bc57956a70ff559aac51275594e59b5e0a6f38857a8c6b33459bec0f6cb314a357b4c1aeaf3d9,
  0xe0a8983faacd32ca9c7ca8c3c87f2be6f5581b44a538b26f1fd4a28c5919c7957acc27acd559fad17d8688d2539054647f2f1fd092463d8d2ff19a8ca0a5f2bc,
  0x61fe3faac51538a0acca735cde598288dabcab6483dd056baac429aa689dc559f23f4c557a9da61fc530f66f14a6584fcf67f8df050f63fca6cb559dc0f22ec9,
  0x14fe7ea948da4e0cea53f91754bfc37abe3225eaca3a52aac47427b5cff55a9c5582bcab114ee2f9ecb3088d66f15609793cf6ab0af2cd8a49e565e9be4a4d15,
  0x5e1d4c21d4fabd5c8cd3ca4c9aa3a2cca21e47f3f5a22ccb23e4ff538109ec930858e9dc2c859538a73b9fc57bf4a991891a8ac506f14b5452792a732f628672,
  0xed0724a7da940eea533cc91c4deb3172d11f66a99ea710a19c359ec474daab539a614e7b4150b34cfa0b2af519170f6a721427838b14b314e2e30aac62b4d521,
  0x3
           ]) (by decide +kernel))
           (br 73
            (br 130
             (chk 9 3 2 2 4 16 (p512 [
  0xa4bcaf559922cc99b14c117a1e58a6b077257255287744dfe18327485ae590a20bd83ccc7f6299462a6671378b30d2a535c5987e5186590b25529e4d3324fa9d,
  0x254a7d07d22683ae4d71aed332438aad7a1727c9f40d3190e9f2a7172538b924ea7cca37250d63eb454a0fb195ac324f6858a3250ced1355662e4a566a141f9a,
  0x2e4a73c836be5571d92945334bd1334accd524de3f91b68d7caf29a60cfe16a512b2bc5195e6f5e8591a4af1fc6d494349f23f8c285925938cb4945d399e423b,
  0x27a8ec9c60c8556151a68c51e4da3dcbcf92f43491949cf23e4f71d53951474f9068a431d97b2c53454c863b2b13d19e5e7c97b079986d1932f17af90da288b3,
  0xbfc3259a7f9ec335a27f067558d25e8ca64834b146b7f8c92f4c53fcf63146f324bd3f9b41fe1bc61ae8e6cd2bd56649d4b90ba6687cc74ea444c1194da1a4f9,
  0x454f933c62
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 18 (p512 [
  0xfc8552842925194daa53f4bd548a91974f0bd7e98254cbc5ea12ff1a51257c75562e4ff354af12f2147f59a262a525658529bdae10962c74bd7f95eab3253b19,
  0xce379fe6d14d629e42ccd13b9fc24a7ea94bd3b8e2a90a54257a6a852b546a94afda88b381a24314bd378790ce59528fe314bd545fe8517a1252e9e46d1133b9,
  0x599fa3f89e8515e9d649f41726ba2ea92bd7a29daa35cd5428d70d23e87b1a4d52f4d7a88bd92a946a915354b31ab510e8a32ce4a8906f13d4a51a159203a928,
  0x1463446f548fe18b1d2f5ae474bd7f9fa77918378d63bae41dccb7f95eab20ed5699929d0a35e98a354bd428af4e923424a70ea92bf4bd0a56a8b31cca73da24,
  0x26f3fccda081bca96baf4cb29ccf1725ebf4d56981eebd37a94a30d75246d5292566acd928527e4fe3a6a9ae2bcda314b303f97b5caf7c96735c5e9116596671,
  0x19954a45c750ea19cd536a95662bca324a7b1ee998a535838c4d2153af4d50f6859251ed4f4cd4a51b3512c90c53787b8f28952871668a53f8a71c5fe112628f,
  0xf31d2f4474f26695e519bc5b03ccbca33ba267317a1962a3e64a29b330ee59c963aa9092ae27928cee1dcca1dc4745ca744bf4599fd4aab0f62f492bf4495fa3,
  0x6b9845c8b990a2552bd3145186b7ca3a3e4fd4751508e9dda27c8ca6d11138c8d9a44caf1cd7a0e248c5d505aebd448f21e4a30
             ]) (by decide +kernel))
            )
            (br 68
             (chk 9 4 3 2 5 21 (p512 [
  0x57f91749490966fb17a185252ce3a494cb7ec8cd1052c4437af5fa0ded732c57c94d18ea75524c5093ec69bfc3ed8b13d30c554a4ea12485098eb5c52b4546ab,
  0x4e0e6938fb2f8f7929fe4614430917a2a2a7f2745ebf632a58487bb2c7e8e2295969d5788c9a46b85e8f6f7424c12b54e2f4ad17a56c65413fc743f8c14254f1,
  0x99c76321b47313a851d4a524e859490e65447537c5cd19784e97e7efd25e9f8294fd7ba146d23c7452c55ae0f7368ca3dd215e8a2349cc9aa748a8f20fe6b1e6,
  0x82b27143938e62fa2614f1349e2e92c8c4c4f29082f89bec2b4b392c74d13f8b344d332263cbee1646c3fa74791f6454fdbaa93130851fe4a7e9512a293d0e2e,
  0xb3313559c941ae7b578be1ec5f3fcf21fab92a4d132bed4a2b47e9947d15ad534ccf182569aa0af1a4eead35cfd17c52c93aa8c324fb4e8e63dc85238772cc23,
  0x604352acc73057c554a4e99e5ec846489d2eea57e99e797d8d769a9c4d5331820aaaf3e53556885abd66fb0929faaf56a9d9213f3fd5a59b247934daa15eb315,
  0x9c2bd07298fb3125616cc637c5c454af2a50b4ae7e25621d7d152be4e1bd473d9492bcc93fbed4ab30761aa7ed2c7ecac6b8a53f4fe33974988ad6849d7e9e4f,
  0x1251f4d70c92a8fe1ae353c952fb0a9144656687b3cb2c5e9254d4d324a535ae7eb241e5f6a53d9969d0f20b233d3fa2abc41ca69e89ed2df29ac
             ]) (by decide +kernel))
             (chk 9 4 2 2 6 17 (p512 [
  0xe95214a5f1ed7229e7b14a669dd5afb7f89f9ff070bea79fefb0c3050a22ccf21a4511e5f6a52265994ad51663c9a2cf3e84ec4c7f9ec48d155ebec7934d4ea3,
  0x95c2d4a6292b5c97cd715a2325f5c8399bd4a6bd3df627a66c15a220f251a266c14d3678b91728b98b1311d9898b071720d6ad2e62e172d717a52c1e66611155,
  0xa7828cd64a1434d726286b314a52e6264951534cb93160e335071c452c14b959848e42ad10583a26b935c8ca62495668290749572a53086b49c59b34c514ab90,
  0x5583ca947f09188acd294de294fe295fe3e642ab2f49e917908bd355fe2aca53fa9df61fefb156484c5c9df61e48eaae4ab3069378559947d3f9522ace23c9a6,
  0xa943142c8e21fd972322e5387e3147b2cc328ee38c8cde9fb5c2ca94919661654a3fc649fa5ea78c527ed7a094f1fe33130cb35ccd918a7528a71d511294f6ff,
  0xd23ca9d0989b14b38c85d0f48e8a23cc9d390f25d51d1e556651f29a8ca66953258283cb5d92145a224e828f25499ac519ad10c51e54e549a27b0eeb37d8fb3e,
  0xcc7fa361832765966fb558ab5e8ab3545eabcd7538fb050ee7f8fb34d5e2bc7f83c9fad72a22fbfcca7b2ad4e2bcfac914e598a73fe2629d171e4be1434ad4e0,
  0x2e8aa9d4f9688b337b345995e3794f2346429e26465454d686c08ad3a862c8d7a1bca788bfc2bd565eb4c538379f327485111f2af3fd56fb06f3ed662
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
private theorem m2_sub_0 : ClosedState 218 (0x6001800010000000000000000000000, 0x2000000000000000000100001ffe02a281000400000000000000000) :=
  (br 141
   (chk 8 4 3 2 4 16 (p512 [
  0x67f0c95bcfe07e649fd1f419050e62060a66a0c45d8266cdd3e2d452a7cc91fc3db44b34d89f3251e52c833255e2a6cd32433592344c94dc714099c64abd570b,
  0x4255acd372712a4b48bc2582689050ad649a309525664f45119d2d3466220aa50851f60ab30a4d3e9641902c91fe40966c1a8864a549f4843e8f6d12e691acd3,
  0xaf4a92d4dc951828ba04d12942a8d145cd640d4f234f88104f3db2433a8468992ab2464fd1f3398d6619d3713f2326e1ed2a6693f2b34428d82a3a3e64a94649,
  0x4250560cdc335a28190360937528ab59d4491855c8c1547151956b5688c93052319260a4717344608c148e2e68a9c15df63dabc455297d9a2ab408389a2ab304,
  0x90b04cd14b051216096668cb4
   ]) (by decide +kernel))
   (br 85
    (chk 8 4 3 2 5 15 (p512 [
  0x21dc5d27ca6a2a8151c8f9463995ec91a23da2a64ad6561352511e7113e40abc4792623caf48c5f408854ab24578a23362a858f6b58b8a7484d117d1f27d6727,
  0x310229b0991a1648c4092691a5d0b0d699a2a19d4340926f92467c89348d2582a3e3e62b21668954b433a5ab09268f925456cea29dc4b481256128fd4c40a9d9,
  0x334ff3ba16712128a8956494923d2b12b153fd1d4d8773349f85ccc23e9b2169f1094d85d4f96a42e2e8166abca
    ]) (by decide +kernel))
    (br 155
     (chk 9 5 3 3 5 15 (p512 [
  0x92446096a3993e4cc145adaca9866a053f3b8f8c1165aec8529127418e87d0737c92d4ab245aa064fa94205362067ca053e2530552d4a8311e334d14fa4e1727,
  0x564da7c64a54b593e4db452633503304334c140d06a4e3c7ca6241582931056099ea5909555744f94f0519e3f87f4f93327c918489f81a6c13b054f99f3b918f,
  0x267f8c125c4b94ab5594415829f81a9626c499370b47d1d3fc324b54da970399d0c7da569e90620c9b0fe53a55921f24ba8c9b0d12e92269304338b5021f2812,
  0xcfc99b12ba9a2504c9af93160932125af8eaf924717038f89f0afcb67f058ea6c6799a33cc994a3a334b54a42d506689331f1056092e50a7c8f81a970b1094d9,
  0xc24a995b9f8c981917a5a0c8b92b849034fa4c399336784ab24814b8304a55a99b032125952f3f0c15a8cf27c7584cce420953f93f032133313d82a133f918b5,
  0x294ff29635c5c66c0c8bcb44093e7c
     ]) (by decide +kernel))
     (br 65
      (chk 9 5 3 3 5 18 (p512 [
  0xd59a6522e2d4c13e8af6687b09f57a065b1ce8645c4bb6309306165d14391892a12f929657d5e0a13657c1457c8c973d890a5250be4d17d8ff305268ba750271,
  0x74838f67da0a4bb4467a7c9315ec94794326c8e94e415034db449f7f90322a849d40f6af23cff2d89f0b6af28443304e629cce7d1491834b4a4ff5ac7453caf2,
  0x753265228c9b0fe3392e4f12d25d826792d48da28ba060fb4d99e4c99af924e0a771f690867c9e4649a7c3a94319b279183e5f6af1f6918d6732e89f499653a1,
  0xa3e82a462bca1938919931f818cf68a8c4e9a247e064f9ed368111e518c981a5a27703a182549967c850332536ff2461f5a23299a3b89f4283eada8eb3c49194,
  0x42556b0304f579a25b09e9f31a3c2ce767d840d2e3eb3c608baaf064ccd05579a259a066319e578cf7d96a390c181a0a7d95e3ec729f8587d9f4a54743ba7464,
  0x2554d112e5192a4b1f6358af25cc98589f29d3249cc951ca45a92791a8e33d2e9d3f849e53233244b993454d9cc40d9e578590ba2bad4cd15e953f857be51734,
  0x8249e125b09648d09939ac9395e678b368c2c3e93233d6a91c0cfe0fa671d47d90b68a06770ee3d8ea2d4ce954d8d10c193a064995e599fe2e9d15e0baaf40c7,
  0x9b254360ba77344578ea951f90b16cfb31867325267f27619a6493ccf27d3612cfb26c4c8baa5897030967da8cfe571036796a688a319e28da24a9274fbec339,
  0x166a8a5b6126481c2c334ee678cf4aa6caf0af2e9464d8
      ]) (by decide +kernel))
      (br 56
       (chk 9 4 2 2 5 15 (p512 [
  0xf14e5191ccd1365a92a254af3eb24518fe0cc476685d25592a113a678a14f9465b1264da3a651435a8d1668d13e50b3ed0513e81ab2499ccff4e8c18ea5cf681,
  0xda544259a4e85151ea9b349d938fa07da2a52c90b6970af66995262067d1f64aa5c66a845792a6693a3e5432327d364849d0c13e8ce8bc9d6a27c578f451b44c,
  0x4bb053a24ec9429dc648c10cf3f8ff4bab46092e6896a9d0c6679f27d4d8c9304649827f16c9188ea5873648ca325422dc0c4e8e6919a26485d47881a6dfe973,
  0x25c5d0bb290fa4f9a28f1096695ac9319ec4d854df6309d499146d140d1e28dfe27d2d12e64ca46493e8bbfd5a2bca325c51b45032168293e81b3d2310914d33,
  0x11e4292e3f8479ccb510e9726625d6aff4d891a6c9749b44c18fb91aa20fe73206ff28536274ff1e5269f0797f8ea4e99e25c1652e48d469b29c519f5a228eb5,
  0xafb249707d194976690a8f1f729
       ]) (by decide +kernel))
       (br 64
        (chk 8 4 2 1 5 16 (p512 [
  0xa94d85937293fd427d12a28c93508932d449966578e6164b92333caf0cf48cb5509a32516a953f92514392983233ec954da743e8a8a8d6a91a660b2b5415831d,
  0x54579264b97c2d4ce429a2a73f9745a8f629cc94892a598c94990316a499f64b2a857a1247982c94d824cb39298219c5d66b244fad616066a59f72529c5a94e1,
  0x85a144291e3444a9726b341ec934a99a2bcbe40c7dcf54e1845327723146b53ec7d82519d6aa73184ba84af27c9316a3c942499674d858973ecb51a225d6649a,
  0x82a5252c9c4d842114b51d44996a492f88fa9a551943eea6a2d0c598653dc2c2fa8a22aa7271663d90332a6e4a0fb519fc92a66909fe5f428a320ac2c94fb28a,
  0x1e4c9194
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0x489768ca49e95a52933415153450309b3d4b8818fb3f3fbfc3056a2d4d116b592591f1f4d17f8b53ec57d0c514ae679a32791a75360651ccfe4291ec93452695,
  0x245759a9c49c652849d25e52304b33248f1924f8e647c9c57d49206909ff895a9a224e732753e9719260a9cf60fb6b3445a99e64d64264ca40c651cc4ba672b6,
  0x8ed36d12066795e28d03a49dd1e1464dc0c5f7f9fc609a2278c13243cb4460a4c4b9324f9ecc63e5033441f5232959e64ca45293eff4d89f0bad128ac93f8d13,
  0xc97688a31469325cee5f4e9291a2b50fa604d14b99248c51d2c7cabe5216ad11f268ca53b250cf94a8a564cf6897ce6146c933c51a5c5244bc94fb127275182d,
  0xa8657857d0ca321351928af2f93b2cd4b93866b444ba3a1a249494f95096a494fa24c91124673b97cca51c9fc845993ecf12ed10ca4fad433e4a8ba12294932c,
  0x29a219a68a075f9196b254e856b24c133464934324a19992e938572692323e067719a41493ca6469f03dc8e4a26926d13984c93e5a9a3031924f9a3497fa6ca8,
  0x32264faaf0976493e688aa8f3d85f0c139a069f13eaf23d270b2061f56a7d84fbed2392899494ca40c2d4b63b0b67d8d11352e57a065ac949f479430c4b50fbb,
  0xf65a885649299191ea3292928e64795e4f9ec13e5f6696660a4c3d93b1f67b1929dd26523ec67a94c90c97da4c5793e7b4798c8f92e938554e87314a9f0ceb31,
  0x771
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_1 : ClosedState 218 (0x6001800000000400000000000000000, 0x2000000000000000000000001ffe02a295000000000000000000000) :=
  (br 74
   (chk 8 4 2 2 4 14 (p512 [
  0x6949247296890942e832b55880a7285a13414144d9a72b4c8afa8c1eda21ee8244aac998bad49488b8ba724f5154b60295880a8ca714e3e92ea1cac53c5d02c9,
  0xc82a532b8f9414ae2a22caf8592b46cff03440541308b233cd325d025d0e64551b2f8da8f10733c9768a060dad325ccf829c53e23644d349747cb3a52a0c8c6,
  0xc24926496a3e7111546d077da96a394d5049396cac1c4a1969f64b637352825089e2ae3e369131700355a0e2ad3e45d1f41d3245e372315f4ad464fd270f645c,
  0x1f6808
   ]) (by decide +kernel))
   (br 85
    (chk 9 4 3 2 5 20 (p512 [
  0x7e2a1747940a2c5186d1eca14588b52d2740a158a25a84a4e25b618a893b44cd9194b292643fd09a6893b44cd91851b162b412167f8519cca54b52768c756b17,
  0x13fe3a8fa5da2b51012754224e9d0f24c4a527a9e8f91ea3123504f22952351be48f9127c8712d8a33355e9f040471668f24557a047c8a11c59a528a14c5012,
  0x4f8a5a3a2d02c522aa092ea888fa948ea1634e4642c1ce0a8ec9d39b393c6686b4b4a720cbe9f25a52a529394785a121a709919ff2b14e1064f52a2c49e0a4b5,
  0xa3e4fc55161dc8b2471f24c53a3c3348b36a2a334a37ca7d0a11d3c93c82a2aa70ba3d89d46df67314a10a6994f274cc477c99c38a0a4153eaf19a3e4a568915,
  0x62be3e2be2af90b63891e1c4a7959f29f1a61a61d8ee93295f27936820e16d11c50126a8fa3af91465e6722da948494b2b0b65785d4f9b4294378da127c9ec97,
  0x99c501109275a68d9453369a13c7319d32246a497c7b224ba4ad462931d24644cb4e2d13c8fb2124994af929e2a1319790e9d414b08af13aa699b27858934064,
  0x461c6125b4f84066b1f3fc2fd9c4399a19a71265f27705191813d28b44f94ea64829c4be9f3985109a28d24399232253f3729c11ecd6893e2247b2e9c6562124,
  0x812648f10150a7c415095790142c5b14a6707e4788719c8323d6727a8da207a5f404890e235a74415
    ]) (by decide +kernel))
    (br 90
     (chk 9 4 2 2 5 18 (p512 [
  0xc7d83ec8d1d3fcbe23c895288929d9227cc908f2054a199126288964a8c6894a64a1d0646d033d89ba5abeb14ff071404a38ab24a5458a499a9f1b444abd3317,
  0x5e161462743ea050167c0cc58c8813142b8e63c90142e6629636d119e28c9729cba62c0c3692e1bd9e710e2998e8a519a51945809fe16ec2204c940683038aa2,
  0x9ca942167d4053e378be1f505538cf4794752c0d06810a38de52b465a50c68ac2408e3294060627caf0ff205a2a51a2579ee3634d031a71f46c4ea0e9b2bc4da,
  0xc9b918d17fa7e833f127a8a76454359f5018185192e4ec0cf60be8f22a3c9cc0e67d6792ea34f844a8ccd6483ea7c890a7698891f54635b44b0a02cf52851b3c,
  0x92752d491ff394063a13aa548cff4b9013442754a3ea02a32029f1fe8089b4ea5e0616f1f5464da7c9db3c529ee5623668529224695289ba3b46a228c5187d20,
  0xfd469190969a7e832b12e12b91a8c3ca127b688ff09d918ff275a60bb233fce64bb449dc0d3e26c9f4ad3225d9271052a8e8f3fe0a48c7f0ff82a0ea5146cf94,
  0x95a24f869cf5053344b946d1a085289b28e3684a16d102ea176b3fe829f2029947c0c48ca39ec37909919fe9f2524a55146d0b4789b7fa944ee7aa6a15a228c3,
  0xde7fa7c3f8a696461217398e9672253a7fa9449ec2a6a72428a213b7928c51afaa8a3c4f947675254b1b11ea48cf1ccff3193e9712e4d84ea4ea329c439294ea,
  0x20a15c9d918f6a320e34c35906a32164641c
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 16 (p512 [
  0x5080c559252a0467932731052e94611f94a370525d9a9f18a5094e28ccd3289f94a80a5ac911528d9266bee3610b0dcba51b25192950210166a848339c5d16af,
  0xa5d0fa03cf9418612754617d32cd4f8cd2044c87d2253e20e2023741d12c94089f3254aa31456489d3353e3349487cd1529518f2c9275029311b3ed92838b8c,
  0x29ea68f19a3cc2c4069a1c6731510284c8d1f649331f4892743c86a8122ac95284793a71504389f5320712b83539a8c53212308fa42d1b1f68c8ee5e4ad0946e,
  0x1949d27c2e8f21ac79bbcacda13e8dcad7903540a9295d144be96969f7178aa2c51923274850c2a568879274c93688a9fcc9409031f2c9459ec3ed020fa39a9e,
  0x4f227a6b3f8a582a043390e2782054a8326d3a3e48110369b24f221d0a26e6b27c349924fa0cfe6d09f81897ce46b13a5d528f947d2d0baa509e30a7cbe21d0a,
  0x42788a5f1224e45d4193a4da94930fe4e87f4390a40c7f0d69d8289397a7c3e90e68869a7ca5145220ba9ca944ad1ef927cfe48cf93c98c5293a388ba428f929,
  0x13c3493612ca222be
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_2 : ClosedState 218 (0x6001800002000000000000000000000, 0x2000000000000000000000001ffe02a2b0000400000000000000000) :=
  (br 144
   (chk 7 3 2 2 3 15 (p512 [
  0xe54a2b29136548d12651204d1e52a4495aa097ca91363490238952cd096d84ba44b464641434e0a9ca529188f2eb454a2962a2a480c552307f9a4e29cb463ab5,
  0x1324aa6ca91f2548dc38952498ca4e905509053e5075512d7ca2a8f2aa415154dd0484a2
   ]) (by decide +kernel))
   (br 69
    (chk 9 4 2 2 5 18 (p512 [
  0xaa443c8ad314a96495566ca454ad629d8aa525b1d11e4494eb59588f53c42d2aaf3144388ba54874bd922459a6d4743159a529343357d64a831f14164ab5f315,
  0x8d1f3fd0b0b55797c7ea169695a89a085c542c0a62a0b247d946819494b1dd3d28d1b4b63a5ac98a0240b14b55291b56497a1625636a10a4aa4c5b8b028110b4,
  0x9f2a49595847ce24c9012036f4ab351d12a3349539a5a6d7cabc47895126b492b84c947ca6654c7d19648a912a54b356a1531d425a297202b890b7d8a942e5a2,
  0x20468c74a944842c896990b21cfb406662a636d145d4ab51123699a336625494a64854b14216a1669ec478c96292b31039859fa54a962e295491f71b52c98912,
  0x65a25ad145c649b417c8f59443aa49e2a672a514a988fb4b5014f8fb2162e7b068ce47345cbe0dad14c4e21024f19506898db14699054650b8d90545e1234451,
  0xd2826494a32537988a0be4fd2962e4be331f998d34c42853199c5d198489932485a0a3490121d522862ea508f8e2d1699ec999b4a6a928b9311e4e213ea341a2,
  0x8927aaf312952a3d94f47ca334df32b11e1c51f7caa429ad16995252a2e4bd493e5354649492f52919448a34f51998c5c7da2e85cac5653d4f8a34f51e4665f1,
  0x25b0b4cd1928c3f6964c4a142a945295a254e62664f2666f23d0a8904f1be2e8f94669be4428a79886942d4a0
    ]) (by decide +kernel))
    (br 90
     (chk 8 3 1 1 4 14 (p512 [
  0x1a66812568624684a06324047d99a8589564912812171d18a64a6468a964f172022883fe9b1b369519684a551669128195869a1c8968895bfd0114a8ac5e3aa9,
  0x789f938ff29a93c14a0902954489520a414ff38b4440b252e344d352cad1a32d919294762a253053fd4b2b1326887d99aaf4080707c9b99c334fb4092aaf858b,
  0x8769946a510214982b4d4a890969c60a84a5c8d82051e43b4ca35292724ea34493e20a379c4ff27d2e25a9b9fe4f0d20ba5f495024e5254ea7e471d09b466365,
  0x11b92a3f052ce25ad346c409072782a8323082a04
     ]) (by decide +kernel))
     (br 86
      (chk 6 3 2 1 3 9 (p512 [
  0x698794a4e27fa3613d271062f3126e91a3e8a94625e47a3e8aa5c38a3e8aa8e4ef90734c94628d0b8e85d334a311f29958712262e1e48486e1c53ea31b5f2c5
      ]) (by decide +kernel))
      (br 104
       (chk 8 4 2 2 5 15 (p512 [
  0x4409520bb2f21c3aaa5a68299a2168733505399b49e89953480a17331f280a0b27425a648c4ca0aa108398a7636274509325f07a7b5194113a36be4829d51279,
  0x6cd3399ec4e93e37898cbd370d6a2a6f274e473272b6a6e39a74be548174f91a53ea34188e9fa4e926475392ea8ca938a24918939fa80a3ed3252335431b4ea0,
  0x7c518ec4c952711a6750a5518d23a8e28720a1f2992a54f5194a3fc27d47230be7fcc636830775286954a3c4c8e21947113a872368ba0c2790f1f5191f2471b2,
  0x144a5146399
       ]) (by decide +kernel))
       (br 139
        (chk 8 3 2 2 5 14 (p512 [
  0x518aff5095b0952a65e2b89f6295f1b1922bc8f498d7277d84f99a7532457a041facd4a90a628c54f916121c4a112d0553e50b1493b2464a04324ee7caa532a3,
  0xed3714e438ee9ba058a4f92342d2f3ec48d9a9f12340aa4919027d8da9557c6c3fccd99a4e578f9254792bc850793f58a893887fa54af4887c8f6cd20c89408c,
  0xa499ac524e1f65f20d8a64a04999329f9e8f9454264aa7ed054b28250cb4a0b464fc8c8f4aabca788e418a942d274a9029190b096c552a4094e44cbcff398873,
  0x12f05d37a7a8517ca090264840a4c7727c2649d40a8414d523e5323da3d9a2a4931ec4e93248a842e82ea4ca14cd9a8f07962a265e1ecc91754a106
        ]) (by decide +kernel))
        (br 149
         (chk 8 4 2 2 4 14 (p512 [
  0xbd3a4d10234d0aa712339cdca30452654682942429c58a4ba7c2164aabc9719a6495f1b192a8a5aa37d8256624898a97c2c3266262c6d32264a8a5ac934e4aa9,
  0x94546f36b4c42e2a84a8697282518e254cff988d350cb429d2e51a62334f25be2a4b4cd8590b4163f2719a4d6b23fe5b1b64a5482a468d8fd17612414999284,
  0x4d3c90a2253ac5132cd2168490542d922659a22a99b16522128ab14c9a29dc26ca76498a14ec5509054cd092663164eafa0a047c90291884d04a1b78425059e9,
  0x1ec35a14791
         ]) (by decide +kernel))
         (chk 9 7 4 4 5 18 (p512 [
  0xe47cc7480a12b0c8c85ca47cc7d199991d4651f0cd85a3a8fc9e724650528c91a653110aada47090fb424d342a9e3620a8926480ab25099aa0c8e5ac525d3f35,
  0xcd25c4cd9b2918aa7c7e161465792aa548e36147014c63a992021930b66a3a8c9a72554840be53113654c8c5365e66869a663e53a4648e3a27a0ac9d23466123,
  0x47d3aa3629232125ad2923d5e4151f51c9c85a5291a3f336694110153a12a0b265a23ef946c9720293b14af216cd0953364e4b8c98d9fe918c528e32fb18a254,
  0x274a75360b1d20a54c6719266d0482a6525578a71b4cd18f649dc9f4b893b15471f23e1249ea5485a468fa14da27a2f22dd3d1f82c9c42d1d69a147da12af0af,
  0x8a09e68a050c2450a9da66d334a362837a4b2724b2f04ac9d9a628ec6692a0af5f1bd8f938c7c2525979dd5e2a44389a66b153f1529e9795193827d4ed32be2a,
  0xa2bca36299a2f22699ac54c94f5154e3265a324d33142653a969dc3352950c6d62a7e13230da519274bc5054b97a9f7b2783ba6c58c794a952cd095294ef2dbe,
  0x36826f19a4094a991932d2825b4cd19b335358a96ca44ac9453d5e12ac9274c5296a48c925526359dc399a6254853359232503530336d6af34cde9f93a4b0927,
  0x3149893eaf25cbf93ea98cd7da9a27d539c84bb
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_3 : ClosedState 218 (0x6001800000000800000000000000000, 0x2000000000000000000000001ffe02a292000400000000000000000) :=
  (br 87
   (chk 7 3 1 1 4 16 (p512 [
  0x32062e5496a90a941e696399523ec318e24d93518c713f62e8b0da4baa59a6989b485177ca643353214656a8ac9265f245cad1949954a4c0da83a84b524d9a95,
  0xb07f18d5b25123150714051641844b35073e4911d41d46d3f8c53f48942cf9258c68b1468340c5c328da41aa418c97c2e4a8a93122aa32170562854d2f51b248,
  0x15aa12442b4fb0
   ]) (by decide +kernel))
   (br 86
    (chk 7 3 1 1 4 17 (p512 [
  0xf2556a6498442c3c99a438ee6e519250755190ef910e3ac5d924755d5aa843692e0b51ad8a67a7c648c2a914262be65e40d0e5115250a44698d3839126792f21,
  0xa3474991e41e4a31c94342df262859548a98d84cc251b2a66a29e2e1f28ba9cda29d3550d0b25cd32a516c90a3529323c92
    ]) (by decide +kernel))
    (chk 9 4 2 2 6 17 (p512 [
  0xd6a5a163d936d35287328d9e878e90333440d9e833148599e7b0f6d307f9b6064f9522832b13e54c84a0c0c62c760e22ca13254a9b07181a5c3151639c5d32b5,
  0x90bfca142d4a1f49d24e51c1da22058a1215055f40b4e2a06131a959e9f0b646da26989f29c4d8ba35b4d4a29c9f2066893e5d679ec7f83b1ad0226c6750d0b0,
  0x69c2c6989f24a8089ed14d92e539927b5281fc998fda2678890ccc634d2d0c25d1ac44902330854e0fea1b448b2a52e146828ed014d89b85a9415c6140936414,
  0xc153e1a2a71f640a8c9289a9b2368acac4d946408851714e4590637aa2485421f46f40821a6635c6d0745da249d9e9f1a240d3e19267a2c979789b4388753515,
  0x76698b0319a3ea8c8a8f6d320e1a727a699f3d21634cf62fa6e4fd4d3693f7f8de33d3f4dc9fbfc6f2887114e7f93f628e27b13f4ad21ac9fe6d408811cc8b83,
  0x4a9d0b8b8a325d2a1029545cde12d54a8c9b2550e3d83da972712f8ad0d1912b0b08b1068ca8cae8592719a398cd1ccfe31a5cf628d0f05282c96787d4fd1b13,
  0x4d4a1925092f8c86140e3aa5206f91929892f52c5c1a54a7c9b5160fe51917173e421d428ca7c4bcd643a962a27c688c67f20d1b22cf6a712b668fa2a5271744,
  0x432d1a61a443b24a15192666a0c698d34389c9063e9a6a52254611697a3a69a96971906b6493220b1d45ca313f3b7c87f0694be0a7e9f26b19227d498290e832,
  0xc94049b9928089649a8c9f284cd1014d8c9285463244ccd4a145e3687026a9546404714391b05b30a8d0b649
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_4 : ClosedState 218 (0x6001800000000000000000000000000, 0x2000000000000000000000001ffe02a292000c00000000000000000) :=
  (br 64
   (br 84
    (chk 7 3 2 2 4 16 (p512 [
  0xca30771d4650a165535928824599c4894e4c90e7d29221cda8564acc4b9151956610e973e8da4fc6b484a307d62947293353e4a42d1b5320613e8d644a8d4ab5,
  0xfb346988b3ed428c8510a27d8da854d87f4d49910a4cbe54e871a65090664a963fc7f43a4c06f1f49720f53265361bc7d19d294189b8d91525c9945b249f66ab,
  0x7711569916a727c4
    ]) (by decide +kernel))
    (br 82
     (chk 9 4 3 2 4 21 (p512 [
  0xe9038ecd5823fc8aa66430c16999e25e9651c0c6993a60adb215a87d0f660a6a62a7d5e0d67b14695a5e938a34be3a9ab062e2572740c85a744e9067ea8d6719,
  0xac1458b513e609fcfb3f441b4d4624e274f2c52cc939fa3ed054e5218db04f6af09f82a5e4154328c45a861ec97a588b51a67030ca29cfb1653b210ca5b55d4,
  0x895a8d1106329f6a7a2e4dd17aea2ac10fa69ad44da764e4749d2d44eacc4489acf3f89f3edfaa305b9590562889699234a90b34d323ec9aa431b608fb23627a,
  0x458278689f64b934a72560a25cca13c973c905344a492b433fb05360850f63705599ec4aa0e7f91b8a84d0fb3e876a89dc27506874d9054766a26d66242834dc,
  0xd3620a7da6c790a136ad44ea36b345a144e86b1dc833451704ea0c7d69982b54f8c53041b4a9a363cb060a3056a314b57d9fc4e9a297538539a64b9830514e79,
  0x69714e3f9164b8919fc9720d9e22da603191703415a6a706927da625e168360841a5d32b5026c14792d54e3191b20646da30548d664b9050d64d3ec3b1e43fac,
  0x3a48a0c8f92f4760a7e903414fb4d91f41b054e679055986140cfb2cd16991fe1343e6068ea17372064aa76ff4d8a71f48714f053ed1623b051f50b3f44da750,
  0x699793ecfe9b1fa369f64fa2cf209f3e69268c0d0742d1520690a4e0f4f22fc1427c7a339168abec33c8d06c1087698ee414fb3f4fe1a22449d1e6067eb4c19d,
  0xb310e8d93a4a9395e54918e067ea2a4f813d4e439051ac8736b4c939213f5156984d255f67f4d89b20a4163a8595d4ce428ab4c8aa0afb458872549f01ba9c95,
  0x45b4ca1274afa0c05b2707a472560a
     ]) (by decide +kernel))
     (br 87
      (chk 9 3 2 2 5 21 (p512 [
  0x5ad46d1d58229e92c1480c8e361a6b54cc741e58a28cc5a287c92e598cd949f53219a833ec9925cd306ec54e83e9a632a6466b15121e499195294149d34d2a93,
  0xcc1e60b2712993a123fa33212421c6133f5a925174713ec3a8e29293e7d0f2991f27da464f9326f6692b48c99698388ba4ae37053358a9d2561ec8b4158a5988,
  0x22c7b8b93ecd34dfa45c648a232a464bd0437be4d31930520a60a2e64966414d37cd4c0b64e388fb7e8c92ce172920a6496660c6cfa99123464928ba3d9389f4,
  0xa1641d051ee4f4510528536247099a89b9384bcacf985ca49a889458553dc5d9a1a6a1224136fb389120bea194b34da05d93ad44d06f3266a3ed2393a16cd8d8,
  0x935669215a87d48492bec85a42b5a9885ad52326cfb948859f6b514616cba7eb048ab4ccd4fa5449cd35a8b57d9161e49a2964ac849f3e456e424851f7c9bc82,
  0x94bad446cfd1759a538ea26cfa106a17c8a32171b54e2e2d44188e3368a9aaccf9679530f641506174e2c5106c14fa24109bb9f30545d920de9f62a4482a4690,
  0xfc6c28b214591b27e3cc8493a4a8d96d49545aca472b4f8a1a328594e8b1461163d9665f18a832e8471fca34664a534e29f948b328ccd6489f0c6c91669099b2,
  0xf920c8b3eb3c8287d928e29f0ba3382e8f68b25d234164a4850619a82a7d8a07233b347113e334ae5d166a728cfa414c53aca48289b1c59a6282eb14b334c714,
  0x20e4acd0f41f60a51be441c5c20e0a1bc83598
      ]) (by decide +kernel))
      (br 90
       (br 76
        (chk 7 3 2 2 4 13 (p512 [
  0x6cd0832cc7fbe8ba628c528cb382a525f4c50543153f0538a740becd34cb3509126d2568b8a120da6608c128546449671d16627cb318e161930327ce228cfe97,
  0x3fc9ccf2841b8f2106c534e529f06351acc8389517cc51acf649d0b4850650553207611754
        ]) (by decide +kernel))
        (chk 9 6 3 3 6 17 (p512 [
  0xe1fec148ca310169c8495a17271a2979b887484808fa6090cc518a688da29d2b60879a68d15990349c6d2ccc141c14599a24051593a432320290a2e85cde371d,
  0x734a94e7b0f6a33fa5cbfa2e20a8cdfd172e9036293b4949fce44ae0a9790bbead7271832118333a99330bad328282b1462c66521166098b03183210e295ccdf,
  0x6768b99a3ea7ca6b24bb271033fd9e64c6547290cda0a5e25264a2c7b27c40cf64fc9ce240c414a381b249f103a693b298c86312781b3c9498266a7e1616c828,
  0xcf66785da290348ccf95d345152ba6c554e33c9f5443249f2ec2ca5a37190fe0f65b3453e5853964c9d665144553ed30cf34ccd4f8ce648689a69d1f4c92d84e,
  0xc6884269a5442d9a6794d42d1569a0c22d1b3fa33253d98d1064a89534d19109486c37d4e97426e8ca2c95a69f421e9ac69b4e224e9d4f43151934d3e64c8c27,
  0x3acc49cfe6998b3d334ba2ee3dc0c8ac5c33a2e89368631668b9054487b4aa9cfac924e18a6792a5b8189edd51928a590daa1ce51648c95455a6254fe0fa3597,
  0x44bf881d7d07206833167e9d32a6292734c81b167e689f4628fa4957f4867e6d38a7c33842c9cfe236a0aa61fec32751916214d34645187b3186e3ca9ca18959,
  0x4e58146606c5143609531a73bbea472741890a5691b4c3f9a634efa91c9c3ec654619e2d974a31fe3984c850da3e99a8391c628fe494fa3ed4e7b458ff4fd973,
  0x5190353a2c3f8794fcc53d89548caf8da629ec5b6987d3343693a669e440cf659cfe36256b30fb908539fd66485a77d2027dc8e4e4853923669a3f0b09d3cc64,
  0xd63da8d03296a3d052f24e2576f276071950d0b13a42d419381f46523519fc4e87f
        ]) (by decide +kernel))
       )
       (br 98
        (chk 7 4 2 2 4 14 (p512 [
  0x1648f28b14246c40e0a439bcff4c89ea0a7da74a14fa0c4f8674890a4c89f7fa4c1f4a13253220c6b4f8a127c6520c50b263640ca13ed1720a509069f3264e7b,
  0x91066819f220b2312f7ca5291c74de0df033f4fe990fb8290e9f0de428c1134fd25e1f60b1d4c9929b122455055085d4149
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 19 (p512 [
  0xc8c3798d060ba9524a850da4886f29d2b291f493a1691a7c7e8fa4ea652e4a44bc9b48942c925c9f101525928511242c7b1bc7905b3d9467ea0d9e4ba7632b3,
  0x42a16958d18da07054f9fc46d424d85f5246693b1b82a2cde12aa30fa4a96c66a2c28d4242d2a470f69da363793e24ecf2647746c81a2e17050ce8e85f6489d5,
  0x6493629693b3542429120bea14eb3c688828fecd3454251a7cb6324a1274cf3f49b0573d90e10ac948e366724a4a89581a461394ab351b3048da8a60a15920f6,
  0x91729c3d90b4b14f5f64851d9a4eca51b91a84fe10b1fd925f1462a83f87c472660b4b4591f1367e9fc7717cbb8be3f8a1184a33dc6c5185f1f5423347d4aca4,
  0x893c8e3624a8490a1f91c3347c53ae619a964cc1450a361dc97a3e80cd53619c6393c8c9f51867b34953046698248c35c5c5d4a88a8bb3d53b243351b4748e19,
  0x2ab26784a8b9367a212997e8d122c9909919ccf29c8b82a82476320e635a7df6834e808990a73410aa64fa22f271328b91726cf44564a8c12a66b24a12387b91,
  0x3c571326724e0a214cf32905484fd3c89b4ba541346340c7b2ea6ac912726d157c8c93f5154a8952662e1b48b438f990a3a7d09720e0a3ec25922d325c4c9948,
  0xca6d12f1d4643790e679c43583b22da60e644b4d326785d2649993268944674b91908b6793e3dc146b1f28bbed0626cd143a743d84d48d2147d156982ecf49d3,
  0x1e4133051f3499e93465105698
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 84
    (chk 9 4 2 1 4 18 (p512 [
  0x394b28d2f988f9808439072128d6ad325c94ace3a990419d47d09a9291726ccf290655988b1f4ea36c6c7ca7c4b9922b8c942d263252946d361c4fa996692aaf,
  0xa59686f20e7fb4d0e648adc1d019786f66c8d8a42d312024c5019695b1b5989d2b50b28ccd4b89d9089b25c34cdb29045c1cad0a2cd94c849fa4b015a87fa068,
  0x73194a7accde2524ba8c32accfe21c953fc1fd0132a8c855287fa8ccd4fa4c136369c4759888da3f2f0ca7f90e20c658b95934e3ea31f6f91a6649014d93f070,
  0x96b24c23e87d419f6184c95abfc808ff4047fa02b52ce5a065649f6c57e8819a6b58ec6d46324b529a8ebfc9d42a9449ce69b92e08b294dd8a5993912a4398a,
  0x3388f951b4c345173aa863a3446f48c68c856a9f0870ed019783450f2f0ca92c856a46c874849d598c94b8654a84192a59cb45998b1d18afd23e228fe1a56b37,
  0x39446d7f90740c7f8b328cff650ae7da0e7fcbe52106368fe7128cd339a1c169234ae5e1c4cd1aca321c95ad4e6970ad41d0e66946369152a2fb266a17c89792,
  0x2b29215662544a52ab31c48552c6b29d0633466be49503a99c8525636b3459bc3aa9a2cea645c80a633f1b65e1f459c0459bf4489b4ae41d1729c8da46818ad5,
  0x41c28a6c5192a8589b2ce5f291f65191626c8b0b691ca566671664a44590a43518a32b52a7f0953e922428fe49c7f24a285
    ]) (by decide +kernel))
    (br 87
     (br 141
      (chk 8 4 2 2 4 13 (p512 [
  0x34fa644fa965293d476724c4264754da7d9a295a721037a469ab049d8292d2728092142d0196c147d3f45088b4b66a44b3490b4d3228c8326a82a16419954a95,
  0x243258a7ec5c9f9f89294ec914613d4b1720a3ece641a7e6a8b1fa7d8fe8581be4f7312d2ad2c53a972320a9ece49e9fa8ea6a828eac15991d12550b34fb274d,
  0xcd29489418fd24a3a9f522c9073519826689f8c195d65230e2a69827da4b3582848b154a9f1250f6a38df49648911b4489bc3686124a962e415172953e1fa4db,
  0x5a83dad5253e88bc04a714e7e8da65448
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 15 (p512 [
  0x6d0b2856a17583054f87d3e498a0e90b3466ad505112d31169192b4852721648ce6cd5a9f6828a29fda7294c8b58f3410f2f9275291830534d2629f2d48d4a95,
  0x3ea7a6696b714d5923a8c94c99426c26a4a9752c83668f91d58a50531649cc1c9fa3f5921646d4d62e90a96528b07db05f21f4cd4e866982948c12ebe42e8fb1,
  0x997c8991352520cea242b51d47d828992b428ad44c95a4898a4d19a82884b2505a59f65056b2513fb9a6652d052d692324cf9289fce4617d97c3d99ea719a1c4,
  0x13585a94929fa90c7485a659e14aa1264614c46689a3f54e24506142cd13c99368a52cdc45096a5299b2120a49d3a3aa433594982652ba908fb9a89318ca7648,
  0x6b31054f946cd34d3227e2fa8437a0c4bada27d068096b38b34d33a81e50666acc4c45f2e922c549820d12c533c22531244fe7eaccf952a74136750e45d29c93,
  0x91f4c512145ccf4d4c14c9f3594f84ba64175422859a679215a92325ca2a568bad5329f949cc12252d0653c1566146c5334378c533ce21c5212452b2ec153e21,
  0x7114238ab4319f2246368eab33da641d58a911425259a5a98a1224da0b4929d927d0cd3e98a174cd56a4c3e8c60b556a64f
      ]) (by decide +kernel))
     )
     (br 75
      (chk 9 4 2 2 4 16 (p512 [
  0x4873648ad529ed2a3f47f98d1f1a67e92c819218cad4ad0cf0fa0b54aff60a4c7f88e19f2b819215a95a8f9ed16a705698230616688692d9fc2e8f29926d3ab3,
  0x4a13321284953d9fcd108b16582328da34a6d3ab50ff21412cd64da744ea067fa0a67ad5a25699213a4146b33da264ad4f936839a6c6b0ff609a6a50633f4ba3,
  0x5286912732a947fa7e3ad10e6328a5c9cff50d9e1f59a49c654cc845288b255fe0e67f26da21cd9a1c481c2d32255932b9486910620d324849f3d92acf09f2e9,
  0x2547f9ec3685d4a8d13ea7c228438f6c14052a36b2481a421a53e0d29f9bc74e640c22d034f94620a9fa29cc3353eff4c8a127c950e250a2ca0b24349fe41507,
  0xf9abf425a7f93da2264ee7f1f61452f2547f4f822e5e43a7e3aad2853ac107f42c68c754a08345c647f12a1c492329ec2491620690b448b52a6ca31468ca7dfe,
  0xea7a3e52f8f8f91f6468c92746617370f63f482a3218e7a7ecdd4a1cc773fcfaa332959117371162787b4fa3e830a2968514284d1bc83405162075b20cee9b09,
  0x352a2c908c921e823ec8b3da540a44d8eb449240c1a53f1d11627c9b7c890a7e3b372134513e7c9f62029f26a67c14ff3252a4c87733cfaa33984ac847d3f43,
  0xa28c947030e21fe3fd9f4b28e064ac8b40df273266144755287da950a4c89f1ec4d26c1454a4d992ad45864c0d211470520b354a9a219ead0fb4d5
      ]) (by decide +kernel))
      (br 83
       (br 63
        (chk 9 4 2 2 5 18 (p512 [
  0xf40d174a83da2eff4584a9163d8d31b5293e21ca58e8c9275f234c871314ad2d214cab4938fd1f527648631249aa2a8b9fa1ec6924b26364e86f3e4693453eb3,
  0x2c9ca542858b0313a4f89f6296b27528c10da1b56b033e5924146288e459f64aa94c928c8cc0d0e2741b5431b28c7f9e4c90a16888a3c87931992c54c9ec1ecf,
  0x314ba651f681a3e7f9240ad3a4a92c4863681a1d4a3043ee362d6069d4fa2c29f3912a85828c50f9314de3ca764e13b05818b5284c516a7d94262a7c7922a7da,
  0x503236d324a9b91c148722a49d1b285832139a7c23e9ba64873994a8d8fb4f93a0de732743293b2713f1b4d8268fa7e914f9518a0a2e43b256a952367ca06236,
  0xd326d18a8196a21c49224344ca2491283528733fc518a3399fec5325326307130440e0a9096b1b1e469a36fb418d1256909a29b137037f8b511b175827f8c13e,
  0x13a7eb0439c14a120a1feb541536112b5284c511d7fc1506a509b2863a629a63488507ec5818670d23ca75f21f2892859210ad30e6f945
        ]) (by decide +kernel))
        (br 61
         (chk 8 3 2 2 5 13 (p512 [
  0x853e67c9c4dad4c9398c91faff2744e9fab3192b516b1b33a5422aa58d82f0acfb678a58f93e2965f3fc9f13e51bec2ccfb6794a4f8cc6e47c46eaefb40cce8b,
  0x2a522741060a43c0cda2150533cb5689cc2d58a3c8de247578d837a47050de94a864e284792d51b7da7c64abe18cad2ce6a32464c6c9d939fe4986326cfd0792,
  0x33d193f48cb247e8858296a49b449392346e3e679fe6316a4e9fa2d5926090533c8d936a56884cb444e92b6098a64c0cda2248d9fec9236a505e993199c6
         ]) (by decide +kernel))
         (br 69
          (chk 8 4 2 2 5 15 (p512 [
  0x59a817cdac13f4c5528416067da36c17fa7c4bca5a3681a1d926993e314c97c9035aab42394a192a57eacc648828a23ca7c9bb3ce6294ca13752a84fb7f96693,
  0xca4507d4ec744ebe4474391f46b328f94e9744ea154a0d626e6e7d87dfe870d220a3453ac109d7ca522747d82b14fdac8f94147c8d32760a850e24293a228d2c,
  0x82174c12599e13d030bb2946d6a652667da36a591540c8333d6aff1fa33c908ba4f1068525a744de0a4856a7d89513669ad48abe5353148f8912549f17649330,
  0xc109e4b2d446d
          ]) (by decide +kernel))
          (chk 9 4 3 2 4 18 (p512 [
  0x44f9fa51897b24a50ce0c63799e5e8f93f270a5224879793f35091294b564947198d864c6c3ea8c32636630fa50bf451868a7507352965187d2d4a364c6652b3,
  0x4b030d359e0a7d9036492f27d4a0e6c95a869a94732655a33c6d363f43f542699f489518648fb26cde3ca0a45d0548484a2e2d21e6e20a8ba5e99295fec149a5,
  0x1f9b86f22a829925bc432f0a14c8be9f8d93a3041cd2937b256a264a52755a20a992d48ab244396a2d41f45a5696a949bce64eb4c4ac64bfc9d608c92d5123fd,
  0x5273621d96a3c9f69d6990518a3160aa1494e6838da7c908a52653e06b4f9927309f3e5832121d3612235992439cd2632546ad096485f63590e0d627c8739c25,
  0xafb0c54296b4504196afb39a069d0d64ed3a5149b5aca64e48c2449960a2a23a62a147d2d44cc7c767d9cc3149e16a03aa21d494e601dfe9b04e8f2c1828851e,
  0x5399b421482b14b5105428fa62a6c628c19b96afb3984ea1c8313695ad6522745a9cc9316a314b518a60c7ce67fa6e06314b54856b082a14b5485832b20a9096,
  0x6dfe20c23b1f819a2d319ccf2653a1e441822c0cf96983e92641c0cd13389d3fc9321cbaa5628d306f17c3293d4a67c0d6a40c698f93e8f94ea64c9192b51f2c,
  0x47c9e856299e26caf99e8310a35832c746941ad42460ac55284ca744289e39b14b50d381a950e21417cff8ea2e2454ac549b44688adc7e062940fb538fc0e362,
  0x34d031459799e73084a2e8ecbd1f40d3252b1441636268909f27e9bd2f4e8c6414af9fe830de3f542
          ]) (by decide +kernel))
         )
        )
       )
       (br 73
        (chk 8 3 2 2 4 14 (p512 [
  0x512b214d9cc2649f6284c9a73522efd4a87933c9940cfa0d14f8f4990e23aa853a3ec7d1ec7927c9d16ccf3999212ac91429d01a48a953e5927324250bfd5aa3,
  0x5ad3232a14e8cf41ca5aa29a8c97ecfc175429d328508568d25d1e46b4f8fa4aa95fe8b0b6359f27d86334c8eb152133c6b254cd4f8cac0c6b34c4ad034a5929,
  0x9f485fe0b6cf3247b095a5c9c14248b347d649a25705f20c3b1ed9e68820c9567983050f67ca864e9d598cd28487324d31a664a555a7f03f9333f59859c14ad1,
  0x4144fa3a4849982bfc5086699c5727d2220cfd26ca10cd33e0a5099d3ab3232ad26e1d89b2543690a2d4f8832429f4e82553e4eb04c956b4c4146f938
        ]) (by decide +kernel))
        (br 89
         (chk 9 6 3 3 6 17 (p512 [
  0x9236d124e64ad42067d64a448482ea3a32507731934b25b23938832866a325faa34c8551093c94137b3c990555864242da2b504d9460aa116d4960693c653b29,
  0x2d6896a45cd11beda4d4a5b45233264a26c61324912692d48cc94a8208b61f8de7f18c64bf506655285b16a4a9fc50ab44156a569a2a34f8494832554240e62c,
  0x30ad43083fa0d25509f426936508da1b4ca1d4fa912769a86f114f21ac7521c3a9952240d0b28d1b19a81cd43a8df2750a559210c85cc4612923f87b45906d11,
  0x946919d542203051423231d41506245212864acf8ca747c8952b482142cd1f4b532856535509224ac140be4ac15425a994f61066d10e9288b284871b4792bab4,
  0x46f3f92512737c849107b48a4237a0d9e1412a9bd822028323645c2d322369392a41c14449060c616990c09fe42cf2949b2068e8b285b456a49c5d5849290a96,
  0xda8e1edfa3197e7e24442a6248b245dd318586f4da2ca5a4627a8e5e04f45cb490c147ea7a829054b582838fa648a848c152a48d5a414a3688912859a9f0de17,
  0x441fc4a9d4ae19ea68bc9c5948e918cd92a2f359f92b0da4f5199a95b95c24939199590b4ae92b529645a1643c5e5ec90b532616292c97e94f52c4da6b0548c3,
  0xa9949c5a57472169a8b596c5c7ea625690b8baa64949595951246934f3f84e617032b64a89595aa74f495358f90924b4b524aa856a92a3101b8a933d3f9094dd,
  0xb542c1b441a8a9305293350a13fa7e8320a18d0b8e8833e994929274a8675294d4f4
         ]) (by decide +kernel))
         (br 86
          (chk 8 4 2 2 5 15 (p512 [
  0xb6493b09b398ae7b45d6a1ec9b2426789b30ca467b25320be45c26d93314d5217fb054a1921fec9819f69b1cd0e46c52b4cb53f421cf964828d82ff52a6d1695,
  0xf667881a4e7b91d0469a0685a0e67c756a3348b142f940c6694181ad43bb2481a7e1fe465059b214da644d8f23042d9a615cfb3d914848731fcde0ea451bce29,
  0x7dbe4cd2d53e8b0fb26d1622ea307951a420f2a310e42c84769f242484a14d9f65183326d928b7fa940e7371c4439ed4222da61ec66c1ccf1454acf72311741c,
  0x56a94a7c4fa52f9245461fe334ea9f1f694be5367b11b48e3a7c8cf32481a42b551890a7cc90ee4fc0d368707f21c438be44c5c7b519f224273315290e627473,
  0x3e4cf13b494750b551a14898e9f29f146214753353e678a1304c97c89d9f2691d4cd33e429b0428eb212263a4a5f21fe21
          ]) (by decide +kernel))
          (br 90
           (br 142
            (chk 8 4 3 2 4 14 (p512 [
  0xf26e828d9339487f901104712855d2e93a36a7c458c1404da62a6e0606d458c69b33c35a363053a46d291bc45bfd420b4714da7e422364e9fe1154962a7e2e99,
  0xfa790c52892122cd2714ea7c8da727f90b4066642d01938bd9b4ff1a27f22c6f8189ca752d196423029ca0668bfc9ba4f2300e1f4de496466925aa54fa6c4945,
  0x34391b142ff26e699cd163fcacc6d0a6046333cd1043c6da6688ff34d167d314a20ba3686d3ca528308b8d92b22dfe7d349211fd1952828a42691b42ea0c2e8,
  0x49c275a60fe9d93a948c8ba1fe41b4c60c654a8b06b46ce67f9373fd1b143
            ]) (by decide +kernel))
            (chk 9 5 3 3 4 18 (p512 [
  0x8c14909a32927a1f49b8287d26e520fed145d063b4f84d93f210f61ed37010fa21d370b23227c991ac8926c4193ec133e422bb2195c144d99e1b47d68ca53aa5,
  0x4e5f1fe36949391fe949a2d322e9591290c65160de7fc6c329fe3fe0a404d13f90b2026d3450f030d34a51620645d7468ca52d7fc85364aca325a1b536698fa6,
  0x51d23136ff9e84dbfe5a2253b4127e919469689f4e8a1a469b669036789f33ca393ca64241d4132439a532719a7f98a4ea0242d271494aee2c594a7e2e991a62,
  0x6730513e518952486d8486d254a312a4251b4fcf652a11127f949949053fd299e891bfe5a4ed06564b54349c66a367f8cd96a6c52da666a4ea318244a744d9fe,
  0x90150484b048906f60cac49d03609a680a8d2a36a2ec921225450c6e4a12aa152652134329ff4109550a93299e9233fcc9ca48d9fe94a6cda1b53a4242098127,
  0x8942830fa50906850ff60a0e8b0713e9420fa7b4289b459443690717c714a860a471b49d0a3449515c5f1ac7d3c9a41446926a0e2548391a74de9f232225363e,
  0x648479346b71b286939274865a3452b9eca6460e3593fc511ff411290d3aca527f8f683388f20fb5d3492328c84255fe288fa1a6951f6472b4e87b0c23e8da3,
  0x459491b60479216cf0f28fa52a29ece63052d2524a606316571b41c4fda61f52d4dc8460c65fe28d2726c5110349ca345232466424ae5aff06995c7f0d63fcf7,
  0x90c65271824fd
            ]) (by decide +kernel))
           )
           (chk 9 5 3 3 5 19 (p512 [
  0x5a648e9f24eb3c7c83aa751b528a133d32830c66888b275f61fe634c99e6908b19da60be65284508bf1f4c89d6788f97ccf419ec17c8309e996999e8ca1cfaa3,
  0x6898482becfea50be3f5f6439921fa9521d4a4f8a527e323ec8e9f64ea648732430a94ff179b89d46cff13a46d1797bed191037f89e3fce63fcfe284699fc5f2,
  0x1070352ccf12a61459d44489b46d327f91b465050eaa14ea1c91a367ca06c91a622d2a1ac3199c9f3c8fb33c9f4184ca0c7543853cd1248d24f13264c9c4f9f2,
  0x482c7ed62746523a7ea8450c166a4744fa74671a626a56461fa95275fe9920a3e47ea549d4c99e2475d52c49d3f33404cf8487c8fd4aa64cf308fd2760626483,
  0xd24299829431d8d8a2b44f90fd508f2952747ea7ccf1054f91b26ca109d2ebed32348991fa953aa0c3d932c939839c146934c790833453b1d1018ea0a46c4fc7,
  0x4834b448b4544a93e615299213aa58b9fc22d175293a64a1c45c80c152a9a94a294fb325fa4bd173fd3949c4f94a8b9865a1a6833ed3a991fa264a54f868a949,
  0x8b8ca0c29642294ff0f4573291713ea514593a732341bec3d8eaa14e87f93ac50aa918d2831e43b93e1a2fb22c9f13e83358d18f88bc544ece666a509545b243,
  0x688d340e67234ea6c8189927d8a11f95cb5033f445c5441e97214a864a94919f69927e2e34445a94134ee9923a2960e27c6b1325293e8fa2c9aa7b098284fa82,
  0x3ec82b44699054c8a9b4ca1689f7211a24764281ccdfe0fe09a4ab4dfe50b441dc9f45921344fefb13e909a23fd1512517338d841883438d13fb4cfb4144dcfb,
  0x1a2b3a0a90b4c7ea2c3f861969fa1f67b4a8d64558a2d116414fb288fb20a2ca0c773792121da69d24e6986f0fe0647ccf99882c0c2560695a2d6b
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
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 138
   (br 146
    (br 85
     (br 137
      (chk 7 3 2 2 4 13 (p512 [
  0xba42b3aa70fa0c9ca3b5c6696f54e4f0b07dd1edea0a9e7f2623ee4e628ad2e727a0941919655f6873f24e424af65931628c5a987f5153d9586598b095067f2f,
  0x8b4b4ab19262a0aa6c52b2aeaa6a91193168e499f6af2127d8b
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 17 (p512 [
  0x8c247da223ee1290a94255f71b53c9caf92f858d5556124a49492920509b0a84afa4f21529473ec4b5f72719709488a297ad71aa6b98b0929afb29e7dc3d5f19,
  0xb44a9129eb4c42c9988a9298cb4a121e98ab288a7e42d31969356b18a1432146edafb15a199024450b0cc813da5ed728e8590b96d4d4a1347db5cd3155aca5e4,
  0x85192955081fd9afb35c87a167d86f264fb5696b6acb41fdf71b15a6a8a6cfdf6336ab095989535ccd2b484b54fb10642926565617daf47da0432d9a9962890d,
  0x6624fe424ccfb46c9ed72b234cfb35ed7090fb09bb11f6a39698584a36915690b2aa20c418fecb7d94d32612cd29a85a8e20c7f27df66bab46a8cb969a70f192,
  0xb095093122ec50e2629333b8cad7095629aacb18a315970f18a659fd06af0996aa22588c92c4bd1f685a129e87b2a45e8454091c9f66a54cb6b92d26290bec32,
  0x58bd2a4955067e87bed8a122888194c2772c49136886956589e975090909752d4c54acb448912a6a09526294afb0d73554aaaae63ecee448d795c2c8594a4bd8,
  0xdea7b5ccb222bba9f3fa2a9434d0348d4a9482f443b4c714fd3caeaf72f6b9f63353d1f67f25e91a7ac59fc2434d0b5e8da34d4a4bccd5496112a51c45092c29,
  0x2b1a696ab65ed725a222c5a78bac3c7f7d8a3c2d650d394cbd3f53dae2870f1fca929e2255251d4385b2c85b5c21cda449116bb1442d9633a072f9887f10b3ec,
  0xa492b2d054cb4c587916af8c51425698b0fbbbecb696666a9652e2e3153128e998fb98907119f94b0b5e5d5b5f22298cfd3e5043165a9f2673fa792956d81253,
  0x2c4314a0c469f3f0b150932
      ]) (by decide +kernel))
     )
     (br 160
      m0_sub_0
      m0_sub_1
     )
    )
    (br 140
     (br 71
      m0_sub_2
      m0_sub_3
     )
     (br 137
      m0_sub_4
      m0_sub_5
     )
    )
   )
   (br 142
    (br 75
     (br 137
      (chk 6 3 2 2 5 12 (p512 [
  0xb2cca196aa50b4641fea72cccb226322653510b29c992f60e65d75415694333c4fe86296f36f688cb28a9aacad10d19f99f232de7f9122350b56aac67ae64311,
  0x2365a3ea7e66b4525172509a22646
      ]) (by decide +kernel))
      m0_sub_6
     )
     (br 136
      m0_sub_7
      m0_sub_8
     )
    )
    (br 146
     (br 159
      m0_sub_9
      m0_sub_10
     )
     (br 150
      m0_sub_11
      m0_sub_12
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_1 : ClosedState 218 (rootR_1, rootB_1) :=
  (br 150
   (br 86
    (br 151
     (chk 9 4 2 2 6 16 (p512 [
  0xb3f4714591d5986b22c8590b45d04a746d4f648c92b667d3c8aa6b4108a2cc793a91e9950937324bd26a62b44a1d3ca4a7f4126a62aa6a2a9c649a2a0acd5713,
  0x251b19a939dd6622cf9286a78c51e5fe335454e1a2a79fca5464112a5426864569e0d67f48a9c628ee50d2710e7784ace3a122871358ea9e6eab2162959629d0,
  0x25658f9199529f2cb4f897454175672718aff0cba48cba7a671d23d32a1085dbd2e52c8b14684a851b8e91d4948da4ac90b352a859b3706660a9e9a9414c9f24,
  0x928ff28d1b5390b0e61fa94873fd165253526b1556c7cc6c35a8c8a99a8ba7b248ea128586f1094f68635a2e0e242c91927cc947cd051d5988ca86d7c754f425,
  0x94e29d468f14a424cb1c4cd39896439437fa2c4890e8aacc1d4cd456b62cd0722a8d8cc9ad46823351519a8ac1e663345d4246b41c7ca164aaa690acc2ccdea3,
  0x1270d11e4fa9910b23a941fd4a7f892d44928cb90e2cfa3fd0b48e870714629596a70fd39a1693885a949983
     ]) (by decide +kernel))
     (br 67
      (chk 9 5 3 3 4 17 (p512 [
  0x906b93a369f09e59922ab8ecdc9299e52a6a1a475295fa1e53e14a632a59249d33192692229f2231d8c8a9d2d2129654bf61646cfb04cbe4aa628ea8342d428f,
  0x4aab24e9f1429965bfc53e226795319ac9264d21672733493c6d217c8c5122849a4f99a87d8ba4c9133f33c6698ab38590914afb4f8b325c41942cf0655098a9,
  0x971f6f95287b2accd12e35a16cb28e3a2ac8d95713648fb2cc50a928a89962c4e6b2727a8d88dd4d6d52935284c54c8c914afb1467d2648aa2e261acf72127d9,
  0x8be7b8f4324fb3aaa67f1319a9e8cd47646265ee67a362847d26ac516150e2a5494145cfe274f226494d1166f955925454a13ec92be489c453252ccd3ecf94f8,
  0xcfc3d956f709a98a54becf79fccc3352119659a5c8ea848ea8e52e22ab9fc2ca39f71b23a6798a3f8d105e2fd2c1acab2ce6aa294b1d1714251d5066a62c543b,
  0x3ec4259a8e
      ]) (by decide +kernel))
      m1_sub_0
     )
    )
    (br 89
     (br 75
      (chk 6 4 2 1 3 11 (p512 [
  0x10744c28d2a8a86b4ac97c2e4a25691a56122167145b34fd06f344690ea929c492a8268aa59a7e92b4448735c35e8a5d4a84bca69e9a2cd48aac3ea4a35e0a99
      ]) (by decide +kernel))
      m1_sub_1
     )
     (br 80
      (chk 9 4 2 2 5 17 (p512 [
  0x1183357e89e8a78aa942833584a623ebf52a0a2839fad707f23d6d1ecd460c149194a9a9020be478f4f217d471d23a1571d52a4e8a80e8ae3d39bfc32a1d8a99,
  0xba52dfa3162b1d25e244873ec8965a4a54d1d8cc9d56a52267f8ff398932ae4e1f25d4b8558c6658cb39d2c5590e97a0b2725e3a24ecb0ba43b04ab8a8af2ac8,
  0xc5fa1e69a3f5031d109499168a8d7a691349e7335628c518a60a2a7f0a4ad2a9d3c9c8e719628a73f94b4e5fb2f1254665e4be6e3f9139fc2c85be439881a68,
  0x9194d5163e47d49c546590b464fa1cd6f45484c9c231d14f3ee9642ede4d4c954e4efd608959cd1522a7fcbc65b3442d2f6589fa568b4cd8253c14a48ea3c822,
  0xe5799ecd1fe951228e9251f4af6687d4ac9d3d82905212c54766a7ca7c8e9f67ca1610b829cc3d52d1d26b153349aa3a92c9d962270b0ee858db351967dc9c31,
  0x2946750ea7d1548124cc98287d4f50766a545795255465495564abf491860ccc40a9c8b8ea6a3061298b141032f3dc979ef913358a4fc8f0e657cad0715395a0,
  0x1fd1d2a4c9093c560a1754f41caf1527d225922bd9ecd0ab0723
      ]) (by decide +kernel))
      m1_sub_2
     )
    )
   )
   (br 155
    (br 154
     (br 92
      (chk 7 3 2 2 5 13 (p512 [
  0xdc8632bd256175212833f107277d85ea3a838c840bf5429f23a3ecd35e9674bd3e2955d2f4d3818b314aa148cd393b144f89f5eaba39a7a9189f13e97af64305,
  0xea847e9192b4fd15afb2854a1a6ad254ea49d234bd02cf08b678da978fb1a72311f0319e8ea1691c9c3ee133fa0848e26692471d4bc4ac2eaa35d5d58d0352ca,
  0x47495c8c42efaaabec859213f52724e938
      ]) (by decide +kernel))
      m1_sub_3
     )
     (br 151
      (chk 9 5 3 3 5 20 (p512 [
  0xeaa452e8684c854229caaa923358b1b1ee95ae214ead4adfa49632a1d2c44c1fd0e3499ad1165a49272b7e8fd294ada1d152124a3169e8c86bc6d2168aa5571d,
  0xfda2c25573d292928c58da8a90889cac68a4b4b41563514a1c852e46c2d2ada49f34b15acd14d7ec5c8d8a6a32fd8b8fd1fd19a7a9c7cc9446d8a92c248d93e7,
  0xbaa8aa89a23562f9320b391fb030c959a465cb363644c68a8284a8afd959695448b9a2fd2365651b4e5fad70a5355facd226345fa92abf450a57e97a40d2b928,
  0x54d53c7324431656a9a0640ce648a9b2584a9caf87742c4b43acc097aca83094c5fa8dc4d564c419b2b909f254c9442592fd2831350ab4496126b94935505344,
  0x153e62294cd9287327612c5a2aac55e9a7ea261672b91a8a4653157d43212fd0b384a2645d21669fb452169588b5e8b322d9a42d4b98c95921faa2c243f9fa3f,
  0x29639cd9555899230a735ccda79a251e831b19b218288ba9ea52247e8ee3f892b3505536c244e56b30e246d034ac7335dfa82a9c2cd4357d9a7eb4489a168b94,
  0x536b87ed64d559953a6c24b18fd534e6464d16b922a7928a7119a5866b14d7a8c969e42c4b3f489096a735c5464b4f98963236d74c54faa8a8c6d63565311515,
  0x95a93418d8d7346430507fa8a1646d431fca1d34fd2644ea0a7eb042cd9a82aa5934510eac86692eb7ac6a6c246b8d7b1ce5fa344f7484959ae7ba4235ec6cd1,
  0xe9ea198bf44ad2184ac6a5a064246aa82cd5f49d3f5424848752d634c4466427e94ba7b5c6b9fa95a9d932512b35e9e66a460d7a49493e495a92a19cd3cd114f,
  0x3dc4394f0923625b34649426286ba12a6a94d52f284acc3254a6aa8444e56a5a5cb7d0632505592caa6a82a19c884a824c97d48
      ]) (by decide +kernel))
      m1_sub_4
     )
    )
    (br 67
     (br 71
      (chk 9 5 3 3 4 16 (p512 [
  0x98731b46f285122853e6324e678a528d117e8a118dab0b7d86f22659d2c8a99e33e2659a0c908a53564e67bec6493e24e90b2511bbc6c8bc2c4199252a8632ad,
  0x4850b35137e835d2c939ec49e271ba08434cc6b1418abe452a7c444a51893e1063da64752949f2abf425485649214c8cf5093ea914633435b54549ecba33c433,
  0x354c64fe165051500f7f42e4e6f1224c9e5f6295271e4d50f2fb1253dc89528fb4ab26323eccb1927dc5d1324e431aaa31ab0315f1b41acc678739a8952bd135,
  0xa948ba0d962168ba94295f285932a17d86d2952a5cabc0f8de33cf62591b076d3a721bcc9ad92765a26197279ed2e0a46cfd1314d71e3b98d2711798a12294fd,
  0x47d27cd37d915324f62367d99243232629a26d11d4ca32649ed063344f94ab913aa1828cf324509929314f218da8389aa416cf9a58f65283e50225b54426324c,
  0x11533c2154a67a845092f42d3e25e93a950b45596506270513e5289f294a131becd30d62969334d92858c9224a58c8699926b42e86216a521
      ]) (by decide +kernel))
      m1_sub_5
     )
     (br 71
      m1_sub_6
      m1_sub_7
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_2 : ClosedState 218 (rootR_2, rootB_2) :=
  (br 88
   (br 84
    (chk 9 3 2 2 4 22 (p512 [
  0x351eaf3447ca9d060eccd28ca7345260ff68944975583edf228a0c4c54d2bd065392ac92162a8d0923894b83a46928ab59c74939154965a4687d4287d47e9b19,
  0xfc85599f44ba4612e559c49955491933291177c9662650b4b91741df72d093859074b92d595f7312072566a744b88b9a2a53e497478cd3e93146c338caa52363,
  0x672d0a592a5240c6a1f2c92d59a485a24944954d8a86a252a54b5a2b55183395ecd13e57992430af64a942c32540d9294be40fb3fd2949e7ea32bc867cc55061,
  0xb26fa189496b2710a78ba541932983a2ab5ca885ad4f91075aa5466a469a0c24c838bec25dfe85a65068bb34ea0691d492a694d1eb254a46c8d9571729cd1265,
  0xdf24ad2f372a2d28725945529ab5a58b7ac24bd95f69b8550ab314a54391c9467421324e22a9220cacd4949a4945a9156743d2d42a932f938a5248b344a8b59f,
  0xa45cb52669610741c9e472908aa2eab54d1b7d92740d1791cc44ba0e55823dfe40955499c4259269920e57a36837d8712650346cc49328da0cb391c844d91740,
  0x45d4d0c97da2e1c56b4916
    ]) (by decide +kernel))
    (br 70
     (chk 9 4 2 2 8 19 (p512 [
  0x4a3aaf20e3e9a22acbe48c9d212cd3dc5ce28115f3f936418e6498ff4245399cb5344969a2679c43fcd1968b5344ce41e127b4b882a5d1b1ed562052320d5e95,
  0x49a925f66abc91822a375091e5f66aac2f94d68a9ca58b83e9a242d6a4dcf93265e8299a670a740d6a7c86524d2e324cf4299b091294659e66a741923d8aa0a8,
  0x9194264c551d066992ada6e508ec19e7d324613391e835182859e4bc654f03085dd52794883dd63ad12e826942a307b5aa9cab42883122c933484a3223c5d2f8,
  0x3e44559e949933d2329d03b1ed464b89a4185092ecf47d9228c7b4a433a863ead5a23ed3722ac97cd346a08f7d99259424a70b52c9422854f03248fb334c0c24,
  0x52ed1122244fb1f424e0a8d8e64bb34389f2cf4d87323e9712ef95587348c6799252a467b04539a2e832ad5e7703d6696a26e3b29c28d9e3da868324e06544a1,
  0x5a8c6791e9b3fc1ed469339893a064ea94ff22e3db34cf3f8ab4c4a30cf231fe42c2cd444dd254a55a46b58d9091c4ff277032127f99e32a9c8f12333e9a4cc7,
  0x7ccf214968fa17e2f2791847c1d0520a4793acf5281d8c65f1ed2614a8f28447e4648d6a52a6c939275aa9c4ed1ea8a4e3fd3619d4e83146938189391d1ecba2,
  0x10667842a8d0325d239b9946494a29c3ea8c64abcba8f136ca90e2e8963345125d26731318b818d9a309
     ]) (by decide +kernel))
     (br 140
      (chk 8 4 2 2 5 14 (p512 [
  0x2414648be812ae922752907d408cac92ae4a28ca519252a0b292ac855382ea122ad5a96b263632433893489461fd827d156850c13ea750620d491032529d2eb3,
  0x8c14289326c3da164da0ca12d418d83172829f07b53860a9e3e47881b062e2d4a14fd34fa48425efa3cc0c29606c145d3a1064d94f031073313e978ea0428e1,
  0x92614247d23e7f9829b23c92a12cf09d52a4623d0528c7b818ad50ca523d2d908ff4141c50e42ad49b9fe972129d3062751d9194a49a0d829f13e47917419035,
  0x1
      ]) (by decide +kernel))
      m2_sub_0
     )
    )
   )
   (br 70
    (br 86
     (chk 7 3 2 2 4 13 (p512 [
  0x6112a34f8ee2641890aab1cd1629c3d8e64b9429a9f28b1dd9222c3251633e06715a9528725a8ba2a425294b44b5157f8ae4b88b264e731136a1a2eb52bce295,
  0x3e857ccbc55d2c4c830a7cae0f671215562ac7c8f72f39a2c51a2e11e1ed1654a8d421fe39a2e8b3e4e2c925e45c69a8ccfa0aa24bc3d92e27ea27145952b514,
  0x5fa0a6a2255138a7c84a2a28e2e9a87913ea31
     ]) (by decide +kernel))
     (br 84
      (chk 6 3 2 2 3 11 (p512 [
  0xa51649729d1d8086b3348ea2502b5106448fa46cab45d1e4f932af101558975aa54838a306a7fa94859feab94a02147398e90ad1
      ]) (by decide +kernel))
      m2_sub_1
     )
    )
    (br 85
     (br 89
      (chk 7 3 2 2 5 15 (p512 [
  0x6a0acd06f17d1f1532d859fad14593f1b066bf4a93465e33433a6cd126aa49054559a42505265a2455311f2cd2d6172f0fd239a29f06d47536548a990c7e4e97,
  0x4a325bca722e84a0b5b4c412a6f4da473d29e42cde2f94f2710a7724654a0a45d92999787b33466c15193263e4bd1f0da56c6454e5efd4f4a90a5d4d3d649019,
  0x1a266945556165
      ]) (by decide +kernel))
      m2_sub_2
     )
     (br 71
      m2_sub_3
      m2_sub_4
     )
    )
   )
  )

private theorem solve_leaf : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H1 := by
  intro c hc108 hc121 hc217 hgap hdisj
  by_contra hno
  rcases hdisj with ⟨hm0_b91, hm0_b93, hm0_b97, hm0_r99, hm0_b122, hm0_b128, hm0_b124, hm0_b126⟩ | ⟨hm1_b91, hm1_b93, hm1_b97, hm1_r99, hm1_b122, hm1_r128⟩ | ⟨hm2_b91, hm2_b93, hm2_b97, hm2_b99, hm2_b101, hm2_r107, hm2_r122⟩
  · apply main_closed_0 c hno
    · intro x hx hbx
      rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr99
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr99; subst xr99; exact hm0_r99
    · intro x hx hbx
      rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb122 | xb128 | xb124 | xb126
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm0_b91
      · dsimp only at xb93; subst xb93; exact hm0_b93
      · dsimp only at xb97; subst xb97; exact hm0_b97
      · dsimp only at xb122; subst xb122; exact hm0_b122
      · dsimp only at xb128; subst xb128; exact hm0_b128
      · dsimp only at xb124; subst xb124; exact hm0_b124
      · dsimp only at xb126; subst xb126; exact hm0_b126
  · apply main_closed_1 c hno
    · intro x hx hbx
      rcases init_r_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr99 | xr128
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr99; subst xr99; exact hm1_r99
      · dsimp only at xr128; subst xr128; exact hm1_r128
    · intro x hx hbx
      rcases init_b_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb122
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm1_b91
      · dsimp only at xb93; subst xb93; exact hm1_b93
      · dsimp only at xb97; subst xb97; exact hm1_b97
      · dsimp only at xb122; subst xb122; exact hm1_b122
  · apply main_closed_2 c hno
    · intro x hx hbx
      rcases init_r_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr107 | xr122
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr107; subst xr107; exact hm2_r107
      · dsimp only at xr122; subst xr122; exact hm2_r122
    · intro x hx hbx
      rcases init_b_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb99 | xb101
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm2_b91
      · dsimp only at xb93; subst xb93; exact hm2_b93
      · dsimp only at xb97; subst xb97; exact hm2_b97
      · dsimp only at xb99; subst xb99; exact hm2_b99
      · dsimp only at xb101; subst xb101; exact hm2_b101

end OMA.W315_121_R2_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H1 := OMA.W315_121_R2_H4_R1_H1.solve_leaf
