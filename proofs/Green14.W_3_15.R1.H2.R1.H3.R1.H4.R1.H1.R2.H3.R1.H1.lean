import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H3.R1.H1`

Credit: @Goodideax. Builds on reduction `R2` by @Egor-971 (@Genbox, @minimumnz)
and the 512-bit-lane SIMD `reject3` propagation framework from
`proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_R2_H3_R1_H1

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

private def rootR_0 : Nat := 0x2001002000000000000000000000000
private def rootB_0 : Nat := 0x2000000000000000000000115ffe000280000000000000000000000
private def rootR_1 : Nat := 0x6001000200000000000000000000000
private def rootB_1 : Nat := 0x2000000000000000000000001ffe000080000000000000000000000
private def rootR_2 : Nat := 0x12001008000000000000000000000000
private def rootB_2 : Nat := 0x2000000000000000000000105ffe002280000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 97 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 122 ∨ x.val = 128 ∨ x.val = 124 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_1 : ∀ x : Fin 218, Bit rootR_1 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 93 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_1 : ∀ x : Fin 218, Bit rootB_1 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_2 : ∀ x : Fin 218, Bit rootR_2 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 99 ∨ x.val = 124 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_2 : ∀ x : Fin 218, Bit rootB_2 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 122 ∨ x.val = 128 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem m0_sub_0 : ClosedState 218 (0x804000002001002000000000000000000000000, 0x2000000000000000000500115ffe000280000000000000000000000) :=
  (br 83
   (chk 9 4 3 2 5 21 (p512 [
  0x3eb61f71b1dd9f358286bbec4acb50f1124a9a26b8ee50e8f350de559062396320e6bccd034b8f751a6c4150f2ada27f16687a0e12a42966223450798b1612bd,
  0x61567f8dacc7d83d4e4fb2a65a1466f8db3c978c718a9b53c6b998bad4d5d485470718aa1a4e9687bc9c9b90a72136d1316a2a5222689f6207215454b2a31b5,
  0x35e572d62c24b7a9614c7f174c5879ee1ee83a5d0f146485534b9ee54e1f5596859b5cd102a96b149b25c2c479689fd56344fb23ea79f6891f643cf7a587f49e,
  0x34cf72426389559a5c95ade4a87ba559658443d456727166b96a8d109568c3d7714a8899214a889aa9527e5612da3071aa3449b4ecc441e1e32cab7bacc55936,
  0xb50d4acf9ac1449ccb3182e962d13f87f9684d1b5361f66ba7c6b9425c9f6b313e7bb1d3a345215743b0d14484c9e4c73ed6652c9c65a1e7d9af431ae87a6d2a,
  0x58d91b5754d29a4b9277d95965a747ba1ec5083316a2082358c52ed45299e9113152114d93a9e56e5290a84da27cb3224b94e8f743e86a514f4e8c70e66325c9,
  0x9c3f9222ada241e569cb14c2ae6998cb2ada3431334b8fe4f8ab2e49d81a6d4a3449092b545ae4ad8a68acc5189b90b3c4f54d81abe30b2b57e72909212c536a,
  0x54cb5759591129e6b95335cb9a76b3939729d8193d1750731a88cb5a2156d143d2b04e65b275d657076288fa9ed120e9ea9a32c65aaea2484914e8fb64d4b96c,
  0x34e0e7da8c7b850b2cb935d3a4a951968f72547d99e3dc5359a764e32cfb35eda3dd6126e761f66ba74a9cb41bc9f7daa435e427f63888c1d2110752cd593933,
  0x830359b47bc1d3d295a6379034acd155944fb10fa5a7ac909595a2e7bcb4
   ]) (by decide +kernel))
   (br 144
    (chk 9 5 3 3 5 18 (p512 [
  0xe6b35b4bc275333de4e9525e87b246694a5e96d3352a8b8b364c455227c459eea8a12a38f751ccf88acc20aa52a52e4159e445054fb2c1b4b58889d82ae53707,
  0x52a52e22cfecf95b2c658b63ed725a863324d232cbd575331665c85ed5541b7a669d3dd2a2e4b32da66b2cbd88864cae1212e93c4484ad4d5285a61aa5ed642,
  0xcd2b667a841f60a6685cc155220a88a24d10c73d9a8cd41482df52f4d8325129e8fab522282b34fe23b693d21ecd1364489b4e99b05a090957c82d6d3f222829,
  0x9990e36d57686d182895a6b054449599e84a22fb5a9aab91aaa193d1dd433e8cd6889f1a32d275615486f20ad712d82b3d36564b90ee4d8a956e5b052629fa2e,
  0xc9b1328299a68cd49a9314dcbc4ce0a35cfb325372b26ad3849aaa10d7694698c743cd310d046b9f75513e3dd0f9faae2256495b1d1f2569aa86d70e24d8679a,
  0x26b8cd4b467bec96b5c7d1ae4da3e7ba7e3ecd1598cd35d9e39b68c735cd1a093f33cd12b264a6c346b293992a99587da6c6b9a29686ba6f063924f2b52866c9,
  0x5e93a3c810974a94a688bd848a9a4e9782aac55a7254c6c8f91159a63036b89f8cf4c4e2848ab4ab5df6444cf27ab593e4b4cd4e93927d564f636d187a6c335a,
  0x41677271438283ca3f1b4eeb634e7e43d5698cd57a5651120a392a293cac55d04418b320c4aa7d568dc3c96c5d9ad11a6558cf0de8f2ae0a6692b4b442a4f092,
  0x27a4a87d2553f5ec449f99e4fecb0595b5c55a9633d2a42a5650c2a54335edaa54ae5a0b6e66b3051ee9fa2e98b4c3f9054455644517a5a77430cf9590944556,
  0x296c2c71859aa4e63c2458d4b2261e63c441fd9f2b0da4c4cf41911222bd34cfa17a2f52b119e92f
    ]) (by decide +kernel))
    (br 139
     (chk 6 4 2 1 4 10 (p512 [
  0x3146b996b534c65aac559967d96327d6a2cc55b457a1965596b4f4c58b0f1ae16acd628d73149769887b44c532d0735c344a5336de9f4fd532d
     ]) (by decide +kernel))
     (br 154
      (chk 9 7 4 4 5 16 (p512 [
  0x92de4c4cf7d2962da8930a912ba65ac97319a9fe053da094b27eadd7585336a3052b66b95649da658d0f0cf6b896de43d314fcce19a334fe55c3d1fa1c45a2bd,
  0x9eb3315f64244256393c454315188865848958dae4a8b142ccb9256228dab271212a8aba20a7be3d6533909a1952a0cfc84cc5ae0c51593ce04655ce1e6b99f6,
  0x920a1070f21f05b693149ca92ce8295c459a0ab9fd04d74a44e89d7b9af09052c3d9a5067a1069f23d3b1162b444fa0a9dab29884da5667c2484a4f052168f9,
  0xa9ea1cfe0a50d032a488cc52b2a24f6228da945297d8ad715152a229583b2ba4290910a4198c9b1d8cea59e863a441a53f50d664bab7411ef2921e2cd05b6a57,
  0x551505112e426c76a1a54a88a194927a0a745097250d2a26c715353a97005a75664f9092eb3c81a2253c6547ea209b3d8da94818ce328128ce631fe7a19c9f4d,
  0xd27f058d888acca913e4ad4a4bc21d45614a542a0c1420922d565b3c4a54a4e92b5c9661cd114159a6ab1c276563a9366993d536a22548497233aa33d1c62258,
  0xec1dd53614f62220a85c0ca908b1947754a862a513111664494d27552a18b518ab3848b353543829fc8286d2256a18a7f285668765bdc9889ead466ace12828c,
  0xa8a224459a6aacc336229893d84b2c4464e98818b839ea17097d888a0a445054e99a892a288a0aa0cf45bd0b88d3d964c431612fb20a9fb2d369f23656e824
      ]) (by decide +kernel))
      (br 149
       (chk 8 4 2 1 5 13 (p512 [
  0x993883d05291758da7283a536b272c9549554b5330ba4f8e72724e598832cda283b34ac972bd20ed584854aaad13ecd712a255aea5af447b3449e9681ace22c7,
  0xfb2e71ea340d3e4cc51c9c65d965cad48292d68a5cfb34d9e1a76f25a1b64ea524eb333c2f9275e98b330da49e5a9e97a69cfdaf112666ba769695920e6ba173,
  0x97b2d9e52cd34cc58a525eda4414bdac8b594b3c949033f12f545365661654e4eb36bc24699795c9f6424c934d51628c52aab9ad637c9e7e24e732128b0b525c,
  0x53e52cf059c9cc58da7e40c62c6d3f9ca52d70bd428a12d60651e669f9334fc6ab4d2e3ecb50ce9b4fa4e13ed31fc69a4f0715b4be0ad114a599a32913322e0a,
  0x4e496c9c52cfc34636147073ed1b53e72
       ]) (by decide +kernel))
       (br 159
        (chk 9 4 2 2 4 19 (p512 [
  0xadb55f2e8950a9a6ad46898e67b3455af4335966b9f6a9d442b6a9345ee5184196af728efa43c54bde9a5e8b1ab6f7669aec50d7344bd93a1e3deb67db4e2341,
  0xcd324814dc26da2ccd1424bead68886f2051183a7c9e95247da2d762865a3e6bbdcfba193169ca42a69e18f4d54d3993851bdd8aaf8c735d0723ead8cd62b1ab,
  0x6b98ec984d7c49d4f839af391968399256d53514fba192724ea1d4d7a35c65bdca9e5c6b9ef4362cc44d87f3470641d11a78c9988a7b44b935c99d6cfb0b5354,
  0xd6e0e1fd072a35b1a733638a8ab709678baa7a59c445964e294b5a8a87050d38891152b1453d2788893c448184a96bd6bd4c7d89116abd17a6b9a4b12d663c14,
  0xd5ae0ad14883157f93dac953ed4b4f4838fb3452d2d5514d8fe26c7f6b96b4b4b5a1c257a1366794658c9cfb52da74d13388aa28f9f63ec5ae2282ccc88e0c82,
  0xc9e8915469e20e67b2c66b06d19394b6992734cc52073d6bd949396b2ef6150d5112ad18491117241566fb212a1aa252b5c2a5ae87b1449d4f88a130716d4257,
  0x9160d7905eb5e9f6f47c16b3358e8b430cd2cd4348945297695eb14a599b3d1272c2ad84ca324ea1dfd4b5e8f752d3d62b4
        ]) (by decide +kernel))
        (br 136
         (chk 8 5 2 2 5 14 (p512 [
  0x3a3e9689b56e675312722c3719ea67baadae12e4fc3d4b7daf442e1e558ab23d4f41d533ed662cd073ecb916f33d3368a0f27153518289540c85947a9b5d7ac7,
  0x1e9720e93a3f5304dc3d2f6713685a4ea2b3c4a9a6a2907a98fe9f0974faada213e83b4434e0e3fd4d8a34c416fe4a90559a624b94f1e49734d3d26d3f032b69,
  0x9b50ea6819536295b2070f41cc0a834d18a52cf60a50c9f49e5a3344c49766a7aa9a7c96a66d740d5628d071ae87d9d0369b448790fa9a0a40d2742d6623d0f2,
  0x4f46993ec53341127fa79054c52e1564b922a0c3d3e3359925d1ecb2fe1f462cf49b52a62d71551fa1e32cf78396d534c96b85ab5cc541d3eb30
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 17 (p512 [
  0xe9aa818d3689273450359c1c8390543d0768a62c51599789758e4e1662ec154db38ada175f27c6716ab34c606585034c58e4cd471fc5cb3d3124eb3a9b5d7b09,
  0x2d4a8b34e9fc58a0a2cdf68387da94c90a12c5a30541ccacd1537db558e1a663d4c82845a069712eb37b83fa5f052632d6790f33c699ee4ba947b9bd3ed112fa,
  0x254fe204b1d653197adecb27c529594893258a9a204a12c54d5a95b698b364c1c26cd1288ce1029f59a6262b5e062e4266732cd4ad13ec528b36b95f27df7271,
  0x9f7412167d9a2b954b1c4b4ca286b38bb0f28cf74896735d0f4a9995b44ad9ca984dd4ca3adb5dac90b94c3d076690759c6b8d7adc149dca58a294811bc3facc,
  0x4fb12b07ac94b5067629446e9ad7325071af3910368aa74114ba8bee4e1a27dab7514a468c0c5991f1b54cfe106d1324adc1c54df7392761b5a27dca412ecd68,
  0xb99eb3878cb8f55f54c47eba44a7b634bc12e8f2ada24bc9d2adae915285989b56d81b3b45752a3532a76ba095b216d79caf4a8a820cf1234d4b6a26692aa0b4,
  0x9e6688f6720623abb5f02b48d3453f432f107ac9af53528254b139a946bb1483ab6cd29e62cf65249d6718a24ea9acd9b59a0b446899e156d16b95b35ccf8d87,
  0xae87d6493b24296a15359664a242838556d4dac8b92a2be9931f6ba5c6b98a56e529c814b5d622728fa9ed743d22a5166838b341d8a0bf0b2acd729666a7b031,
  0x13917f8f95d255
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_1 : ClosedState 218 (0xc00000002001002000000000000000000000000, 0x2000000000000000004400115ffe000280000000000000000000000) :=
  (br 140
   (chk 9 5 3 3 5 19 (p512 [
  0xdd2e5a0a1945bea2e44dd51a5ecc43448bcc6eac4d6c5eaeab384891276a7abaa5172848548a933996f728d1f52a375b29e8face0ac517a52d0f65830cc58ad5,
  0x879ff8d2f5ef43a59436148bc0e8a2150329a5399c59aa461473aba06a59529f8d86c58743c7fa2f4b2776946eeaa2d3411740a7606c0cf54a29ef72cd13276a,
  0x90d0c8793e88c5ca694b88cb5a235ca1a5cb9222a925a296f743d1b4b70ac9b0443f0a67acc88cc626bd1fea787bcc498a9b5717d2f662a6da61e274bd21f170,
  0x848a5a168fe160a604a6d24f757d05978b352ca5d34cf5a67a4c64221565059cf50a12e7327d31594cea5e147b90f10b60a9af72bb2f84a0a15b84a0d49a584d,
  0x9ae30c0d1b9ea949093eb51ae1698532d9289a74ce3fd2113a23f4dae94d2d4a732cb3a5bde8646c539068d089295fe505118189d90b2d1354c14107164b465,
  0x294a91ccd7067b2e9659c246ba124e99632d75678ff08b60966d7818971067b946c156c238c2344d74a50b6154920d1a5746
   ]) (by decide +kernel))
   (br 144
    (chk 8 4 2 2 4 13 (p512 [
  0xa9f6b68995d623612c2be9f63fd2788d557ad1189264ce678c733e2630aadb2c52966d1888b78cf3f33d5b0768b95b7dc257a6acf45c9967b899286bd7d9af31,
  0xcfb6aaea50d74ca54be87bd16f2c2c7e5a4151147c7f98f5b10944517ad91189a3f3f669754fc994447d893c7e0a336229509767aca3dd41596276d15b33d3f4,
  0x1122a5366bc144d89b225f626caed853a143bca82fb2c3130aed8444c7df7054257a6aae467ab656df64a6da33c35c
    ]) (by decide +kernel))
    (br 148
     (chk 8 5 3 3 4 17 (p512 [
  0xfa569f5990f29e96bed2ba68879476752d1311a4ea270998b144da56197312e626d51134252b4aa0a43c7bab7050ff8890998a0b132b72b6887fa2f1f44d8acd,
  0x348792752e267da123ed1faaa74aec0d722ba68a975b61657051ae21e69a7cd7415f622644edb1111f81a5a20ad751d6c52e224463e84cfd4a0cf0f40c9387f8,
  0x89a867a264519322647a16a9444d8242936538fb418a31fe974ca346788358499528c4a651b3d688a94f4d105c492a596a7a7bb3e921a4b694319ca931d06a4a,
  0x4248989d659131c4fb226445f6304cf658ec49d038fa1e
     ]) (by decide +kernel))
     (br 150
      (chk 8 4 2 2 4 14 (p512 [
  0x122282ab6c715b88982a6c5c7d884a848b82b3da32b19a7f81dd8265134b0b145370abc96f0758267dfda21a254d64878fb5499acf21e6698a5494568ace931f,
  0x99fb3412ea7996a2216c128e1258553889115667ebd14f88a0a4467ec568c4c32d9e858cb35c9db14142d7a4b0612a88d73fc6ba2eada94b388889c2482a271,
  0x8e82d2415266c6da26295588d440b331d42cf3169219b69304b9b14a1848479fe893349fdccbc94ea8d3e2222cb34fc6bc2c52d44b791b4f21e55b2c48911b49,
  0x67b0a93ab638b4455d8e45ca33357a35e0a1a34b414cd62c4493a96346
      ]) (by decide +kernel))
      (br 152
       (chk 7 4 2 1 4 12 (p512 [
  0x69934d0d1535ee51aa5178fa961fe9d11ac98990f50c939f6a7a8d4b1f684a8f135e843d1b7d89f3de3e214b32a682d10d17ba2e89b1429b0f45e3e89b2d9b11,
  0xc9967bc4c2cdee45d85156d16bb1452ca3a8a4e46c955750352d276b94b42d5189af449e824c8e6658bd32cc5346268bb34bf9fe1b489be92746e9a294d10734,
  0x10a8926ca89ff271665
       ]) (by decide +kernel))
       (br 149
        (chk 8 4 2 2 4 14 (p512 [
  0x6ab99e2b317ad8d12bec733e4ea28adb1ccf8db344458a2cca54445c98b5b534a0c2e0a444afb048dd6d4d2228daf488a12c59e95b4444b9833d22284b154703,
  0x97b5ca75ec24fb8b888ae4d72b6609af055958e29a46b44b31fc2951a535a27da7c9e9727dad4b7aa47d91a69a0a54af59f1b0b97d98a3153e5a996d51172ce9,
  0xb384a9a29f4d2f6224f4b353460a0a88af58e624d1445fe0ba3aa970534d9f272b64145f56cfe166adc254d97897b04a32ccad966a4a830516d2f6df114f8688,
  0x2d4fb4145a4c18ba8c444c56b99ed3146a5d5c398abcf54944d7ac705eb04
        ]) (by decide +kernel))
        (br 136
         (chk 8 5 3 3 6 15 (p512 [
  0xf13eb356d3f8d8599a220cab2349152bdcff1ff133ed8a31cfb33c688b5ba956536df1f9eb347f94e27ed13159a53d514f57a27ea34f54b3363632d4b89a3f17,
  0x447bcfc3dd52b31631964a9b70e61555584955a6d655d46a56283b2a48fac25b5a2a8c14c92d4274bd35e7e5991e53b1627271664fc31785586c70f49e3e7d91,
  0x9dac76f0ce12a51e150aa5bec30a7ea5c4d8a4fd132269d276a2d345ea0a254a335e3e89ae4a689d62b45531b0995e8689af055c96a4ec22d9c77122c6ad36b3,
  0xa9ac5b4c3c679ae819133ed2a4f4651fc9b1824ca34c090a53a8a956886744d4b40d724f468a15030add8d3b6b8f72d4b989dbc9f99d7a29c852822d2b5a9551,
  0x27ebd0eccb145448ee0854f95265a24b3a0ad6c522634e8ad10b33170a678c53ecb9a885e
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 17 (p512 [
  0xfd45689935c88f99e5447751c9d2f2b31b31e26c10fb19f1f35d6f5c927334a90fbb09b4b362885a3f273dd1b17a9568cfc5499a554a2d8573236d18fd6e8305,
  0x578fd3692604ba993b7c6c2e8bd4cd442853a668a15848b254d11a2659f61dac2b79bc93bfd1a236a2d8454b4285226a35eb3c0be4ae055532d939e85d2bb273,
  0xa24b37d93f3fe26c5a88cd3ec1638dd65513259a21e975ec7c2c6a8c7e1e7b89eadb5952ccd0ff6f19a5eaa636cf053a7cb31995beb2b3dd433d7543eb2819ff,
  0x6273d13a2f5a266963659f6898cb3ecd13382f6c689c7ede11f66b451354d5456d3fc39730c2b453d52cec6bd8ede0cad1ac89da372733566022cd555522368f,
  0xabf8ca1cccd44ede3054d33d846155d508a6dbd592c6c291b62eb29ddfda240c0914ad15759629a9fc9c3254268a971b7d8a52d47daf4c712e3fd4f32efea5b4,
  0x2bdd7b1318e3fd5f9e93d9f96627eabb4431da33d8da5e25c9fb5c28d73acb3c3464ecb17250ad62623ebd14a4d56c0459a468995d57a49c3b19d7d234cb8529,
  0x2e6394e314d53fc3d67270b9a4859bdd2f45cc19a2d762868a5d4131ccf18f1b1966399f2f45d9a3043f9ae4598e305492e4d193863b3e5e31cb58ba24c51566,
  0x10f13e4fdaec516d2550a518d1526965048d30aac99e8552e7abd142cd31c2554b5e99a5a885b1cd79f8b913242e9a9faf45e98ecd4b8c7604315a33d2e54a1
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_2 : ClosedState 218 (0x800000002001002000000000000000000000000, 0x2000000000000000404400115ffe000280000000000000000000000) :=
  (br 140
   (br 98
    (chk 8 5 3 3 6 16 (p512 [
  0x2ccc2770343c89a748b28d4ad110fa990f5dd66112f72ceb654539a6846c0e0ebd88949325058490f0a7534b3bbd2c43d7db2b2c1fcb581d6d33133a0c262f3d,
  0x4ef724f07828bd43d174aca5a4f0996acca5a26504614b6127bd1424606174c28fb3952a0e1512ea7264ac665bdd075989da94b341c3091e22d0523cfb4f0faa,
  0x4e911488f72f672a75294126693b460f05030d86e26aa4e294c9a7687b44ad94fa5a27171133fc9552ccb52b632b88cb40cd3b13a5744eabb4da794b2969f32e,
  0x5c8a8a9b034aeb642450a7cae97a8db5c58511a8a735b0d1675778186bc0d2b2baffa7a763fccbb452b93d344a89f33895478bd
    ]) (by decide +kernel))
    (br 158
     (chk 8 4 2 2 4 17 (p512 [
  0xb459620693af49518f81906a9a0f1129627228a825da491168dac8d98ec918ea29a2a5842d26362161257d4b52495818cba0cc741e4ea559c1459aa663a06d5,
  0x8fd4cadd7e6649c1dd0a349448d99c7d41a95a246d2716b93a36cf2d652ea6c18993b0f7c5af60e574aba4ea8a974d56c6792e49cc0e14ab8f99b2546099e8d5,
  0x60aee55922a55e852716af98e1dd34cf5dc52982bd4f90946ca5d351117a33c71534fa2f4ce9717255a221cc672ad7a4ab04338fa4ec60dad4d56ebe2154da48,
  0x599ae0d7c2d4d7b1114a4b982574a4abea525d8e17511112b5b04
     ]) (by decide +kernel))
     (br 150
      (chk 6 3 1 1 4 11 (p512 [
  0xab50a6af49f49d6ad72925247713acb35c5ea7d2eaea4eb307ba5545a6b447ba568b94627d074a94da287bb5c2cd9e7f93e35cb38b8b0c4d7aa51ae59d156b11,
  0x24295a5d270a1dc52e93a9
      ]) (by decide +kernel))
      (br 130
       (br 94
        (chk 8 3 2 1 4 13 (p512 [
  0x6e3f6b378cf1051f20cd0907518891152c91222d124f1352acca091b4188520ebe5754199aa35b0486fa68d15ee638f793a760b92ce8af74589b42c85b466707,
  0x4ed747c57511a0e147fa8a88d0da2c10a220e2260a92488c12be9dd1551525a23450b2e62644d1b2acd13dcb90e681c7c42ccd4ea512b49d536b9a246d0330a4,
  0x31c4884b936f77f89114e7d37b5c90a92d12571113629cce29c89c2921a196b445061
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0xa1f483a549119681a0e9d28b6d8892b3dc3b9a2a5c0c95152a68d17b8d78188b1fc8f2558e7d20657483486969d03dcbad13f8ce31e0e8f8a69f49dafc9d4ab3,
  0x7d9632cff35c8d8cf41aeac78996b56c7faf2cb276aea42c783a74508a941d434a92144c49cf750a4249d92b51274848b83a54fa4848da422d72746d03be9bd3,
  0x4d30642294c109b212ca858772b4f9854a4486eea6a943e9069763981156d52a74312e5289590a56a90cf305fe305924ae2240d2152a2c5f512459215290388a,
  0xcc291a3eadb712c6a240c7da28558acf72a35f93a95a2056a491e3ba95112fa83097a9e4aebe2b5254a41b5d8e49c32e4e53d27aeb454983d3426a9a52867a94,
  0x4a4906609bc30497afa0640e9241bfc5c92f110a2d0dee8d87d50d2e287414458295276bf93b35e365ac62deeff4ee9653eba286f733e1220c5d1f44294b3fbf,
  0x2d5f7fb0499ab66595b42d2f24e47dacff6898f07aea34528a525cfa608792948f458a4a94952a46094a88a359611a53c0d270e65b606cb56d0b95851956c152,
  0x854a5447f8cb9386b54c85498388fae651bfc97b1cd71a29082eb45212a6d61c4951ee51a2ca97fb3c6396b99d6c50d2a97a42344b92434302b68bdc41b5ed65,
  0x4246d5232dee539ae56c90d1468d24ba2548b52c7b9aaa91a2c156dfe3444ab062214f81a435f4ec68a5683015d4d0699d449098967a674914fa8ca45c99690d,
  0x1dc9568a263452126e0e970c733daea715b41d725894e1073791641b4468a42d708b26dfe938cf6bd446890b33dae4ae4ea144c89a0ea7528cf44d075ad7465a,
  0x11341cc9354b535c9085d21489a0da240d1b33dae5ad51888a5b5ec2a51ae6888535cb952a8433dae8919e
        ]) (by decide +kernel))
       )
       (chk 4 3 1 1 2 5 0xcf11a28e26b922690b2c52d974d (by decide +kernel))
      )
     )
    )
   )
   (br 152
    (chk 8 5 2 2 4 14 (p512 [
  0x3a26a58d743d135490759cfc69a0e89c5c89893b44265a259a54658f756d3349d0b54a9487b167e27d0f8bb343ed5ba389f3fea64cd5b5168641e1693af65b11,
  0x1d6624ea59b47da0f4920ec5be859c1c8bb14d733592588d519a93b1cd145cd7a68c544c4868ea9abe85a2693dc443d271628d4ad357b2d22e8998e649f634c9,
  0x4ba9642eba5a57a25d4b2d6899967dae483b16fa28f1346e8220e8dd255332d17a6b5465a2e629134
    ]) (by decide +kernel))
    (br 144
     (br 150
      (chk 8 4 2 2 5 13 (p512 [
  0xb1432360a889cc1a869a9622b281d182951f60a97046936951f60b5d22ea1a0aa8d2d7a1671126d091074bd1f82d7c83a3f5120e1f67f27d0f8890794d0d9ad1,
  0x525619f2b4b83ea0ea5a8945296fb41e864fc9f33ca2967072772b277435455223420ea52c51a679cca188f8f98e26e569723e95d742548d4caa6be1244dabea,
  0x6c2f5f6d314343296514a552cd35a8cd32cd74ac446596695a0e12e9b234c73a8cb6492f1f6ab5489721e64a52a9d0c95996839675f1f68f9fea2abea1aa52b0,
  0xa48b5509124f4a1184cdafa
      ]) (by decide +kernel))
      (br 102
       (chk 7 5 3 3 4 13 (p512 [
  0xe41c8daa49b49c2a6be4da4f3f95b4420e9bbe91a3eccb4a8e232d126890f33cd188cf42868d5049b49da256cb7abec715fad996458870713693cacadc7e0b45,
  0xa932c65a0eb315b2be43c1d97552b61fd5f63943151ad916ff8f96f4ccb7a2ca8d6cadcbe0e0b2b1cff50eb641edefb47e7
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 18 (p512 [
  0x86afa56b297d245e8ff49d514693f49e862cd524aca92fa5b53654af4b0a2252a344bc9f56dee9fd0d722d65496665acab9d7d792f343546921f53b4583c153d,
  0xacd0edab911e2a4fa3ed2b12e45bfca312b304fb939335d468712a43dcde2a6ba7d0a97f87dc9ebaa1a352a43d4322c93a357ad1152af8a626c7bd0c54aba4a6,
  0xb31975d234ff094d744a6faaea764e49d5fac8f75d5654e493d757a0e2a92248d2ea3deba87af43064eac90f22c775ed0438854a1f595e8fb46cfcb584d9f6bd,
  0x6cfb2909574bd99c9cafa7e938ab999f649cb6a4e9fab7612adae49caca4e6ad84fb1dd9e9b11b49d5f1d53b5c88ddb54246d3f2ac5d18e7d2eb5d68aa6560de,
  0x15ca74548ce2a4469533f4b89735c39ae64e0eea75198ebd7d8cf594528975753f7f96b9db445c8e6688a52cd854fd8e3459e2f55d0a152eda5ecfca59a2b314,
  0xd15bb7abe56dfe3fd9e2b6ff33e7e18e67a86d124ea1ae6c214a13e7f7f99ed11ff49c28a9bfccf4d8a529c6084b1dd4ac714e9398f4b136a3aea3411a4da876,
  0x1b430ef2718259ab73b12aaa943ada7eab0a8a6d43689729389b49d56d75e96114a50c9c25da231d2713f3f46d4a5a93f2cd3624e63a94b30b393a8679546ba7,
  0x49da2a4b5c6b8a12e46897297ad84da54a7599f6ba136b914d492925cd74546b60daa52e58232d9ed1468ff24e608e2d72c24dae53a2b2468fa9b2deacd443c9,
  0x5c4955551aa0996b92a6aa972585856594907f238f73052ad1103
       ]) (by decide +kernel))
      )
     )
     (br 148
      (br 98
       (chk 8 4 2 1 4 17 (p512 [
  0x1b2d6b3ecd747d0511f23f0552a12d12132b9ecfc8bb0aa99039ea3e95d3481911415160fe16e3e83c3c83c0d3e44d0720f0320a68a123460641509939fd4eb3,
  0x460634d5121e81cf466a27093562e445094cd070cb27e133d35656a523e8390e49c88a1f0747da235e06446562c3114248ba0a84882a7ca968c1c6bc7e5a45c8,
  0x2848729c69a13174f4ab91199a732b12f27e130320e44e22a484794f2722d3321653c1d5b20e89a3ea38288f34ca349d5b5a67a265094
       ]) (by decide +kernel))
       (chk 9 7 4 4 5 18 (p512 [
  0x5f4389aaa3de3f2d2133d10718740d1684a7f6d82cada214268c9c49e7aaac4d2b14943e0e8f883b4e9793ea50a983a3e6f68c1425a296c3055353d68c4566cd,
  0xf78fcfe5a167133ec9d8ff1f6a51fe998fa1e43e27279eb449390722693a170947d428891f18b555969da170721643e3eb6cfc8fd6c2db3f82a2ea4a1212ea12,
  0x953e92764d5b544294a36b216be8bbad6beaa3610d785a4e8fb0497a654a5fc9914a34a56b35d2eaac8b8922a8a87612654b4918e89c4431e16888fb2cd43838,
  0x20e89a570b11f7faaf2708fbfe4e85a64898a344d0fb09135d50a19d3f3dd324ce236d0b12a5fe528ff44451a5ccf296da8d0ff142491c6c22c50a14a7fcfd32,
  0xd090abaaac12164e094a94be16146c121449ce67bc2ed6a5182549ee58a1241e4eff0a8b054a49d33888fb8488f8790f5d50989849d4b0b43e7f6d4691f44d99,
  0x326aaa5664f859c1d0f44d8e954f6920b59fc9cd35561288cb42aca142cb11d8f75491f3fcaa9ae7dae2a9d3c1328f2ae1647cfb254b13f9527352860a7e7bc9,
  0x442ce3e89cf4a8d0e923ec4aaaa5c841d133ed2b490ea52ae6da7d1965c887c1d133eeda8d17295a0652a7553051ae8790f63839becb31845a9aaa91591bd0b1,
  0xada16489725570ed1951a0b5e062e51320699884a676d5cc2e560cb81a1f1f44c3dd3fb68d743d333deba21e999ef6d5c87bd85414ac2c7b899a958e4695d81d,
  0x14b45c42e0e7d90f23f279e87dae46b93b43c6ba853f9e90b3ec3ecde834cd73275458e4bc64d4d5b50454ec2
       ]) (by decide +kernel))
      )
      (br 139
       (chk 8 4 2 2 4 17 (p512 [
  0x3a0e89a3e14eb7a0e6129689a7f3920e89aa65a47d9a8723e6ba5622c3f9169564889a3e4f96683cf56a8f1393365b0f6288fccd1b23669a7f3952d0343d7311,
  0x1b3f96683a9e8fa9c6996a839f632e3e9f15b4fcfe53d4e4ad3e089b794ea8bed13a58a72249544d520b6dbd4a599fc536de9f2b2c1cfe732d1a283b344f9665,
  0x5927d4a314c95059b3d0cb564d34f52a41c83a26913358a0c9acb14cd5082f58a66d65a32d1974d1a635cb35e8b16892a13f2d535434f59a1565ea249ca06a51,
  0x2d497c4c6996f20e59a2646a16821a70744d4b64883a27
       ]) (by decide +kernel))
       (br 149
        (chk 9 7 4 4 4 21 (p512 [
  0x34a6a848b67aa60a4fc255123ed4b1124eb693f56c7f448913451152c158a20a888833ed5293a26c7668c52bea6d24544956b8a9334d349da25448f62c465b1b,
  0x88a7d5f2174763b3422e22849119f90914e47c451383b15a32d17240ccf1a24fc50ce511368a323c7f4c93d1fd8e28c7f67c9c7d927ac8c79ca275f2667da265,
  0x4fd0b6b9fe272a353c4d8a2736d1a6a50d3b6a169dd552722252a8b095445498e9393f56c46916cf22688b1c57d8ea584885952a352e930515289a4e27e478fc,
  0xcd027ec782a84b332c82b5e1210b6b9974912742dae65a9709898b69a6bd4142f9f695889610ff35ec3095447d96a5391e53d5b1f6a54fdae4f5fe2d48f66c44,
  0x197aa3a886bc0e773d88844b5ca752c35e0a88a972789b149e93b17b4113e639a27fa8b0533e4e49c93d048391e7da72a0b1427d8a27e7f9f6c58398f3d33e22,
  0x3545445a32799c145eace65e76254b3a09ae1cc9f35c28d675067e59c260a2d4d13ec22a0e8b24f3b0a39f9574cc519a73f6b84527e52b5d160a523992d73ec8,
  0xd715ccf2653b5195d274b51779ec240c4d15097b13ac9ff41083cfd726089941e273993903226535a29dc9e2210352eaab68a14453b27548d12cea9142605415,
  0x2e4638689af3f51a96344bb94aaf9cd4b5acbba7e4fcb327e5994a4eb1cff33eb2a12ef3b11e1fe12344
        ]) (by decide +kernel))
        (br 150
         (chk 9 5 2 2 5 18 (p512 [
  0x593e3eccd858cb42d0593c1c93953848a926e9218349d8e7bc447bd4d9a54ca1c450b5e8f762882c26bf13143888b1c460e89c3da2183688b3628c56bd663f3f,
  0x88c934ca35d559146a599afb1eea9a9a45a1f55113a4c14b089cc1d2723c7f35c829f71388899584839f6a5c4612bd2163dd0f8390f7dacd8a5bc42d8e6bc444,
  0x8a6b8d30b3a394ea898b0f35d7a50d052a33d638a360cf731c7bb4627112be60d5f43e923ec89b5ccb15357e267fcf444e0a44c82a2683b34a6a0ab559a86128,
  0x54b4f4ff7dd255393862a0b5933428c59a9645dbc29e1eab82b44d50d1334d585aa6a1b1cc916f4b9ee4bd533456652ca3539531a26f565ae1a37162af627091,
  0x47dd4da2544aeaaeac92fa8a9eb6885932d141d531320f0fa4b1c31d6d50d9a629aa1a2953153d5e8acb44a1286b6d24c5838d729b0709ea173b535f6c70acd3,
  0xb157a1c44fa0ed11eec516354e1ea5a5c3dd0733e1ea58d13de363dd0f53aa5674918a54d1b2a2afd3d631ae83af693392eeaf913236a225f1335c85b3487a3,
  0x97d564ac94b133eea6d121e6b91329c36ac41af0b54d432872f52dd59e25f0f8386b89535ebe99c7e9a2e258aeacf21f0756425e268f9eed720e6b94aa7132b,
  0x56eba89b14fb20ec991f20f7f52d4a21e93a3ea5b0927a6852c9d336
         ]) (by decide +kernel))
         (br 141
          (chk 8 4 2 2 5 14 (p512 [
  0x96afc4d1f22d670511acd678bd545035954d16752eb2a087f20e3e2f5f6284d12de4f706a5c4ca0c7ea228288aa31f4d855cf54152c3f91e33af50362c15af3f,
  0xaa9393d66c4e13492a22f351688d152683031f627a4f4afd0509ada22fb639132a2226d13ed3613e4dbecb947cee226b92dea5a4ed14784a9a27f13d5beb2446,
  0x518298b450574f89f97893a9b594bc69c463f3d30262aa2545662a2c744e7242c59974539ae7b8e78123e57d0b67d668218a9398e69aa33d354a5d1459885829,
  0x5b47d91f23d0957d
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 18 (p512 [
  0x9c14a2849e9aa2c153f43da227e43f12d15b5519eb36231f149576a222ccb9ca82362aeaa6accf44b9aa66b1cb49aea3848d140d4533d771ef492b681d063f2f,
  0x66939414f493b167e28b5518d36a674d14d9fd0d3d27e295465bd16c56893f504ad9f65f5a23157b555b55243d2718a93a7a87cfcb1a9a87a7a28abd4f732d15,
  0x24f6b0ff5160b444cda22f6d67dcfc7ba065dccf535a35741a37f536b39927ec93eea25452740d6ba084ee4e64d454962ace7a4fcd1504698ab68cccc0c3c87a,
  0x66f6282eaccbd40daf599f8a8a82cb0a5a8b1432eb25cb0440d276b9f662af4af83ea656143ea21367dd44a8a2d9e0a581973b3d4549a6899a94a32e5497b89b,
  0xf4d2b2378ab2c5fe1b61ecd6895d43d332ba87a66d12a6668cfae8b340d5b5c8b362d657a112ff1a2999fecf206b3a486899e6bc9c24ecd2f4bfd45a27d8ab14,
  0xfc15499e828cb3478d153c154562c4c7f9ae3fd5b1fed75c867c9d3318560943adbfc67a1e99927304a950dfe306b295314224b31826f93855e14b91f4a9315f,
  0x5517ab5668a51fe9daf43facd4162cf612a2bec4e54157553286aeaa75527e3053f27eae947651f751a0a12d11a2a989d576b231c9fd5672a182865ad6a595f9,
  0xa608fb5a730b9fc145cc24276b327ec584cf49f883cfc4fcc1639ae6f06899ac79f98359a082e58e7fc15492c613ec7ae8d114a4a8fe68b1edec194e294b3abb,
  0x598bdac90b639fe9c93b31c879eea898f414e6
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
private theorem m0_sub_3 : ClosedState 218 (0x2001006000000008000000000000000, 0x2000000000000000800000115ffe000280000010000000000000000) :=
  (br 56
   (chk 9 5 2 2 5 17 (p512 [
  0x54e9322f49517a949b493ace1e28ebd29c7b4ada640cbd6b8f734d534ac95b2464cd51714e4b592d721e6ba5a64c9456d7a4cc4e2243d172552535c36b4e1331,
  0x9d2eacc47eb2888ab22da641a241aeb52ae7e59c253e1567d88f3dcd79f9669d0c92e9aa3c9a69515e6ba2cf61524a8e641194d112a8b0432e99289439b47f92,
  0x699ae8f88895092a54df052acfb192274de558957dacd4e7b1054e96a548b317c8f2b868c44d542442a3ca23ed1f4d47fa6b511fefd0aa5e8fa289292ae4b110,
  0xc4dee0ba4eaa2b56b8d335d1e02f578d6a9146957f8ab16655c7ca2c944955248abc7b96668a1c2285f32d5e8b35c3dc6b559a66baf4518c91bdee7fa544a95e,
  0xc6f11f4ad563788b2ada635df7111ae928ff35df70923e7f9961971f3ee2284c3d3e890a9599962ce122a4bd425173f6a2192b332d094888184eaad669cc7c5a,
  0xb8694592b05166d51164aa661244c20946af27e65a26f705d519224e9a4d71a25a92a5ea6444dee47cfb879ae6f0ca39956878888fcfcd123ed30ba34a6a35a0,
  0xa8d12ad1e22efb2b27b91b2ae0b1f23e7dc953f110ce878ab2f4771525e8ef3993854932669462f4b5336931f7b891122a93450e2ccff4781ead5ae06f598693,
  0x9e8a6a723ef72365594e32a1e6b051aa15efb64c24579164a8534f8af13e4e8caa73460a12a4e93f0f849bc7b841348af378949a49d48857994ab275164a51b4,
  0xfb10e7b9565391e42b244aa72152af3dc5497b59a89a211f2711e4aa9c55bdd9221eaf23c47956
   ]) (by decide +kernel))
   (br 139
    (chk 9 4 2 2 4 18 (p512 [
  0xcd31539ae7dc9c19d56958fd7dabc445562ac372a55e6ba2d061a35b5dc459a2ab262272a54c65a9389faf48b559f7114751a0369a56623c9d4a92554c456b13,
  0xa34abec88a2b1f578888c222d11bba9492c548c9ae88cc5a72b129ada7e444d57e884a22167414c51135bdcaf1fe8f14fa58b37ba62a75594b3fca5aac598a5a,
  0x4e8d842aa49527b250b519a3c426368b6b92f5351127b2728d3114a8a8a38891b55c954e0d6ab0958cc9d1b11b276227fad497bed3e297093f52725e669524f8,
  0x6227f9062551248c544a906255fe6d06988acc3585192525889a2a54f8910ff3bc549e87752a329f1ec32aa4446364f488abe8a87915245192964eb353bec466,
  0xd16d71115a8a926461262819fb152b6a1a722b6fd8cc45571f111528c91955214a4e9e4cd09d66aa4a32223a91a955787b1524a94c54b5cd143d0e20cab2a449,
  0x690aab10e34495469ed4e0c2a51ec2bd4e49cab2bc559ee8645c2443d4e1ec8b4a95e51c451f19052a44d17ea22192ad8ff96c6e62296322946126288dec98c6,
  0xb30a7559a7112b6494954e8848f74b57892ab7112953e184d510eb31ab4f030d2d4a419662ce0651d6c34d4f56c93a06673553a4455b4
    ]) (by decide +kernel))
    (br 149
     (chk 8 3 2 2 4 14 (p512 [
  0x79563b93ea32768a95144697190958892220a8493f4b28e33250a75997a1664ac6d458c8955a9562ac8354c4e4e276234a219d22a8c9c8da8a1ce3e7fa9df6af,
  0x4c69a3ca7ca4275361cca393c7e761a288a94489931592a9c97a76b32265395252d133a99a254cb28a518ab23719a3992599dc88a76a78f83ac147960ccd12a4,
  0x52e330919b1123220d7a688cd4ac9c898a53ab5d1e2955132c6694d4c49d369053ed4b274fbfc7e91313e5ebf468c254a2f4a93447ea2281952073d88ca95314,
  0x529525a9154a49d9d87dd2d05424ea9512a548e64e91e4fb2c2894611e914454a32494c462a2234d274db2513a51a32444a95ac4c2960aa88a554513518ab324,
  0x592345ea3c2491f2920a7307b5186d1ecea3446b1ec4ec16775b11b
     ]) (by decide +kernel))
     (br 137
      (chk 9 4 3 2 4 14 (p512 [
  0xa8ab7bc7d663fc53a3257a0d3f0b2539058f9feab2629f9ae8d5e8cd1ef1f5bc8f35c2a5566b91f3f23e4fd1f558b35acd45e9565a85ecfcb32d5128cabe4f11,
  0x18224a5329aa43aa457acdf6294bd46a444a4a75295629dfe295ee29cf71ee8d8af29d3b351ae7b8f74ecfc5595e539ae875491b3453f0595167ebe94eab14e9,
  0x9ac650614f0f46437c24176ead146cc4579ae7f93a2f4b3166a517a5986552c14f22cc329164dc548914b529130914a4e88f598d744c14288d22f50a2cd1f194,
  0x5ea128aa5227452bdc852249f9fe57aa484b444791f539febd16647a2d562f493d245e96661212d117b2ce929aa12a7166548bd2a48b309a2ab0fd68a2a30915,
  0x8ff29ea2a91a21a2b31854e47cc2abcd7939051a2c79b4688c22bcdeb3295fa0c2ab09b2cdee53c3d2f13f7b98557c9cd7848b314e93abcd70d72d9462abd166,
  0x4e935539ef4114a7e84e966a73de36414d794859a955629cfd7fb448e8994750525eff9f87f8d52662a82cfc66a9229e0a8ccd4c247453c14ab68
      ]) (by decide +kernel))
      (br 125
       (chk 7 3 2 2 3 11 (p512 [
  0x9d22a593a7c19cd55292d54a9c4390f1ec9d1292752230c9d5ea38612442441b9d9594150f8f884a44ab4164f355393547c27535488c2af24e55a3e5aa7e5eb3,
  0x7f1b3fc2d4652254649d530ee274919392b3f5789d2bd0ea9051aa5358d87fd049122a8292335152d10ce1
       ]) (by decide +kernel))
       (br 146
        (chk 8 3 2 1 4 16 (p512 [
  0x134c829a643d279fc7c4c9a66ba068f24e49e06879cc93a1e3467e81aad7a50d091032aec2f70ab7b91fa3a9c8191ed710528ccda78829931f344ab54c9e6b11,
  0x5e3b312766ba1e28b274ecd74a89daa4da40d273248f152ab0f74a8c91ee3ba8eab5152954c7c54b5e7e27ed32ac7b94e81c3c539ef1f232828a755c9da240cd,
  0x6ad6cd784a4435d0f5e92714e29cf30f1524ab25231523643cbda0865c3e5240d0f16681b2e2a43c2256159a06cb8484391ba5bf4a33dd09212c96b88dbdc81b,
  0xa5939ee9f23c8492759a9e1ed111e10664a3c9d52847abcf73d8734a48f1aa6693a3991b4ec9f938b3538a743c7c46d357bc642754ad7829031963dda34328a,
  0xa92f49f9666f14959d64548d79fbf44f94a5397714e1a54a294dad71063994af7828fd558a50838dbdd2f8c91b
        ]) (by decide +kernel))
        (br 152
         (chk 8 3 2 2 4 15 (p512 [
  0x310e4f9cc40e324ecd333a86969933d1ee4397b591529514e8c99254a8e22236a734cc98486b2544faf43590f3525221e6b192b2c910ea908cc0d4a54a8e2ad7,
  0xfe87b248787b46d4e4f89f55acc2ae1e878a8d32ac9daf4c90d32adee43cc934d5f3f1566694664cd6231f0be17b1914a5ec745393e439471b698c926a2dc6cd,
  0x97b4387c54a997cd44c869aad0f1a655a9e061dd522334749ca743d7a14a42952ab598a52368caccbd4183ca06a716c549962b3034d4a9538a749d3f63123a51,
  0xa70eaff15b5ea1229c888f6ffa9b447b93b46cfa548c94a8a73deb651c9549cf765c0c50ca1a9c7b94ecb1966ac24354ab9e97b15878f78d94352d5d059
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 18 (p512 [
  0x83053267632c9b8788f4590f66c542f5060d28f2159252acc2cccb7b9ae2248f579ec2cca99a97a23c7b82883166c9192a54a847a94b366c445494e59a1d231f,
  0x7e2acb54ea365e88343cc3a1e43cd4bd24e439bd5e688d120aa1957355388dd0455c1493a762d50a65d4d354face224b5194ec47a2c23d162dc1441a249aa062,
  0x13b559f88d68857a0c8d5e88d324ee952aa4749d3366a2548335d7a235a28b10665893c544192a4ecfd7a455192248a9ee34cab44d0e6a6888322ca352a7c20e,
  0x8cb56ec33f1ee549560ab8da4e87d4c4f53b442ad4e2f8635053b2829ecfc54cd60a14f534fd46bd083938839fa6a28cab29da20da44bdcaf29d5277145336a6,
  0xed15285b1bd590a9539eed15983489582a3a43d05598d327cf79fb45fa4d54d144bd2cc658af32ca75591e2f4a30f3fe2a20c52882d369ea0a3a66d4c559ae57,
  0x2852bfe0ad19acbc2f92a4e9516a91e26a2767ea6d045592ad1449030a9152a768a834d0b56b91e57cfcf61ee6b87735cbe35e9240c7323c6f4a93b17c8c9a54,
  0xf5ae29d4310528d4ad7688a91aa4a4d53467b0f46e6b3b11e598450c248a0a87ace923dc8f23623d27425fea52cd0f6885d6588d1050d475215fe8ea12910ba4,
  0x2743cb314a8aa1e59a46060836ba1e59c45a32914a59a9e5a49132e12296918a8ff4248a8ce54b5d0f8dcd44f69265ccb2a6a199681cf61e152a717ca4a4e81a,
  0xc6d2724e49cd7a789587c0e22192a694b2714e23d5b82a2b1b488873dc9ea947b68ce4b8aa22553d3dc4a94f115e8f7254a34248791eb32227b68cb44f61e35d,
  0x21f1508f26e929144429a919ec0c538915160621e7bd3c87d0e92b310f8889d43d66d109e
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_4 : ClosedState 218 (0x2001022000000008000000000000000, 0x2000000000000000800000115ffe004280000000000000000000000) :=
  (br 149
   (chk 8 3 2 1 5 14 (p512 [
  0x78e7274fc82a7e57a2c15d5ea4b352a166971ae398d74599a953e833d2a4489557a8b2706735e4ea3d3c678974acfc8aa223794917d1567895579f4a3cbe4ab5,
  0x2ad792b24938e23fc2f91292c1447d4e57bf53a1fa44bfd0a06749cc14fc8368bfcaf22a8946aac1e50522ccd5988d818832ac96a5c4465a33aa48b40e321ae5,
  0x752052a6f23e2c53d939ae47c9dc9cd709f57952fd152588957ec5632254cf4152e40c58d451513b3b53a342332740c8b12ea6a7a9d8289d2c5fa04b9672782a,
  0x1f4d12544c8d14a91c8295181a5a24b271054e91f2d0a9acca94ec65ae2759e970d13fd7b1fe739382a51f82c9c3f49d3fe4e95216324ba0c3fc35e0a
   ]) (by decide +kernel))
   (br 62
    (chk 8 3 2 2 4 16 (p512 [
  0xf3266210f4ac1449e426796235c978a92752e23255ac0c2c61e9087ed1e2211ab12527f8da599630512e4489d598ff58c463e25c469f64b966fd1667fc1626d1,
  0x7e3253b2554a2c1670f669522a482c853a1157da63217fa7c538b325d0f3242c61f3d4a864a449d21e64ac46489735e5239aa44e8b17ea2aa79283cd844a5fb1,
  0x62b320a399fe1ddf615d058983dd133ed114ecfd21988fd4142767e2bca4589ce4aa91114e88f4a87ea56922248f8cd92c453109b5aa0b159086492ab333c892,
  0x9295e589dc2b9aa2c50f1bccd9e87eb549d29888a749112258d24254f2648c94b8654894c589de4a13b11414871bd1233c4b9ef0f13b2d19a589ab491ab21326,
  0x11113f274b18fa16531fe2c4a78895382a6c
    ]) (by decide +kernel))
    (br 146
     (chk 8 4 2 1 4 15 (p512 [
  0x59be0a24281a7453c9525c8f59916205521460625b214cad6222cc15721157034e9ab05538991036aa230f29e2a12a2cd5e81c7c598952052e254d553c3d9289,
  0x250f2432d84887ca4814b5fa2bdaa2864a6130f4749f1ee5592e8ebf5a33f1ee2d459c3cf76a85aa063a50c9f40d321525ac0c11eafa699e1569d7bc8455b445,
  0x418f28ac855e95222819528a8a91b422a39589532120654c447904167a6454d2d90859a334388a06814aad493a525dc6694f4f5664fd0c4eaa62222ad74bcf73,
  0xc15521e529354408de40cf72cd5297166cf8784733cd74f9973dca789d355ee1aaf72763e355292761f0512940962fd4554e2043699e889277da3282cd4828b1,
  0x32464a229d4d440b544d50258897a990509d5984eacd2e25d3e47c3d9a3f5051fa23e0a831526f42b444d5fa8299a6487d9930545562162fd19b11252ac
     ]) (by decide +kernel))
     (br 68
      (chk 8 3 2 2 5 16 (p512 [
  0xdacd0321e54a07195aa631115e7f94e2d4ab355663fcd51fecd4f89515e47c849f4588999b31233054446692a2ac7390a6a88a35524d49513546a7b194c60715,
  0x1e6f59916254d54fa0624f05354354814f53a9f21e95345f6283359884aabc976688ca7a81414669bc82b4466c8445a66270911323e8d3eda28ca0622c416267,
  0x1b19068d35fe6b8a727ca95786bc9d2efb2325b63e3449dbe832535939ae7bd14d59d8d727437c65163561e951499ea322ada2156d1465531320a1aa811a5052,
  0xb314d549828d2141b549266069a943608c168cf45a93a49e762489d40d163b9353053e13981c75455493b28aa91dd
      ]) (by decide +kernel))
      (br 152
       (chk 7 3 2 2 4 16 (p512 [
  0xa3a2c52a2c50b538c8851625550b1913f22d529581bf42648d08f7e9d4858782ccaf235aa94c3c2ce6b0912e57967114ab348f8b12a5f643d2966a3264a5b15,
  0x10b0b38ca2657a5443d1a3ed454d4418ee8d3a90f428fb0979690f7da2620d3ad51f623e764fc448fac4879e4399aa0e6d11dc328d4a97555458a23452aca
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 17 (p512 [
  0x9d6623459a748f4bc14829621669fd2553151aa4f5192d5022d4de414b168c249fa3258ab249c9722ccd688cd24553111092327fc556a25d152cd9a6ac852b13,
  0x155a9aa44505354e335598d590893aacfb0ea9704c9524ec3d2e7fb344b95653a34539525888d3fe0a19a97416128568868cb44fe1ed50d154a34b11276890f4,
  0x8299a7724239cf457a062bd031173d7fc7c90a525987eabd524265b1924e878af25e3e4d52d8c88289966d0e4281a3e2a9520a8a884a054712e6f1aa5a9c4475,
  0xb17ea0a2659b3d34427cd16092e598b3968b3242ada169d6a8b12cdfb1935e1212e53c3d0b10f32505a1853954a9335a31f0aa4166a2460719888b316654d3c,
  0x854d2454a4e4e45494e60c9d2d68c645265268949346723463229335345f70f12e7dcfca48a925cd587845aa6330323e11f0f1a3052526aa0afba4c2dfa1dd21,
  0xed12162c4ca2ccb12369e25d3652487c0c3561e9f9e95752d3d7d8a909d38952a08ff589824d52114ed5116a90cd1423642a4956322648f9045527cfb1f6b168,
  0x15fa1114b9357ec3c27dfa7fa0b277d888cd4b11947b84e922654b84bc14dacd12e25d3f47a34479f62c5353ed3a468b3234b1829d4879f61bc8d25cc182a163,
  0x34e8969274eb54b1097bfc4b1753b05908414814e96a324f71bdfab320a6aa4220b21304b5208d743a5d0a710b1a692e6093b24f0312e3b8c1418b147a344ba,
  0x7e9aa354b5818fd54a042d5668a92216b034d8b32d4c14ea2c818b301bdac8f2e89a9709a9b20a4da2d6a7e85a8748127ca9354599aa1aa87accf25a9051e52f,
  0x82a3a19d474d6069d13a7e8c92c4ce28a14d51222749109287a9c8aa6e064166a4d65ea906ac2d1a9796640dfa7712e
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_5 : ClosedState 218 (0x2001002000000008000000000000000, 0x2000000000000000800000115ffe024280000000000000000000000) :=
  (br 83
   (br 135
    (chk 8 4 2 2 5 14 (p512 [
  0xf41cd3994c9dfa449aa958b88110a50632939fa2562b351127ea23174f88109b7e8fd88cd4588fd526e63563245513175487d2048b86b7f93694a5439a7e42fb,
  0xab4bb03056093b2744eb0494cc63b1f0afa3c6f226ab9383ea94c97e89521c4abf5110968f2892554a7ec566a1c5114542ae32888893562ab30c1204ca1478dc,
  0x949aa623fc5ea3a58acdfa4a51b14b46d66ab82c4c1ee762ad058d90514a4291e605fa8c8ae9b622b30e23d98f9d93697b4855a3654bf4514b4a5988b792efd0,
  0x222bd1fa5ead64dbfc5e9faab11d5e8c146dfb4f20a3f5111fb69598fd2966231eab00755917a9da531a1c
    ]) (by decide +kernel))
    (br 125
     (chk 9 4 2 2 5 18 (p512 [
  0x94944ec84d507b25495a771f93acc18d3a6a92755a7c4e8a26a91946aa60a3fd054f44a9aa4096663a746a93a19c634fa641e58e9090231d3e31cff4aa961289,
  0x93270bea88c78ac5c3493e27c8715acdaa7d0b334c9f23ea1a4e4d5437f892aa74b8ba5415e8dcf52d9ac4c4f92a7912d598a95188bc7d0e28eff63b562a4ed1,
  0xa0b279d8931922a82c94266422332126c4ee4e8fcae2a256457e8b14562e46caf88a544e80c9068f21436b31fa428671e492c164246e229f5293122a44d1b456,
  0x88a52588a911eb325e0a0aa993248888f2652f054e825d3a58c144e8ba2662eae8d323d6226692fd428638be8bc54970a98a90ea6c14c94686b3f46b88a91e57,
  0x65f7f925088c967a446564d27aa491a3ba568122a4ad19238ee253194f5253289f494f2565452445252922a952e1dd1afd0a532844ee6a58ca7a48b562e9512b,
  0x4a229d96822b3db7cac51d8e9093f272bd2fa19472c4990ca8d24a2cd5e8dc1482a755223665213191dc9e9139aa0b1f6a8af14a60c14d51aa491053554363a5,
  0x96194f7276383b8cb1f2563b95e84a42c73988f9faa515f93c151e304d72cd4124e92a3f2b1233512f23f254f54a54d830504f86d6d9392b8f91f5260b1526a9,
  0x9d63a343f505469664153a0bcb32750aa91520a2a1953052053a18f174d454d244e982836a8b3222654c4350c782b542cdfa98a164a7124e8a9fa3f44ac772bc,
  0x4bbfc64a0b270af47d22b31031720a96a4a52a6a4152d45d669d113639662eb544e902489628b9fa8506b324b1414
     ]) (by decide +kernel))
     (br 104
      (chk 9 4 2 2 4 17 (p512 [
  0x5d194ae4e40cb349e3e17e4305125939fe8f9a7115285293a5d25d3929e8fc449ca0afd0be1be128f8ff14b192771f82d351a464d755d1f135328bd92bf6631d,
  0xe7559a8ca2ce4a155252670aa68d720b0328c7fc6c4ba32546131712e8191941676232d745e4b852334d5e92f2ccb131260a772b4944949118492a269a31d663,
  0x9d6992d06531d4a5497b051194152e69bf4de1124baf4d31325ea54f23dc84a228baf44d8b12f56634e62fd418a50977e9a681c5c5e8a53f60a416231f55c940,
  0xd1f9dcac8d8d7638ff47d571311a6988d2f70b1925e2162625f039599cbf0507a1ef55888bd275fa23e7b9ec9b828c717a7e9ec97a6e324bcfd1fb1b14a6b26c,
  0x408ea53f452a868da8aac46ea659a4e81a3e3e1ac6bcec3306ba892f9db1ca58ff47ea2ab8987328d031ae8f9ec9b9587b12e732368f01eab14528a6a96a5e4b,
  0x702fa54558c855195567b4687b286972cc4ba0c4da2e50c6798b4d0afd286485294bc7ba4f43a88bfc9d2f50e76286972cd521ac3d8566f276970872ccd63d99,
  0x2e2c55f23d498c9a6974a83997a9513aab11b4250298814b04974eb4c2f55669a63419a80ba3caac835ea749534c69156489a681328950ce5f4d423d2a558ca9,
  0x16f2ad1909b4b9561547ba96fa93a770913b419321034919d4320d3b232bea4e95a772d84cd48c8832653a2056611b98a645e9624ae
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 15 (p512 [
  0x144d96a5c8ba3ed3054cb65629e8da3f056487b214de25d31455a64b1fa2f53a8d9029b4a85d444fd3244ae4223e227ea94970ca4e89d4ba6c96a327ec54fb25,
  0x752b0a55e9531914a5ea25367d13a204b1137115296926d2e206a58a832c151d12ca30d446506bd0de9892e85388848b3294fd96a870506f3dd1f828bfade90e,
  0x5ec5cbe950e644cde238c7525214184ecec4e97a17485528b32f58214ac71ccff8ac64d620b2b0abcacbf3d2424b8977e9055e95246d2b8ac641757a89258492,
  0xa5a2617d69bf50919269895a36d37ecc49227434e0682a4e8fc5482c8454c6c82c4c23c998291f648c998c467640c3c88d1934996a870519282a5c8d8d6d31fa,
  0x8339fa6f27c4ea36b325d06711360f64d99441a163213e7944d1d2f54a2153a27d0313b1e4455e93f2b2371311f8da56b32568189b4f88fc6d671982a2449d36,
  0x23060b5119259cac46903a7a3f3b166958fd2074f47ca3a3e762f9ec1674b159a71b0c74d517a58a5c15358da0c54a062f49219a6c2cc9f474814e837a74855e,
  0x89a1
      ]) (by decide +kernel))
     )
    )
   )
   (br 77
    (br 137
     (chk 6 3 2 2 4 13 (p512 [
  0xe23684c3d454a5ee3347e81f7b99e9d4b88f9668c99e7d8b32951d4644f87a5c4a8b1669e5025ad935583cbdc16dfa2260a972af1d7f8378a32cd0255bf50ed1,
  0x7725d5749c2bf1b2764
     ]) (by decide +kernel))
     (br 135
      (chk 7 4 2 1 3 13 (p512 [
  0x5efe47a9f1d8c866a3b7f236304954f91e644f74bbf63e2544baac3cc6c8f8289494a40a3659d3d431319394a7ba7c8f33cbfb2e7b96b225053dd8b8fa5e4ad1,
  0x33440a525aa22274b5609111d50a9723c295029f28e16d2e478438b7093f4589e59a4f97f2ac8f53c588a92c52a2a4b342bf42
      ]) (by decide +kernel))
      (br 123
       (chk 8 3 2 2 4 15 (p512 [
  0x2414b51a64456a4e834d7b497e9c4484d12760a8e9fa838c8b11c5194849fbf54509729ed35063e85ca48146e4a28ea1a74ff28e81a4f25848295a68cbf662d7,
  0x35113fd2e3fe0a792168d89d2a4a58ca0c7f8ff5cf0a2f6920debd274e21fe598ae4ec143fc9d82d0ca909d3fd5b46e0b2d4a903206ff274971a646e0a8ec451,
  0x1434a44d6228288cbf716416771f1fa94c9434e8a9495b1fe59c15038f91f0ee81bfd298ca5c4960a0d23aaa4d32064e916a315b3049a4aa963e6f0b13
       ]) (by decide +kernel))
       (br 79
        (chk 7 3 2 2 3 13 (p512 [
  0x14d488a1c9fc843e9f6952bc6c4a90a599528111b3560a699f6cf10a2953d4a8953ee62256a1c153d8c8d30aeb4d2720d7a549570511219d4b1d20a55bf5a2ff,
  0x3892ab50828b6d34657a484874287d20d2a295f61c51
        ]) (by decide +kernel))
        (chk 9 6 3 3 5 19 (p512 [
  0xaa244a87920d1b8c91f6988f27556fd08f5e833af54b3516220a8325cabaad7a157051ac8f97c95a0d4a2da41c654147e4f1d12e20c978c89d5591b7daa5a2ff,
  0x338f9fb494ad3d0d320d3233cde8b07b28e0a849fa3f6625e9d52a0a5309218aa2c529464ac0c8897a40aa5122643ea548f23640e9e47a942952eab0ab49d7a4,
  0xa57276bc14fb06a9fb477dc6e4a1e44ae4e9720caba4e9284e89f274b906d71a259a5e9cbee3269b3c2f5032a4a30c446efa7d8fda49c429636838c93f1fa490,
  0xc6cee8311e8aa124f449d1ed146e0a1fad1224828f21d4a51667927a654a86bc15131b7d895334d54851d454fd42c688773447eb5e36fb9888f2567eb44938a9,
  0xa3c50d4f2a63253c2948ed10c44e90e892689d2f4e24247ebecc94aa043786514b1b5e9a21bce2428574c8712329d26482a62c3c6d0b458570654557a1b55252,
  0x32952946e322f47ea3a88c942f64a51c142d4bd88992b1389945291513471162590d2328e24f5e8bd1a2a517a4d1c4ee17a3ec9426a94da28e445059fa06d345,
  0x7d4f60a4eb252a0ce38a06b512a4153a1a30525636b3166324b34a8827b3795c8d8bd24e69a373b22c4914aa3214849fa15d434b6528d9ed2a1b44585cbd3e8b,
  0x51c75fa12a38a5c22c20a564a8cad438a3a5e92a8984a74518b67da5217a2c4fad3324fb9285e9195aa5212d3ad320a2cd623a96c7ebece2264b11ec40d626d0,
  0xc914a6f051a424d2254a388a52c4874a8a342b4c7e90a2a54afb06f2964a8c8929c57a4593d2c4754a858c9489368d1254549a24a90471152529b49290e
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 65
     (br 107
      (chk 9 5 3 3 6 19 (p512 [
  0xaa3c4793a5a8e2992786f05d19e2e46cff484921947d47a962a30867c64b52326794a7f8d12493c8f984294b52ec553e19cc913f1adee2f4e24cc4489c55528b,
  0xac8d927359fe4f17a8c9a31752a3c124fd4454a5a96b34c571248da7e8ba274b11b0d4ca2bce42334b528ae464d14253a5a845cca4a9a2a57f9745a8de711225,
  0x274a53c8a5494852cd2a2556a5b1f68f90a1b18e484e24c9ad3f1720a068a5e4e4b27a2e4563631d1b22b17398359947d22a5ea42955a90b1a25ec6c68a264b1,
  0x4f2712d85296a7e9745e8b652acd9313582a12f726a889527b9cc8c952c73583453115854a2475254b654e331b7fa7c4a8914c636638fd4e83f42d1b14a8c93a,
  0x4a93989dc44a50724125452a0a444b52952b0b2222149d52952fb0d911069234c72e8830514af71e4929665a94a950855297a6393a8917a4460a2d4fd445ee15,
  0xa9274d4852a63694a5452a6a295197ea129d2dacc1746794e161f8de6388c9f61ca94a90ba484a637a749fb1c466fe63bde36274a92d50b8f829974950e24aad,
  0x6a8c89fa949527e9a8ce7ea744904ecfd2182a1224ddc7e2a49e8ce7ea744e8bf4731c1f1b15849453d3a54c644ead64e07ea57bd2cd60491fa952925c5731c3,
  0x67a7e31d193de765b2125aa321fbec2a577638d1254a920a54b1d3b130fd4e9ee454b57dbfd1f0993ba5231c2c3459b92a628ca9e4d4b78be1f909bda74275
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 16 (p512 [
  0x250f2f4b38299a9f29556039c9c969746d17116b308ca0abd12ea51ae96459f685b3c25c3c7ea1e7d89782842467939acd346c8b52bfc22f1b959f645aad1ed1,
  0x718c96d2e3fc4a966c73dc14ab37b87ba94cf1c5ff1934c589528299e4fc3d1615439917091320bc5f4e8651351afd06d2367e60c1446c5c95a221e4451d5fa2,
  0xbe139fe59a1e2b21e736690520a853054afb2b62f50f474879ff052228298f3b898a5212cd43d177d8c1065178be9d162733fdfa45cf70fd9c9ee4f9668520a,
  0x53c4915c7fa2e6998f2b18efb09e9ee9d59bf45299a7eaa463a2e43c7ba1f1b14b2959c953e11c592a51733ca5162162751949502fa7562857e89d10f0dac4b3,
  0x33d1dd1927a8cc3d2e0ae410c18c9c53e5b19e4b897334d52946aa7e2a182c712f0f49e1282a24445094658e8785b1ad197b84ec9c2960af731d223dcfb41512,
  0x711ce22b1aa57ca785f276395e49c8e2753e4fd9e2949f18c214be4fa43490c9295fb1912e42c962f4b02e8eab16394a1114250558b1c671fb174e89d33d220d,
  0x124eada2e45c7749d5e2df174f915a3a3e3f61e1b22e4885f4e87d13a4c52b3aa544169e23a458e1d47d4645edab0f4b93f19d9e11c7d13d3e25c5d244cf27c6,
  0x1224fa1e7
      ]) (by decide +kernel))
     )
     (br 71
      (br 107
       (chk 9 4 3 2 5 17 (p512 [
  0xa234fd40882a9452a541c4955a9fa8112a408a50fc6c961a28d3249514a2952a2087ecfc8b98d02fb1025ab4cd645489192269213f5a64aa9403da66b44d16a3,
  0xb5a59f7278b890c54794591727a4090b48511425624e9054544145ea53da5c95897888973ec5f46c8b8492124285a5e2ab513279065858f609a368d4ac4c2952,
  0xa0b3d12e7d2086b22cdb1531636933112623ecd30730b4893234d02fd52a54a5a16448f62568583f4b112971ee4e07e3651c44a328d25c829477d92eb1639190,
  0xcac9393240a1607158933252365f259164109d22e56204571b64a655a88d92993c2c3253227f259cc84488d3484c92045e22c8d3b8c99e80e6568bcb47d89e81,
  0x17a19e7d9a72b4446525c8492f195a9fa7107b13311286ff8290515c41194c98a9054447fa36858369173f8481852e3c89b491b62a888971b40a8da7b4448b17,
  0x5274fd2fb443ec5ac660a3c89925cfb13f45cd61a27fcacfb82a94be8916225d7a1ff05216b12f96a274495199084d4692164a944bad49616a8894382a95167d,
  0x9746d05105474b152a2a4752d4bc9496a0a2bf4f02f11528bd31d1b24258a0aa
       ]) (by decide +kernel))
       (chk 8 5 2 2 6 18 (p512 [
  0xba4eab8f9093f4b304a8eab17ebec24ab17ec647e8a1a4e9740e327dbfe2e2944467efb0fdb9a768f84494a9caae4a1ec732728faace22967d94a7b4aa5e1ed1,
  0xa512eb392c14594415887d49e0a24ea517e3b196389712a4b927a1c6449e0afb12e49cfb4d4cd4aa941468e286fb19c912f51938aadfe25cfb414a18bea51034,
  0xecab0959ecfb4147da94a34b8bd17c953c9194145f4687ea3b2b2cc93a221274a90ab17ebec88b4c8da9e2c4b3938469a6a7a94b14449acbc2354a59c9e56216,
  0x5445129865319f42ca24489195a89522ea529abc8b8a60e22d4b1a490c534bc3c0a49513b470c27963b3c4e81946d969aa8bb1d2a32451036653881fa949d449,
  0x49c4c69e484ba0c5020ca6497419a8e8129a54164ea254ba1745f
       ]) (by decide +kernel))
      )
      (br 59
       (chk 9 3 2 2 5 21 (p512 [
  0x1214a9096bfe269396c54a5252c2c52952fb06503a5d5296241162529b442d1b414b63581b4c8ae2054a9f1924b915124d6a320a0ca7fb248d529525ea2dae95,
  0x4a44d570518e4b99a44cd7829a709688ab35c5f34429497598f2cd0ab35e0a66a3425d8e67b55f6890fa12c75295f646d0b3ed3e548699acfb518651e4d3458b,
  0x161a69f28cab1220f4912127b9d52e12e45c14dacd040b352e698a35ea15a27103c9c53e5485f0d7052054a27d1a34cab29425ccda48a52f8cd388ff15e2634e,
  0x1521f65b4ba442054a7ba8c46896a0acd1ad8e7ba2da229451b4468966fb0d14554a57a347f854bfcb60923296da251966973ec4c5497a2146692e6a93f257d9,
  0xa328fb68a5cb30ce2e9a28b28cfa5f17a4894a458fd41482c74859b48894a7da0a9927223a82d2cfb529020fb2ad1d3f4a21bde455c8532304f742a5c42956b3,
  0x14cd7db44cb4914a5e88525c9f17a528bd2958e39a5227ca9324a526b5cfa1b4d3166971666394aab68c945297a7d91b23e47d2f7da5c559f6b322c6ba8da224,
  0x4c7da5cb63ec96414fd09f7fc7d56d108ec154a4697b190a93f4a327dae1546792f351528508d528a52cd7a295463fcb355c14598a5335f63ed470968825e3e4,
  0x1e5f6469a613efb3
       ]) (by decide +kernel))
       (br 62
        (br 137
         (chk 8 3 2 2 5 12 (p512 [
  0x63fc5282d5ac14fd0a37fa0a5aa3516d719a679ae06f599467db5c6b9a2872be0a2744652532b5d6a4649514a8eb451a3dc6d15ccd256295a2ff14a59a752f11,
  0xb363a1e0ad1052a743c8de958291d46430a94b30c22756a175670525a9f85b7fa53154b859a0a5a9748a96a599bd0e4a4491fa7f892a945c9d1157f9fa4ea554,
  0x9706c63895589aa5d14f4aa8e4492e6f1fa58a428ba944e88d2ccb143879458b34b89d5189108e11cbe599129714a8b28c1bc
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 17 (p512 [
  0xd5f63fc7137a7c4a8824484d224952488ba5692a958e5a95231cca20a6927d3a8b1524153a5a8ca876b8a502f4ac141bc8582a743697a650c743cded1355666b,
  0xd311d468b1fe344ff519624150e5abedae5f13a9d8914588d2253e27d0e19c9f294b128df63049d344a919417d1a4c9cc14aff444a8a360a4a49d5a88d2a44ea,
  0x4aacc10c734b8c925c52a34570b0a4d1cff13a398cd2e2d50e3452a5b2568ca064153a2756a4b03fc9d4a8c72b25a8c09669cac2389e819a65d19d4a21ca54e8,
  0x94a4b03092c99398caa322a7e85d1b4a928d2a92851ad4c92183312c9f2a68638a2dae4720a45e22a38b11d4cf4a90e20a5d4452e444a528c3f53a52acda213a,
  0x216cd12b93a51d1721c9127df6b30b37d9ae345a66d0694e8fb35d52518d75aa5e22710874a8e25894625ca35289721c5a9c4329fe1750e5b16a199cc2e8735a,
  0xe84bc0d15949671192b5c588d53446a9bd664651d265ae152d76484fb5c6483cb1df66884f2f4deb30536b9666d09d0e6b528dae35cb37da5e0a13ed7254231a,
  0xc945cac1249d208c71bc45b046321656b33ed2a1e49d2649f8a58c88727ca647c63c9d67210a352ac428d6212ab152863c84b15ec54fd13a329152149d29a445,
  0x4a8cf21e57c5e4b1159bec2d8964387fa94b55345e4f56613e4b8a52d4bd17c64b38a842922a92cdfa0da3316cb3ad90b16c9da1743082a5c961ce1668a76234,
  0x5e94b0556c6793e4b82f47d4a588fd4149721e4894b492526494a828ac5894a2946f7e8912c60a9513b9585e0be363f4b1429aa1fb0f2be3f25024c6c9d
         ]) (by decide +kernel))
        )
        (br 68
         (chk 9 3 2 2 5 16 (p512 [
  0x189755c15a29289fa32a5164c114a40982af14b0f226d510f6aa5c45d4a9f0d556c63dfd9a43863b54511aa8ae5c8f092629e89527487b3c975ac4493c1566fb,
  0xff4b93b54905528a52a51646c9751c4e2ad713a5249e90e4e92e5f4ed6a235055298e29497408a4a7b391348514c3fc9d52c14714f82d65b155486b90e4b8735,
  0x46c5e92a8b4ecc795cf463b262d51628cbf191a62ba3259953310a3988c73fe920c7a1a2cbe34d3123469c6d051464fbfd2a1119ea32d317cb540a945e90231c,
  0xa32738288ca26bd102b508caf566490d649c59c4e0a09b198ed4495a322050e5f2fa17d6aa8a8c2f60a4149fdde068b8491b204c70e6409ff1f09f2ce3646e76,
  0x95aa363a0b659b453d0a5689a66f2364bab6ff2769d146286ff275169dcac52946295fe292a533a864ec644a90e304914653a7f8614589751c4c0972fa92b58f,
  0xb1563c8de42c3d7a528ab25ca5888ab25cf782acc829fe2942ad7b0910e4bc16265f13e5aa324a89f0da4ca5d1922644e324aad65a1e444e32b513e52946a091,
  0x8b1ccab1568724a5ea3a2f4e3111fe7b98f130a
         ]) (by decide +kernel))
         (br 89
          (chk 9 5 3 3 6 21 (p512 [
  0x3afd4548bb5632195759287ea528ba0440b542fa8e4a6925b4a8d1036532acdb0f4b8104e25286f299251aa4ea561e68c9c3448fa5cab295fa2d4a58ac5d3efb,
  0x446489d90ac733e0a11e12465254162271488951c4429828290b16cfd4a8189c64a254c12e97c608bc7ea0a4f42d97d2a17c910a69592dbc5244740a5290a221,
  0x90264a1479486220ca194b6812955f174a8c916a6494c1e98c1c4b13296a7b438c1214474942b8af298b63045b23a3e31c40b04f219b172a5929525a93a127eb,
  0x32b9fb1c53d133c8ca5fd4f82a421534f11d1b0df2d8a847848bed3e324a4494640f0e2a957c9ca795290cbc4551996c7d0f1824a535294f2324c12162a90858,
  0xa1e3f5051fa8b96b131053f6722790a41463a2e40bf69e8f9c48899ed18c9350a612b9fb1c7ec5cbe1963e719288a94f0b14d67b1342c1e4fd1be5aa7837d3d5,
  0x78ab82a7cf22127ea750543c8735c49d1f87a7cde0664faf48793e4b50f669c43a9024883a8cacd244e250d19414c723263a0b3b4296d2ed112142458982fd63,
  0x71131ac657e952488a501c67e9d21d9b110ba9cbf65a25ea7a763222c48a4ea58291b4251120a8fc3d3e0fd49e26928fd1fb2d465569d21c8b24e1c45e93b258,
  0x41194a93f5921744653e4ac14c93c823b2582a629d0fd4c48232a544088cc14b69f379c457dee6389593827d1f21a5462c86710d92724f5f093a3f3d4adbcb69,
  0xa622965d92cac6516a7ba0a1b4819a9154264f3d6483552531047222658296a7b3c82cb246107996b0407a14969ecde9509d2e8cf0b6298cb25256124962220a,
  0x8297d13226910de5aa7464aa450d024962224a8184a0a4c50520a93
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 18 (p512 [
  0x962aa312513f154256a8712b5a8a550cbd8a85b888a5275fa8b8b8235112e94617420a1d2b1ac39a8df645bf49686b4590e0ff96a4288a94fd5188742c5552d7,
  0xff0c69f20a3fcba3da2e2a3fc9f22d8b266220da2e9ec6316c82a2c9f7ed0d4a42c106fa4962284ad416d8246a946082f8eafb295257e88899246ad4248f240a,
  0x1328dc960a0ca9eb049924abd4d442d13609324f4977f845906372b7e85d195112444f4652e8f6b10d342c829ac6c5ea6aff4a62b2d0f77fa4e9093e2050542c,
  0x50927417c9939a9a3893b2b27dfa90a2a125939a630a428aa232b4d56b2d518fd0ba2d8f644d164fb1c4f51b42c7fc846893e518cafb0b685c4c525fe688cb1f,
  0x94ea367f90384a228aa2d6a1cd3133c92a5c24a6b42e0a69cac9da3635cf43ec820c6419d8cf25d15253112064ab54f8d113efd1047ec54209054e8cab505a10,
  0x21ff2b13c6344434463195113d9832d8292b34c9ec162a121a1a170543893a228ad0cbd40c7d89d9d8939cc84a228192cac2f9f6252b12064a6528647e068705,
  0xc4c10e2a923905294be1d50523e1bcd623aa50e57d274f946fb0a52c4fd2387dbf505294be414973ed4631c79415163ec7d91ab11f658a3e87c150f1307596a2,
  0x34c4713a8b21cff1465254a9f0e643e3e102b11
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
private theorem m0_sub_6 : ClosedState 218 (0x4010002001002000000000000000000000000, 0x2000000000000000800000115ffe000280000008000000000000000) :=
  (br 162
   (br 87
    (chk 7 3 2 1 6 12 (p512 [
  0x11f664aa4d38a8552a4beac28cb164f1713f42df6c713e33552296b53264e20f2d52cc93ec83a2aa959c8483a3e3ed8e454c51f6629ee2e3159617afb32e42a7,
  0xfb0d383a2693b144b5525a9a634d434ce3e32d9e454cb19641accbd93cfc5e8cd62855b14bd549a6066a04bda5b15ee16afb3254
    ]) (by decide +kernel))
    (br 139
     (chk 8 3 2 2 4 15 (p512 [
  0x62ad197ba4e14eab34e5a7d85c922ab3ec2ad2298cb498b4d7a50434d8a548f2bd8a85c966bd4b84b58aab1e59a1f683296d31965ca5d4a52c81c1c7bc656a9f,
  0xc495464972cc8f839197b94162cd33ec512954b107a6df4505194f5ae7b93f23d2e5d12e47a7572b51414b447c9d036b8a5a54d17b8f7324a33ec8334d4ec51a,
  0x7f20d1e7b8d747cab3454b6988fb4d19a183952e4e20e63cfd52bd23e23e4e3ee86cd0d72e5a69391f5491f49d9a20ed33253d8aa94576c223e324667a4f52a1,
  0x539
     ]) (by decide +kernel))
     (chk 9 4 2 2 4 18 (p512 [
  0xce0ea7a9452c72a894a62b1b278c8b30978394b998d393c0c49ca92f6c21c4c56990796cfc9fa3efb12783a7a42d3d58566283075753d5c8d73ecb94dc856a9f,
  0xd94e4fc519a71f7d8a90f7629a2bd2747b9274fd7a2f62b4123efb558f76684bc1d2142d531ae6367f279682453d6b9a242a963452b3312e68a073b1ee83b144,
  0x4790655b44b31a664c0d8a1f45d49ca7b14a1a12bd8a8b193a7bc648190669b147b8a6938d169a963aa71273dd7a31d4a18a6bced0b8f8d70f78fa2e86295294,
  0x1f62e4d169c1d130d721e7655c9c2e57a66d446ba2699d0e7e24e89a7e2faacc9a7b1c909555463296893a0e7dc654347a9e8f9331ee81a6d4311e8fc9d5628c,
  0x49928940d9616654974d352d72b51a66ba5a7b8f720ed79fb16fa35d5324266aab3f8ac9c7da0e51d19599a217441a66464a3a4ea56baf42964f1d1a2a1b351e,
  0x696881a9f195a52d1c94a54d9a648f70812556a66c0ca6c8455b44318972d4a32cd4b1aeab1caf4f254d2125a699525591952d72598e425a4b4a6716b9121665,
  0x1cfb4cca334490a5a204ab6baa416a8f2a4b94a60ed3bd99e0d3909668195626d073cd0445282b4bec54a4240d7a40ca9bfd54c9a896915569c7d133ee873f1a,
  0x69b3e0647c4cd558f84bb3e32bd335a21a27ba07193269f5d19e6baf681a9623ed32ac4ed47a0a5ab57bc843252d6ba0e7d86baf4a517a90952b520e89698d74,
  0x41c4660f3352c35d1d32c47a9e54ad46bb163241c8f9dc0c7b8cf4752e11f83a3cf769a5a4cd56d12664cdae296
     ]) (by decide +kernel))
    )
   )
   (br 83
    (chk 9 3 2 2 5 18 (p512 [
  0x297a7bcc53e18a8790d410f64494a49d3a489cc27e0ad30e269a5e3e43ca0b5d130cb3447944cdea50f64c91f49cf71667bc653ac58e833a069b34c28b162aab,
  0x372d1aef74a90f4e8f727a8292a9890f0f2067b8f73d8da8562897028a334f408b34c50ac50be638b94c61e479c47b94f3ee1e9b5e88b99cf71232720642a244,
  0xdb5618c98ebd4b9192f41e60a7dabc6488f82a4418c9baea5a50c7d1b52d26e0a975282eb24324fb25ea694936a531c3caf62a951126888f43cba36865c3c939,
  0x5f64dc3d7a1ed072f48f4a4a5a1efb6290753d1f0a965c3c8909d51a1e4789d23ce6c564865a3caf13357c1cf709d909a31f1964dc3c87a5a7d89d225362fe87,
  0x6a3a772718b2d43ca59f64cd1743c3ee1e9f2bea63dd0f948c596cf54b192125542e8fa96aa4de3c86f3ec7d9753a2a49d1a2798786f52c8c87157946fb07146,
  0x70d25c95227522b3628409f44cc835c884a1a6b550d098b555c8b29d0fab0cb57a13a87d4c599a6c58e94f2aa2f8fb26e1e47af449e1ea7b144d9f69f4293b2a,
  0x5a622e959445296647eb66bc14a5bec29c3d061f4348fa9d23d922bc64c5c8b9a21b51e40d4c2be2e7baa75b146d796b1441ccb939ee81a6a654b92068b9a70,
  0x5596af4319a61e5123ed7218ed749d7b152963455532e1eb489b5ec7440c874e95e548874d8a54894b43df652cfb25247a07694ac6887d52c141b64ea5a1e8ad,
  0x4d9032cc5cb4512a51ae878f73ec7db5c5343d039a8d74d4af544689af43286fb2070f38889a1e7da06b935d520a681ae481c3cd73ed362a5431eea98c76ba1f,
  0x113224710b3938fb426429a9a47b89f424b390a575b19e7bc0c25a5621296a3e4e5366a25d3d24e69a75720fb69a7c772ccfa274b9
    ]) (by decide +kernel))
    (br 79
     (br 140
      (chk 7 3 2 1 5 14 (p512 [
  0xb20e976894b415973314aad9af171ee40ccb8386baaccb4b94a2c2a8af4b52c36915e5ad3d9e585534ad669dc9c93a9635e7a3e9171ee51aa527628add4d6b2d,
  0x63aa7433eecebbc3d3b4ad0712e6293d3ddae878d7a1a56314ab23ab94d84598e699ee831e4a
      ]) (by decide +kernel))
      (br 150
       (chk 7 4 2 2 4 12 (p512 [
  0x72720e43d963ed0f628976898e81059d3cfb42dae4ac6bcfc4bd0c659aca5c2e4e254c57baac9f8f2479a249c9399654c5455a4e8924ea53583f27ea9ad9ef17,
  0x26683cfd0f21f530d18390b4a90f3dedea9a74548713dca9294d16bb1c9598e13665cce1e41d6b4f1466b8a9216d7638d131c65a553a32cd71ae879aea
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 19 (p512 [
  0xc1d4b9590727e2cd7a69c843167a83c3c838d39ec546ba2e83cadf623a3eb4c83156b3454a50de314b387c1c6991e8390f949724a4b943d2b1f15987bed36b5,
  0xd36ba068b20f0b3e8318433d0c535c1c6b8c59e8a683a4f1f22a83c2d2a53d3d2170727a83a162ad0b62c7d660c5505573f4ccd3133a9915b0c9d172764fd03a,
  0x9d14a4e905485966baa44a9c52e27e8ab5c7da75a67d1a641ccd4748aa0f0311fa7a0f174d58a41c3cc154b13f40e9e9ad0447c55721bc8310f0543d4b31a414,
  0x27a8eaac908c5224d155af442a9536d30f73788b1ccaf41a9603993b2c9b0d24d90732caf4aa0c2f503629966f8784ad643785e4490f4eabc8a8f2a37d85ebec,
  0x24798e895293f21e62a0f09213314ebec9ea5613aa52f5a22569eb5c1a54a55b44fb478c518b2b4f4d13888aaa49915235d1ebd3b8ab23c31d1e31d06d13ed12,
  0xa274e297090a3e87c2c6ba1287cd4449066baa49b5e8af5354b43d8a35c9b27ea5a1ec59e8ab12ed726c4394633b145eaa50a42d1526cceae457b145c98b0f10,
  0x8a688a34149b344cb43d5242a247b8c52f61f3106296deeb30d716c8b9f92187c563eab12a449a2274832ac4598cb31130b878d74d54b22d2b0cb2957268aa60,
  0x9b4ac3c4854142dae2ccc7878cb50d213450316f2a59659c3e2e4cdee4cd3f414d72822be0a8e9a25ea246b9a2b310b43d5e6b97b1593893a1eb197ac535c28d,
  0x9388354b1c32ca91bcb33160e18b3b32e3e9d196196839b4991c49b4184f2445795266a0c689e4d220eb92cd058184e9273c8decb18e7b9272bcf741c2c2b972,
  0xa340c37a9641d847b9063c90752ca59bc835eae4a58a9418f22cd1e5cca433cd741d06379cc9585eae4d7
       ]) (by decide +kernel))
      )
     )
     (br 87
      (chk 9 3 2 2 5 16 (p512 [
  0xd41cb0b15ee29689c5cc72a662af444d8aa9969354accb998a945d070f78bafa5eb14c7939173146296b2d19695ccc32eaa839530f0b56588b94c8762c9d2b19,
  0x13504fb0f56a2fab52ae5a3ee1f17628592944b4691747155b14948c72ec5418ab32ace26589d44c144ed3f3160e44a56fb1569954a54a790b6299658887a751,
  0x278b823d6a4b89fa2a5555c9c5aa0b35958c715c8910e418cf42e0e6321e42d077d9c5661a4811bc834d48390224f6b2067e166f749d759aaf4b590283cac7d9,
  0xa98a94d471948c533449d2d43e8e43e3e9d0e2969f6811063c92e828c538ca4d218b1712e7dd4ccf22b293deb6b321e18c7785813d4110c14b511f1593831a1f,
  0xd3349e6a20acb41d5b9589d4548ac7d0f1134793a51c9c82bdd7a21e938891c65a9d244519eebd15687a2c5a9f66465a3de1e818bb14388c51f618d2e47a74c7,
  0x9d2e94d4aa922c415292448113a949935b549167d23e43ea6ad8d247c4ec9d562b902335059487dc3
      ]) (by decide +kernel))
      (br 143
       (chk 9 4 2 2 5 15 (p512 [
  0x4d415e8d34da7b216b9052651d0da4cc8436c55330e24a8a965a26f7089548a94dc3c51ec639bec39a6627e59b2c711ce1ed14b93f5a4ad9a6f78b87126d1eab,
  0xc57b9592e47ba1eb3314bd5ac9c5c96a6595241cc518aa982ccd3a951662b69aaa58a3162656c2c69b2b90f3f06d1ecee59c9c45947151a33304a90b052d69a3,
  0xc526c98c3c2a6428bad5ee574152d12e4fb9aa1662c3d1794821d0767c3c4860a5abdca18cd56507878a941d137b9a2971eea317a62889a5cc58299233d4625c,
  0xaf7226b6d3116275970f688f734e2e9704196a3ea2c828e6d75c90f22a99a1e8b4792733cfb5190f2d47111226ca94fe0a4154a1f4815aae4458e285a3d2e2a4,
  0x5ae1f61c8b16bae57a35c6b90726d6a52ae48799b291022435b5c8e29d19689548f7045611aea9dfc9d90735f33053ec94b24ac97294a1665c3d6641cb94a413,
  0xab92428b9662992127e99a8c73ad869d6d9e8f19d5460a1a2cd3161eadca45992967a6a8b9172a5ee23c334c5294d187ca5532989f8d399c1c5abdeb69d1722e,
  0x2d5ae438f735d2256ccf4d9621a6f7519552fe7da1eaab3d4
       ]) (by decide +kernel))
       (br 167
        (chk 8 3 2 2 4 17 (p512 [
  0x645c8f33d2b3444797a67a5633d6668d853a27e99e6ea635c419a2a5967271a26baa5196393f28e99a0ac712751a864cc7121d054f4f737b5c8aa2e93a3d572d,
  0x58d744d5119a4eaa22c49d2cce327166518b341aa60a44cb312b82b5d564153d2cd9253489a749528e99aa223dae4aaf45c8ab52c7632c70d74ff364fe1e51a9,
  0x4cd2747aadaf3f27e9391332e9699859bdc4da2d0652d514fc35d1743152899af3508f25572216cb41d3b275a8831533540c54aa28199ca5afb278cb3c59ad64,
  0x6bcd44cd572b14d2256a22e1e558836ba0f1720a6489b879062d4a9414a58d182a1eb91438296a65ca42749b44e8282a1eab7b893c14c90eea092b4592b49d46,
  0x20a9527459ae7032ac5c98a0c599a6d6b5ce064152768887a4ed12cd068f24e49c6f3dda281b5c62a62688ab5983dd4137aa32740d33
        ]) (by decide +kernel))
        (br 139
         (chk 7 4 2 1 4 13 (p512 [
  0x8daf27278d1878a316158a26adaf4a9a52cd12d5599287b16633f0d12ae1e6b855b5d0f12e5eb464e156d132c93ac6b51aebd9a8c740c65c3e3249c8341d8a8f,
  0x2b297177a598a565317dacc3291268a32cb1a2628bd5757d5a52d40dae1ae7bcd4c54b62641c18ab57ba74a59f6b91aea1aac55afe2
         ]) (by decide +kernel))
         (br 74
          (chk 9 5 2 2 5 15 (p512 [
  0xb93145907335193453a42df6a94b89b13a891165bc93916bec852e9fb2d193148299e2a69fa62971e4ab4d98ed1a19354f5074648c94731e86d1232cb3151f0f,
  0x930b10a5897a7128696a8f1963a3c0cf54a328b0b3485ee9b83833566c77d9474c527658cb3ec85a4e689962748b12d642ad965b5668ccb44d8e28c9f4969317,
  0x1633d3312d6ba2668c9cb31336b9f66592d67c2cbfc645596268966714b8c50cb4bae72741c83c64ab8190349c4bcfcfb09ecfd567db5c4b9aecf518830fb5e9,
  0x92e9d9686d0aa45a563ee7f4d4f49a87d2ce4e7d8e29d0999aa167dca56a4b4a3a5b3b266a184eae4d15e96b278cb3c33d625293a83883a9682dbc55a0e67cfd,
  0x22bb075c8ee558def793a1c2a93168966334bd2fb1c9f89acfe4226cd71547ba2c6bac689a673f13f93a26c71ee9fca420c26d2e59b2e4e899f69d82885acc7d,
  0xc55a529a8812e4c6218ab204e254896952a1aac814a4ee094bd10655b143898b432fb5c828b94c45c9bc415eec5838d741c2aca97bb1483c162635e062cc4315,
  0x2d42d55296b2c5f34482a522fd0caaa62899292e4fb3785c9026895c689be4e2fc1
          ]) (by decide +kernel))
          (br 98
           (chk 6 3 1 1 3 11 (p512 [
  0xe899565f45f43d666887daa4a511d5497a45516ab27b291f6812062b9024c9565f6bcfc5997a2b68caf503699925a90222d7b1cc13652c15a70314a51b45ae8f,
  0x17237a1
           ]) (by decide +kernel))
           (br 159
            (chk 9 5 3 3 5 18 (p512 [
  0xd47495af5ae4cc52936cb21efb1eecb936a1c4d722870f35c699526ba0687974a3b2cbd688cb21c712562f4e2688bd28d1ed731e4e59c68b1d2709765bdd12ab,
  0xdcd719e8103e90c8b26d6ab965865cc51d2626920f038794d4b44a52e63b3452c75a22627ba5c52b1c7da9a68a0a4396f40d614e98ecf2a6b0c3d12a921e5752,
  0x22d1e639b53d24e6b8d749d4a25cd798af45ec75a6d10b59499e3dcd733cfb18e839ae7159813727829a6974c45a94ad731ccf20b130bd90a56fb5c93b19a9d1,
  0x26c81c3cfb5cb2c5990752d272a233df6b332ca63dcfb32d07ad8bd26a93b2cd381a24388ccdbd658284daf53d335331970f9a871242a992b94c14a98d30fa18,
  0xaa234c4f60aa528dae4855117b2b0bb0f7d845c154111d6990393c1c87bed6ab90bd3895b35cc75990928693acb054741e4fb59ad573131ae193278196628263,
  0x102a52c57a818bd40ec28f4a440cbd24251d851d4a56a409c4c712735cfb4d9513ed3512ed72574338acc1a5034ada6ad
            ]) (by decide +kernel))
            (chk 9 4 3 2 4 14 (p512 [
  0xb0347a1e8c90f55af44792b32e062963232d569d68841dcc4ead54b0c74196b19097b3885a8ec725da232e0f0f2168399e2170351d1320b1963a3ca3d4d6727,
  0xab2d4a389a3c165314dc3d7212ecf12e6ba3c25cf68e99a811dc90a5a6684153a9767aa596204c71568f19e2866d999ee26c819568f66858c3d198ea945ec732,
  0x95884c3d4b9aacc90a6a4cd15948ab2f53587aa56b470ccaf4ab204c70bd388fb7f17a41b3d1e42c692571940c8ca0ad712e1b54a5a9412828c936cf83882af4,
  0xc644661e7bac26bacc425214b56367d6c54e1e639eeab5e85cb3d0f2ccc718e8903119e879cc895c94b59af4adb362a1f467b5c6baac9999ebd14342d198799e,
  0x6664848703da75364794ad1109b7aa6690fb27916598d163aacbfc66870f08f4a4344f759996ab8790f679415551314387b444b452b4d3347b5c44d3b4b59e87,
  0x8a5c41aee5445ab2cd7b3ccc485355a9a73b16ab320aa0a32639a635d2d44cc7b7d0deecf0cf549ee11db3b2e97659414d53d7d8cb8c8a5a7a970974c6070746,
  0xb920a5ad045c92d4169b3344c9d882a339b999338188cccd416986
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
private theorem m0_sub_7 : ClosedState 218 (0x4000002001002000000000000000000000000, 0x2000000000000000800010115ffe000280000008000000000000000) :=
  (br 154
   (br 152
    (chk 8 3 2 2 4 14 (p512 [
  0xf9469b7d8ac922d72e46ba3a474bd3d92ed130a19d4aa114787a3b436984fa84bd2cd61236b08a38b321552996399e46deed1055b450353d325eb5ca9b2e82fd,
  0x9f55a4e996885ca96c217a952525cb2d03a78a517a52d64a3ca4994d8b321e5c92242a9c639964f891c29dc226acaf4e361216296521664f9dd32a11ae938674,
  0x1b134c4d8991044da76aa32b5431d32264d587b342bd9a62b248798a698656a8c73359343079338c54c9aa35d0f354225f699b4af41728daf451efa8d8
    ]) (by decide +kernel))
    (br 144
     (chk 8 5 3 3 5 15 (p512 [
  0x49a2a5214a12a45993e549277d8f78c9ae0c6951c4b92fa7da2519b08711f6a94da741e43c862952853a4791f545f626dae6d24ec991f3dc4db5d3badaf54f05,
  0x95a219eaf43cd107b2869a7d9a327668b33ecc2a7e7d92f8ca749f9a2cd638c749cb327e0e267a7e954da32d719e25e8fa7c736b88fb3e4e56deed15e84a8f24,
  0x8d9275bc5491269559b69a1734d0c9a6e14388726724eadd645799ea09a6890f784a77190f72855b4b8b5192a10f6519c4a56b9f61d59e9b4e8cf2a4f715daca,
  0xd71a23ef4a43cf733cd58c96a33cb56baf418f4333e3232daa50992a7047a6dae67961112a52a4215aeb924e225a9659ee585af590d225471046a1b0838942d7,
  0x46d2731c9393f4bd2766acc2ae1e2ad5319254cab3dc9d6a43cf76ab2c4f4449aa6d31d024eae450b444bc9d2cccf8c93d4c992
     ]) (by decide +kernel))
     (br 160
      (chk 8 5 2 2 4 14 (p512 [
  0x9151979ee2555e3269f5b598bd1f6810a74b8912a60ad134d9e09b66a844091d25542d71ae3351b2376f45d66475135e90f4151d54b44878a13450264b2e7efd,
  0xe8c56690f1f64cac659b35423dcc749c872f56368cfc8798e7b866942953464e23eb28e91718e7bc4c8bc76b646c5bebea5c9d6325eb1a4ecd2e71d055559af5,
  0x5b5991221ecf25cea49c972d4b92647ba375b33e7aa10d22e9665d48d9ef6d49c136b9b491ba8cf57ad121e7b8c521e7bb46d281839a86f7ad99ecd17219ca95,
  0xc526449df6a7a322cd5b89850cb25ca1575315aebd0c70f2c506793becd75983a906b929cb33ed9e9d1
      ]) (by decide +kernel))
      (br 140
       (chk 6 3 2 1 3 11 (p512 [
  0x11d16a810e62e94666ca9a9aadd0c59a27853dd7a2955b62b44d503a99ca9679692a5854882128d99d43528f72ecf467a9e7baf5a23dd2f616c305
       ]) (by decide +kernel))
       (br 104
        (chk 8 5 3 3 5 16 (p512 [
  0x7914eb92aedea9c26865463f692a68dcfcaa853bf52a97b3e1e254ab4fc4bb4e72bd17a2759e31d9d4be7e0ab50afa67a5eb323663cfe122366392f3f295a71d,
  0xdcd784b145652227d0a46e9246d274fc85a881cc24459464ba3c6bc6d9e1cc9728d4e1129f19e6f7b88284893aab3d94952b5cf769834c157d2fa84aac54e5e0,
  0x2e5611ee849a4baa5a6c14488ab9c8a399689aac8589b23cc73da961225d3f0a559a56c713f63a3f5b02eacd8e479132f82b347ba9a634cda8a526367a2cd3f3,
  0xd44b94243ab3c1a6133f17263a5d0a1a4992b629cd24ca5463885112ab1cea2214892ae921a434ab35110b492ea944c8cf27c7352ca67a2ba69524c68d224489,
  0x971428d8cf4a810da455ce53b0f1422ea5c9ee67a5c9cac28bcfd2a09f275669fa276933e5e8103ad0e12548a920c7567a7e0f250
        ]) (by decide +kernel))
        (br 142
         (chk 5 4 2 2 1 7 0xc532c65bf4912b2659aa2e61e698bd31c52a56d732dfb51 (by decide +kernel))
         (br 168
          (chk 9 5 3 3 5 17 (p512 [
  0x744c89ab74fb787b94f1f11f489129f1ee57aceb21a44eaba915e846dee52a7c2255648abc20922a75491324e7bacc19327579ef3f1ab5b2065e992d784902c5,
  0x4d4a4e8a558c71274bd566d216940dbeaa1967da042759e6b8fb4fad4196d2bd25e2261e53596d584ae4659ee6b8d743d13d88d756c1329f5acbf80ab38f9972,
  0x3ac1484ad53a0665a89b4ec169a2cca527427d5f52b4aa593b051668b94ab59e88104f9d44ba660a9d2a4a68a58f69d82ad42cd3f82af448b24e2d72b66ba9e3,
  0x9385991666c14fd8187dbf5054f89d33552655818b8b50c68593681244649594269ac699b0544b2cac8b34ad6344d4f60457e0a8996957cce8ba95fa5a8972cc,
  0x49184a24ad99a9398e0cf0f22e63c4d637e9aa152c70b36393eab828a3c24fd97a8444c93a5e54c153a1fa939c57a225aaa715e4b88725d0b328ab7ba8e674ab,
  0xc758d4749cbd21f9b24e639325ed644cb54a91931724e1ec43a0
          ]) (by decide +kernel))
          (chk 9 5 2 2 6 15 (p512 [
  0x8d3a0655653b05325ae22705122cb4a8bd17a91226b1a04d35c8811d44092e9d20a8991343cce8ba94205f6cd08b5293a66887a0b29325223dda73f50ce5fb61,
  0xc88799e3b45ca934c548b35a61e9984ab436933e4ea520a56df6cd14ac915b7d9aebd152679665289f2a565324cb3ee762a70f5ceb227f0fa79694159b291052,
  0x1e15943d3f1f53cf720643d2e679c48db0a67a8440d1b6b9f73f9489921687a4465aa6192a11c4ce5e4488e267aea7450a7e488f7adb3410bbea45aebd2b7599,
  0x57c1f6819ea56cb12a4eb5c93a26272ab2554b265297d8ea2bcf72749934c754b92926c45d2a66a5efb23e7da5e7bb5d4b697ea845d454e065e99a3b8f8c532e,
  0x529524cd13d5c9f64de4c4f4cd5295246d0f21f09acd34254a51749d9e8fb6686bcf4cd3ed9e35d1f32e9b851323dd033d95d3ed4b949533f1962eb1a66ce60a,
  0x32d25caeac5a493f17d2e4955e9fad743c7e93f4ec4cb4b1a59b14cd9cc144e843d966b9f73d225021b53246c2cdeecb669036290f29c2d53e5999a63bed4a56,
  0x27e294996b86bcfd8a5c91b0f78db5d4f29f1
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 100
    (br 144
     (chk 8 4 2 2 5 17 (p512 [
  0xea9d130509717c8d8c4815a9622d426d0b5a962d710b4bc3d962a68ca7b2d598b30d74b86258c154e24f07668939ae969744b9367da740bb272bc9b7db354309,
  0x2f47d6542c9b256a16b90765cb435d953e855b5eb29d12723d970f0b13e89b2a65a1af590d7acb43274e81c8a6413c8d78da9d2a2cc8d916af1970f0fa96a0e4,
  0x3558e412a4b15382eb2d95083b1c8f7d932cd09fb1caf7da0665916a511b3ea5ad71166bb2a66a754227f2734ca90392d54d21dae2149cacccb5896d575427d1,
  0xacc8b4dcf441c5a8c7b6a5ad732d4a31d3a25b494c84ad163ba9418d5245b2c8213ad716665cec6b9672758847ea6a51dcb3167071970f4d89d264772ccd5039,
  0x53082891076392734d56a11ae83ad44fd8e4d9524a842d12af0d54b98e2255f0759b34a29121f6d34653b09ea995687d354aa09aa5b59a2044b
     ]) (by decide +kernel))
     (br 83
      (chk 8 3 2 2 5 18 (p512 [
  0xd4a49e8912858a328d34ad04b104ae4542a521f318ac5c294b4d2dae32cbe83884c1e5e1224ea328aa52cb41e1e35c46cab69946c50ab4892ea512a40a763f03,
  0x2e6bace4e2828a915414a0b151e952be5798ab3838d741d1520a8a962af5490731c9d52c294b36bbf4315fa9ec565f2b15233891132c71dd4a4e8a54b862cf4f,
  0x3562a51dfb0f20a7ea75f6276bdad6b1c9cb18f649d639dace0ec722a6396631cb34569e4554d53c8a9612bcb11dc57ddc7b5295f53dae89b1c89a2a828af639,
  0x93c1c9392efd414315222955e4bc3c0a68fb155e6bc6c528a49bc4ac9d1312a52a323ecbe0a2962a3f47e9312620aa9241a3cafaec9c
      ]) (by decide +kernel))
      (br 132
       (chk 7 4 2 1 4 13 (p512 [
  0x52744fe0a7eb5d8e265071ae838cd4b68e41e773f18e83a972f091286baaf59cac8a9ae1948535496ad5662d418f07599af614aa044fdae162d74bcc74e99b03,
  0x296ad713383883bec93b5d2a24ea545493acca693ad724f0724e839af19ae8710d706d435d14793a567ec70b18a95362c38ad5154b825ecab512ea583907122a,
  0x4893250b0a87abc9d996970318
       ]) (by decide +kernel))
       (br 140
        (chk 7 4 2 2 1 11 (p512 [
  0xa35cb3838c8a94514a542bf497a0f05a49271ae59bf515aeb1c8a9051be9e0b18ab5ca3abe4e1156bbf65f2b10549dae53d8a83c0c6b8c7ad92f56caf5992f17,
  0x8b41c3e9faa2a5c8a9faadabc2cd056ba2
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 21 (p512 [
  0xed1f18a5099ab323e8b8b85342b50bed8e134cd3f4284ba96b15534114a65ac4598a7b15072265b318a8ab063a570b47e5eb325e558c718e9fcbea258aa60aaf,
  0xcb4a5422d5131507eb2d670f89a5c3b996638cb18aa911ec75289ea2691142a50835094acd10b7da3f2f598a5284874b866aa55d18a65aad2f2b6315855267e3,
  0x49e0ecb82820922294b33e91f38b5dfa62c509fa829173f50593a62cb87852966204a9508e2d711e94852d2431caba4cb5276b92765c1463a0e9e99a14952b5c,
  0x8b817cfd63becc587a1c2a4d32e90a528a935c7b26d2932d2a1029b31ccb448285ae65a5f2d85941819512c2a8cb427739162c72ce0e2a30b93a0640e3ed7166,
  0xc3f4b54551641ace7e478358f68a93afd24e0f682c6d271523f5666bc567efb6385990528c3bc567e83a3ed7818d70910a96296b412c5316b89e9133f35d8f15,
  0x5b5cfb6385a99b473144adae65c2d1e20c8a96638a8a8f1522454223c89a847d528a11421c4d63ca1566d77ec5c4d8334624a87158489558f6fb63c3c7e8fb41,
  0xec1cc8b50a942968e7b7e85299afd41d4f13f7d9ae6f2626b8d758a3c295af2f14d7d90b25a99cc459916b152a545592f1232759a262ac7206839079e91b9684,
  0x2763e1fa5fa5a8e06d7085a551b4fd036b9527d93f40d339482cec299c1c41c99a3d2a54c9c699533f9c85294238b5cfb0a583c9c49df6a9a88a122c3793247b,
  0x23ea14b62a05d9689fa9f2d9ca536164451c9c4f723155043f62aa99589fd6d0b11f455fa3f63685a2d661dcfd4548a94b8d8ee52e52b314a4fd1f828958aa2c,
  0x22ac52cc
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 83
     (br 144
      (chk 9 5 3 3 6 18 (p512 [
  0x590a519e6c63ed1921e8c9360f29b4652f6318e2847918932d35289728cd36a8cb15258d192c2a2c9d4afb1125094b167278c883ace5e32d191e4bd4ac3d5f15,
  0x96578155723e9ecaf93927426329d17793a1e274fb34d722e49d156de3451955d0c55a126b89d9385c95687af4964c89d8d84b34d2a9b52c1454844a5cab2325,
  0xa1eb5d94af2b22b40caca1eb595ea8d2d67274e8d12e4fb0f23ed2f4d33d070bd84a7719079255191a67d17741cc6bdae8aa34cda2f5572723269a36af232852,
  0x6b3074a8d335d4332c8fa1e839729b23e59a5e47cc73dcdf3b2b2a1a1f090312564bac93b287596b8c727df65ac4b9524fb2cacad6b98392b142cb35d9e276ac,
  0xeb63ec47214af5999d1ef27838509f4ce9192f52f93c1daa3dcc74bc34a134d24ecf1ee558f284a5acb1562249b8f99e97bec4d92734eb2d72d63449ca66af4b,
  0x4649b095594858c8b2c647babb2d2630f4d8f410b194d8c6210a35c8ab65b54388de3ed125488913654c7c44cb
      ]) (by decide +kernel))
      (br 138
       (chk 9 5 2 2 5 18 (p512 [
  0xf56298bec7eaac33a6e1ebd08744d8a13e8fab32d28c5352d978c789c1c7d92f8bc3daa0d3a0b14d54c92a25d62115630fb51a269708a832c496a5e58c3d7aa9,
  0x88b1c1c5ad553ed25032976109b3e90a4aac4426c2a0cbe322552f282c50955898b190d54ba6e5a35c4a94140bf48da62c521233a069b558898a9a55022a7193,
  0x63062a95f62c5faafa1865b1455a8a4f996d52c4162837d9fa3ee62a593c5c8fa8ea1a4e8b92758c6720c971e4af1fab3409095055b35ec249cfd56c95589499,
  0x514d715e81b15021a67db14c78b1b1bf68e3ecfd06b2c5f669ce44a962255a7291f7312970352834d4a55d645298a98b2e1e294c50b1528fb3144e4bb4c8792f,
  0xa6a9634724e4d9aa4ce5307a6caca686ba952a2ae5e534d553c4264f070d769cbe5643d669f1622960e5363e1fab14a63226662c1d1f53e1e35e83032527e962,
  0x92a6284ab59af327528af34d79142a0af3497e8a4aa64bd3d839aea5a6b1c55aca18e57a94d5598272452ceb2a5356761fb199787dc64c59493b50cc7c643c98,
  0xcf0c5489fb0f0c535545939fa355298cabc265fa9714244ca37d92220f79162a4a7aaea531
       ]) (by decide +kernel))
       (br 152
        (chk 7 4 2 2 4 15 (p512 [
  0xb51c55a36bda4a074114a1966ba9606264fb63ca46384d98a429457a948c721e698d33ee77651aa7eca54d528fb44ca329263b545369293aa7432eaa5cb68f09,
  0xa4aacc75e9630f1f73b5750321e2454a40d632f46c2f5a2628c73791352996274c518aa52c5a71d28eada3a2cd1d1756
        ]) (by decide +kernel))
        (br 129
         (chk 8 3 2 2 5 15 (p512 [
  0xe52c9f4be2e29a598a4a834d25cba244a152c163eab085275666789ea9456696a7da4cf658a5628cf1fab5952cb31432d0a4a93a629bc93a9a629a64ea960b0f,
  0x767bc14bdac9021372f49c4296248b4c62a4e65a0e414f78ca854b0923e52a5e47cf72f66f3441ca94f647d36196b594acf26e3247da69712f65a124bd093f58,
  0xee225a68f94f19ed30d7a59a71d1a71fac92b26c97b2cc524e639ec679ee97d2cd317a65a24de31c1fa8559d2c9134c0d63dc758e52e374d2754b0518a5e899a,
  0x11d4a448962d333c679
         ]) (by decide +kernel))
         (br 139
          (chk 7 4 2 2 4 11 (p512 [
  0xb967295088ca52a134c59a0d62a510a4a9455e919c78712744f5f6b3097d2df62c65b5b0d2cbac87da3a58972246f2452754a9714b5d52d28d6346d1e8f95f47,
  0x255292c68d99c47b1c46c06b7abcbd0a120e338f15658d1b338fb2ac87a7495638bd43d5f5909d949194b6a22ad0f23287ca51d489a65e56356c7
          ]) (by decide +kernel))
          (br 149
           (chk 8 4 2 2 4 18 (p512 [
  0x756c3565b494a6d64cc629a64893b394a54a3ec6ab4c7d9a69b0d1698a550b1613070d58c98a5789f0d5a39c5a6354bd4158e1a68ca9547050b5d4a68b1dfb2f,
  0x664654aa6a8afb0fd8c859d64a584b2c3146f82c4d5f270bd4a54a2266a946cf2bc5eb5e13472f25993d9c849ebe9556c49d1ed3968d15dd279982152a54da72,
  0xac8d135e127ea3d4f27d8e5bdb131c6b9bc46e273926669a376b20a69c2481678d318ea9acc9d0c7848c77ec74a29196b99f3b5354a2cd4d2c212ab5a33054ed,
  0xcf1b2364651b52bf429b5f4b80712ccf2a4d7ed297534de4f96b1662cd4d
           ]) (by decide +kernel))
           (br 132
            (chk 8 4 2 1 5 14 (p512 [
  0x5dee44a6d020978ea5abeab28158af46789162a9a292254a36abecd135d8e464b11a23cd64beb544669268d343154d1ecb57a525510973195ebd15e87b156747,
  0x5f2752c44a144660a7ea5cdeb314a4761e0f65a11c7e9ed3b0ce9b4b8a543d0542959518d1674d72541a295a6a3a344d7544a8b546bc748f192ba35e3afd0b3a,
  0x2f878a112c817b89d4b8ab12c7da363ec839dc9c939029763883a954b0951e491639ef27196448817ba14528c53564eaf1aa82a5e9231c0f6a53549d6391b4ed,
  0xb125c879fa95535294749d31448897a74d325cb18e8f78290aa50fba6834c324169ad18e9637e91914a36c14fd4e8a514a7d9af054a8915450743daac70b3cf5
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 16 (p512 [
  0x79ae8f8ab7b8b9096d15e88297b494aacc1ec9b5ea3a9d4b850c6493beca89f6b093b50c4caca8e5e91d4b6a258c4bc9799d0a57a4eb350894a36af48d254afd,
  0x8d99d0a13e671f641abd7b4913a50a82688852550213abd10a813382f52b49579bd6628a5c9024284caf51da4905214e2d10f2699a2a48fa3892d1c4d34ab1c8,
  0x21432e1e8d99cf74085d204c5474bdaeb44578ada045d419560652ec1481103294a83f0f22ad0f2ea1c829dc2e8e24f12940ad6c70f7bdac661494a061e49d3b,
  0xd2425e63a7b51939ef19a68179665cb4417b1d3e5e93aa510243c816392d1a26b9c5412442549d63becde21e854b4af2750643da623c991f695156418c73ded6,
  0x287dac59a5b4913b24e83ce6a6a48b32246b98f59a89c45196642b457a6f1f6558912869cc9c978c793a371929285598ab2151b24ec7236b4aba9691b63a1e59,
  0x3464d52e58e12b27315663ecd716f58673270bb191f66b8d72e64e8cd4d3a18e5d4a4d53146a90f4b692629a2b31727d85c8faa1aea75522a4c526c5c96683af,
  0x2e399ec506a66920e17b3352d1ba498f5b2526391fa98c5a4b5c7b98e3452e2f4d144aac5e8a963941688c743da654e369525d6496967525192e93b1ed8a288d,
  0x22688d150aa44ecfb4c90f55a92c71438fa0e344bd5595b32e344b4a558e5ed4e821664a8faa9214bd11f59b16922ad511f63ee0e2bd51aeb1e721964da64579,
  0x18a68acc5795687a92518a36895334682bd18a59d49a08d12ce322f52e2f67295149a09
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 87
      (br 138
       (chk 9 3 2 2 5 16 (p512 [
  0xd1423c956a511e8b3548c9569f0a5559aaa92824f87d54a4e996594b43c21ac62a9aa638fb4089796ad531cfb50c9c6a897c1d021f4a550c64354a540aa56721,
  0x8250927a5aea504d59ed2452cc7b0aca3f6535d0cf93a5f2b8c8549fafb25263c3c5290f56daa8d8fb3f652a198acc63ab60ba26d34aa8c98f49d596696a5485,
  0x7db1d1b3f483b55412c2a0a645a9fb29508fb42cfd0633f57a6a8d550c9d2e32ccd52c69153ac97a564bd4ca548bcbc6798a7ea1729878fb28e0fec2bd56cb0a,
  0x2974142456682b0d244bd133568284cfc40a332b938246b2fb47c505f749103398b8879ab0750d1f98af46288bd6c949524cd05f62946294a859e46591283488,
  0x14aaa59652c3c9291ed9f19d4241d0f4a662a5628a4a94952a47da7243daa3ee52c540c5c1559aac8b1154fd5282ab34a54c858a26a594952c71138790f3ee0e,
  0xe41d8a94a5e6784ba0e94a85f614a6ac9c9fa67074f88cb2c4664e839a6285f76154cac2a9fa12aa54f95216252c9c7da1efd14a9f22c264a5669625050f4b4a,
  0x224d50776ab1462902a108183887956cb21e7db16c632e9b292b2a6a0
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 16 (p512 [
  0x1c5ebed0249d0f56d0b378f7a3c656641c9522c8389d254deb31ee4bd199390f41d47ae899c9cf720a8cd7493d26a2912b227e0e45a8420e69d957a94cc58b09,
  0x52913694fc44a7e52a7e4e83cad965e897a049fca4908a14b4b59390b87a548918e8790f8594d4ecb098f0b60e4efb25ab79ef0707bd2d22508f7939274bc7bc,
  0x4a91925e8cd346f9dc844a8ee45a52b165c140e682932cd1d4e2529a61949134c69c8425ca593a0f2b4a8c7242d324434d4a94cad3e2548c9073193c7b27e1aa,
  0x4a919aac9430759c844aac54a564879aa7ba842a452a7225a864e97cac4be4e8c86f2953e4584ad129d3547d5490743d430c64c9335053928555ac8ab1f54b27,
  0x539939bed73f23689ab22453f9ca3242d332536b83a5f2b62820d3abd3dc7722c9f2a4464953c98a2249d41acc66a4e10c18891c0955f649d3f4bd8aa112746,
  0xa483a4f59349278c8153412ea440ac972e932a116b10e6f12ce226543214a92997bed66584389221534154491a4acc50a0eb0a4e505510ee28a84878d583855d,
  0x3c9d885c1eb32b12b38c852a1bcb54f8890cd29a32be8fa9d0772ea55525ac8b42c94a432f2564bd4f858459bc9154a54859ef1923e4864e11243b355224f214,
  0xcc89894bdd47658a94b9f66391d5e84392e56ea663c74679eebd15d25d2fbead72959c64698cb14189cfc58a3aa5099a0a3ab393a5e1670b63cac93a325590b3,
  0x8ea1e205617da26bd1629894a4c652c7091b0a6218a77194955e82504a794c91b4bd0b9483ca946f14f5e94a94a5429cbe1e27687ca51d5085661f29474bd4ba,
  0x7d9954f10fa3c4c53d8b1b18a65b1e252cba390f2529513a5dd2947502c50d38e8fb94a854a29414a9540922504a12536154b2d2f17262
       ]) (by decide +kernel))
      )
      (br 138
       (br 144
        (chk 9 3 2 2 5 16 (p512 [
  0x2a1d4956baaad3b6d3434d0f1f5723351e34d0f4f4cd63ac420e6bd8cd333251a6c641f5965cb554a33c939370f2ac336b2a09569ebec9e96a31c7752acd32a1,
  0x812c52f272d643e8eadc66c6b30ad956fb32d9a4650f0fa28ab2cb12e8ca26b96a92a2e4c75d4cd17521e8fb4cfa66db4551f647eb22acc7288d718e6b945591,
  0x2c6c28f0d355a55ae9b2b22170f5e98e25c41cd74ba6d432823ed0f40aa67e2eb4143c2d502a9113879ae9b10fa3c651643c839f75f0b522502a950c4f99e1ae,
  0x902790b9a6c654a55439464478ab4fdae40ad4a558885a3cab4ca54a090f3ec810c54a588d346469a7ecf0672c52e6790218c3c45a7d7a0ab529630f33d19658,
  0x740b56823329f93f25a94358c4a68b6d353d096810f23152a826d5aae44088f25cab0de9f5e96a11ea565a2434d19519560ba9f42cab6b840ae4cb10f1557255,
  0x163a944faea93952cb0fb85a0689a1e1054a1a7a50aa7da94d521669aab0f3c91315252b4c23e0e87d8c588810c69a0c5aa7d8c945564548ee83a04409bd3d10,
  0x8f0a923d2e514c74faf49f9192d4b110345478d322c3
        ]) (by decide +kernel))
        (br 139
         (chk 8 4 2 2 4 15 (p512 [
  0x79227eb2cb15293f0b14f52b0f1029f10b6696a69c1cac932cb25e4ac9c1a6952c55b16211f0b34d654a52aad8e5f6659faa550850b4ccb56d5f1fa69a7e3e97,
  0x350a454a166bd0d3509063ecd333a0642cfb87a96629f0be479a69f8d32a49eb54b5838fd24f2d58c5e9329112ab12a454c1d661129908b2a49587d1d9625a8,
  0xb3559724fcd34ac3c41e8294941a2a4e2d5ae18aa132c9112a62966bd53462a0e3ed0f94a06b216afb43c09a3a954c5336b243cfd314d3949499ca8444893935,
  0x815296a62a8c295f6a0962a117a6291b28d4b2d47b5c5e92b5bd4f4fd4740da696842d4ad32ce0e514d37d85888559835c9c58c2d42162fd41bed1ec728e598,
  0x40c439561629524422e7e2fd1d7a2e48fa849129e83a067dcc42facb39528acad49896a7da9451ac65242c5f252338beb527afb4092708b3ee36ab1f6a5
         ]) (by decide +kernel))
         (br 99
          (chk 9 4 2 2 4 17 (p512 [
  0x9d0440aa53bad94719d0b20e8b8782f9533f43d566b90f12a55c9cad9564aaa4a78a54a95d97c1c50b5e5a12e54b54b1214408b14287d3f4ab45a942ea4632b3,
  0xfd495893f49d561fa9e90b144812c4fabd6b837aa681b4c5193e8b29a85c6c2a4a73f5cd045064e42d47989270a566a7b3f4268a154cf2a4529fb1b4250b4a88,
  0x4f8a4a56d346d4a42d62fb12a53c27e17495b53952cb6b22548f0ba4aa4455952812aa50a7a52d3d8ca969a2842c5a654897284fa7ea9652d70cdada329487ec,
  0x1477d90387ce47d9423ed795e8d319d1b44d6331ac91934c8c9199eab2a52b2fba68814fc85a94a6c1d1394ae4979810a33125eb15e9fa25d3127298a94fd156,
  0x30b56eb2a6a5c20e93d652a9f2c3192b641d4d334852b6b2a9a8ca5d4a7eac441eb68caa48784ca5513529ab290ce4a54d9fa4eab1f648ac25747dd1c87588a1,
  0x42d5b14d156b295095a1
          ]) (by decide +kernel))
          (br 79
           (chk 8 3 2 1 4 14 (p512 [
  0xd0e65050299838b0cf52f6b8acbec83a074d4bd4b1f08fc0d2e7d97a32cbd17a529029b46440d4921ec696a7ea9838b960531938b526ccf4642a72da4c9d670f,
  0xcc5ca8c6a9ce0e4ac12a73a4d64a0a626f6b9094646b92e91153839ae59a853152c9c8c94140d534660e4a4b32f5ae23269b5d0795cbc25df62cd030a94b96ab,
  0x3d3345aa8e0e6f1229889528d3d2467e244a11430383a94233034fccd28e0e22c5aa8c8c90a519f6a56ba047d90332cfb549a62b73314666aa50b83a5c3353d4,
  0x8b9ec1c4892a98b5c7e8fb83d643f4915e850a83
           ]) (by decide +kernel))
           (br 75
            (chk 8 3 2 1 4 16 (p512 [
  0x3a165ea3241d1944d37478789fc1e06282a987dd0706572930b153a3a170f06f4bd7ad793808f4da25f66596a54c9c93952a9b3665c3c5ab5c87c0c6bbf63eb3,
  0x9a41e5f6195aa49da52998479419fd6d2b4ce0e9799e41d3f2ad196595913199c1d19879410a55cb4e3f030379024a95c94a8296aa60e7e89fbf50ba583ecb98,
  0x9f85aac561958d3122ab96a542d6c25c9227d6baf444d7216b0744c7d92d5060ecb1135e9623ee52d720e33e52a10b92866289c3e7e252a10cf85a7e948cf4fe,
  0xb10737d9273ed3f34c5893951d045052f69a1731838fd42c458ce9b878893ed1333c738f8b0d948c9a74d504b2a833f216898f32b02f42d1ea199e8f8a6d0d41,
  0x534752165b5391fa91205ae204914b60ea50fb2e90b5a9fa
            ]) (by decide +kernel))
            (chk 9 3 2 2 5 19 (p512 [
  0xbc0d2d3ed671f0b340e32319a6509535ad8a18abd23eb317a59a94812f6b5a2d360ce4652da4a06b308cb2cbd2ce0e8b0fb5fd0f3f1479f9662cccb45a6d9f0f,
  0x1869966fb41c9dc0c62875518fb40d62d754a1c56ca0b5ccf699562b67dc1d132ac98b142d53696956d75e8b53ed131f6cb27ea117a2f4b16994255a5ad75486,
  0x69b5d07264144b169a6ca798aa32f6244b195a5e34e7eab5e89b2266f28c69cbc28546cf5493f33d67270b56b840b5d1683a4e41c991666b9bc1af4f8c956818,
  0x226cf5dca5a8e58869ac5135eb5e833f0d383a6233c2944dac5ae67b4e562d52b2cc4a5a6968d33f682d71facf9f895972d381cbc34d091a68cd354a34d620e6,
  0x9c0d632b6bd3c35d5246d6633c58b5cb32457a34c698cecf6a8d354d1b1a6a9a36bd1f667b567628c6b9f669d2e524f434d1f0740ca5ca47dc269a2d4a340cd3,
  0x31ae35e1633d9fa6cad7a1f71335d674713b047ccda65aaf4b3838b534c5a89b69c6c5accc5654d528b12544b51999c1c4abf57a04f37c6d6749103aca962966,
  0x12b2662a458a5b334ac95b4d164656651b3c858d399a2616a95c0ebe59aee8f19e6b88f33ede29acf5488f0d3b7a5433cfb8da0e46666b92bec510744d9f5
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 140
        (br 79
         (chk 8 5 2 2 4 17 (p512 [
  0x896b1d05d5c93656d66d540c24408575ac4a5028bbdccf5997729e979ee878838ea041796645dee99a854a45cf70d740b3c33cf76ba9493a2ecb0ab7bacd2efd,
  0xd12e69a46d0f4749ececdebdb58cb0b37b98e97a0e8792b698bd4bb4495a8450c744b966629271a4f7828a1624c78ea454a47497a661c61e639bca56a8c1a564,
  0x973496d49d3b46e425f497a4f2b508b3584c70f749e7a5ec6c1bd8a9d1aec8ac268a862765259df522a50915ea0a17244af52e315055989daf472108b5276a98,
  0x68942514a448572509a265a5c7ba2483acc8e8a64f4bd25ca94292a214
         ]) (by decide +kernel))
         (br 75
          (chk 9 4 2 2 5 18 (p512 [
  0x719ef719668a0f0f8ea94688cb346668197d18f4732cf77ea1f2923a11f07b5883af51d20e41e4287b2c6390742e1eb384b542e4d18e97ac7887b2cfb52a8f17,
  0xa26bb1c99a4e7b8ce3a9624853b078290713ab9172b50b9284ba23cfa2a53a5258e4852783c169a1727daf4b1196fd878d135c99a12cf07520c7d2459f272130,
  0x87905be9bc43ccb7ea053b1d1026b8d7515622063a1f4a919e549a4bd07db0aa65fe0e5d82ad44b54368962172b17e850a42cf2c449d9e8f1eeab17258a747d9,
  0x338d1174899685c976861445892741d3b6b82d3493a1e23e8696a042ce86548a1b44a158833e4e7b9be0b411725887ed04d11ee4495b5a5fa815e90f10962ebe,
  0x855b5ca9a5eb39695331e8619e214de59b445c966917eaf41af2767a0e2c35f24ecf19eaa8bd13a3a99f0a2f49d142513e89d54df4df050de4ec5268eb4aa3b1,
  0x19eced1c85
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 16 (p512 [
  0x441f65e67ac53b21828832ac4e967610f7b4c747d8b333dae2cd2a629ee910b344d8e47ac423cc70f4a2b08c75883d2ce5235d0f23c63967294088f4aa85faa5,
  0x94b44510cec550dae9105a616061458563839a4f1d23a2ecf5a21752a3ea843dd7a1672f2976d6ba763dc41e66bd53454d1e55ac2a1d464e49d3b19e6ba36639,
  0x42af4c71163dcc7428694acf454c744287935cb5152853e88510ad141c47a3668d467a2cccb5fc63aa53ab118e5590747a867b9273dc7bc1d663458a12f4acce,
  0x344ca598b32f441d6a4b5aa8b1f65a9626aa74a31a2916785113ab3284d163897d6cb310749d1e284b15c8f7a29aacf2b69d8a12749168b1e3a1a4850a3348d7,
  0x226c39a0dfb27142296b56ba8d9f6b24e53468d7527968b941cc76a89592a688d75acb56218b5caa6bd356863442c50669af4639a2a4d05fa94d1c49e9a6aa06,
  0x31eeafa24ba2669dc1cb38486bd3dfa20b3310e2530757e668dab634e86f713384a0f0f23606f26e37057b90283d3c47966afa9a52d1341cd13785e9aa9d2d61,
  0x5cd15e887a86b58e865a749b6a89b3452d2244e946d5476fa23a4ab1c8f35c87a5f292b627652cf1ef8f7ea04a78d13dd214ce0e53cf7448bd484a914f3791eb,
  0x2ea54c53e89d315530516684884a75a24152217259c858534451a44584d11a30983d9472bd16140d429092184b542cca967d04244d120e7582ca48184dc1cc73,
  0x1b119efd0a24f5a290961484d0a570a18e81acc
          ]) (by decide +kernel))
         )
        )
        (br 144
         (br 130
          (br 82
           (chk 9 4 2 2 5 17 (p512 [
  0xb1672d688b13e8530a69f3dd120ee678ea399629746c68966c74aaa443cf7107275caa61a64bae5a24fdf60fa6897ab92169d26dae045b463e5ca16d72855743,
  0x2463b44a155c9c56d1f9fa4e8799b1f48384c471ed2d43ea65847b2c4894e8b30d2bd5c8f735cfb8d8f735cd15581ed2eab2c4b94aa6c11c7b348699746d18ea,
  0x2a4cd3f2172f9590744b4c545ae8f996598bd2d4cd28ec20c6699f484af5722172b5447727e97c1c2b33b4e61699257336390b256d312ba58f6b9212894e8b92,
  0x966992e5162f52b1854e4ee95a0e39172634b92d1f5469510331c9728d1e3443caf435eb29da757235c23e974e5af073e8c5cb5591464bc7c5312e9cab3073ed,
  0x564998e53929a8fa36a8a5a41e676d073276a4dbd2d9790799a1f991ae35d8e87d2c5592f4ecfa3dd074487d5caf49da0699cac41cfb398ab18e6b9668f0c783
           ]) (by decide +kernel))
           (chk 9 3 2 2 5 18 (p512 [
  0x32dea9981a096d34cbbaaab1abacf526669511b2e5af3b8f95b0978fa1e3ec7735cd1beaa6b914d87aac95b547ba4e2a655c9d967d8cf6b8b1c7d0faf92e8759,
  0xaa958be99b6f9dd34556c67ba76a6a9617682b3938658cb838d39ca9b2752e1e2176f58d5319a33ccec1ea63ecb6b136f606b7410cd68844aa4d115696a6d973,
  0x7d90731ca968b343de12cb0c72cda265cecdf6b2be9d93e68a36598a934c6897a34cbbe6d7333839552db4154468865c1d2b3454bce8cb3452a4e55152daecf2,
  0xb45095c90f33454e8618e832719ea9658d11a2c79d92b3ec2cc599a4598d365839a209d26e0e68ae4b50fb509a2a909b4ae0eb34aa063ed57270c741c56ca2a1,
  0x56d96a72d71722e51b6b98f3b2c20fb42cfab32e60e42d3954d4b4edaf2715255893aa4ab6891f50c5052b3dd2e67a064fccf4e58f275989599d54e8299c1c51,
  0xd53ecc734cd1051a6a9213a50c2
           ]) (by decide +kernel))
          )
          (chk 7 4 2 2 4 13 (p512 [
  0x5b44b95e92b5a8fb256a10f2bd08f5993e50a06b5938cf2ba57616a1cb44e8f668902509725592b0f4d92d2e45cad5a6a524e16a815c88390b87b2cb934d2ad5,
  0xda8685883a240ecb40d51242869df4eb59079bed95a22cc9b0f6519e4558794b5ae11e81598f52a34d0f59572bd19622d6a4a85a93e950857a9921e63a56a385,
  0x5346894355102596ab2d2964594d4aad43ed2d4
          ]) (by decide +kernel))
         )
         (br 139
          (chk 8 4 2 2 4 13 (p512 [
  0x125859c3ca12b25661e2393e4a542fb0fbaca3a89ae4ac90f8eb2c2b2b347da2509972d4083ed1ec732d1f43e8e205130add849d246b28eb2c7d99694a854a97,
  0x72b12267d8fb94a858e7ba94274a79a28511f3dd56419f63dc475a27920d0359598912847d922d31a65ecb4419430f52a7c2f4b97d9961325e91e8fb4423e1e9,
  0xae6d63c50561948c75897a1af29156bd10f55aa4509eeb136d1c8787dd0529638c7c79ae47c8f14f63c3cb08cafbacacc7d98a6988b3ed2d5091b4090f2ac1e5,
  0x6bbed2d43cf718e7d942479
          ]) (by decide +kernel))
          (br 160
           (br 126
            (chk 9 5 3 3 5 17 (p512 [
  0x12272b588cf19f1b18b0f21e8d996b11966bca5520cf4fca311ae646ec6d11aec55e9455261610b43da24fccf43d52991a2638d187a16b110b43da262af66347,
  0x6562164511552d09728ccabd21427ed73dd565cdf625cbd2ad3f2ccfb87a542c2fb35eda2533f8ea8427e1e21ef735e7ec540df45950f44e7e4fc43d9e44e7ed,
  0x899133ecb387af4de3dd4f0fb2ae92a9c4c3dd6768c3cad8ab1670f46e9243e062070f5cd4f3ec87cc4972ea6443da31dac89fa1ec72a6474f72e82eb44cb4ad,
  0x2a2add4ed243ca9a647bac4638d356e06a992c879bc97af66359081a26ab3ed66878d12f47da64da5852e2ac55b14d30e6a11962ad42628a159ca4689f60f32d,
  0xe4f94749d08b322646cd32ae92f72ce89cbeb64b55124f5362c93d8465889a4ed154d4b53c9532d670f2b67b99f1bbb8a7e2c49d5185dbd450cf829a65592f03,
  0xe53e52adcc418ed1828689af5b27d7749d83102cf8d8a7b2cfb87cfc93a5e2cccb818a92f48da06a631d1b11b549bc5ea0692545051666bc0c5be1f5317a688d,
  0x414cf22616655c6d134b692f71f6a19993dd2ebb8d74b59f273028e854962d167c3c35e36a28d
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 16 (p512 [
  0x8da281d4cc094b5d5668395396d261e24e54acc2ce0e6ba84175665e90735d42952262a47d2457a1072cca942d225d1d52ab912712750945662652a3ab458f59,
  0xcf8db45ee42d1f12268da412b0334616a1936cf09b5e8955092249da2b36b8274a95c9662e5a24acd15dd7b273dc7bd260e2e56106fb3a96a7c0c1e5635c883d,
  0xaa95599a6b90fb1a2b337a1e89a0ea96392b20695859a54d712a6bae5039398c44a567d82998c3baf60ea91565cb4d2e5d2ce345631a26f9382b71f81b2cbd0,
  0x41d8ea92066b9662e4d12ada63ecd52cc41344d74d8d7628c554af42e57a689665250311659a0663345ee4b468c9c819ee275162ae4eb36b823e16b334cbd216,
  0x867a25a27b8b381cfc8395f2ded753c5ab3e4e35e0633e7f2b04ab54793464e27572518d355b1c6890744d273eccd6791d58d1349cfb13a33c1d2e2e4cd254d5,
  0x14b23a288b32e485336a6b3b4409d25616b36b9a2559a70312d83
            ]) (by decide +kernel))
           )
           (br 152
            (chk 8 5 3 3 5 16 (p512 [
  0x8df46512e51e1eb31325292a83b1daa296b332c1c56656d0b2eb475e947335636596863a1eb14a483a92d534c2e4d115ba9a076d28af452a925897aa9cb69b09,
  0x3d8e32d1f31e8f291665eaa69dcb431ea68daaa0b9bec9c2e4a29b24e97a8ed318e8dc3c51dae87d0d7a18efb32c13e67879aec514b52b62cd94843d0720ec52,
  0x537d84bb44c769ac4b58c78189731c4b3dc5d558d19787ba9e63ae4c55285284fc6cc721ca3a7abe8fa5ed73dda71d09b4b98a294d77d89fb5da62c2fb4bd0f5,
  0xa8c4d0f0a498eb987d1d1b2368789743cab8192f3ed6643cfb1f47d9058ea50f76889b979a55568e237
            ]) (by decide +kernel))
            (br 148
             (br 163
              (chk 5 3 2 2 1 9 0x1aec519ea58d169cac0ce87a6d6668a973f1a6c702861e8dbed8e1cc63c3d52fd (by decide +kernel))
              (br 190
               (chk 8 4 3 2 4 17 (p512 [
  0x59f9070d1839ae6f1a687a958b0920620ab34da9e52c52a3b494e431ee631e9f81508fb40cc7588cb35c8189d314fb3393bacacc9fa1ea7b1c9f96987aa6c2fd,
  0x7a6d275a6b6907628a123a9db46bb5913f4cd4b4316352b1a27e955b4c536859ad4c5122879635d5b702c88644dea14eaa4a589da5f0520ed35289b35d075a90,
  0xa22ba9eb452212f8190799c2d4240d072cd8a47c81cbd0f4cd3911e489064ab4c556da9b20e59b14c61f66ba456d40c83a1ec51a24ab4c50a6d3ea512a68a922,
  0x1956d314913444e85998f0b3154225d22475a27530211cfa4a81be166d4f459db5
               ]) (by decide +kernel))
               (chk 9 4 2 2 4 17 (p512 [
  0x3cfb63d86b21af034ac314e2a494a5adad14b85c889db4d442ccea31d0f408c74ac659aeb352a84409562ac9fb5d8e426560a14e54a38c150f2775959d8742fd,
  0x2c2435cf750aa2152971ae8faccea40ca9544d218a1d542d7256fb1036b9ee7dc7d4a4ad1f40903314fb8790543cb14bca79f6c7166629f7492968790f819525,
  0x6693d4cd8f0fac92f47499c3c95b4c7ba1e559a69b1458594b698689b49dd0ae4336166aa5499a9a34482a452b859f620ed13eda6a11ee9fd0c5093e7d8eec55,
  0xa0695a7c479ae3351b4e53e35e064ba6c81a0e87b1542a512a639a2256a12556a3dcc755862cfd6627ad0ac2a8ad49b408b30c569cbd072c4cc8d77b92ab509b,
  0x741c2c54906a1acc27d3a83a1ec50b32168f36a552223ca926ca30da9ed2c47a55621ee631ae1348567c74cd0cf43c8f4752295b1c459f499a0695a5c3ecb348,
  0x35a2971ae8193d878c7a8accdf590d2ac9523389b3193b33e3a6691d34d3e3351f4754327ebb99f6bb188b2146baac62952835995950cc54767a1dc6ba0e3b8d,
  0xd4d53ed8ea9206688a934cf643d1e1ec8fa06b341dae1670f53ca933d8e2970f1a2f72871f4b90b4acd12b64aaa46392b54a065192b5a9a2cf21e819ee8fa563,
  0x12ac734434d2e62aac35cc581ad485a0662acc8796753d9e32cd17b8689
               ]) (by decide +kernel))
              )
             )
             (br 156
              (chk 9 5 3 3 5 15 (p512 [
  0x5e0652c526172b638638c73793e2b40c63a067317995a06974aa95422967d3f4fb2845c91e4b942c722ca5942678b565c0c65aa42fa1e658970747d47a556305,
  0x9f9667bc0891b08ad967030fb67a06914fed66f24e7b89712b4b6b98a1af2757459c0d8f5919e4b60e41d851335d6b867c9d3fb5cac0c51b2ad662ad532365cb,
  0x99ac2cac37c0eb36120e7b8aea75496b87733cc51ac6396662c1c6bc4c839f7814a9071676144a9522314fb27e6507523ca287a44d084bacc91288c1cfd07103,
  0xf2753ccd6165642e0759b093b564c524efb2df070a68394940c9b2acde9fb5cad9ae5e98a81927314d7b5d4419ed72e4559726fb592741d0f4f441c4b60f3d5e,
  0x96223e4eb5d034b99e16281c767ed317a87a1643eb32d1f662a7e314ba1665eb1cc523703ac8b2b0a2cc5aa5cfa96820daeaf98a7d9a4df6b20e63a7a13d8399,
  0x34563592b2529421629731e064fc3452e4fa6d571d27e67943470a14ed5958bec50
              ]) (by decide +kernel))
              (br 142
               (chk 9 5 3 3 5 19 (p512 [
  0x1e7b498187bc1c9fd2d1321231572cb2a6bd8cf68a2665a6e5e3f4346d73f53423f3f6898a7b96749d2f13f7ba4e5292e9b7ed2463c247e87bdf69284b2d570f,
  0xf450a9559a88a12c462943316574b17258902cb34c5097b0784ad48d96b2367ecfd53a890929284cfd4350867e14a8ad68fcfc596133d688cb314fd4fd070b93,
  0x2754393a5cbd9ee4f93ab49fa2ecfdae29ad733c5497a68a9440dae564a53ddfb498f8549a351068d657a6a8d1314a2d554b0983b4c3df02959628d8ad9aeb32,
  0x588ab23c55a6c3458ea12e468a924e97284ac52e28689a3e83b447bb1489aac63a0f493170948a944249d47868a8646e92b49497ea95092665f45ec265e1bca5,
  0x1726388b1b51e41d1233cd7418a331c995588d97209a36d250ad711e45972cf2da9f21684a4ea8adac7508cb5e44d99619d4368d44a95a428dae8398ea195349,
  0x5d4251922689728494463a0e314a9166aba4a12992edac838a917ad12e4c5998689972717a688d162d45491ae35ea695a9249c6aa5cde9b9e8a699f274ce8759,
  0x68e040e46a98a48e054268d256920e6b9334f441cd7c1d2465c246ba0f2b509072e52235cc7688a1a85512e48387bb2cc53
               ]) (by decide +kernel))
               (br 166
                (chk 9 5 3 3 6 17 (p512 [
  0x55274eda75d1ee858a5335a235c891aed12c57b2d20e58867a16fb599970f4d8f73343453aa29056b94987acc698acda4b54b5ae87af47d83bb5d7a6ab1e8709,
  0x66b453335e0b0304b689f6bd14282d74b48d12960a6b4bd5acfea249c4bdae4bd966f1eea514735ccf4b946fb17a6888f07a5aaf47ed31ae9da5e28df614abd3,
  0x5c88f28e93b5c9f68b4c24572688c0d24d159c2d7a142a99730717a82e0482b4465927c28bd415a30b0fb35cd15ea0ad312e3d9226996aa55888125ea99a6d10,
  0x32cfbac816afb205665cd85aa284d11a2055292f355670b935d8e81845996319724ac15a24f292818b3688cb6aa4616564fb2d4d56984a9723ecd740d84d1156,
  0x89ea5ea1658a5665ae107939aea52c5590a59ea671b14aab688f742d0743d33127d0cbd8e52c559ae5883cc7d0752c9e7f513023446896a1ae71379a6d627ad7,
  0xb2a4b90a2aae056918e62cb5a212ed343d531445bd333353f1560e87b1c42d8eb3c6c236d73ef12ab1596898aa948a946690b34d1b31e9e40d1b9d8c754ac47b,
  0x9a25114f18a91c09a36b27a67a566391f5bcc733c7b9a74f9993d8793b1ee83ccc48c3eba2670b23ca7adeb1d8431ccd548a2d196d6459896c2d1b50cc59592,
  0x4b4244d7c
                ]) (by decide +kernel))
                (br 106
                 (chk 7 4 2 2 4 11 (p512 [
  0x75f7515997231cf743c5998e43d2a81c9c4ba6ca3a0e6585a97afb32eb35140887ae49d20a2e90269a7c62a8c62a9441c82ae57a55a6c314b9ae8c55ed452309,
  0x25b073ecc513b66ab24cd2f19a7b4f7023359196a849695641c81d757262a445498a31d56ad8c518b0320ec7acd447b98118a839bcaea0e62d1c5
                 ]) (by decide +kernel))
                 (br 178
                  (chk 9 4 2 2 5 16 (p512 [
  0x1c16b231caa94a679594b4b93ee5efd2d505588c740cd70d7a1a675921e7e9727d9ae82c2c848699ae7dc26b289a0b2f27e33a869694a314d33ecb584d1d7b51,
  0xa2cd12a688d12e43abd41562334fd0da2cd597e9594aaea5a895d659b051594fc629be0a4fcf7216d3689052a4e2bd2c6c34909fb1d03a99ae334fd19e2ae66a,
  0x1c42ca923cb1a7eab18a7dc6e0a2ac9931443d5663972fd050ed6912eb342ecf42b291555724fd5635d0b41da609b4baac7387af45e90f315a6a568851ce24bd,
  0xb11a248a0e6288784ecb4a59d6b2b0b44b55e87525469955acb44c0b1a344052457ad70d12f702b9588c734448af443e4ea1ac4554b168a56638b12f6f32d59d,
  0x7592b68396635d7b5bcadcb54bb58d72e4c52cefb615e8f73f45980168af54a2f5329113a5e96a488b934495528cb344911faa19a76b1fa3f5f66996aa59da0a,
  0x5ac8c72cd32a11f66596a6293b50c7568a944fefa43c852169d15669b493b414628d3699e9334fd4bb09434eeb296af468959284b92149d5596611e1be5e2767,
  0x12d2e44fd3a62a5425d2a314cf44b445bcaedaf0213b9693a7
                  ]) (by decide +kernel))
                  (br 172
                   (chk 9 5 3 3 4 18 (p512 [
  0x1acc42cab525a22cc66a0ad141d8e0e32fbe8a1a0ed13eca3ac6a75d84969296a3d4ca525f5d1a21435de5ed15e96b0912e25d7a65c142acc732e0a97c0ea30f,
  0xa26597f55cb44a9325290769abf3d30b43829622c42873d286a4aa6cd41d4a25c4b956aab3562d1286bd12fa9896cbe9285953a5868c9c93b3d07a3953524cba,
  0x93d0e0a52cae8c7294cf5eb4c5ead4344c5b49f6fd97844cab4cd8e49d33a9c165a2f4c517ad317ab53f68f51147688b36054a19ea7b45070a510b5297a9114d,
  0xd8aa51a63ed42899aec718e678a4bdcc7968f733e96b3a3c245a9f60a5245ae65aa7030d38db44665a27baac35d076651b93ab689aa6c716341ea663ccd4b0cf,
  0xe93d4c294ab42ca1688cd58d746296695bec4f9fa20e55b457a3f562d31535097a2f42158ad65e19a69b4433da27d98a28ab1b4c7bcb54badaf420e9733da234,
  0x7da45aa962751b31c6bd2e0a9db3c828c7528cb196a5cad9e14ad132eee9f0cf58e7a52e16a1a762de67a3d8eb39392757493bee0e18e59956a515662af42c5a,
  0x56698d39e91b96b5c8da3e6b95612d66f71aec7a785bd5b63cad1f069a95532e5a265cce0f052c489a6635cc7b489da932d34d0567a8618f434ed3e12e344d74,
  0x11b2372d34cbe91f969a6c0a943466696a3619f1b2cd036b94332c55a5c63a36cf0d74f636a1acdee2ea46e
                   ]) (by decide +kernel))
                   (chk 9 4 3 2 7 16 (p512 [
  0x19274254f21687c4d8e2ccf740c0cf7768b1d572fd093d4fc9d1ef1b2968d91f6f1ae2066bdfd225eb1c6ba069993352e4e31cfb35e7e31d038795b83d4ed751,
  0x8ea958d247b8cf12e93a3d2f2ada224ecf27d5f3dd965255f0bd55c7c59c6dae49ca4a36d753d8e142969276b966c71a259a3e0e40c89b5ca4cb53307bacec28,
  0x4acb31fa2a9a662a44d12964be1e1ce362854f58e5a3952e248592210743e16c735c85a5d4a99b08c74cd0f1b416da73d0976b936599a231cda3ecb48db342cd,
  0xa454a4b50931d4f18e95a7e52b5d0317b31d1f3df0a2d47d23f6b23e84a96ba2946f0e6713457b3b25a10943e1659d754b2f1fa9692d3f6fa15625efa915e88f,
  0xbb1a5c4b9569d8a27511b23e8dc0dae878d12172b6392d43e0e1f6c7179958f64de04d14ba8421659b4496a1ea16386be24991cc9de063635ca11ae8fa1f2f55,
  0xb5a35327e145a23de364c92b27e9597afd2a58e17a4c92efd31543a98d141c89952c718a54c6e765db584a972559a6c727a8da5ad70b9ae99a96c1c41c3690b6,
  0x8522a52126847e9523e9ef02144c51097e9d49dd55a233c684c51cb444b99f814892b4fd5b1ef1b12a2897ac70977b9ae35e3608f28d2a752f58f3b19e8392b4,
  0xf3dcc72bb81076d113d557025118e7ba65423441b469688b9c0af35d1a32d27eced541ed8e879693aaaa955889e91b2acd2d1127598c77d96f3f50b898d14bd,
  0x344d77ba1e2cd53142fb3167e0842749b1c8d255d852217a4498ad10ca3638128a8430a62b4239b0a46fa6f0972ae4e21e9fd7d2f678b3175ee12e6d2e58e56d,
  0x2845c9a250b3c5ca245c9969719e50e1e50cfb9fd4c939ef3b25a9ea76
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
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_8 : ClosedState 218 (0x100000002001002000000000000000000000000, 0x2000000000000000804000115ffe000280000008000000000000000) :=
  (br 150
   (br 144
    (chk 5 3 1 1 3 8 0x1190393252acb0d7072a529a59dac6a8ffaea1e9b4aa7abd2e25e93258992224ea2cdaacd (by decide +kernel))
    (br 89
     (chk 9 3 2 2 6 18 (p512 [
  0x721f1f2563ec6592c514b49d7a4645554b4ebf5a27da2a47c4f99e8fb5c49e22d1958fd5344aa2ad7324d1a491f3dc7baaca4b250f6291556cf742cc54762f1b,
  0x5a3e31c256225654b3f525fa0a1639568ba94cd8ebdc8f9162f4d52c22adaaa51ab474461e23e7bd4c56e222a48b558f31715f2b8c91122cf743c87c546aa2b0,
  0x8e659a21c5ae1113b9a2c735d5242c858aabee2a8ca22c727ccf0c74254d7da3288abe4e35c88c9e9e3ed11153888d1849af2b42e8f4b10b83913162972853a5,
  0x564aca82565831bebf0b4f64e54c63a1687a3f13142b14f41af5f85a7b275291317b0b8ee6bc2c1f4d154eb22ad631f0c735d2a8c962a554bf444442e7295bf5,
  0xeaf8c83ee32af43ce2bd0cccfcc6878a741c7529441daaa11f55235d3631d152f4cd88c7447cd79faa643f4a6396b4455507d3467f59095aa6fb4aac4aacf672,
  0x7c2c9b4492b8c91915657a1f27574504c94ab3612d51439f843df64dcfe161566aa1237a5d0f93885c9d0f1366b89b42c93d1d2a68c26daa895f47d1322f0f20,
  0x2511938c98cb1c31d528c936ab05d294713288f2ad2a5241f562a0a22c712e4faae2a44493a16a5848b5a16c764b3483889a1cea4c8a3a3e45e1ea910e4799a8,
  0x10f54d1926cb687b548a13
     ]) (by decide +kernel))
     (br 132
      (chk 8 3 2 1 5 14 (p512 [
  0xba327d9a327115255ae62d1c99a8e93a76a7a5af44549563895c2d9611a85c4446a9a352859953db2b0aa529b556889f2227bb44bd4d88bb2ce21a287c458acd,
  0x546892a9b20ec50d7315236512262a2b410c187c9e7a28cab24e83b14adb5c8ba2225d2743d3aa78984454e83a4e7f8d36ba54899d453c556214d7fb5d570cf6,
  0x7649cd5b284c91a4e9e549a093b88941445074f8a5282610d669c9ca0c54c9a1f1119235caf8aa2c8c9565767a939ee9f8b95352da2c5097839f63ed4e1acd12,
  0x2757553454505faa109ec9dfad71966b945a09276aa0e54e2a29c2864efd274d56389d913113544ea8d3f2b055c4dab1704ea3464c8b4ed2e87a969588b4483a,
  0x1
      ]) (by decide +kernel))
      (br 142
       (chk 8 3 2 1 3 13 (p512 [
  0x352853aaeff4fcf7a58becfcd154e722a52b41c3fd4fa9c650f17a153139fa56ab888af29d1135c29d3288af48399a889ae9f17a8daa7398a90714b393562ec5,
  0x1265888bd304a18a852a2aa9658a32f55b15654bf5a3550973dd07226891c51954a2ed502a54b6bcadfa52d490f741e7687c454a25ca132e2a45daaa72b27b88,
  0x9d899fe838ff95aa48fc5c114bd8ca7e4450b22658a84bd8a93a31cc2a85fad71539fa368788983b44a5899d2dfeac8b29
       ]) (by decide +kernel))
       (br 98
        (chk 8 3 2 1 5 15 (p512 [
  0xb9fe88aac2fa9c6bcec89a930f5e91f35cff1223594683a32bd2225eaa68d9ab2b4f8a52f4c934c22a1cab93383883a2cd36bcf4839fe47d5685a8c8fb362f15,
  0x491744c53efa226f751d2b458f79dd4d0f24e8ba571b9c82a67e68c4d2ba58af4ad0f66c442acff4455e3fdae4fd1154d1b2228d9aa53aa6562a50747ca9c646,
  0x832b093a374b44dae87b44a0941899a6858be504d15085ea961e9909d2bc9f22ac63dc9f2f6fa8786f2f469899bfdaf3f20e53907ac8a77bc5caccac8da33135,
  0x3562687aaca1504c2936ada169f89b8991f69913536324fe1ebd28e85a7629449daf4ba68ff35e
        ]) (by decide +kernel))
        (br 94
         (chk 8 4 2 1 5 15 (p512 [
  0x852a4e89767a1e657eb443ed131ac9f35d1b4a9514ee56272b8a54bea568b97c4ce0ea3cec8b9a283c3e22354b1d0c609ab192c654d12a90954b9528cb5e2aa7,
  0x9188ac52a33e331322646c9f4a95b28f59889c42ad0f858ab46f0a46d1754d0f4654a2553d46d53aa8cf46cab89883b354b49e8a43ca391b6bd2c4c8c33949c1,
  0x4158e7a23683d8cff42d621169dd0d2742e2249d5346dfa95041996231910b4a87942c1bd47a09fe58eb2954662b4b10b5594a56d0b888971fa8a91a3daac42c,
  0x830f31113663c725e5
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 19 (p512 [
  0x3cac8f0a56a91ea9c5d9631c7b25c328c24caa4254ca21e654b88d26d1e25d3ea513f27d524da4e50d8f89d145861e12a9d8384e91e958995322eab95b2e22cd,
  0x4287c9d321524bcfc548d6539578511e49e7f452967b94f5516b51d1a4ba222368d4ae8b4132b44a1a16565754e52a2ac952b689906d55496225c8b2bcab10b8,
  0x9ee87a5daaa69aea154bf45157d37a1ea385d07d3799e87aa44ccc79fa4e87aaca7888cf0da2e95663cfc63cac9fa568f5891b33cf744d0b21e8f99ea92b3391,
  0x89c93e35a4f115354a4e94144d4229632d76387d99e7f9dd4f47c889627f9f41feab88a3ed70de53a1e8c8fa9fb1c4454b5052a2aa9da55963e94f2b0fb26c65,
  0x6438874fa9c22c8954a2ecb6ac545051157a8e9f92752c4ba971329b396b93925c58a23554ed9635d1b1196bd2c4ba3ea34f90f6152b1399f9475064ea122246,
  0x489528d8f114f8fb35c791f67d224a32be938d72c254c1c85a7c939a73d4a8ff4451b11a54a25464d8b91311909d0ea910e89aac0f48d63a8c464898daa922ac,
  0x9cb108d4648aa718753d114aae266561446ba7f8d350d279f959a4b5d8e1564ba547d4ac28eff4ad4946cc74a88fd6512d7548c70c128d8f0b32ca923639aa65,
  0x1434fe1655aa67da360fa69a55134
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 142
    (br 136
     (chk 9 3 2 2 4 20 (p512 [
  0x5aa86b4ad3f44c32cb92f5ab9f8d395a1ea911934d528799ad111b3350f44d568c9a634c9f21e69a648d7bcd6821fe7b8ff54d5615eff3dc7d46c64d34ae96c5,
  0xee8fd4eae23f39594f7998fd7f9394d56b5947fa37575361e34c8d43c8192b69a1e20f0f9faa4879a735232bdb48a51699fd653d173190ff46f027ec3c43e7b1,
  0x34d4e638c741d4611e7d55441a356289a95a22951f10f3dd062f52f192aaab5990705968a57196591943c688e25c90ea90a587a27439aa7452b34839ee8f8f71,
  0xccaab99719b48b93449dc647fc3eaa21e899ee43d97191fed3a586bcfd0f8d851b442e5ae659a3191967bc3c216328955a943167fa96eab28f78982d9cc85af4,
  0x67e9e483a8da234cd744d1943d159aaf48fa8695996689332c51329ea33dd721fa7ba9e99ae4d1224b3638c597c83d8c83b1d1e2c4793dc3460e59b1cff87853,
  0x89ae414b9ab45a62c61e2e632226b942a341638b87a268c91f4fc58952d3207196b8c5a37554550f598aea3
     ]) (by decide +kernel))
     (chk 9 4 2 2 4 17 (p512 [
  0x78a7505966b899bfda71f55847e1eaf3fc4ca726a843ae5a70708321c9f69a1f172568f90e4f857c4d0752e1e1e51355a9c5e93d0a37ea737942c8769b5d8b15,
  0xa7bd97b29e1e51a94d521c4288f20c8b5290e2354e5189ca956228c8d86d22cf25898ea550b5da62ae53c3cc71164e485529fa294792c5424fc9b2f68244b5c8,
  0xaf1bc5ea522ba6cd55c996354bd19e5ca94909755210a9c982459968d3f49497a45a6c25f327f9075794e1ad16a989883cfc32e063558240d62b98f8ff4e56b0,
  0x34494a3e7bc6566c514f232688d12851b7d196688d199bfc68d66aa12b55b5c89a1669a1ed19a9196a8689a6ff17cbd1eeb327e3d97a344bd899675962d0429d,
  0xad18984aeaeb144c58b44f78cb2c35c35d471943c4f952a78190315252da6a595823c8b3cb5c23c85288ff48c650f2268ca9d7a274990992f5ae539eda23dd13,
  0xe2974f27e361fe9598f714a6326849956487cd5a20ce7b98eb912bb896268c6626a704fcd5a252ae6a790f3dc63a065eb5c5eb4632b30417b9a24b8b13dd360e,
  0xcca4289d28eaa5ae5613252b1d035088d284996882acb94699d592f433ab2a550e6a103be98e0cf9b61428a35ff550c7676e247cf7c2a946157241ca632d710,
  0x17b3f4d4c718e518bda8a1e7bc64879fe3fe5623e95c64ea0b944eceab98f0f4ae6ad10c74
     ]) (by decide +kernel))
    )
    (br 98
     (br 138
      (chk 9 4 2 2 5 21 (p512 [
  0x32f253b545793553a172f5ea2f0f23e41c88a0f3d649294f45851e3f6527908f3555e838786744556464832bd3eb30469329f8f847abd1341c2a4b383ca61ecd,
  0x852b32626af11a8f8d335ca14d552648d30525568b2551ad726b1f8b90b8ca1c648a713653a7ca99a864c0c5ccf60e355038f8ff4d6260f2b93fca1d2c5391f1,
  0x8fa571741d469f11f285a620ed326b199e907464a723e8ccac3263f3525683c5d463f483a32bd1072ec5cf249e9649c5b6168c993071a67f9fb1f978a926b192,
  0x678ca9703232bd9a855b4d032f62e1a63ed74fd2f552a72069a956132d3464914a88b47c429164aa3ed31ad071ae3fcd78da4f199791b0a94ad5652a32d711a,
  0x49b5e8a526ca7c66061e56d2d685a5440d7b19838bd7f94541d92045d0556d741e2e8f0c94a60635c8c9294460763428ac8fa69a4e952f5464ec326330348911,
  0x6b2427b1755953414a91932446aac91284f21933f8983319c198cf3f23f1b97a2c5599222cab2867a46cd319e5e9b1924660629455a362e46552a314a1448ca9,
  0x77284890de144e633a143b8de338e6959e41ec85117559524
      ]) (by decide +kernel))
      (br 154
       (chk 8 5 2 2 5 16 (p512 [
  0xdd1484a364ff2654e4e46d53410ce548b32a5928cd56262ac89a569d1b47faf45ec3c14eff42d138ca1294a5743a58d10a94fc7c688a98fe34294ab54c3d9b11,
  0xe89f1565c91746d4e23ea727f26850ba648314eaa47bc9d0e2e4a714ed3206c90a7c0e326999ca2c5c2e25ed3632aa992a911b8b8ab2347b9383b39953415188,
  0x8d947c68a926caf8fa7455e362968a0138daa89da9f1f87d35ee22cb1a7e6b1566b94ef71197b9a64fe4c1666bd5d1b8cc0c32cd7b190fab86b4acce43e86739,
  0x27d17294c99e93dc69415a4d55e85e5febea36bb190ff4a4d22bb7d3fc95a1e599425c63285126ead124e4249d50ce646d1643d19579853444654e4895e44df4,
  0xaf29c49e2e59b24a19124dc3c43d5ebd10333a868b8a1a2e9540d92142ab324ff08b27c894693a5ea6455d0aaea9775a0b5c8190a3553a
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 17 (p512 [
  0xe7e4fd432e4bec0e722accb4ce2f0f0ff43c599a2899f5438ca574b9e8af16654c7cd14ac5d67ea6a0f0f66883c3d4352c2ad2a1150f9cc5c9ca82a5cad9311,
  0xf747c7b9a245aad664ecd30ce539af1b20e8f9a256e2f335ec649597a54d171a25eb4c46e2e95aac235a28b90946da613f1755e4d0b4111b4289d92b19819074,
  0xd70ff559a634caba9b44579ae69cfc465fe6b9a72b43e824eca9c7d072373f20e35cac8190399ac65cd034a85f1164e906a534da21165793b171453f4c2d1558,
  0x2ca8cc0e8a1327ed050766c24275a281a56256af28f1321c34bdd06344d73dd034ac87698d147d3f8789d20cab0ab4ac8317e3287d348c92a87af48796699aa8,
  0xd1bcc959d0495a068b84aa64fd6b92f2bd0f8988543da3299e9474fd2f27f171a655bfc59b248c8f745d19a088bb4e52465935d141465fe85a523fe8e50e5f4b,
  0xe69a3249cab0f741284d39590f465a229d2712b8ca95663dcd734d3234e521a6265614895628659cad928cd94a3893b254728e8b27cbd8b84bd2ac927cbd958b,
  0x660652ca39aa0e634a44752a54a3553b19958a527a97c654b59ca4579ae2a47f952ab1b65642d1334d0f689190f689a36d72330f5e90f5ad5959d0417dae29e1,
  0xb8c4c49cafa68ffaa86769cbe3244d4b42d3b2272f23f4d23ed587af49993252d4a14a5ea5f0317a52c6e3f590d71a69f13a43d22a702dbfcd78c9d447d4a87a,
  0xf11934a9c23cd228906509190f2d769cac87d243592a24eff2bee251da621cb327cd39fa92d51469792f1a4d58d8ff29d27143a69aa95146a194e549ab4b155,
  0x1af1913f
       ]) (by decide +kernel))
      )
     )
     (br 102
      (br 136
       (chk 7 3 2 1 3 12 (p512 [
  0x312e368c2a9156990c745d567915e10907879073f50f7db2d1a951966893a47cb3346528d8d115f1b256688afa19134da3c58a75f67d13638854a16c72bdf6c9,
  0x43c52a1f433f446df7450428f289b1df643e8335079839a21ecb4b2c6b26ca2b45f62b28bbec4f8c2d15e84f9e4850798790f3ee82cb4c94
       ]) (by decide +kernel))
       (chk 9 7 4 4 5 20 (p512 [
  0x21924c8a1264ce31e86fb3466a41daa1524685892446a65614d67ec70a92555eab15247d5644d1e0a950cd4b17db2c3d8a155936478a16a8cb0eafbb0ace2b21,
  0x52aa46ac2c9b7d8a920ec71368f87acd12264cb2cc63966b13546aaf4264b3508599433f6a86a9fa4dacd1e15293c1e530f3ec545297a14afba692a18e59a859,
  0x32ec2143592f4c94cc1c23cab272b326df65649aa349aa4e9965c7c2a58e20e8f598aaa7694abd0765c4d2a11aa50ba46aa42bd5227d3f23caf87b2c639aa41c,
  0x55231caf2662efb9a855a070f156a0992adbec55a36b38f88d1fa6b32499132a9cec319553dacc9b22e87b2c28c976058ea995e8dce45991e658b323d452f672,
  0xf63a5c2f88d2655e2a4c74bc5c295fa4688d3f4b236a3df62955366549192cd907a19aab306795e777d88d65aa52b898ab095cf51a2688f264da324d5598c923,
  0x9df6a513d3451723e2695cd4294d523e266f65c2431d066a927658559aa8d0e6870ab46932a31569121e15e48cfe1631e4e4dacc3291a56d5e67aa42ccca1073,
  0xa1a555e67bedfa27f0f1654aafa28f27544fd59a9afb12987b467a31d2918550d8e2ea4ca82c73454218ed5344a119c21ed51d68252a2566fb9a8d5136a69fa4,
  0xcf49bb88f74ccd6270f15e43cc7858cf2b6a9cf6362a4509623eacc4d4f763b4425cd15591ecb898fb24ea3a26c795d048394944a2e27e85811d2a68dec73638,
  0x26a52a8636af15e2c4facf0d12cd8e4b9358d93f3ec68c6c588b32bdaa8da3c0e5964d547689353ecd150aac5991e4f89b4f52f298f832cb35f67ed507bb4468,
  0x17b4d51b089ce54f23e7e8dc9c4aa8a63966254bd898a5
       ]) (by decide +kernel))
      )
      (br 154
       (br 94
        (chk 9 4 3 2 4 15 (p512 [
  0x747cd552c6acbd175985cc852f14e5857315445ae28a6914617c95514a734a14c10ff2554b3c8b1cf54b8dc45a210b0f4bcc145c8da8e9794b5761f154462719,
  0xf57682d19e8a74aca9a58a0ae54b14e67b454646c8dbec2fa2f7b89c448a95b4554735696978d52151504acf61f1122b2121e8fa22a5cec15f3d879c54e46d4,
  0x46bec598d55cc3e2a215552e497d44566a30f7ec4c68842a86fb34c254b97dc551aaac848783891aa722a8d9669526c6b2aa7d8a6bed554ab5c3ed1a46eaa22d,
  0x12ab39e87929d462e4b307522cd32b23da08c146a542e8afa54b969cbdaf151ae18ed5283437d8893445c9a28d2869b8790b0b91e4af1af0b2ce82224a759495,
  0x91b958fb43e4ed11a610afb35cce5f5aa12a5ccf4d10fb3467a3465e6718ed59382154d55b5e2e1fe951e410aa731f02a5c6e1f090c67f94123418d66a19e696,
  0x9b46c87a16b311baca86d723649c93c3ca8c6df6b92b212ad742d1f8d
        ]) (by decide +kernel))
        (br 136
         (chk 7 4 2 2 4 10 (p512 [
  0x115687a747d94687ae4ce35ca5a26c72bc95b4c689f669d045cc3e862aa68a54bd853d8f3fa5835e773f47d464a51b87becaa9224590a8797d2ad0f68d0552fd,
  0x13b11a64c3df73d17231da9a19134b13d688d15d513455f63445ca8cf7295a619485146c
         ]) (by decide +kernel))
         (br 104
          (chk 8 4 2 2 5 13 (p512 [
  0x91f74b1f655966a98d8a947e563ed0b43e4e2a48d254549677b3ecab8994344ca1a546792ea92ccea20ca734c7dc4c63c2c2cc59bde2693a3f0f1f669a3d3a99,
  0x9cbec7e1e698898d333e143ed4589d0c0a72e8c27b0949787aa6e34919e7b952226678e4697d91b69a0c5394625ca39ee7b5482ae9713a1d04878670ce7364d5,
  0x2e2a72ad1f2ae6b98efb34c69cac339531b11f878a73de3622cfb2ae263dc9f23ccb12e609a42b5f2c64
          ]) (by decide +kernel))
          (chk 9 5 3 3 6 18 (p512 [
  0xe418c921e4195eb1df6862455250ca1b625ca14c19e82e5f68d09b348cb44831df6579a4e260a7450972658a332cb9be834eea8db1cb3142cb196b99ec55ab19,
  0x54508ab2948d136a154a56fd6581fa97529aa5193f06db0a9489638a54ebec609711a45396654a95fa24f15425aa1fb3d4247ea6d9611b1544c3d73132429795,
  0x899e93d2cc1b58e54a2422567096a92726c49eaa4da9c42a85fa12a44a7afb11a215557dbf5ae4ac9b224599522a512284d752c4a9168d0d749e4243d673d52c,
  0x8fd26e7a90acca79122bd699e8a515ed52b26aa3e1e4fe82cb16952992a0b5c7e9593f4d528df6658cba086ad64ac9aacb87ae63f1514231ca946829c9a4d91a,
  0x155a3493ab28d86746d469094356451ed2afcbc5c912a3485a60da95224c16493f46c8bad2acb4cc952e7aa56b84acf454a8d211fa2255221d3e90a9c50a9e44,
  0x61e4c90b92692a8d90857946993f454c95529fa28c89254fd53b1c33d4a7e9276593643d8f163aca972753a7c31cfd26d4a6aace7a01a33a7a2e4a36983da849,
  0x1e548b955616fb13d565f74165bf5211aa0634c893da54a5ca55fa08da567ea9256b905d23432e9e95bf4ac95231a652aa521e5c912d5a5849dfab6a84892e54,
  0xa7a9f1ab1f938a756c43daa93cbc39a8d4b2b69493ea98da85f62d2aa91a3de9e5313e9dcf41676317daa7b86aa525354a8493ae41d48d4a9ee9b11f4a49ea7e,
  0x89b2753ea715553d524f8a0b553a29cc752acc10e95214549c4ca4882f26ca931c954684a9e54ab90a727b4b8790f8591f9792b1e53f4246acbc2567353cf497,
  0x24e8912eb34accb89d59a572f13e63a8c848958d8ad9599795b9fc6c81955ac9731f6989d0ae67c6d090622155295895c6d0f39
          ]) (by decide +kernel))
         )
        )
       )
       (br 94
        (br 136
         (chk 7 4 2 2 4 13 (p512 [
  0xb858a72c55211a5f52e5f4ecb1abe862944d98326d0b58a9641d46b96993d0be4f5174112a5c8951e48926c8d2fbed5612a58ae48ba9c2c4c7574955cc1e1f15,
  0xfbac9e4990a3288764f959538cf554285892aa5a87193ee8ad11f6d71ae859918fa8e322bdbfcd749e32554a1a5485a089d2be7313051ae63e63a361f4a360d4,
  0x2373f54d2b1624aacc95a9c33d462c425cfb8fd647dd0d2a0
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 18 (p512 [
  0x34a9464b9b1b5c3389b558ab3561e35cc1a969d917538cace2a12ad743cd1133346324a9bc456e6a79156b93368d64456865491350da23ecd11a30f53d1dfb41,
  0x524492a8caa76310f4294b28d61b19aa4f46aa662f15363ac8d52147da265b21e214d583a336337ae4818ab53d2fa38c72e4ab13f89a5e5c92a2f42ef22546f2,
  0x158388a93684d249dc844b91651d494da322aa44d64798a8d59eae447dfa2e4d58aace2603bc2a545892b550ab46e3e9389589d65a30f172465662b6fb4669a1,
  0xc3ec7d2f1959c5427eb10ca8cd2dfa27daa27efd97a423f46746d0925eaca2b491572145d66137490b99da8f1535454c5d4e2545c8f25882a6b2b9a386aae65f,
  0x1d54d57dd657245ca39fa4d97c23547aba973b1ae35d713ed2b1af2f2f8b2becb935677195392149ca745c85abd1b25646cd5579562bd1681903172d7354a3c9,
  0x662efb4a9191137da0e510a65ac89d1e325544850b4be3211ab1aae36c20e49c9fe69ac4914291913e699f5856ad94bc9fab19691e60e1e44dbf5610b1429fab,
  0x5b33d3347e36d3acbf53d22e17d3bada9220d521e51a5543ca34a97d9658c8ab29495c662626c5d23c294ab3c91a5f0f24d91a8b2373b0a5858ff5157da3a765,
  0x7daea3ed755168eb10fb5f63e998d71ab5b4cdfe46527a3d546b95f979479d95b344fb8da16464b35f56793d2e9a5ed55644ad94e8f927a6c6c6b820633545af,
  0x3446f27e174d189a565f2273b0d7c29aa27697b5cfb8db4c95a26245ae68aba4ec8192b6069693a9f4715f5b1af33aac66e2254d728a549ab2f1a246d5d7ddd4,
  0x9522651e0e8bae452e8eb32922363652e323ed194cd4783d3434cb329c997d92f
         ]) (by decide +kernel))
        )
        (br 136
         (chk 9 4 2 2 5 19 (p512 [
  0x3f2b4abec4cd7253927658a91969502ba6ae49d958c2a527bdd4af638fb2ad671912e2560650d4b0b92358e33cfdf70f14725df66989dbed4b34e56819f54afd,
  0x8f96253b4da24f5f63ec8c93f7da0d6745166688becfe7205f25d06ff8c82ea569527e506ce45aa55713428638c727d1f4acb39d9470b935d524f9673f14f6ba,
  0xe9efb5890f3ec34da22d0a9becd38fdf53229c7b962831f63ecce548d73ed06b90d71946d544a9524ad4e25d2b31cb95987dae5af152aa5484ba973362c93a0c,
  0x45792e3daa5f69523e6b8d72bcd395a061aeb963c551a23f1913faca7a8c8f2fb236d7152228cf3df161a22c92a36ae4a92769a43ca70db1f12f2b2324ace631,
  0x22e4a73ed548f91f2332b548973052ba18999331f26d2b3e8d104f95f85609522bd2f1927e81a563daad9611e57c66266b8579462be724f4e631d0fa1e14689f,
  0xfa2ed1515a1aac2fac72bc6ba3f531ae8fcadf63ee1e994a82f9f62e43b19c7dbab445ca86c7146a90b9c28a352c5397228895a235d19818f728c51972256455,
  0x6b8da31c694195ea99f91f23f7d23f3ba984ed46d747e56fb29a1a26596658c6457946fb0a32bdf6a0d6476174af1fe57c6447efafb0baa6c3d5243c7f95f192,
  0xba5495baa8970f2d11a20beb14acaf2a4b30b15c95259b1d0607950c8b23cd2d1174b32561157d54b2d2f192faa286894f0f63952598af1665d28e6795e4bac4,
  0x8fc3c638b146946296b1d74a96997b34d6d12a58c1d1f87ae4518aa94ed3286959ea247d8fb43c4fdf683d753daa8b14f4a5a7acb26c3c95ea7469f4b8879be8,
  0x14b1523193645d1a9e93ba1bec59a7a539362353d23e0e
         ]) (by decide +kernel))
         (br 138
          (br 89
           (chk 8 3 2 2 5 13 (p512 [
  0x9528b091243b1c972ba4fdfa85c3c44e5690c6444df69b6a9f47d91764a321967da83597e94145ca094132d425cbf51907d8cc85aa25c52c3d191aac9505373d,
  0xe6b235c20d196a92a6f0b17d9af59a0bf40df597d88f2e8589746f4284a9fac71e51b12a89ca450ac429c9f5c87ea858e42c6f3f49b47c3c50aba53cfd27e531,
  0x10f3ec5d5852b0b2e464aa487a6c32b5410aa126676978a94bc328fb589ae97a965225255e9e4dbecd70b163a3e354b187a
           ]) (by decide +kernel))
           (chk 9 5 3 3 6 19 (p512 [
  0x86521428ca3682d70b1285797d9296b91335c5c9ae6f43a0c6ba821ae5cbec2e67e57c4e162e4d71bd0e8f1f66a9412e4fbbca9d8e10b63a8ccb1f7292c656fd,
  0x9729508a3a830f47c9e9465290a12a9ea52a5505a6d78183d90a465624696b52547226b8a529e96227d47a0cfc37929b6c9d42fb10a4a9563b8a511a9511a52a,
  0x5190e1728d90a7c5294ec73e8a1973211a64393b41e5641e424ee329f171529561463e8d6591154ec79eb547f8fa4ecaca530f5c825d2afb6b8cb17265b547d9,
  0x6fb2a6da7d4cca48990e908a321c55aa49f13e908d643916cb2269092144efab692143ae495942659722e4c7bec6454972196a5946a91b6fa894688d32d17196,
  0xda26a142dd45c9425f68643e2ec10a945d2a518f2588a1c2d6360d851a44c5093653becae97d0c745d2b0b58df612b6d45e1ec11f654a32152fb2e616853e814,
  0xe5611951e34c9ba9a36fb1f665851555179089585c3c5794e11760bed0f5d5721951f5d0d358c9b7d88f2e61f3dac9f427c957d97212b2a5174a895286321727,
  0x2f719eb2426cd3508a1142c72e6ea54d32284254dad326c4d9a65cc1c83c0c699965c9370f9ed6447921142c745ca97d9215c827da63194e4fd1f33ca727d722,
  0xaf18ea72a49b1528b8c1a28a3a92c740d177f8b14785326d198d912d708b29caf225fe47b2d1a14287c5d9b12a1af474eeea6089b4cc849d9271a645a4ed732e,
  0x651636b8c72a5177d92140ca918f438c88f29c652861e8d2da124994a833b1c
           ]) (by decide +kernel))
          )
          (br 126
           (br 160
            (chk 8 4 3 2 5 15 (p512 [
  0x42ac9d2b699df46f6892a047d6d4728d6259c649fa8efb226cb3e893a8ec732daa2bc63cac93ccc45a8c6895b7d8b355c6ca384763a5f130c72452a55c2d5345,
  0xa27d226286faa93793335d5742d0943d13087aad523e92b2a562cb256ab90f9fbee8f5527e67a1e31efa2e889a850fa389ea1eb3ac83de2684cfd2b24f1965b5,
  0xb44daf6b099b45fe1a31942c94bed537d21f471338d963591966b9a2216fb44c54df6b13a8d140c990588fb1943da2b89594aa746b9a34d7f8a72bc2cec4509,
  0x1192263ecf533286d711944c9f46962cb0ba4a5337f867bee7e2cd
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 17 (p512 [
  0x547dd7d756388f9b6061ee3ed8ea55d50358887bedaab910ad1b482e44bace1e69cfc3794e8db1d4d1fe2147ba169792f51df647da64b3fe7e28efba9ac6ab59,
  0x9668c4c4fd661aaa3c9d1b638b331d726897528bec7d90f40e3e29681a5636d3be82526581a944a50b35eba2944fa169d936b39fbec7db2c2a55f5d61e6983be,
  0x191fe3fd4b58cad97291296b9aa10f42d8e35e0614940e1eb354c7db1c42d8f13c2a9463962574a4d2e165d5538d8a5c6d1f40da7a53c895144d13546514a6a9,
  0xe0640d6b52c95bee16a51ee47c8d95281a3ea53fd2a9908354837a548da32a57d9d5ae26d3d14ab308d4a9aaa924ea3a92fb35c549852a63ea3a4e5d58b56e67,
  0x2428afb58c72bd2a11d62a559859a54b128c8793f52e4e6f18e87d1c59a564ae8ea7548a920ca386f7da9654a5427d33958b9254a11f6a59529f3dcab34e3634,
  0xb5c44ae327d944b891a9530a4aa3e28a85ae10b1f1038c9f65d4bb4768d3452a7e8d91b14aa3a930f14fc1a932714a5763295ae44f61ea4a56a7638c710ed50c,
  0x712e46c7ba3689c3cd39f82272750d1c8cced8f7d0958c96124ea3c654b5891f49e56a492754c9d92f4f962598a527cb34bd5e236a163cac256a551e5f497d91,
  0x16153ca70f23632dfe57cac8ca3e57a1eb308ca850fa3966a99194ae76c
            ]) (by decide +kernel))
           )
           (chk 6 4 2 2 4 9 (p512 [
  0x4ad5d22644d2a4f9f6b918e1c49f4652122d96232aea55211ad669d24238919232b9197178398e7d8c724e4dc1c419967da75674d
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
private theorem m0_sub_9 : ClosedState 218 (0x2001002000000000000000000000000, 0x2000000000000000904000115ffe000280000008000000000000000) :=
  (br 137
   (br 69
    (br 71
     (chk 8 4 2 2 4 15 (p512 [
  0x1a38ce20c24283a398dae578c963c6c3f51927b214b8ae31cb30349067a710fd3fcc7a38d7190e282a2423259c54fda38798f9fe9b5c98a314b5a77471ae0f0f,
  0x29475a62222f09465154849adbd7b50c9ac2dae464fd22a7eae465b5dff4b0285af0b4b8b392f1733f4ba970b25ea7cd60a42c3798d9235c83acea5dee32c714,
  0xcb11f4b885a0cab62c5c7e95f65af6ff10b4a905485095c9050ae5997a6f62c1c1fa434b93b41d0631556d713f6
     ]) (by decide +kernel))
     (br 135
      (chk 8 4 2 2 5 13 (p512 [
  0xaa5efd0b310e8e2b87b5ec54b7c15722745e90a52ae45293aa11a24a53f5c93b050b5a6cfd3057315157275962e9122e5fa9081fd0c7d2a4898aa5459aae3e97,
  0xe51d25535598f6162d125a62956b3848b33050511d50a0a4eae58e23e6f57a1c219ee1129d2ac4aa3297bf494887052df1d688b54748d294811fa82a75962769,
  0xfd2952a4d529485192950a2cc959cb44469661c45e92a6114a378ae857e96f84ae44bc7e97b1906b33a35731512165854a12b37b98e0d56598b153de0eaf25a4,
  0x11920a294ab468
      ]) (by decide +kernel))
      (br 75
       (chk 8 4 2 2 5 16 (p512 [
  0x12048957c7c63a7e9e8831fe7d0c910e8e85a5497a7e7fa25ae4d842e0a6b9573f0dec709b2bbfd720dec720437a52d73fc9fa5e7fae54252caf659052be3f15,
  0x39bc4250282841cb627bdc570a551e334519a84a0b2965956af2964fc7eaf5217ba0a182fd2ad0568815cf77ec654141572ff12d7e8d7254a0c44d12e5ee8291,
  0xb58494b10255b445c8d755a54449962ada25f88883972c735e0b3f25625ad125b077ba0a59921212a10a196a0b079f90997921105839c45d10a42d6651cef2f6,
  0x1dc431a20bef742e5a32d9232cc98b335d7a32cd166cb47e9a25caac408ab4a83f44972
       ]) (by decide +kernel))
       (br 67
        (chk 7 3 2 1 4 14 (p512 [
  0xa9aab3378fd1bc11a189be0ab98ab1c588665585f598508fd4b612888fd55cfdae17d8f1709e3d8de1425718af74553f4bd1f65abc1532d4167e978f73155f07,
  0xa917ca38bf4b28eab13a5c9564fe428a952a314715d4b5991f90c6c2ce3e6f1aa689524fc859978faad66f70b65c8598ab4aa3a1848568cfcbe0b94
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 18 (p512 [
  0x4a952922a7ed1e323f41529ab24b559bdd2f19a1432d2ac42d5709157119fc5d156283f5bd0b062a32b3858c57b9bc8b93f5bcf765dcc4651185a0aa3a0e0eaf,
  0xa5448304d70518250a350b4ab5c7fa5e1be1653d3f4be6a1fe37a844aa0c35a4285a3632b98ab1c9fa2a45d82979094547bad48d4152a3b90520482aa512135b,
  0xab5ce5e35cd1232828675c9a26125acd236851122354a5ccfc5293a5c9054b4b99f9aeb325a8494242e0b073789fc2c20dfe10d0b19c85a342ba16855088ca16,
  0x9197b90583956d1a798f2ac89142449414a83dc6b7ea0a5f4697a611423693d20e222951b82a147e882a963233556d1296509062951b82ae5fe1acff159859ae,
  0xd1f5588cacc61e8ea5a5652d87cbaf6771fe678d8771fe294eea90b57fc85462f45ea6b1f4bd2b37c544ad925ea3a9689582866cb495a5a9ac15a28385cd4b82,
  0x1556829428d32ea99f855bf46b42d5f978b4a236b1fb1b41454982aba8d3f8f9dc47c7e886a51a2f7b4a0e6f0ce5a921172a97f882a945aaa68a51c7eb2f2b19,
  0xdaac958c9414ab46d063586b16d1b2acbe156b50a57b8ae3d982fd237057f95f16e5e8599caf88d9eefd4154a83827cb505324325fe3089e419545e992a39c42,
  0x41696ff2dcfc2790a1a33f3dc8ec84b64bc8ea30c5a39ef1b2361a2629fa3f676bd8ae9d2dea58af1b9f9053f4bd7fa0c8f8fd4142bcad1f9f8fd1449cc7c578,
  0x10b5f3fd4b20a5096609e9d196
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 75
     (br 142
      (chk 8 4 2 1 5 15 (p512 [
  0xfd0f9c9967ba2e5a55b40a74658cbbc8b12053aa57ec6446468a74ca429575c8b93446b99f2d20e7bc657a4d59a4fc839ef195292152c90952b946483cb56b11,
  0xf859a6c8d1a297aa61e1722e6166310f59a6c2e4c15ea349c939508baa98aa241fed12e4b31ae9c996339ee851f433ca77fafa6583294687b44e25ad0e8d1ae3,
  0x4e9ff05172ba9fb1554a849a9354b59e43f0a1422f65aa0cd5459c83aa7443a35961c48d11a608e32d2b24d91a66afa968bc96d4a470cd2ce1ecb82a42d11a27,
  0xb5afa2a56a55c54a4bf41fa7b23c9e1389b454fd59907638f748551275530f21e1730b8a93f7e90f3dd3615583c2c5b4f58e8b87516a
      ]) (by decide +kernel))
      (br 138
       (chk 9 4 2 2 5 17 (p512 [
  0x9feb52423fdae839669520a23d7ab93185eae48127eff24e8790f53ab617deca34d82aca75e98ed732c908a24098eb9468cd16a66c148292a669728d2f55289,
  0xfd3c9830b27e638c72f6fa183294161e8d5c9f435ca74e45115696b048f5e8bd4b56a2f5722d4fa17c7dabc55a3e16668a10b39a8b6484b38caf4851ae35d1e5,
  0xb332e7a3fca514a4b4c15e92d54b5c5e9527ea0ab38c8c71443f58ea51662958e2b9d47e966990cd2d4af948cd4ca05421f6474ad212ccbd13b484a19faa4188,
  0xc1a18ce4fd1f9d93f19ca9304c787a35722945c8c131d4a4dcf44092a4c8fb32e7ecd508a70f29eae44ab5d4721152659363ee1e41676668bd41566276d7136,
  0xb669ae5c9fa811d542a909b514a55e8a5468cb66935324659666ba0f439e883d1464a96321ec5d575195488c9248ca7aa52d40daa52f53654c3c95a323067b3b,
  0x5232c72f459a6a63cfe1e49d0f4fd391025894e42b1c63cad1ab91567f90514b0f504b53365a29cb35789dcfd7232c65a34b514a57a54b98c8b51fe5d19ac90f,
  0xba754ec46a4f3d6ba322ac8f3ec7da0e4d9573d20e55c6566bd14a32d0a31c512044a997191f7397e9394650911e18a6b3b5e8c74a51f166b5092ab36860a54b,
  0x4b66a95a132f20e97a128f1053f4434acfdaec710232d9a7ea0a5895351440962fd20e9b9e8b53f47e99a4c90ac719a5a8cd426ab295089512afd1932d8cacc0,
  0x94b3d0724e0951a7e8a185b5c7e8cf347618590e4b67a1032d3f63214b192854e2ac4325a
       ]) (by decide +kernel))
       (br 140
        (chk 8 5 3 3 4 15 (p512 [
  0x4888509574b4b431d4f2f13aadabc59ad2cb25e254712cd7265a3dfb17296a28c1968b98b857bde2282cd46ba2225727828c92c4a5327352569aa2e59c465ab5,
  0x258f0528e2e656595472b72f4ee860f69d2bd522faa8a96596869ec9d2f1277daa43c966579f60a54d7948420f11304ca3eb5c255fa88b443792f7ea22b396af,
  0xd732c954ecac5090ac92ea7f95e25562648a751cf7193492bd1a4acb13254aa92b67b93a4aa22b3127549ae106afc9d073fda2257275992b2a58512b67a5f274,
  0x88d945059f451632f2232d1418799e2ae5e4465ac716235d2f178adc44e2344
        ]) (by decide +kernel))
        (br 144
         (chk 7 3 2 2 3 10 (p512 [
  0x22ccad8e256cd19a859ad65acd5097226a87d54c916aaca2e5c851a6d3542e5abd21643d0742e5a222cb3462ecd4a84318e68a84659f6950ab68af4b52e54b09,
  0x65b34d72f45299a65cd4599969b0b596a246796d2966a7f8939369c9973f47d9ad10a945d617dae49691a6685d51b354b5a
         ]) (by decide +kernel))
         (br 136
          (chk 8 4 2 2 4 16 (p512 [
  0x55c83fcf29fc147b99e4eaa694cb5a27d12a4d88d688d13ed2d9a8b326ca917a54a747f8b95e9528d0d733e7e41d5e7fa545cc7e0a14396a6a8f9358bcf56a89,
  0x483d8c7b294b5bc67272729a96f198fd9dcac239971f8288fbf4198af0555ae459a2e4266a49d72b5276668b328cf74d86d41ce245cbd468771fb613ecf74f4b,
  0xfb41d9a82b2c2ccd731c599f6cd13abd969838292718e9fc14bd25a9d12b6393a3313f35e5b3b679057f86f4acd73fd275593955c28d57273de3ed113955e3e8,
  0x9d1c53b12b7e97a1b4bd41d1ad70af2fa7647a3eb325a83a3ecd0
          ]) (by decide +kernel))
          (br 148
           (chk 7 3 2 2 3 11 (p512 [
  0xa6889d0ce4a967352a61eb92768786f644cb295a256ccb196a527542166cb18e49d3587b4426aa1248f742a559a4ad3526a959364aeaaa15a85aa75432357309,
  0x1e6a559fe8d17b96a1e65a944bd8ea592d4f64e19659cb61e2cd2b578c74ad3a9510b63a9620e7db1c7d936d193821cb331b44cb87863c1d2b34552a118220e6,
  0x47c37acc3
           ]) (by decide +kernel))
           (br 150
            (chk 8 4 2 2 5 13 (p512 [
  0xa5656254c9ca757a304b32c4448894e946bd161528c79ab36121c5274d46b94e8d2b36521e9791e0a18f3f45c97a9c3795caba4e53c7c24f058fb2653c3d56d1,
  0x65639970555482a6a4ab3431e0a33535aaa761242cfd216539354f5f683b1c4d4c97ec5d4a2cc2cd354e91e8bc24a95aa845851a4a829ca9a29228d0f7a2a766,
  0x6b96f2c567091220ea9131cb09c5ae185960e2d72cd630520a3d9fe4d94e65c1e92951624aa6a488fb32c29cb16b9f665a54639fa7fa86599594ecf60a4d429d,
  0xb289b2368212b93d656b82c2449dae6588bb2cd784863b5ccb45dfa41484a1f270ba40bf483a6d662aa95a7ad7256a0952cb17a54acc45d9629cb52d68d17ab1,
  0x12b52446936bd28a
            ]) (by decide +kernel))
            (chk 9 7 4 4 5 21 (p512 [
  0xcf2724e97d55499cc14848ce2bf4b539feab0ba639394a8712a49ca5e69828792749f93b054257a14727cbd2731c8fa7f054251a2750952c3c4f56654ad57335,
  0xa49d098293aa510220b59425432d8609330f3ed05598f7287094e8fb8baf5a21a248aaa5543ca12952f5022054a4ed1afd24e7f90915d4b65a7e2cf41525120,
  0xfd075599fe4fcfb638cb54c1542334fb10f4e5fa43d2782b1c52d0f82bfc65a724fcfb848a72de953364e3ecb323e5b52e1eab07d9e4a12340b68b393ddfa9d1,
  0xadf2f4ac5ac5e124254b43e0a4fd4345c82a8284b5c849fa336564262ecb2868b871669824bca8c9d0f82a267a274fb31c4294a47c8b98f3d7d8fb49cc14be1e,
  0xe5789eac3592be31eb34193c16f6424ac9fe49d09178c72a4d1388bd85c147eb2546505270cfa3a4e2be2eacc241a2ff4ea7f39a5cac2bdf65849b3de1e608a1,
  0x54accf60b395ec9c9e96251955648435e9591a2344bd28eb3273fc4ed9755e1e938d13ee7f3d82c7c0c72b95f27ac9fe4f44fdaefd335923356a02b9793d5067,
  0x55993558299a4f48984b1c7e9731716284b453a4fc5ca1e4f4b92a60a68ce549286415a28bc254a1530545d6a12a68cf484aaa5450f9e8519bca568c142e61e5,
  0xf3267231cd11ae5795207e4799f59324c14258e1bda2951a29ea360a3443dda282ce54929309085256133d212c966882ae483a166b93258acc5586f1573d41c,
  0x3919233e0a45dfa35d3f2beae2ad0563c242545d08667b367a1bc65b24ff5060a32cb916627a9d525723fc679d5a257bf6730f04acf5624c99211a6b88d57bed,
  0xc926cd10d72e4ab45cff9f98e4154145cff20ac74e91757993
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 71
      (chk 9 4 3 2 5 18 (p512 [
  0x396a49df6af0a751df6c70b365853a8efb63a5429cb37d8f6bd21851d669fb2cfb28e4554e485154fd7259b1e9614f3511f5395efd0b357b144bd4763ae6370f,
  0x7aab166fb296419351fa8494f277d88ec71ae559f6484c55299ea3147639464854224eaf62c6449e0a51d2f8c8a551ae52b1b063938ae3389da4ea3b2d0723ea,
  0x469662cd354e89d5e86f324939ae5cd24af52c6419a6311c5c8edf68928e5399b53d27565f61b515564a55c893b5e5aa1638639aefb0b58ea12b928519908831,
  0x62a455078cc852a314952e45cc245c98b11222639f68941e2ea314a7d96f28e53b1457d8b1f5791924e2ce3255b147d8e2a35e9354bc4749c52939a7bec19ea7,
  0x463bec839e4ab127838918ab148a9724d5f6a75e862b250b17262c444098a11ac76497a2e4c585c54cf1724bd152f51912cb937c1c839ae6786b8fa50cfcaf33,
  0x90fb9f92b49cb345697055c84ebf4958fb5ea168ed75150fd8b8d66bd2c679475fcaf7daf620cd795c9e32c70d727e93a84669aa89232a57d8fd1f6a55c89d1c,
  0xb7a4284c9ec249e9e1357ea94cf48493c144fcaf93a5b159ebed424444c95e5384384a22fb09fa4f157da8512274bd127bd827352929ca2a94a234f1094457a8,
  0x2a42e0e950bbae2fd5994e2359227f4b8292724e09a962c4ca06c35896a39954efb24e4699282b5e7a4542584b37a948aa9c2be7ea386b328accb54745c7e95e,
  0x73d9fad3118b8b4acc5ec5488d1c55c2e4f4b22e2967e57c79598a5559170f241acc59a94599172fc458a17d9ea32b32847ec5ca77d8c9c9c4c8fb2e9477fd2e,
  0x2cd3f0a6fb216445f61665ed7c5ae3250bee4e4318a29c5eb143d9560bd6296
      ]) (by decide +kernel))
      (br 67
       (br 135
        (chk 8 4 2 1 5 14 (p512 [
  0xe28463966d1292b99a8af29c68a32cf3d93f07b6794ed119e9b8289511f6795ea126ca70b3a794ec50ceb98a85cb453f2429fc560e29caf1073459e53c1512a9,
  0xac99284c12cc558ab4a90b05688a5a74509ee4ea14284b1428ac53d6b5083d285064a9628d11a715cb1c3451a2e464ab24ad24d1599614bcacc74c199e8fcb67,
  0x9b84bdc9c88aa051b3f5f66aa0eaf16226c40ac4b310a9abdcab7e98a3f44f53b44166c535459a6afd7b84191590bec5b2ad0757a547ea121424568ed5598952,
  0x84a0aa112d4758a2534b102
        ]) (by decide +kernel))
        (br 81
         (chk 7 4 2 1 4 16 (p512 [
  0x435c6f2d4a1678a733cd78a91d314572060e31467c151945512a90c729e2a0b98a912a96aa42689dc629ee5482da74ab2e4d52d582152c525e57c251211e0f17,
  0xb127a2ae5e8c912d70de3058e1ec185823d8d7a596c471bcfb7e98a089414568fab6d755862c149d09e35e96378d755bf5218eb4
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 16 (p512 [
  0x294e6ba349d2921f65ccfca0d264e20b494fe5e2cab92866afd1663398e2cd11455ae14e8ccd58b2d2825a8b5416aa3dd8a35ccf3dcaf50c75524f52d426431b,
  0xf637c7ccf57888c7caf0cfa5957497b8a3a4e952448a884cd67e51e4ea113d9a91a97b5c3f535468cf25e9abf51d4e89d2c4a10ac8d4aae58e314314bb054448,
  0x4bd0a27ed70deb946bf62a4643e942304cf46b4442ae5150b92329d7e91b058e840a54414f24550519f1954956a16ab1c5aa5e0dea167a4e29cfb0254aec52d5,
  0x2cc55a33872e65e284a916667b445986d3046798295215a22544f19e2d9f6835cc9c1eb5c598d72e66a2ad932f8285cc9d2f35ca79275ecb94e66a8d1524c982,
  0x4c653d8888383a562e2cd091194ab551d19623231accab5ac5642af1113267e2cd5e678a124e548cf3052ad1166d7968d1284599bc345665cd3c50abccf9a8c1,
  0x249aa228162a9255bec20d67072167d8f79ac6552274c118a838c544c44a114309040b151d356963f5f6b326a315197ea0ea90da55a32608a12d444b16120c5c,
  0xd495a28fd264956a83ef272752e528286f3ec629f67ed1416a953146d939ef290c593b566a3ec489924cd1452c835098a4cb567e2cd150b71f3dc82a2a59a242,
  0x8fc5d8a52e3a205521668129642a54cf84ad42352d7ea429aa3a45c9aaa6c512d5259e60bf69f1917315259d2c5b0f659a2295296909be7e4863eab1928aa3a2,
  0x59bf4548b315259a85fa94a422ce12c91124b4
         ]) (by decide +kernel))
        )
       )
       (br 59
        (chk 9 6 3 3 4 19 (p512 [
  0xe92d25eaf8d6fd49e0a951928a864bf5214451d528952960b1f6b847dfa828995ebec31d477f8958f9055cc54d119282a245ec1d4e2548a912625214aa855ea3,
  0x151d3f485882a951d379fb3f68813cff4a90b055c885c1442cab829fad19781d5531517c5c8d117c75829194163a1f489204918aa942f8a54542f8eafb132a17,
  0x66a8a5e90b639ff074488596c27b3f82a1233cc101e2466c84a70fd55a5246a0a8c87ebed078b8b3c14ab9592b45cfa354cd90b2d2aaf0de27b97415fe93893c,
  0x1ec63899858c7204aa21638a04832cca96685b1bc8abfd2720a7ea32a945d1afb50824632bd31c3891a294bd8ca9ccd22a82852c54faa108d16640c654a66b2c,
  0xe25b448cae40ffa3aaec7232a97d9a21c50667142259195cbdc55a13218da9c548a70bd4890a8d284ab7ba6c3d88baa47165a0e0ce60a94a71c47d102bd4890b,
  0xb63aac555055c89497b50d6751dff4b55d277d92711507dff4b4bcd63fd560b98ea5b4b08323632509562ad72fd123097b88c8c7354a4a391138aeeff55d2732,
  0x419f8955e91952a15ee15c7905e284b6294359b48e51e86ff24e51e372f11a4554a890da41417a8ec1469122252a0da4a9330510244c754ad109911c5e53caef,
  0x1f33d42f70fd2a67eaba9e2387e27a4e09967a4e430586790944906a1112295a2992d8fd4152f1197dd1cd757c51d8e6b97c1aaa1679ecce23ea17bc6c428671,
  0xa506733cc18a93f7e85f19f4b418d135c84b3d32a121217485212a137a244149fbec8367a4495cbc246323f5
        ]) (by decide +kernel))
        (br 81
         (chk 9 4 2 2 5 19 (p512 [
  0x28d7182c72f48a31d929525a35cc5193412c6766456125b8f1fec950aa43e9726ac862a31449d8b052e48aa4e3451a40a84c98389535cb935431e2a82bed12a7,
  0xb91a7b9429b082a84c93552a5e8648af3fe325cbed021052f48e7da54f2099508f2fd3e8fd1278fc14c7a842370523b5d9e3ec64c649ab54852e422a3262af46,
  0x50b3cb91fe239562e47d33dfa31450a34898ab5c35dfe97bed526720a3ea3a1f64e9ad721095c9ac5f8a87d284b98382b9ee8397d5e093052848e97a5f679bc2,
  0x5428c85b97b5c13d3ab90be6baad8e62862a84cf0cf7e98b1918e4fcc77e99f411973067e4494a424fd63bec528712467e1e58e678a5264a1244fa2e51305688,
  0x48913d726295c285a24144e83f58a82cfd56429623ed1f4154a1564f23e0c99f3904f55cac2f6fd2d5099fc5c85455214ab5cbd2f9ecaf0ff475ae2165f22a27,
  0xa414fd1fa1f4792ac66a267ec73dc7bb3da226ad13dd173fd0733d4244422556d16297ca49565483c97ccf6885f3450733d4235d213441ea3eab1aea94484ab0,
  0x3456533d4f3fc3454a7f9f4fb2e445512294b50bc892227e8c73d41d2
         ]) (by decide +kernel))
         (br 77
          (chk 6 3 1 1 4 9 (p512 [
  0xa41e7244947659bc5f0de25ad146906485292e61217a632cc8897a8e93e3250bdc5e9fa2cf4f57e321bd215588510587a3642a9482a2487a2a8d86f44aa4cea7,
  0x1a233543270a
          ]) (by decide +kernel))
          (br 83
           (br 138
            (chk 8 3 2 2 4 15 (p512 [
  0xc153352972b65a361525e98e4688d44862974670dbed074ad061528125662a349915246a24f6af14a2946328e21b1ca949cce5e8f232c528c7106bd7dd2d5f21,
  0x54831f4b9488cf4c881214214ba6f4a8a386787966fb2ac25b0f7d8455ea0d1235cb91728528695a6a1af35112832e5078ca524526a9591b20d097da0ec946b1,
  0xab3043050a48cd4679231b1279a850a76cf3fe36a90fa29f351f43ec9ca93f50a10b193
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 17 (p512 [
  0x6865abcd1828832ae3b110d59a8afa590535511939051e90b0944868b2c599ec68a566390f344c754cb43dc9c9392d4872711256256c54652796885a2c260e6f,
  0x88bfc8151e96cf1023cacc27502284a541bed1b0531050632d1a7b5785cbf4d5222d126a2f4d1216224ecaf84d6dee344a52cc32d670f0cb59a56af2de31caf9,
  0xa36d19ca74259567da3a6a89d14a614e5a29114a7e8a1598c56887b2cc59aacba2cd968511a43e0a2162243d1b2048359aa4142d11ecb3678a51ecab87c9cce0,
  0xd66786b3eca582a34ba2cca50b3234a982c6c7d8d62f4fd528da2ad1b599750a2a4fd19e0574b3594b559763a46d092ba84c3cff6a864a34790a52cd2120488,
  0xec15473398e52d094158213d393dd4b0f09143d6624eb331c4f7dabc54859b148957c7d071b20a3ed2a5ec430ac3c922470954e92339678679229d1227d29479,
  0x158e848fb57c3e968317a344ce13952d66fb5780fabc3ed5ebd93853cf77ea4e62a5667429114a93b2bc57864d65fa88acc3ec418295e8954882a94a931c4d42,
  0xed9e7ba3e63c63bec829ec3f68ea7aae1e0c793a76fb578578c5959ec0fd179395f8799efbbd896a8e9087e9ae4ecf1664b4c7c9d177dabc474bec9c234d655c,
  0x63863ced2721e4c94d2e130f1fe93a9e2ac635ec5621887d4d172a487c7c49d3bafa1244726677b884a84c911743e967da346aa2e99196424a9c15f689579ec4,
  0x474c941d1a8f9562848d1931f3fc3fd1f2ae2e9aa95fa84bdcb38867f89aa743893a529669514a8d638b333815b56b32a44bf2647493ae69655b1e0a1667b881,
  0x53c2549aa95fe4659e0fb1e952ff53e5a33e434b4bc9790c3469697c9c
            ]) (by decide +kernel))
           )
           (br 55
            (chk 8 3 1 1 4 15 (p512 [
  0xf5116b9f75b15e31e16359fe7ba3f3f1961aec725463cf5424b4fd2f6325cc55221eec98be3dd96285f6af22a1b48e388b3285f668b1c65a4e1c58e7bc3d12ab,
  0x8e6b96635ce235e2a791ae38a047b4a8671f636b1cf71ee63b5c6a9666b8f6950ce579ee35caf1aef77e8f784a053a46cb30ae1ac9ccbd8e7bb5d0a344a135c3,
  0x71428f9ee830673dd075097a8d07d20ca13dd8a3dd7a911274e8c541ca5285663151946c668ba8dc542ec455289579ec4555e1b5153558e31caf0ec63b54529,
  0x88a74893584e92a2e9ad726b9214b43111c957d89fa1e3b56e36c704659e8fbed2b15a3683abc35c54a848391550a4f0f2559e167
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 15 (p512 [
  0x8a0a14d074448348a2a14759a0ccb083628e2912363219d2715c7dacc49d9e8f8af050b320cce2bc554219d0724e9aa85190ffa3a4e83c54464bb1144aa55e7b,
  0x7a62c54df68cab65b598bd091599971916662a2459d076598aa18488141c5ea0e8d2449ca4e83956529231919610640aacfb6280bf5b62bdd278ca2623172828,
  0x9952b508659c4488889153a29502c5285123dc7b9473de722792b3dd2193a7441912a118a4153ba7a46322429fa1e5b51ca3ced2b83acc2458a0e25b275421c5,
  0x843e0a9d335221af1b12c829aa48c245ac4512344a14c99c4090f3eda21c4675090f285324a97d9e1028d52cab3ec830ca47df695a0a1d5220ac631273ecfd4c,
  0xf67b1c4485b33a3f2723e2cc2567e6396dfb177d89fa230b28e5b83abc3f51b2d88e20cab272274573dd667fc6cce2847b8fb4290235da246c6ba1f050c70950,
  0x64279ac5768c3d8eab13513a717ba7e8f93504fa399d5295888a73471fb5f11b339eea92564e1c5155e8b316c7b85d5e85d4ac2452d562dc462e0b352c90cfcf,
  0xfb3d297190cd96b44c57b89d919a3b1c829fa274f751d9ed13161e5f13f7b8be22a2b13c8a91550e7ea78d70bc478d890cfd4f1662f1597c159663f5274a5214,
  0x46c9095b254b11a60a3f4d141e5a51d278c8466166715c66a85eecf47c4a8954c8a39facf0d609c3f67ced1b3dccf0f0d509d12b177ea873f232cf638325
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
    (br 150
     (br 144
      (chk 8 4 2 2 5 17 (p512 [
  0xa44b9536b4458e35d570513a699524156d42cd32a58e26ca96ba94a18c7669534509752d1ecf9f95317a0ab25cd310d24cb458952a54266d663ed10bd3468f19,
  0x9735e7e8d98eb34ac1432d4b5a92e3fc7d9af434ac440fc8b4799e21650c1511336ae414d742666266a0a22c727545425465eda64ecaf99f093368e41c88b342,
  0x6ad728e35e1625d36b313345a8685b2c8599646c4dd64ff4f8d76389b25d66157593fd521d45e8d326ca3284b1649fe1ff5d52d6f52b5c356aed4992a5b2ca70,
  0x56541136a71a922d2a13685a5c69d2d
      ]) (by decide +kernel))
      (br 158
       (chk 9 5 3 3 4 20 (p512 [
  0x122ea29564eccdae1aafd565413fcab9423fd3e59c163ecb222678668959dc264e31551335118b8accecab46e0a166d7284fd8f8c519a3f4cf35e230947e7ed1,
  0x76a89377b22a8895e63a2e0e46c45a369b18dae212a14ec8289722d2ad77e83353b7d9168fabc669171b62acc314cd9393f88a0a2862a1367e9669722d171171,
  0x2a35452c146b5053e47d0720e7ec5c47e0a83dc541459475059a5067645ea241c7120f513ecff20ecd1af3b88b14a0a2ea8a768286347c7123f055093632493a,
  0x916f224e29e3f050a7234b1509170922f5b4e8456da8b20aa12233b22a939053f51b508fa44b1c8a9a6939fb1764b5c0e6d741cff1fb1720a8b8fd4167371505,
  0x482aad424fd3925ca72228487ec454156460a224462b6d4590950542446769504ee87114252b5d20aac905424fd45aa34913950a76223152f54e28551426927e,
  0x733d133b544528fd8da2a14a67a7f0541c56565c8a830924f154a82bedf2747cff8b93b136a1c149dbf49daa6b2a83094fa8445a76a8852a2cb54ed2a5891b42,
  0x9d27c565a68916f9399e8a92
       ]) (by decide +kernel))
       (br 104
        (chk 9 3 2 2 5 20 (p512 [
  0x6882b34fdb0aab110fda4a231d6393b2c29d23a0b14790c9f28e4e49c82c752e4452752b1c639054751ecf08b38966286b258696d784927474fd20aacc268b3f,
  0x9a42cb350c5caba663358ea2c1d3e41c83a4eb6962bd4159f092b2bc99a9399e7e82fc455624f1f2ac4b9aea1a4e49c69d64cf4e95711222fdb08b6a77050956,
  0x2e97147a592a47cbd1556245ca79174b2c53b88c642864e4760e49c69a4f0719a7ea0ac752c2964e4760f5f20b7f1463f4c5508c766c5d1e29452da4d729625d,
  0x2b7056b90528ea15464e24f0567d2c8392763afe49d9e49ccf4f8a0c1c41ccf52a6b113f63a26a5299a4cd1e116d7558ab534b3a0c163e14e4fd2cb124e2fc46,
  0x28dc14dec71574ca9a8d9fa14956dae83907acc1535a0aa253d07888b119a41e930520f1163c7446ca9152c711b2782b3c53e6aa393e23c55d3e2251d4d2cd1d,
  0xe5068a0d349ede8f88c1c23ea134d3b828a95882860aa8c7ca7c4546a70c12c6ea2f44fb34d388c5c4793e1ecb12cdfa2172714a838e2b2a67115260a16588a9,
  0x8b2b246e9e2864e29260b4ebb0515b828794ec5f88829541574be93c163ea3222b124
        ]) (by decide +kernel))
        (br 101
         (chk 7 3 2 2 4 13 (p512 [
  0xaa0a99c1d16c51173fd5ec1c648ea2a49d1d45505a4884a0a8b628ff08a40b547fcd448c447f98249caf455422342355e03555169511153d5e458af99ac6334b,
  0xfe0f09544fd21222d627e88b828b129e83ccf062ac4d9af0947c2829aa9ea2c7e6705266fd4ad2420cab21255907594a9273f5151054ccdf075793320b1f2125,
  0x1071623
         ]) (by decide +kernel))
         (br 89
          (chk 7 4 3 2 5 14 (p512 [
  0x96ba223591535c8fa5c6722d63190a2c9c84a2241517072b653c6447c7d5ec51fa828cf2be323386731ca5bf50550847e0b49465116b87ea228b87eaf29d8b1b,
  0x25f64fd071aa55c751f828c75887109c8b0cf29bed1f56cab6681ed4ac754c8598f07156d720e41e4e8b8bd6bc24132c75096235e3f052b682bf52b4922ea390,
  0x41cfd0f25892726e0f095444
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 18 (p512 [
  0x49614651688c548aa72a08a3a88fb1118cbfeff4d1fa8886f27c8ba128e9d5516bd6c58527475ae57cfe9655c49d1f5f14182c7cb08ff45e228fa0a84bed9ac5,
  0x5c49d4982a123ed098aa32af1128388aa0aab24efb464a0c1d5e116ab6baf4aea2a1467f95f09acc5c4c902a895928b0735e76a73c9054251113e578bfd86f26,
  0xbf8d79d9f656ea311ac851d65052b282ce51920a2b3798a905a6d85412829cc1cac91923dae354b0c9d4583ced5153907464ab122456c20a193d8612424fda0b,
  0x3ed7911b6babb492b7390af7d9ae1aea1b0841d2b619ca77155446b907508d72bc5794a83a7ca0af64e22caf17a93a8e2f0920a84885d2682a8c7455a0e38906,
  0x6823ec4527e8fa0e8b1aa35edf3b10b6b95e8f8a583a84458d7848919c9c412aaf23e4e83222a0a7e274d383a3f5b052aac85a3c6f132b8a829f0e2bd6bd260a,
  0x5b4d3f0ff529d4b7a3f1b1563ac5464ac4a58fd8da0e32239c6d3e46d1542d8e1fe63c751f9fa860ad71192853b48850a76914d565b090720f3b8889541c8942,
  0x46b213e5398e452334d15b9aa8252452a8e3215b5191953b04a4a963629d5b23252a8e3afd1412c6924fc4a942b52753e292755e84ad243c92a8aa851709a585,
  0x2956319509199da9c12f494644baa5fa29e2253d198a846a85195851b2f45ec251158885a13152751d16208f27e1654b1cab2d463af45ec6d2a2848baf613494,
  0x8ba7ea6a4efd23eff09b34d27aca829ac246a8a53fd4f42535a5893a96a54ec5a9fb6558c64849fa10288d2e32828fda8858d64d528654c14fd0e3090ff42696,
  0x60b22a54d49aa86b68c72be4ecd22f4b27e4794d57a0ea315631c54d1b52a569ab10b6dc4ab9f93f2ae3e8d91fa7c14
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 154
      (br 104
       (chk 9 4 2 1 5 16 (p512 [
  0xb9ff094453946d7a6b4b36294b5751b2a5391118bcceb605d82aa69b192367d8974661231d2f29635d57b794d54c6c23d2e7fcccb79529e97aa6c9e0a4263acf,
  0xd6c53aeab495734d3b49dfa1795a5ff1b57527105939fad3888b31a717a890b2ea6692b119c93d444445597fa4f059987d8cd93c4551a58d394d348da6620a8,
  0xff3388da96d75194b4b8acc6d8e3fd9759d5731e66156fd4f4a70fd8d91b8f88da3afd22de49d0fd6bc2c4763f116991d5148db4c31cb38dc147fa668d9a711a,
  0x82ca46594e0cb55bfd27a594749eca3ed4b34eba426761122754b69a9ccbaa8c745c93a7cb78e2ff20a7db36da34d054cc93a669719ab3b0c4453aae5486b94a,
  0x25ca310afb34c669fac711e5bd8f0b13314e6baaf495660b1f13a20ad73fc6b9fe3b17b596090520ac747d671b1274249f3fc107454f5a6c11f6b37ec5c6991f,
  0xa5
       ]) (by decide +kernel))
       (br 101
        (chk 7 3 2 1 3 16 (p512 [
  0x98a9fa49e0a07984c5d474550535e334b222275fa8a88ac9e0a060d66ae9996793c1511223158fcf48ba3e1538cc25393fe965bd1581cbc628a092f4babe0acd,
  0x4255f23e7eab3414646094257c566927f982a0a8b1f1fe47d56576bf4f8195f17297454730a9398b9316831f938939275789527ca953c7e670510
        ]) (by decide +kernel))
        (br 140
         (chk 7 5 2 2 4 12 (p512 [
  0x359d454753b53881d3c4e8c9a494ea36b89d23688a8b4d29a84a0650a95fe171adc262ec52b652c629814755d316e25b583692bb5b84a7214e52e8654b5e2b2f,
  0x35fea328a444a1c25397fa9f4b45cc296aa191f2067f99d434688b4ec8a9ed4352d7a29e6750d3a53d1f27c5a882af36d29d1b1514b1d45d46d7266a2a3aa390,
  0x10911517a8aaa63f0511b5391b5
         ]) (by decide +kernel))
         (br 89
          (chk 8 3 1 1 4 13 (p512 [
  0x7e4e84ae542122a0d64d513b829aa8a8cd4ed05a4a244be129d91b45d0915e84a7e4e0cf274be0aa19ebec4551b45d114255e978ab91624f0544636af8fa06c5,
  0x594f24e6750e0a28a82a548dd6dfa23f3d88a3b4119a9d8cd4ed22334fda091f1528aa0ac719c4159e4bcbd7231d0523e82d653b1fb271fb09236a7a7631c974,
  0x454c9212a7a3e4e90318f4f59d2757d7246c45d3e930508d98f6f50e0a20aa164cbc30497d25294460a26cfd64cf45
          ]) (by decide +kernel))
          (br 98
           (chk 8 4 3 2 5 15 (p512 [
  0xe2d253e76d745ccd23eaf8a90520a454545548b1fad88dbec4492ab9933a18ce818a754c14225ae4ee7a08571b0ad447e0a7db246488dc7e0a9e9f75552e9b11,
  0x16a11f6cdb0832542d78495928d4b20b2f14d33542526e2b0c7c19aa17dc5e731522a84828d05b6a9b153fd096b8a18fca42062aa0a3f1d20a2f4cd4a96752d4,
  0x949c949b0ae233430a448197b8d9ed711af395869a504baae2a0c7eb7050af5d4995299a42e2e32454df6828848526522334d53ec5e99b45b886bc144169a81a,
  0x46c50a
           ]) (by decide +kernel))
           (chk 9 5 3 2 4 17 (p512 [
  0x29516161223e97a5dfab9aa8ff47d1723682a12a529646d3b7e8a152cfd49e0b4d21249e76668a9a54d731ca5a7c57c25431514b336364eca3a84d78ab3e7afb,
  0x77711fb515048d92e5057a24f1542d8e4a4afda57529b051fb1551a5f612524a54b1b62a5c5158491b4249da0db48da2a29e8fc1541b6c45724254111f49d418,
  0x97a76fd0abc7e363fd8f050c78aa0a47d1b548fd8bb3466a0a7ed2c6691aa58a5334af7ec9ca8a97290c71c59a46dfb095088a909255797ea8449d4f7ea12426,
  0x45460a2a939a67ec5c8bd0e9646d11474fd25ea39fa3f62e27c9733e4e8fa3a9da0884a4e9520ab8a231518e4260afd64cf44ec91b8a821233b5054e46ca3234,
  0x7415c9815862b2f22a45445bcad21fb154469a4e915276575fe978ed4322a8daae97abe53692b911555e22a4a24c091b55d71a4aba94a842e70327828fd51d1d,
  0x8992fd0e31d20abda48304b551ede54c6c7ec76ab4b13982a3a1fa82c6d0b141699925ac5c6999246e0a8e9095aa86922aafd2b667a3ea1c145b6129cad44263,
  0xff1f0b947d6fc3a174f2ba1418fd7cab1da869515dac91f2ad578da7cc39828d8e284a16c70b927d9ea6a2b2750c141c49d84a2a1c4c920a22f4f29f05506f23,
  0xfda0a8c8d855a12699923b48a86a09872ac9757c4e89d3aa764ec4a5b55d53515aca871f06f34c71a4a8234e52889574f09f3795647d15afc9d722dea094dac9,
  0xb4c54555fb671faacd04c9212a4aaa88ab22aafd6489d292
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 140
       (br 142
        (chk 8 4 2 2 4 18 (p512 [
  0x5a9452a146bad6222d684a0442c4450906a559ac48fab657818e315474d53ab74b2bdfe285492a36d153691a629d5ec5528abd6c45e9652d57add44cf576132f,
  0x25171056bdada22345ca9462eaad12d452c8ac588a8c67982304cf848bad6d4d1ff6b689090ba60bfd6b6591f3fd274ccc10ca6897309172fd5283464e7ea666,
  0x3fd8a91528599944f9665d1665352250b155e49c4194a5252957daeff63c151111a3d92e23f412860a4256a25c3ea7ca9b58b95250552848a944257289629274,
  0xb452e1a68b17a68a9c5488f29d4581a668911f6bab62a4d12f54e9708fa9f036baced61ae53a1299a4ed11fe94aba4cd2768a92a1093d35a25350b50a5ca1952,
  0xd7155ad8a725dae62bfc29d336ba946b8cf19ed17f98a52c24659a2142939525cd4ecf296a2a24a6b060647cafa4e5e
        ]) (by decide +kernel))
        (br 98
         (chk 8 4 2 1 4 16 (p512 [
  0xaa92414953c94951c9d4a24f4d4496132451a77278a8fd27614f1b7f9098ba948fa2445a771597abc28b1b52ca589dd9d5153a932722f2f57a0632d4b46d16b3,
  0x74d0a92872740e9a5ebfe0a8912f7e91a49e7614a64a52fd23454c9d0920ab8a522f612a2a2c94ae33b6bc5488a0a3f5052369989ca554f1f0a37ec5c9982f4,
  0x4e8f1fe2449f23d2a11eb925437a7d464a44a5a7711468dad3519790310352e9265a728db5c81a663443a47e7650a9c9da6727828a8942ff29d096aa94a088da,
  0x2aca31474932c68c142755193951286365150581a9c398ab6b9
         ]) (by decide +kernel))
         (br 87
          (chk 7 4 2 1 4 13 (p512 [
  0xa9da129791f3564202b4a9520571f2cc9f2a67650c164e14e88a5305a594729f1f0539cd4b2860a84c9e2a24ea7c151120b5d0a12547182bf4295faaea7666cb,
  0xa4955092146c938fa952a63e9494d30494a548fa2f451458b97a4a52aa57e9454848da858f13bb59931f8aa9cc7aa24850512782a431b8fa2e3f53b4265eb320,
  0x15d25c8da7ca931c9dc9c4ba4f1527693bf44b8c99d8be2
          ]) (by decide +kernel))
          (br 101
           (chk 8 3 2 2 4 15 (p512 [
  0x51fed581a2c84a8e5144a54a5ab5ccf12935545a4a3606107054264f1513e6ba9e40d628288f91f49e2acf3f44fc5c3f696d74692120acf45c8fa2e9f35d3b33,
  0x4735706674684f2c47f8d7a5a8a3fd57052d47fa96d54ec0c35e0a41545426961ae57c838fc1433e0aa5b564e13efd8ba5c4159e8b8d72c41fe5119d4f6b92f0,
  0x20a6aaa2ff35c3c9a28f142b0a8a29751162a594b4170a54a9452b546a982957e8d70853060a9086bc15
           ]) (by decide +kernel))
           (br 106
            (chk 7 3 2 2 4 13 (p512 [
  0xd9c4164e54ced4e304b9294275fe6399f0550a548a9fe93a2e1754163e97bf47e97a4ec2482c54835395731c2bc9cff50a5c4a8a751e4e8b8ce9791731d2eb3,
  0x3a7c50a2aa90fa3047ece4a923f15538c75d51e4fa8c7f99e24ec733cff508a698eff0ff639528ba8d4f4b182649fa9d8a784cbc51a2e13949d822bec1224cfa,
  0x3fc8aaf49
            ]) (by decide +kernel))
            (br 138
             (chk 8 4 2 2 4 17 (p512 [
  0x96491f4bc5851b0a24b902589f54aa114a63ccfa2cec5d676af83394775425422959299a354e4bd050a3534c1a4a665889ddd65e6468ea51615369e97ad652d7,
  0xe290db4526427d50d5d2baa484ef167d5164248853b0975b899b2c290d24b950d3423c5f284b326cfa17ca146ac490a963f56541572bd52945182a7a3650d134,
  0x51c51e9682a424fa844b884d2e8ecf19224f3b276a18f85fa3a9cb8949a3ad61434907d5997a2f5226f8289b28eb95ad051422fad5622
             ]) (by decide +kernel))
             (br 126
              (chk 9 4 2 2 6 15 (p512 [
  0x9d63a062b1474e58f5f5269699a9daea5192c790329da712e9f12eb18f82e48fc6cc782b5c31ecaa5c9e9e0c9a793f4b22e2e47d2a35d8f25c8f94e7db265eb3,
  0xbd6c50947939434e5492cf454bd0923f3b53850c5c8ba3e93a9d3e57c978a3414158826ba693ab9192a891b23648c14a38fa8f492925cccc8f97a272c746e5e0,
  0x7d9ae41565284ba22cd347e722f53f69428ff28a7328e4e5fe4fc7d331455392763bed2a9728a19cc10e69c8a9a5a5dfe12e58982ff638142977fd2c63d5d338,
  0x2448aa691f4a460994752ae93a8e4154f491af334692f22229daf0513e6b9d53a25f6547d050b1b2a8a82a9c15e9658a5eaa88fe1c9d8287d3ecd7a2e0ca3a22,
  0x4775197a2530509d6b907830f2a2d1d8e106489029d538d13064192f28e3e45e668d102419729d4f91723663a52a726ca3a847f98e2f5118b8fad14ab041d4a9,
  0x28cbd296aba4eab1a26b9474590635d56c722e284ab6b8afa758e8f1429d9922847d17a58d547fc150a5b4fb4a52a12ad13ee8aa713a524812e
              ]) (by decide +kernel))
              (chk 9 5 2 2 4 17 (p512 [
  0x90f68d97a4fc7c0f6c72f4cfb394264ad627e3e30652a76ba7414b5cd3dae09f4f4bc6759c97a3ea78d8a2c7d2e0a997a95116395f3ecd1103af9068dc7e4eb3,
  0xdaf41accf7fa2294a168f8534b9b1d1b7fa5f674ec2f70a3e93e54c7d295386099ea724ec72a5423fd1f49d3b24e84a9c2a5fea14b85e8bd3891a2f6d7652bb2,
  0x3452e429ca06a28c734caf9065163e85a66c114f5b216485456898e6ba943ecd793a5e97b384b982ff4448fa94304cf6b87d4452ed1458d7304c721293a42a59,
  0xae4a691b8fa52a7ba90b12e54a965ab3c85da4424cf1a253c85fe85d74638ff47c8b0971e5757fb460635d3956ca98dd369214f1b18267c9d1f418a54451f99a,
  0x223e1640e52d72526ba9c85a66ad90ba6b1d4a25ccf0a507d5725e068d8a54453ed75a9f453a3e9ca8649d5746ed6858c7528d126ca123e35c674f8f64d94b4b,
  0x50ca1b448199b50e924195235da185ab6a52da24f434f8ff444957dad43fccf2371f42e9a1fe9731da249d034a55b12e939f6cf0aed5c97a48971248
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 98
        (br 87
         (chk 8 4 2 2 4 16 (p512 [
  0xd95305538ab22c830774195645e14b524e7f91707212334ee53a2efb24e669fa45d045ad2d2b11157113274ce0a2af058a8cd88915425050a384a234183a971d,
  0x15178fa12839059993d1522953f82a8f1f45e360a16aaaa3354d32673078aca4a6a8699a721dccb41c3a41d165be762ad4110646bed0766882c1c895185e8bd9,
  0xc93fe829799d83a8a8bc24648a74ee0a15641636a124f3b7d883a84d584c543471b41ccb938d345c28d92fb415fa284648c97dc7c20542459459dc1e2b390abc,
  0x55cff13aa48a919a9d2ccb0c2e4e7e82563f4d2cccd29e374109f5099aa8a76564
         ]) (by decide +kernel))
         (br 83
          (chk 8 3 2 1 4 14 (p512 [
  0x61a74f1a71f19c69c1e0623437c1cfb1a69cc7d47151f657d7f3789d5463e23a8fc15090fb2852a54a231569869a3c9f41e0623c23d2f37c1c3f51593c7d473b,
  0xa84a8468d45221b495324fb14305424f2a51559e9034f4c93ee12255332064fa3b0950c1c3c90581acc3c86b11e792a41f93e8f9532f69869a551712254d863,
  0x45c6ba3f2947447493111a2a4ab29c9930511f889a2324951f68fa3a40e12330d619e
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 17 (p512 [
  0xa59857e0f3d1ae83a3c8396652a7e120b5478a5a3d428fb5c29652932a1aca7e2a424978434fb4c426b27fad63a28cd30acfb52c2d4fd455465051669a7e2317,
  0x4a2acb98e9055251d84959534c929a97c6e722170529b4b296aaa372f192a394a84ab8ce2955927b11b7891a286740d3f28e533b6bc547d8fb0cf391f69f23d4,
  0x66648c919281245110d345a7693c152a27ea34cd2724efb4f823cbd27d5637c14d313d0f2b969992810de52a1629592912362e5592460a12a4fa2c911178352d,
  0xaa3a899a77073254b9956a36ba0f1f069c7d330a3cb96666d04b7a673982c9c5995669c753e19cd7254839ae68912a32e61bdaf3b54482a0ecd47c445c8b9819,
  0xb3267ed72ce3709105379a619d2734d564f49eab73f53d1d51881a8ea247e761526f17265a9e9f915161166988b1bcd3448fb34d4ad71f682c1c28cd36ba0e1f,
  0xfd5b2e99252c6e730513b839476b8ff4ed3e41cc92ce820992d51269b5c52ab30717a83967418ea1616b07344a52cd0b9491d3ec4fa66a38a310a93aaca3ab34,
  0x2a7f9461a70799a928d8a6a0e37c9cfd6bdac9f9075846bc2d792ce4e0df0799d668246c326968fa3a13e914fd1b274d152b5d072ce5241c34dae9f91e6ac9c4,
  0x10b25e13aa51ecc9506361b63f2912f52c7447682ff0ff1a28da94892368e91b47cfd575429dcf5ae27c338676bc6c2869a4e99aa31
          ]) (by decide +kernel))
         )
        )
        (br 142
         (br 90
          (chk 8 4 2 2 5 13 (p512 [
  0xad062249c81a12d310252a2a8d2a696b92b29e9421aa8da869205f526dab91ae83cf47fab22f84383c2441d724199711a08ff1c527564468e3052a454c569689,
  0xb06bd24a5829492050784acc30493a1624f7183c8490c26da4f4acc8571a48b5c250b41482909408d72a6d7076990720e6bbfc909535920e35dff09a0883a3ea,
  0x2a68dd24484e227f595ae93092526088f22cbf1516283881a2ca9829272a696c
          ]) (by decide +kernel))
          (br 85
           (chk 8 4 2 2 5 16 (p512 [
  0x8b4434e0a88ae4426d6ac8bd3f6ab49a08a697a37ab256d3a5ad4b0515982c54a0c467ad7068a9e066b8d135d2e27d5e1cc8f93f45d2e5f1fa82d2450abe82cb,
  0x717217ab95adfa296164fd698884c94294bf49fd0caa84ba34a12c69294dad5927426d0b23527688ca4fd2948542a508b294a36894350a260a414518bd5660a8,
  0x27d5f10646888a0e8269cfc69ab32f18e31e7e31ca7a692731d4a1362fccca74b860c854d24ecd155a693a5e68afd44682ff127828a510599d6d4f1f2b71
           ]) (by decide +kernel))
           (br 105
            (chk 8 4 3 2 5 13 (p512 [
  0x19fb44172d71af6b7e9aa1627e8bad742483b454aa114a24250c55092425ae1282a9482d051117aaca22445651754a296424a53ad75c9334ed5b23f11425a33d,
  0x2a84a969288c1c58899a3ea582a2e2ca97c84af97b092760e2770515f84c1ca5909829fb2f14e999fb1fad852a77558886f5648595590a9450549b5bf452d4b1,
  0x2a28d4ec8f8ba426a247e16970a92054a4ea8c52a2a295153592185a3c5653a5494a8b1faa0c44afa125ae820bab2c167e50546295599782a4e6d5594bd2
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 17 (p512 [
  0x6d04a094150a7727127a093f49d429b28a4a67eab8a5a5d0dae5353f2c49722c3791e6394e4bdac9f8e260af4ada9aa568881aa6849b44dd243051a93b45973d,
  0xa906f4b49dfe979aaa11452e5493391f345168d81853c7e6652c8fd54b1579034cd0749c94aa6a489d5c9a35923e839535097b68a952ecb2be2ce4e28571304a,
  0x4591f0b26c41c9c4da5c4fd1ba6a1649d4342e423290b94b5c0f74d4850ba4a0eaaae5421bd4b20c2d721a68ca4cb444d863dbe7e8495e26d278da8566a51520,
  0x2130b29c9b49ca93790746d27418a29828d2a49b2452e217213044fca4234a926d0b378cf41860a352ed1143b6a9227ea1c8458d262a3064f075c8c150c654a4,
  0xe2e4ba7f8a126d4e976bdac459824854130490b33495c95511e4b93eb311b3364e22ca325d36bd688c126493ae5ae0e226d0b50b5d3b5915b29cb9d2545a6982,
  0x145422e43495caaa20f27083af8a9379fec720e28d7aa708329ce62a51223d162f53622c9b136bd37a5da20a39f8a72e4ba8d274599414a54e4d9414e9bcafa3,
  0x9e0e4cd436084fb1ca3266b7a2cde0f6fd50c5eb4527a588d41d062346888d18d942f9749f4b9271fad154ae453829e4284af466aa5a23545492e8d275728912,
  0x849b52129690a7f490fd29d425e84723c9fa0d32116419c4a72852e2f4c12448b2853620e4baf53e0dea720ccd54b444d9ae4
            ]) (by decide +kernel))
           )
          )
         )
         (br 104
          (br 158
           (chk 7 2 1 1 4 15 (p512 [
  0x7e4ac46b34d1366798eb34595f1153f0fd56527a688b1b4a4a6ab23f6929fa531f0c752acd42212a6c9d119dc147e965444ac885296224467244642c77d93ecd,
  0xda154514a67a9a48a8294867ad29987166d69afc264e3fd29978c733d2719e63a4eb35367e34c69d05298f94b31c4b98f690cf9f8c78da5e8f9c49f8a52adfe2,
  0xfb4243ee2284d548fa2e9f93b27cd77
           ]) (by decide +kernel))
           (br 162
            (chk 7 4 3 2 5 16 (p512 [
  0x9e4ebd936ff24e5eb3ca19a625c8f3fd133f132a4859db65231e671bb5841c83d6da6bd24ecd19b4323f4d09b66ca483a4eae8ff66d06b3051a6a18a3c5dfb09,
  0xbd60a7ea6c9e4250e5247d2916d5d473215485d50a60a9a0d4c122c4b17e0e4ed4d4196d5341ac43b6e3c93bfcfa26da13fd275e8ff18e995359b2152927060d,
  0x7fc5c8fa9a0
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 21 (p512 [
  0xcd27166a7b5c6c999554ec691f5822ad4d3fc9d3ed2e3049745cd7ad8d745d664156512a82e567e4ed0569c4682a8893a7f1147c8fb4cff127889ff659ca12fd,
  0x36655d9f9f6da4449b50c63c2d9a2a5070da3e8c754936a559ca48f8c1a19fe29e66585339f98e35c6ba14a1a2e957d818ceda627e99bfe96182b7a7e0875b4,
  0x3b5645299f034fc839ff33a4855d64a94454f2f667a769fa9ea51fe88a9e2670bb79094ce864fd3b54a34286a59090333d161c6361072142d4f9989dab26bc85,
  0x99d045b666a58c723e9fa66d31036ba6c536ce50a9c2854e31ca7acaa6423fd331a6d7172b7c9c49d9a5ed6466acc2451aa7a0c6c485a65ae1619c9fad70bb09,
  0xe1675d336c2b6dac2649f4692766bfc7fa22b096185a3f4d9f87fa9a6d1febd8ba8fa16889f43a942664b947c26d2e63a2c48a85fe8d1a693a16bd0c77fa4ecd,
  0x5d864e5b54d15651dac28e4ea1c4436a86aca54bd60847a430b05cc7d6f2f64e81c44ae9215ed65a649c49d5b534a97fa5f21a592117a5999b6f23f612c31123,
  0xafd66c36d0ab2e5feb09272a6168f8ff99d3447845a848363850b1d46152ff47c9f31d2e31c8f47d56cd9fc844699a548acc7c5355b7fa5f218194d29a83d548,
  0x30463a3e55a96b266d348fa4e55d0e66292ff4bc1a75d52666a18ff97ddc699535b1fe5b666a1d36962cb55644b09ff9d09f57d4a152afbfd3b5ae92294bdac8,
  0x54b031594be16c708dbaaa447d7baca12d313654b369255c69b1ca947e7655c8fd355993883a9a73157ac92752b4e8642469aab5942caa83eadb5f2ac60a25fe,
  0xae93f6692a2c25cceccd3fe3f2756c69a4e22ccdb6ccc5950bb68ab2163fd1a1ff6d53
            ]) (by decide +kernel))
           )
          )
          (br 101
           (chk 8 4 2 2 5 16 (p512 [
  0xaa13264f0911711222a2a4e49e0eafcce0a19b1fec0a853b93959536664ce22276130533445e4e88bf6833d064bf43f516a98a9158b94714c90a127b1ce4f4b,
  0x9ed7a4c144a4284b9137216ba8a53c7c669fe565613fd73272bc93a3e2da7d274cdaccce0a53cb34cca940e22525fb411535162a7e8fdaf8fd0acd263f0349c3,
  0xacc85094a66612ed70e6559062cd39445431ae39cec84a72a14bc9c5160eaaccd7205c55542a2ccc85a66287334a503243454ed2e15ea153c7c61cafa2e3e456,
  0x4846d162a18a9fb5508f9527355e8649d150e685aaf079ca1240e5220e6a94d
           ]) (by decide +kernel))
           (br 89
            (chk 9 4 3 2 6 17 (p512 [
  0xd688cfd2f82a96214a764b5dfa40d1b2de255414ed5e27ccf545ae83c247d9fa8fa0f392832115f1ac863ecaf46d4b0a5acc247dc854209e8f95efb66c564f3d,
  0x4d54d2e2a414c920a649055288fad3054ad242e8bd8894a245114293f2950b4bd1f45ae5fad720a1af1521264a2c9fa8283c0d1b236cf4d8a2c7d1722246c57e,
  0x1cb68a7c0d098594ba189d254c79390909781a130b04f63a362ad2f275c87152cc718e5ca9b034251ba4897d7d03095a4a6c2f573270f621449ebe82d3692c91,
  0x9394fccdaca764e5292536d272c75c8489629095e63cfe937b0a55c91f23cafac81beb30b2a45d23caf8a9591731563a2e0a24e49cc7b0c1622325275154184c,
  0x98aa233fbda5c52c31f065330445e3640cbc6391f7e94b46d093f64e42cfd8b88354a5692af28e19a50cfc6a8cf15b1ef6578a53348f23e578cdaaa859249c90,
  0x1f0b2a52a1fa29a542e33e97491fa42cfd5cd567e19b153f48a9598286f52ae47e972a19387b1155ca228f8bb1c8f8a493288cfd8e27f271527ea2317a58948a,
  0x7b13f1749c94a2242ca91fa85db4609561
            ]) (by decide +kernel))
            (br 83
             (chk 9 5 3 3 6 17 (p512 [
  0xe4a38aa4284cf484905a4884cf67695449272849f0f631d4950c84b49f634e8a28c58983059d8d51f73b1832750c5490a2b0914334e0a55cfb9daa2a0c457307,
  0xc9e7a90d9d3b2849ea560a8ac248f93b8a8ff1cc9da0ad39eaa31144becb788d26e2a849aa22a84cf67604e60c550929a4e4d549d3b8aa1294a433d5090509f1,
  0x4f94d6795d1874f9468bd34c92773912a54c863f155092146c17e369f28417e364ee929513aa9272909051463ca0b3d50927043938d32f63e3327aa39dc5404f,
  0x5352946c939273f52a19ccf4f95249cfd4a4a98fc144bdfa20ac12964f0908d6395223543a4c84212c71ee4e11b4258e5cc9c8d8f31747882947275792145c27,
  0x72f4a9829297ec6c52e0a31ccf296370925e5ad477ea134511b82a132719e8f93e49c63ac49ca8e771513e638c1b3cc113e8fd36ce31cbd9d9524ee2b215c927,
  0xd929505fad5b38276132720a8894aa6bf4d5486761ae84904a2aa73b8a94531e64c54d54150922b2109e962908db275297a2df1f8292184cee9214b1747c26cc,
  0x14829fb3920b2114b415fa81ca464c254227cd30fd609a6c724e34caf45243299dc54a28fd26e364bcff84a4223f270fa93c6c446374d09d425ae5ae4ea2bf48,
  0x64956b594a4a63efd50c36932506128f8b932643275084ec7d112228f9a64bd1f4bae4519368912790a86770512f255175294d514c97e93d2c51a296a52bea1c,
  0x2844f4a3d2e5284917a0a22d314ac92064f98e50c8d2372f4a8d32228d448852bea51cc7b25c88a428daf4630a639a7c2ae3646e4e5565f3db3860932
             ]) (by decide +kernel))
             (br 77
              (chk 8 4 2 2 4 15 (p512 [
  0xc9128fc14254a982ad52e1346d1274547b82af48ac0d1e4153e2df15425470cf19e2b9f8bd2128a9bc8aa0b07699469714642521698ff939278da3c9f7d9fab9,
  0x3e1a71b20b292ac8d91a5594a4da4a84408812ae7a156a1ad88b25c9f2ad2a898ab5c2845a62a3111f82a248aa4e88ce5a61125ea1293ad31514242c8d56d339,
  0x2346d3aa77494a852d243894d234a3a495b9ec0c528e29f509053044d1c4ab2a48290594a1242505a0835a949f274ab9ea55fa0ea8122c45c6c8dcf4ab16a9e9,
  0x34c838a346e0a7eaa481a4e29b6d2068da2c81cec7fa36
              ]) (by decide +kernel))
              (br 158
               (chk 9 5 3 3 6 17 (p512 [
  0x71faff22b47a589cc14fd9394b46cacc9e822b217b593551635559b4a231508aa69114594522ca14ed1a1175959c12aff88d0e6693c1434c3d9432782d060eb9,
  0x4467e97a25a62948d414fd509455be7715adb5c5ae52aaabe53561484b12f5094462a15c81a371f55d2f2735f1425887ea86f3492929c8fd50cd331ed74d8291,
  0x425565044a542a09fe9dd34454abf452a3e325417e9453f6765eaa327a48427523b2249fc453b57c8291b1f455b4f529d94b2ad0323ca52131750bf4534b1484,
  0xaa1a22505fa9480e9a49c84a8a5351a93a23156493a3251190a56da2129dc548f88fd7d33a69095a45aa868e40e7622d3b2829da260ad354441479528a520aff,
  0x1849428d49e2a504529834d11440a75fa4450349d15486762d2a5a94c28da64c14bd14a139a6ab2a52d62a534c982a84829fa88969a094b44446e0b414a48297,
  0xe31e763348d0af82a561214a9520e7218f4d90c540639ae0b0993a2e3f50933e3690893d350524f3b20b094e5218aa7c45abea188d938c92674535250c252111,
  0x294848cf82c6d2114d0399fb9963a0e41dff094e64e3f47f95f278da429545c4a98223d835bcb7abd1f41e4
               ]) (by decide +kernel))
               (br 92
                (br 126
                 (chk 7 3 2 1 4 14 (p512 [
  0x112e51ca5522725087d214bf3f22b4f2724e45d2fa5c6ba8aa7a2e415294e5424457549e76516a28f13b47a0d8e1ac9d06b42d476b63c8b8a3a7a37114fa3efb,
  0x3b7515c52db65212a571069a4552718b88943559c91f22a51dac30a16a5a4c148aa22979294e45297a1ec5d2f4834955422a17114a8a328aaacbc5297b4b4091,
  0x10929e849295352b4b14b59652a32525e929a4aab2f0612854a94ad7394441
                 ]) (by decide +kernel))
                 (br 136
                  (chk 7 3 2 1 5 10 (p512 [
  0xa536ca20e7dc854db68c5b5d3baad0c699f68d883aa916a91a642d21468da41485d654fa69615e850dae54c154b458fb1945e5214690549d1f1954f52db67715,
  0x8f2b6596aa67a0f3f17a6bc7c4a93f5b53b83c9c27727426b
                  ]) (by decide +kernel))
                  (br 138
                   (chk 9 5 3 3 5 16 (p512 [
  0x3e0c8588d459f63190af43697a23446a460a2a4d520f272f5460d7a7d356212c93ad62a6b3050a369952d71454fcacd360efb908a6e2ca140c5354afb356731f,
  0x5349a6851c2b979f6d320ea912751e0e8d14b34d4a6a9b6435d10241440a1646a0b6120a1cc51d3df683ac6922049120aacc1e7235c7daa42267ea3d146b9f69,
  0x2160e6aa9431c92429626abecda12aa4a35170fb24e699f6da54a850720ea4a0b610da468469a4814a8634f90754c856b4d082d66922be146fb415a660e4e415,
  0x7d09549eb25295249dae414b11164790528c97076984794631a94d51aa52a7df614982a944e54a20a6bdb527285a70752c6384aa952e55a2e12ea55ad3efb468,
  0x143050a5305072460a4a5630b19e0c52783c8460a72284b1354829aa554d5519634913f7daab29858fb4ed2f41c2848dba83ad64a1b0c1482ac49faaa97ca642
                   ]) (by decide +kernel))
                   (chk 9 5 3 3 5 18 (p512 [
  0xdd649f9f654bfc23ca3838cf42d3e5958ec18fb65d653fc564ff7da7cc760edaaa851c7d212a4ffa08d79cc9c90949aca4ea2a733313e8f91f49dae54c6e9b05,
  0x83ab7872b2d31f6c1ae8d71595571aaed853b2113f34eda1ed3a35e3634ca581ca63e216adc1d3b171839a12d6b896345b68d79da9454a3e12a254fb0b7dabaa,
  0x42d8e8d90915dae90d564e3fc7d31ab5af481ab30b1ae20e44d66c29d1ae7d893d853e5d47134c22e0e7dd852e33ca2c1d1a1f7674ecb09aa95073ac9ed7a2a4,
  0x3074590b5756d2c2aa9f783b392f9daf64213ec7149adb5e3642c41d4160c8490d14b68acc1d83a2aba84844a3c839bc5eadb593fe8231d592949daf55d9cd84,
  0xb528a97fc1c20ca1234b121631ba8e25156b27f593fec22ae999a7071a75bae9f4aca5e7f869b5cacc1d2f576c29d10769a865ae1634d0b14642d4a2de85d846,
  0x27ca0a4307206294fb41d59b68d331c12e4fcfd8e67db46547
                   ]) (by decide +kernel))
                  )
                 )
                )
                (chk 9 3 2 2 5 20 (p512 [
  0xfb29546fd08d4162a7ed0c23cc152c2c7eaa45354b4151f27dfa3262a3f61641642ab0fa46a96b087d2360ab5948bca16bd2868591b46c14a0a0afd84a55af49,
  0xa293b90a36fb52d7a1b45894a4857a1572136b4c08b50956a51be2a8d27e6988b52cd38ad0c3a97b1b828489565ea870520b4b29a53e0b39505fa11a2360aa50,
  0x5891529e4fa430512eb15294d30485c156b292ba7ec248da8a5151b2ad6242ca934c699527d2968d192acd144860f6129b1b0699f75d1ecda46aad4a42d6918e,
  0x49f27f2954d1f4a893b1d8214b2723c9f55c564219b5915d639fe66c14fd848a314b5291a5a8f211ea51f48d58c554123e18e4795715505fa25e8690a170520a,
  0x741e2b3b3fd279c8fda08a69432a4fb15322a594b7e8c982d3cff23e28ccf41e2b3b9490b4ec8d276afb1c31e169d9fe9f2ba5a99a7fa76a930e9d85534c52a0,
  0x7962c712a8151836c2cfd234414fd51abd56294c1c2c4fd8e57c9d3b4b8af42cc91929515eab54860a949fa370508b4b4f8534cd8ba7f150af8ba3e4fbf434c9,
  0x545896b6d9c88d1074151a2c2a692616a5296b594c542daab9caa2fd15b4e91a305fa94a2a5ac249391a8295918ec942d2a409175a8c75891b22f4b5784a8c15,
  0x10b2170346c4e47327d4128cab4ac9cb08fa23654a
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
    (br 140
     (br 154
      (br 138
       (chk 9 4 2 2 5 16 (p512 [
  0xff0ad75c85caa6849fe63a14d514a1f69f2ccc7429413edab8118e6bc8463b06864241c89735d4b713243ca8662a8264a447d94747dfe325af210ab46b05973d,
  0x844aaf54e244a79f7810af7fd1cb8833a153e6a9415ea9d8a16a5ea14c126629e5e9d99dae18f0f3146298f4f25e5ab5c8f9aa6791f629aebd598912828d29e3,
  0x748787fa56e26b8a71fe87b165e518ff11fb09ae3fd1f35d124d25642314a950cd723e6b81a8bad745a7705152ad92b2f4883560af443c6aced8e4f87fa76c74,
  0xe6c6b94e4b94b8798e90d0d1a55cfb35c6bad44be9e84b1435cc597acc5192ac7968a531453a04ba92fb0cb424596539428d548a598e90d0c8789735d16a95cd,
  0x8a19fe99a954e21d055c8d72162a65b330a755dfe85a1267abd0f658a507a3fd4f48a132d21e6b90f53a358b2f25e1036130686133828c5488cb60d3c97bfc6b,
  0x398ab9ab660a9f4b9684b58b4956c9520a4aa1262a846b98aa746a8c26ada5a95218505b8902294abae49714352a9c1756a649aa50c6b608ff50b2d1b2125a46,
  0xcf7123e3fcce5493b50ca9a6a349692d6b8cb35c679571e5ff2d1fe356daadd36e2a0d2c2d5ae628ff23f6114a5d1ae5
       ]) (by decide +kernel))
       (br 89
        (chk 8 4 2 2 4 16 (p512 [
  0x7b44beac23dd03a2c44d78baf41f69d6aa7a2e55350cd7344d58e86aae49521e96a3635697491af1d2bd7a3dd175d4d5628576da53b5cfb53c7ba97432a60b2f,
  0xb815767a46d4343e9614e7b8f7c9c3c879ee96d2ca394d52e1f5d848a2c6c42c7c8fd3e0a35d1f2b66b99cd58194b254f735c90922969a27b9af0923f054b88,
  0x132d1aaad8f29e9ee305022955331cc53547a52c973dc35697174e87bb2c8f9ee3dd3a56c7b9162d55e5d21e9ea7502c510f2adee3ca96231d21e314792d5ee3,
  0x5153b58ca2abe3e1ef1f2368fa867b52dae46df61ee43e86205525155b8bc45096283052a90c3d176aa74a294b659ae14f4ec5d1b43d8a1eeaf33c43daa97576,
  0x28af74ec8ba774b0abc3e773d28a2a55d25caf40e3eaf9454e69e2366750e7b05354
        ]) (by decide +kernel))
        (br 98
         (chk 8 3 2 2 4 14 (p512 [
  0x29532dadc5c1ab41a5a0608b2eb449152c248197127cd15f4999754e561536875d11148a754a276d7033c453a9f0914eaf51229c81d342853a5ebfc53ced5305,
  0x59552f55e40c912f54e29c674f88f29c2f4ba9691e53abd2a19d819e82be3f5b2e4d751a94a7a8a28a52a9d7f2e6c640ec229ea747eae52ca69126496b034cca,
  0x13d09521e369da962741951d1457952912e440d694e68a27cff5c8bd1a5222f5034782a63e7fabc8f9fea58f7bea769f1fe8fada246
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0xd8887bd5d3b3ed1f0f756dfe99a7635e5e6715b42e8a182adcbd3b8488fb3e423de72514f799d0c4e91b4ccce234a29fe972be862671f9da9c8894e9daa60abd,
  0x5ba5a9c51852d0d4f29dee4ccf7a58f753d0f968f75152d297338bb44236da5592e4d93353b5c46da230a552d59e29642a9a7bb448db5f1a3eeba46d5d3eeb73,
  0xada826248590bec46d82a68553050ad7538f727c5393efb35c3fd2a90b0214ef72e4fb28cce344d7969aa9723a5361e6b94585d75034d885d2d5b28c8788325b,
  0xa8e979aab97d84793ad1156891895c69a67ae427d82a6d25ae1ec8799e4b96752c859fe90a5d72fb14d30642d7418974ec52e677921e9dd0d1b146978af3fd1b,
  0x71036594e87a254b7b8f235d461af3343ccf1e5731152c7431d0256c2e52e5793f2f40c33d3a54d2a5cc8444a3b4165982d510f7f93e3d84b91b67d3487a1487,
  0x5e9da5d96284fb5153b53a34aaa3625cff4bcf76594a9d54c1411e818b89f45daea1969206cb8884898250c5c40a7c2b65d3065e51b444cda219eea32d0329cc,
  0x9253bdc699ae082a55251f4a5457bb4428a6995f1f4250b23e84d6ebaa5c8468a12a7ccc90a6739a18b92248da424850365a5499a9256cadc6df619c2855ef71,
  0x7a4853a55c8d93a638d357ea6d74cd3b2e6063fe721eeadbfc7bd7c6794e7dd5c5394f6593b332be7d8d738a9e31c68a7e921f6a55393b2f4ecce1a69e95f2f2,
  0x27c7b8cf35d52cb1f6196a1a2c953ec6ba7e97091a27da42998711ae65b06
         ]) (by decide +kernel))
        )
       )
      )
      (br 142
       (br 71
        (chk 9 3 2 2 5 18 (p512 [
  0xbaf4519624ba958f110cb2ad4e43d0514a4f2d60641d0f458d116a55c0d4b21e8b888539fb1f4bd4b1ab0f21f1120f174b87ea0482a951157905345112958eb3,
  0x72b62a94a629964ccc2a6635cf243c0ca6ab6d19e8274ca25d036b972bd3f440dae8512e2776381a9562344a52f447da35b276a720e41e0668ae54635c2c50b6,
  0x2d10a6aa0e5e8ff5a8b52f512811a235a0e5a4655888553442a767a51a9613170d77e9aa0d685b5d5b41c0cb0750da309142fd528873443f68a3454a6ac2502c,
  0x35c6bccd0b0de7fb3e128b05e9aca7848d524f0520422e0abd4499e54445b44bd2448297afd43c1ad4e93a0f0952a7c58a5e35c6b91aa332cb15294532d2e32d,
  0x5a220c9cb457aa5122578d756d6932d2e2f4a3529031aabd206b517a8910a5a96251a961281266628d14b94d6b8c519e34e5e999fed719e4cdae65a5dfa838ff,
  0xb2ad8a17253bfcc54eb4456d07828d651844a74a31a24be4e87a069b112ab136a5956917faf48f8cb2c8659af4d19e83a8d0b29a9124e4bd2767a1e1960f094e,
  0x10723eff292b11648faac379055187
        ]) (by decide +kernel))
        (br 136
         (chk 8 5 3 3 6 16 (p512 [
  0x449d722a4ab0895297a42a7cff6b93343c9e946344d73dceca6d2d4ec719e57a3e3dc62b4443d73039e897215033f441a95623dd271a353a58850d187a958eb3,
  0xe88510768a075b20e8f9a2b951a7c5c8f61ec4a58a9635c58d04875142e4b16bccd3b52c27e72c581841a94c56889f172ad8ff4dc0c6291ad110a5e98aa751aa,
  0x5292f036b867a96650a36b92ea5688d71af0334425da281a953620cd140d8a1a30735cf765a2c315564592741e06314cba58628c54f29ea2a9656e670321ed19,
  0x48383af53a3dd4b29e49dfe49d3ba2c0c5353ad10ee68ac54aa7146af13a2d35315e3d947455e847daebd4290323e67b5c51b44cb528bd5aa5c81899bdc5a8b9,
  0xd10a5345aeab07fc0cd10d18fac5ae67a6c3fd1f6b99e5ea8c3458a5e844af506214c5558a33fcd118a68c1c894687d08d51a7ad10ca62837a3
         ]) (by decide +kernel))
         (br 89
          (chk 8 5 3 2 5 12 (p512 [
  0x20fa58c0cf705d55972a10a142b1c175a26293e91828c74f4f7316a298e7eb3cd527a7e9ab2f21e8521ea29726aa069f849394bc50c14204c7a9a8a6ac255ea5,
  0xbc53a3ebeab7555d4d5978751eecb5895331cd514ead9ee63cbc68a069f10a4fa5e6adf47bdac5a9aa29e0eaf84a047b8fa978c247cf75089140c9f629962856,
  0x3054a7676c723e83d8e0a24eaf43cd11aac797868894b5e070524f4b20a9da4eafb59bca7b1e4e49ca53492f63e47cab58d6b9387bc9c43deeade3e962ac9f2,
  0xb13dc344fd4ee3e57c1424eada77
          ]) (by decide +kernel))
          (br 83
           (chk 8 4 2 2 6 13 (p512 [
  0x98ba94608b9314d18290730443c87a5d03bd8c551a6c44982ab7f88525c6515e7fc24d5315021f44189630536204835599c8498268909304d1d09ec40a154abd,
  0x9305204b125a29b4f9d956a1b1dfa0732c5024684191a6b4e922d124e24e83e153e7fc0e121228127ca5b5c50b2cb12866898a31507b19274b69a304912053b0,
  0x8e31ccb4ba1427d3a3fd1f25d1a3fdae5c86094b7fb5d8e31c9741c4bdada3050f7415fe2150583b14518b93f4c54098ed50cb4f8fa6b93b638489834d68a922,
  0x3dca319e3fc7b9469732a347f9
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 18 (p512 [
  0x4a0e9f7f83bc143dd9683a5cbd1ae19f4d93a6643ccf84b44425a2819ee40d052a4fd2f5726aa7d4a314bd1a2a312eb13dc819a22f5ae40d0e295034fc25029b,
  0x75356770784a946291a2e475415a26a89743c41e0a519eebdb5882b04892a668cbc84c1c6b90f68b3c287055ae3e06c97a0a756891f83a5c8f8d1979ee24f034,
  0x4cdae28d4b53d8a3147d286b669d2f172a220d2260af4a58fa7b942c77e9031a281a5c938c5978819ea7c5098a4fabc3d85cd6ccb172d527ac5978a2b44c5969,
  0xa3493a0c558a3086d33e8ca29a2c9dc651f51a9720e91688b12e42e903a6b44c75494d4a53ba48d13057a266308794090550b5c8fa66cb2c4285ee5a461284c1,
  0x6d51aebd1fed11ae4bd337ea348b8a36b8d75e9aa9d1964b45092f8f8b8655ead6128108b2ad96628671f53e6391f23e65c0c9998e47d6b51a4e55865c9cff4f,
  0xadae4f53b12e83d4d721ae41b055b41da26f5edac2ad4b6b9963dcafc785ea7421ca31f5a2388bd344cb3ad14b93558220d172f45e994b48f765ab6853552e19,
  0x78a488a54ae54513a891526f0fd45bfdae27d8a4ec6f8383ab055b06b42dae21e0f0526651962ada74c5688a92ac839fa9f2bc6ba0e9720e1fa9f2a4a4a5c4ba,
  0x65a4465a1428c8384c1d3e41c4596283b2d5e2870f47caf28d9e24e9f35c6097262af4488c52f4d528907a0c251241d7b35d4b0d78faad2eff152a78de5a9fe8,
  0xa13f48d35c3f4c16b9aac731428d1a62b44458218c15a88d2d54252d4654a2ca1aadae196750cea1c1435c2435a3e65a2c
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 150
        (br 144
         (chk 6 3 1 1 5 10 (p512 [
  0xfb35c7dad4cb324aab5451cc987acc69a1e99987324b36ae9459596a19666b84a9a3655357a648713fdab4b0fb3452b5d
         ]) (by decide +kernel))
         (br 174
          (chk 7 4 2 2 4 13 (p512 [
  0x763acc3e8af25c8f1f54a058d1c836d20e35c7d9e946a588368a9449da241d66951aecaad452a457b1129aa48599ae68b044ad343469b7122b615e9923258b09,
  0xa1152d7161628beada92102589f50f41cc553af47d929a48b0d3c3e9432
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 19 (p512 [
  0xa2372f3dc7bc449d9af092a62951788ce457e9a88947424a71a6fb446a654e934b23e679ee5351153933297274184aaab535169227d5f47c83c25278ba5d7ad1,
  0x74baf4659095798e424fb4b973445535b8bacc27d0f4b982519662746093e4ba54b38b96529a9cae25362e9558835cf729d4a3dd664f47b23c83a8e2f114258,
  0x1f4a1528a5204a10ae8fbecd74e8f749d4b0ae8fbed2afd1ee1f681326e252ea220d712a43d91e64a54ab88a12c50692947d9f49d88ad4409278494b49e22445,
  0x992f73ec64cf453cd797ce49497197aa47da8a6ba5ca79ee314d797d2c534ba5e90ba59719ec546a93d52c7b982b092ea5cbcb15ec269241c4094214e6ba448f,
  0xab6c467227a4f612a2a96fd19288ad52e14a4bbdc52ac47b9625a9af114bd52cb14e41a9621f2720d4b629f615ea756e2a47cd71f52e22a455630f35d8e6585e,
  0x70ab52e9a35ca741e22a915e2954e3dca7445535b62c5c5cd2fa994f116c156c7bd343054db98afadc24a78af53d5b628952956b11a5849ea6a5a94628a7d4d4,
  0x8d4b27aa5d15fa5a4c1106a5102a3aa34f5096a0fa5aa950714a84d248496297a7a88af47eaa5ae29d3949c539af1147d091aea792735d4f528a7a9cd788d350,
  0xb8aa29162d249e892a893d9d85354f52c550927b3b50860af45e954a56b8d517194a9afd45452d3d49d4a52d0f7e8b184a844f62a2c4892854ad7a4b1cc69475,
  0x97a5ca5a7715041a2b4d4e55b107614894ea8b1458a7a53b5c609c46b9ee43c2a58af728ca2ac54ea5c442c68e978e24be9a294b11c4aa8fb4d6b823c81
          ]) (by decide +kernel))
         )
        )
        (br 139
         (br 98
          (chk 8 4 2 2 5 14 (p512 [
  0x55289cd34ab895064a6c0d4b2941cbea0f339ec44659451457ba073d7e87b8a584bf65e27a819ee3dd5efd09f7bc464e40c4394e57927978af40c8b4abf652b3,
  0x52cb1ff4d1067dd6c4a5453dd2f33a9c5794e4fa75221226b28cbd1228111657a551ea50fd3554aa38a4a7aa59793d93c2449d06558812448b27cada8cad9569,
  0x2bcbd3dca723c7ba8e7f84a9fe8151e534f0af2068b50857a2c20c7d5395e9d15e95408612854d4f8326
          ]) (by decide +kernel))
          (chk 9 4 2 2 6 18 (p512 [
  0x7a4e49e22bd21e4f92747cc7a4e799e893994a593a42a9cb97b8a724efb588c724efb56e5ea52fa49d45888af2a48b23d4a49d0f0830e93eaf28a977da5566fd,
  0x5e2bd3e5c52924e8f9638518e5793e8125249c91a2a9df6a54a8fb1ad2f24e304a91e5f6811924f64e8497d0be47b246bc468a49eca8528a35497df51140a749,
  0x65865bfd3e204ff35572252fb0cb3468a93a0c3ed3e8d88b048f829d47294e5f66588f2bc2f6862bed227d82812871193947849274e5fe9718269d2e3b97d479,
  0xa84a2a3e4290f2bdf665a3c2b906578af47e8a28a6aa04a9659a21e4f71a3095151f4291f7fa9d2e3eccb2227f9962850aa71728f0a77d83da9d027f851d621d,
  0x9a78b995e812a597291a32f15e819528494568cceb627a7bc9d4513ea3ab6fb0a6b44cba2c7c5cc4b7d9f45ce4ea29457d8cb8f8d15ea0c5fca3becd128e4e7f,
  0x28fb32c6ba2c7d9ae8d14d94a44b25350915ea7becd740a845393e9989d27cb49ae7a7b8fb29d6283142409723ec815465e3ec65a05620fa32b5d468f5288f8b,
  0x724fb55821acf710246a9c2ad161acab4693a2748d7d903658fb2be8d275334fae44f89f5154e222852349985f31e968b11aa729a9f6b9f457522848fa29d4d4,
  0x7921ca36a88f35c7fa96939ef473a850c9d4547c519164b1f665d3d0a978ff13acb3ec8f9f657962519ae27d722229f20d292233347d3a14e6bc9d7b4514e419,
  0x7197b2c65d142c97a938579f6
          ]) (by decide +kernel))
         )
         (br 144
          (br 158
           (chk 7 5 2 2 5 14 (p512 [
  0x392750ca1d1dae47d0729ad718f2750887a2ca6a7d97831aeb594549e8ea9acc49ca11f5f681ced4a16b93ae54528a52b0a2c4a5615662d542fb10fa1b2d2b15,
  0xae8b1aa9f0fab3166c95a96b0b95247d4b8ff4fb5d5b10a6b8791a5452351235d72a71ae2157244a6ca9a8a6b9075c8851f56b26d12b35e863c9c6b9974754c9,
  0x93a8a5ad4559971282b93259635c35596589
           ]) (by decide +kernel))
           (br 78
            (chk 8 5 2 2 4 16 (p512 [
  0xf94d255928b23e979169f65883a3c93a721aea720c1f6722e8e6fa6f599ad0afa6c2453946134867d14b1347b3485d6b4b5448d710aa73e90421572b13054b05,
  0x274edf6a91077f8ba9f538b1285452168f20e4e4b13ea8641ccf25cc11934350936185349f5b150d4e0c683ce552fb4a9274ec53a0e4391ec93fc4aaaaa912f7,
  0x24e9d9fe4ab2d4515241d7d12756e7297838a7c8b3e89b54bfca59757212726b5cb08ba7fae506614b924e97bfcd53248392e7d1aaa1af44bd
            ]) (by decide +kernel))
            (br 106
             (chk 5 2 1 1 4 7 0x5ea829b2b684a4f2f20b331031ee4eb30a6a849a172ff828bacb (by decide +kernel))
             (br 138
              (chk 9 4 2 2 4 16 (p512 [
  0xa92e8f4a87fafaa3d04a517a3fd47348c443e9a2774d7da047da0a1f56512d4ab15c96d295412c2549fe2bd4b274ed4258d39152cb2eab92761e4af5e8c54e8d,
  0x9d2f5994e0a4d157a166bd9da724ed392c56a29b2754d0b43d3b529f4aeaa42e4a2d364e17677437d8a12764ee8b4365a549d8af5296a2bc5493eff15e87aac5,
  0x9d90757a1e639f42d9521755e63c9d66a512f339434ec9a5352f50d330b94fc9c6b92c5ca1640936b33e8a525ead972295027d5aa843fd2f4cd273e91f51c3dc,
  0x93317e5e8fb5c4b936a73e85c90247b5ca7196af4492f4cc7fd247fa0c4cda64da3ca6a9222d06891275569ab28d343d474bd434cc42983273eae4cbc18a2af4,
  0x14edf6472a512a70ffa482269a4d55572102c12254e9b0fbaa88f22c9b136973e83590b551f435a6d12b3166a4897bfd491628120e40accfa6586f5cad499899,
  0x3fd3b2ac204fa7fd244f88554a861f46235c97bfd6217d6bce4fb035a2d5241cff519574d40ae4a19520d7216e28f27c2a5f69da5cfa0c44b1562597
              ]) (by decide +kernel))
              (chk 9 4 3 2 5 19 (p512 [
  0x89f7272a299a8631cd0c9e5e14f278f8fb5792c56c2b2bd0997a671b52a343ea9a11eaf2e6d62d59214b47d4a64b5e360a55cb5c2964e8dabc5ca4e4ab1d673b,
  0x5e9392783a3e49d52b912f7d8c28fafb41cb9a6a847d852e4f41c285e942fb3e952a70a2953514e4a1938a756e5ecb7f831c2b2870958da265a0f2f4cc5156d6,
  0x688b35cc9c83d146596668a9463a3e7b95e3ec68c1dfe20f3947e8a7d54a54515612667bae64e848a59032a68ab08b0c7d57274e4ba20d0715741162559532f2,
  0x9074bc7ba964e99b440ea64d365e47c7b52e4ea12829c88fc9e8aa70af28b1f3de4eb33e847e9a5ea83274e4a28bd5590947899c9d09c18af59a947ba0ec9a18,
  0xd092b659d2e5e1667d49c7fa4f079c829d0b2f4e55251539a09414e49ca4e5145cc9efaa5a1af4b590768a8650e1265ccc93858bfc258691896299c1c1ca8258,
  0x99384ba9647cf75c91f26d425391f29e360ff47c8f46e936d0d2b894258ae4bba9daf2f2d67da969cc9c47d7253b0aad88fc9e9b43529f45c9553e86f1553ebf,
  0x8b2722a5fe3532450e128d9fe2a4d7b68559ef434bd5115263a8a4b25ea2ace4e49e72a529a22ca9324b3978b92ccc940ca
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 89
           (br 151
            (chk 7 4 2 2 4 13 (p512 [
  0xea04829faad90920f496a8fa6fbe93d345535768ebd21e5788162ab71501c9f49d122a9529274a88106b29d0a3453ad7255fa29485c1c45d4e2a29c8b42daac7,
  0xae8b2a4459ae9110249df6af52bf4534d552afb0910a24e7b88b3dcfaa58287ba4e84a948162a8ed105d82847aad221aafd4f50224455d0c7d10f49c971f6d57,
  0xc535c458c557974a7bdc6790f9da4e3254154429d9291628c96b90f1
            ]) (by decide +kernel))
            (chk 9 5 3 3 6 21 (p512 [
  0x5aa2d55286494a8891f4ec156a15e4ee1e52d3d93bf44f53b87a0f0323e82b458a31c6494158c3c32b5c4ed2751e92a98a51af4b5d59e87867a9547589f62b29,
  0x26aa0a4ecd583b1c8594993a0f034a87d50c87a4e63971444c73ccf463ac4f715e65a06951038f9ee2be4e49c888141f99e41bdc57a7cfa1630354c914ec146,
  0x9e860af485828a76287bbf4c554c9d3968c6c47d0fa4853a1f496595d3f4ba9058fb1683a1f033453a47d2710f29c81952cb7eb249d51daa143409aa3ebf5071,
  0xc9c8297a4e59b81820cab9e9534940d3945c7dae4ecb39155467b4940c27cbd889498fa1f3923e3569e29e062763de82fd4269327629051fa628ab81cf4515ee,
  0x87b52c7d84559662b557d9e8cfa58fd7bd242d88ad75f6a3b1d5f2710f9c851ca793a133d514a3ce505a48558a53ed3c162a55569f150b5292419f49f2a69e8a,
  0x2a9ed7e06fd0ab416067b882d4d034f90347b14628c54250581b553a1a2b121c64a833d1567d94baf91e67c14a7a0ed50afa9ccf7e94b82ceca489737a131563,
  0xb036a91f57c6bc0c88b445c90281a923dd1f1567da9c835e8a93ed2afd11f8394953b5427ac951cb1a4c552e136970a55846fafc0c7b96d0f741abed1a98589,
  0x4518aab19e8f8191120ca12948fc0c58c3c6f09f284cf7ba06810ce7b9ae1497ba9640a0b854f867a1aac43cce8f7e862c15491477bd167a297538a94b19e84a,
  0xab9aaa28bd1f68e41453dfb53336afd15ee45553354fb87cf47e8b194f539ecec9d897b1aae7b93d5147e825e7b15b1b541719ec54fdb1a3e92af0ab5e87d4ed,
  0x2ac345634544422cc15d60715354
            ]) (by decide +kernel))
           )
           (br 104
            (br 98
             (chk 6 5 3 3 3 10 (p512 [
  0x4bd33236bb754442d9ee93c1c48a3629d0793852c6e774d1225344a91622d062045d53c454a84cf4559525e8bd1f65e4be72fd
             ]) (by decide +kernel))
             (br 130
              (br 62
               (chk 8 3 2 2 4 16 (p512 [
  0xd838873d88b10a9f0bacf528f710abd4b8a12a522830a33390e63a4e22d3612c69cce0e1f64d92a459062f14620d1620d0b0b5289b294f611c7da8c9b1c52e8f,
  0xda6c254de888954ce0e2e4cf3da1c5245f40d4a24e42bed3b1527112a5c9427b14a9b378a920e6b9f6a519f1126d46514ff1722ba157a972666389f284a913eb,
  0x69a94cf88a7c252978ed077f89f33c9588881b5c9f14d194baa2a228d03b215ae8392aa15292f4cd4519ea952e868b1ae49d9e20749254cf7f8ae236a5146cf3,
  0x20e639bc6385d4685d4aa944aa6646c441ce4e9995b524349bca1146951468d528a1678fb276
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 15 (p512 [
  0xb282a2d95294f44a64f3b169a2945506bb33889274ec8387bbfe5e62e668594b49d3ba6a357d1ee514ab9995193a76bd25e8494d5764e5f48f444ab99cf54b43,
  0x8e83d34889fa9712783a9676a913349d72509564f441abaa9c9c42b16a4cbc47c1c41d1a4bca747c9f429274bd2a4bd5749ea615d535ee8d2f69294a5dfe1069,
  0x85927664a69826f1ec4cef6859f6859799d1aa5055a965e1ff2f51467ccc857e92720e5d1061ed0797a52ff0b9baa6694a4ea289f42a948392e0e9b145c451a1,
  0x511338ff1079b289767a31c8f0c2219a447996730e6a323e8b1ee93a52830834a5339e9039d9332767f9cc8328e144fa0e20eb5ccd115164e4f53394945a695d,
  0xb071338fa0ecf93a5493a76c294b183515245270aa8cec3dd1f99a4f450ba60cbd7a154952f24ac454d1334bc7b49cce850b205e3d99d0a4ce22bd182a68851a,
  0xc48341e8b2718283860d14e32929283cbdfe47c4da3f330c28328cb3883998a329e8b0715651a9a839ec4f9fe8fa5e228d14daba7641d099995d9491f3fcfb2b,
  0x25d9b0ce19e222367fa7c7fc1c99a363d907307626742855dacff2a23fe5e45a666748af4750a724e67c28b914655b0453c1cba29a28e1441883e6e822
               ]) (by decide +kernel))
              )
              (chk 8 5 2 2 4 14 (p512 [
  0xecab13aa5c5251a1e49131d0617b654f4aad0ca49f5822447d5147baa52e17a88b16cf32d4399ab618e17e66cf56e72122ab1f44b99ea9266be9feb12f65f41,
  0xfe93a352a20d3326641a9d0a3dca35b488d144e94ead93e274a73c9468526622e3e97a557a0e2349ec8497a4ea3c88aa43dc93a8b39a18a733a15622cb431025,
  0xfba286727cea3dd2a3dc88ccd3b1af4b4bd82185a6ce443c8367ccd2f3d84d94b3dd83274ec3068eadccc7f8cf306ab2fa1af44cd1a3dd3322c998a33ea04999,
  0xa2946a6a345398e4595633d460a38fae4fa31c9b1ec9d11aa72ae8633d52950578fa145390e10ef729d2a3a88f12a3aa668d13a31e4e8367ac4539462c48d534,
  0x554194ab
              ]) (by decide +kernel))
             )
            )
            (br 84
             (chk 8 4 2 1 4 17 (p512 [
  0xf47ea5d43297d92f0765ca94a4aea4b8f752bf5aec72823ea862bca714f036298e4e5f6315336590332c7db3c27c6bc0cc75c8d765906a51036b9f663a5dfb11,
  0x4b14ec97a9658c545050228e2a1627182d248a98a82c0d4ebd1fe529432862a4556d1455060aa39fa22aa751e93271fe8a9fa4094a43d0549d074554e283053,
  0xcb3f52a19d052e51a254a598b054ea9c528cb2d5630704dbed9e2e4fb24483528204cad74b90720eb68fa910699ca82c540e0a52d2f282a5a5e40b14d72c62a5,
  0xaff2782a2a37a1e971277fa7ca6962162a35285090a528e25ca8dfa4eb5c2962a22ad756c8932d3ec511b49dfe8787b96238b5cfa21cd74ea6c8d89121481628,
  0x4ebdd4543d1f044
             ]) (by decide +kernel))
             (br 79
              (chk 9 4 2 2 4 15 (p512 [
  0xd18ad79992949c93bf4939fa99e6c4da76938a57e9f41bc958293d468d744b149996b0725249f0a3fd3d33b2e060bd0edaeb93ec950295aeb99492a9cbf58f11,
  0x1c49df6558a50a593bee9281bf44f64e94b54228912344690aa1282489f60a2932746d2a35e5f1553b1cae9575c48fbf64e2b693b15073f67222c4e54b9eb14f,
  0x1154a2e451a94d5409f46b9722e57a6aa2455857a84b98290e8317225e82a854a1aa50a95028f14a5594328c8f46c7d5ca562a2eaff19c5ea9249df6a533c7dc,
  0x9444ce0e6711a2554a579f542414a32f48d9274ecd6a525c8782f64ea53592967bedfa2adaa14b4923643a7a93bec4f469528ff1f6339ac8746ae45c8b92f5fe,
  0x2a9cdf856b90b0be94a2b829fa5316a48847518de389ac478e29b12a2352252aa2204b944b1447e7b073ec0c9392e6094a144bd25e93a0eff295723ec2951a42,
  0x458a29597851fe4560e31507b99334ed1ba799d4e2af3d3dc41596a2c9d0b52c94a4e43c6c83cecc5ccca08bd5e45917250bf54a27b1f4a5fe1c44793aa520a5,
  0x347e90a1c9bc8d628fd236b1a168fdae834921e28cf74cc2964ed58f8973fd0f19c315fea790f3fc4a6d2a59ec9d96314315412831f8acf4f783882b1462b2c2,
  0x8ad6d22c50cf3890613938bfca514a7fa0e0a28260c167ad72d619c95608ff38a9c4b8e220a91838ff3f44b883bfe0a52a44c1296529fe60c55ae0a2c1538a55,
  0x4bc5ad2238c1ca50b920ed62246f11a449f6b9212
              ]) (by decide +kernel))
              (br 99
               (chk 9 5 2 2 4 16 (p512 [
  0xe94940c94a662ca960a8d07d5288495e69d74294faa1ca5397da5543151058da7628e455fe4f55147c9ccf41c67ca69227a94a731527247bf494a9e55d4d42d5,
  0xa5a1a162528dac43ea8df6b94a86ba04591fa4bd3341cfb26694e6cce24ec3d7549a193d41cb91164b914813ea942bc8535d629786b5c92f21c2c6529caa6fb7,
  0xac52e4890eb90a4abb4d5caf22364895f4d5e4fa29592a70b11450553956830c23f432972a5325622ba81a12d70d6b940a3c5ea251a192aea0b2754c64ca4a68,
  0xa3ca18816ba2c6ba442f94e5ca254a4cc528a344a0a7ed2455a0c25c8b3fd62488a49f4812f54a7eae440962224aa23d7a504b17ea9d0a29e37d2483a5282884,
  0xefb059378c94a9fe46c1c42dae99a0e4ec94a4f85252939274ef0afb2c83ebed2aa550c14535027f825cfa44a9cab6b8812ba7d225f62043ed46829f43e94340,
  0xf73940d1a3fc6b9f7b142a9c8da66830deaf9f683a3cce41cd70973ed275ca0eff32454d2741df61ec8d6ba9c2143da545958a94fa06f60a748d0c993a361dd9,
  0x9c7d9af074784e5417da072724f3b4cc589274a53311b9ca52ff266c94e9274a533528b12949ca7685b5c939ae7fa9d1a51c2835a2cfb41d3313a8714a4cc6b9,
  0x4b8f68f938611ecc10a72bb49528c9429f452575bd95da5d0e5e4a494929a7a3cb4d7d2f9db5c41d164389d1117d9ae52a346ba154e2447d9ae9d2bd0614a67c,
  0x29e304975094f0f282a28c14195e5f4c912aa529eafa83830a5c2d1e932713b390a58191ea78506be79146
               ]) (by decide +kernel))
               (br 94
                (chk 9 3 2 1 5 16 (p512 [
  0x2a8162ce6360fa6ac7d4329205f1540883aef3d20e87c0e22c50d63dd09a4aa6d79989b1052be12fb35cc50fb35ce2354ab46c38b5cc57e867a0ed584d265ea7,
  0x630440d53b8983638a90f88cf481a0e6bce459e4e87839c9d0fa9cee3e23c1066fa791ed72a2b3bec67cec81a92126825251540d0f9e96735e771f0835260a2,
  0x5362a10a5144a445791f51e2a5ae9b4162d244786f51c814458a3dc974edae0fda6b1507818a5bf42bd02c527707a488acf4fd2c4a0d2df60f68a9aeab3eca4a,
  0x92ad58388fa4e9988b44c54711625a8a1aad392d60a245fa970ff97a362c48922e2a7ea6c2e33d4162a7ea95ae297713f435c8f213271cc82ce54a584ff1af05,
  0x48fa0e99a5c58a6dae47d8a49c4154a3f53a3f4e22fb5c267154467a2e5630747c0c535fe9d99e33c7ea5d2743e5e5142e94b332764f64e9c8b15056199c5499,
  0x95b5ae7d93347c9c90a27427a3d73072734d1334e6ce9dd6d8a315ab3d07b47d2e16d6323d365288f519f61029556c83941a6afeada3d8b1523e6a9051332fa9,
  0x1b5cce4b1a3635cee0ad707b45a0a83852c1482d2c48a0b2f47893a0e773ec93a863560e3da3d2a44488bf4a59ab4d4187fbf5053deb6c50b1a2a9e7b92f46d0,
  0x87abf2f17b4ec889626a88f56e72a0cccf782c1c33c9714aaacbca294b4b5c9364182f23eb2ae42e6872f12f41d
                ]) (by decide +kernel))
                (chk 9 4 3 2 4 18 (p512 [
  0x58a88db5ccb1eec51fa9d3384e90efd1eec51fa62a94fa29e93b2c5186f47d221750a2146746b14ee43cf722a829ccc08a53252241e22c520e40922529f52aa7,
  0x975c96aa5946d50b121dae6a98a7d408a3ca53320a94c546b94da38fd58b2c99a52c51159e9626ac1d163549390e2aca56ab2c7d14a2233d629426ac1d2a8f0a,
  0xcf0fd5095652b5596951724d83b8913ec7c3993a6f4587b9f43ea6d02c52924d94d658b211a51c54b106b28d05a4a95ae25c8d12ecb678d53160e14ad7314214,
  0x6bec589eb5cf74270a6accd0f2be87a3e97658519411ab339ec560e2348d90241596a52d40f2d78f9fe970c141e3e871970f14a4bbdd368b14a6a83fe3e99a4e,
  0xf153e9121a6379294ef463b5092e2e5054e9330d699a5250cf45ca8c5341d4e529a4a77052524ed29828812454646d339ec554a252d708e948a57e93d8ae1441,
  0x65c85c9fed732d2e28e8fb5d9ea51ae1fea321c3c8cecb7e96a19e43b2c87d2ca36a85190e58b5c2f972a5038a34a15190efd354fa811fa1feb52e4b98b5ab8c,
  0x1627ea3419e6ba366693b2d070ca32d3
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
     (br 143
      (br 150
       (br 144
        (chk 7 5 3 3 4 11 (p512 [
  0x364a545591ac690b51959514a993ea3266c1398bcd66ba11a4fc1d9a2546794f45132cd2ad5232ca4b0b2919a4693529d0f4a8d7c2aac43cfac28cb4aa3d2ed1,
  0x32435cea539969f19ab30ea64966a914a4faa627e8da94b16b9f6564a52a56641c2ad1b52962d72a6b33a8975bca92a6b
        ]) (by decide +kernel))
        (br 104
         (chk 9 5 3 3 5 15 (p512 [
  0x5aac8f2e2256b28ec5c475562cd1f0f4b89aaa64fb044153da2846c15590ab3993f1db7a5cc5a88b156432e2e8793521f55315576f2b25ea163e91a58d8672fd,
  0x49591bcbd295271964dc3c3b89e59a9d5641ca712a2f2644a99a589c465acd1e970d343d223c8c1518a72b29eb04e64f4f728e4e11acf2cc4faac45d15523ec4,
  0x61566ba1ee9f6694f1ef495e4aca8aa7549615e494a5426cc6a6a9c7b8e6cb93cd47d9162a4a7659355857d5647d29427ec26088b32ec6438e27315c65936cd9,
  0xa8652493612bac1292a9a647b916b39495d49c69a9d0f23d56a51f685a8614a93b5d5610b83a8d0f22d1f3f0a31e47bd3569a488922ca5116c127ce62a2b1a83,
  0x24e6b94e33ca743d1e29d5657d5114953d2266d0448cf4df6b085b14d3a4a4e2f4952aea7ca553ae862d255254d4966d6446ea6a2834e8b0729cd7a494927a93,
  0xa2d7d0b073510e329
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 16 (p512 [
  0xed36970afb5c9ca086ba2c2f92a6ba5d364fca0a0b4962c544ba1e9c8c95ac974bd05a4bf56618ca322c9faa655b4d5f18a4a4fb50aa232ca14b9599cbf62f3d,
  0x59416c23eea2fd19a3ed0f4085855e8f46d23151168793f5260a245418ac7566c51516b98a0914c8bad7316929f824f63a4a82c51fe8da7ed78a8a7cfd4935c3,
  0xab6fba48af355079cc562e56427ea1abe4ea499a5b559336a27111623c6512c9d4a4e22bc8b3d85b22d32911167ba1e5cc9b43d224e48b8c93dc8ba489fc5e73,
  0xf8299b4919b395793529a584d5a4c5682455aea930a566c242d15a087ed64f79caf67e1ee51d8410e81b08af28e52a95443de7ec2a9b3910e7fa9a66ccb19aa9,
  0x8a53f54145440881c290b14b0512315b0852c16a242e834914952959245418aa3b355e850d85412c3155551d20a42d354a48290e51dc4839ee7ea853e414cb14,
  0x388a9528da2c43e7e9729ea2abe0a32ca792ea2a0f05205eeb34ad245355e53843ed6529af4921f398a88f048d76c2248c2a50213554a28ee243e723ee83154f,
  0x156baf4829054551646d156b8a153df60f7659aefd514d54167ea91fe9a8ab6b9963fd5256465d84b1ce4a915965a5dfb1708953df6b09ae1174ba1f614bdfa8,
  0x35cab59cfe0a304a51f66ba5f1720a49df66baa452a5e6bacdfa24ecb53cfb14fb7a82659f7050fb8294666c549aa4e7e93e42c9f94aae92f0541c4595652923,
  0x1cdf656c7d32d6a3236350d1b1f75b1f654966ab669ae15660bed4634c66accb5588a725c7bb5cfb1f65aaa42bce29a89b8a8b53552e858d5236b554acc42d5b,
  0x4d515127
         ]) (by decide +kernel))
        )
       )
       (br 142
        (br 136
         (chk 8 4 3 2 4 12 (p512 [
  0x9a2a3628f729c17b5c25e1ea6b449a9a232e1e69a7c3455387ace7aab13526d6627eb31529e93e4f66b555c89aaccd30b37ba7a5189d54d5156d699ad558ab5,
  0x1e9da9da24d49dd5455572a3344b15489ea8c51b453ed30a7a0a1e55535282b33290f529351a252c3cb69a251d05720d35066a13f56d3b35aabdccd27e9a955a,
  0x9fae4588cd9a8cd2c54ad113e4bb2c4d4b37b99a2a69d2e51ac51a21c466b14b3a989edc5728f27a276f71cea69a93d136f76292718b4120e8f276a0a5ca0a
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 17 (p512 [
  0xb8cb564a91cd561dd3e1dca748a952e15999b26a68fb0543c7f905a1a1eb790f9ad54679822772f69a06182306a2d3519459f8cd93d24a68cd3161ea2ce5fad1,
  0x7e7e33c65c9c55a1c6297a52b42a1a9c658adbfcee538a743d06663fc48b0469a64b79520e37f29cad94f414a406d25fe8d0cb839fe4590f9fb3439996548733,
  0xaaca5499da5e2a34d818d3053c0e9a60a1f5111b299e95d29ccb1824cca440dfeb5cf487cee8234d2f535414f465a7727a29274a4ab43c8799e8f0e221e1eada,
  0xd5f6b24e2069b4ed7226c459a7716289b34d3b6b89f2f4b320ad755862acc60c0c2ad353fd5e60a7d974117381a922928be2da7398acf40e669d464e10f54d67,
  0xd272822c5aeb920ec55e90f40d4329ec506d65c9d662949486baaca340efe4cd5f6b9f8afa1ec532c55d715590f6592783d8c5c98a49d663066b3b2ae5b67e2c,
  0x1381a4b361e524bd2cc5267e5d17aaaa93593fc829fe3fc43a6485aac5517a0b145399e4b9851f51221c9726d1649ca74f8a8a4ecb1969b6b8912d6a4d358a26,
  0x9031522c9665ed44ada529d90e26d4f494890345ca496db4a94a6a0e2073f2f452d2523054544ee5e7ba85a6544b31334fcde2073f509495f447a9523054541,
  0x5050f244b19dd260a304698cb19735ac8a582d244d8ff40c5ab2e83558aae42ae7ea493f4cc9fa937d3787dac94d7f855d64ff5e87b41c5d2525265e29e67035,
  0xa66d741e060d749d074fcde136ab52c1435d5715598cb9ad549794f1dd7a818b187835d59aecfc598baac9527f8a9658cb3feab4121e7ba0657545548fd40e5e,
  0x19a58a0b4120b0f45c4bdfa5aa824fe0ad720640d073dcd7196ab828acca4ab87acc6b9fa28297a9294c150f22a9f
         ]) (by decide +kernel))
        )
        (br 138
         (br 83
          (chk 8 4 2 2 5 14 (p512 [
  0xac8552314314d563ceefb5e82b745ab9a6fb8b8c532606a31ae649f626b11be8c51a662c0cfb14957accbe28c5497a59b167634cb098aa903b69957032cd431b,
  0xed429716b3eea64d47d8fb9dd4d7a5649e993454bc52542d51967d92e0cc973eec68f598bd24e54a8421e9dd4df61f7272a5669590819957afbecd38babc34c6,
  0xa91057dc85a7270f2699032f51a26cfb15640ca969df4549673b16660a070f5c87db4cbd414a99673b2ea60c3c49c4fa98c187d252a1ae659e4d30c669a2e54b,
  0x2a4c139c0c3eede136d73143caae06142c51f71707952c852a095c3a2efb2ac4ab153e414c54ec90d5552d320a314c135d7a1633ba7683bec62aad3e548fb314,
  0x314a918a489e49a98a5052214ab9608c510e91
          ]) (by decide +kernel))
          (br 75
           (chk 9 4 3 2 4 16 (p512 [
  0xf818b921efd34d3e32e2e32c6aae55507d5cc15521729b153a4cec3f50f6ab2c82b5d6628d0f1aa3cc9c9ca4efd13e2549f529fad321e9b0955c95e69aa5f6a1,
  0xb92564e7e9633cbecaf35cc61aa18916b92bd5248539555431824a8b72740c55b5c304797dc3d36b31361826bae4cb5299a162b932d2a1a7071fa69b5c4d916f,
  0x2c8fa14c6f4aa7ca0c5c4f5723ea0e8b46848a42ab41c189214148945ae55243c87aac56541415728b133879af03116a94db2c879f627afb35c2d9166b8ad2a0,
  0xbaab2e45591a4d94626d2b050ab26e7e26d16b54493f34d3b2e5522a49b27656cb94eebea0b4c2f5035c88b4ec9b4ac14fad71164f882c0d174a847a0695172,
  0xd5234da98b8a9182894fbec485a6c5ad64d8559ff4345a76324b55047f9fb6f2423993e3fd169dd0e9216a1dc6527d56b5df4a1882a34fdb5a2c9c93e90ced72,
  0x2d454a2d0f11ea9a06ad89092289829055a8894e52787a6c5257a5acec219564484da24735e8832c29db4
           ]) (by decide +kernel))
           (br 80
            (chk 9 4 2 2 5 18 (p512 [
  0xacf4cd11b304b59e9ae629734109d9cdf665855bed5e292ff699af214f8d519b41414336925ca0b3512ab89552e4ff559af215489f1496a9f62df498dabd6727,
  0x65f634cb51f483a2e3b93e99946ff5c9479d8d52ac3ed362bcd52e553594ed6614a4fa6cadb2c52a0ab920aab6bc84146ff7d90f6587732d5e6b85d1597d9326,
  0x62abc699f69f8baa457905196325ae8bcf53b15e6bce5fa22c57e77073ed3635505192d71aa8dabd52b32862bcd523eb27f9419a9172a5350a52acd39e946ff5,
  0x3eccda82d35cc5c658952e672a48c935d419986ba44c518a55df66b9a76114766abb419a9071dccd196cf34c174fd3358a65abca0b5c67a8e7e32cab3fc254cd,
  0xa6aa82b91594a946c59cc0cac99a55e7a9fa662bd5f50cd308b2555e41d1ec50fb5596a9f16ad7a0949304832542c655ebeaf7d9a64cdaeab32d419c88d314a3,
  0xda0b5cfb1fa6b8d7628abd7cab2b30f28e83b4e7a15952946d751cc943c6ba1c34dae6aab2b99a8b5095588abcf60ad710e6bb2e822aa4fda6d75050f41c69a6,
  0xeeaf22ccb0acc155fa49055f55
            ]) (by decide +kernel))
            (br 92
             (chk 8 4 2 2 4 15 (p512 [
  0x440c819f4fd45c54a362a517559212ad173c9dc3e9fa876b834d27839f4fd478fb0d33ee9e9cc1d172ad7a46c88a421e4aba0b5cfb1f65ac5c5e8b645c1d3ea3,
  0x1d0e294952ae4e08b838ef211f6839169f398c5234733ee2e8f03dc1d1620e8b428792cdae43c8535d0e1cc952ac4da2d1e136cf1dc2acaa8532c3c9568f48ac,
  0x46a4ecb356424fccb46cab0d72d66b031071dcab469aa629ce8249df61b48d1828b40c409828715290c9cb19ce1e9f0ae2149b10f4d9a68b0d343e424ac0e0e4,
  0x6983bc1cd75487ea2c911dd6621e2f51659c1c699dc69c9d364847d8cb3ee429b2d487acd06cf046cd5435a87eace0a11659a6d031f68d9aea967a1c32c73888,
  0x1050c14854a549212a5a68b11a308ea4088b1ccde4f46f1dc27a7e8da2c8b9ccf665aac378ee83a1e
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 17 (p512 [
  0xd8c564d147d9961f517c98fb1f753514a2a435fb1a3c43d02d51f6152fba0a220ee2650efbaba8f1b5782eb1426e0e3ba2e8f2ae292a0992956bc6c9eaad16b3,
  0x504851ecee32d0c914a8699059fd0d1218a7722428a428541a2d56d71639399e35d0721ec506f8d8b541d174f99e5b81877264c11ec3160f3b0a957c486e7277,
  0x5058f9faf4818fd2f50362aa4a4a2214ac5224bd5260a2073d2f683358d88918abd13545e225868248511414832be82db4cb9edf45491a7e9367522211a77194,
  0x491ecd35296a954598a56cb534c69a2d3e5acd3519594d47fc14c928264873518c94393597b149da22649fe39cf68a136d309f69a833918a27d05504b12d692,
  0xd24ea59ec84c5099a86b5056fb57c5d2a27e8b888a549162abd523fc43c14c922e8f43d161bc8322d0310f2458ad522e8f22e2246f20d5e87aad3ecb09234c9b,
  0xed5f355487db34c9152a322e2e87117105419f73b0f68b578c9478951f6414fa4da353e08d4fd4caf3561e9111e6288723c43d56679fe47843a0e8d26c57a7ec,
  0x5ec615eab64a3c558bda09363fc7dd04a92d50383882a82bd19a15e54db622aca83359389508d57a06698dad499aab22e2e9f21e29288abe4e41c2e8f6af0d51,
  0x52451a833f54c8b43c2e85191a9588d8c8287b45a5e4452aa9152519412046aa3556156954187928cf6505171700ca051169a1e41e062ae2e43c82a1f114
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 136
          (br 89
           (chk 8 5 3 3 5 15 (p512 [
  0xa970fd41482c9c93a73559f85ea242b9024e8ca44aa487d0e6a584c98b9175148da2f3908fb19219da364a51b12e6290e2b7d8c5a08973160a9518a9aa267aaf,
  0xd275a88789d9e90f9cbf445d7a2e53b3509f32e0a9ac9da226c9e9a264c15122747bd6c5493a71669733ec82a249b1530707d305354d8cd388fb4d5177ecf52,
  0x5b41bdc82a36878158e268a424d82b26d0b051fac96b90f23637c14cd20a68aad0e43d8a26d0f3150b3f51b47a2c2161e3f47b93f3f2a521828fb214bd45e6a5,
  0x49ca98c58392a9f05c5f51c27d729e8cb8788dcf59219705043438f62db14439553250f2758a6b8c54dcf55609e87a1cc386b55a1e83a7d6a2431b0c5ad996
           ]) (by decide +kernel))
           (br 75
            (chk 9 3 2 2 5 18 (p512 [
  0xe88760c9e1ed108ba148f5c93db693d488cb1369d9f6bd2d428a86318d15b4a188e19ae53e27c5d3e8ee8d17a5c9a28b1aea297d68a7a951a24aadac2aa60a89,
  0x9d5614e6592a5e99a56ca76993b65e863ed53050cd34d5654a865862f3526a66cf6824ecc2ce49d8cd415533507b9833b7e94a13a9566a0a5653f55d0c9a9354,
  0x3b11aa95bc5389b2a6b6d31fafb27e69c5e6a1a67daeafd4d432e0a7da64ac887339e93f252479fe2a4e30566851a7f053ec28d3f829f7210a72a49f82ccc66c,
  0x13e45c1d3d5aae4998d729c9b9d89cb3df617a22d1a5115b698e27e9f47e96b6167645aa4ad9fa939dc6593b49da67ed843dd163d93b243274a6c343828ff515,
  0x9f69097a9f14165c5c839361af434a93527b0526b410e6fb266879437bc1c99a4246a4e7d5e83bc150f3ec2f51a3882f074f8a309d7d8eefd1970541d523f62e,
  0x1056baf46b
            ]) (by decide +kernel))
            (br 68
             (chk 8 4 3 2 5 17 (p512 [
  0x1451b4d0f1416b91ebd11ed112dbc7ba66a2885347029cd0e6a1a34d5b4bd10552a8a3dd3e6b8b92050e51cd552214adcd4fb8bb149e9f65488b2a60a4d57ab5,
  0xad7d13693a766585720ccbaaae5530506ba0f6f20a4acfe7a4146ba0a43a555b68857d14a28db2717a7317a47a144f8175ee198af439169f419962bd1e2a2bac,
  0xa6a9dd16fe41cf6274a316f7ba3651d152ab993868a7c7b0e6a71f6ab0c64d8a71bda2484d1459074f53ea50b97da7426d7a9a8bd1b49d90945b4a550a11b552,
  0xa0cf44f49f485a62e61ed10d342bec69a6a34c9aa8c6d22da235c5594a51b4423463a1a6a4aae4e6254a51a6bd2369d85e
             ]) (by decide +kernel))
             (br 139
              (chk 5 4 2 1 2 8 0x15713d4e58aaf0d16087952a7c34da25cc844cda25c9072c3352a5396299b410a7699f769 (by decide +kernel))
              (br 79
               (chk 8 5 3 3 4 15 (p512 [
  0x792141d07057b8c50b64eee70520efb13b829f68d5189a8bd41e0ac5484b5578f755850da262cec829826294a5596c688b920cb56798a529cc4fd0762abe1e95,
  0x8b073f4b97d8613f4c509162b4c35a1e7318afb538d10a234d973ec5f32da22f4d16295f053f4faa52ae33cc662a1630f05938b93145f6861a33bb99852367d3,
  0x5499e47908a196a4e99e54c14576de9fcf4a39aae43799623c7726ccb6288333c548e68d5c8cf26c733c88520c8f698d10d632cc257c1c68973278793d5a8d11,
  0x7ea7432cadd0e0b0711b879f6cf27a2f4564cdb09ee4da7b7f418f72beb621d9617a688bd46c14fb2d60ec518a24ebd2a468b3caab060a41439a72bd9e92724e,
  0x8569a8653c14fd32c
               ]) (by decide +kernel))
               (chk 9 4 2 2 4 18 (p512 [
  0xfcf7296ab0513633c67d54a5829a2b08a729547355c9052aa82ad6af35c1c4da2959a1ed3b3510e0fa69aa8d755853c151a21df666b44838aac159e6bae52aa9,
  0x9a82abcd79f95515e34c4ed569a7b2aa3dc7757a966a1570f10f5399e52852b3c7e91aa7aac145389d678cb52cd446b35a20f787a1ca30cec1ccb90845b3d3b4,
  0xd10798291a5587e91b056b84dadf4383ae52a1728dd55935bd0505791f3db7d4c295396b95f35046c7382b5c8f4ab458a136b914a3c91ad1315968b146829611,
  0x1ae5ead4c911eab5184141ea0aa562af55e9526a698a50f2cf3dc0fd20c154aa09223f546d72d4b58474dc1d724152118252a86588b1878909468da82d75599a,
  0xc8291a558792ac86a70ee43cfb3154e418a5559cd7a156d13ec3c91a1e50a214a1c1c55982770b69b5cc1468a362db364214f3b16c4687d378b77324247a7efb,
  0xf24e87905539bc20aa752a7e2960ed30b929cde41da67da8d1e1822949939a9cd7172a355b44538a716c7314e87829f60f2a72c50a628fb3145b3dd3a2959a2a,
  0x643f5a69d21e2150769a354e14ec1314a52f441ca546c529fb552673d428a74680f4cc14fb5183da8c991726698b732a6b593613653bf57258c3c4ebed0e14f0,
  0x4428d4efb0ba26dee26d2751c1c469a641d4182857b4cab5190524e51abd0f35c4dbde7e3dc41425b7a953f21e9cd0e6ac520a5899e5c90f08552b4c214d769a,
  0x7b2
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (br 126
           (br 156
            (chk 8 2 1 1 4 16 (p512 [
  0x53ed924fcd121f4358d6b40d673d0c55790b0697b9612859b351634d1625e8ab538d13ed729ed661e42cd13ec7b43ccf698d7314629af034f59266cc932dff55,
  0xd850a5e51c0ca790364c5cfb52845d5efb40c7b99a52c3e7e3dc5862ea4bed032524a9ef0f59b1450cfb0a525d5703698c53461e1a30f678fb43c58b467e35cc,
  0x92fb17214e66e2e7da5da2d30af3362e2c4f73ed351eea6d2459a7ed1879170ff4bb44b969a8456e8a9a9495b69a344f722f2fb4b5c35e6a6a90f65b24326be7,
  0xab1227b962b9066a4eaca5cacaad3f9ab446567e2c559b08335599ac3d17515a22bd0f1a2cd4be
            ]) (by decide +kernel))
            (br 158
             (chk 8 6 3 3 5 14 (p512 [
  0xb105659aec915e49df687b165219e122a145d3f4929c416924893b21e82ca46ad254243d72cb29260aa2d710f265054299a20a4ca1692d114a7d8a565b266ab3,
  0x729e9d881b16b264846d43032154a3452e3dd5932412e067ba446592a62a2c6b94ea52bca9a8a9da5e924145c4f282becd721eb9ad236ae40df3f8297265a076,
  0x6a35dfe12ecb46c4e99735528c529468cd4688d19ad24b4a6b2969881ca4a725c428972145592f499ab44c587865897509a3357da7c5cdf61a38b29efb3266b1,
  0x4a4edbd592de7f88d5ca14cd9a8852346792e4ca9ca692eab19e285024c882a1e4bdbd1a28ca74299b35a4b446290a6a55181949544a890ad10a1346ae53b2e,
  0x19e99a9c972a658e923694da8c1437ae6284a7a48a7a884da54b969b5c5295647ad29f9335a53fa8869da50f94b144298a61543564c5538c12c596
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 17 (p512 [
  0x2ea79944fa069b65c3d72081b8942af35c87850a6c770814dd254a1cccb29cf70310e54482a1f6108dc9df687d255e40d0f53acc5384ad652f578a551c5d8b29,
  0x7e416ba8b9f610f5794eb327d17a793540d36cb166819039fb5d4213f352cc52db41c4ef492065266acb2369f93e59a2efb0e65862ea79f6d31494a9620a92cd,
  0x599927db34b19ae3eda27fc5c668caa5508a7b4c34e2eb7a8d5943d735127e4dabaa79673dd1a8289b2cc54a1e45d2743d974f7d9ae29e4babd0f29c9ac9c87a,
  0x2048f6485caa74d34465b061f4f2b6214cd20b591ee66d5465c290f27c829a6a728cab21e43d6643d822513359b7853b4e2e166429ff855346aaf2235a291196,
  0x843c3d36fb0e63fca7999465accb50ec232d3628d2726df63452f6990534aaaa9b5987ae47b9a621ca7659ae19eff2b252ae6ae27c5c68aaf28df63ed5bafa4e,
  0xba5c3da15a2d3032a5450a6d5646c2ad2e93b0569335a30f16165b2468a764a8d1a2817b85aca4e66b461e32d92b315e678509dd4e19ed165887a2ed124ea14f,
  0x8d5644baf4cd07fbdeb6aba64514556885592ed148a543fd2ea12dea1a7648a944d8a33dd4211e14ec29cd836f266a6aae8
             ]) (by decide +kernel))
            )
           )
           (br 158
            (chk 9 6 3 3 5 18 (p512 [
  0x624e81a444fa858a13e679ee952e5a22db2710f4f8284e32757b14b5c1c2ad1b22c9f41b5c8d956d1a8903515691ae35e367db4caea1e7b95d40daec5546933f,
  0x69b20ec54583044a93250983292dea7d064f355255e26b274bd5350d4941cfb34443e766321ea2a4e68a069b4bacc509720c8c9d5efb0f7b5a36d75996b2660,
  0xa1469a654b4924e2ba92a1ca68ad113e83831557353445caa61563b50e6b4124e68ca44d50b497b858cb5d7d0f65a37271ae9b1225ab16061a2871dd071ee8da,
  0xb06521b422af47110f4697a12cfb48dbc7f9a61ee47a6cfb3b9449aab25e95d1c6a294d0c5ca9a4a5512654a7d4b88d28646a9ca512752b2c57d9eac8af8cfc4,
  0x3812d62793699a1e9ab3c428ee53846d1651b5c8f29e0699a1ea5a48c523440c767b14ec11276b94ea529a576a34355885161b4d8c93a86cf14e5293269a869a,
  0x4493d06664ce873565a7c53ace5093346d9e33cbd316b23034d16c7ba377fb592723d0e2b2c9b05859a8c12c44dad63169a6088f52a9c5895f43d4acba88b912,
  0x3629c954e973359d8b52f452bfd360a1a8a37355594f5041dd46a897750a958a5060e29a60d9ca6c9d457d8b929ccf5f4ff2bea511a971fe5654da99279d8acd,
  0xa7a4a944d8954a64e5a68a2e4458da5129a7d6ba5c305ae628d70a9d65356b9f69d316825ac46e8aa8b5cfb31692bd2a2939516156365467d066a66e06235272,
  0x8b196cdae617d5109b50913850bb93608b530460a54b12a236ab2a4a869ad71ae53889a8b1435d423b8d71dca73d8c1215a5274c59482551a6993651972d7236,
  0xf73049b19f295246099e5252a544251f5126d10e
            ]) (by decide +kernel))
            (br 98
             (chk 8 5 2 2 5 14 (p512 [
  0xb11e55b44bd378859749d15666b4448af6b22ac5389f54d35fe19a99584566c24c93a42d7a42da2265533f9a868a7645974244d146e4f5919a0549948cd56741,
  0x9d2f8186aa924d53f3f2955227c1f51e4699a43d274fa943d8a54fcfc43a9da213557c9d0315e4fd445793e9113ed107157a9d67290fbb6907335a22757a524f,
  0x63449f399035e8af3dd9a4ecd70949da0c6693bb0aab5b09fb0966cb09d3254a59a9c3dd9a5ed26de292aa95ecd574bd27552196b351049528e22442953f3f2,
  0x912e45a99a344911af5bbaa24819ae538915a4da66a946895e5393b53e1eb32c26897d536
             ]) (by decide +kernel))
             (br 80
              (chk 9 4 2 2 5 17 (p512 [
  0xa254ee564b12c27fd057928649ec35d14a6524e2834d839dcfa40d594d450eb24dc85291ae5893594a43554e8f72549f10e9a94e4fb5cfb1ff0720e7daa51ab9,
  0x324235477a48b6aa3217da6a206b8ca51b2ad4111a83a867bd6c22c7d468aa25d5295688d12da9a89f41c6c28e9aab14d68a068d2829aa75af3f1610254183a6,
  0x3b3dcb50f746d0f35c97d7692819a27d2da1eed140cca48b3437a765240d27174d1242c09a2334d52767759a086b96c6ba2c3459b292066899a549f71b2766ab,
  0x276a09371b28e425b60614e558aac0c9752d34b50e6304a529a25b7a868d2b29d9a8a68a7a0c0c5594a9f2365594d53b464ed71a2a4a761af3b49cf649d43539,
  0xc1cca32ed35a2334ab953497d8f721c7bd2493916439ee3dd46d1292fb12a3dd967daa51a0b4cd4e83992f032a4a6d249f08da6b44fb53cd446ca5a883b9329b,
  0xb11a6689f29d4b3b24ebed0da281ca43ee4e346764ec4899ad12e8cd12990d24fb0193347da6b45fe40c66d556119ad124efbacd0421e9a534ff29acdaa854bf,
  0x1073344dd0d514bcff107aca5f491fe5544699b5150e66534cd1574393b4468becad9f625c46a9da33b0ada94cf41d43a488d2950
              ]) (by decide +kernel))
              (br 92
               (chk 9 5 3 3 5 17 (p512 [
  0x72c3694fc5bd03ad96f9f92155cb3a096fa4d649daa57a2834f22422469d6507551031d88958559aab2ca93ed3a1a6a765c1dc87a9d7b5721ecb13a9fb5e8735,
  0xb0c1ee220e68b02b0d66af215298f16b59252a0921b8c9c9395b90d0daf3f0a51dcd1ac952154a543e925a855b5c9f224a71a2448945252968a42a9468a7276d,
  0x6d42cba5b4bd276b2274839a24693a6f94883dc5290a0ace7bc1cd193dac13e5d354f72d69a16bb3a772720ea95e93b59908d12168d274d396a41dee29a6095b,
  0xc897fd34bd688a913b591bd9656c9b17d50537592b74949c536be65d5f2f22f555bed0eb25564ed11433e93a4d818db4a593b2c46da33b90ccc9d9a27d9071f7,
  0x2da5e93a536425a844c84b3b595d2f4b527445acf6b1a246ca45e91a8d9662cd3649d13213790b49c8d29b1b2cc9b224909a2292d14693b2952ceca48870d349,
  0xeb194553d41207270e2a9b694914583936b5c84242ffa0a8b5d46841a6d4f5853b2914a274d323469cbe425ac65d8483a952920e2ae427593841b2d6b2961f43,
  0x74832e890982b4db54527442c9d83ad26fac8a6b449d2a5217fd041eeb795307528b6a0eff0fb585a6badc4b1a688d57446abaa697ab1a491b56c81db6832f1e,
  0x41e16a99bcb0982a51a24e9212757a549665856d5
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 19 (p512 [
  0x117aa68a52f48e2948d3d9520f758555ad86309726bd29a2a89752a364224ea1966bd21e825148d11b4d23659a9693350a921c71276a090e939b4b3aeca54ed1,
  0x549622a4b1a0d34a68e28d36a552e2a5430d3a1c9c25dfe8d9a634d4a2dea1a5d5733095479665348d8dcecae88d4897a10a2e936a4af487ac9450bea8d35ff4,
  0x484ad91aa52cc713e8734a4a25f1295491eb09364f966234cd55b2c7ba4e608a53fd1a2acff548a90a57fa8a1a4bdb0c85291c4fa11ebd429211f471214258fa,
  0xae5593e58a550e3dc8927c4d59b2914673136ab14a5ea9a55a343b8589edfe1ce522c5360ee59d0c9b55d6c7f962a68de3dc734859a7117a336b63888d34ede,
  0x3908951e4a393b5d0f5584f33c1854611b0f4ccd3266a3a4c1c7fc9c39b2c41c9149d4a34d3e22d6224e46a670751a551e2ac489bc59cd4479562aca93366a8d,
  0x4e42a0bfc2a4916692a69ca4449522a5ee45889305072a45a8d0cf5e99a5194a1e4d31bcfa57cfb33c8d28c69a94839ae6f4a9cd3e2672711a3984fcc239a2ca,
  0xda4e4cd275180ff4a9bd16a52c422cb3378f29b26a58a345287346a8dae2c69d9bc2cca9429164acd493d04215272557a6695c10ad3bf943a495226a99a4f571,
  0xa7df53b6ba9c0527db68d79aa8a28685c1cac8ea6494a892a6679f69b1ae7daf642294429526d16c972f5623dcae90a4bb5cfb48acc878a50de58a54ee295664,
  0x27c872c2974dc8464cd48dadea18b69f65215e765060646e6a16252c0d1a46d41237354ed7a3248dd6494a42d3253439fb5c41dee59d5e81a6a55d1b7d84da52,
  0x137294cc5155f42e0e514ff44a86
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
      (br 125
       (br 144
        (br 158
         (chk 8 11 5 7 5 17 (p512 [
  0x96b176681e54aa71ad5b24e49c9faaeadbfc69e2e2e9524e1aca72aeb09572735c838b857ac6996691719eff54d6aa124ea9cee2a4ed0931c5ea9c88c5e8735,
  0x442d567154db342a8d743e86a886125d36254d726cb35a868d0d5166854d4188a534352ca1cee132d2769fa4ecd95b6896d294d78b8631968d13fad95b8899ca,
  0xbd24eff2ad2a19ea550a6c18e4bdbd831c4318e36b52e9a1ae764ec4292b4d10a4aa851a58d3b1663fccb1a8cb4cac3278aa2245c285114558e6b33e8619eb33,
  0xf0f938beafa9cb35e834d837f85d3064f4d09aa9a9ac94454a34c699ae598c9a2c9e769504ed3963ac4c114ec19448106b14e8d15e21c9d8e59b254aa117a598,
  0x1174ec9dc9c468992344b52a9ccb14e2aacc32d0f64a225986b49c31
         ]) (by decide +kernel))
         (br 161
          (chk 8 4 2 2 5 16 (p512 [
  0xa96d60d2754d8f4d2df5d0cf4fd8ea9956cd16a4695d2360e2a536b950836a7287a76a54141e44b5297a2aebd2951243cd34dae4ac9271dc8926505a4a854f15,
  0xa6414bdac93f4e47531e8b070da20aaacfd3b5e90b4ed1a8917a5594b2714a8389f469072a4855e86b93a6d7221694d648d41427f5949e5255aa68296d54c955,
  0x92a972bd1e55a96925ac43d5658b4441541206d69aa84658c743da2414b550a961221e69af44bb3487a7ec788cb4c7abe9f99e9d8776586998f3f0d3a6c3c639,
  0xc446de579f94e69c1c56572cf14e34d278399f2f4b88388f33d4265d255f052c263909297052d572414b950884cbcaf31c5cc5eb694cd44b8ba9a99e4fc6685e,
  0xc71ae2854e29c5767227652a8c1d3b27e94992a8cbda649c1430b5b
          ]) (by decide +kernel))
          (br 138
           (chk 8 3 2 2 5 15 (p512 [
  0xd0ce8d18227d552ccce2f553274ed36b929a9c90b4ec20f0b26c552367e9da4e2e73f4eedaaea949c83ea6edaaead44a956585522c6bdcfe4e2ad369db3692a1,
  0xfa7211a8296b3f4e69234c2f482d66162cd5225c529623146cfd0f14d526165868aa0c9e0e074b51b40e95793a769aaf488983aaa9227c9541d028d448aaa92b,
  0x13f6143a8bf0724e36a72894ec2261e9d8992959acb1932a452c9d5383acc938ee449732357a82a9c599292acff93aa69da6c17b979
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 20 (p512 [
  0x294d7f9453fc1cca94ca9a9552cbc18e52c1d458592f6797badcfe922a6514d731c4aaf4b58589fc2d7b28cd34dd245259aa5d553b848bd34c83a1f55416232d,
  0x9728d3619e2adff1b42c66cbd3b54d25430515256485a5e93a249b24f298296a15283264829277fa5e87b35112748da1e97a4eacaf5a33516d1a7619f854dbca,
  0x5786b29c689735d2bcfa265112e42ea235d4693aa94a859cfc59cbc2354d9fa824ab44ac8a6cfd3b4a93b2bc97528adcfd3b4bcb6abb5142cada5e4ee16a5468,
  0xc8725c6b29cfa368a6d6ca725c6d2f6cabca522775920e13ec74a4b55167e9d9f4559b4b5af6164fd1b6153b1728da5e41d1b29dfe9d9f51a4ec53a167d4dd24,
  0xd1a68d97aa99794d2f45ea9a5ab4c214c7b697a8d2169b17a46aa67e4be77495c842cb99fdb446936564c151425a224f8bd44cfc9fc6c5348525cfb2f68d5428,
  0x29ff2f1fe2caac9a6974e46392ca99fd6c859fe938234bd4fcfc59c9da214eacbfd361ae67a173f49d122dad31a6ff49cb0b3e5f552720c6a52829f236b3162b,
  0x5ccf25c42ccf2f9975541c4ba0e18454d24d32e8a32a5122cd1b4fcfc46ca2a928db6abb292de97a7f2725f3b528b5d154d2d6ac8b7d155985cfd2954c93a7ea,
  0x25c9b42cada52b788f27c54d160e85a342358e43a164bb367e9d9070ce559524bbfe5e17aa2db4cb4bc5aeda8599612e83224cb6696f5157b5593842b
           ]) (by decide +kernel))
          )
         )
        )
        (br 154
         (br 158
          (chk 9 4 2 2 5 17 (p512 [
  0x121ec1aaeaf957add844192a68a961ae599a2c7a7bf69214f7356c69a36ad8d1325fb414feb229ec73556114f62c4527a88a7a1446ad22c33f2bd4f50bf65317,
  0x54fda788ddf5ae18a2bd0f32e4e56e9e245422555b53d9b1514ea39fe88ab69713a31e9e8dadab3a0887a94cd3146698b410ff6695e8da44ba94d698c7bfe36a,
  0x663fd27236ab2cc4251152966c568ca4848bd24e4faccd12b66699f5909397565598a74fbf467c1636a1cbc4f88d6885793f0f6588ad2d5d5398351c4f95e63c,
  0x4778566c19b3fadd64399fac9a96cf68c6c82a22a19aa19d4323705355421faa550cb53545392782a12a10a5c44d552b153e195054251121e3f612a114787b15,
  0xb4ab5c2964469a52d9dfe6788564d4b87a2aa75e9472b653887a24c533c24a88a787d6457c9d66127a6966ada97672b26acfccf4f863d1d5b0f6238abd6d473f,
  0x4a05051c57a2b27e97a4a8c744c54a54f8596b250912c719c8ad8443b5566a721e6ba224550f49d052a285508335fe9fc5511448adbf4d729cd5b295b2b66783,
  0x55d737fafaa0c244fd4414d717fa9e454ff35561b696bd19617e8c72f45ae1287a974d292a535e0c528d31a7418a8ff84d1caca0a6a9855ec893562a12a4
          ]) (by decide +kernel))
          (br 161
           (chk 7 3 2 1 4 13 (p512 [
  0x17ed6425dfab690f0ef152be9256d0f62b348589fa2a31cd1ba8d642515c1c3ccf14262bfd9a31e972d18e6895ea794b292fd8ba77290d13f68e12ed18ba0b2f,
  0x1ff0f34d390a0adac58a8977e8b1bf6934b1417fa8ab08ccd256
           ]) (by decide +kernel))
           (br 170
            (chk 7 3 1 1 4 14 (p512 [
  0xda8f8566c669fb590fdada8ea968c6c848ad97a49e9646e5efd6898b2d071629aa0dac2c9d4f82ca4549392a5462a2ff82a9653c43e72a5952c59493f3165b11,
  0x2c24849414258a29709584beb5c84a0ac75c889295a30b059d4612a72964bd4b7ed1c4268ea09096149b20561628891fb51505614157228f674bd053063fcfda,
  0x545125
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 18 (p512 [
  0x2e2ac521e30a2a2b2fdb0ada18f274ec9d82ae4d19495b2164fa967fc3c4fcaf4b62e85a8c3fd6752ca356e2e9da1643e52d11fa82a9628c9fab74b8bae6234f,
  0xa49a28f6b88a967493453e4554d56d5efd8b8d32bd274165e3145862e879ac4fd6d472b6a3a1efd33c93c165a4b54b117354a9b895b59d42fd414598d725b595,
  0x5924ed15162f2f15e3157d3345657aa699b498a8578af85d2487b45fa4568e245412b2a5a84505fe28cd34f9595155ec527ea5ae463b342e6926895b5985d551,
  0xabaa29488f27eb65e54d52d4f050bd336369686ac9ee646c93d652d2d2c512ecd6890f2b256636a28b393b445648db457349e1e46d0b6ba6dfa3fc6b99f51829,
  0x54649cff1ff732e67fa2f4124efd1ab09a5cb424f4b24f619691a15396d654bbfa8e52d0f14245d0f1dc9bb8a542561e6789b6056130ae451d1dfa68ca41154d,
  0xe6b28f2b243e969f17393ac2af7ec5c2e71593915a985a98a7ec9d534250e32c26c6e3598393a847fb1449e8e35c259a5645381b8d6cd2d5422bc9f62c5493bf,
  0x68cd5f5091478daa243e12c715f31d619d93eaf59c9ca5961a68972bc4a98a6a83ca84916070a896683bb3a66d05615e95912ed15846390fa58a525d46504c92,
  0xfad110f2bdfa35caf528a7136b90eec55e8fd0afb997244d2ccd638fd5b4b9d2d3e2a5672a22a4a734509a5af431c593f48f2bf06cdb48ff4545862b5921367a,
  0x35cab90e539aea6c241154dab8cda39dcfd2ae334d7a38acc3dfb611095661e6b851c54797fa6c43f0acd98aac867d1d
            ]) (by decide +kernel))
           )
          )
         )
         (br 141
          (br 150
           (chk 8 4 2 2 4 15 (p512 [
  0x2a0452a7c49d539eb1ca914993ab6b37ea8455882a8c9b97a2205f053f51e0be87bf4a54142cdfa82a3d8e515050b17ea3d1126d9e2f4415825995c63b3d3ed1,
  0x3e29ca54455f1719b0f59b144a93e02d8e18d6629452b1da622ed5254b52cd524d88ba94d550431c9f2ce932726e7a205611aaa927ca56282a692c7828a55045,
  0x52a0a890fd2fafa87a0aa727a2a53d8aa0ab314e59a6e929529e15253bfc94abc53c2f29e529f8a91228ccd14f615290510f88a9452a22a9a974d16124c557a1,
  0x56d535250520a8aa9c4164eb31fa66941564a527266c5487c462e19f41304becf43f52fa3a0a679dc
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 17 (p512 [
  0x59f845cd7508c94acf42f8b53147fb1ca950a8c15371535424d98acd1a65a936598c757ca926d2a5cac40cf46972ff638ff5394d6bc1692052b5d0f62cf5a339,
  0x2a6ba5288b4e7a415615c82e68e47c5414fb6ab34d6298f51d4f13ea7ac2c58aa4f3d8b8284b349e0a22ea126e2b3d14bb69155bd5b356aab9057a562ea3ab6c,
  0xb5d0f27da22bd673d5161214b6b8952a5fa57d6d4708f27da309948b30b33f67aa29ab091366bc159e0af7ea0b3d16782aaa49c71536927eaf4b39431753cbc2,
  0xae4446dad11a3550a3167a7a2f477eaaa8285edfb5b1fb471fa46a8e6bb3e7e3f46bb3ca74568b4954ca40e6ff53ca896f7fd249fd06b60ce2758a51c416deac,
  0xe53ca763c9c67a6c43d3ec524e5bd5b43d8a11e53c9d553152aaf5991127cb324e4d8c5304b3294cf9e96f2de67cf52746c15a24fc7ed848a96f33c33e7e5bb6,
  0x953e2eaa68b1b6d262aa10caa7ae45c8a5acefd514d5a4860a7e628a75288f50bf67a294a0a22c51faa10ff57a9cee958b89fd3c8794e8ba844f4852e58e9510,
  0x169282a9c938fd28e77a49054555353842a4efd0a5d3d61235a61dd4f93c5449c8527dfa84cf542524438fd20d3d7229c8a85595f1529d0e8128c6094a315022,
  0x63a483398f3d50468a7a1ff3db1d2613470ff45caea38bd28e43d84c9021ebd433d1af4516fa6a8e35cc710d47a0c2693832aea5915143611095bcb350aa33d5,
  0x3793c8f08f5985994fb1d262eaf17aff29205ec552a82d6682b3884d9c5262a7ead74f9ea7c47a7e17ad714f4f4de7f99147b1c4f5af
           ]) (by decide +kernel))
          )
          (br 151
           (chk 8 3 1 1 6 14 (p512 [
  0xfabd672927294965ac8af52d5b296a73b8bd205454e5a24a4b7d4d5b15bb7e3c608a159b267a297494fc64a7f3da18a5ab6a321ca5a4e35a7c62966adabe9f17,
  0xd6a3aca51e865be770921f395146b93f4ea0e316c2a2a0b2d68c9c87a0a294a184fb5c93a8e170568884c9c51e7a295653169268c3c33e1ea7a0a524fd21f3d9,
  0xcd25d4ad11aa5057a68b149eafa28f3d556a615695554c5a4bf48786a9fe95316125c887cb42acb98795f09598b9555413f410dae2e5465793d41d67099f835c,
  0x5b485acc588
           ]) (by decide +kernel))
           (br 150
            (br 83
             (chk 8 5 3 3 4 15 (p512 [
  0x6b31472b30f7ea2a22b27564ff50927445124557a1ff0f14a3c9faaf28d8a106a52f457946c52524a912a9296a9a8ed324ea59422df4752e7a3bbf69223e0f17,
  0xaa24878afa494652449e931544553143a98af1cc9fa498b0f4a98352d0521e546933d44af4aa90922a848aa923732df3d52c9f4a90e2f5632741692524c5426a,
  0x34cd54548a9ff530fd87afb4910f7e9aa82822c55534a46ac3c84bf67aa10958
             ]) (by decide +kernel))
             (br 139
              (chk 8 5 3 3 6 14 (p512 [
  0xc6de55e8f4b09f3fd8b538a8a10be87d1d4b127515594a9aac12b36911152caeb315e4f8431ad792cd2a51d42a57e85793ea8b14970a15458e57bf457c56b73d,
  0xe6fd578528d38884ac448d8ab5c469114aabc41e2252a167ea7d46c51a227c43b4cb7abca592aa3628c5a8971354a391ea7d047f9ae4fb149fa8ed3282629a65,
  0x27598b128541549b15c5450b3a79ae1dd3f4b08250a8dfa950acdd42a58e4fd3c51966a8a93457e99ad1052c2d3e88a1e292a7d34b0a933956c2b77ba7c44a7a,
  0x2c4ac962b5234d516aa329acd19a51aa452a8251bf441eb24e5025a99a49ca5659593fc60a95ae14742edf
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 18 (p512 [
  0x66c5858a187aa427ccf9fb46534908f09f983115052a4fc84a8697668294c69727c715eb444a96f7eaa253d52b310ea3b147e9fe238d33f51e4256da1d261f53,
  0x54a84c585cfe0a414fd21e2c4d521e2a1ab0b82a849fa1e9e8b696a95314314c72964f4b2c62a15ea2c2e0ab3143132959f8a1254b152e4e4fcb30de409faa11,
  0x53ca37ea548596687b14669fad1a6864e2a59a54d124e2877b14259c9e2acd27afd14318f27508cb849fad50a36b90f579aa7fb1682142a6966a0856d096158e,
  0xacc5a8b3344c55e8c7529aa2cc63b446bb16e221f59356fb091553150bac9aafda3852963150b185acc9f3f43122aa94bd6394f26d56244acb042f58eb18490f,
  0x89528cc13464e878036c72ccc59fc54fd41daa142c72d5621525ec9d0f12ab117a33e7ea5c25fe20ed52c411e85dfd7535eb2c72e262af42958e31cc16a8d55e,
  0x28a53562a42652a128669a4e4550524eb350cfc6b90912abd5852987b467a2ccbd2c284b46aa2976150505282bd1094548157acc9f86bc264e87b458b5d18e55,
  0x2493a1ec5599292c667c3d0568cf44ee524a5112229c90b49e76a5b092721225c20e2293a3d4a82b3444487aaede49ec2bda18a1863b361f11a7859c9d432348,
  0x27664469954515983a1ec52dea5af452b35a355051d85c8ac327848d333e1e15c835b54756dae12a15f6f62c45273350f5e893c550f21f294444264e7ea84a3a,
  0xa870b56d5e879116baf45be0e87acc948cd88823eb30b51509b78479592c505336f7115b509ad95b43e9e42d2743c4ba1ecda1b448a8839ff592cd4b888af849,
  0x2b656e9ea1c55051ae7fc4457c3c7f882
              ]) (by decide +kernel))
             )
            )
            (br 148
             (chk 9 4 2 2 5 16 (p512 [
  0xa8a5304810a5c3d6f93a9f4750bf62e4fc9b0795061efd3543ca826ac5c539274250f57b1457a1e8396a6aa2ea1598a52cca14ec519ae21f094155659b15a33d,
  0x7ea7ab284d764e88b443f62249c87bf47741d4e6a9052942acb121ca7a7243d1dfb0f5089ca94579ae4393e5d4d315e58cfc93ab29714eaca22c108d5a69aa54,
  0x1f4b9a82fd35692958b841b1c5762a84c1d5b14d5b5478a90b45d0f14b7ea0b4151e9e14a5ac3cc7415079d8b2d2c8390e57697152c64f4950acc42ca51f452a,
  0x915aaa5d7220a87abca76288122a7e94f9fb1c5149552e16c512a62a962e50f0f262d2c43ccaa0936957e96349938fd0f263a9f4b1fab1048a1d5ec50b9a78b1,
  0x49531431c979f8a49bd2a51bf433cff41ca4b1e2b0550aa420b076389dbf50522ac74b8a5c2ca0aa55e19c2562a7e9053f69ec722a8298e41c3f6b258c3e92ad,
  0xc566e74f41e2e8718e8b89f87583c54fd3ea8d7222e91444c0a828893ab920a7e96d3f4a09630b22a62c3e7e314a0bf5072d62f4920a5ca23554a88128c51b5,
  0x53e961434f19502a54a8a78ca8129f4718a5ca9546fda4c5c698fda5949829153f54634c5f62b4b09f7e94ea38b87eadb3f49d5522a53e9682a2222a82d3d8e5,
  0xd3dfb671024a8a18aa23590b58894a22a8740d858a51c588b152d72204994aa944aa0eb507d28eb2a5b146285393ea5324c514e87a5967314408eb592cf470f2,
  0xc2c7e899414fd1fb278a88aa961ea120e87a9d2a4145355d1b62b072963f452c9c8d8ad3d73492ba0a54a94658d3dfa5a9aa53c9f28ca794a5aab315356c20a6,
  0x216a19054545762b07b0907415272ba82a7f7321f3b08d8aa22416776122aa9d569eb914d5295d839079d9fa3f61e294a5bf4839388d325053f4bf
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 18 (p512 [
  0xffa1c5d0922eb350cf41a4913fe2e15f17a19453f4a2d842bebe7f9dc892e2a09fe506e73da48b384d2e2a5244f4b9b4a9b179c94d032a55733fd619ec260aa7,
  0x2a5053b6293ba28839129521cc559d245890e58543a0ae4324652a52a5c93b58d67552925e94a21f49628ab3fc325459d9567fd25094a85356f9d907491a6b68,
  0x518aca7a5190a4ecfd8e4ba3caca86a4a7a9f8b94d61e1e5bd491462054ac50ae5261687a855e18a2e6ab3f82ce42567a6a8b7a8efd12a6294b3da48528c73fd,
  0x8b68d76f9fb06344629a36f586bb3d84a2ea4d44ac95515ecd4ecac959aaa9e8bae42f48bac275ac9927f862bfd9a5cd4b18ed09936f9dd262aa8d1466a926b8,
  0xe578c1504af52d3b63acc675febea764786ba3c9f3597319a62bff0629ab794d7fa54c12fad7a38639dcd728ea0dcd560fd4ab1cc121eab59c26933d2aa554b7,
  0x7cfda24557759431edeaccfe8e3f4cd5b49d91550966951964a96f5789569c5cd1a095913eb6860db58ea14fcbd27e5eb3466d8c505434b0d32bd8f3b13f4b93,
  0xff66b162e29e8f20e6b9bc555fa66abb5968d04599590d73b5084a9ae41b1c335674a9060b6a135dbe7e4ec4ed8e7fd656510e2b96f3feda3fd97671462cec7b,
  0x334c13558e4f98342c6a97b474b88f57acc234fd50972156c52e54d5e8d518e6a94262d6466d1d6709a48ff53cb15645e8b0d64ffa59622859b491aa7f8a1ac8,
  0x58ea10d6cdc1d24161aac157215982a12b90ff8aa121ff0535573552b21aac520aacae62b4f9f87eb1c4a98abd161356b27fd2c256b2b106395f3f5098a5eb34,
  0x1059fae412b475098a31d6d1726299a20f6f355611ad8c4f9ae3055d22507638c76acec23ca97f90e6b90f63d0eb23542c4bdb09ab3fa5863ae4359592c
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 150
        (chk 9 5 2 2 6 20 (p512 [
  0x44888c3094a9611922b91f1122223d930938acc2cca9948aca3a82d6c82a56222530f84a8ad19f89d27c8f42c669464fee6af12ad3266658a185a9e9ea2e2ec5,
  0xeb44a894117526676a594ab221f611c6122db29204d51ee27d9aac945aac44a0c14519ee3fcd58a88aa169556c34e233d5b60a87af5090f24393e585052c2a2c,
  0xa9c45ac43da5d2a8f8289721e4592f432d645b4d272c213ab0a8693a354a389274ab3612484d708369a4e970f70f0a347830d151a93c249fa4e4b89749e8b055,
  0x92748497242a90608f761529624cca5429511146a8613f2fa4e41a961642c9720ccd458c734cf610653a4ea5334b321693cfe7621f5d49d4d26493c4434cd63d,
  0x7a874943d2728650ccca7cee522872149d11a28a48bec79f9270fa8d0e665942611ae50ac450a9d2ea518e90a8a216938ca88a9488ac5ae13f27e2285a7729a1,
  0xa1533f9089751846a9413ea92c6865992747a5d9a53471317110e25d12e5085194acc9fac4548a92e89fac4c1286a988a34336b65390f998e657d0b9d952938a,
  0x94ad2909c425cf743e529b8286aa6d2732e1295a49212d663a93274ec389415e9215ad0c9fa930527ea4845b5537159e94327212e47a5263d0d2a7188acc63a8,
  0x66cf55525e99c26421630b425118bb2c4fe4e4d95d8a9aa0cb29b342aac46a90b1c4d79fa9e53e5f054245799a588cd6392747825cfd43514b4a5ea1aa442c4b,
  0xc164254a842c4a48a169a4ea58a88f3fc9b18f112772727431c9556e229395f49e92895e88b27cd312e34d2abd90cf42c61684863d6d519ec5c2569225e7fa84,
  0x2869f9434fcf75bd2f211fe564bd414b1638b554c54485275ec24aca5e42e0a8489714a4a
        ]) (by decide +kernel))
        (br 135
         (br 77
          (chk 8 4 2 1 5 16 (p512 [
  0x1999ee1614f6525cc0d4e3dd0ec512f9e98a13d94a3a979f91d25e062073d2845c94f050574bb36429d2060b12b8f29990f1542429a071d333055c88b598d68f,
  0x2146c157232c5999e53c55029512e4551d09f9091c22d9ea3a2ab35c996890a94b93e1c5662065993ea51ee4764254c14b5c25724745c99b1540a842f4951428,
  0x5ec9cb7a7e97c745892fa490549c82a2b394f45b6b284e2c0bdae422a4f721e7f430f22f51d7b8cfa3acc8aa12828f725d662f4a54fc8727cb307b5e9
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 16 (p512 [
  0x88ba0fab98a93a6aa544aa5e0bab325ecb8aa85524bc344be6591d888bd8489ea0b332f62a9f0548ed539fabc34503426521ae3a2e5052cc2ce76958aa3d8a8b,
  0xc11a49f46882b05111a4e283038d1ee681a768f5c92948511455962430547488ced662cca519d9090f1522a8ea07110429f45c9068d82b446894a32cb953d1a4,
  0x40c9e9fa5d967b13f4ecb194a5e2f44a4d6d31824be1288a363a4cc9098e43d0c4ce876b0fa4bd21476868d0764151da1882d0d1a7124294a128e89d2858e19e,
  0xa7829114152a4152f43aa44be0a849056a9c429b1633d47a194214e4ab1cd140d1e8d5c91513b339515792140caf93acc82840d432722aa99493d6aa9c8a933,
  0x220b334b8612bd06a918a1e5728293a408b095e9d2e6228d4fb2ca1849e7ac716d2a2a4d514f0524f0950812b85544599bd532908d2a54e67a231d6896152503,
  0x693d62ca49eb554e4fcb341859a424f40c484b328497a674982857d8e2aa922a8d11b3f4b852ca4b9354a0a7699c145ca3b1116b90c549fb144285d2e48150a2,
  0xe91129231e2a828d5415113896331c9c8190643aa566344a19aa102b53442e9beda9f5fc889a27ba9c889a29fa3d8a6b12f51d2a4750520640ce6275524146b4,
  0x5d3307d46a4e5485368966970a6a18a394d2e579cc3459e7b9032fa1c829435e929475a24f54759859c550554a0c546ba9f959446825469223c4154aa733d118,
  0x79234f7314629bc631
          ]) (by decide +kernel))
         )
         (br 100
          (chk 7 3 2 1 4 11 (p512 [
  0x7b352a0af94a5eb331c2cd4a8ac2c4ce2a4bd3f26c99b2c97a7eb390a560b4915f414a18a89dc9c84a2294cfcb1d25663144bb2e2e13626d6665a8315426433d,
  0x75391ae8d5289566c546691b0915522e4bd6da98952ab3f45cdb4d109204915065e8d8a8af15eb382b142c6aa6a9293548728eba57d9a3fcb323ca691b5f2d44,
  0x2cc7b26c65aa42beae638ca9fc2c5
          ]) (by decide +kernel))
          (br 160
           (chk 9 5 2 2 7 17 (p512 [
  0xd16347a491d5b4d31aa1731d3568665c848a9154748d44af48a8d665a2269c5c9d9eeb31feb5a925be07279e9154148a91182acc57a66444af4ceb685c5d8ab5,
  0x3f628a950c5456d7268c4616d3086475098a9aa2871d514a19212ce7f0524e32d5b45e2a88a0b615c9292533b4cc909214ce0a5d584476428ac2432c9b34e3b7,
  0x57d2fad85ea8f5b6b94f212421acb2cce2a2e62249c8aa22a9486d73f252c5c0d360cea92bc9393a57a665d2ba9089d3167e52667591170a96b91f495c8af11f,
  0xcbc57dae4789d23d0f3f2fa509438e882cfccf4be421214a97b05425ae22b3f628a68bb216883460b210bf15889eeb63151d0ef272d7494bc50e7aafa8e226d6,
  0x64ee22b9216a1216d129e8aca52fb082e86bc76be9991d484ffb6dac5ea2a8ed66933f2426b9a24a4d5454d799921313154467e4a51d628ff0ff68d0d4f20a8a,
  0x64cd437f82beba5ea2aadccd1dacd2412b6f51616256227f9294848e8967fa23550b94b8b935cc5b58b9476b36dad893db45ae4f593fd1121715a782cd592f61,
  0xb0ff4ec585969dae64ea89273458a277272433315e7fa5e87112420cb4ec84d110b63a436d242bd5764e9e8aeb45539d8486daa1ae4c52aa2f642d199d649da6,
  0x12aaf1512a33363d6c8b2b69b02a4b337b46164d8a1909273fe8650d5519662c550b1a34599849cd1afd76776
           ]) (by decide +kernel))
           (br 105
            (chk 9 5 2 2 5 19 (p512 [
  0x750c49d215ea6ed64bd6913f90a2e978a1354b1b4c551122a889334752f63c142f5054463a15599a8e2f52147ded6b8ab5c8ea224a8e24e67e5ae068bb15173d,
  0x6d4f152064544798a6baf5032f94257e425f52120a890bd294954790ec5284a73581998a6bc5462c752710957e5e93a23031728192a476aa6a94f214d933484a,
  0xb496b02c836b88f62a2d424855f2be9721d691055b64288a3d0311e4090e81b1490a5e2f90625f03354c50d6a9afad2a107b3a902484a921d721e58a954d881a,
  0x415171fe82ca45a6673949c5890220ac128c1da3e164144698b50ebf211433dac516b92b6acb152a23cb50d5236c2526d2b922ec512154a067b11e6b016a1949,
  0x56352533067c854a438ee6b8a9b4d0c4ce0a589052c42e8316994969586676b20a549620fa4b953212c5070b459032aaa9a075b27eb9139529328162885ad333,
  0x668845952d19fa722869f899bfd726ba349d1a2c594854ae64e10b3464f558ec445252e105b0b529720c873e84bc14b528d1e5f4752c42fda423cea2fd7cf658,
  0x9cadaf25255baca4eb990ccc42c6f50cfa2b6a2b626567e9387bab759a1c8442e43495c94e2451d62ce450e424868a6296f050a6cafd6e92a1cbd1749e3b092b,
  0x2790d0c68823d5585d854335c15d363451685a5c2968621cc768aaaa99086395224f212a51a3053ab90a99088f93b46522172762cfc62868db51a4e84b91eff4,
  0x2d7613448e9295287ba16a2af6d126ca711d4a692a68ae92e7d2a54a7fae6422e54593cbc2bc5c9a25b563adcbd
            ]) (by decide +kernel))
            (br 158
             (chk 5 5 2 2 4 8 0x455112a293b1cb3af6938c58895149d8e14aac927b5c751159cfc4e53b276b6aa28d4be3b49 (by decide +kernel))
             (br 164
              (chk 8 5 3 2 5 15 (p512 [
  0x112e7bacd3627e285fea2c845c8b99fc54a29fe8d5485ac84d721c478b733046c54a990890ae666973dc4a516afa18c0963153de7631c7b9639fa66a1c867295,
  0x85ac3216892421721689961f42ca35728512e26d429952ca49786f058dad7234529acc842e8de2e46d90cccc4a532f0b34be7ea794d26666a585897a666a9732,
  0x5b32d0b27e638a932dfea123a7f94a4ccff58ae6432f196668d722a9da5eb3378cb7f8152ff46c850b688b315285a669dab2be9bca1952ff5c92f1668aa6628a,
  0xc755f429aa26d0b1ef43ac87f8c4f758ae4548b1a299617343546433324214ad79fa66286549331954b151ff215cce41aec75093314a99a862a68cec6388eaef,
  0x61cd723cff0b14690b2944b9468d4788b7f89f3fd52d10be
              ]) (by decide +kernel))
              (br 98
               (chk 6 4 2 1 3 11 (p512 [
  0x151446772722cf71462cd5e6b96149cad9ef3bb9885abc8f15f154cc4a5515488b59dccdeafcfcbd15588a3a49c38acc93d567f39
               ]) (by decide +kernel))
               (br 74
                (chk 8 5 2 2 4 16 (p512 [
  0xb0f742d3349d3f52845a956249d465388b3dd5321a6b448590b6464233c9c9bc94a95662754d65854d74536164695321689215342ae3dc853aa6c9c63a3572a1,
  0x7b1146db442d2790890af4294877b91683216549bc44552973e93f25c6f6049388b2a61690d74da1529fa87292f44bd4313f88aa68a99a4f210c152a430b4693,
  0x7fd9c8b304b146c849fa7626d3f3dd3b4a6871117a2af0b2a41464f9065a984b1859527d1434da16bd90927214a9444d5948b1116a689f2191258983211fe639,
  0x46ca42f6730b22a978abcfd2f4e96b5e945565394fc23e7e59dacae93acb1ee4e274594d8
                ]) (by decide +kernel))
                (chk 9 4 3 2 6 19 (p512 [
  0xfce41eccb4ee4f11b08cb2f45392e22c835289746c8448516ff1fe2950b9391d9d9cc5192e42e4e99a3da23fc4ece5434cc8f1aeadcfc234a914e8f90b454289,
  0x274bd3a3fd1b212e2ae94d236425f55d9ccfd72a109b4cca94bc222974d8e63d8f727f5745d0e4229aa19665ec9c5eee2abb2a2f6d621d673f08d27642274bd9,
  0x336588329ccb4fd520de7fb2c5f16654a0c4793333652a6a3a266cb29c94cee4ea515d5290b32e3a7f83fca3ad94ec71cd432b63da3e428d6890b058c9e9a9c9,
  0x4844f9468d24e234bd60a8a2e545222c72428bcda0c5b686938a1a35270b9529fea990a5e66d12163890631c8b909290de83484a5276a75984f9ff3922d51117,
  0x225f29b092fa1c9e7649d0b2cc9f28c49d0b90af41070b2aa946388b41a521844fa0d4aa90ba555277f8308f72118f0b528a1c85278890b28c5192f2147a367e,
  0xb14d4a54a7fcbe7e2f40e87d5e8bd46c843d95b4550b5e91b3f2875d9cd84539ee4b88d27d27a18b0849d0b52963615569a49e872124249e87299792f12f94aa,
  0x49539d893aba1ab6d574fa2436d5751b2904edacafa964345055c7bc2a756d354308f641a9642242bda2d64287595bc2ccc785846ab27fa2cc7b7dae434d2233,
  0x3c24ecf57c8f19eb7ccc93a672f90d0c2c4b2548b78c1c1d9cd70613dd4d20d33528832fabdacd0e433f2d6ababa25c7ba186b9febed34b1216a1d165e2349d9,
  0x484bd4bc63cec88a4e5ed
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
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_0 : ClosedState 218 (0x1000006001000200800000000000000000000, 0x2000000000000000000800001ffe000080080000000000000000000) :=
  (br 85
   (chk 8 5 3 3 5 14 (p512 [
  0xd11b052da82d06324748d2d422d1a8ca9452a3b31a8bfc3458263953356629187f23d0f11a5dede58e2ec711e87a55f63446892b5f17cb79aa609430f23e2727,
  0xdc5ab450322c3448b89a861e7f17f21e627da2a26e8b88d0387a3c988766395ba091d2149e9f67f1f62bf6791a5a8d08b40ec6969833723660cc66a26291a728,
  0xc5b4d1911d12da6469873726efb9884a916d3215192268d50c3cad86ac2501af8fb62c1acf922c7952a8426ec7346620f95296a8d265f63e499235435f8b8c59,
  0x1171ab1934c468c5d6da626452a6a8d7d8
   ]) (by decide +kernel))
   (br 76
    (chk 8 5 3 3 5 16 (p512 [
  0xc47d31abc2befa3ec5c69a370f91841c51a28da329847d1f294ab5f607f91dec8986f4d5f692c5c98bfc5654798a0e46e470f96aa44ba524a4d59a83ebed52b3,
  0x386d404f2175421941b4d650c8c69a6b3110ea28d3074693d26c4eca17f8fe87a350ad120a838de8b9fe11b3141d151a62551546abc216631b87846a36ff046c,
  0x8a8da8d8790f072d311a69ab51e0c638a2e6d11e83b4c2e9371da2f2708f30cda3da3542950c4a3aff91a0a54c8d414f91b64e698951049abfc69a3e1f0325a8,
  0x6d15a968ff32841cc7271fda6322bccb43c9f60a41caf1fc6d10e218d63dab51a14a790d6b2a82651351a5053cbfc3e95b3e6a68bc6c2b47d23b547c83dab65a,
  0x26a938d51949aa500d45d2741daa8d1aa4b9f641e52ad046cc5aa1ab7b83a2e938d52b51e
    ]) (by decide +kernel))
    (br 61
     (chk 7 5 3 3 5 12 (p512 [
  0xa96131e0b5146846a263fc3c8ba032d21e3faae2374b8bc8e6a424af1e4c1254929045c9fe39c8cafad48e91a3fc164e1f48d0c38ba1f35072d50c19acb632a5,
  0x74951b47d3486a609729715a2a572578c7478fa8d09757846c65fe28496c5c7789899a360ec32267f90e508ff1cd6a40d2e82917355070f230b1c44a542861e5,
  0x23c1
     ]) (by decide +kernel))
     (chk 9 5 3 3 6 18 (p512 [
  0x9230d260cc4b36a8fb465868ec5cc998e7c8ff43df6bc9513ee2e59cb54a1128d3e4579173e53d3689c8db5f2bd1a3ee6643d173fe5a1836d54d398ea954335,
  0x1a2e67a6d0d509636af15e3ecaf1d912574c12bd2a65606ff1518d93b879fec70b344d372e4ff24aa8b1ebf271f63edfea3ccc5761e698b3938c79bc742b51a6,
  0x475726aacc3fa2a698d55790b2952c9c548ada5a7ca5c7c95e4dc8c0e4ff28aa4b91b51a60846b1cd12a4254d6c11f6f921e8c9f731618b92cc6a9721e519569,
  0xcb46191b058ca941a68ba66849a55356972304f91bcb311a69aa50e4c4464f241446912414fb3fa335f84b1c5c98e47579829f3030ff349822360a7ca544292a,
  0xf83d2158e61146be41d15618544de44975430f468b7b54734a44b9f64aa0622ea2416beff1bc328654a8e651df25c9170f4d87d2aa5ca35253045857d9896660,
  0xce9b9f71b4ac3da63fc8d9497fa8e83c15653548395e8dbe41a5aa5b60a950623ca023fd6a2c27922485828ff1fc3fa2d0350d442555ed30874aa0631c951aa7,
  0x89895578fb23568715ca7b0f46b54329074dc9b9be0a10e44994735a845e969dc754240c79304a14b86aabcb94dc304da449474ec4145889508348fad51394f6,
  0xba46c4c515509751a850a9429724a82a52a5791e5c8fad33fd0e1fe972027f1fe459c4a98d263984639055f4ad7f8721fc6f1b4c2a90d654ae44b4a24b46f3fc,
  0x284d16244ace425dfe4dc8f2bd0f83983051421059ba2f5b2e4972271541d1b1d1363f95e26eff51e0e2be2b290d2f90fa15305152f93786f438
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_1 : ClosedState 218 (0x6001000200800400000000000000000, 0x2000000000000000001020001ffe000080000000000000000000000) :=
  (br 81
   (chk 8 4 2 2 5 13 (p512 [
  0xb45444c64976195b1eca9225aa12a3544959e475b1ac972b72d4c863a5c24aa30725a38a0e54a25f620e448f68fb0c91508d14f4912b6cf8de872beb3c9df317,
  0xd90e4d443a03038fa4e1bc619fe63c0cfa7b0d5378712a438a54d12526aa6c1ec8e328e268a1c1a50332a463ef923e31d03649ff0712a309521aca94890e4dd4,
  0x15f9b9fec7344265a296c7c4787fa128e99d8e30c7d548a928463b247fa66068923e5489130d8f152068
   ]) (by decide +kernel))
   (br 130
    (chk 8 5 3 3 6 15 (p512 [
  0x89ac5295e5d7c852bfc559f31f3d8a51f4af1564791f3e42232975124a48f8395f23657a52f940ca9156d19187f0212e8a63f9166d1f45541c8fa0e3e9ed2aa1,
  0x3cca355360f36713e993547dbe6be2e4d1a2868a650714d522e4651fe992acd58f91b154d31731f2a27cbed094285d3ea446390a8180458e55974da15647c7c4,
  0x3346c8dced2d43d5120230cb92e90a4c9e5a22ac62aa2fb1e4578617da3df25352d09fa6cd4f93ed52544f91854111d30d51688d1309e6071f1322e85d264af4,
  0x11b7fa8f5b9e9272255b48cc59bb4449df281a6a4a96a42461974856898449cd12468ccddff011558ea4648d1d4a49194a6b3eca3a3df30705298b4d80a8227b,
  0x9716b0324ef9173352766596d475fe25a99
    ]) (by decide +kernel))
    (br 74
     (chk 9 4 2 2 6 15 (p512 [
  0x887155a522bd1ef99ec7c41d17388c20426d1160c35f9e99d4a2a88f2a41866d10c762aa0f17578249743389221ec74a44fc5e2a8390cfa40d1741cc31f4f6a1,
  0xcd1919333452e4ccfd1ff632467d83aaf8b87943d3b3d98d1b4344da5aa764d90e57d356d7c86494a7fc062a21e7fb4455ade5a8fa52c0c8aa6a7ec5c96a823,
  0x3dc24f90da7c8d24bc3d0747b4423c9f09aa7d4bb3917092be2e46517455fe1fe3f91e98c5e6e3e5171a34b83c04a3a9a3c8ad10eff325124054a4650f1c4a6c,
  0x3e8a28da7eb544fc5c4b9327d09a9370f3fd933d07d64d2e62711526193e3387b25ef28386727d090894fc5c2ad1b8b98e45dff3d21e84a0e96d2e6222e7b25c,
  0x43c3f9122ca6b638a54fcd47fa1e9ec0c52aa625c9fb3c5c07faf87a4cb567af909f04257a4717112ad4c96b4128aaf936618ce10e258d2c922eb5478c931d4b,
  0x1fea5c6549
     ]) (by decide +kernel))
     (chk 9 4 3 2 5 17 (p512 [
  0x39e58e3fd4f08f8ba1c49dfe849e48b8d3314f243b0c1d84bd9ca18ba64989864c95b48e3a3f53122e830f2f707688572e46d185012244c91ed10d291cd5534b,
  0x353ed073f95749bc897354aba28b90f652c6c7fa2c324a5506925089136cb48ca5a0d51954e921c51d224da1fe8ba94c97d8c326b312b66191f1d878c9193498,
  0x293c848b54ab22e9995668de50e27c37992269e43495681a1ca110eaf4784cd274b5925592d7d857b14c991c5c14551404911d91307a2be4388ab3c8d61f7351,
  0x1a68db4647350c2488a5324fe81884c5c8b4b4d253c4c69f1722e80a7287c8c96c9c1c5227d98d8394f8bc7daa948a50691dae723558294696493f5f14a06aad,
  0xf0940445e4e8dca69a43d174a4abc747fd6c87992cb1926a9424f916fb9883cade8b8ee45c0c55d1798898944d545c869f21eb7a2ed18f93358c8ba9aa4de55f,
  0x6c518798ab1a36698ce99186a11478bcb662272afc745cd04a2ca646d12ceaa8a1528c934c7965912438a1324fb2bc52c6c81c76b646c68a1c31ea2819a23462,
  0x950f03107508e25459219242a4471192312e6921ff411231d1ff29117244e23fb24da244b92945297264d24f2c70a09e63aad8ff1326b4b85057297534f61ec5,
  0xda49d4557e93231454397951452a3b5110e5cbf6921a4da8b29a2acb5a92699b46f1dd86a287f9b46f478545414047d61a8a27d1f493c8ab11f23cba7fae4992,
  0x13757cfb49c5c94222507a4bfc3c9bc5c9aaa5252a08
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_2 : ClosedState 218 (0x6001000200800000000000000000000, 0x2000000000000000001000001ffe000080000404000000000000000) :=
  (br 61
   (br 74
    (chk 8 4 3 2 5 16 (p512 [
  0x95148f7c94963942818879b4ad54c1c478e63f43f6b32d558631fc36a84ab828a1142ab35473918d10e642a84319e47c9aa710f27f878f95a81b4f2a5356329f,
  0x52991568bb56460ce6acf41e48e919b45a956598ef2d828c31aa61992528fc31a067f0d68f4b88513560b548990e54e762a4d542c6c45a5a6aa3e1f1f26225d2,
  0xb31924cb2e1e3fe2645d033e450c9c6890ecb22e8ac4cd68f14a206c961c8e49cc9505563256a1f35f2d6761fd0a2766a993678c8a53e52914a94cec850ab9a9,
  0x819a212ec740c4635499428d118268cc48b8e26ad9c63a065f358458da3cb05663f4aca5aff0fd8ba5a5ac6d4225ac92d5530f0d140dfe1b4d5147388f2c740c,
  0x11940c97214ab0c92ac3e338a54b9ac528a512cd62650aa10d7271422a90e938871fe8090f1731c7fb0cd6354c3429fc3f8ab40c8b0975b44dfe5f0fd4d58e
    ]) (by decide +kernel))
    (chk 9 3 2 2 5 18 (p512 [
  0x13e40d651bf592829424559862206689fc8f206871e4da294c9142328e66a8d5939b4c506b5992e519a2fd318691e41a48526c14874f8389fac9549032a55a99,
  0x5c22c8e3fa14d11035291664ad442b563e970c63f88b0ee45a968708b45d271ddf3135583b916f931daa45cab07f7cc4cd54b946ad0f948d56508fd428fd18ad,
  0x50bf4508d5599a2818874f8878b9fc4760a439aaa987a1431d273f51320a65a2719117638c74a60e899fd4a6a8ff1423fc8efd1827f429031fc3cc15132468cc,
  0xa322ad0e7f5286d22c9f31daa23a4515647d822cd4a509fc3396663c643fd866a87aa90735089f2ccc718f2740cfe12520a7c8b286326d8284f914529aa2ac64,
  0x4524f931cdac954907036b14f244be42e45f3caac1e60a9f5a844d92f906d8fa0e4fc149ead5428f0459146d55836aac47d57232a5f22843c8b389c642cc9f91,
  0x98285cb1443d072e857b14496a2139fcdaa518a44a6ac920a23e929b54b193ca2c284da294a12ad12294ab438a9359271c51922c3e512458c73fa32a53ca7c35,
  0x473552931be47e90f9a90f2d67a82c0d4a2d552871923e455c5d4a548ab18a9a9faa51aa892e8491845aaa50e23e7f9a48e8da87a0e7f96aa107f529aa8ca24a,
  0xa25d11b5985d31a3218d19239e4a30c652956b50ca6a8b3354777c8772ce06688d554c147c8f9166b5345123698a1850141c80cd45ac5c309010c23c9b4fe3b8,
  0xf90a5599
    ]) (by decide +kernel))
   )
   (br 79
    (chk 9 4 2 2 5 16 (p512 [
  0xc4ba18d4af95091f23e4487360cd468956ff0f27fa0263a94398ee3188e0ba4c91f27464daa125a294da49d424dd568c90f40da723828d31a2690d32ebe56a95,
  0xb4f20f244844cb5aa99558ac9cc93bfc398f23fc8c7e84748cda5988fa1e8f2fcd448c83aaf279e8c63f9a64d5037eca43f85d39867175fea5096c6c2198c949,
  0x2cd0a9b9374a4ff838b341cff47c143692341cba40d4a344d21a62f3d10a718ead41fc716aa3213d531f67323c7a2828cb548f345038f90f3e44d5324d14a349,
  0x2960a3e50150529156479fe5496654541a6c14da315270d6268da59c8d070fe59a06a59e819c8f3c953051427fa965a10a41344b923c458791b4a12e89da831f,
  0x99fc99284ba6d42c14415827d844975fe398388bac12950a135609743fce2850e2c55586a8a511cc49abec54a3c4c84c98a5d9a94a91cf423c15a6871f228479,
  0x8c609523d134831d047185678f96634d4a1ccab4753248d4d475425d0992ea3a47c99295a68c84d4d9e4529fe5250334ca98c8609a6cf94cfe2069290c739183,
  0x34994890747822a8491459231335063ea4891639bcd36a8d31e43984d104ba910ff1ccda0b45d3c9a68b2925ca254a08e6f1cc698c241060934de338e61e8ff4,
  0x5d48a94174c123d8a36aac0fd4c9427f1b48b628911a49b52bec0c131a866a4d85d3047f8789b1a47cc7e4e698689cc691f2d329426a6c71429e4175320d26d1,
  0xf922c771fc91082918
    ]) (by decide +kernel))
    (br 76
     (br 139
      (chk 8 3 2 2 5 15 (p512 [
  0xdcd4b192a56c9ca0bf5f65d50915a4aabd0387a3c2156644ca32cdf23f5a29709aa3d2a7e98a448453f4c53f852c9cc50c3a0a12fd428c31f259a94c53463aa1,
  0xf5f2256123046b0d6d14550318af9a088721443c6d660f268cf4ad10e3152249d593f9ac369521a9a28598c3c2cc9a2e84d4a8493688aa4e6d224f944d562b48,
  0xc92bcfb4b66a1bc83a627ccb44aabce215a62a1c95215531f0a9649561b53d152fb2acd1248a31e468aadf22a479152c91a2ab929fc4a9239a895528798e86ac,
  0x952a4a51f62f10e27afb938ce3ed12492263446d3c8d53ed0e3fcab428f914ac92ad126f0d5598a90f2ad295f6af16668836b25694b4fb7e8fd2c6
      ]) (by decide +kernel))
      (chk 9 3 2 2 5 18 (p512 [
  0xeb3135a5a263edfe345031a34b44e0e44cfd40c968914c66afb10ad38f84d52a6d2b42b50e4aabc919f2a99668ec6c9a9a22ccd189cb61e194d51a68ea160aa9,
  0x6f269fa3563b0f8d85149557c9e5229621e1ec51b4950da44bf51e2248525c9ebe4a99aa14a629aa63969fb1b06290a652e8da40dfb291053258a4a91d7ea3e3,
  0x43a54ad8f86d11d82a7aff0d6569a2ab1493e4d68f8ff3f4abaca544a95a8f8791d1293291e62cf60f030de0de36a0b0f41c51e5afb438f941d0a12a87098a1c,
  0xe988ee7b5342b4448e7a4150a4f43590e8549cad36882c6d154a88294648b447f9fa1052eb0c6f21cda850d348c2fc148736a943f493aac637f8ff26cab23e8e,
  0xa96c14d321e82a464618d2d83882c8d131313e4053c90e5086b284fe59d5347c3c284c7072722ac9a18c559365a49c5d13705369fb1f4a8cb90f1ff1f21e809f,
  0x53146a98a8dc14a33188f3542847931a672d2b4ab4ac7c2aca18e8a0a736f4b61e555354b457e3a96d05398f90f1944d46d277c91b43c4b61e43e365f3e66227,
  0xac5d9e8ab56c3c47c1c4f49526a5591e98a3a939fc712ce9b8793123e0e6d09acf46d2b482c6e1e1fd0f15e87c14a38398c9e86f1e60a8789693693d4cfe388a,
  0x5f01ada6d52
      ]) (by decide +kernel))
     )
     (br 85
      (br 142
       (chk 7 4 3 2 4 13 (p512 [
  0xe93548f330f7c845d2d5712e23ea525d1668cb4f98bc4c4591e69852942c58f9fe638346270f4dcff18ac73fa32344774dcc793844b04910b536916472960705,
  0x55221b51e07aa514a6298ef918a47d246d34452ad4f33d07722c8f9163ba9606315a223c87a4662c7d1708587a2f3d7ca1c244d68798a53d0f3fd42315a218a9,
  0x4123c629a6a50a518e97429a231c7f13cd13
       ]) (by decide +kernel))
       (chk 9 5 3 3 6 16 (p512 [
  0xe4689f32502ac9ed7414669a6d0a548cb53698a2d5a21b5f231503355413e6673d2ea2a9a69a98b2d0d23fc87818411fc8f1224d7ca2c12e91b45a68ca560b1f,
  0x8af99e8fd1254a53549ea68b87145cee3153545be62634c619b4a9986a5080a95fa2a8ff23c878cc5c34be52a142c5255a2504d14044b88f9a8f93464a1a6323,
  0xf90772f91e950dad189848c767da82ff29a1de270f097639f32d82c9c296066a87f1c444d345453523cda3bab49aa672d7c8b529434d87033546a885354fe285,
  0x438f93447f11242b1c81a470fa78a5535033466e53cd1a58398ee479f21fd3c355a67d90348e7aa5c3cb794aff4a8a7a1ea54548ad1463a2e1dcc75686d3167a,
  0xa315237c8910f9529ac8598cf422d8b4b18e22d4a7cc4c649f2a13f82327164a5499be513344232c93e4553f52a6888d0347c5c5290943df21b44d1442a9a4f2,
  0x9508a7a2c856294f40cd1296b58acdadf6354c52969f0f18aff9a8ff12d7faae84c4c638ee36a4622d8a54d434b8c8439bdf222d03344628fb3154a22c891dda,
  0xb9fc4cd198791e48d197f82ea546998a4392aa5a7c0c918895a98e4ab4436a5a9a9f69898a1dc8b26a9541636899594f4adc4e46f912a37895294819a291358c,
  0x62a374f0fd1871b3153352bfc4d4e27e94a324d512f351164b8a13b8ae2618aa1244551aa719ec3c62a522aa32792330526a46d86a0830d4b1323698d3d5f9
       ]) (by decide +kernel))
      )
      (br 67
       (chk 9 4 2 2 5 20 (p512 [
  0x541c215526295af91524494b43df7176a98681885689350daa9263190e30913513537238cb1b06890d0727a06d310946d9256bec464d341d9268c1438ad52a8f,
  0x7dcd4da268bac90f96a8fb8db4c43df68fc1d2a1c58a43c4a8f97d994510ba4d9e4219bd0ac30d20443687a57548f27c8809126d1c4795a81fa6d988893ed673,
  0x2de959a9fa8964a3a2b27d9e52921e378c54c66e4a5317db54939f66292d8da52f9202b518a598ca4056abcc749b9f69196a8cc7d4b1709b1c5520aa11760a5a,
  0x1052d63a4abfd4b03344878da598ad448b932871134518e2304f93f5aa910e27e96a36aa4a6a6a54a36355354651396a7a4c4fb938ba950b52564e12b2d14632,
  0x2a52d652f909ad650587a0e0257dcd448a5a44d5af93787c9c4951667c8f43881e9c5226d1aafd64aa48d9fea88891f22ba54da7e86b15147cb35cc74f91f31b,
  0xd0da6f2b52d93852a3a5690ac11aa7120aa7a269115134eb331151648ba0c6a53265a25aa89e4b556c7c5e60a4949557a27278d86aa0f27a28ad11f489514c48,
  0x3a1f0714a6a8893ec529921a4931b14ab91f63ca161e4b53d2826aabcfd1b51d8fcd4545352e95a3887f1c4c50c64a9f7330c93eea29acb63e898d34d64a1346,
  0x23aa523a5cc3cd51399
       ]) (by decide +kernel))
       (br 82
        (br 66
         (chk 7 3 2 1 4 12 (p512 [
  0x77c850bf47f2456610f25c64f926d17132522331b638771b436c7ca1818c740d161fd670515a2b5362e9a6790a125cfe5a8a146435c243f67a9ac9e262b4f317,
  0x673f4971aa63be44b9a7031a68b2cc59ad4339f64b877354c
         ]) (by decide +kernel))
         (chk 9 4 3 2 6 16 (p512 [
  0xaa6b30e971941d2a495091fa8c942928c7a8cb4284fe2558637cdc5098a8c8c584ca425cb33eca17ea4a8ecd42865a57a5212c3e52e6fb08d52e4af92c9e2717,
  0xa8a5cc39a879284a599697939ae7a304424fe34916972844952e4c5f65bc6b618fd4ccd33506b318d521e699e96d54e97270896a9862de6d574fd30cd2284569,
  0x5d489122cc8b1b535348c50d662a2c96ace3a619493e4458bac508961cd4314c18796b1d23a4b8ff5e4fb25cd3271166a96a508ce22d8a5246d7e8629a51d284,
  0x25dfe1fd2931cac8a30f1868e9f31f12263916ff3c82e8da3fa5c5c8b9194c68b2a28907634c7f2ea460a4dc6740461b1c4de3f1b0c3318ce34bfd2b030da304,
  0x8d64486a9fc77224448d63fc9c3e46b2e9054492b073188998a7da467f1f86a912633151b07f4592218d123ccd63e12c2e9728e9e45cc14deb307fc78de5bd22,
  0xe12d87a550144c9a94728e658286f56c6e3e1f663c14d51224490724657e1e6b405ab3d0c56395a8dc4e4e1053b4cd1313d96c7c82a264c67b2794be409d0745,
  0x373d44ca89a49bd4cfe1fc3c9bc63448794143ca0a972263b271a66292d12a509171b608d5a8831916d31aa7f4889aa54c74751b98843df69544c3167699b1e0,
  0xf23fe0b1922aa3a9e2547d974ad8d95b53e7644c5d2b450a62fb9b91349515425498399341cff1aa9512a89339fc8786f53c258c67348846513568ba69254f22,
  0x6321e1fc4c62c149a8da2862682a4450a249da0250a5499a3a3fd1dad8569a51d21e8b629e445912544a187a6e2447e9a4a14a86932c56c4c67254
         ]) (by decide +kernel))
        )
        (chk 7 3 2 1 4 14 (p512 [
  0xd4f26d4787eaa5031fd422d53d44c7716ab340cc744836a3c225315498e47b549714225d1d3e54643c693c861474d58990f1547f284a91422e9b60a856195a6f,
  0x37054a5a23f55295304c52e46392a12ad3368977e9053ca14369aa7c99240471262d14aa240319fdf25d23e899b4454da7eb15221b4b54b82ea44b52cc898ba2,
  0x8c85d1e6023890f25c319
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_3 : ClosedState 218 (0x1000006001000208000000000000000000000, 0x2000000000000000000800001ffe000080800000000000000000000) :=
  (br 71
   (chk 8 3 2 2 4 16 (p512 [
  0xc50962459f2334b932e1e968a12b4930b932e2a2788a9f2a12e4509975313cda838ad32d2e9546846bec4592a83a84fe59858a1e5ca34ab28489548c8cc63317,
  0xa66122ca991a69a655a95113a39053ec89be4894c64e20a3e90449d4736a543dac456a1e1e2342564e3390e99136b18a9252344da64b183aa41368cb54f24bac,
  0x8ef473c8ca7f1c4ab878b1456328b1f6658fb34ca19f7313e64e1dc8718658a5c65be531878712c492ae4234b1879f649e26a18a8d33ec8b18658a860e24c46a,
  0x14746ac4ad24e8394213649a655a559b4828e24d83f7d84ba6c839fdfe55819683
   ]) (by decide +kernel))
   (br 77
    (chk 8 7 4 4 6 17 (p512 [
  0x71aab32a532838414a94c9426686d2ce53271fe6ac1d3e1072853e3b944c1588fb27c6988e2ba55267d11a334e26095a1476595cfb116977f858a26569de370f,
  0xd6a0a133d0df1d938fb44c09ed52588d13d27071f6a9c9d5b2946c15a9ecfd537d8b1356621327f225520a999a2691c1d47458d315b5c9428d066954fbfc7f85,
  0x4aa0a732e68a0fecd4748d24b45588a1c14f94751544ca121282c66a7270fb4264689836d1c58a5cfb28e336b3231aa46a3a938384a9636d0469d47f28646cd2,
  0x258771d4a09f6516de265a7431726aaa6461a66d2b4368c64fa35270712a19a992a60a3351a1d52e2b6321ab4112a3911a6addc37c7572113a0a65252b4d0925,
  0x48d330355176791a269714344cb391d1c6789911a971a62c6b2b9
    ]) (by decide +kernel))
    (chk 9 4 2 2 6 20 (p512 [
  0xd9a81c882a5305053f856a5d058c95220a95464a95c8d527c464a9a9a7282a1c7d90f3ee6a28553178d89c829d0e0b2745d2d0a57d8a527d427f1427daa652b3,
  0x29678f92354a59077264877d8fb252a0a2a8d34e87532668b9f61e4d30f97da35192788bbed19a9cc52aad10143d3d4c95a2b52e4150f3794a0a260c3d0145d2,
  0x65b54fb8c8cf45c93c1c46c4c458997dc6c4b8fb939559aca5f210e8d07114c9e43a655243c2fadb071291dd1a7c8ff3232946d322354afb09e4687da35253e5,
  0x8e28b0ae3a8cf3fd1b3f8b18c8ba22a7ca7e775cd0746a5420aa626a1252139823f83bc8ca18b8b9878d514b0f3eea212e13c3d170b250c4c8794afb9a825d0f,
  0xd721418b99f6d4b450d538ba373d949270ce609274f917677f89692a698e25320a50505469178eae45c8fb4cd419cca60e1628d23a668fa1dc7fc1cc3469158c,
  0xb28a22c9cbec7741c6280a349496280c4c3ed1b194a89522e8d2671d54ae445414a953bd4e2e2f8a54d446c14cd4e64e3e42da953bc5e3649d0f11a45d9c4597,
  0x972da344bb342347954d05939f52a1277d89549e665b62e8d0fb1d54ca403524d147daac32a4d1a44838a34892462347148e8707112fb4f869cf4cd13d69964f,
  0x98a6467a1e83a2d330a9d9d317f9ab170d5529f51a1f445a946094a4fbfc268fa733c8791f4cd4ba542354a0fb46a64e22945894a9f3e8fb1650525c5885910c,
  0xff1a67d9123e87133489304b14f87d4bd14469127f8e21f646a0aff3eaa421ca52c47f7f87d2952d4f48289f4ca82ff1534569841d271d93eff093a0e3b27df6,
  0x8c91a790c2459f4988fe14cfa45a644c916b10e23e83322d51334b114a60a24209c53e
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_4 : ClosedState 218 (0x6001000208000000000000000000000, 0x2000000000000000001000001ffe000080800800000000000000000) :=
  (br 139
   (br 74
    (chk 8 4 2 2 5 16 (p512 [
  0x49831b3b89f2958f0af4f09f33c6cb9599193ec7f84e4b8b1ca53f3b9672d0b93b967151f3338f8294a61996727167091668f9563bcb62647c85ae4ff2a60ea1,
  0xe63e1de1e9716627cc37d9622e458a02a513e5ca251a2cc3e9f6772671f2c52f191623baac234e645a6a5ad3508d1fc964f99e9e4b98927c4b5274fd3f2913ec,
  0x4512260a82b32e4ca14a7fac47fcc452ab483ae51afb17232cb32e4f21dcad2e51b0f0b65985e44cee83849ca72941cb31ddf6166d515cff9692d1dc653fc59a,
  0x1c4b14c47d036838eecb13c14a569ccb98591b3fcfe29522264e241c1765a7eca5
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 18 (p512 [
  0x29568923a25c7f29a8452932265aab3232438ad2cec2234c9a896255942a996929142559dcc514f4c8fb286524b972b31225091232d322ccb92ad0e58aa64f13,
  0xe47071325c8c12cc9aa4b451f646d5d3d45935548a1a9e9fd046a88d284b925cab45cd42cc9711a66c8caba5ca6121fa7d1326a92ead14a839f655b1432dfe6,
  0xf999c7c1672d405253fe9628731494acac729162b91734b0a5b2dfe2c53d94cb5f63fd01494b9508c9196a1926649c442d965ca352e2c46a8c94399a1e6f6c55,
  0x2ceb6aa72959d0c3295a5c8b9599354a450531369f3150a1224ad3b8d559cb432a2b3f668cd2847ea2b25166b99e877157252bab95889f464335565cc0480b2e,
  0x64ca1ec90ee97234a592f194588d48d0f54862aad2924a26c553f18b0f162b9156588e62e59629a7c5897229aa5f6097264a25c96d438ad6685292ec948e7ad5,
  0x3d4d4f142cd216a894359948cd35572194cd12e66b544c8cd949726adb43559687972252fb335fa508d52e6a3539eacc3c91a9a84b9ed72334b12e64694a3224,
  0x9a55a851210f4b19753c8745a64a9568b119a588b165a2ca95cbec4b916266b6a7893a9e2e952c925d0e669255b43b967a9a025b50143d2c56b3466a8636494b,
  0xf44c871509f20ea912a58a0e68d956509dd4a16265514c5244668ab2449f629627119aa14685332c528fd1ccff65a4a50a2c43aa4fa2ce54bfc7c8cb4399ac51,
  0x3e5928c8a53e4f248d9ac509122ca91224c9c439a25928c90f1151acf4399feb146cc42e41c5ab313f6ce9712e43d8a468a5a797d163234a52d246ff4f8c9549,
  0x52a34a943c52a5292ac491b34
    ]) (by decide +kernel))
   )
   (br 154
    (chk 9 3 2 2 6 17 (p512 [
  0x38d55cc3c438d5234f930ece21d4789c7d2a3ed5324a4cc4c284b387a0232cb3a59253ee269593919284559fe309874d0cba6a347da868f933a3a4e4ccb60aa9,
  0xe6a89f4bacd2b1f2ce93898c9c6f22d9643c8da3e87a67277d8a14bbfc46cee7f84c95afb51c7d966a8c4c878ad2e6ae5b49151e271f0e256bfd0e46d1321c4,
  0x652b64960a1aa9f9ea271b4d833b34668809bd1b0518255cf44159a6aacd72234972de9b252a12ac46c7ca46ab3b92e404cd305361292e9826a985729f0fe4f9,
  0x8469dc71399aa9f6284c4ca99062a9499449aa44ccd9c93f1b2b61864a2862648ca56624a7721e4694296c6c66ca412e796aacd5a5ad255148b19a23626d51aa,
  0xc2e4cb92c1482a1e424b9495962ce9f3d05cc95494c52a628b6a5482b14939e94afb4fc9c558ba8d833468cd0ee734f81dc51615f68d1013ba2c5594a890de7d,
  0x53ec62892d9cfb529aa4b523414fb142954cc6c6a92e5ca0b450f97da125c85198909a88652e45c9927550ca5661663f49b2ce1280a36246d5285292ad1b66d9,
  0x1d3e4c438a7c49716b3143164b33ed3eb92ad2f0f21e254775098a2aca508d174ee9fa84256523bab5f62647da8248c4d362542897225a9e9e4cd648992552ed,
  0x5b2907f59a327ed1c899361224ab54b3a26ab3b84a956fb438b9354899825692a2da48d9c24d5e363557287598cd20a668ab44922156fb1849b4ad9c5c966aba,
  0x11b2334c59a4a8eae491909335059996653e
    ]) (by decide +kernel))
    (br 84
     (chk 8 3 2 2 4 16 (p512 [
  0xb41c9395a83be4ff94c4c10ed34ca0a9183b90e46b55053ecda619120eed53fd4a1364051b3147df24c566508389dd56952524d83260e33bfcd51f63ea6e7eb1,
  0xff3f32cfb050ff8a8166878ea470f23a91bfc46a3a2e51b51e7f1f9c90721e41dfe80cfd1f96864cfc9fc7d071f2a1928d50e22b6365ccfc4695aa8a8af9938f,
  0x448aa024a50f2e5f60eed52e60e7fd2c619aa354a8a032530c7a18a559ff0109b6a93291284da2024067f4927f1f1666ac965a1aab932d1a43c7da3e526523ed,
  0xf92b4b911f2ad0f3b9f656cc4388719fd
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 17 (p512 [
  0x3c84a26829f6a59f8a52b4a11f7494fe4a21c43a26829f2c10f250a544f67e415f256d15332720a6490f414c92489f09f7d86d829bc82a630f10e959fc7e36b3,
  0x4552a4168b2791cfc4a9721aa9556e5a415f27ec7e5227cf9124d507942582988c92e5228712227df6848cd4b4ad124a5262a4c25f2325131054fbec64a3a6ad,
  0x8cdb6b269e52ca5a9c9c8a89789a0b470a109556a6466a7e4e24707415aaf920e6347da0b0b475459389552cc98a8a7895489432719e4c92e25542653565a105,
  0xa3ea660a8ca54f226c7cc3c3e8cd5694727c794a8991f4cb2727e7e9371f4b925474d51424aa7a424fb4953e8e8796acfd7225b4348c6493d52df629444f0e52,
  0x9a364ec523696ab444e4e4b892c168e91a6e531f18285a02202309f51309a3e90eada8a1014962727a4a64f964925184938aa2032741692879f299132ad026a7,
  0x6aad423350744c899aa4c99b1b56891a64c92b446a5c82a26911473b9053254793c6d3614c4ca6cb79474d90b49d1550c6caca46ab4a837a272751c93aac8288,
  0xa96c1d130fb48cd3839cc57246234952b5f61dd5389c9e525b4734252541482993134c63644e1e9b0e2559054f54a1c48d2631b4487744c448609dc67528b14,
  0x5498846cc65a89896a3489c9e4624e49d32fb8d85bd2a89c9d0724e9fc8c6599b2d94ab444d25838c59384c4593148b91a164c64a5552f070c593a4b136a891a,
  0xa7e3bc9c8b33e264951383a8493855d05f649c3baaccf50a0e65a2485885cc4989a6738389ccc61e2ad130738d8735294f918ab236272733c53d5b968cf0750a,
  0xa5234aaa630f33c5711a7320e7d90f459071451ac5091262996a96b39883a4c9f629c48d8733148d9399e46c2f
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_5 : ClosedState 218 (0x6001000200000004000000000000000, 0x2000000000000000000000001ffe000089800000000000000000000) :=
  (br 71
   (chk 9 5 2 2 5 17 (p512 [
  0xb2cd6a0ae87aea848498eac715c2c64f073facd921a2992d5a60e2b52cd2e51c9d8ea933fcd3216cf1fe97041e1673589ec19d21218f64553e1c56a4bb2d1a95,
  0xe70f4f8b327cad048c0d3f0f166973262e3349099a9f3ec355f6b316697166669970520e4bb44c936a644c8d22656651894a82968712160e1c4f6b11134559ec,
  0x5059eb54fa3417e0e3d85f33c3fe0e8d1d90b2172544c81a424d24301194a4b3c6f324975988d414d323e0e8ea8a907828d37dbfc448f68a9bc698431a4f2344,
  0xbe2bc3cff58ab4505460eca307149c1ccb1ed6262822acb49ac58e40c3c8aa933b843c10d0e25d1c6f638ed01568890892e8e2d1090bfe6ea483095d261c62a,
  0x824e0e4d966b13fdf63fcdea30c93d986970ff3349b3c9a66492e2c4ff5185187966a2a9f378d325cf69120659a520f69724c45b4c87121879e5aa0e45d18e17,
  0x11f6d167a6c42cd36898a1e42ea7242984a23ec8787183881c3d198aa4c3ed0593a32ff216389267f8934da4ab5588688db0544a7c8fa0e4d8c519e58ad4ff82,
  0x10f464c91ed1524a878be898e30716a3cbfc649622d443c4d589495aacc5896b038383
   ]) (by decide +kernel))
   (br 74
    (br 70
     (chk 8 3 2 2 5 16 (p512 [
  0x17f8cb0ff68a7c9b2ba5c3388619d030673b8d6c711657678cf15c49cfb638e67fc1c41c8667c7d3ea106b1dd62518b51164cb3c7731c971164bc3d9615d427b,
  0x47a99052aa167324e49b2661a167fca4a3689aa19c711269f28d8ecf10328dfe878ee678c745c8799eb112d30a1e349632165a944854a5a9214d9a240cc90e2d,
  0x12343d3e439a66b21e531dc1332742d3e45b2ca313f150ff5893e4c4b50ce7f8
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 18 (p512 [
  0xfc7dfe27c52d4c52c4c9323703508d51aa10e7f33d8e4bc9c24c7b21d8e4f92f0f19f1f598c71057fa6cb34b64212efb1dd1f14a8fa7c188d54f92e8face2f19,
  0xb879284c91c43f5664f8f2d5878c929490b4c89bf41a4875296a9b345fe24a1d624a31ab4329440c91345fe6aa6c44c7f32cb3639366ac2c52b4e0a970a359ca,
  0xa28b6ff94ad44f996324e209675294fe142a57e81a4cb27e0e63a94a30fb4393eb36a85987194b243fb546aa7cae42c6a94a294d57ea7c0d81b5089e689fd1f8,
  0xd9f2709e99b4d4f99eff29e7f91740cb34fbf652a10d24f52d589a66493633c67a8a7fac449d632145cc93984d93787a2e9f8d8b109cc31cc82a2e4851739a7c,
  0xf8f9669f8d8398ea9f206cf13e8f99e7103fbec4fcba38cb4933358e8f831e2a84bec9bb072d3353f0b07f5894a49824cae39c1d17294969d53e0ce31a263d95,
  0x7457459464985d24d3f0b05722aabc2cce7f12633c5f589c451ceaa694afd6389f162528fb54d3e67881a7e3f273f5137f8b129458bf50b0fd528da4ca0a1f6f,
  0x94529329f87893294529932714652b3c9913252a7e0a7908a6a903136819a32714a1e8d13c99c6887a870a53548e3bc3d3e67b4c858d187aa62962e27cb328c1,
  0x11717d1f41cfb10b599fe5293639b3c0ff272da16c713e1fc90a7ccf3054a4a4d54c8d208563acc9b648c716663a
     ]) (by decide +kernel))
    )
    (br 79
     (br 57
      (chk 7 5 3 3 5 15 (p512 [
  0xcabe4d9468d83883937378787f234509370f3b86f4947fa0ea124698b443b9f6d39382148d7da858f2112241c6b26f1f90899368a19f6219424a56b071eda317,
  0x993748e66849492bb0511aa393c1c3b91f9199e83c3c299ec344a58798a1d48b2143794c629ac5098a4888df6c71614cd1f4d9f60b51db1a92a6cd1109b19fc4,
  0x1f615ca3231f617c9b1dd2791926cf2ba4
      ]) (by decide +kernel))
      (br 144
       (chk 8 4 2 2 5 16 (p512 [
  0x54da19d1351105506ba96c64b0af7270a169a65fe2835116252b560e27e65a952345410b517f9aa49e470794a6c0fe8c932798792e25c658fe2f9372946caeb3,
  0x6df6a11121635183a624c50756d011328d24e988ed431f0724695d54c87c0cf243d0521e83c8c6f0fe8d45d3214b0f58b547d88e9aa65a94a110a6aa768e8a53,
  0x85335fe20a8d1f6939278bbfd4a24ec73fc49d2931ca27f58b2c405251fe4e4a42b8d4e21dc714051a0463b87fa34879ff271d8be69cdc1aa7271494a8abe69c,
  0x15b1c4b1132588ec45e4687a625731cbf87da345a933277f98f071dc1e4
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 17 (p512 [
  0x694635512c50ea145072251d1968ec9cfd7fa366aa6430a0251a951a0579498afb2cd6a26e588b138aba453447f98e669b542284c73fcb518a589fe63a8e3317,
  0x92316a5092f071bc4ca323792ed546d665724e7f966127456beb11aa7fa6449d32528a5519bdf63543fda26a966991faa54b8919aa8392ecb47c839074390f6,
  0x2e9aa62b3522107918be4bbfc7dc6ccf0cb3354f7f99e25d0f83c0d3241d031267fa36d146449d5f50c9b68ad5622029bc1cfb0ea58d7441d326d19e2f8fed15,
  0x123057d883b1c3b10f475079bb441058e3c99a6d7fa84428ba165263ed4a4c93f3792eb30d140c4583a2a1e88291a9b23a7d86951471948d68d936d15a86b1c4,
  0x72d64eff6891d62893d253f11d7f9261854ac721e63c0d1b0708718a890a2294b1338b5438911c4b16ac0d077fa6c2390a25aa0aba82914d12e9261744694b3d,
  0x7a64f219b0f29463844b45459ebfcd50c2809a30546b2c878894c64e48d0f46c5a0de891b47fa94d110b5299eb163bec93a4629482a1e42d4a669e58e7f89309,
  0x91b4414a873443b7f8a51aa3f54ac74b86ac3cd31a263c14de48c82c3c49c97829271c61ec70c787a2aff087455fe6
       ]) (by decide +kernel))
      )
     )
     (br 75
      (chk 9 5 2 2 4 17 (p512 [
  0x70875696a509a24cbecb33fe1e0e2fb1dd1324c324e2a12ce3210ec71dc21daa94acc3ba163359238932a10ae61b44fe43c2958ead18ed12d485a2665a2d1b17,
  0xc58e33c9ba1e679944db5416b374dbfc7fab6061c4a168a2c1758e7e9368fa1e135013f49b126188f24dab5aa4cacc3fdfa1faff32c649bc4cb44e23f50b8f92,
  0xb51a5a208ead284710875694279639b415d36449961c4be143073ec4ecd54dd45197f8c3464d51aa711aa7fa361e3fcc32b63e2b48387b5691ccb22665a34509,
  0xa248ab51a14663ab4474d383a843fa6e0617ca3688a115a5091c899968d0c75095a4dc0cd1879dc43c14bfd36484908ae7913705508715a821cf2d556881a64,
  0x2790f66119701528a50e292cfd9e4a45324280a9626ad3245290710a7f1927122a844c99e6384c8992f8ea455087fca4655ab443f51913c8e07da9496ad32cfe,
  0x2169f91c37a34ae92187a3248432e4
      ]) (by decide +kernel))
      (br 144
       (chk 7 4 2 2 4 12 (p512 [
  0x9a84fe10e49bfc6f1fc52a8287ab449b4444a0e1fc49d0d2789a851a11a4988b24cba43ca139996b1354e2226a14b5390cf154dc7b4c4891622255a96ace32c7,
  0x514a69a2c9396ad128c6896221e68a826acdcfb34c2d5039ba1f1945a6c2d51693ab41bc56c0d4a2c4ad3fd462cca35085324e4753982912a51178e885588ea4,
  0x414b
       ]) (by decide +kernel))
       (br 139
        (chk 7 4 2 2 4 12 (p512 [
  0x61bc588a513cff5191548bec295f7194680746d3fa1e2245d32a95920e2809661fc3797447ae914294793f9266d3448ca4e30da22946fae87f24cdb1350b1c77,
  0xad13f52a2cc51265ab4445887598d62c432a1c6f2242790a43a8c51a45f
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 20 (p512 [
  0xf562d17f846ab4fb1fe82b2c13566658b332c44a3b5928963312620e489234b2628da6112582c04528a53789e7f830962a58291aa31928298a6594658a4d8e87,
  0x34d3414cb81889a0ec93ed0524e8fa2a7d90585cfc379325a8996595b031325a92626caed19484c9463b9966e20aa52b46593f23287cdd1f4d9268b09b0b3273,
  0x65a94688a5345f68ca8c1966152a2468962910ee4588b0fe51965f687ab444cfe389461fc3d2be83cdc719f8718182e94633c771368a851ac711347df68ca0a2,
  0xa847b0879654a93448cb3244986f1d4e242a842c88b87ab4649ed2216252c14318a5378c57fbec379427da44619428920a4494248c649fa4d4620acb0c21bc8b,
  0x8f642c7f464c524a30c143fd964285d41c851c61e0ed92b1116688e236a84599a27f9921dc7f32c6f5298a0e23694cb350c4d260b264a7b314040baa5229a23a,
  0x9d4a6d344fe3992504b7d88e879fa38974928e2630d230cbe236fb11eae0ce532026932859ac465415138c885a32a18a8fd7f86a9e4c92847da3223ab4fea545,
  0xd8185aab307f838ee34b45266d0772cd6223487861328beb3528d532d2641c3fd6246b44b35086aacc7fa84d133a2c3686d2fa0249d291ac6f33458d048ad741,
  0x39832d132aa13272b8a13fa6e52d1105a49fa878a52c6064b4fd1973f126569430311350b46520ca49a866e399dc9e9962642854a4cca5660f259a65a2194d53,
  0x23546284b3a8e6e3d91d24e89a84b57f899285070f24cbfc4c9cd260ec3c8d6b10fe2b9cd36284b52342f9cc3793228f1317d427f20e46a867b0ff50932a1a4c,
  0xce83bec51c14245969294342c0b34f2d59327143838cf47a48cb4967f29105
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_6 : ClosedState 218 (0x1000006001000200000000000000000000000, 0x2000000000000000000000001ffe000088800004000000000000000) :=
  (br 142
   (br 77
    (chk 8 4 2 2 5 15 (p512 [
  0x1dec6f1dc7fcccd12f6b53e53f2711a5095a7c88d2d5033e4756190f3fc5a9862b58281a2cf95288d10345ab471304b5588ff1fe2b48f83883d0d628b2cdaa97,
  0xd45ca527f9268d83a7c16b9f99e89cddfe4dc2a49f9fbfc2cca94dd32938393710a348a681a7c49c1c7fab61e8f196838d167868b3c8f43ef64a5f23b8ff4d49,
  0xb94b43be75a24fdf2cf21e38a528d9aa7f8609a6ff33c2029ad4c8d7f99f2d9b8c134c556db2d6253532cce3453330cee30d5f2655143c7f94a5c87aa10ff9fa,
  0x569fc56b047524699cc4899ac4c5a65aaa503132d12462c662224b92c4d62948d50837d049943d661dc
    ]) (by decide +kernel))
    (chk 9 4 3 2 4 18 (p512 [
  0x5b4c21eff4caa51ead20a4150fce9823451718e6f4b92945d0f5a92d1970f3e66a1bc37ca456e0ac71176aa7c5696a8f06f6a93e478d145e52973f850b1d52b3,
  0xb47f21d964a4cf7c82e4ab879fe23626974595241c8b9170f15244c8932d2e0ea7f41ca950cb437a2eab6386f0dec74dc81a82398ee639fc8b1079383cb54994,
  0x429072246898e80b0d1a55cdc54881b0c6f469565aae51e29452b1c731a222c7f0ab2e9627763a34711a26388b38a5c5a87f6387f45a3c6191ea989a845c8ee1,
  0xa028d2a4399fe2fa7e6e4e4328e73738834e7e5f45cc4986698d35a94a54cde5225c52ad5171628b1168ba357243c7316a5f18e8bc04415ff070e2548fe2a47f,
  0xcb111a9f0fe8195636b45324c45c9133726e234d52161e4dccb8ba7c27d1ac722a63c4c5aa2e4c8b97fab30754a3c638b530d172a442b1e021cc5ab4c63c9c61,
  0x21c41c5fe63a345298e971fe1c499468c74bcb5973120a688619b48b5a9a62d40da8aa0f0f415728d34d3e2e4710f22151a38ac4d349846c1cb951889ae55622,
  0xa587ae416acf5ca2e949aacb1563b9296588d45d73134b92916a3195246a4617c6ab91ac93a6e354994de1e8bb2d3e32c6588b30cd11969f469530f2ad8f432a,
  0x622ad6a14a55abe8d2a454b1d722668d116d3081916cf5c9329bad44c96ab12a42952e40517294a92651a9f659ac2e489458fe2253268881a95262d4239a22c4,
  0x27eb909eba95246962294b149cee26b5d4cce255c4f9dc7143b2c2e6b6b78659a27717e8299cdc2d5a2890da28d074c9
    ]) (by decide +kernel))
   )
   (br 150
    (br 84
     (chk 6 4 2 1 4 13 (p512 [
  0x31cca13fc589aa9b83a3c4c96a294354a52266e8fbfd074d87fa950745d96235429f11a2344fa95963eccb225664c55623542c70d320e9915335532877f98ead,
  0x98d4cb11363d94244859a1d1
     ]) (by decide +kernel))
     (br 89
      (chk 7 4 3 2 5 13 (p512 [
  0xe5aa9427e0e22d299198e4a55331e8e354c752d0c57e8eab92357ca11f65098c48d62978395346e1e9b11b8790f63863a3f0f46e8e47e2f3518e24a8bc3dab19,
  0x2c4b521c58a4c6f27c25d5ad520e8fd1c92a2
      ]) (by decide +kernel))
      (br 77
       (chk 8 5 3 3 5 17 (p512 [
  0xe2c5092f6658619177b32d4a91c1daa2553747d1315a256b25291e91c1e522c4712b4d520e41d6a2522b4d5acdecb5415011be669d8b5294c389a4644a2dfe97,
  0x199cdc2d4b1224a53066e872baa0b2c5aaa291c1d3eff1163692614269c1c4aa8a84c8c69c3d9e07199c1d1f4dd0f23e5aa55fe255a34711a588b121ed13e51,
  0xfb4c46ab4cb50c24c9125ac7d0e0fe2bc1c468659ab532c48d5282ab3f7d8e280a3e995a879264a53555a875dc4499e07569dae0e8f4589fad62630fae8c1545,
  0x48c8d2c4a1459f2354a1a53234f91e1dc8f09e1c44f3565291925a0a7d27070ea8387522cca27c6f4d5534789b95c8f466370f26299a3e23e99dec758383895a,
  0x55c4f9a24acdd190959bc4c588609ab3723e663548f3688f21c63809378c89589c7d2314a35646a094348cd33365213329
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 18 (p512 [
  0xd4f8f927c52a823a89f46d4447852bec8f4253e87cd4adc662e162ad26e83a8f430cf296c2568ff8995f1643d4aa34aca523e46aa99c43ee66afcd4adc658ea1,
  0x82cdd1e504b17fa5456e0e678d34a907388ff8987f1f33534e3f294b8ff2acd31291fd359bbec94a3ca1c1c4b9357fa0e2c56a71464879317f8ffab8a51ce0e8,
  0x334bb6120e990ef132b6522243352a688becf4c44c53f7fd1c949f2414753f8953e4e2634932251b0726e51d4183a627cc3d1e1a689bfc8f162714645ab44f90,
  0x87fa1ce621e975594745c11a69b54ea235626120e99478cf2acff5aa544ba624788f8390787a2e3ead11a66962689374049b937839ac89a0e19e3e957f812aa5,
  0x4388c335226aa8f6ff08f22e0e84b4e52525130d22f85f45b4c45889a0e976388f469a75118f3513b51e1e22e0e135879758f43a086aa5c7311a8f0a1c1d13bd,
  0x8a347fa1e45b4ca1a27194787db3cff21e33d0f7dd5ca191f470fb23dff172266591723ebe3ed4399b1e6a0fb3f91eb1dbc67cdd572474720f3f08fb787f67d4,
  0x392e4cd4383a2620e97458ff33d51ac86794383a5d1b2adf243cff4fca1c4c7741ca18a545d9683be43ed2f59638d53e54724c41e8f433fc3998e3baa2255f25,
  0x34d0e1c4be993053e1f2829cc43d134a89563d0c46d449f4656213e44bfc970d530962354ee1a9128d0c6286c14a91222533350da468395c52a589131952b2c4,
  0x6384a8ff0766a7616b61a89a729095469622c4d3929820de9f28d334108d62d33b09131570f21f174c89960cd433c9711ed321f434c89d9fe8711e2091733d43,
  0x4685596a9727d121328d34c55a5d2a234510369a4ba952c483a651e2558f051625593e
       ]) (by decide +kernel))
      )
     )
    )
    (br 160
     (br 154
      (chk 8 3 2 2 5 13 (p512 [
  0x42e5aa1aaf911a3a9f295316b1a4f036794522c9fa4622e32bc8c25cb55fe514679564fdfe891fe33ea65763ea14c8f9355452325ce846a9575f232a1ccd8ead,
  0x2eada7e473d21e2e47f26d9a49c87a2f372ac8f836a2cfe34d239ebfd32172898c32166ecf09b22d9e2e53f3f273234684e5128d1d58e2acc712a8d2b75d7ca8,
  0xcd6aae428cab4c84fc8b4c89914432cd0f44f9468546b447f97255a2ec121e6984492acd7c9721fe8bbecb9206d3ad87cc3c7c9b5820b9559aaff2ce9bb3c87a,
  0x894c9054d94655966cd0
      ]) (by decide +kernel))
      (br 86
       (chk 8 4 2 2 5 17 (p512 [
  0x343c7fa1e972a67fa856207b47b4c92a2e976a883ac4b534cd59486a9746f33cff1fe8b46846a4e36a52ff558d349c3f8b34b8a469a7e8905d368c659a85331f,
  0xc8c723263bfc7f1724d8eb0f45a3467a1e37a522644ce756d368bda6c6b3ec7d9dc1adaa55a5c1a5320bb073fe52176a63fd19b8a3d2a2643d8de8f2ad16d30b,
  0x970d2849539f9fe4e2845992a87b3c9f916ff4da648a86b32dfe354de26ea1a3e8e674449845ae4eafcfcb6c252a31c589aa5d12a931bcee144a106250db5157,
  0xa5d5318eab3f8ab93b5423ccf43cb6bfcaca8695589236aa6c5a9499f9fe2c4612845a90e3ecab2873a7918e8b3fcfe246499feb135537292067ca124586a9fe,
  0x25c7f9269189743cc71910a609fe18e5f21cf240d561e51617d2a7f10a336a6a115318e47aacfef90634b95606127
       ]) (by decide +kernel))
       (br 80
        (chk 7 3 2 2 5 16 (p512 [
  0x50b93fc4b9bcfcf92869cc551e1cc3b0dab94d84cb3d3f19e291fe67a546793eb98f96547c9b2e53d838c733c23cce45bfc45a2e6f08b5f6da33da29348e268d,
  0x4899458995447c8ea5597c73369fc7c96d554f99eb4d190ff4ca4a27d0a264b12130f6687a3aa6c4f99e33c31d3f4499ec312c7348e6e27c5d19e535c84c8ec9,
  0x2e4cd19a4aac466a6437953bea467f8e69f13e41686146a29f8998
        ]) (by decide +kernel))
        (chk 9 4 2 2 6 17 (p512 [
  0x91726ab0426d2583966bb8b39168db18b92ce12b51825c91eaba388d226d11a2c1129ba982345566ad0e461fe67a64b9354609aa3059668a7c4563ea1aada73d,
  0x35b6ea216a26abfd36234d10f22d51b512a2849832719e33cd14698f6b1562e4cbba9161128d356a2ff0cf27cd5468fbb5889a35fe9b498499e55f16259a4f0,
  0x4f91219c63345030624c90a9f2a71316f9fa0e8bb6a35fe9b23e2d4c13e6a231cb50de5c9a28d2aed6344cb27763172589326ac9c8b0d132d1a6ad45fe1f30f1,
  0x918b7d64b52e44f84b24c9e8f8b1b6a360e2146d3344699a378c32c52e4f89f49cdc9f86d33572a9a3e1e13e6aa9305264d12e4264b93459e47885344d54b8b5,
  0xd0c4f8b12e51a59c64265a2609aa5c8731754cb44b90cb4f92e559395cdb51ad31825c932378b10de4cbed9a2c46a9bd6d4685ca34cd498519724f9a28d286cd,
  0x526455932d116a55889848652ad16cd3f863a1f5515691973124d5498b98adf51a20e4b9967ca3431d9a11684b34fe23c8b6253922e7cdd50946a4ca8a3f59b6,
  0x3e33cc4c24fecd59c9c5a9f62241d5a2b13f81742e5feb5db6eac4b445110a24d0f2ad7241d96b14691f4dc304d1428b5669febb511a25c8cf32d1f3ed9a2ccd,
  0x136d0b17da3e2c49f344fe27c66b4458ae45c9e43558e44e7247ed61a2589736d83cfd09468ab27c5593eb90c65c9e427d9a68cfc55b04da304b927e849967da,
  0x555371969ca6e89cfd0920e7c9073e6ea5d45d56251bfc83a676b9fa
        ]) (by decide +kernel))
       )
      )
     )
     (br 86
      (br 148
       (chk 7 3 2 2 4 15 (p512 [
  0xb49dfe47aac3f91a5b447a464bc1c3cb3c3cc9d3255ad47d8ee99a0641d0333c7da127fa552e156ff17d0333c5a8829547b4c8b8a528aa8c1c83b3df641da71f,
  0xb88b7fa5c49d435451a4cc63d0eaa20e8993d153fc8acfd9e296beadaff4554a2344a966cf08b7fa0e4aa3c7f966974cbec7fa4e1cce226a3cbfe6e33e46a10f,
  0x12acf50c2559e8
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 20 (p512 [
  0xe11a9540cb30ff3ee1e67a0659a5c33e6e3fe1e4cdf68f1f640c3767903224b34bc7c23dff179a84fe6aff424598d646b5448e6b1b1fe1a545255f65aa3d0e99,
  0xfcf24996a0f2d53e4da59846a4f0747cab3fc3c916699fe20e8fb56066d2cd2e116acc1d0324c6f2ac50ac4f91fefb1aa2352e83c3c469524dcb543ce666c5d1,
  0x2149b849318ba0f0f156b51ab237c8cf18f5326aa289649c24549426f2924cc974a9526119eb51aa46ca97fa2a7c8954dd4987c5c309f22862e5ac1d1e8d0fe1,
  0xc7d5626cb8c1c83e6467b4c7b15263aeb3314a22d1363a0e41d1f4bc5daa5bd2330a2df75454a249cccc6aa28aa6317173455889fa2e8ab1d0711f9a89715d75,
  0xaa57f849df64ba94d51ecab1f27d956150b34b95628c8b285f25763852c0c7dbfcf945c319f26ab1e673515b32d8e31e6607f7db1c99a559e3fd331fcafc4c99,
  0xf1fe8f3faac4589543ccf27681c94a912e8b11eff11e8c8ff4590754ccdaad304393c930e2a1a3e7b465aa3ecd51fd563e4b31f2fb143256784bc5c1f68b45cd,
  0xce760b1529f2c71196388eae10c8b464175628f8a88b46517565fe2367f8e6b1294f6236f92c526a12d46387ca466a85d63c3c93bfce231cff097589f2fb1ff1,
  0x4ed5f639669723c167191c52e4ab5458d64c21ab1922a3fcfe388ff4dc3c54d233fd62fb459e41a53626d0f0c787a95237c8cf4fc4d91f7f91f3da5daa6f1624,
  0x7d8fb938be7110a38a6c2255da38f92cc8b91d543fd1621865a8a8bc248b48cff6ac6419f233fc5d588c73fc4649b1fcff5299f0f1173fd62454ff52beca6147,
  0x224
       ]) (by decide +kernel))
      )
      (br 76
       (chk 9 4 2 2 5 17 (p512 [
  0x18d122b294151e2466d454894fbfc3fd9e19e82cdd3f0f20230ccd4fc5c4593640cf93451e828f94153f0746a8426daa41c6aa7c7d91e5a89f23cda9b9e952b3,
  0xe954786be1e67cdc4aa626799a10f9e974cda1a3c4f5fe3985acf4cd478ff19b2719d371f12a42885254dafb0c64a55d4f6467fc1d3e1a64d8de7da3c651366,
  0xf4da3c26cae58830cda1fd9b357f8839b43fb36521b493a7a58a06ff0be6187f66ca52e252829b430c7b1c4dacd1d49b9f6699292c494b35fe3ed1f3e55d336,
  0x4fe1e22d2e1533f22c43a7c978b8a3a345d09da1eff46aa47faac33d074688966a7da22c45aa0a3a89f2c51aff33422d6a4f953070de4388d7f8459534712e0f,
  0x21e48d414957fb2cda9f11a5aa5c128ba369f22d4cf25d9a46ccb0fb43d9b351fe4a93e1cc9b32d9b0546a244fd0940c8b5a93f2531526f03415fe49d47454f9,
  0xa8287fcd483a6a68a34cd1a23fe7aae99a8793d334b583c8c6691a6f4d89512a5d3341c8de354e210d2a8d658270d343cb5aea7aff21e5aa7a4699b231bc268e,
  0xb51a11b058f88d7da6c5a9aa1964dd15353551aae9c49ab3434ccb52869b54f93442d52a5d0ca6596a6d9e99a174ff12a818fe45c8c4aa8c3fd2ab546b3c3c99,
  0x1628d1947d91acb2d411c6b4f4da1
       ]) (by decide +kernel))
       (br 77
        (chk 9 3 2 2 5 19 (p512 [
  0x3d4a91a5c404d51d52e3ecb543bfc51e7e11f3b8ae3b678a2a272948dfe8b0da7c8d52c5267fa3c0ce733554a33b3f1424aab73748dfe60d234050549a7e0e8d,
  0x4de7e94c4d16977f8ff46c3357250cd4f91a28193e29266d0e0a7ca144f92e5ab2c145434f96212d434ba3c4789f849f693878a10ee7da54571626a8949ab1f4,
  0xac4d543a2c1e64e4ec7513d0514a689426b254ce1059bccc8fa2c36a3e4794a28a6efb439371057d9b4cb2ba7c80a0a5a863404d54a95134d1f818c6a7f3747c,
  0x354f9378a194afb466262e4a12c449214d52948acf47da1237b36464544f22ad31a2279f3094989eccc2b8cf284b1478cf43b442c4a52d4fb43a542f2a50ce52,
  0x29f83b343ca6a6988f2144792a8b829f210a6d30cc13e67a588f90ea1d44f1960a9a8b17cc2427aaf1b66c3c335725191950882c7e8e22d01424fb529012028b,
  0x5c8daa13e5499ed554df20d24f986ff0ce61ca45291ef99e9b4508fb4de123e4b1454a292b1f458fb1aa58a2c9527e4624623d42652d4828d530e8e91a5c45a1,
  0x12aa53e45cc1c3fe6afb1f26ac8cb513e1e59ea98fb1a67dbfe6a2944f9cc12ac10d4571cc854f8956792eff16a8f828bfc0c41d5f3ca54a90c35490b050a54
        ]) (by decide +kernel))
        (br 89
         (chk 7 3 2 1 3 14 (p512 [
  0xa3a91241d423552a2566a08f5a9f64ab3cd52c4ce2d4a12c5162949511e972a2a98a59abec4b9f69aa3723252a12d67a3548b91e6ab34a52373d369fc47c64a9,
  0x3a9129743cfb252b509f4a6e2a10ea6aa54589aa356467d917426525acf466972414fb949b4509aa4a90f3ee7a33ca12b8fb252829aa9f21e9736cd4949a
         ]) (by decide +kernel))
         (br 80
          (chk 8 4 2 2 5 14 (p512 [
  0x78f861ca4a33e489137556527ca1ec7137555231ce529f16151d55949f28f0fe2997305839151f22bdd4ba9f64a9f268b3c679527c98e8f1299b9f291c1e268d,
  0xe6259726189a98f0f52d198bd0c39919334ab3884333ccd12d2a33d155cbed1e4543b8de3448ca2ca31b94acf43c5c86749c394a5fe3e50587a7c57cf94653f1,
  0x496be83a4611e49c1523339167f66a32b10de558fe2b87f1bcee0feff30c936787c9c4288389725b949f25d173050cf949f2954f84ab0c999a261b3d312c443c,
  0x98627c495d62e6d948a52ac8f144949a643c67ca5534a93547d0a5d7ccf48f8f6498c347c9f9a88fa7c933fb345a87120f3f4264ea89074cc4fa069495727093,
  0xf69712f053e42e8ea464a982a3c5587330e0a529729f2b2289f25461e8bcd43685d2897541c7da0e3d
          ]) (by decide +kernel))
          (br 54
           (chk 7 5 3 3 4 13 (p512 [
  0xeab08ca0a6a9ac469aa8f32dfea90952a438bfeba9e91e6683c95566b540d28d33cc18788b1be460e28d7d88d3563335045ec231469569188b16a717dca5729f,
  0xae997053e4c306546846a7acf1aa974a87dcd44b90e25eb25566ad34643488594cf44a49adb4628d5ca94389a23f8974c48923c7d8be34c35a352e47ae5f
           ]) (by decide +kernel))
           (br 71
            (chk 8 3 2 1 4 15 (p512 [
  0x56ff1bd2e2d4ab3da343d8fb67cf652d10fe19cb94691512a2fa2aff3e5260f28aa343451a66a54852c53e4152ecb0b18a9122c60e9a89f7c84334cb9346faa9,
  0x90ab19e55ad49546907594339167f1458399e2e4592e86a0d60a8d0fb93cf56211251a6255a366a1d49510940eda7f838ace931377f9269f28cd3838414b5589,
  0x334792d4d3063a5d624f84aa06b1101b6a7d9e1f687ac46aa0a545fe9f83a341625593f2946a7aacc545892e5aa2b1
            ]) (by decide +kernel))
            (chk 9 3 2 2 5 18 (p512 [
  0xeecf99817447af935355294b94a6b12e529dd154f869a1e7783ae63e8d083a7d726587db34999a27dd7c2ea7305469252345290a668a3339e83ed1a54b1df289,
  0xb14d4ee295f2970ae8389486135692a515d0763963186a528d9e404b10ff38b4452b2cf94ba56262a44e6be9496283a55050b12a4d63b83b96297af91525c2c4,
  0xa0afb43d8e951234f5154e4d55c887a46b92a4688ce3ca2a933b8a2c9cd543cf94152a9f838162c7529a255952b9172619a22c59e770639172914b355c824da2,
  0xc714aa7d9603bcfd0f5c8d6b111643c27a1eb91fceea51153b90f0ff5ca5d625aa4ca30933baa45894a57d272be61a94a3678c320a588ee87ae4cb3552e0a994,
  0x68291949e2a22c69916a57f839ac4fe27e9722e1e950a23292a345335896a9312a3faa468a0299a2e1728749ccd1730f3b8cf45cd54d4e2184d12ea5d3546ac5,
  0x44b9265493921ecf4a830e7e87a7c2e962a533421467a4f6d9499b1520a99a4e7f9164cccd9a86b27e465262e975c85e5164ba0223281b3d0f45ceea51c449e0,
  0xe4ee851aa5596a951a63c96a4a4b5a18559a6d519b298f89731e2626afb12e3cb4c52926b133450c9594ad41e54a42860a14b12692a66a7d962d49512b6568cf,
  0x27c45ae44b8c74d46a9c57225ccb0714ba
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
private theorem m1_sub_7 : ClosedState 218 (0x6001000200000000000000000000000, 0x2000000000000000001000001ffe000088800004000000000000000) :=
  (br 139
   (br 71
    (br 75
     (chk 8 3 2 2 4 14 (p512 [
  0xf25b193f458946558ab9aa32fb41d2a58e0619a589fad105094cd13eef65aa563e2c4531ad162553f3f626ff15a2599268838a2c66b45fe22c4d8799643d6699,
  0x744690b234bb47325860fe46cb6270707b4a9625452d22c957e84b4d632284b5354ab142c91bce24b5095dcc33f89515658ae4cb2b51b0f2c67d8e280a0e4d50,
  0xc93cac4750c32e9c4668d23a9867f1bca19ec568fb30cba379928d0c9468f617234992b11b8509
     ]) (by decide +kernel))
     (br 140
      (chk 6 3 2 2 4 8 0xff13e7da8ca5ace8f8ff47c5aa7d2a7b09527ca958975448ff36cc4588c92c50e3d8c94986f4f96ab3 (by decide +kernel))
      (br 131
       (chk 8 5 3 3 5 15 (p512 [
  0x69fea10d293152c94c9fc315324a52d3fd3e1cd264cccd21cff58992202549a3371a28f87324cff368f69525b1306ab9509512a454aa2a112aad143152e5f68d,
  0xb246292a7d8c93147a264c906764a1d133695a264b18e8c950aa4519662a4ad1e4b5284488f9425036695d622d4d53d8fb142849927316d262d4ff314d112a3,
  0x931623296b1585bec4a91d9b9f63d8fb089a565a8e95b0b3fd6242cc50958598b590e6933fd3e27ac54b44ac2c38bed32a1115132c55993d60c9145496c2cc55,
  0x24cc32d29ea6471216b10952eeb32b4
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 17 (p512 [
  0x4e868d639ec3169e162877d8258df9121c255523fd3c896488707e43b26861f625616790a24cad53eb30f95696617562618a9224912559242484be52d509ff13,
  0x55ab3433fe1e870d6a30a1214d59eab2fb44a7c468995a9594f4628ff418f8c5284934d49aa624d71693c3c85a7e16c6f2ae5b1f32d3e27c4f95a85d0c2b5352,
  0x234b53fd155c9f665a1cb3873aca6a8f8fd49dfe355155c861658cd32d269536892a03370629851a495430f0f25646f24cff87937494995093732e5b3d1fe27a,
  0x9724abec9292a629972d156285f6969413ee3eb51720f246d3d3365828cc51d30d27a1c3e2a1725066a8d2d4ff0cb469e49a96a234fd9b87946e1e65b345a91a,
  0xb7d99699449414cc3f48b2a4dab1a07150ab4c5a28a8713f51635552898fbfc5a87387a4e1a4737d871316b228c4299a91504de514951a4cd314cb4986f3fc46,
  0x69533f186558952a592fb32c549a27e8d516c937d8a94c596990c32e5310674abed424c5375596732d528d368c320654a6240d868d354c91425c9a2fb32c9888,
  0x867321d6214361a134724c6f8aa342092a082999ccc314480a26869b8c30ea950951f8ea6b368cd25522c911649c860a94596ab11169908d549459626681d645,
  0x24e15b157d9965d0f91fa389d54226afb51b0c6f0a330cb1254a97da1c50a2a931525186d28d86498930
       ]) (by decide +kernel))
      )
     )
    )
    (br 75
     (chk 9 6 4 3 6 20 (p512 [
  0x5cb4fd4a8fb48c8c880a2d2d224d683bfd5a0b127c91294d683bfd4240cfd282c59aca09033f64650a32ff41cfb2827e9f7155c83fa1c96a7d6657d513f6271f,
  0xff9b8653fe0e3ba94fea11377f93741c91cfd5f849372cd230fe9bcfd5f3fc1fd8e458459acb31deda265a2a19687d9fe4f130fb7fa0e2acee1fe38a347f4d45,
  0x87378870b127e4e4388783b549f89f21d074aca4feb324e2e53e9f8b931cc62e427cd67ecdc777da0e3fc358ff838da4cbece220f0927c7925299095648ea910,
  0x4b958a34438ba5a83624487188f26089f2c5a27f4abec4389621c7e1aa8724ca1c2c93c64354963f238c6354938d50d4c621dfa5d16a2ba4d3e0b543cfb93b34,
  0xab1156774f88724e8cbfc439862d496529fe3fc7530cab9a8c14b6330f18227bf421e169690f9aa321b4cb4f496b464e4ddfa9f131345fe1d4f94f9413461e2b,
  0xb4582c61f314a456e1f2d26afd6889e99b0f3fc5c9fab39f2689accb1dcde49449ec643b1cff0ee589465ab44fe1968728c5c88765a24530cb2e50e51a4e6b14,
  0xfc9ca190e344b548d3e15a6b7f86b50c873fc4996ad13fc1c83849efe9bab4b98790715b0f32e7e0796aab4b9448989970f7c88cbfc43c3c7f8712361e7eae4c,
  0x4c44f0b92632d4653e8711a4c4928fd4a4c96a11a6ad9d2d4646a8af234
     ]) (by decide +kernel))
     (br 79
      (chk 9 7 4 4 6 18 (p512 [
  0xfd073ed72a14ac7c428d510a5292b271726aa1cf2334118ea1f7274a922b95085299a4a9e412a9e91ca0a6a8ea864e7d90eb987843a944c899949728e95d6ab3,
  0x35a351d2966f3d07b294e67f8a59b972b15087cc2d352869acccff3f41e5565a8d51753d46982b907719c7b5583f519239ad077f9232b266a7b2d4fe5230c6b4,
  0x3790ec528a8aae5f6294c55a88714c439dc2ea463f5fe39b44af8ba6a8ee505299ea0e7dae51a2025c9747f8e6339ac8541c618e692a0e990d6929415c92913f,
  0x92a28d3d4c62a8d7d87b12335b14b95a92d2e5255344b5338599a468b3975867fa542b8711ac669fce67fac4238a658cf5430719a314b912d1fd12589746f3b8,
  0x22354a87186354ce43a65123f52729491ab6950a24a9fa3f5322854b5927ea898a6a93f46d3243d1b22d4b3d9abec35a7a5195740ebe54a8614b2d50c7f27a68,
  0x1564b9131919237c9c42e9dc1f33d629595c9b41e4ee5c92aa543848986c52945094a791f2528d12e51a1dd569518a2adf22d94a30ca546a8c1ab3d28d1a7c8f,
  0x82cb18a6d04b66e8d344b535962a106b628914dd153fd42a59e865cb44ca84fd0919eab25c996465fe1a646499b4368498d6671dd420daa146a952a0ba8aa349,
  0x96a0298a247faea2b894cfd753e4d2688d196cf45c9f2354c238a56468ca3438972559a25a842a94b95084c9f2c52e4468eea5518b1091288c151b140ee91289,
  0xc7232ff06aa54896684a9a4d19ec9c529aa689dc9f8779694f4dc98bfe7a24e611c52a1b53f20245b153122a
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 18 (p512 [
  0x50fb4889e1226f45837c3d26cb12d9f89f1341c212a150d4a1aa98cb4fd15a2fad530cc9358a68925a2c52d98a9262a95f610a35a9452becd0b260e7f9bb1c77,
  0x424ce42a9543130c5528b18a9923fc3390aa506d299667550838a85264542c5f66a9926b46c1cfe43c954fc870a92aca3255aa61992890a4a6243e3c5b378cea,
  0x40542b30a54492a53c58a5b3f298ad9f36d3fd3f0ff4fd8a4a91c52a4e61962245563e4ab1171915a8946d3cd628eb1122a5598589acb324c298fb2ae9e53d3f,
  0x1565494ac5344528a52ad5a68952890dabf86b1b4e2a1142568a1528ad44a54d08d253ca79526f43a862974f9383c962a52a493c943694f328f2957d89312b27,
  0x62b4a132cbc98a9ea6aa5bfd4a4f4a0992509be7e344a159cb45295352d0e4985c6c6fb284939f9572789813e5a45a623d92699992ff8388d2942986bcbc9471,
  0x31f63c8d63dd3c3289ecc5010baa3439423d8a78fb62a951621c1dab6c9499bd661160b74f3588e09e93658631ed670fa19855bd4b16725475293fd3f1225092,
  0x94ff22c938861784c6369ae5dfe0e2c5344b937d3d0e2c4234172555a4c57f2c54afb162464c546a4c52962262a52c5f6294b10d30f14fa5a1f1946a2d9656d5,
  0xa8b165b131315485696aa92565a326670729e2b88aa5b4f49dfe244509a33d378529bc5713c890e2569a25c89e475188abfc5594a2e4568dcd66f1423799d162,
  0xbecc935a2c2ea8d35932126b958b44938b1224a54696a1725a95a559b4359728ca24264d65ca95f61566b2d4b9344c18fa544688c91252a34c93584d5517db2c,
  0x19c5694acb17227e4c94b4b2c452912ac9626b7daa454a321394a4657232452a2afb0e3316591f1a51943c569722b4b91b51a32
      ]) (by decide +kernel))
     )
    )
   )
   (br 71
    (br 127
     (chk 9 4 2 2 5 16 (p512 [
  0xb3ec519629ecc44a5f6989973f26265a7e7b4564e1ac47d1d4490f3db4446e764de1e82a6423b379f8f668ad48796b4de4efb4388d284a08b18e9f699b460e9f,
  0xf50f2322c6629fc0ca99b9054a51d21e51e3e9fad70344d2e0f6589a2a983a2c9a9331a667207318fa5208e7ea246d147358e89acc6324ccd11056c4a968c7cc,
  0x4392a3491a21e07154c93f26d6244c9aa0699c9c818c54ca6668a1cf62c46a96246a65333ec1da66d183aa446515658b17da2646c3795703112a944cce1a71f3,
  0x93111acf338799991b43c7c5ab2c8a82fcc47b454878fa36994ac0c8e9aa4cd139f85127e40e66d544a2a2348716b156487da5a64a1c4a95a388fe2d4d137cfc,
  0xd1b1d07626f410e29bca443ce5318f89b47e3a49d058d8469333d22acd4145595a47d194ba7e98cdc8c8c321cd58fa6c47532cb3688ccc5294fc5881e1da4e6a,
  0x4c4406a633d7b41d31999fb1f4fd2927e2acb193a9f1b26e47d4283899b3c4f2ad6a27e1a47f2ae6e838ec4da3e9892e8393
     ]) (by decide +kernel))
     (br 75
      (chk 9 4 2 2 5 17 (p512 [
  0xb4f2849036aac4206b1259aa751a261a062c5aa7b2064d5a2ab3f83fab4cb14256c0c36b443aacd322b49b0ad58b1c9a9aa2e4c32ec0c4a996d115a6a9bd1b0f,
  0xe82bac481916758c8589d46916a9bb246499a3a95a6f4d8c71bc34b342c54295192b5354e247d4312a649aa56bf4a3993191425c96a6a9c4f6345560c34a9222,
  0x95287254767e03f8e3492eac47e94938986368fe751426f172618da8d20a4b66f1d639274a426c7f58932b331e0e49e3f1306930d621664b22cea206459d4697,
  0x934638ba7115a61861a84ad49c7f2e9a650d92953a8b32850330c3f92cd1325321624c9fcc349c31ebe81903a3974c93d858ae481a168a8b92ed1cc946c1c2d4,
  0x8d514650c2467c545c9426f4643a8dec9388259a2b112a5c8dead46b1c4d8771e4309a43ba6c2e4ba2b9a2711a215ce20ba5f4a9fd62142c713cd140c4d99261,
  0x295206659877d8d11a703a38f9334b52550334e3e1c66e8b166659f6186751a52919f35324b28cf3abf5199b9514ecc9116751ee7e17c611a4659d4569ecc33f,
  0x8d3f4508fb5685c95b1f32e06235a22366e7720a6aa528e8b528529138ad3b8b5414cb8189b689b4949222d55a6590b18625c7ccb8184b68a3
      ]) (by decide +kernel))
      (br 131
       (br 70
        (chk 7 3 2 2 5 13 (p512 [
  0x10c2ada39130d13ecb51ece6b1355263e5929510b43da26a8b14994264972a925a9b9423353b4761e7d9672cf0b0a71528294c1433d8f82a7b1d12a82c3d269f,
  0x98616385c8e2b1285a20d15cac4ad26c9e9316a6991f1a6879de8e136b128d27031322267140542285726d0f9398b538915678da1b4cf5084a5a2b1206969f2a,
  0xfb284c926c530ba3894251b447ca924dd9268b1c58a0a2
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 19 (p512 [
  0x93445aa7a1630b3149f1c5422855a698ad43892a6f294cdacba2e4d10854f8d15892d7cad427cb15a98aa11f25a9a2d320634d52598796a9a216aa99ba65271d,
  0xa464acc548548ed0f598d162a1c5a9f63549e2d4d53ca6c5a98f828f29f368f90f940e8240da650a6454b54b156a4c2661e688f93454213238c3c18a84d318af,
  0x7c2a4c532864a84b321d2a254893a86aae4c513e4b5f258ad42c61621d662d572fb12a0f695858e262a84d30b34a98a68a64ba34463a84552d440d135097c689,
  0x588629aa4a9348a86924566509b592a90cd4f44cace955087960c875a90f4f48762896bed67316163145a9624598a0d3890b22a5051f1ed1585a06314e2a1aca,
  0xcba24e7908b2e99a3346d2fa85a20953c96a12a795655a4b1b42b4f25a97566095a399a58a6eb515a669a24dcdaa122a9ba4b0f8189b4fd92991052d4fb4c8b5,
  0x8a0a4fcd3949734732542174a134cb5569ec16b0b599a231459b25460dcb5103355627716a6d4d8b556a1c15cc53c8ca508ad4a8c518aa4ca54518a34e52a2d1,
  0x7aa1064a44fe268e257192692b56230cc919493a26569a27f1c4d314d1c4f92e9a218e7c974da1b606a13aa544b56a43c3fb24b5598cd1a68599a62a525c9745,
  0xb91c493c0cba3142e4a66d1fd034b4eaa10851fc5995cb51a56231cb33a8b90a13250ab119a9686275aca8c699f217c9b42c611f2a158ab42d4c91f296a0640e,
  0x8b2d43c8fb22c19cf264cb46d3aacc5896b030b21e8b8c2c
        ]) (by decide +kernel))
       )
       (br 143
        (chk 8 4 2 2 5 15 (p512 [
  0xdabe6992d267059a9921a623a5a3a97459b24509664b33c9c3d91a4cdf664a1c27da634cfb339dd2a13266a7b274b45567e99a4e4d533a09054749948b466ecf,
  0xb8d12b45f12c27d6a495a23253220a5d4d44b464c9c396c93a7e5c899c3b36264ad368ad3b8b5689bc36aa29aa16fb10513637ae471c39f7334388ad8d3f34c3,
  0x368f65d4a9dc3e4d1509662d4ad0cd5095b0309ea84b99aa7c215920e56a16a553f4ceb310146a5a5ab464e1cca1206c3b373f19a2e4b32b4d39f8ce46483473,
  0xb9a8a5b279aa1c4666a5dc9aa1c09d0e899f9032d68599b3551daccd46f2c66337162669aa0de7949d155dd7224ebbcf4392c4e24d5030613ed0e9fa266e09c,
  0x34cbe99ab5962330f94c66a471a25deb2264ab2da8d
        ]) (by decide +kernel))
        (br 135
         (chk 9 5 3 3 5 14 (p512 [
  0x9b344dc96b34fb4f64e49d374d9dcde1a45a8a1469aacd10a509275aac414682224f91ed425988558c143e4b39398e399375a8a1234a624e369a6613ba55269f,
  0xab9b9965989ba24f932c7b2ccbb0526e8d943234d5989277c91931ccb49cf659a566a11ac713731e06559e4225415666e59c14968be315314fe6e14d0349d365,
  0x69a1c476621e58e81cdc7c9aa5a9c45c99a3350e399deb22e4d12644c97249d1b1b51a4dd5626542cd1a6629f64dd56509251672724ac74dd1b2ecf418a4ca24,
  0xdb154a9134dd7146436a546f64a342355219aa12559249d1946c9fc95622c430a561293127496866a8c516af9354509728d668968e293be450c55621e4639fa,
  0x4ad324eaa1131508649d48759896c2c710c32e9fab18a8c93d95a95162648b1324a1273059684ab2636324f6a920a44d5a3882a4f68ad1d6222515618a11867b,
  0xf61ec8b589e4828cd1c5923e4ad588b131
         ]) (by decide +kernel))
         (br 99
          (chk 9 4 2 2 5 15 (p512 [
  0xf1525c898a5543291924f8c9359271b1424aa0b19105509531d0c33e46f50c4cda51ccb325053d896c9c51913509bc9685cc2d433267ec315a3ee6662c262a8d,
  0xafb32c7ca4e648a3196f99998b29858a1324a4be63625a99c2c6b187433ec3c94664a263207f50cdccb1269ac663a2e4a92b43f59e7cc747cb1626192a932c9,
  0x24e7f1d8987dc2cfd1b48a87dccc71969157e85d324fd36a542fa06ad22a6799296873369fcc50589fd879b83fcfe271d3aa849b90333c9599a92414c9133a5a,
  0x7d90b9b8f93342f8e214c36a166ec9378628a24d59e175f70524e9b8e21c6b2b14f8b13e4c5192588a24498b37498930f954e4e9be2c32485464ad379b4c50b1,
  0x89f2e52a4cd1d2273f4dd621221ed3e6f54833526b12a4489be8f050cd4fd46548912a50a2932710b2ea2d5f4a8898f68b2a2a936b24938b68189fa4f0b3f471,
  0x12944c8989585858ab4ff411124f27a28cb18585389a4458a124fc6c58c645041cb3d0e618a94f9bc3453d58a6a2c495519526507d9bc67a8cb348
          ]) (by decide +kernel))
          (chk 8 4 2 2 5 14 (p512 [
  0x34388196640cb3828a128f42be8717c8a19970528d3e93939271268d9b93721651a0689a866b1d16a16b6716a6f2c606414cb1f65a903a891684a5ab3a3a6f19,
  0xcd4955119282b2cb1938ef2d59c4c2653d93a922544aa861625a9a96b270a6cfeb29aa542d6b27e9fc2d69f938751c8b52c4ca48c25a289cdc9987121705234d,
  0x9f1a7031a6fb1627d9a70b43c549f8b53264e454a1a6b3f3b93f143274a8a89330952c3fcfc8492a3786f829323e50b1fd6b272929a837b347ca6a64d2e4f290,
  0x4fc9ca594b2b377439a61629527c648de4fd2d2d6beb3105b3a6c64a5a82d2e4f0b1360ce81ccd3b2ce8e129245424dd0c254a6379325aace4e26c7e96ab334c,
  0x17740c4d88527b0515a4cad56653ccb
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 75
     (br 143
      (chk 9 4 2 2 5 16 (p512 [
  0x75c8951124cd393f57229542465f735173037f9333fcc32661dcde6190f7dcd5076aa7c48d0e6489f8fcc6354fe2be7d932d52e6de0ff413ed25136b922e1eb3,
  0xc9c5c0c2e4a325b44ff8384d91ab9136a19aaa3cdc194a125a46d13e43465a1c48d45aae1e9516a4aa46468a50fb52cd4d126b371fa3891a49cee345f70f2070,
  0xd64a4c122df24a5a2354ad0fd23572d140c3e3ec58982b99b86accc58933339aa9b2d41b60a2acb54697522d62d17f94721c8095ad50b15c8ca324b546852b4c,
  0xa6dfe2d523224a18395a48cfd2669b1b4cd10350962ff20a6511a58ad5a240df23ed5626e3891ab92ac414b55c9323a956194ab46b4446be61e8b1725686d2d4,
  0x49684b4692d5ab45570f10e5888740d5a28e619dcb512358b45721c45b5f281b174721c818f956a4ad50d348e06b9949ff0703ba94b52c572294b11bc8911291,
  0x92c51a3a96b370c21e4d51ac874d8632d44d9854696b03142279573568bfc1b5724f5051e46a972a39de6e2c4b511a9caa2b96885f7c83fbed2742c8d40c3bae,
  0x354ad08d16a469acfb5cb4456861ae4892b4ee4a4ad285f20df052d5a38b0da7e8b
      ]) (by decide +kernel))
      (br 89
       (chk 8 4 2 2 6 17 (p512 [
  0xaa325f1aa2b249dbd8b48c8eb987a7c7da12649154241bd51a491684996a1c2e7e10e9b50c929aa4b692688c9494cb24ad59f9fc3f972319aa2e4d549a7e0f29,
  0x4a379f642d014146d4767eafc9c5894121d0b93a3a918939372542d1d9fabf0728298a7e9a96f7d927379354fe4b0f6a9fc18e4e282b921c439fdaa2c42ea1c9,
  0xb07710a79498ea24a849f6d543c648e3ec852b4baa328393f49df64d53f92b54c632d5b26a81c95324dc3c3682fa4b0f6a9724d9bc4a90a1477d9748558865a,
  0x11d11d4db541e5621f692ac4c931b1c2f93d4389621d264b5091925f938d591817d8e752e43b972931aa870b1259262964b3b83ca4c754588b3ed0f
       ]) (by decide +kernel))
       (br 77
        (chk 7 5 2 2 3 11 (p512 [
  0x554b3f948d516a69925284b5529933f81c1c2c686ac84b1bc8eb0cb111a588793047722d4a2c647035c9f30f0fb918fd89823a363a28428a0a6ac648cc3e06ff,
  0x49c859969387789ca4468da8ea260de8d2c437c7572d126296a4a49d235683
        ]) (by decide +kernel))
        (br 137
         (chk 9 4 2 2 5 16 (p512 [
  0x5be458a02689dd1a9518e324d13e535388fd174cb19271282ad123589565ab448ebe61e2845097d0714238b45fe18e918f931e3b3f1fe5c9561a4ea61c3d1a8b,
  0xde44996212c756a361e7719e33e322c4c9389272adf2688a4a12c77e85d22442a84cb162d13e4fe1c496c64fd1fad17f8b932c48cab51e727f8ab3fcb17eb445,
  0x2d8e82b65a84b1c2b526ac8c78a8c77ed1c94a5a9c9fa285a3376785c98f3f8385091c7124a96a0ab11fb1d19a38b445594268be47f24ea0a3a8c88568cdc688,
  0x235963fcc73f542d1292659a20e2a12b525142d10ad93a3a87be67e2acf909cce1427f32d0f1c43894265be450b445c94a8d3c9b45899250e4aba9414d65a0df,
  0x8ad215427f24a3f63a1d4fd1fd425ca241132d144848deb93598683a34429fa46b2c588c74296a49d1d1564f0d6c7468873e46f1d493264ab1465598e8d44871,
  0x294870e2851193c8ea214e27ea841d4792eab47da120d6fb2e
         ]) (by decide +kernel))
         (br 59
          (chk 7 4 2 2 5 12 (p512 [
  0xfa06a50c26aa7cd1938be05d32d8e6a83f54ac72fddc25aa52c458a858e6893f271a2609124a882528be25aadf615f225251f8849a35f27c52ae7169bc9e0f0f,
  0xe23fa8431ec69f8c385be4d167bec93a5a31ca132e12688cf9725698ca194361a4f5f51c929a24a68e1f86b0fe4e7f1a24f9fc1c49e0e28668c1d7255a7c9281,
  0x938f266b542367e67a94a494132e5234437cce125dcc38a8b192c928
          ]) (by decide +kernel))
          (br 80
           (chk 8 3 2 2 4 16 (p512 [
  0x787119e7f6392d49ccaf9246d19488522c715c8b6c555134dfe17c829745120b8b2727c852a54cd85a4652e324dd271fe0a6d1516399e7fccc669f24fa666afb,
  0x64934b48aa4f093458e244cd0752b97c6b949fc96a2aff0be0eab10a5939fa5696db8ab68c98c3e4ba71162428e22946f359fd8e2e238c2c7f1054f963271226,
  0x2072734cd1206488ea1d592499c49b858926c7389730f085639720ea3c926c7858c724d232e4e29f2065
           ]) (by decide +kernel))
           (chk 9 3 2 2 4 16 (p512 [
  0x31561ad8e3ed2b2d0de00631c2c52c65f68ea0e4b5251f683b1c7dca4ab7ca067934cda32c9d90b34cbf0720eff1961a956588363edf28188198f4383c3d16ad,
  0x1eb124acf19eac9314fc52927079390742cbda7eaca832d9284c9f70791b5443e4eab22a31c12e6691bee7e938c71f65acfe0f297c90743c8aa0e4752587b1d0,
  0x2667954632fb24e2c493a9559879ff0715984a824691546443c3c93cdca1a4f3f266a0cd5f657452ab3095260e41cac85d58d753f92cb58e1f687a45010fb3fa,
  0x893b2cb90e2b146bec81a7631da22c5730787a5443835b560e5196211a37893a554b0f27e4c5352127fccd3f9392913f489e5412d2a0cd64a286938df3f8a935,
  0x1659a29f1f668a026aa867f83849da28ca2afb7f85d4552312d9a8d591c9c49d3b0f2532391646a9446ad458848a94b1238e24b5a22adf214a911c4ab3e4d19a,
  0x95aa243f85ca7cb585860c0e3222cb53e62a0cd9386b82a329f6388726f0b3f51945421562489312444f658e23f9a2c77d90b34cd111594a4a4f11a818f92347,
  0x7523438d531c87b345cc164e10e5cb54c77d8d51f6b920a933446ac8e0e1a3054f42e64f077f8c72e44f92368bed461a2b955871194fb2ac235075c9567fc0cf,
  0x4298e31d4652cd5f63450334c858e29f0e30f24687893b34a50e28d63bec8196a279a242c499c50548d3e0ba84a467187d0e0eb908d5c98e2770f668b9828359,
  0xad4e227d196388ec1452bf5191aa7113e52a361e0e2b51a30552c8cb1c414cd2353e369a25ac3e4e4250f085a4ecd3f435a35624f8790a26b1954ac721e2353e,
  0x37b5419652b531c5293f40cd623435
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 89
      (br 79
       (chk 8 4 2 1 5 15 (p512 [
  0xd9a3358fae44c91f091d064e84c1df61847cc9c309833510e998786d47632d524e20b274493617c9297266c9daa6f24a26d72ab9325a850d3c7926c8755cef1b,
  0xf6529a291c160e4e4d11f65aa0668c9ca48a4a4d5193a7f251363167e6096f84c8c50879849a27dcd61e2d47d98a7ed645a8b53eca19fa9443a0eb7a07231277,
  0xb52847f132255252ecfc4c893174f242c9550c1c3ee164d8658ba7921c5092a2e997232242da6a7b9382c46d2ebec5096a3053662c8c929
       ]) (by decide +kernel))
       (br 99
        (chk 9 4 2 2 6 17 (p512 [
  0x520268aa43c8a52ea8485498870c2a52146b2b489892a950aa13f83fa0a569433f1421ab138c93134c3d1608e98a871933d98a02a52a4476263c84166a85126f,
  0xc89518c214674ee4a246123ed0928a94474fd4295a489d444cb6afa4d427f063529921eccf3248a8f6679933f5189f95ad533c4959282915195f6a5438fd2032,
  0x610951274a92247b9c249fa368b6484581965a5d488b13253d1e662a508733d3548ab4589222268dcfc2c4af27328573ca0e957d93b29632458d25f64760b278,
  0x43d261dd460be33d0382a26852243b95aa321e9319e49a54ea23a23a951324c5699f1902752926fd45a84292cd474ca495095292a29f27282a5c1c534fd52952,
  0x9529267b0ba5692585a2c3d92693a561e33c2be8eac53152845ab4589ed221a4d54ac3c93c163279113429122363ca1489928918488cc4cb90532e97d6223267,
  0xaa7689a4f2924f1d6786108b9fc2c630d19384aa2c5b3467eafc145292a21c309a2a322c959f99efb2f8a50fb1846352a1c658612c64a93126851512454a8910,
  0x851750e50ca92c4613d861245270f0af97e4e8392d5450987d3c2c495939533f1f6438c22560289928fb51d0f10f4aa266d21f1908558bf516c90829a3274c44,
  0x3152839154850722a92d2a8710e828914c52a8b028a44ee4fc8d8cea50822e8ca9119a954384aa1ca34483a92a9328c7712d1aa447c92a878493b51c4990f270,
  0x29522770ba245
        ]) (by decide +kernel))
        (chk 9 5 3 3 4 15 (p512 [
  0xae1c2e495818d59a8b5a4c8c2d6268e8b5a48999a88568d2e4e26c9d9364b51f40eee8721691d5c81a474721682a126890ba7a3e32d4f524b642d05a2c9e7f29,
  0xb481bf63e42c4d96cfb48cae4144c9a241334a89a3450ce17d0a2b90915c993d9493f96c5ca92519bc84a3b3d15a5a8ba36a5a68905465725048cad4b9a48b54,
  0x938e843c3c84d1c9fc8d572bb190ee14afb284db1f1364a909529ab2714b44d428cc766ab913bb99aa859367da461368ac4d0350d2325a56c668e42c9181fb1c,
  0xc3e3e3346d48c92b5536414454f25ab34688a55a89b50cf46a9b4c59267b06d5254a4d9be4e295fa354fd8c925544b110a9b24e45936a12440c67ea949b229a2,
  0xa0a49d3f1164c9f7411175196858aa2fb8f90f2663a790c244c9b10ea3a64aba95f6829bc116b1829f650d279f8529dd279ac8c9a887294b17da0b192926683b,
  0x28f0f06158c9492cc43b9367ec7c84
        ]) (by decide +kernel))
       )
      )
      (br 143
       (br 74
        (chk 8 3 2 2 5 13 (p512 [
  0x38d5879cd6f2029acde4646c1ec279aa4677558c313261a848724619cc3c9e66d124e246994ce6afb11a7e8fd0bf270c14ca666721e6a1d4b981a6c66c1dfe9f,
  0xf25225b2946da22345a91b035c9aa2e4d50728d0eed30ee7da849990e235726ac3e6a1e4d328469c0c6a8b9354ee43c3c50a07075287d9a283ae4f926a3e5338,
  0xfd4d51660b442d5723398234c792d4918c317d727fa85161fea15188d11a859fa41c753f5164dac421d1a991fea107b8291aa36883cab44d9aa4d5f72943df2c,
  0x23430932224b532537030
        ]) (by decide +kernel))
        (chk 9 5 3 3 4 16 (p512 [
  0x241435aac8d9a85a9929b8193316b033451256503568b92249b206558d6ff41c2e4a1358d11ac874d85c9ff01838b98792343e4b0518a5c9fea311d4dac53ea9,
  0x4151ad12d44696a2d5726ac0d0e1425ac0d629b7f8a09f6b925a81ca422572a29ab5912794a065ca94629a24a494a8ad139a072311d2c4cd93bfe0e9f0d64d96,
  0x829274cc93a631b4666afb08d17cb981a5a206c12964e49d37089b9a464b66e4f103469aa689acce1aa40e4652cdcb906b8196d654c59a99e7a294d51329ea34,
  0xc9aa1d563edaa344a699f355c85c8e698cf5053e54b27879052ac93a32339564388b40c819747146ae4334dab894140449ccda0cdc39a9e9999e6a68a8430523,
  0x27dae40ba6aa34ab465721a2b9315f648cc14da1c2ad0e6687f689422841c51ad10be6f5c9152956d3e44891a20e2c5c90b574dce61c4389cd36772622148d1a,
  0xab445a9f6f9458d526e2348939b4546cf11a4645d48c99a4e3ab447d93d414fb46a33355c8b919a9ea0a6986b3990593cd493be5361f68d22d42141414cd9a9a,
  0xcb445a92940c358be992955a689334a4a12c450842932870dc730de7746b4536544b10c2bfdc49ea8f350e21b4cd1868d5c9fea12164c8a14d9fa214992851a5,
  0x20a5aa6cad15a26b232d49198d368b2460d681a35564
        ]) (by decide +kernel))
       )
       (br 79
        (br 59
         (chk 8 3 2 1 5 15 (p512 [
  0x77d9bc2d972659aa10a9b32c50b466e49c688de8da6c52942fb043225a250a561e12a50a1ef940c3567a828e6a515206b056889584a4c3460a81a7a84c8e0e8d,
  0xb90b28248a6c2b92aa110a66942d126f03839270a56598268849954ba38ae49a972389f26a9cc34cd14f452a45f71b879e449cd59aaac2d8e24142fb55961ad2,
  0x546a9367310f9ab3c2ea46174911fc3948d9e26d4f8d8671c45892a9c953075c8851627cbec91943123a7a55257ca6e549730739a84918d57d99642d2310ad19,
  0xfb196d52
         ]) (by decide +kernel))
         (br 131
          (chk 9 4 3 2 5 15 (p512 [
  0x898eff448b5262659f6426ce32c38a6df281c8c4994a1f682d9d3193c2c7dc549194a49a2b0f4a84a59b372e424d019b973051c414e1687a4640e2a7fa55428d,
  0xfa84438f99187cb1d4a23b3f7f8c735606514a28e46aa943ca4c91a1e6359b033fd3619c316465a92621d727fcf4e23ec7da950520a51a4c98a8250573230cd6,
  0x7cac51d2023892b5924a495f2a524c7c885a4af97dca492a2a8eae48e9a254cdce60a7cb5f254a064d92725af92a49b39ca42fa72b9918939524f4b18eaa33f7,
  0x12a9ec550f10b2718692c754a14b274989319c8b1c492a822c63b032a5722553d3342d95cb90c72fa065cd64368b94a8ea6398a9311d4153d4b4f940d8ea5948,
  0x44aa4c5d388ff0f18a859721725d1731d0f24a9b5260e69b528b93144a58a81a6e6b252a0a065ca6e4626c957f858b45031733d38ad422c9558a3a475254b6b2,
  0x344968da951fc5c9f28909e529269b10a545273449b9692726e7a26cc72e4dafb0cd4492a48c933194a4dd362e
          ]) (by decide +kernel))
          (br 125
           (chk 9 6 4 3 4 15 (p512 [
  0x59726d0ba9698e8a8b92d4993697c638ab2d4be8aa543c89528d1a48cd14660a3445f4ca25fe4c4488f22fb1c4d8c548a0a21562ff18a4d90b0f18a4dbe54a87,
  0x583cb1c828f28da4a559a7374646889b2e6b24967b0f20a9e853d49b3be53187c9e6a1059acfe463449126b1b464389724dc54414b51526acd5366598e27a8d3,
  0x197f8b93fc7ca2a5731cbe9fe24cb389e6a53686b9cf61e3e450a945354a49c3cff1ff050956899643cff50cf5632702661f2d6898a3457211ac525467a1ed1b,
  0x2e60a11a52c24a0c55359e85ca9442a84f24546d26b3d4650504e829cc529fd2a5549ace45b67a4f551b989ea0b294c67f1b27b15252292a2cf5318da2a952bb,
  0xe1e212c310934e6a5894a63b3e520792247f2d8a55cb1c8790f638b933c9ea0aa12d8cf49cd4cb929357f83444f67a73053f51b91cdc234712258a5c84291aa1,
  0x891248a2b3d9fc6c618d51123cd3c529aa429cd3f879fe53c39c3cff999190d70f0e3154684726a7e97cc38da54535352f98615cd515268ac53d07ecf66a58c6,
  0xb4be2c5fe678d52161e2b2929630f1fe51963159eccc688d14d5424b4f24f48528d1a0a3629734918a50973534d6e6d58b925a6a9633d878ff11a62a8cb11426,
  0x9697d1529e4b67e4552d25a92cfe7b0f0929132d1
           ]) (by decide +kernel))
           (chk 8 4 2 2 4 14 (p512 [
  0x6a5a339e46f22a878d140e0a3452a8d062c0d353691a183054c61e29aae963038c9354665a0bec51c50f2d49392743da2a4a5b050c548da33d1a2b18ecddfe9b,
  0x2af99390946449f13051054251a50b46460ae52cd4468f28c919608cf304ae17c5a9c4bcb064e234c143ae437926344715c8e71b87845ace68a1c8e933270993,
  0x4658e6f0d543a65121ac969163cc3c5cc54e20ff91c143fc3c9390e2950b4666218f0f464d62c984688d2714aa340fd5c8e7379a8952aa3593d509a68ecd5432,
  0x6571fe4e31c713fc5796cde1e4b6327927a3fe6e0c73fd166b2260a48da66f2067f98e878751e5a2294de24e9e9162bc3c87464a0c158a5050106b82a1e54b44,
  0x2950511268859828d14abfc424d114ac70cf4a913371a24cbfe0a42c4aa7b2d26aa48c7308ff2c5a2255332706312
           ]) (by decide +kernel))
          )
         )
        )
        (br 63
         (chk 9 4 2 2 4 16 (p512 [
  0x3a0a64a4e0e344688d1469fa9548c4d8ea1ac9546ab44a8c94dd232b844d8ecd46848b1ceaa126e1c58e1cd0356a4c44d0733831425255690f48e064da959e77,
  0x2d779392505d588ad3154b2753c54b0c5891d5094a15c6d2855b1305117d62cb0ce388dac99f85f17496a124584524e31c2da77d8c582a942a8ce3364a84b243,
  0xc249ba830333835a94ff3ed5b0716216c7c9bc45945f6839263f4ad244ea7163a8489852d8d4d4c503a3858a0b1b112cb476be144d50b152c974f2ac3ee8f133,
  0xede67962294b12268d358fd454c5224acb0a54c6d0a10acf13d41495369faa533442aac296269ba34cefb24e7fa2a26e8b3ed2505317df692abb1522692a52a0,
  0x406158a3453245f6a563a5436835a35228393655d0720e89936657c8651ae062ac7c962ad1628510a56a12489d41bd0922d4a28837b448b42445ab51a6b15b4d,
  0xa9a856b2cb5819136891549c46946d51478aa4f29047244ad65c0c28ea2cb5251f73158931518b516afb4c652d16785f2a4c91e4ad0fb68861b45522247b56a3,
  0x628c2fb2270935a344682998aa51b5f63ed968b56856a94a9153053260e1fe9b8912faac52843956912355a6889121c6734552fb0ad5299307152cb44b1c4696,
  0xf4a4b5568b52c5a24d8f91f694a06ad294d13683e536b129516cf030a9485244a91aa52916fb1567132d8a3ec29452aacb119e359fe4954a797da4433df608a,
  0x16a9b2b425a512626d4d83b358b544882bec9b2b66a81aa43ed564d89b58b444c93626da2294ad54a2c24f
         ]) (by decide +kernel))
         (br 59
          (chk 9 5 2 2 5 19 (p512 [
  0x948d948711727b29461a353783a8516404338e283a844688d1cd5af90be4694a56c0c46b452610a5692a669632927ed543c38926474f21c4de1e56250b4536cf,
  0xa154a245e54a548e268942294a949a36266f0c25c8a2b1d031e463972819bc95569092663c8dafb246a3a0f035288d68855124235967da9415c6f2948d638b12,
  0xa2df6498934690f82a94a9658a54543eca1354c99fa6ea30be4054a87a1c8aa32465154fd0b52a2c509012854a9315a2a54a509929104752859498fd42d422ac,
  0xd2a11aa534a2cbb8b1294a98990e9387cfc52851a84a5428a5284d1488a5468a512252a1d120e28714a43a14438e2912355a2948ca84d121e9fab51622c53c21,
  0xa38c1d170f14a6890a4592a1a2a322c953c8b10952e8ae0f9869ba2d42254a12c4d520e89a960a2c48b648a514a2eab4953447d8c268c4c3c935294a110496c2,
  0x5235963d925142a0c251311a6293c1b8be0e174d53247cc4c3cb2cad0629965d10c7b528858bea51ed0a2e4a12152a410c91f8ad17315224a5899967514a4692,
  0x6266a84c52550a324a54488ab14ad2249115a42a5416c7556a946295aa94386932446be4a51222454a92972309a22e4d13251287109529f29324b15898368c2a,
  0x872acd114652d2450a549a94b1332c529170711b4a61283a4a8ea32142a589cdc2255644e6e83b246a95a2e94a1ac20a94d117d2a1
          ]) (by decide +kernel))
          (br 55
           (chk 9 4 3 2 5 16 (p512 [
  0x4a8d568ad51b1c5a94667932d11121c4852b44c9726895a44bfcd6a9898ad344988899695a184da41498bed339a9234c491964549ac568b2cb8189968bfd3687,
  0x1a294cf3e47cb352248d0a5151943d166b56829f3f3fdf682b1ccf216216a7cfd8e7fa06ad15a368b57c9a299658cb0fb1221ad167db1430a354a18a2f996911,
  0x88e914062621f193c90182a959620aa53d8469e4a941526c70a55c8a54488d2ac5ca94d62a4ab344879c44698e68ae44b552649264c9a21a556897f99e354cf1,
  0x4a5ac9aa295521feab15aa532522a31f2648f955a3217142a847eab44558a7e9ac2fbed4a17c4658aa5325228b1162a2a52b4a11c42854a56a2cd68d89817946,
  0x4a515a6a95252a1417d426895a324a9234e25ca45462845095679173050b95291c8c8a12e54a6b15652ab5161f2358a9d6d153e512a110a6687142d5a68a443e,
  0x14724e89a8a6aa4c7b28ca3a2c3ed264c93751865a0ab91fea14db4452c0c2b4f9345220e23f54a7ca84d19ea0a3e
           ]) (by decide +kernel))
           (br 77
            (chk 7 5 2 2 4 12 (p512 [
  0xec8d62d124e51d624592528daa49cd30ad7d91a699268724e579487f98c2792a3fc351c56251cdc7f8e2308da429468724c4287fa34a3439e42528d2ba85a2cf,
  0x6d414fb20b2d18ab52c483a261eb2430a033512a34d165a85ac650f2524c96a43eaa466636121f479bc0c8e89f9527
            ]) (by decide +kernel))
            (br 67
             (chk 9 4 2 2 4 16 (p512 [
  0x48c7172568ad17a34c935bfd531311a6589928da25c8b514a2655b03344da3443ec7dca4d5bdcb503304d34a835b44cb458569acb911d549622a4b199b45ff07,
  0xf64696aad14a3e56a2d4c727ef9469929567859c5f8dcd4bdca44662a67a7f2d04aa354a55852a34ab56a2c46a1e475624ca52d17f93f10aa5564c91519691a4,
  0x52fb26a649512c54a294ad2aca1a4e2187e9e11a1f9b852becd14dcc905d5292a22d5b0f2f99605b52a34c903ca958a4a95a5f32e7e2c4b91f6c73e452946891,
  0x96aad15a2fa959e31495116ad23693aac5c956529624a97c34a323ca0acb16287932d17f935564c906891a6d2952a1b4d12e4ad3888d2b5121a28d4b4ad35bfd,
  0x2465a9f263ab481891c0d6a64869a4f1d14b15345fe991152f889315562449522d3f568893142e99268d3d462b4b918a5c97d4a094a46d13e52ab118e3c9324a,
  0x4147f91a638b24493f33d2b033e44690b1275e53191c0c85be47e96a68bfcc74a91d31d26b1
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 20 (p512 [
  0xf0f3d8733f4254557da1471648c553cff1237721f153e42c4d51c45894a6a8e23f878717fbed565f01c9fa3fd1a31a85f61a2fb55862a948941cfb9b99d16c7,
  0x623552a508b112a8d285fead2ac2550b1e471465422c4f912a62c1cb892a288971318a144cb8c9f64a9e43c9aa659944fd8a858ff8c92b055285d2c465348952,
  0x4487fa14424be6895a911fe239a28d1fe3447f88e752fa2626731ed562950f1fe2ba8487b25264c4612c4574fc8d3fd9621e7da0e6799295162469192350aa11,
  0xdf661a9e67856b3e263254f3ed133997c09d122799e6e227270628ce2792a569adf6ff14a43c6715d1a2840e25f5087156c3c8ca1eff488ff4287f9930f0a25f,
  0x3324be4689f4f192999157f9cc4689e2f88da66ff18d4f4499df63ed971426197c7f8c52fc1c284d1679f72707149d9e4d4c52f823a3417df664a24cf3f89855,
  0x58fb6897e0e234953450734cfb264254f9698d17da84ce8b2b610aa12560a49d923fc68a4b0529446b24d62c4a53242448d8a8628c89e28672294c930d12ff0c,
  0x396712750ca5a29bc4c898939a6a29ab6715a5094703142d18387d98e6e2862784f16ca7070a168beccb33a4c9180e2d596206469f2a1246a8ac48185ca95a68,
  0xf93450b099689f2344f9469ac9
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
private theorem m2_sub_0 : ClosedState 218 (0x4000012001008004000000000000000000000, 0x2000000000000000040000105ffe002282000000000000000000000) :=
  (br 160
   (chk 7 3 2 2 5 14 (p512 [
  0x1dae4e116a13e8a18a96b9f8d746c6ba6b3f51ca3c546bc9df62a435d131ced7271470383b247d80835f2f499b1a4f2122f3f42daf3727e1073f2be2a81a3723,
  0x1174fd3b27a51ad61ad1321cd52ccff27152438414c887c29072766baa535ad8a194e9956457a7cff2113f8991328521132913fc6c40dfa14297db6429885
   ]) (by decide +kernel))
   (br 145
    (chk 7 3 2 1 4 13 (p512 [
  0x72128995e83c38d7425132453a1ec9168cfc8993f9aa861ed614dc7328cb0cd5ae4ce0ec921289915a189d549fa1fd5b32c22d4a911ae65c55424550744d932f,
  0xd627b87b4548ba0eb32068aa9ede459fc9e96243a2e5290745d154b9429f2669d88727c9950abc3ba7a3552245e2a4fd3c4895e284fb28c51c4c84a6651a8ed,
  0x25ca107a819aaa335c51bdc25e965
    ]) (by decide +kernel))
    (chk 9 7 4 4 5 19 (p512 [
  0x7528cf26e379ae425334791757c2c4bab66b91199cd4519118aaa49f94a1e4f72726e839439f86a9e4832cca5938a1444652c62a7f1474c55989a1293c6df691,
  0x853f53fafa6626a5494f5f4cd4659b5c52c1c83a0d9228484a22d720e14a4c995427dacc1f67681a66839391b2128ba3645d1bb69963b371aa22ccb35d0729f2,
  0x21699354de3fb2c52c1cca2c4a150c4f99e5e96f33d2f632b2a584cdbd1720e8654c8432ca38586f2858a54ccc6ba2299a0e50e133f2131b7d84f0e69990aa50,
  0xd318b8711fd359f8af4fe66a7b5d1622a599348b2da56e2e2c62aa7d2c2c62a7ea27552964ed49858af44d530797b24a594a9fa3614a8b1cca314a4594639b44,
  0x92be4ed733c9996f1627f40e4e54c1c938a983d3c0af7d8de7f33e4e41e668dcfcf645c455099f9138bd6c8b9fc578f32727a8195289c1d061fd3f24223e2650,
  0x4bec8595307479312950a1f6a54489fa2e93bed0e33e0621ccc9e5092bc4c62e9aa4efb21698a929ec1d6613b0967ca522a4b90a2c53a13afb2cc50c9aa5e2d4,
  0xf5158b8654548aa127b2268b22a90a0e7e33d3f27e45d1715a386509d3c8cad721caf1424f8e657a0c5890eb32964e31484a2ea3ca493a9e367f1ae29c93a165,
  0x371724252e2e06d45e2aa162897214c59aa941962623d162168f57ccf84847a7ed733e664fd35295098dd1c4c89e2c4794e84793a5d4d4a551c9c2b698a27434,
  0x2fe35d5b2a55e84ccc8d898a13872bcc58890944cde60484c4d1b9acfc9fa164468650d3f8aa
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_1 : ClosedState 218 (0x4000012001008000000000000000000000000, 0x2000000000000000000000105ffe102284000100000000000000000) :=
  (br 98
   (chk 9 5 2 2 5 18 (p512 [
  0xd1565ea8aaf1f42c94255906260bd9fa464fb5d13284548b5aa4a12049f5790b89c9e0e3f489a0f6d1423e933150a169ac63ecab898a124c9f1f4bd57c9e7b41,
  0xac448ba7e91a2a4164e9790b17b49444ee14ed32972729b1548d054469e525112168aa22772968aa2282d3c5491748caba78eecb10e828adcfceefb57991164f,
  0x3f51312c7728c9d53a8647310bd2bda648d4b44e9e536e617a57b4c9f5cc91a9689d3c9997a838f74746d2269d558f6d228cab13f6b95651a26bd3ec34d534da,
  0x9ef4b15253acb5f15e5294bd0ab2a38395f21c52a3a7712f4754a10b54e5e8ba95a7072128bb5e6e29c7ba5e791968720ea322e1e59689aac1de9e83887548f7,
  0x9604818ea9d4a15287294a3085438d6cb0ab0d78ba67619e981a6bec4e48152a12426c3238aa84848993ba2e25f0945e9e40d090ef5f52d9614ef7099abc993c,
  0xbcef6d4384f4fb43b4c8122c22dae899f636893216d769aac359ee5787bc8cfb1fb79178499b579228d70fb84a2e9c865c2517b0cf419c9384c1c7749e6e1167,
  0xc641c51389631c4fd3ed3253d3d55c24559164094eaf3994f4f49e9facb1dc208f27d8ee479aaaf2667daa47e93a35ca915654873054de9e3ec4eaae7a216d72,
  0x871b499274f28113d659f626489a049f89d97d8442896b6d3d565850b41c48d0349d4f0520a2acbd3e20c8f13efb13ed329d5e5b4378beab20685a0e9f20e28a,
  0x552127db54bd093a0e599f5f60f629a9c7928c82aadae43a64ae9fa146fbb4aa4558579f4b32ad4a4187e93d0316655907274e8
   ]) (by decide +kernel))
   (br 62
    (chk 9 4 2 2 5 20 (p512 [
  0x2a2afb1053254fa594f9b82756240c14a14b60e22b452bc2e8de5390e7f7dc9d664544b8964c9472111e4b66241642cb061648deb30cb2cdf632d2d4ba0552a5,
  0x2c9da7e4f50b8abec508a68986b94ed31fdf72757851485838c99e8f24cb5d7a1bcaf42c7ba17050af1bd422bc6f8588b20a5d1ee4ea14fed71134ee0b071078,
  0xfb13d29da67dc8c6b85b36843d3f432d8a8a109f50a0a531e4777e885b4ca722c8e9fa7b13d23da7152424790e285531ddfa4161614290cf477968a71850b3cb,
  0x2a4511c4a17ea745752d44eda3d8b0a9f234844fb2c42a9d0769842946d79384f9077ba66d326e82c9ca9a7a4fb2e3a07f27d2651aaaafb5c699422053e5acfe,
  0xe7d8d73ed3267acc0fc711dcb33d922508d7a0abc245625055f13938a327cb089f90a72af505a6324cf27c4cb4d4e44c89bed521f613d133ed3793a86b36a8b3,
  0x6185a9e14cf70520efb38a644f896858b64b8d644c5313e58a270753d06a96baf44c94154850a26b165bf45983dac49f6b8774255e898858713d93e48b5c1fda,
  0x4b51f05589929322c1c64e3f916a705d1fd23418f202a28b4c794887f42a7c1ec854fa5c1ce16918961e48f2bca7498fb29c7f4182426f5793e91b4c633d80a7,
  0x7b0914f4de17542d311589a623ee4ea183c94f0757428eda9bc2d434cacc2bd5233caf4268a1891bda6389ed0b2160d4838e27f4bc770822bcf62987f42885
    ]) (by decide +kernel))
    (chk 9 5 3 3 6 17 (p512 [
  0x583565ab334cacc764f075281c50b55962d70711fd0b55a0e911af1d0ab19ea7939522ae82af2122ae4e49dae83c4c57922d521224e9cd853d27a8555bf53aa1,
  0xfb07f7d96327968a1a6b4f4f52727acb8eacc49e0a2bd050034ed4782b5dfa415230fefb14e82b2c48d17325fa2ae4f611f7219e93d8ec4c35caf8e8599632d8,
  0x7ea2a3f6623f63a2c30b23b171fb156b92d7d9313f8851e49ea5afb93aac82a6e4be2e8a95f2bd9649d3748d05246cb0fefb24e9ad846ac867a4e5151fa85b5c,
  0xa1242c9e954db151969e8ff1d2169d9f7271030be53a7a7afd1fa10e533f48aa0a45c58c54a6d7a79891aefd3ed2721248e2a49e2f6124e6ac867a454fb3babc,
  0xc415f66ba9d5e2f51148a741bcfb10541c772088b1dce68324e82a9d7a53dfa4388348a149e89927cab4f5ae2ac5393125a5d65abc1fd9649d5e48c4daa1b485,
  0x4d1141a4432a0a20a9f2a5069194e5146d4b5f6996baf4328a7699057d837994599dd563f4bd1665341c772f881c15312a4b12a8790fd98a122a95982a0c7dac,
  0x2429e8bab324493841a7c93156898fe378d65389334c6f478414faa48b2224
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_2 : ClosedState 218 (0x100000012001008000000000000000000000000, 0x2000000000000000444000105ffe002280000000000000000000000) :=
  (br 142
   (chk 9 5 2 2 5 15 (p512 [
  0xe922851a63451a40dae8990f32cd7a19faa51036b883d750332cd1206d75295d2a55ec5539379994b07ab13345254a66c0c14f5114ed3286069bb5d1b3f69f23,
  0xbd2cd8b070c550ca5bea6ead20e56a86ba2b6c52950718a24e0f2f57c9f35da21267bc3c3babc3f98a15a599a6f70fa50a4eba68c1d1635cd115f4bdae599967,
  0xc5226fd244818992be0e7eb4c56d1b1b66e698a74790325d5a44dfa0930755589b14d341d3265085345a615a3aa658a7eca54aa115a578cb4ec93839ae314598,
  0x83862a5268a9432e2ed7698c5344659ef3f4bc57cde4cda244d172355aa7b5d5737113629133f4c50c53f62645daf3737854865235376bb152623444d074c95a,
  0x6c518a689328d458cb0c29eb14a90d1379128d53c4c81a2ea590345da221ed12a4af2f4548a72a54a57b160ed3065ab6ba68897344c5538a50f752cf266b1543,
  0x578cdc2a863e9221f4568fa579ec8b528c549a346698a52aa4459266589d54a5c628236865992e6b528d15ac629669313d6299668a95323445292
   ]) (by decide +kernel))
   (br 158
    (chk 9 4 3 2 5 14 (p512 [
  0xf0655397a4c853aaab18cd6b91923559095744beba8bad723389238885594f0f4fda28d8984c94643c5c8ba4e32e470712f43e4643c8554d391fb2365c4d42c5,
  0x7b4ee5293c3c24cf3231ee279460c24ca94af698794a5112bd274261ea78392311238abd3f09d2b6ad29d325e9a22f4a88ce35d6d06294cb246992969329d570,
  0x2610f1fe2652a73430f6155517dc9cfd59b5415148c9d752bd5a1927f3ec8d66af484a5e939274445662eb5a22aba0aaaa587b13f034cc9ca8b119196b52ccb1,
  0xa275b91d14888850ab2961e9fb2caab5e26fd1a621f2145c29ccb3fa5f2349d5a29c46a4f0f4cc99c8c49c8d87a46ab7d88332cfb27e7daac41d5b2713f50bf6,
  0xccb3889d4fd214e64f652264864644e4e2db27235123ed232ac8968a943ed54af846c8eea7d88994f3fc8eaaaca9b5122e544af344ab4cdf64bca194acb19481,
  0x40c8d2063e
    ]) (by decide +kernel))
    (chk 9 5 2 2 4 16 (p512 [
  0xa49d112824bc49d0512a58ab2be47137e87bc1d1134493a224446b20c88a2f376692f2bd8525eb9b0b3752e26ab2a2578a728cbd839a626693a2eab6bc8d8b45,
  0x7c49a0c899fd5627c3aabc7daa4162832251ad11f614a851c51268acc4688d296a2a1b2e4634c275f652992b32f4899132a5961413794aaabecab598b364a25a,
  0x4c9a6a514a9faaa4fc42e5e4fd5f4152d571315f1121609f5594b0b9bc9daefd24e9093757e2e1bcc915241c9d330a990b2c67a7238952b319e659f5f66893f1,
  0x628a3a94a88a59f95eab0aba09a210b0f53a3596216a3ab4a93452e5552f075264d56294123d96871aa7d15651d2365abc87a8ea5a465cc93ab58aa5508ad4dc,
  0x99612720d1b56996cd24f09438a72cca12128ba3c9f51becc508b24cb596791a8e49a0d2724e97856a5e992a59a21e6b52911144712128913a44b450e1c55eab,
  0xb312e46ab48914b4ed5ac934ca11121c4b591f2720d1b56
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_3 : ClosedState 218 (0x12001008000100000000000000000000, 0x2000000000000000104400105ffe002280000000000000000000000) :=
  (br 82
   (chk 9 5 3 2 5 16 (p512 [
  0xa49c976894342c3cc9c93b0a49e7a42e930583cb415d97c145592331b149b86acb9e96132e6a4156b10f4f65e91ae2c527acb0459573d919ae6493da5c5e72fd,
  0xc12bc5b1798ab2cf74585b0b6379ac8f3dd268d2ba1ae639e9ab210cb56a5e27353224e5625cd35829aa2ac60ced2309993aeaa19239c982a9c5509157054867,
  0x8da4e6b569490d749e7b6136849d0f4267a872c29c90b05468a9cf6425556112349c659f76118ad131cf49396f48e2a22d8268ab4414a73ecd6859ee304d1658,
  0xc9c558fe0b6ad2c477458ab84939174772254e478ab1dc8949a3449d294be16085cfdf68b24cfe24d792bd1a7d89c54938d6084ba2ada227b613449e9e465a6e,
  0x84396294a4250d5659db64e292b6d3c892b45b54387a4693cf485ace764bd292720db3d2b6468d8ad94b142acd742e7e9784d1b4930558a7f15a9e8d75985d49,
  0x9c9e7a0fb42513aeca44f567273e891c24858c13164648daf0746c16cce4991e84a168dc4c30626215572746a43051622c505949439193d90887558a9cf52984,
  0x4e1b43db9ce54b0ab16df689c9c84a2f0394b1424e46938c4dbcab24c898e681b145b527279488f065ae8aa8b24c919f69993940e526d2761b50944d562bd095,
  0x19693c4c908c6d250793869c3d0344e772924e4dd27899f60ad2a91f0f1
   ]) (by decide +kernel))
   (br 147
    (chk 8 5 3 3 4 16 (p512 [
  0xa128291a4e5fa8a88148c932de859266fb392f6b843a12fd53c8d096a4ab4e62255e1067aab0a4bf53d2a9294d4558ec8aa6b494f61299898d7414af3560ec5,
  0xac4c9e95a132b357a262446b8d79d9597dcf60b0714620caf21c8d829371c4a7204af5b48d9e905424af9a8af1fc14cd141c146b4f9aa4248d2b4874c88d24c2,
  0x9fa826b84c95e2a96223ca346becab9ea9315568265569e9095853d7ea345be7a67932a48512a5faad10955a0a9d9a9150faac8e6489573d0a5db62a9ca6b496,
  0x1824247d419568d82845e724122a5595a9bd7d336acf4265463049955b445596d52e2e9ca174907946cfa28215f4b2ae7b05469390ca3e8b11f5af054e8a5a42,
  0x832bcd52e23f956488af2459941923
    ]) (by decide +kernel))
    (chk 9 4 2 2 6 18 (p512 [
  0x890f27a8ac258b299a9491462b532ac86098d16848412b48957b14913447d0ab29d8aa98d8b6bed412d73d0874caaa4fe7a411329f9f48aaaa9ea0ed52764313,
  0x425973f3dd56425327f0d132c425ae53bf51a424b0c555a3f4d14e92343d396a90f0712b6129ca2aab11a56a658b2f0d74693a58428ea4c3eda48c5509568ab6,
  0x152aa1dc2aeda85abe2aa994868c2559244cb0fb32cf755982648d1488ab6bcfc6288a95d56ad843aad5b37d3c7d8c56a8473dd5b558ad3f4d54cabc7e9ee0fb,
  0x67208da0ab4fd8a89c9f66bc567b431418a88aa7aabacb14b0aaa9ca0a7eaa6464bc46b149d52d390870ad235330962cf448d6d56843d5a2adb549628b0c1617,
  0x13ece5fa13b3d8489ea736d564be8932067a9cab2ab073215fa0c3099ea7299628a0956fd282ad15a5067acb0da4695a425415667a9cb162a20a2c5967d42455,
  0xb0924687a6a1ae42d095893e5395257a360a2da9eca44549ec16b3230ad84a658a6acec2be2eac8c542c919224e98a90b5e0a153294b50b6ac1c1f53d5b4b30d,
  0xb58a2536d2c4a356c5422a91c151a4ecb49ec8491a169a8750ea6d14456a64829299ea7d8a9693d25a9a8612be929ec148d89fae9354a67a2ad46c54693d4b93,
  0x919595
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_4 : ClosedState 218 (0x12001008000000100000000000000000, 0x2000000000000000104000105ffe002280100000000000000000000) :=
  (br 137
   (chk 9 4 2 2 5 18 (p512 [
  0x10996294ad13f8659af3d344146c52750e5e8732f42b1106ac2517629529323a4e94654a049aa3a7ea2a45cd1659aaa507d9fe2244445388a2ad1266ba9d1aab,
  0x8c3895a918a8264af21e9e8bb14a98e93f21c49a6a9e9231a52f13d4613d32c524451a16c8a95a20de65a5ead1fac51f63c8caa5196af18a6a8e265a1c32e7a9,
  0x53e223f64e275119a927215395c65ec5222bd1419ab567a1ae14f5138cd49ea6a4d69f1126a914855a24c991b48121290909358a54250f3d0e222e42ad27e97a,
  0x87d4b9932f4591547465cbd5b1fa8aa3a458cb97ab6ad46d4f0f08e9ae43a64a559b445055522284a93272131b4bdfa5e5510af88903411e66a184812649d13f,
  0x55e4b87932497ab73d13d4d5f63ca3cc513d33df6870874ca5d6614a4cacc4694ac52a526236ad49d4925c2656657b1456a3b07418629c4419f61ccc556e1ca0,
  0xc95e5e94e6acf445a7e29c87578fead27ecf7d85397aaf15ec50a37da0ead46a0c7d8c95991d27f150d21c65e7d88b479d45e8c94593a8527acf56a5c264fb1e,
  0xa0b3642324d78aab49f93556c6d16fb15a8b84c96cd5918fb1f6c50c988a423f4e28aab4a915aa75184762e35a1684b5ccb29d268d06ac5ca722e7a264bd2bc4,
  0x135444a745ca09415ae6a93cf493c1c3fa9e8b8f2478d55384e95a9ea433745c4f68a29cff2727a56c556615a3cabc5787956a3d461673550c5e95e3ca2ec50
   ]) (by decide +kernel))
   (chk 9 4 3 2 6 18 (p512 [
  0x34a55c5416a90b3d27a5049196d2423622a6b155a2f45eb14a70a262ab4d115a6893d345063458a18b0918a9934432a9d1a29d530f17a222ad3a87f42a5e3b07,
  0xf47953a948587da944087d9fd4a488a891a65a955e0ff215eb3429566d59e8b30599c64f3d5549194659c454d628294c92f64288cb4939274891aa8a221228bb,
  0x3d13562cde2243d1519711345222341362a9acf46598ad1197114093b2cd2726aa1a4ecd2b6bd909153343249a4f5964117a11b1565c4488a455a2bc8b34d432,
  0x91548c793259a43d5e3565a8b9c67a0c9234a7a8cd5154b426ecd4267aa1c845466a519392724f15214a0cd4455aa888ba679fd22ad2aa28acd32935558358f3,
  0x466c84536b248e774319a336674f8a90913743cc9aac851119a62c8c53e82236c264c566a334248aa5ec845ec465a4552d27e96c2428d8a9aabc58d9a84c848a,
  0xb629aa539528d1524f4a912345e7aab22e99629aa19ac512248d0fadcf466923375994e9d0d731449c8d6b888b15566b2bc49dae96a13213367abd04fe4666d0,
  0x3545555e55846c3ea1e2a9a956afa699ac532433d9a912a44c8aa20d1121c3c8af4240388902a
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_5 : ClosedState 218 (0x12001008000000000000000000000000, 0x2000000000000000104000105ffe002280100100000000000000000) :=
  (br 62
   (br 137
    (chk 9 4 2 2 5 16 (p512 [
  0x6214790de43b1466bec3b90f0513267922935988d2149d45891a5e7dac44f1bc40b3d4607f829bc4592643e3a82a354a2cc59d148eb3ca54152ed11aa849fac9,
  0xc4d530438c1c4fccfaa929506c238891c550919b219ebec24260d85238a8c162a0e455073f4e28d4186b933153f4cf22aa52ba265494f6468bc752ead08d3fa4,
  0x916589198b55123aa9944c95e1aa455332718b51598c551cf5f63149195f153f51d0a58a952454a9318a5398a953b2d1a54c3521290a2afb0b63a89139a35161,
  0x289821bc8f0994ee462bdf6304cb3d17b07519070b24ca734153851479a4af243cca83b054a8d0b23ec7d94a66accde194a914d06183150d627a951a81236358,
  0x8548cb336723a94f7da64e26f0e24e94a308bd0c34114ac17d81cce25ea649d2946123ac1879e43053a14ec128c53ae643d3f60994534c93d06132a7b415ea0c,
  0x2f4a522a22a99a0aa34907dd3d074c
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 17 (p512 [
  0x911a21493acd3346d4582b452d045b15159e9462356268ab42493224e8d9a3052358a96a054a0cacd042ac49966cf443eaa11e9ddaccd9ec54235558aa9642fb,
  0xcd0b1536c2a0a1e9e11a3350653c9d3319b239e87123cb348c555a41c82aa482a741bd1abd17a96893a52999c4c18a922ad57894a2c1ecaf18cbe17c9d37a8c7,
  0x1fc6b1e4a3539826448aaa283966710dec14c89f27b274ec24cd62884ca4266126a97a66cf419e4cb36ab2d1336ba4633e7e878a6a836127f55a195f49c4591e,
  0x4f46117aaf474a514a814688b152518f645a3446b24425aa42a0c6a88d5289948a5d5aa72124c82660a9eac59a608a70a74693a4394654a7c2f60aa2a66990c2,
  0x52f4df55216688fea50ba554a5469530f196194852967a1e4a58ec8d5a82a5c90a5a2c49e9c5493d93d4852d41b24578e2a081cca54c90acb22da60c2a5264f2,
  0xea7c9913724e3a2960a17d3791a8d1ac50cb3d9064b49bc75464f91610a8b1accb0854b64e48eaa6aa0c3d91617479579228d18a23caf22d1aa587ab43599a06,
  0x7c8f2cd028e8a56886095e932b62da168f0d65ea2c5e899389099ba8da624cc12f4af0be948c2a53c887a963c86b1e52621ec12055ea52f4205231c516498935,
  0x52c74cd0a39793f230a58ec3c265451959a84a3a4e94b2d14a13a52c9e1eb314628da687b044c84c97b394f4e22
    ]) (by decide +kernel))
   )
   (br 86
    (br 142
     (chk 8 3 2 2 4 15 (p512 [
  0xbd4fa4cd556264d125e68a2c314d116491458d1518af53c8c87a6e9fa36345162453253a2eab4693f4bc345fa1bc8f469530f0fe3451a4bdae1fd672345d2f13,
  0x9e4610552971a2a78de2151618abd21cb1116994195219668cdd2f27e3594e879a243d3f918d194a5ec50ca3ca36195a265849194cb1e6467f2423f51b6890f4,
  0x86a71823fa2c6894a4298a18aaf24465a943da3d1a21516235530f2de53873244cb468296a250d3729ccb46d543f87f5643fb5eaa93d265a12daaaca9e9fd6f2,
  0x20c4cabc2f906a30f257a
     ]) (by decide +kernel))
     (br 72
      (chk 7 5 3 3 5 13 (p512 [
  0xba1cfe35c5a541c88e24121e8f89c54093a96c66ba5e5a4b61e25eab13f8a9ee18c8d87b2c84c1e27491414b5563dc3f92746c4123df72d093db5f6655290ad1,
  0x9e4e46a94852a288cd50907f6691a564a0a4f2345daa42c1c1fd567d941879274d5aa5ec4c1c4a08ca83939119a9531c4a32c49aaa66aa1d1a2cc668ca7110a6,
  0x12743d294ec2
      ]) (by decide +kernel))
      (br 150
       (chk 8 4 3 2 5 14 (p512 [
  0x8a588d0c0979194a7f3259b5107dc859aa904bc859a64a76296230b1f6468c98597a1af2144552afaa891b3493a1646aa2a509966b5541a484dc5f34a95a307,
  0x466aaf22a529419993f9191518b8ab054193aa26acf4132a585a4e0972747955c3c87cfe6a4dd1e2b6a5554fed11f64b8c19391a22e909c5aa354918c948e426,
  0x11123d3348c66b3c8489ac859b0f14a2c50b5459a6acdc8496d588cd9086bd4d4d48e8621f219a92154cfc444a558a969a952336a34f2662a67eaba9ea890f5
       ]) (by decide +kernel))
       (br 154
        (chk 9 5 3 3 5 19 (p512 [
  0x294b3f5a2a08a250cb360909304fdaac8c55a4e64cbe9e2bc3c897b45514c99f0f0873350987a5e5969eab25e8aa4666a5c2899e6a94f46d2f55d04a0b269313,
  0x55294c1b098b1546866ac25398233516849c54121e7eadab0b465e54428b44c11aa66a2aab0af144d17d98229410e46db58a9e95ca09fd6114aa755c9c545f66,
  0x154b888becc508ac85f761478a0c54d50a73c8a32934466a2b1b068dbc772b9153f94e345ef23458d748d1b1562ae9657b14584e2d518a6a8923ca941c54146c,
  0xfb59a1c7f19a2867db34fe6baad321113c98268a1d4a20c9d35ca5538af1062f8c957ade8733d461234e946fb50452a9d0a152a1cfccf43c919aefd182a0a13,
  0xe53470cd4a6128a909a093d326234f1a290a1e6a90f1fd1b48cb0b542ae16334fec59b8d122aa8a12689c4289a337a793d4854f270e2598668c443907233dd56,
  0x314a19214cd1555b34a1cec1570f46d9a6ba4622a94a1cd748e86243335b52948e7a9dcfc849aa336362ae87d55414f6422435534647371098d8d135
        ]) (by decide +kernel))
        (chk 9 5 3 3 4 16 (p512 [
  0x4190a366bbecfe1c421ca52dd0c90c2d1a8b89c54a5a1e45443d8a6b9cd56554688aadbd8b3d2c21c4b12367b151970991887b1636283152828a8f2c53465efd,
  0xab294a91068f0baa3a128d8c9938ddf625cde8d1064291e57871484a9468c98da9c9ea424ed3d5993d55a82246fb43d2f2cd9662a64314e22ab3f858cb3165e1,
  0xc094614727554d71974f34a12af2421a596588b153a951a14c6f134678fb42a8c6b93d33e7e49c4bede9fd0e12424de54a5c8792728caf4a51b7da128f19228c,
  0xca594a2e8610ec524e25c8b6689f22d5e7115538a22a092790a643494a8512e4f955505214c90a48493a46a7529fe7a25ca319638cfc8b0d721cb19e94709242,
  0xe533d21628e52b2ca6b1466a76a9999413164614b3b4265249d5511f4d4a4b1a7969504296669493f91d54c5066d66aaa6a524a54184a1c35ccd99a764fe4635,
  0xa0fb9ba831314abe80f5a36f356263060f0f40c83887b448984b6f45cd57d8d5226cd0f6539aaa591839a46c535cd529a6abed5727127355f619b214fcf791d0,
  0xe693cbd41898a534547505f62269fa1e41cfba8c8e221f6ab27c9386968a9555143314fb44e4711021471bea9b553fa4e294c9506cb21668879920fe4152c1da,
  0xa931484b2494bec0
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 104
     (br 137
      (chk 9 4 2 2 5 19 (p512 [
  0x128ca74688352ccd21cb3628d748d3a2ac650b362a94b119a5996252a741ac573b906295164ba341bd8a46a9c2ad1a91878b34fc9c9665654a4d5230f4de371d,
  0x1b48cbeab16648d572f33d463041e8ee1dcde32acc9fa4e8d867565438792949df66b52855b5c2e98a116c546aca4ea942cd4a9153cd4419050e56291883194c,
  0x9d315321961fd0f418eecd0670e66b90e979c58a7e99615d3221c9941a34948d721cfd0b67249d09a789ea96cd21cfd91a744e48366996915584e9225bd6352d,
  0x22ba9e1e334a092482ac69e60c919faae4e312a554455a8efd127271625585591ac55292250cc566c3c9ca9e18b059d9973720a93d0424f05559972397cf435c,
  0xb4168a7752851652a09fb0553a3453c2cd4a26ea5df55653c3d8a414668c194f6f62a870f21e48cfe462cc52946992c4cd1265890f33e534b0cd94a2e314a52b,
  0x74a493c168aa50b7a529cc9d567d85167291aad0f425fa9d19e049d5e53055898a4a44266ea0c1449a4656c82ca68a771facb06b45c572f979878fe83559050f,
  0x10c58881b9d4ee49d3f43d0620c4260a9320aa2a2c82a8a5165e4141d3fa5d6214594aad22cd1ae3f5055894e489823f58a8524ea4a1222c911dc931ac976692,
  0x24d395151
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 17 (p512 [
  0x2ae24c84e9463b8fe655287f264334caa543acc8493d08148d8b6f5055982846c168a0aa468db05968a319a515644ccb451a7a9d9a8a314677264b352aae4efb,
  0xb1fcb352aa250e8a35d0b2960b2d27e19a4ec264688a1e4de364fc3887146c3d2346ca7a7f0596cd55621231462a943ba660aa325a1449bae32d1fd3d82ac48,
  0xa1cdea525ccf20a9959935162424b362a6b2345c4d4b166c6c84935919668d8b14fd9b2d5194527a8289f97c9f46ccc26e9fd753d25c9d84ca517111a2a731b1,
  0x51123c51a5cd38ea0ab12cd4b2d046cef054592e9692308f1fd4a91aa285cb51b0d74251a46d232965a9ec156221482a8a9a8c54e885a2c8f2147f117050fe42,
  0x420a933b93944505538d34151f1d11e51b351a127829471d0f69d905478d345ac52ea50715892212e1c54d48c9982838a5c55aaac59a1746bc14a321e25cee4e,
  0x14e54d51420d1a93c8d62cd304c5059b351d82841a7cb32c48ea0b2f91a8c48a9c5889322cc523ca3aa8d3525592772711e5386714f273dcdf2982835996c12c,
  0x47455433c151
      ]) (by decide +kernel))
     )
     (br 155
      (chk 9 4 2 2 5 19 (p512 [
  0x7f279e8cb53c713faac222cd52932b304155a7df6872465b58266ae217d5562243aac43ae30f45e7a29c4e4d6209714e4b22aa8b52c8d88a94cd22266a060f1d,
  0x313a3dd279e8c1275fa2ccc113d59a644f5569d2a60a2ccab14bcda768dd3d732a61e22eab14a48ca559ccb559951a24e84a9e8788d2754f43cca2092945c21a,
  0x28c82a7e66fb29e8399a52cec5594e27c77265135299a8b9188d1af41534a8ce4fd159849599187dc254b838a309235c82ab52e273d11a5494a2234f89cd64e7,
  0x240c1cd75299b3b93cf4668a5212b8a821824ca83094e50fcd996ab4ee7a32d3b3f69e19b07234849dc3bcd54d3f45c541879833d94a220a7b79fd2f26aa288d,
  0x91306b525131dd82a5282cd9490f4eccd3222953948dfa878cd43d454e596416771397840ae24922644d4e419356682aca3b7ab2c1529aafb1715462683d2c0c,
  0xc8d64150932aac7ea0a9a982304fd515351f71123c82a5a7c4c2064e54a7e66a663347ba67559ca821847db34d3a2a9b070cd29e9f88d66c4cd70cd5be22fb91,
  0x1a37351274455649c7f116889473f43d4a7714a4a6468d9355dd4545c4d61287a228b9bd9a19a4f966a535e974f141445562956d5e60a3f48da29795266a1114,
  0xacc9e73053549
      ]) (by decide +kernel))
      (br 65
       (chk 8 5 2 2 5 14 (p512 [
  0xbcfd4748f2650e53a7891bf451974cd10e4c99a10e99328af29a7435d5687a140e6571ef17559aa212f7354994394e1354745f17892ab29cca8d0e288af67b13,
  0xae9d5590f2bd16152af1cd3e1aa4fa74994394c2acbd2a67e8785f668d527e8ba724766a21e4eab2f4a929c08a4554123d52996688f57845aac28abd3a144a92,
  0x85166a4a7a992929eaa238af466d0e4e13b3315c59a64d5439dc88a2e2362a13d4d53327454518e643a36120968d214a9669940271be662bb34236cd35e6643c,
  0x43c9fa5287abd2312355b3443d56939664ca1d1729e19b4f9986bd1c7f0a3af8de1bd3235d7b339f88db361e144
       ]) (by decide +kernel))
       (br 70
        (chk 8 4 3 2 4 14 (p512 [
  0x4a9494a86239413f84bc5f0945c1d9fccaab0656baf4d6545710c47106997881529946588152c1c9d9568494f32a0f11538cb52c539950715e1c48149c3d1f13,
  0x5552d2328e3b1111e35d2782a8a889798ea054a2048f1849f66c1c48c9310e65558ab2f484a8a9a9825e99507a888b982ab4093d4d6221f6a58f28788798479a,
  0x82a05236684b2950e650d20d284a7c930c28f1aa40a227757847abcd72229188f5e9325f519054244f3dc88a0abd4754e23a87a4e43d27044eec10779189dcf5,
  0x28e4e88a1e1c4a794c241c482c8cb6c441ed9a22a0a815594e354828f2c12da53c454a771274548b8294643d2745c19d830528d4a20aab28ce62371122a8ba4e,
  0x8ab5d2722249cab35a9448d1755b3448d4729e2a4fd2799d14
        ]) (by decide +kernel))
        (chk 9 6 4 3 4 18 (p512 [
  0x29524e853a0d3c84a2e2956638cf556274608c14ec241ad4a4ea2c06545a36b33ca661e4f465a226aa047910227ce289aa48519a99534ad8898beab35a75f687,
  0xfd849c4134e2a0b35321cccd23a528a529cee59a65021ecb32f51e2accd429074f444d32cd156a0852a9c6694efbb0a04514e9e45295e548c1274a53c86b06b5,
  0x7da1e850a722d4a6a9110ca99355f62648b35cc124caf14a669946093b4155a067b130cb22f130a72e8da8b609132acfb09e14d4a452cc51996539272f5f6770,
  0xe8db35810de2f9cd1624c9d57aae9e13281504a5c9e0e544c10d66d19a59a64668e29d141444de2746506b52932c11327dc444cd05567f0e28f1ae35e8219b27,
  0xc933361e09d2f55666d04c143e5e5c551478b30e29327493a3c20a2c2b8b319a57a2c7337bec0fe411cd9a264a51cc529327f205262053a2650a1667b985151e,
  0x6a646688dd6ca724f3d8283db34a29d40836a949915e5286627a742649d9184cafeab2954993b3420f0946d3a0bea5459acfe2ac4fa8c87a22cd42bec668d632,
  0x46599bc9e0e6714f8cb4149eacd4929c4f55619a6b94b0543cee59a6420a716694e9d11546caac454a669ad160d6538cd1ad0f328a74fa9416fa78ee28a82ab6,
  0xa553a044454a10265a954e14f195965e87f53a951617aa523a45a9d1e1c4a726653c155e116a51c49929d46d31562ce9e1845b0551355671146a72ccde09d389,
  0x11d14a3893a931824ea2c6b94a8f03bb054a3899a991962cd6d45a826a8a92cd32166
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 155
   (br 142
    (br 136
     (br 149
      (chk 7 3 2 2 5 16 (p512 [
  0x2a524a9e8a7ccd5ba994dc389aa329f24aa95cad42ae42588b14856acb2968d86bb4eab5291b33d075aacc3fa325ab6227cd3839277fb144950b4d5a241d8acd,
  0x52cb196b44b91ae69a14679ae89a5b351af1920e6bc946897217e0e6399e44c3cb5c6bb1d5616f52d468985592f6f52d354597d3b9692d4cc58a26d72e63
      ]) (by decide +kernel))
      (chk 9 4 3 2 5 20 (p512 [
  0x92adae1aeab5994f23298a249da166ba329aa26b95e897217071572520e8f66b1c65a9652da227ab55c8b7aaeda2e4cfa188511634d7244a94a2b345cad60f21,
  0x644fd627b994589ef251ef351ef1307e2ba0e4f93d4d50e4b626b509eacb2541da2cd4bacc41f1641ca733d622ad1b899192169dc1d135c8d3236a71a68ca3c8,
  0x37a942b91f3dd4e1eec54fa75560fe4fb14688d141e4a32cd18fc3d9a2266bd54659af252e33d152528cb8793d6093fa1cd492a7a9aaf42ab0b32e7f075a9074,
  0x4b934616b7ab73f83aa411f5490aa59a9a219c4722ca91fc32d1f7b90ec52f452d075e9e61e22c6b93e851ae7bc941ee9f4490f10f1f44d0a4c95245b1429c8f,
  0xc68ac63225c2f456ab2325c97a8d29c6b96b1b1a23fe866794f2d898d721e9388b335966bcd428d4a66b44314cd2c59633da256d534cd436bcfe4a22d5b19631,
  0x44fc3fa8cb15297a1552f5565aa249a9ae295332f4d362cc44c67e9aae4559a64694a2950b4d662296aad18f812852b14a725ccf4b4d79abdcd125a315a25ea8,
  0x7a49c56e3f6f464674fa246897a1cd5b4c54b4e919a2a958a49509a18f752ccb3146b8795ec4e5a495434b4bd44ccb3156a2944c61e51b44b51c44b94abd66cd,
  0x4a112ab0652ad4a53a0ea327e8dc4d8a4fc216a1cc5074f9ff0f11f87a0e41d3f59e4e4da5d9ad119e898b7b5ccb4f833d46a5a26d1212d75e9133dd4b07f35d,
  0xd734e4ea191f41cb9bfa636b56d4b92cfc83a3e4651312e69cfe8a52cbaa0eb3a7eb1156a3929631638cd9c879a73f08141da66784dc9d074b956a32a68dc4d,
  0x3dc55a12969e427ca72accbd6dee23e83b4cab51b1492a3226c8b83ab6a5a62b920e96c4c98a268f8a31a687c7d311ad13628d32274349dae
      ]) (by decide +kernel))
     )
     (br 132
      (chk 9 4 3 2 6 17 (p512 [
  0x2b452220a35d0723891224412b29f9ae839e4cd4790751b457a0ba39a0ed11a2cb414b50b934502bd2564a43b5644b9a6c727e8ca5f0f6892b49d3f83a956325,
  0x392b9f8d718e35d675dc884ac93a3265a874b1163f9760a59d5551a943284facd2f2ae1e83b3441d3e53ab66bb15a22ad850a592ea1c14a319e4b94623529076,
  0xbd24eb5c147ba5a33cd79aa4eb5ad4839073453d5ae9a6aa9632b314a598b34888b96a9f16ab30a5879a6bd83941465ae41da2c518a95a0e4ac9ab5d07598d76,
  0xd4a5d54da2b451e27d3b1ac5ea6c689aad31a25c9cca353c1c938b5c9d358d93542d16305a22d42770f529826a92d5ac9c2e5369dd0e0e52c67a5e68a0ea69aa,
  0xb4bc82cf53ecb52893a9645d43c0b044fa869733c99a1ecb5a92f505ab1904fa6d428c8508a167a94bd6886745c4fa2eb5275722de571ae8619e9b2de8b04b22,
  0xbaacdb55582a8ac19fb443fd5b33da2638a6a5ccf304146c133e8a9ab457a6594b0a1398494f9494f4baa1c14a6ac433c9f47936a308f3fe0a5356229c978b88,
  0xb5414c113a56d3f5aa84b591722e9f5a8ab5eae45885d3060a4d4a13065a18246d9e7fa946b9febd26aa2c5c69d2c5292e7fa96cdad82
      ]) (by decide +kernel))
      (chk 9 5 3 3 4 21 (p512 [
  0xc95243c1ca6a3683a9da235d194b4508a1345fea530e96c1e5624492889496b341113495e88b14a43bdc689229f1ee52636a7598bd16b2957a59a4483a8672c5,
  0xb9965c54118283967285fe1253b4957a23f5d5154ad113d52b1c1a254d35ff2b93822cc14f4b5d154ad199c645290b56e0e898d73fd5b53499c64a6a8292a248,
  0x733d19e639ee99837cfd33266d1b6a862a4d127eb3e044acd154d5593a8799068c6e5687aeaa9d668256d3f18e5ea82d732e73252b65ae92a9855af454d4ac76,
  0xe8285af5a224e54abf21067d64a541e4e44d0754dbc344ac9836d52e435b183292b30b2525ea83335ccacc08d12838d4b86b9a33f068e06574193abea297949e,
  0xe92284c111260a42839743f854956754b93345bfc328ab2a5fe858aaa654dacb3441822a4a524d8609526156ebe8595f4a6664fe4ea5047596be9395626e925a,
  0x11a2bd0d12f6d6346b73f6bc7c2a56f235412f5a222c45a7ea5d249fce68632cd7065db6ba25ca9a4b465a33cd72e6371319649d414a5ae89896b0e85b5ccb46,
  0x324e2c66f4bca5305669f83064ecb2de8b27f0b68d545ccb33042959e60d0c2f5595e4cd3c860a5b8594c9c33e4ea31435ae1e93cfc25dfeac97b336882964ed,
  0x1e4ed0b68d0c90a1e43e9225b0b2173b68a3c4e89b34546a7068a7f455c442cb9a49a25dac9272de53a16972165cb1c509a285a2cde5bd0b22cf718e7bdfd4ab,
  0x2f25161687865c850f13e45abe85e2d3fb6ae452a1e5e887a350bc58a9216a52d67fa3542d113b93a
      ]) (by decide +kernel))
     )
    )
    (br 146
     (br 140
      (chk 9 5 3 3 5 17 (p512 [
  0x62a34d6b9515145a9470735c5369eb1ace9abdc2d35383903a29af331ee28cf754cb45dd4d9e9ef0f276a59a254cb31c90e95c9e22103adc14d515b68cd612c5,
  0xef2f1ae83a7d3a4d49a93aa52567a173114244250f4ad665764281a2e9d2069092133a2f3d5a82429584a753d6a895c4490b565acb1034d507535ee1a30793a7,
  0x49e86d119e209065153d54e66d7316a193d6ba0f2d1568592e9599f515e859c0d1720620e4e2f6662a65ad75ac44aea125b52b5298123c95a129ab3c25d9ea51,
  0x4b1df4c0dae7ad12a62f53b68d0c5c9a29daa54a2c6a5e154d0ce3dd4b5ea9ad12a66b051335467aa687d4a93a56d3b54d1718bb6a8a24e81d1569c294f8b93b,
  0xd2120e2ccab5eb4490895284a968893cacd16b9bed60fa4860eb3648b92f5212be2f51b14721bb8f746d276792141951a6b5c266afa1697d757a2f42a9a49521,
  0x296cda862174365d3db4b44205695b5a2a3d445c9af611432cdee678d1485af35103b0aa25c92133e6ab516663a4e81b5450a42615ae2f5a2a6895b5
      ]) (by decide +kernel))
      m0_sub_0
     )
     (br 154
      m0_sub_1
      m0_sub_2
     )
    )
   )
   (br 63
    (br 98
     (br 64
      (chk 9 5 3 3 5 19 (p512 [
  0x619ab31b45395efb06b26dee65aac3ec32882a759a57153c8ff17d96a366b9fe51cff45e8694c456a2bc6d0539166b8b92a47a941755e4a91e891fe95c551b13,
  0xf68d0f6389bd2b11065bf4cd4891229d36334fd22ab334511379411b45391eb3232276a2a52824d8b353a7e45ca74397d4791619d291655f1123e2f55e7fc555,
  0x11f7b95f3f4d64aab34c5393e4d63e689aefb196448be68c641a69f2bccd7d8fb8f9ae8c89d17c9944c5d0e1548735cf71f68ccb5032323d9131725611ea58c9,
  0xd668a8b326c8f27cd154e1f1f6690f11acd7d8cd11d8789f6688fc5ccb40d3f7b8d13dcdaab10f40dee27e4e1acaf27e2e478fb6bad64a43c8fa1f2527e29e1e,
  0xb4ada63ed0335d6a4ad1a3fccd4e52987c5d2b151ae1663da9ccb8c87b2cc9ab2c5596b5b14f27c52a34d353c5c68a7e214b34e527a18b5548adaae2f1f7b85d,
  0x5bec81c648c8b329e1e21c897dabc4a5195596a9f9288ba3b453fc19c7b539367911b5496a876b893bed1f3fc29632929f70f2565e8f643d1f2d0a76485295ef,
  0x4f0f25a2fbecd61faa73fd2f10f3fd03538b357c64469662355efb3c88ba3c5593444bed9a34caf0fb1b66a47e2ea71f65f4383d91eaf24ea7958ab3248b9529,
  0x7a6d0f769a1e3dd4e2ac6f928879e52a34c793dc4e91e579ee5f1572508f69a56320be793dc956b85f2542567239a9c3c92ad70d69f7da94a0935156321034bd,
  0x1bc79324ab53bec81a7e9e9ae4fe4a4bd3d95917122af35df645cb33dcaf1ee9b2648b1328f558f72bda67b14e5785f2be7e1e5662ac9fb24655496d0f3254e5,
  0x4a44890ac90a996992ab196196358228ba0691648a717d564ac640d6916493e7b87b9369d2a53d21d5637c943c8d629d572b13e2be4e649aa
      ]) (by decide +kernel))
      m0_sub_3
     )
     (br 101
      m0_sub_4
      m0_sub_5
     )
    )
    (br 146
     (br 136
      m0_sub_6
      m0_sub_7
     )
     (br 152
      m0_sub_8
      m0_sub_9
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_1 : ClosedState 218 (rootR_1, rootB_1) :=
  (br 83
   (br 144
    (br 143
     (br 86
      (chk 7 4 3 2 5 15 (p512 [
  0xb4111aa920e479f6698f9295565aa83291528aa06378da254f97d86d3e5561f2791477c953552361e1ccff4cca3be43e4e6a91f2ab9689508d1852a81a268299,
  0xd40c3ee1ef920621e96cd5f22bf3546aac9aa765454796b5425d531e65a4d632354f95590e5a8f92d493a770f3d8d5202f920ea29a51a9526a4ccb91ad1a2e5a,
  0x15325c8
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 19 (p512 [
  0x914a354f94a8d14c96a9755836a64b50a57d9ccd534c83bfc8b8ba28ea5344a1bd96a970e25a9f47f8fa59aa6523e47d234d51354c8ff6093641da65adc6832d,
  0xfe3ecc19ba966a1bc6ad1cff20a899f260967350529aa95a3a6ad315330d4a6a93e355f2469a29b28e929a64de1e3eaa53256535464d508b52982989ab3326af,
  0x34d4b3d1fe82953376a8952a4c1152d5a287c8e67fa94d507d41d0522d4ad314a4396a9b4646aaa43e4a96a9868da387323454b546a91a3066e8ba7c6aa8e8b9,
  0x9a24fcf56d07d3552aa56987dd1468942851f24296f1f54268cf56d454879a641d15406daa946a644153e7f8d35285dca9ac82e9833355ea7059ba7a2a4c134c,
  0xaa52e46aaa55e8d20ab198243d6322e87cc45d3067a355292aafb10531966af3064e1b43e4c19ebec8dc3d361f55214295194791aa4fa06829527d1414a5354a,
  0xf5aa9a85505af8973e57722e7cd8d1522e8acf4d53693d1a735454f9416664a494b4c6ac3d05838b9624852eab6a7a7caac45485bab129f4e4d5a08254da45a2,
  0x72d52d469a08a53e45bd4a8b9b6533d054b0c6523e0a294956a8a9464f620ea291e59c14d54f8a13568221ed55067a7d0ab7c8b96aa0a25c89454f931217254d,
  0x25eb2d352a842866a54e0a25daa4147928676952b22b242a966e3e6723e676b50b34292a328ab7c8b96ad044d54a60847be61e5aa6e0c14bc3daa12ad56988f1,
  0xfeab1bcb90de3289f22c973f90f4d865415a6a50d51960a69aa454d0552953190aca0b531ecf9bdb224f9e42e9f2156399fc28c64
      ]) (by decide +kernel))
     )
     (br 79
      (chk 9 5 3 3 6 18 (p512 [
  0x920e265fe6391a94a8469b548ea0a69aa4fa0672363c3faf29abfc7dc5c3f92a794643f96a4dd051fc79af8c7bc9318cd44508de525f6c113d356bf0934d4b27,
  0xe51a1326a99d5130446a7a3cade609530f1637d997173686d2142a6a284a347c8ffa8a12b50da46a860e0e2a12a4ab17255936a8a3455b54a8ad4d38e88f1cd2,
  0x1e8b95b2cf0f3ed572c71703fd8d457fcde6a234fb45d6322e87d7c87cd44c9aa3796b2d172a15489b69882afaff8cc8c4a8de34cd5214792e96a2fb231a7153,
  0xa8860a1e5094b3725b332b6fb9a89b9f6ff1133554844a349aa96331708da89362aea10bbd8dfe1ccff3fd44b6aa2949726a9fe9b2a66f070b92d53626ccb41e,
  0x33b7f84dd798da5a3cc75052be849f6a507a369aa3554b318785aeb73b7c90f8aa34ada622df8f081a035133cdcab4d5ff330a14dcb52ccfb2622b75f529f28d,
  0x635463d6d5711260a63372e6770f2e64f5f623a96a06c123b313544d4fb87a06a59b9672b67d23d310fa96a8676ff0fb5ad1940d4a13550dcc52a3281cdc4de6,
  0xbb9f6a525a8ecc4528b92b6b292ad56093554662263372cd531a79b98e8ccb42ce3a7d26a98cf63
      ]) (by decide +kernel))
      m1_sub_0
     )
    )
    (br 70
     (br 137
      (chk 8 4 2 2 4 16 (p512 [
  0x8aa48b9a2448aa958f86aa4501254fa31cd10ff1721e8f95e8b97457b4e2aa0e95112f9509dc949aa55a8a43d8e47d5243cc78387f68864a131734507454aa8b,
  0xf52d5483ecb537ca4a0a47097c8d10de4aa9428a247fa124ac1c93be543170a937863a44d1878c97c8fd136af1aa52a5a4a9530f7d857b551714a89344326026,
  0x9d92787d262a3fd0f8383792f0f1127f7c861c54f93550747b1c44a4e3789e30cab0e8911fe97066891930720e8f639070da3da0e711fe8fb448495f014a844b,
  0x3f57b68952951aa5eda23e4d154c3c479a3070951b4adcd5420de3c89e35de5224250f1fe5555b9acb4529f52e142286b66f2aca3448a0a3aff43c7f8e2a0b26,
  0x1fabdb447c9a244a2aa9236
      ]) (by decide +kernel))
      m1_sub_1
     )
     (br 62
      (chk 9 4 2 2 5 19 (p512 [
  0xf41cae414c52d51e414955283c91242a94d50855292254c1417542956394916a8f355660d2aec9c54d42354a57d96a6b04c836fd49d425aa542956a4aa1e2e9f,
  0xf46487b6184752c640dec725966519327f4b86b11244e3246586575193f63aa52642b94b44ea7272a43fcd6898fd4c9ed43170f21445d828794392a0f25aa0af,
  0xa59e45291661899294a91524f1a5924c48922ca513ca97da1c54869939193ca561e32c7141c8923c449bc3d8c2a55a8c92647f896294c32662630c99518a54ab,
  0xa644caa42cd3221d1713166548c137a449291636a2436966155258c9531a64e95132438d29888742533839128f648fb22c6494a4c8479a64e244993f8a5264c3,
  0xf2b9fb0308ec718e30a3cf649cfb43c64a0b034c84ab249941423c6b44d9242b1cd2a90ca61860d0531244fd2a4954c919233315281b50e348968b18a8f9fa81,
  0x1a3243bfc48dff1b23e0630c673558e1faa52b218d4a94a0b03264b52ccd220640e0ec925ca4a5a358714b96b19206fd23e49dfe87a84f69516623d0e2543fc6,
  0x4b5d348b306d8e8d23da94509a6c31425a98729358995188f1fe4c9a647c3cb528d0e34d53649410f61b59261932a106d4ca460b03192529aa21ca58387e94a6,
  0x9947c3c2b636a8592574611196186d8e87f9e9e408a61a145d5091d80c4c3691961c154a262a50ff43c89529875334823a5c892b4f6c70da628a8d2463d754a1,
  0x369417d92e44d2923e0f270b5328
      ]) (by decide +kernel))
      m1_sub_2
     )
    )
   )
   (br 87
    (br 144
     (br 143
      (chk 9 6 4 3 5 18 (p512 [
  0x551d1a43d1934c25b3551d0f1b26aff528a511e529ab2d1ab198b8cf294ff1424bcb483b4e5243c4c9aa9b21e175aa7f46441d32d304b9128b9852a45a3682ad,
  0x96339128d0729f20e1fc67938890cd074fbfc46962974aa6c4cdaa46c34d0fbdb55534c84bb54229aa47a650e1a6991aa969f3251a68ccccf62d699be496a4f3,
  0x521f4a53563221c1f4bacc1d5624f88b27d32404d323c976a8ff1bcd51077fa7cfa284b10e28b02799c773786741dfe9f14258c651a0c63384b43cfb83a64b10,
  0x44c54a82958bca42827746862cde772fafb4f8698727708d334c123bec8b4a845a551e46446a3e2e1428d54ae45292a5097243d2d9a8949f26aa949f3f87d4b5,
  0xa952a51a8f1f2335563e48d2554a1ec734f9471749f588f923d472a4ac9627ca54cf1b20e25a9e8ff07388a1cb426a9996c151b4a8f9898839feada553944e82,
  0x20aa0a4e4d51324e4c66a957d94c4699a1b4cd1752a09c4d48b388a54a9dc5f1fc282b0d9cef277d85d334224ee8d89aac0ff413e5052c52a1f2838d
      ]) (by decide +kernel))
      m1_sub_3
     )
     (br 71
      (chk 9 4 3 2 5 19 (p512 [
  0x587d23562a90912a59214d32b30da59962454b35ca561e324990c34aa84b915a5c962174c97ca34b34b865b24598fb43d34954c454ac45c9963891659a5e3317,
  0xa49506d4c9522a57256bed1a3ec711627f1f6ad314808a3c9e2658be4a90c32628aa647536846899565f65d51df22a54383a55422b44cb2c5887d7d9968b11a5,
  0xfb9abfc549122a5262641236da5d3c2d8fe89598872a55f1d413a65962c4f92a4c90a933592b30a248a26ad2e5f644c7ca8298a24334b14762a44ae5562ac64a,
  0xe8a871424688d3ec4c3eac552216990973d9862654258be4a9458c32c48d24ead10eb310ea915a598fa1e4ad4c962934ac1c7d8ad32d324ccfb3e9074588b4cc,
  0x46d3ec8d2ac62a443ea6423532ad15a59a550f1f18a4d90e568a126c6295ad5126a3a5b290ee7f3687d2244b8fad515a43cfb4da169959891404b91323ec7a24,
  0x34a8d52ad13132b34bc3c3147b93850984fb30c62aacee4588d26ca14b8b797414e5a75234ad4a94711a45932ab1052c4ee7b5486aa654725c7705d3b9ed661f,
  0xb9132c4495711f47a298ff3f1f64ccd42645cd0e7e449f305548511524891b4fcfac90a699598b12cc899521ecb31d4ee55d1d161273f1963b90e32da6f910eb,
  0x2eb30992c67e5bd3527b131f6ad34df21e4d525d669519226285aeec9054a125b64864a65f73f25d667d04d9963b3ecae9f8ad438cb44cfb18a611f653226d53,
  0x44cad19a6a962611f65693653c66bed323149b309b49f8fb829623ecb110e58be535308b126cad21c46c1532a90912a4fb6487921d051b4ad4c87ea65
      ]) (by decide +kernel))
      m1_sub_4
     )
    )
    (br 62
     (br 84
      (chk 8 3 2 2 4 14 (p512 [
  0x88f7072362186f9c90ec76483da0f0526eb14f8b11ec949937d4747d9a68ec1c37a7c7f8fb3260e59c153206aff2027b1bc16a82ac4c93d93ecb202ad2251a8f,
  0xe48092268962850f6990999b87665c3c7f93662c1c65b1e0a0d50528c8907dce49982b2d1a4a48d2029290a3dc144150a7c1073d90a1abfd6a0f689cfc9b0b35,
  0x4603636b24a5224c33f9071fca52251a09164accf64fc6b2428091aa52c4c943b1c699325285abed4632c46c731bd3665c741be5b299092314a9b589190fb65c,
  0x26c1163a62a9435936b115a8e9924da5a1f72d2361e322d114a9b092fb82a6424592528891a437a9442ac5
      ]) (by decide +kernel))
      m1_sub_5
     )
     (br 144
      m1_sub_6
      m1_sub_7
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_2 : ClosedState 218 (rootR_2, rootB_2) :=
  (br 146
   (br 86
    (br 85
     (chk 9 5 3 3 4 17 (p512 [
  0x44fdae5993368a5e49c99444bd09efb0ca4cb44e229c83123a1a3acb0a19396243becfe425150fefb0cb4bcfe9fd062612f9b9bcb33ec7d8be659fc97c4e1691,
  0xd868a875921d2110a4cb5e6e4f52f064a227b4bb5e5a0f242904a110ed144ca1a7efb52c9c5094b8ba6688a3635ca13f51b9383d98a871118994268a94d791c7,
  0x119ba822469f2947f25e9fc268648cc9267119ad3c90889504c948c64a46a59f9ee6b8a0a473f4265f130976153f6b898a15921354f932d750d3f21d1310e7f7,
  0x48e124262b3f1597ea865b62a988338584a53d534de5a4a19acdc3f66ec926f238490942c8aa1690b5c8591650932d152cbc6ba12439234bd033551746cb48a3,
  0xc5c85cdd152228b8fd42e5a4dd1790a2a9f246146731f66890e7f2da539ee29e422667a5ea7e6f091a24c491bdd0918a85cdc7d9febea51f627d1125dae8d943,
  0x48c35
     ]) (by decide +kernel))
     (br 150
      (chk 8 4 3 2 5 18 (p512 [
  0xb992b318bb5a6e4c5074454aa36b90b2b30720e51a84cf5065e2850908f5893e39becaf41c9c146738590924448a964e7e888b5d0914e679224c91493a952ed1,
  0x1b98a84b17e8b328ca115d9d9cc317591c8d74beda975260ea512e282a5e144d7d8c92845894afb21d6613c9d3243628f4fc52a7ca5cc5115890b4f49d3ca5c4,
  0xc9196a11ee3de768357aa44f85e93f0b4b9924f4b165bf4222d791a5e0b18ab5ca5cdc16d6ba12a4e462a39a8418916af99632e6e8b8d797a5c4bd2e8ab26161,
  0x589154bd3ecb12f4b93748d477d84861691a6e9ea5e9711e3f93e4f4fb12e64c46de27cc9ae9cc64d2ca5a9e9e94197c55af43098c84f74c96b5989f1f54611e,
  0x484877db5d2f324223373ec9f6ba5c4bdaf1513a449160994793ed70f2af7d83ee8e97b5d2e7b1f684a8c839ae45d2f8a8b7a5ed74bacc9095e51cf74bd32
      ]) (by decide +kernel))
      m2_sub_0
     )
    )
    (br 104
     (chk 8 4 2 2 4 17 (p512 [
  0x1d4b93cf60a48ca14152e27a8bc7537105ae8a736a8a4e8cb21ca39b87f9fc2450a0a414d762a17330a744e3b1b23a8991d51c9d5623c5993755c2cacc9e5aa5,
  0x451324cb3414b16ba1491035a2645d139ea84da4e9662c41d5622762c507ae8e693c25179b8b12ce4622c5536a863a142b11bc2cca16296f93c7428566699625,
  0x7119d0ea08734e4a31332787a8487193a75ae48c1cccf418995b42c932233326641927274c89f13a9ca66388f62753e1e469a745d4cb5d4e26566c5142588994,
  0x9f89e978a74faac898832064199c7b5591e870
     ]) (by decide +kernel))
     (br 68
      (chk 8 3 2 1 4 15 (p512 [
  0x565a629317ed4c84cf455a2a628fafb18a2adf7130ca4898b1d23a62c1d42a522e938a1a4f1328c369f6ab1f6a96a8cb8e889aa4794f4939c57a1a655a95faa7,
  0x981cd56c58e93d5351d11759d2f43a7c8b23d5ecb2224c53d3f59645479315552f5f61e4988ca9e9fa3cb2c3153a5ebed563f49dc4488acd21969076487d2bc4,
  0x14850af21257c8d56fd097285664895228a84abc1bd1d205564cc4d071a6409f58a265fa9d09d24d130f2fb57889bed313eaf45587eaad8a35462aad6d27efd8,
  0x4244256654bec5789927eaf2ae7a2ad07a68a18eb
      ]) (by decide +kernel))
      m2_sub_1
     )
    )
   )
   (br 152
    (br 154
     (chk 9 5 3 2 6 18 (p512 [
  0x457b56e5f2389b142cc7eaac992961e9b88922cd10f7569128d1a24ca85963448544424d3d879ee99628aea94cf18aaf538a7a5e44f33233f5111ee88cddaf1d,
  0x4927a46d449ed55561535151e5f0f0cb9795e26457a7aab4be1e196a1a1e97ab49924cd59b92f49c2b4d1aea4f3752a84a194b50d87558d52cf7557a6e3f8b3d,
  0x296270f66b4466926a18ad1ee4e12f2bd5650c9e163362234567334d727aaf0ce8dcbc56ae6ae9a2a1a5f3711a2cca74c9552a54a5053f4f4ccb4eb5d2ca1a4f,
  0x92f9e9419fc4c2126ad04a789bf542cb216888672b4cb1cc9f8fe2b50e39a6459b3e2649ca525e949138d9414a64e46eaaab2127ea372329e4183a65a34938ab,
  0x4fd1f653aa43555252a36260992894afb4a443b54fd44419a52922a5aac991aa8d878fd212d51aa7ed067e28ea8c3e5f131f62a30943d9a819fb235683dd2156,
  0xb14f55888a4e3913d4964b4a13eab371322890a48d04849ee81c8c93a9e49c57c24a92950b7d889becc940e464250b2a4a546a259ad70997d9fa6a8295f64bb3,
  0x7b0f15655e6e192849ed579fc84a8a432346c1acf6899062949925d4d55c9d5acd0ad29482ac89d226a1a22ada09a627f1312f4fe2693cdcd35087142490a4ef,
  0x27eab156a122cb314a3693a48a2422e268587b938898482ad4a4ec3d275084b87e8959a1c44c43aae1f3d2be4f91b4267ea315e57d471f9218793f5ec55a
     ]) (by decide +kernel))
     (br 150
      (chk 9 5 3 3 4 18 (p512 [
  0xb95622552a18891123ed962e88a46cd23ab2b5cfd07a3f8bd8fa3fb34adc5837a22cd4266f070fa2c491446167ea94ea48c3ec8d8ba42cd117839f4d13f68acb,
  0x4e57c2dfab3079245f6224918792e4448946952284ad14269aa2b2c1e3a7e8388859bd1246b342248d66c5d2308d2947a3f87f9185494d231fd121ad43076a84,
  0x93952fb5290713b4de1e8dc2c85a3751aa87d157112968a24652b34a30419bd236694a51ab4a10c91d59a5283d94a64b351250c1daa41c6bd0c6b99a52aa63a2,
  0x6a9073ec7d04f244b156d747dce4489632711ad1528a52a4fd3568aa71062ac4cd56a57d8a52aa34c8d5293b078e9277ea84318f2325123e91e22d092beab43c,
  0x14dd1d3560f4952ab4588772228d0fe85932ad15a4caac89528ab42cad1fd5146eaa2a2ad1512fa922354334d1148daea58e9457eb449ba1208b7ba427d946ad,
  0xe9aea92a25455f839af4f20e879928da228e91142daf37aa8312c48b9330704f8b8cd7dd6c9da1645a1e1570b2352728df63253325d4b216ab28daf370498b8b,
  0x345593e9b947272b7230bea490645a4623d3f7b91748e7a20d094de43076a8d728eace65070cd4461641cd7a8994fd2a257d0b4260ed5029c3d9a48c41abe0e8,
  0x29528cd53642bd10b5297afd11742d9a889faa924625e0e2a62f1d13244527419ae8389faaccf276992be4cb5c45c1e6e35ca98e97a08f37a8623d6b51e2e8db,
  0x13275294668ca9e899444
      ]) (by decide +kernel))
      m2_sub_2
     )
    )
    (br 80
     (br 142
      (chk 8 5 3 3 5 17 (p512 [
  0x8953a2d4b2333c9b90f5285f1fc62cf6463f5374850f40aae862ad5235c91122a71228b246908b3242ad438cb57a64cf3424f51b688b5cf6422b4d14ba966b13,
  0x3f66e82a94ce2895ea7153a4c5c8b93243d1b20cd7455560f2a553a4d8a34429d4ac51165393249a34525fa5ad3bb7a5337166538fd13a7f588b332c3f92f69c,
  0xa718a3159653a4d1a59415a6b598b73b93a944dd0535cd1a4aaa0344cb659ba5f4948d715690f35c8b26e2b50e991ee3fab232d1647a941dabc528ab0de43d1b,
  0x524ada92d7292d108b9c93917d2f659aeb1196af6989f23c849a68b2aa608f223c7aa714e93628359eecb1ee57cc50683f9acf7698ca1acf748a2c8f18a69916,
  0x15b12d5689f46b2c5b1a64fa2c468d714e9f62c242d95256d8a69abc2360a9111649887a5f3d
      ]) (by decide +kernel))
      m2_sub_3
     )
     (br 68
      m2_sub_4
      m2_sub_5
     )
    )
   )
  )

private theorem solve_leaf : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H1 := by
  intro c hc108 hc121 hc217 hgap hdisj
  by_contra hno
  rcases hdisj with ⟨hm0_b91, hm0_b93, hm0_r97, hm0_b122, hm0_b128, hm0_b124⟩ | ⟨hm1_b91, hm1_r93, hm1_r122⟩ | ⟨hm2_b91, hm2_b93, hm2_b97, hm2_r99, hm2_b122, hm2_b128, hm2_r124⟩
  · apply main_closed_0 c hno
    · intro x hx hbx
      rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr97
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr97; subst xr97; exact hm0_r97
    · intro x hx hbx
      rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb122 | xb128 | xb124
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm0_b91
      · dsimp only at xb93; subst xb93; exact hm0_b93
      · dsimp only at xb122; subst xb122; exact hm0_b122
      · dsimp only at xb128; subst xb128; exact hm0_b128
      · dsimp only at xb124; subst xb124; exact hm0_b124
  · apply main_closed_1 c hno
    · intro x hx hbx
      rcases init_r_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr93 | xr122
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr93; subst xr93; exact hm1_r93
      · dsimp only at xr122; subst xr122; exact hm1_r122
    · intro x hx hbx
      rcases init_b_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm1_b91
  · apply main_closed_2 c hno
    · intro x hx hbx
      rcases init_r_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr99 | xr124
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr99; subst xr99; exact hm2_r99
      · dsimp only at xr124; subst xr124; exact hm2_r124
    · intro x hx hbx
      rcases init_b_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb122 | xb128
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm2_b91
      · dsimp only at xb93; subst xb93; exact hm2_b93
      · dsimp only at xb97; subst xb97; exact hm2_b97
      · dsimp only at xb122; subst xb122; exact hm2_b122
      · dsimp only at xb128; subst xb128; exact hm2_b128

end OMA.W315_121_R2_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H1 := OMA.W315_121_R2_H3_R1_H1.solve_leaf
