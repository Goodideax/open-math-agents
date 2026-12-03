import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1

/-!
# Proof of `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H4.R1.H2`

Credit: @Goodideax. Builds on reduction `R2` by @Egor-971 (@Genbox, @minimumnz)
and the 512-bit-lane SIMD `reject3` propagation framework from
`proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_R2_H4_R1_H2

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

private def rootR_0 : Nat := 0x2001020000000000000000000000000
private def rootB_0 : Nat := 0x2000000000000000000000001ffe00a280000000000000000000000
private def rootR_1 : Nat := 0x102001000080000000000000000000000
private def rootB_1 : Nat := 0x2000000000000000000000005ffe000000000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 101 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 99 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_1 : ∀ x : Fin 218, Bit rootR_1 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 91 ∨ x.val = 128 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_1 : ∀ x : Fin 218, Bit rootB_1 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem m0_sub_0 : ClosedState 218 (0x100002001020000088000000000000000000, 0x2000000000000000000010001ffe00a280000000000000000000000) :=
  (br 74
   (chk 7 4 3 2 6 12 (p512 [
  0xb37abc6a8d581a0a4148291ad54b642415a307057c24f59aa4e818fd6885cb548d306a590c3c7da0e8f884a52fd12140a4af52347ea12a5439574cc772ce4f17,
  0x47cfd03c4e9823d94b9ba3e81a1c345255c9224954b27047204496433333e4e10559a6afb8f90b3f4f
   ]) (by decide +kernel))
   (chk 9 4 3 2 6 18 (p512 [
  0x124a7ea16a5438792663891a1e48d2955e5f0d552966a6a632715b9995e877a82e49d2cd0293852ab49d84b542b4a92e5aa2bc7dc8d3146896b554952bd64317,
  0x942134d42d726090997a944294a91c5894a964f61297a62795795f4bca50716a88144ccc9e92f8e897c764a939388d4d48495e354859e90997974a58b9275aa8,
  0x159788ac0c52a2b359e88ebf4a568838a5a549722b52d2149d1fe124962ad51154966a60d5285a947d8d58aa36430f2d6918fd928b7e9d4a214a548884b54fd4,
  0x4146aa165493349d092b602a51aa850e22bcb92960a56a74a09aa8a94a454d593a628d9092708752a0b1d4cc4055a82c95a3071094c66a7e8b9818f526f352a5,
  0xc4ed04d18293b133615af033eca0accd19e837b54d721437ab4938d557a34379ae8a9aaa590c7c0dab92b4af6a8d557c56a123562a52cf6068295212624e4a3f,
  0x950527828b92b4a917256a5f2b213354864a3545e5aa34ab45c90260a94295272748d5c9530542c91bf59f3706bcce024cd272ae4cd3b95a4e59abc81a2a80b5,
  0x5e065495e5346b94a578d724ca5c7c16565ac8d2042e90292ccc49ad6a1b3c34d3ad708d6a93a6ba96422e5292562f68c9c252a09e4877ea5e7a8a5908559730,
  0x909ae2e4af4ae4aa51164093a2b6126aa3a98cd435e1298c8e961af092deafa46ab9aef51af1d24ad1082bd5095c9254e9aa9dc8666cf24a50c92a1250ca582b,
  0x2b42bd3a569013ed6999884ae62a554a596cd4829532754a2cd0a56c8492905476129c8a590cac458d7256
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_1 : ClosedState 218 (0x8002001020000088000000000000000000, 0x2000000000000000000100001ffe00a280000000000000000000000) :=
  (br 143
   (chk 8 3 2 2 5 14 (p512 [
  0xd1f68d172a9222d152c842b5f69293b2bd66819276887ea527d956af7c9a34cc3f49d5c95f3b8288d19a56aae2a4dcad08d66aee83abc4d4af92a6668c9e2295,
  0x28ab1f4559a2b966a445689d829f22b61634468c9ccdb793b23460c14cd9ba9449cd5829314ed5e15ea91fcf913a8588e57c4457a359a2bc92932cd4c53b8a8a,
  0x9a5f19a3c87cb3716414cd55abc6695e3ec66b440e3e5129f8cd4fc5f2be0e2e4218de6f3b22a22a5ac3357a64fb2e66a3f5050c182a4ab96893d81c9c2bdaa4,
  0x1051aa4563a2ce0a3c93f62c569130b235
   ]) (by decide +kernel))
   (chk 9 5 2 2 6 18 (p512 [
  0x9c9cc5abd521ea7d244a91ea62dab668f548866a06d524c66ca55a54c9cfe274355f2adabc4a91d7a9aa34493828af459278aae4528952e5ea888578aab51b07,
  0xa3051052b4f5939053d55e354512862b21548b35dc912227aa3a3d5564247d455036a84859a48cdd67273fc945993a1f72149a664ccad6895b4152f26633a5a4,
  0x93c5472578b31f6ab40caf8a6818fb55a878b0ad558a54aa5a4ec9c4cc572aece42e2e59abdfa1a3632162ba6aaf15ead19a1562babd278aa3b2f17250a067a9,
  0x9176a840bd51a9513246c842b8d59e87aaad29908ab2e52b152de8596d245159a952688f590a964efb0369427919d2566a59c257207929573274093548466c44,
  0x4f52ac3d40f9bced2a17ca0a6b434fcc5c5d37172529533b908bbc5c55a669ebd454cee2a2b4205357acbc428ea4bdea17c9145daa7903f5594be17351fd0256,
  0xc9024ed05154151617481172454dd562434124457aac9d4c8354e491bf482c746f68a34569561f2ad45c6a8f58b8fd96a233d3c8a94dc57c5c5992d9db565e4c,
  0x68d5102af1aaad669513460a58d3b116ad2be42a913a475213341f66e9d5695228727245567f15a2e4ad378af204b999890adaad3169ea86b94de2e173414e85,
  0x628e849d5a9e92a6b1dc578be59077569833138aac26253579825c8af2b4b92f8593ba7456967265735ac85a670310252b452193845aaab92444abf50b9dcdc9,
  0x3ea5ead4f49125452bf4b326a82a3a14b271aa5297c7712a2554a334a52550247475fa090c2490c5c8ba1b54e2b91aa4aa
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_2 : ClosedState 218 (0x2001020000088000000000000000000, 0x2000000000000000000108001ffe00a280000000000000000000000) :=
  (br 139
   (br 147
    (chk 7 4 2 2 4 18 (p512 [
  0x652c2960284a627dc8d1d5c8fb3f4cd1f47da46b3284a940896a827dbd4173939ebf4ad0730925b1d4e8b32b51d92a4c669725296f22b2334e0234c69a4e4b11,
  0x9a1681266a52623f48d4087d27aa4d9cb3dbe465ad0b4c65af513d9f8b5cfe16fb10b5998298ab2345a61fa85dbe5b2b1f654a5a6989aa3aab3ec52cb617251f,
  0x2bc8c8e94906b526de97975124d4a169efea1ccca4c2c48e666
    ]) (by decide +kernel))
    (chk 9 5 2 2 5 18 (p512 [
  0xd0a610d16858378fb2d4d4b3c8c9ad0e669f9f6af172558b92bc5c93a532e8b92bc9d52a1dea484b925a6b3343365a69abc4dd6b26a7a93b2d2e94a69a1e3a8d,
  0x7afd336024f4953ecc17c8b920e80b352d88834e02d52552908b52df62231f91ae4a0b362a2bc5c95f01222247334b55ecd26a295a6485f64f51196c56623eca,
  0x7d9fa389a63e5318fa555e1f6ad0ad2bc3aaae522b4af4e9725d202225fa3edea14d728109bc1cad1c88e69a950f0b19a1f73d3355e48d2d296fb438ab3eca52,
  0x14d0720e8faa688cb496aad9a34cfb1f683d04839f688cb4a099a96c7c809f2a190aa48e92d669fa17cb30ee4c52596b34791078aa4a424fb34d4b2123a8aa0c,
  0x5c7caf9283eccdea8120213b3d8f95aa57e828942ad35480cd43a8b92e81f4f66a50c2b2b54afd358711238f8ab8aa4a83abc69cc50915e1732380b3622871f2,
  0x294292b363eaf1ea91a9652df6206f512a6aabe6a1256aabda62027adbd7f0b92bcba1cccc8e945969f6919231759b1f17225345919424765a2e60247df6206c,
  0x79419565f1dda64cc8342415b344308699a542b9560ad9a5f202777e9014b4fb1f743ad880a22d31fa2224abf46ac5450da7213c911a08529ab3d96d151d27aa,
  0xb90aeb7d2dfa22ce2792123887a972fd9ea5e6b12b15c4895aab91942cd2868e909305a648ca134c66c7c8e99b253edfb8b0b699a5a7d9330ab8aa43454242e8,
  0x7db4c6a8f5294
    ]) (by decide +kernel))
   )
   (br 143
    (chk 9 4 3 2 5 23 (p512 [
  0xe88b265ae49d3395a4268c151a1f4c12e4415724155f53173372de9bab54a15efd45433dfa8ac8c37861494fb57aad2720e345259383ea35274947157c152b11,
  0x566bc8d0712b21d724cc14918ea82cdd9a3ec959d41732795c145485685c946692b82c840e3053f55e4145d9ba3acf0a91fe0a91c1d3a3ec3ed731541c750a69,
  0xfb1fa5492b0514155a0b1d16f24646559f68d5c896abc586a6b95290515e0e4b56b3ec7dcd44492a495aeab2e45c9f6a593c544d5155c9a63f487485562bc7ca,
  0x202828f9415533391880c846095a294ad54ccd271019395e5b0709895b335ac809f27ec8c96cd469a0a549fa469bd2557925184b30c12a51a6692aaf55925504,
  0xd5e30429a57296b84492aaf2b556f91aa55c5791b332a695a521fd2b2a4b0af668d4d8f62c3f952949677d40c9c2bd52468c12e50b28a68c9f16a58288d2a457,
  0x99322752956abe4b0b19a828ab9595a4052f1231752b5cc159e4d4ab4ac49cd34b523296570557933504d19e8cd4148299b2518f82a66171d09999b054c51d42,
  0x735963e562e5a2414aa8b33546f2360a1bc819294aaf2bad71aecd15655cd7a2a632d80c841a6af40c599f467bec4e942998288295aaf7e8ad34c56a06cf2c66,
  0xb968c146985cd049982a023f44f52b5cc159f031039e97256905102528a556952fd678cd4bc9e952449670557c9492942608698fa5499a1bd1aaf1a6d7448509,
  0xcd15e5592a13b2ae66968fda28c193abc93b5d1235c3ed3a52942af2e67a1454f55f3335c1af494055f2d0a1579723e93533e0252c9e561327dc9d6611a4a9fa,
  0x294d55052f14a2568d2955e
    ]) (by decide +kernel))
    (br 136
     (chk 8 3 2 2 4 14 (p512 [
  0x58d6fd1fc91a563ea367e818345f6fd49429668bedfb37678d135c6baad23938ad495150575688115e5b0b48c710b96695a8d838d70d15cc9c2e64f074960a95,
  0xe4455724099a8d52c1c19f01959a2224b32e64a2e4a509d5cb3e6e27456cfa7d95ea92427183860cac83a4eb920f3d06f1f4fb5cb451b050fd49487559729089,
  0x486471d9bb3c5c9092e66233c4ca6687256cd8092b3f5a219aab2042ada696a16af33e4b271292042bc8d9a49ca910e751024ae46cd9293f4b62a1527d304ad2,
  0x528fe4751546cf4a9a472124acd1724547555cac4964259a569aa061f6b92cd0219a7555cdc45525568712a6460ff25296fd4e8a5405021fd0b0874f5f6fd13d,
  0x98ab4698b9
     ]) (by decide +kernel))
     (br 131
      (chk 9 3 2 2 5 18 (p512 [
  0xe92f91e5c0d291bd4d54e942939383e9f727858cd25522304d51aa711ad0e354871f46a93afb1aa6f1320f7276a91a94c8c35e42935693f1ea8a9ab2735d527f,
  0x8872e459c9c95a5b5f2b8264c1939014cd5525457c964259c140f96615e56406432d4e8b318f5060b2762d3b9bc2c95a7e48e7681881c8c695ac689ae348ba3,
  0x175215caa4ae9324259a4a494f5254c5a3499a4aa582857966284b396b35413ec5c8a97aa3466a1419cfa969822e5ea66a543d8b63a8c241572474f520d82a54,
  0xcb460d7257c163a4ac54bed058aa346a92b2ccba3c868ae60a257051af210d25c92790ab55220a7a9f64cd213ca2ab925e35ab51a20a8aae4f503ec9cf235a34,
  0xcd735aa43464e334d57c8c3b546aa752d808b92bd2b8286b57c4046a4eb543d6ae959f2cd2027c857569832d24e54bec2d8d649e56a0c16421eb5b1ad2715e56,
  0x68292b20af9455231124ea5a9186998837a738b48deb21202409728aa46d71f696a468acec6895e2526a8bb052e642568d74de468ac9e6613a33c9cae08c7ac9,
  0x5d0d5274baad1aea69592e4894acaf6aa2a2565c983213460b3326e35e429788148c2e63b014548
      ]) (by decide +kernel))
      (br 138
       (chk 7 3 2 1 4 12 (p512 [
  0xecf24298a6a678809f628c14416022a5217da35720c28d1b5052131d19a4a8fd3366a3d4fb91abd5634c829334d52b57967013edaa1f6d7425252027db554b27,
  0x1c8c95a472f0549bc617c91a82935199098e856985094d491bee7eab26a59e167a8fd2a53511b6f919423e52d1f28095e959e5216a9011ab2d2864d4775cc8e5,
  0x8d077a
       ]) (by decide +kernel))
       (br 133
        (chk 8 3 2 2 4 14 (p512 [
  0x49825c8d71ddf69d52c9c2d9093d656999f24ccfb424c59f63ed2bb7ca42cdfa4c55a7ac952a34d0e64c5b17252c0e0a97895414106b982cac6b90f334fd9f37,
  0xae67a044855e6783e91ca95cc945595f5c88d2a59e2de5f57cae0a1acaacbd6f20b2b1eb49095accc18295b2149892d9cd73ec95a127d9ea3ed723d4fb60a048,
  0x3bd8ca1cce5acf10e96a433f47494a6a4a6b2476424249966859bd4cd978cfcacacaae5a25acd4847da7e98931668b1cd64b2f27e97a1d5e3d52b679011012cd,
  0xb1c14fb125b1cb5091097a89d92b4c7a8f9204b95a64b3307b5795260a66495057d8
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 16 (p512 [
  0x28af558ad69c963b270878e9a62ccf52b4b93f454d3a2a573259b82b4fe5295260a74b90f591cce4e1169292b24ad793ae4bf90e4046bdcd319392b9fc8d9f03,
  0xb353446952cf29a536b2af19aa590cae0a2bccf3449f87eb5cad2be122fa6ac8c91cd543998d71ac7f15ecf4c9a30119a63e0a3d4d75784994b0567cac2ccd18,
  0x9ba64cf0fb494d3998fb494d31fdae494852959f090811c5665c9012474349460a9aa1a4b3357857c950167c8448509125255cb445c9564cd5e175611fd9e528,
  0x8532ac9accccf80a4aaf6a8834cc7aa0450dea9ea62af27a98b3e5233c4e8fb2ce5e1fccf4ee42f50d333e6b253353226aa9a524ea573333cb9529630a157966,
  0x254cde0a404234a95c95f0520b3713782882cde5b2b1aa9f8a2a6e5ccd4fd84899c84d14de0b238eb3c3366633493404a16b99e2acb933ca6688b94b467a6669,
  0xba5f2584c742e5f62e448b56460d191a1d3d7e89ba5a95c95233f4948fb1f5aa7ecfcfe12aaf1265166a8d1fca92562bd33388fe54c8c54c947e94b4d52548d7,
  0x92424083aa748113240c84e21d4813fbd496a46cd0d34cd3f95bf45c92a469532e4958ff219b9a657c144f4f51eb054965e9b9fa4bc3352f569421c4815ccac9,
  0x1fcf
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_3 : ClosedState 218 (0x2001020000080008000000000000000, 0x2000000000000000000000001ffe00a280008400000000000000000) :=
  (br 62
   (chk 9 5 3 3 6 16 (p512 [
  0xca0641537076aa0c5b4c58395235d5e598d726e0640c448d36bab4af0cd90a5650c1c2b606a77f90f2cca8a0a3161e7dc1c2467a27b0f2bd666712187a9daa6f,
  0xd3315262bd2140e23054e9272a44862a24ef54e95e5109a289054e9b43460a919422845710d5a0e24764c432755e2bd17077f8513e4cf2067c95cc52cc908997,
  0xff49a84a5905176067d9093f5734944248645936ad878ad6283944552424fd214953d441e4654a649f9a27524e4862268926fb34c90a0224f031384ad623ac9c,
  0x7fb4c2cc4e2bc67a0f030af83c8457be5aa40d2b345312143555a892522b577224af4ae4f07123958b12be86879b445a9ca97f9071630f16259b541b51514562,
  0x4918b349c9490a067fa2aad15a4a932f90bb1f87887acdf6d515a40e4a579f64863e1036b95e878b12be432321e57c453a1629bc7cf512a22515568a257c84d1,
  0xe2bd16fb08a4a85464268bd5fe20ef51053d64e7fc0cd10b190a4aad2bd3a2c427c84d10870359c3c498ba2cd0149489254999187fac49523881857a749990bd,
  0x123345feb125433e4e819fe40e6e223033fcaf24e469d1213453a2e8b17f95
   ]) (by decide +kernel))
   (br 67
    (chk 8 5 3 3 4 16 (p512 [
  0xf14259a05aa0da44ab4a74e9e44e88527495345626295e2adea809f64dc9d40cfb1fe4eac5aed313a4589b2029d8282b4cd315fe84a4b272bd56314d76992b11,
  0x14164ea78f903485010ad1094298b2723a9dfe2b4b3225a21fe57a42159a259c9df6ab142558b126431becab7f8ff15aa10b250c148966855ab445903829f6f,
  0x42ff1fe8faee0ad90a0e68962ff3564e4595c3f4cd2b4897f9233fcaf032125898a3152d254e22d85895ecd338b340caf3a86baccc52bdfa811422387e93640d,
  0x4051923e93885224c15694e16256c9da2214af254c11626aab6
    ]) (by decide +kernel))
    (br 147
     (chk 9 4 3 2 5 17 (p512 [
  0x8bf4579fe4984cabe6b054e8d108394eb31ac5627a75026a858a0497859a54ad94abc913554208509bfc59a5e58a44af558a902bab4a97f956690b14eabd06fb,
  0x4d60a047a95a9d8792b4644d92258d4413d614ddea2d69193d36214b1454d548c3c4d886244d71f55871244ff50a9c4a87a95e4aa64b1415fe0d1588eaf54045,
  0x4266a9093f4ae968fabd572521e8c8ad7f9073d53a21ead16681274f223ecd26c4ebfc8955819d5654c3d222247f95b071fa66a6c9150b4407d3a4d9fe588950,
  0xa4a42334ad30931455324d52b2ccb1828cd245350b1668fd2ccc52a4a6415328150883952589670f16254b5c29abd061e5874b49b26a3bc248fa2a9923e3bc84,
  0x3c6a35c85ea2b63f0f3c9371dd1f0ab7a95283a070f1ea314cd558c554c145698a44a74d7418811fe40c1c35c048490281a6a41e470515a35a3e83a571550a64,
  0xe2c60e808ff405560eb07948cd1056692a5340a84454ea40d21879354a55e1dc912be024c4c12bc578f85b0dc5747c35c9acbd5e58c144da064c456c0c3549d1,
  0x16257a74950f5356429ac3c879051218cb5c8ca1e94abd3a2bcb1405077fa0c9086e176324ad21287017f8f51852b57aac4895
     ]) (by decide +kernel))
     (br 83
      (chk 8 5 3 3 4 13 (p512 [
  0x11f2d51ea6aa3a55869cdcd59da04255ea6a98a7dbfc3fcd66992a3d4f29d488ab3147fa54222b14855a62895314b14093c4a81baad5a50e0a20f0562cbd370f,
  0x5422da6558ab48a763e12a6d4744a8f2589549150c0d0710a2146e53d3b1e47d8ef2140d3a27485409034842c6aa7ebd4d10b11dbec568ba7da0a6f13a797f8b,
  0x42c12c445a6e9d23a2b66a4746b85e561af0513701968d58a840b5e431f0952c5a63c836916d34e83d4b1245563cd448b7f89e953051fead09126d5682a1469a,
  0x10a4aa
      ]) (by decide +kernel))
      (br 155
       (chk 8 3 2 2 4 15 (p512 [
  0x29b4444d556956897f88b18a58bd40de9e7fb347aa327fa449f9127ca6e1e2629b1622c4a940858c153ad711656a62a0bfe3e142cd3d4355428790262a6e0f03,
  0x447c9361a2ad23c3e5e212919823fe9688ab4d59093512a58bf4d74863ed310927525244a2466862b29d44481589526295a22d09212c523298943117654f55a6,
  0x2c5423c8cd55d8c56a2c548b12b4b63151664d564f2b63ba862046f4d6c64593562cbd370f1294d55a13d848fd68a5aad2c5fe1f2b124a4898a7d9eb3d878ab3,
  0xd7455906854e490a0a58aa5ea204a92c459aad2224a83a221622bc95079e81de97251bd3c68a224b67a2a4562846f0fd2c4f25088ec6a5cec90bfd9a4ed25081,
  0x1aaff1ff070d55895afb1f62ad125898215a55
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 17 (p512 [
  0xc2b182933032a29f82bab481a75aed319a2e9434d5fe6893a26d0252cd18c95126e0f0f3c83b26c84c8c6b4bc429a319242819a20d70f4bc97b45eaff4ad5677,
  0xc50f09d87bd4d14048cb5c7dc1dfe20a3d53323132568d18cc3c4e8ff2756213b3f90923162812752ad7698611664193afb1321f2d530a2b0524a80912cd2120,
  0x4d915424409aaff62d5e19ab145a8430a127da423562a2bd153361e791621629b24543038399c878257073ee969f95787abc82c0d3a2b2af4fc48d3f57c1daa2,
  0x848d52ac689ae9e4f46f346322c56934468bd5017f8d340c2be0b8312a06ecd26e1ed11ae3e19ab11bcd34599e2cd211154863eab895355833461e45c1462922,
  0x3211528aa422a522668cd19a3e58aaf408af290453ed5e3d4af15ccd3ca742a4de49a4231458b35029b87837c3d1905754d42d705895aa1918b12b61e9b81c1c,
  0x78ff07a8c962d5216953cc149d08b455094edaa4e9232752b256ffa5a7e8309590919315024fc794e8a98abed5e20a4a8f2af3341d8a94899b3f23e426329eaa,
  0x74c134cb1082b355e58a84f248cff4fcc53f5f6811aa7f89d354c57d8953347cc8c62a4254a2a8cbfc3e65a8ca12811327fa464ac9489590a04268c68aa52d53,
  0xb11e8da448a24e55e2c53f404cd1f69516247cff829c4458aa6b20a2a95e6d41822c1435906991fefb3ca7430962314fd246cd50882abc95314c12a4d337857a,
  0x50b3469ab481a5491a862732b3ee974f08ea228fc85a6958a5b4e064247aa0a4653184c0cfb58850c0d52ff1167d8
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_4 : ClosedState 218 (0x2001020000080200000000000000000, 0x2000000000000000000000001ffe00a280008008000000000000000) :=
  (br 67
   (chk 9 4 3 2 5 16 (p512 [
  0x1d7213d8fbfd0756c8c485075c8d556923294ada28ea88c64a734d1a29c5885f5c8d5388b93e9e42054a6697233ca7928a5354b98ca84242a548d115ca360b03,
  0xe43c9021fe8d38cd60aaf04eadf174bd4e1fe9b9aa9b1c4d329c8eb048f9aaad2460ff29c7c9b5898256bf41acb17f8ae609025cc65423f447cff33cab9eb734,
  0x23508c511a7eb3c573fd177d88ba527c8cd45cf946c8c8a8572058a13d157ebee3e4e47fa8a8d0c2509f71714214b078aa4a45deb218c94311a52c6447d8a7eb,
  0xa0441df68bb56661aa20c5cff6984565e349828fb3c58c1c7fb4e0a13d11494d71825ca05291431726a8bb543562e7fb4e327913f41d727f917405071829999f,
  0xf66ccd726989d3546ba2e7cccd4e3fc7da3e91883db5171f71f48e671556a3448ca15c9ae838711f4812848ab559e234c111a7d89b2354a48c4f33622b91425c,
  0xe82893c1f55d4e406673d0a6289634f18a10285508d538c662e284fb7fb4c7f8cd3ec316027a9f715137545fe3ed9e83a3f2102a529ae41441d9e88c85178a85,
  0xb633210a55ca526acd4568b1408ae35dfaf90f98fa02838b94c4d78cc5c8a8fb6a982205ae14a40ae4d58b93347c9b839353f5ff3f0849f6812754e14aa73048,
  0x4149b3f41c4674d92d2
   ]) (by decide +kernel))
   (br 87
    (chk 8 3 2 2 5 17 (p512 [
  0x8dc6295df6235254a45cbec3095333879092122353d13e668f9e45bdaab11aa3d66692a3f218cc5c31a862190f11a530df1f65cae5ac466ba7dd8d2b45e0eff,
  0x82a46f51aa5c91d1b211ae98c666641420d528ca9452a7254a3420e0a91b344ce56334ad90ae63f070f96a909409fa2e4532de9987d2852152d332ba35079189,
  0x8d13cf21ec9966a04455aa356325488105f2e8f217468fb43c6299a82892c14792c4cd9489b43d09495aaf92e43d54582cac5081be0a813543559a56a85524c4,
  0x2972b0f937a572f47c142224df354460a414a13ca42b924229420d4a3ec149e424a94844f2e8
    ]) (by decide +kernel))
    (br 135
     (chk 9 5 2 2 5 17 (p512 [
  0xf23e54c1c5719c33d4a46c8447ccf9ba0f055c8b9484b114a2b98a2c5f23d582470475290a173054698b07182429ea6291aa7408b11f4853151e0f53ca9dfe9b,
  0x79a1a47171438ba6e90d5d26163193541f4a57aa0a294f58a8c12b50a7907d7a94a8d53bfc285f22b4c5244a58c93a53d1d3d47aab48aae51b07105378722c52,
  0x3d4fb18244952691ea7d2be0e6e5ac33a6260e0d6f2328aade38a4250cb99e82c7065727b6f419374f51af51aa0bf83a1bee2e1ea8ccd47da33211f63ecf522a,
  0x471245118cac448d4f275ea4645b52ab43d69e2963234a5e909191c562278f548471234f2b92fc5c298b92c4d6c194d1032a6c69d91c4d6125492133a7e818fd,
  0xa369fa2058aa53047d5087d294ad3c9152147abe50314aad46a9c20ca92b926698467066091a57252932b4f22742858b3ecd39e982908f2a714a3f5ea424aebd,
  0xc4c53388e8511fc1adf031ea5ca060ec563d4b1339a74f0b12b5ea2a4b13389310c8f3b1bcdc4e9aa2955a304b14a46e1f4690784898b6a91e5f0fa0f2384650,
  0xc534c6f0ae4e8b92745334cbf1f0a158a7650d1f90c642a66a7c88e414ad2e4b10fa2
     ]) (by decide +kernel))
     (br 139
      (chk 9 4 2 2 5 17 (p512 [
  0x2b04535fa4d46d569833d3c8d50857ea84692448fa22285313d58d20dff0315a489727a90733588c141c8d3d46ab4e5e424b11feb90be6b8d799bd483c964319,
  0xeb03317331034cd1f238aead3041faff354a556b4c3fd5a485722b5a6fb1fea73ca344c5723fcd74685697d4214244ddcd799899bf45ca666b835b5612ad1335,
  0x47dfe6bb4df68310335cd60fa819eaff2532f0fb14c2fc0ca77f8ae6b9ad5a66867484819f634bfd2f35c53cf55151f1fa7aa23033173391b357213aa5608839,
  0x1aa528817e9e52f11f24dfe92c85a6fb0588f31f5290953cd73e89f8da52ab5fe0be569826ba943f4be6b9f4298d53cae4819038fbfc7f9ad4218ad717c91c7c,
  0x82bc951f19a999a6262b92b6065f42646132d72a5011ae83cfc1a691a94854563f030793f54ac17fa846b8de508be294f92047ea6a791fe6f499538f86abfc91,
  0x4908991154863e49bfc9d6b9114749d354faad212c504eab4fab109d315ae6a8ad4be3b25266969a615c699226697daa29cb124a6bcb51e34cb14b50214ad75c,
  0x22
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 20 (p512 [
  0x7ccd19e469b35c445154867efb468c52f6629ea4eccd7c87d336429b828d54c482b453b2a4d7266a5a4213c6715cbe2c3214d8a158c0e3222aa915154a4dff07,
  0x3e29ea135c0c9e98258a12699a27d8fd172a0c0e3e284fb444d349cdc5291aa77f99c4545f4a66606799a6e46314cf9b86bccc56972a97d866abe628cf234fc5,
  0x95c1f48e4f69a4e6e294891f41623707d4aa12b49ba468d53bfca788d0cc5888f1033151e60a848d52a9c9b8f9211218f926b1090ae6033f038a0ab119b231be,
  0x4ad26242ad082a0d7234d2156c0e3e21468ac4a90b17ec7c8ca120ab5760c4f1727a95cd7358cd2c448d730529b418fc0c7d9af3f1fa212d7509f68887930eab,
  0xa9d6b8711b49ba845118279069dbc4f52a3c4d5fa908a54c492a833748e0656ca48295a9d1292760a56a354f1f12156a06218f540cd648434e3a9d99a35ab4b9,
  0x54cd2f48cb181845572fb4b67ecf08d4d89799ac527a90a6e4853709bbf428c65254854a6691b0581a7eb912b1accd7e9f21415cc0e0b29242699fa11ab934e0,
  0xd22a6688ac843ccfdf61e484a23374fc90bed0640cfb206793351a18292cde0ab9256294529e48d2128ab5e5e29c6bae453ac42e60a84bec584914dc8e6e1730,
  0x404fb1accd22a80a121028d26f038290335a9c4151909e8326c8c98aa71c48940b044865e26f4b3352199ab44751a418819ad211ea80a9d824855a9
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_5 : ClosedState 218 (0x2001020000080000000000000000000, 0x2000000000000000000000001ffe00a280008208000000000000000) :=
  (br 51
   (br 155
    (chk 9 6 3 3 5 19 (p512 [
  0xe4a158bfd4f03292688e28c84158a8c88cde334c529290c14f950868c9d3b314a719aa946890ae5364649b12920612a10b99393660a343e5427a8f28ca1e0707,
  0xa2c5ea959f4c1a3e3ea826f0d65353dc1c25fe46499ac6a7bd43d59b9391e4ea942ba6c315364a5351370593c7d0911f1712241706358142919ea9531628429,
  0x299365491a629f666304ab2cc20ac5929eacd37860d9a5742c23cae859a6b1033599521e4f55888c7a8b63591f3051a42da63e50950a1e2e2ef1f11a62bd5112,
  0x438a515cab24ab131455bfcb790e7fc5e7a14af53564227a58a2efd3163ed31625c96655905508a934ca63d4d30f59291aa524e811a7113e83c942469845093a,
  0x96f5767a15649942b141429ca92c5f26888e9e2c4912547921494b0454ae5364c4b3b05692c64e8bccc45d4e0f587a2eaca9582294529231722f254ad6242cff,
  0x2966fb13d5382f1f2424d67b19b1cec2d837a3a935c8a92c51e3fc6f5595729c82d6ca09fb6b0f24f8f8a5485358c855cd452ac44151252ae64a9b1f25494182,
  0x4b739a8b59f7352c66091f828d13ee13673279f5087aa3ac12c4cd1268face432711a42cde49d694f63e29ca92e460c7c60a4254bec5630453a340b9bc90a6a6,
  0xb3314fa8523a7f9355c95b4c64224562a926a90a5a5883f55d4d4b62ccb111d3e4a8fb348c9f60f2b323aa4b04a5689590d18fb05a711a668c1acdac5aece82a,
  0x13d4141b8ac82e4c4f1849a8c22acf53064e9225b64e72ff11a489ff63053bd5825998a0de55a548d488b1204ff3ec8d1fa6096279216469fa8fc154a2c6
    ]) (by decide +kernel))
    (br 129
     (chk 9 4 3 2 5 19 (p512 [
  0x91aa49c872e95c5299a628cd548f28150831863504fab927a30b051b07156ac8ab6681f4460a18a4abfc48aac24a95071051e4957fa05820713ca0a1bd3d666f,
  0x131722e55a0a0af098cbfd0ea119e2431933462bd4464f55c95253182618b92b404c53e88f11cab2550553a342e511938be4d88caccb11223a94a2952384a2ab,
  0x7e8a553a0b1f7f83cc245f05f8b8667f98a49d52530aa69a9d0247c589e49112b48ae42e9665c95c81172ff3e840972a535469a4634ca614a4a9ab3d48632305,
  0xc147fb4cfa7912a22e852e48923d4a4549385d1ecd6354f33d4888f2e43ca44be2e423d4b17848531125588991c5d096693629c42ac5211a648cf42e64655853,
  0x6a51629b14ab91d44a9625cb344d0d55c94a2e4c12946e43974c211c771ac8fa627a9844a90a295624ea9c44c25fe42d1123c2b9626b18c9b222528ba7f9255c,
  0xd8864661653d3e1227a88c64f51220ccc542881214914ea9c4a93b097faac34c3894f2661aceea793b0f34e4e1c50e458b85f25469a9438a7442a6d4e2545896,
  0x3a444a61e7f87d58aa43d96699aae06b2ea472717c918ba870cd809ea244be16c6b43a04359823049548d0a46522618b80e536850f542a4443dea9d5393f0d60,
  0x47c5714a53a042054e2548714b1f4ad255898a8507eac458c652a4
     ]) (by decide +kernel))
     (br 70
      (chk 9 4 2 2 5 19 (p512 [
  0x62aca130858d2729937231f22f91cfa11f45eae21a0f232827fa0f05378f51525c8f53fca92e6827d2b64851223a82d5d118fa0ed10ab42d5e505215cc5e1ecd,
  0x197fc3c7ea2e909f2d36087da2eb9133257070c7175c8ab304632e94aaf34c8f1174863e284ae4848cc3cd3608af34cf2ff8aa544a942838ee5ed274b4a116ca,
  0xa086f9ac148288fb54712ac819cbe467a464ce0e14b27185ea184f57cc843edfa308959ff399ea4249d2b4860b11579193e47fa4e30c147dbf49894a414fd5c9,
  0x2862e2acd5295f2156d53ed2d4749d20e7cbd6421c4a11f452be4299573582921243173ec284a62dbfda6871174c52b1450ae2f3d22e7dc9c204ff52bd4a7a4e,
  0x63792631ae42be2a538c2c506157a1e7aaaca29f4bb0520a7d8813ec7dbfd4a18a315ea3d4153a0fab929cab18522242d14c5193ed17549ac2862a55d1f4ccab,
  0xa9f2af1827c8c29593ac529840abc60b442855e6f2d8c12e45c95eff558a515efb0b91a4a5579a6304c2429bcd11727d29c205824eaacf2284938ee7a8c6af1f,
  0xca9450972d50614555ef52165390242aac3d4d526a33578c26090a2ac7115cf523cd50de3eae62a0cf7a89b18cab8a8c2af30642791821bd5e5c8b934c548c29,
  0x579264e91e5
      ]) (by decide +kernel))
      (br 102
       (chk 8 5 2 2 4 14 (p512 [
  0x85564950749e530b50895112fd0fa9b129878c2509563ec2c18dea208b385912573c85720a43c83a2e2b7fa2426c5742cf255a54424fd5091f55e0a55a04deaf,
  0x628f91d722acb94d9e44d85526ca95098b072162e4ab2ce3e2ac1bc962e15262ae4a52ce0e6f20a1b4814a8f64d8ee1aa2c5fe224ba7d1ec8483b1ecfa811091,
  0xfa314912152d4264e4145c9f452a2a828d696c9e3ea12923e91e3d4b7b464a8f85592afd18c3ea744e8ab4a5fa85c9431a168a93593c7d661dc893d49309592a,
  0x9d244811224785d3f5031742445d2247927244a940c942a49d68c7c4e88f848c52564a8fa14549
       ]) (by decide +kernel))
       (br 78
        (chk 6 4 2 2 4 11 (p512 [
  0x521574389354ae4f051197e95e2149113c428b23bac4af318af11e49ac51126b0538c3c13c299a64e4a89993d224147aac44ab15fe548ff428810a6955790eab,
  0xa54d
        ]) (by decide +kernel))
        (br 62
         (chk 8 4 2 1 4 15 (p512 [
  0x9abd72359e4528ba31459bec0adfaa14a8b93e4a7cac62a1707828f52e45ca1e2245cc3e0e53c1552216a129cd3488316c69dacd0a1c45798c57c2cd326cf26f,
  0x4a9526c3da0652404224138ba571f7f81d5fa954886a9fe3fda6b142952a10b323e524d82ec3c1c8579631f10d4a514ba6315e9b6a8b118c8915ca710dfe2025,
  0x2948fbfc8108f3fe0a90aa43fd62850953163e18c9b162916a8b118aa92bd021feb1428f94791c828f94950726c876a90b1ec3dc9d0248c2e9
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0xe942b12a5fe3d4c12a40b38b9f2f558a449b55840a449b629053fc7fa523c90e50a9495136559fe3fd0e54b144ad1f34502355224c50e1c4871fad17fac5a685,
  0x726d9085793647c1440b4c6b2c54a2530723b1f08157cacff08f3e4a51ff4d3692729e5b3562aa45883196660a854a4d8ae1f6484b150912a5245aa475052547,
  0x529aa304b934436a664f173157e8f526a4418c7e8db2717255c54ea0d2fd18cae03c9b30811a6cab16c9aaf0c22d915185423fd82d34a9e47a8af3e60a2e4579,
  0x9a66d489bc369fa808fd5084134caf2aa2be4e30a8501225fe3f49b5c8fd1c4309663887b34c5b40936af1a6ad8589b45d55a45aa09a36ae49b232318e24dbfc,
  0x28187841e0a42434d2b17087077fa244a89695659a0e9520f059c84a8f4c28157889102559731729c5c8c2538345c8c2558472255e699748a91222e839d48987,
  0xd09a9a30f9387b4d90e2bcd321e2e10c7b34dfefd212255352125d5785ca54b187b5522414711f68ba049b60aac12aff5291217250a52950d28911d5c9d43fe7,
  0xaa628e26b4887b15c16daa5c90940abc5c887bf5aa910b93d90e1031f5786b29cd548bfd2aa10c27d88a2e9fe1aa752c4951b50e3d87b184954093d2ce9e9746,
  0x47c565b488fd21c49c5630a4421abd02478f50533054a8b9a248c7c1d54a937fa543a9124381d66a30b145d294414758fa249b24e1ea055e0b92684d1c67aaf1,
  0x515023aa9411f52bfd1258abc910e2354892962e2c5fe870ee43d1f45c
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 70
    (br 140
     (chk 7 3 2 2 4 12 (p512 [
  0xb0f1fe283056b90e1ae93cce563f4628c27d942444fba5a1c99cbc54a6af51fa6aa5ea5a562e21e6f16f47cf57dc9c188d58aa030724ea29ea9aa5a54c5e42af,
  0x15652b04569aa6292a23ac13167a3564317152569bc5c95a609354565e3446a9ea97cdc60c5cf21bcd1838f52149d3064222efd4552
     ]) (by decide +kernel))
     (br 129
      (chk 6 3 2 2 3 13 (p512 [
  0x19e8f597837ab4a5609e4264c162c1414ef5445013c91560a0b2103b9aead3ca5480a1c315012862e0ee9d08745e3ec15584c9824289279568812b4de5496cb9,
  0x15af53e46b83fcc63
      ]) (by decide +kernel))
      (br 135
       (chk 8 5 3 3 5 17 (p512 [
  0x3433a0a6c23a442bb4e6f1f07715cf22758a8292aa713a1f628e14d55c98a2155a173275488aa22cd15220aa91dd4b335aaf92a2938f57d9332109954a755f07,
  0xad4296cab24cf215aa513a5724e315fe47358ff0ff2acee42e4eaf15ed34abec8a88f4451d19a88c15321a705334fd6883e9330519a35533159085c94b271323,
  0xa32714a628678deb915242ab4b73715a5483b8de40b34b9a6b2f2b63cc843ba555f170a95689d215ea9685793b272149d95ef9978571173046949e2a294af308,
  0x2bcad1355cccc11d5e1e55a54a6490922408a9699f44c8fa8a90b5495f2a64215cad2a50b69d5c9c99ad11a6578af4c457b3e6a244cf295
       ]) (by decide +kernel))
       (br 87
        (br 136
         (chk 7 3 2 2 4 14 (p512 [
  0x4a3f6722af941c8fc5df623e7da0e94a571718af92568191a549188fa76ff2e5234accd41ca58aa5a8ec843f63e99a4e24f33202990f2a68e27d9591f4ce4305,
  0x8bb14b91529592b8b91793c8d071412ac771f59a29455b34559fe83cf62a7911f7d869c553d334fb19b1f41e2e18b1700cfb7ca1c439ae4c89
         ]) (by decide +kernel))
         (chk 9 3 2 2 5 18 (p512 [
  0x5fe4cc9d52c144ee0a0df055c9aa3ec99559a7158f8d521c9d14a6aa6266c8c516831f41c47e632d17252bec2d8ae5bd5b4cc66a76464c54150cfb55bd62f21,
  0x52c5666fb20a455f695c2e4e24733052a467d96d2b99c9c24ed52e6669b091b3666679051ab152eaa48284dc151d4093b0b838d520e66be44384182e54d0f073,
  0x47d6f9194b2b3fc23e9196c6d6bcd60a6f12f7d8d30bc55e469595dfe48d0b1053eecf2f0613d5327dbfd0e1352962a8eccccf20ab5a827f9018abd45352326a,
  0xd338bc8d9a0b638b550b1fe6ba1683c543fe2a66bd466bf4ba22e83c7c571aa2031735e2a7eb4cf252c2e62a7a9fa9522f2f23e2b94c368c2837d88fa0f23294,
  0x4838a598ccc2e6462b4ba1dccd41dfe52c541c42b1f269c54cd8f8777dbf42b8839195640bd52b171076a883bfcb98a896b5dfa34c71205ea41d012028385716,
  0x59351a6c195d1f8a9359989d3ed4b0107d28b1f3ecff9ebf4698ba52be48aa030713a9e8cd55a5e49df6f5438ada0e7d8bc47cc24e8c61fcf45b42d0634d0b2b,
  0x3e55be50e12b1542c2994a409ff050816ba0e43be4a941bec3e5f64cd0b24e5b3c8862994140481668d302b8c27d91b342ba3e454fd69a16793187f97255bec8,
  0x2b21dfe9922a072d52760219b0b7a88711547d0f013d5fe404f5142449ea5d82cd48295b3fc9a95e2a2048296e1647c14c5b4cd018fc5415cff2d93229a47272,
  0x93a0c69a1687202858fd918a0a54799686aa2a7ea032334df218c508c6cd5491d48c79294ff083408f252be60a7d20e7c87c90f01257071564ec164633447e4f,
  0x1070da559aa
         ]) (by decide +kernel))
        )
        (chk 7 5 2 2 4 11 (p512 [
  0xa2945594a7fab4f24fc53d0a48983013ed0e0f2ad29487908569566a9f2794ac5c1aec129e0a44460c1496cbc9a98a60c567a0539e55b15416420de539e52b1f,
  0x82a9c85a14911f6c1156ad10ea28f2549831518256c44828d1528218af152155a10a56a64fb6292f54bfc7da6
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 140
     (br 144
      (chk 8 3 2 2 4 15 (p512 [
  0xd4f4ad10914c6f6a902b3213351eb174a893c244085894a5393a723ed5287bd46a893bed0f7aa13250d34ad4193aae848404b393bed25278fb5487983c153aaf,
  0xa62b0f07f9338a9530715a2e8ef1725a588ba9ea05aa20505514890da27a0b010d52062e6bcd54a4f4b12b64f5aa40a952d14a448ae5cab4569aa96bd50e1aa6,
  0x8ba54f2294ad548a514f054052d2b452ac53ad314a254b96a86a94a794b55d0a556a1498962a91aa588b13497216cd352a75ea0b6ad14e5c91ea510ad51a656a,
  0x429bc428ad13b012cd4a305020c56216259982274f309184599be0a24e7fc5d562ccad14ac1508b12b5525b0f55295a1628bb5445dfe408ff45e6aa514e3ba4e,
  0x204ab0ab539e4304b1418c1558ab56a146a905356124154e404a69d14a828ff
      ]) (by decide +kernel))
      (br 158
       (chk 9 3 2 2 5 16 (p512 [
  0x29098b9ab378188b99e23da6a52049ba2eaec44d58791f12f6bb4d0f0b98e9aa87c5e661af3355c8790943e2e6bd2d5e2e4c1214d30c52bdfe5ca9453b562b35,
  0xd9054555b92881848b324e2fc8c892124252d574875b27296c7c52923295fa8e86f6acce2eaf20a4158a5694f24a6adbc92adf5d212afd5c6ba0b232831f20a9,
  0x9cabb1114f158fb4ca6a9268a7614b1729cd17f8ff18b1d25a2862eaea948e9438bb4e121fea6c0e2a274911e54329a5c87fa558a92c5c52a4b5d88c3c878817,
  0x9098b9aaa19b96c3f6465291d569371bc93a6ea1a02d7819292de2b526ff2661fea58ea5a62c246ac042a8ff62a6292c462e156569af173444da86a092768c14,
  0x50a6f24a8aa44829424cd173c95623c7721c409ab0735d0a285222c450a45fe2c4ab102b59fe3c9570910e289aa8094d3a212830deff41c7ea1292c5c82b54ae,
  0x11f103092ac2ad4e79162558b1204ab1e6122ad4e1ae8fc5d0129a74529363688726cd5558713fe0a48cff4a8ab40a143c90525
       ]) (by decide +kernel))
       (br 87
        (chk 7 3 2 2 4 12 (p512 [
  0x3285aa2a440a0ca11ab4b5889120455bd46a93a48912792c65e2134b162574bc34e5f0b47c56cee4be3e83ccd0e16687b5453d3597bd493a1e99963113f52b17,
  0x9d6b24ea53fe12111309af4b47c30a3f059992f52c99a0467969454cfa5c9e4b2b23a4086d4249d828d715a8ed0456dfe8794f4acd7978d73fe0b09abcd456d3,
  0x10943cfb5bd5b14a949ab2f1ae83c14246d74
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 16 (p512 [
  0xa8ab45e6ef54543fd378e885629aa7aa2ad39794f1fe3fe96295ab031a65387f96ca7a5cd44d9117ea6a52b447f86b4cc572d85714a60bfd27588f597c5d2b0f,
  0xa2206a5a5d242b54a489721ecab20c3fd060d2832aeea5b7a8ff1fe4e982a52443554a48a62d38487549d255d62317588509fe48c74d50f29d12752956379fe9,
  0x50a4a3f4f51eb252856293c5d2b030b9244a54c4a77e8a78a85690afd454d524a2b62e2ce929aa2aa52d892c9c52b4c49eba548c199871284ad53c0c53cff819,
  0x4d3589091e4ab34ca782a742c5a634ca53d53a911a6998ae508b616cd310222a85621fef51fea13560a8543853c7cff11250c2437a0e67b543fc873549e698fd,
  0x485488528625b15a4522292b4cab063538204b1228ef09418a755c146a8d5849a62b54e794e87110620d4a615554ccad3cb04528ab3f4795697208b17424ab1e,
  0x23fcb914ab154883106a51171a4d756a0a0ae40a0d62d33c8a5204d51ea4783190647a84ad52856a0c8f3067134ac4529ae20dea1fe55bd58235d6705428812c,
  0x2511223255889323aa6df53597c5c26ca53154e14b17136a72448ba2282ccc9ccb56297847a9453cd62a22e53bf5054a89b29533182d193c7c5086f20d4a2956,
  0x56a4d6f7e91d9382b5ae1567791a765766f0910a54c566aff03494afd3555a212a7b14ff4389a9ab094952a54452c744090e3ca84913ec7f9ae9891d4b54248c,
  0x48c3ba7499a128123c29c9382c9c9296184aa69ccbc3191f371f6424fb97a0a20a88a9d822255b3523a4dc
        ]) (by decide +kernel))
       )
      )
     )
     (br 87
      (br 55
       (chk 9 4 2 2 6 17 (p512 [
  0xd4c595ccc668fa1b4cd1124bd9b2118aa2cb5030b83897b5d570c53e60e90ccc97dbc9d9155be5e4b4b94560e87c2c186ba8a861456424850f2cd1583c7d2b05,
  0xfa514b99ac2e5e4552d089456c6cd8f8fd5288acbc7d8cd9abfc90c3d2b0406aed797c2c7ccccee354b34ac3ed5287c84669aaa2861354b91ea309125ca6e423,
  0xc2294f94494b334990812d972318cd204b98fb5c3ee17073a9172ad0f34c770cc1d499608da254a135d023e5125b2b9e4102c5959f6918808532cede570b3486,
  0xa0f2d0ab66a2b0b0cd858e2a14ac8441d321ae951f4d541c9e45d3522e1b85f01aac3ba0f0f66840d3456cd48fa0ed51e8cd0a569a165ca54878b3859aa69a04,
  0x7155142ae224266b256688143cab0d35699a5720e4099a8bccdea334a108669bfd4a22aa122eab28296a0e4f0c221975aa34c6b899698a48b9ae34d0f4d91f9a,
  0xb9fe839731522b0f8f91741c8fa5a999024cd1f7e8ff204e23e616fb1179fa52aa8d745d417e866c5cfd96aae229526a5c8a4aaa50bfcb98aa4a142d723ea0a4,
  0x561425b4ce2f0f2b9331855d454cd19a59a5634e2a34e4b2f081a08fb978d32adf29299a35d43170929de2f0f133455f7078591726a4dcb44b4a18b9fe66bf46,
  0x16d4241c4342d17879ec50a6502cd05c903096ba1e3e4778ba0e142752e45ca5f091f70726a83c3c10cf56ba0f1799897c8c1e943150ee205427dc5c8b942ff1,
  0x4cca4508eeff2ac83b5442d423d40fc1cff0a635c7b36aaca14184dc3c993e90743cb9448d71430715650c9450c0487a248b8ee
       ]) (by decide +kernel))
       (br 144
        (chk 9 5 3 3 5 17 (p512 [
  0x20ee534e43d5f629849cd7a69ea67a74a58293c559421370584b340f2d34153a6690525556205aa9905cc9d0f4192735c817d932a921e809a6a0a2250c5e6b25,
  0x54259b0b10f415063baa41e49582a1e9b4092730666d64a92642133f6692a7a9f281558a91415cc3c26d2a6bc144e85526e0a8a9e48294aadb4c829128aaae2,
  0x85c25114149ea2e849f64750593c05569d13a6a9ea4a884b54f95690b1ead3154a9454f9b5843a2ed32a47d8874245320e0a87a754a6b4a51e4a129a5c93a08f,
  0x24f1f80a168880717c7934df60c7274cc3ee4e7fa0cd30b14190eb91a61af4d48df641cb93eca933667010aa7aa7695829073d484b34fb1e61e1f7171530f1ea,
  0x63eff09925491cc59a35cf93fd0f0959399b0913393a2a6686d54c5dea124d58087a9b4897d84ac1501202d52925d27b110ba21d9a4152b158faac12727c7479,
  0x69b54249c6d2644b5ea82a54a53ca043d5aa569091ea43ad8d312a3195c9b3c8d343d6f4191710e7d95d2b41d420a550d8c255f641c14138aed31a71708782cb,
  0xec5ca0a790aed37aca48b83d4fb333ec7aa027d94a5352b272667d8694ac7e0a41c38a170945cfb87854a1ef514b1d24ed520b1f1ab016986a9c4294f65b1536,
  0x14ada6133233d5078b90141d154163e59c7949c54c1c4cc7c41c5e1ed50aaab5f6267052b456bec82cad7252899a132720c41aa5aa34d411a71712afb8f9073,
  0x50b344a87d175063c9eb0520a50c748f9f63345d829053cc4441e4e969270ba41d4241c8e0a247
        ]) (by decide +kernel))
        (br 139
         (chk 9 4 2 2 6 18 (p512 [
  0xea4a66925879e469a4a15a799a98b4118a7ecb67a22b1f18a92a627db4c24a96a24816299a47df6ab4387ea0c92a627e925919f62b725264fb96aac92c3d2b11,
  0x2f254ee254af0b7d8d31fa8aa523f54a15d030b0b12951585a3b5b92829aac418f2b9156418dc5595e670f0cd31458bed0fad8cd19b0141e663f4cd8f82962a4,
  0x53eb643509254ac29e0c4369993156508873f13d7ea02d38f8989af0147c988838f877add7ca4a632715bafbd50799c8c2e61608a4cc2d560b70b418d325e1f5,
  0x173a793f5ce5f277d86099af534ca145415e9efb47c569eafd96cd4152fb10d09ad9673ec508772de0cae2a62bb4cab3ee3eff1560bd57adb060e34b0c65760c,
  0x33ebf462c04f97d8ab23af93ed2d14b0903afd50a046685d2058a405524553f7e9250a1265ae952132f03980a1c2190199a3f3d698b4a83594f4a91565cc54f5,
  0x2424f54c54b34d3b591f27e91f698f549cd3475094053aa523a548c5254c24c8fd4fc79ac91d47c999683bcac2250f016989fa4b0b15c21e7e69b068f8d32b88,
  0x7eaac631564e96f42e4ad313a558fd47d15419f2fb296668fd34daa349294ca1c7d9a6142873349908644a55563f57
         ]) (by decide +kernel))
         (br 67
          (chk 8 4 3 2 5 16 (p512 [
  0xa4d5293fe465ed270af632028a8aea53594f64f353e5f6115306661324a542fb4964eabcd46a99a8ebe60a0a620a8ad8d3393bed571235058a6a99a7dbe5571f,
  0xf54165e5289d1ed3252d154f456d648ac04a514c9999bec414fb84857298d54c99f259ac9c106fb85a4682883284c5355f3072124bd271ea6314caeff21659a6,
  0x4552342c1aa92a84fb9aa172f202919f6829054f46794c82a1699053559a62853282c0414259d3d3b828
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 19 (p512 [
  0x54142a4a53ebe5f63edfe2570512a41b543ea95232121545f1ecfa0da7b4ca048fbfd42132cd1ae8fa7e1fe6b8ef0595c9c20c5b82897bed05598cd7cc2cf307,
  0x83558ab26c636b8d32b85b2ac9993244501698835591ecf2b93c7c4a9726aa523e4959864a29652e6649d0ba9cac94a5a6abe4fa3d4b33e46a9661f878952b51,
  0xcd808929f44a8fa9292b4ecb60a48c6ad063d92aab8a8ab24ab13ec244c63d8531edf633ca5254cd4f43188f0f19a5992cd457e0a879f6b32663c88318c99698,
  0xd37ca7e9a9e49199a83ab92913241483928d52646a99e4ca9f25115ac952fb998fb85cd64f0f21e17844b4d2b2b87d93bfc2acfd968a09a69aa0cfd8883e556,
  0x45594533e567cc8ca5262809326acd62b2f152426526a81599a59ab654a7f254187dcd400f3f929f7335588abd47d94b4566b331ea4566a3195cf215c9d212ab,
  0xd52b4083ba054b2907b69ac62765a1327dcd64f258586698a9faacfb2df2733ca112b4d4a167844ccccf93c164656ccf19f2d4cc80a0b272ae2b9de3a4ac5735,
  0xb8cd1330507b559a72b2cc2ccbfcac9b418c6471a65785c9c4080b3ed014c66a1dc6326c99c9c94b3c96a064a1314c94a2949984a03351f6b3133052121dcacb,
  0x9ac159e244570a72b1eaaca027d9252acd7274a6514ab504d395a0c7b998b3c243cc04505014553d8283d3cbec699f725115559a6414f222ad311da2c16972b3,
  0xaaca59a7052f65bc829c479a59ee563e5351528a9dc88a5a05b018a6ad9dc7b10d572b12d92a03239fb5c66850a467934cc62526ac551d09b318f64250614b09,
  0x3b22a4466a1155899b33142669094560b352ce164751145441ccc1de66810f25722a54867c24fb418f7352ce462748580629
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 135
       (br 131
        (chk 7 3 2 1 4 13 (p512 [
  0xe2ba6cc513717e9e038a1256d652d4e8cd4152d54c9d06204a09224862b271225f50891214812828a95c773c8830f254942810b9679dc418da428cd5095d365b,
  0x18c5f1ed111ea1c57294a6e831728f94
        ]) (by decide +kernel))
        (br 143
         (chk 8 3 2 2 5 17 (p512 [
  0x791c3308530533b6a825710a4a98a911fa47b4c4d46f238af034d8fb445219dcdc9394a378ab4a5363549d18a4a90a1e4859486e9ba6c52a3a88a4482a3da6a7,
  0x58c511e94a951d245a71118a5c83cd8e4269d662ac8f69c54478ae2df4313a1e505444b3668533448144522444794154a5b242d3938153775b66685ac61e4c12,
  0xc1274558474a4573c8a9968912953a5b13a1f572305362cc30ae49b2d9a64a4b91724e8d1908dd4b050994e868b347b244f25
         ]) (by decide +kernel))
         (br 146
          (chk 9 4 2 2 5 20 (p512 [
  0xb271228a89129515858ae678ab23da62c44cca92462240aac2163ba44cf2a4572dae64e445214d449cfc15cb669a245b4b669a9441b3e6e2142448555b4d4e9b,
  0x315c9665894a4a96c4b4a52daa4449222cc7b23c9d244b6790914eb4c4e922244a7a6e334c599cc4b32d9a6ab888cd35490dac55973111aa3c972a52427ab4e2,
  0x20aa52053aa90a64acb42643d9134d2e9022b4b9529667915a628552a4f626a9bc2e6259aac4dc3d9e59a354a5488fd54a84b62c49091e55c249792a52bd5a61,
  0xb0b5496c58b4c7a966628573143e3150b8885b34e7a239bd3cb98f54169e5066e5383e90a41956f5a886795ca74e83143940f0e7ea0a10cad1dd172992a9d14d,
  0x25487a41ccc5310c6e3d5a6151858dcc50760ab58c2c6e252cd2b96c8eb4c152cd2dc462e274ab11714d4a849ead35388314c2b95d628a5414b1858571de6a13,
  0x1051e4ab2b6678cf2b88f2398b3721256c9aa4cab14d4e424a5206b13166ed31563d5a6c5aee56c3596c6319a98e2e2e0f24856262831a9509c5b4d4e5f0761a
          ]) (by decide +kernel))
          (chk 9 6 3 3 6 18 (p512 [
  0xa9a29088335a662b4b326685ae66a2e4b3408a92b4b334435c5c99a16a4973150d72152c9c548f2138a9314c123bfc448f23f5822c44eae47a98aff3495cb6fb,
  0xb1304f2a513af513a589aa919e91724ea762927276a71fe572522fa7e9aa4e8ba4c42952531ee5e4e452ab4a90937f91f159083c9222cd1e6a8be7711e2f91c7,
  0x2a5aa49ccf4eab449c4d99a832dac43594e5be4e9eaac3c98254a06b990cdc7f91198a92549f2688ff26b271627f9dc52a4f1726a93a9d2a355091f26892a29c,
  0xc745895659d055ccd19ac9c829621853f34527998811b532a92d939182528a52dc1531818b4cc53d0b1358ae4199356c1b9dd3da796e2e26c4e5a681a944c94a,
  0xc5c4e86b55ab6379052b44286917e6248aac448f23147d3ba7482a0655a3da6a71312b52a5483066a9593a3a4e44dab4cd314264f2335a2b1122214917c93d9a,
  0x52a444886598a42a4d53fd9a7716b5ed0ba7a86570de1acae3b9776a8b3478d52ad021c4631027715d3a0e2b17f89d18d0b529e47f8b1549821dc5515d3a832d,
  0xc8699f4a0a7299037b79a648d314ccd42aece819a648c84ae67b4914a598b3414a5b09a6d1a7c9cada860dd0655a9e37b5e60d0b1bcae3fcb9314a52ad1e3f4c,
  0x4e92269b445996f1ac57485322ccd368d0d5611c8f5cc2e4d59a859dbda2908415a26b4cd03486864bcb92cd35246e619ed11c4b32b5325b156425034855ad33,
  0xda5f3fd560ff52a14479ff15334f24142faaccf24697a1667d84ff4d96c4a84e90b2f56952908d30be47a6416cbe3b8d1485a616cd347d0d062429d26290b4c,
  0x852b4d5314a912a5595285d5c42952998ad698cd
          ]) (by decide +kernel))
         )
        )
       )
       (br 129
        (br 155
         (chk 8 4 2 2 4 14 (p512 [
  0xea42a18bc943362e7f9aa335f2136609e48524a5c8a69d182ac9fe91a673d82840a4e5c84293b2582b5cab132285fa93bfcb62b4b122e8323da71f0b92061307,
  0x999094f0534dfe3fc8594e114a7439fe4f8bbd4478cd2cc953160a5c885244a911ed350842c14a934e461e47eb4d3a444f913f7e93a53a1c275aed32d24fcd37,
  0xfd1fad309eb04de6693a0de95294ad334fd509a60b1848de5b34d1f2b13a5298a56891ac4c514ea52825b828a72ba304
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 18 (p512 [
  0xf499132ff3c99e494ab3047f8cd0b27085304993c95626661264b68718a2c4c1428b1315a6a714ea91ae2c4b9246791aed33e8c5162d74c8ab0c6d353a763f05,
  0x4c96cf2558a569a1c95860b4d5393847679fea77a89ea75530f291ae46990a18b4d4ec9c1ae2e4b32da764e50952cf9283e94292ac4b3125aea83290fab91321,
  0x53962ff514b9a78b95164e34c5b4e841a462d94a59b5ccf4bc598b34ca8652828c259e5486124652b5cf2559a648dfe1236b9feb1314d33ec9c1553a35cff212,
  0xa1c7f9fa98a027d0a644a9c21e03270ae4791729c989af1549d214763e2b6033d063538fa848ae97a4e80cac15e2e6b8a7479aa2b50993c95a683a8430521b78,
  0xaac569fa8f9527f8ff67d3f1fa4894a6ba527c8d580a6253cd792c5c679726bc9c35d364a8ff7ea4e56a1e4622b094051f216354ab3f63e808fd315231716280,
  0xf93f93a86fd2a49892548a3ed316662a625c866c9cfd314087b7d3cd69996dea2ccc54c4b929e4a18a4f2e63f238b850532379aca70abd052353e2e9394f1f7f,
  0xb5312826ac962e7fc9c568790af6929f238b840a551d2c54e0a93e856d05698bbfc8f29e2a2b6023564f1f13643a829385f245a60d64788ef5224589822396c9,
  0x8780d2c568ad4c62f210ad8aac4a7a7e2b6027a8a74051722f3191cf42c49d4f68a47a532b0fd6b8d715cd55898b2511d8bcbc4a8f52b642b783191ea79e8c52,
  0x50452bd501314476462b4
         ]) (by decide +kernel))
        )
        (br 143
         (chk 7 4 2 1 4 13 (p512 [
  0x892b053556240583210de9295253d6f7f8fa2c41a54348c9ec3bfc7fa9497c762e11242a6c7d29463538a5136419f6a08a913654ac4c190bfc3db5e4e29d1f15,
  0xbe9a90ad71a31d538c129a1ec8360cd46bcae4f0514a98a72294a0d663a4ce4a09d4ac7d939fac53460a4cc56925416675d4e67b111fe4cd2d4ad8b0113a6a86,
  0x52a5535ac858a7b235ed537fc5c3462e53c74559624289d0
         ]) (by decide +kernel))
         (chk 9 4 2 1 5 18 (p512 [
  0x1958c52949d1424c44eb44a158cac2855b011f2296c54f602589a29ba1e3a274568fd2a442ab488ac556295014eb5c56a2a52891296232704994ab17ec764b17,
  0x5e58aa62a444f91aa888a72b5fafb3443555b0116f24c58a14c57f880b5d57159e92d06320c877ea627fbecd19b84298a979622faac2858a810f29d12301122d,
  0x16a84cc05111f660bf424602d59a8275fa88bee5a29e2c6927910e4d529a4a143fd5a182ab438ad90c04949fe5283fd297dac4c54050a3ed112958296cc450a,
  0x8d54049eced3f4beae354f59b84cbd5012223bb04b121d6c15aa97da027a982152fb404f50572788288b04da40480c15114ea4e42ff09521df63f43c94e55923,
  0x44a94a54a0b351f65690554915588f5153051e48aac46f27152588a922ab1939dc445f67acdd264144e983344f254ab4b12b83cab4c120a9d22a13b592a65e91,
  0x3957054053b210c548843aacc12b50a215622b4f22a4c12c43196297cad1d1090d4fb4aa5f358587d156ad122c588cdc3ed013451d25e4ee6a918ee43c56b644,
  0xc856c8d291f55318b1d23b3d05f5591f1597892aae7e15aab23e2242c5f09382a7484a0a8f13982a128115a479031193cac1254c9122bab47d294f22b5521625,
  0x3248d274288521d4e5484093aa76089d568a6bd460a630921298c8c8595a4ea0b2547452c565f3515a58a0a42c934e9051631d48d0229d054783b93aad414c13,
  0x4552f2468e892a54a92c5560deab2a51e2444ab04ab2a4c594be4ad1
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_6 : ClosedState 218 (0x80002001020000008800000000000000000, 0x2000000000000000000000001ffe00a280080000000000000000000) :=
  (br 70
   (chk 8 4 2 2 4 15 (p512 [
  0x8502398ee549747957b244a9a24c9aa7c94b4bd219384099a3c93aaf0cd2ae5a8aad43555e648d268a5490a2ab97a83c8a92565e90bd5118c8408b935bd63b0f,
  0x2612aa57acb4c226b7b10b7c8be66a02a57d8fb0f53556a52a047916a958cabc16481529aa3e8d557a9c404f5077258da88be55e991ea294b63985abe4fd1cc4,
  0xab05e3695268a32404d17c8a588ad43d87a912813e47cb54a55a82e92ab523a8aa
   ]) (by decide +kernel))
   (chk 9 4 2 2 5 19 (p512 [
  0xf2632112a408fb24289cb49d549faaf16a324a953502378f652a9dea2d42e4af2fa945c857cd5564945d127929eaa952cbc528d64e8a5354af80cf4a5c4e3b19,
  0x6755ae464a9a911ee928c980a22a593a624b4579662cd92a0bf6262143f5722cd3ad5121a6a8a26a711ce5ab51aa356164b4fd23a9612254a90b32a471bba632,
  0x7b1ea1c9524eb24669527a8a395cf7a5aac4e956fd08b7e87a9ed52a55785a92a7e97b37956c913a59a6457a954f1310b5293d112fd1fb115787dbf4b50f61ee,
  0x952f524e2a5eb1510259c245aa3a6a9f284c845c96649cfb55877648b93254a95878b3504b543def0b0c933566529721f4b95f4a517d6a3d48b16a54828a05ea,
  0xe7ba4eb3878649aab32954e2046abdccd21e669f6a506eab03952a827d9569557bf47aa7e39a661ccf23e4c28fb9396c734ce4204f21866ab3552a09d2e4b538,
  0x5808c93ec80a5a7dc9c2e5613b9122bd61225f62acb97ac3c648d54ca9e2a4ac29cd6f50a75ac047aa3f158eaa42946f559723d47a9692854a5dd2755ae49285,
  0x384acbc4a9a61e7c8f52bc40a64a18092d8fb24334894ae62132cd2be229392751c734fd512a29f99c8b1669d095879927dabc6489e35a9dea14a669f725192f,
  0xb53e55e3eca72bcbeab1aa3ed012755e116af1cd6a116af7aa645c821ad46f6686c55e3e9f7013e5aa2027cabd094c8b925257a3a7caac7ca65ea811162548b5,
  0xfb13557cfc6f1223d61e7b8
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_7 : ClosedState 218 (0x80002001020000000800000000000000000, 0x2000000000000000000000001ffe00a280088000000000000000000) :=
  (br 69
   (chk 9 4 3 2 5 19 (p512 [
  0x23dc714b4389b431a759213ca9152af7d880cfcf94548486338abcb150863494a93ecf787935202549eb3f101a3a3f15192509f69f8953ee1eaf0b554ac5fe99,
  0xa915df6b147dfe047528f558d2c54bec495fa3d4c63f54a1eab12956f3dc3d4f15226315f235cf52c2c5848a9cfcf926a54d06024d62a2bc733344197c794562,
  0xa9cc67357c3c5a831aa4b93ed4a2c4a50a9314ba1d682c926a628d52c4c931cb4549faa1bec5c8831e4b97a9f70f5787aa86808a55c94357d1c6b152649fa16a,
  0x4f6b10f5a392d7bad5fe474fb1ea4894b4f14a7a8a12d4c67314a324d55abfd4e172c50f6710a58c98a631253d59218d067daa4999ee144a52a4b93d9672327a,
  0xe388f24f17ca184e732968f9ae6357a0c2954e2b992172633245aa42ff2bd1f9fbec4aa628e8214be39a94475097e96ab18c8a11423ecde3da941faf54654a1e,
  0xc632b11fa40d13589928184a845c8f24652d324b1cb8c52146313c4c632a11629d2f82aa63193246f398b50b59092a7ca95ae232a50d54854ab513f52ac5fe1e,
  0x623dc646bccc5c96303528c91633d1967e4fca5578af4488c9ec2e54d2be3262a94578de40b2602294b50fd52abc5296a579aa8115eb17c83d9fa4663a7ca944,
  0xb10be9790a354fd589025b2e62f8e67f8ae1987e477b86b2bd6f47c38952f70f735d6a5885b5798e7e0b554bdcde06e16c33278e6af05b5795c1cd526f99b241,
  0x7d1ec3aa74a926e9687b405333dcf95488eda49d0f6f5103098ca94a68a952919296123ddf2b1232588ce3cafb1114e204a72223f18e5a2a642274539527fa04
   ]) (by decide +kernel))
   (br 138
    (chk 9 5 3 3 5 15 (p512 [
  0x34a97dd2d5e3d4c51922d4f58195e59d2e1229e97d2c3ed2718e96af96851d4f4cd22671cc2455b21a6649d3539cb45ab122cdaa9494b53d2f4cdea7dabe1ea7,
  0xea7da16b30f5234fb4cd9a3d43e99b311ea8d588f52c65ea914a7d9fe2c4b35c92f49d0b2c43b8faa5909473ed5b4950b4ca555f0f0a91523996a4a859c9d432,
  0x56a1a99b6f4c8751f4993ed4a950871e5926aa3e7d8f547cfb4cacd5f2d0b1989722947352c5b4a8b148496aa47e9922ad1a4c8b94854a957a9613ec3354a4c9,
  0xa85d056a4851f42d275bdf69913f85a968fa952aaf1326494a2c52f5493f4bc88a6a62a4e318a54943d9f5624950b97aa44c4f53ed1a3a821c2d275890b14b08,
  0x56a234a118c9fc2cfd0b648acc6a9924c8faa9a08a52652742cf914a29499668cd29562a90cd262b147d528d7d8469f2b524efb08d5a9fa2d5f2b10a96683ca4,
  0x7ac24a91fa54892d0d411e50913f7abfd6b0306d27a3c90e4d308a94c8994693531464be47123
    ]) (by decide +kernel))
    (br 135
     (chk 9 4 2 2 5 15 (p512 [
  0xc4ff5a8caf5346950993d9e4938b13fdea529437ebed5e274b5344791ea64c8452a5414a851e4a9155eab11127d162466422964a95258bd4c6af1fe98bdd1aa7,
  0xc67d219274666647406d274aa62a942c48691a7c65ee0c5a8aac631627f98aba93a67818a9152631ec848a92569a7cad4e63f44bdee58952184b390c64589fe2,
  0x322c4a52acfb1ea7d9ccb39f3330f55596658ae47fa4e20c9d15dea152858e5417ca123d4b58cc852aaf0f217d622ac2c50a4e912a50c9359663c962910de484,
  0x18c628b949d0233553111923cbf64a0e72f2e4ab15c20c572adea66be42e59a92c44ad99a2bbf5f6424d5444a6912b5242295397b8f2b31cc46a222e9f67eaa6,
  0xb3d8a949ac4284b1429226892a49c254aff12d4c4f9588b520c52a627c8f45ab36e229466be4a95593315259d0d830f999cf485cc65e16b472ae422172719aa9,
  0x513d4b4937acc47b8e6b52e4f62e4b51ee2d9477a9f6ab24cc91ea55a65121565cbf4d10675cbd4fb0c554b2466a327aad49688d7a8aa7ea320ef473dd212e46,
  0x19aa917252b145c94223a832849558956fd1119285acb4c513a3990a5aa96124466253c911bc5cc263b190b516a5cbd43d58a5c8d584cc4da242f
     ]) (by decide +kernel))
     (br 153
      (chk 8 5 3 3 4 16 (p512 [
  0xa15e812a59216b5f2bcab958afaae6223b418f8a55042be96c924eab7a91f2574b3dcab968af0ab40abe49da22452aa515e40d57318c87319cd7378f535e6ea7,
  0xd1215acdc0c2b52a5566aa064b4c515b124fd409531d081952ab8ec7c2a63a56d2d316132f2a2d715b35467b796a9086eaf5290325b1115e81c24d198c645056,
  0x56d1f97a42afaf83d4629ab3d7c87cbd512af24e84bde96c90a93f63e2556f1612a41520355a962acaf6f9592fc5b5ca89527ec7c4c545545f24258a7ecf55f2,
  0xf54f51d4092ac5578ab6b85492b8eaba2266b0134414a812555e81bd414b014449557a067bcf696b50d5989ea0abb7a42af7c87bbe437a35120f93c95220343,
  0x111264d53d4fd4249513d354c24c93d3f622f92fe9f8f90d54cabe3e93bdd0310162a5654a4e12aa3a6a4f6228d
      ]) (by decide +kernel))
      (br 70
       (chk 9 4 2 2 5 14 (p512 [
  0xa731012d8e6133013d4d71eab1a087fa42f59b85ac0452b0ea5a82cba3eff5587ccdd015089d2e4a5b1480a3af727ad70757a9fab18c87d15629562a099d4f03,
  0xac0754a98c641ae4ef52326a96a89548b11faf72e5a23446b932294d57c96aaf1aab936885bec7d24e7ba32b12e4ee3f45bd4b7d9318cabcc915e7bae457ad52,
  0x3ee967bcb44754a6a8ab325eaa914efd7c93f2fab3a9421a82504a9a59414b5ee52ca942e42f90a53ed568c96a18aab2d5f311172fd4aabc2bdee4042c5925ac,
  0x4fd2119a3cc043354a58c44c22947f902528fb66bd4d502d9633f7d94efd0ca958a5465fb115491327a516a34142ca88ab9f86729cc27ba17212b63d616156f5,
  0x31da0c0496992fd052aa63a14aa9215fb1912d9f9f2b6a62324b580a3e2a4b58c919224f92758b1127e448895283d432368f27b538892953f4442a8ce3d334fa,
  0x5596b41474548cda0c7c4b56ad10f92a4d15a89aad42d59a5c90eab13
       ]) (by decide +kernel))
       (br 87
        (br 57
         (chk 5 3 1 1 3 11 0x3f444889bd4fd649ee2d87d1a50650aa44c8fd20c93bed4a52cfb7ca542944b54843c2df677 (by decide +kernel))
         (br 140
          (chk 7 3 2 2 4 12 (p512 [
  0x46967da9d660939eead8c26d55ad512425110a77b88342d0e6d1ab3d3f485944269eb2152a0447602888a52494252df61434b3ed4ea91aa598811d4834854a95,
  0x1e43ab242d4b652df616af748506a5058c25213d56a6a82
          ]) (by decide +kernel))
          (chk 9 4 2 2 7 19 (p512 [
  0xb0f6a752c5299b01938aebd414a4cc2deaa94453507a9ed534b12f8594ea5c9e5a3344f21cab1569514a40992a914a2fac4599692cc2952b598594ea1c9dfafb,
  0x657b93d4ad27a3c04d716a55bd6962e455aa4648fa5a9721846ef720249e7a7ac84968b55c8ab2d6429521a0c7a8ab9a88914ef554a161669f97b282b996e5f0,
  0x908992d4da3f5f29526288a5ea498a8e8f9475114c9faa955cb43e8c2318f943947939017b8b1274955a893ad43d90e61508588aab5152f947438952324ab104,
  0x16c2d911a598c2d9c442d66a69123885b7ea422ce128127e7ebe416dfa888a527f137aaa59214a4aa966bc243f4a99fa96f950849e9af518489c44fd27e7ebe4,
  0x17b87b278c255a59e44f4a52256a648588e2b5296127e9414a8ab5494b424a6c2d1d3f455aa5f2a110b9396242d4a0a742d02f531495848953153d8895f7c81f,
  0x8c2556089cfca75364e07b9ec05132cc959aad449e0254b26434b0f92ccb653464bf42055649c371f4559847cb34b6c5a084ac252510301156f90b64a9f27110,
  0x546696252c44b67c93d3e51125210eb380a2227f01447132706d3dd131eb3d599f3096485f1dd1110c571527ca3a26b2f10254e5d2780a26f712a16cc9254f93,
  0x19cc55a96c324b12d8952a5574d17331938432261b90e58a4235d0b3156a5b20231612909faab9fd047bae628e9fa64a72564e6296224e38a647b8a584acc59a,
  0x44d4d14b0b51ca3a1698aac93952279212595b1f9212c5133f5573f09e30ae642cc55a8f9515014952f1024ae5c21aa4fd2270b558354c9
          ]) (by decide +kernel))
         )
        )
        (br 83
         (chk 7 3 1 1 5 12 (p512 [
  0xa992325124fa5823b195a862b2522314fa43378a539bdc428a593c732956a4c44319c910f559a62b10e62d4b38e88534962a58c88ca947fa9eab18a5aa866f03,
  0x66296967dd3452a62428b568952b12b619c8990c7eace93bd8852447c8862c52242ded562267d1fe511ec489ac35a14156815
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 19 (p512 [
  0xeea5536022b6a6c76131950c0c668a57e9f23dc953e5922944a9a2f740c4ea1d064c54d3f5f62c4a68f6295264abfc4c8d524ef547dff033e56a0a152bdd7273,
  0xc52e5253450623a5f5aa942e4d1529213dc5ca1479245561eaa53556aff16ad71ae3fc113dd4a98966b18c82dc04549f2849fe6bd04112ff7ea1337296589ae1,
  0xa50617e96ab18ec6458a828f94f355ee21c548a52a6034f16252b5ca3bfc58a7e1fe6ba666a112d78594b3fcd754d044fc89252ff3e5ea8fcdd6a474c50a98e8,
  0xa95131133d864c9e132d192224d23dbf52621240a94274955988352bf5620a0acd7243b1423eb30b3091ed02b524497a3e244832842187b978beb5409012d552,
  0x9628a53e5632d3384abe4812c49d1f2a964a842cd522756a224b3252b90b959912851115caa494a45561725f15613a5f5a9667b0a1848a92758b2f18b0b52888,
  0xaaa43156a4e87d54d06024f4d53e4599527ccb63ec9202bea5252d4a263415c92d488850f93449543868c9d0b52ad47e9f24099a4b54ab12d87caac932c48490,
  0x227e96c5a922548917ea427cc965a2cc66be511356a924a2c5fa62cb63eab1565a8ab294813e4a9629354f488cb6623e488a12c518ab54a88131452926852749,
  0xa9295f24953d316220da3da04f92645caee8e9f3251fe9f85b93c4c44c914a91258bf48997248c2c66a3a5c8c50866f264b580a26a9a088894ab50956692249e,
  0x89a3e92ac409f272a54a295aa295f2294c5276125886ac068296c7492a267c8a512ab09f2a0a5b1324b014c8a292b25588cd2c63f1127a2ccb90b68729602204,
  0x9d04d65e6d20e4e549f227b0996a941e99a529f28fa4a24b3d27602991f2
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_8 : ClosedState 218 (0x8002001020000000800000000000000000, 0x2000000000000000000080001ffe00a280080000000000000000000) :=
  (br 69
   (chk 9 5 3 3 5 18 (p512 [
  0xa4a494fb5a972d516a2bd5234a652e7b026c75524aa42338fd4fc2963a36c85aa11944d3f9ea23471529f9f24abdc32536549721c5aa975a844aa58a2e5666f,
  0xd53fd92f55393134c791622453a7f2d52f1fe39a54525fa2a56b197b81f64228aa45991c1b9c4fb34cee4845aaa4af1527c88efd0a95293d3d56a4eb24465525,
  0x5e4742ea0a7cb54fd13b7e858c54fd8ca95092422956222b217da0aff0b354a4226aa58a8a1294b57cc4c819e41cc551a47d2d50944d6259a545a8f26a93b26a,
  0x136b09aa51deaf922a5294241aa55e63162548af1dd373ecf57c89b2a48196254bfe2a2bd2e226a92c4d147c2b9eeff0612b952af31a6427572548fa2a47d2d5,
  0x2b1398a127ab5314a9899251f268ad45096ab114a7a8a51f4d55898a8197c988a52c4b57c86abe48954c4d4e444d514a64a04689d5fe0c99aa953f09aa954f15,
  0xd15e951ea857ca062a48915e5a9f6f91ff031059087dcbc7f7cb247b94e7e90ab140857b24b13a88c8fa548af7c87a886ff81ac62a5714a27922232b53153614,
  0x25aa3fc7c966611f27389bdc11cc22a4f939abc3ba324649b348a21a4b52784113cb516ac907227b55022bc5996ac9102d53a840dfa5aa324da962a9710a1ea7,
  0x2aa9410479589dc9792a1ccb317d62408b31a2611cc59aa5218c94f162409933b1a27ccce3e4
   ]) (by decide +kernel))
   (br 129
    (chk 7 3 2 1 4 14 (p512 [
  0xaa5293b4cff1129d0de27accc5528f52944bacd321a44a87939bd48d10aa55891d49c5998a2d47958932f524e8ec7cfa2cc7f17c52cbcff142631328e9bd22a7,
  0x7858a4f474dd5b5ac644cd3f1f5725a81e64ab93446f2d55626c33984689f44153693952b55287a91152b447a8594ead51a27e3cbd4914ca5c07ab51a4957a87,
  0x1528aa64a3a7e1dc672562a11ad152ac49fae4a694a9fad458a3a3
    ]) (by decide +kernel))
    (br 59
     (chk 9 4 3 2 5 16 (p512 [
  0xc956f544c10d72578b9344a97a9f63ee273f27e689937b3da5c6886a94ab9314b6218d526d190d15c98a5b10dee2949b1361ac4b26c06b910d2e1c51342d666f,
  0x44ea2ac52966d1324599367d408d11f668a94c946921204598b33e4c3090fe2cdea7d102fb6a86509c891ea85accd10a91c48957966ab4c83e9a2a9254b88d55,
  0x9321d484c63dc962a49944daa3153f4d52194b244c9e55eb31724299a1a230a546d224d22880fe4a12cfa7daa43d4fb558faf920a7aa32d1528c909555966f93,
  0x51a699925cc84faa911d588c919a52a2455a555e4bc55ccc1e62a9aa629084cc852d6ad1dea7dbe43d9ee3c9f22947ec6452bdd72d109955a324665e89890884,
  0xe4549b4655664c864a0cda4ac414abdf64c4a3cfd210da52bfc92c4490c1444e8e6a8f54bcfb496429a864bd4c57fc55320fe7dd1d3342cf71eed30728d0a520,
  0xb10b9325564e9b4264fb1f55ea51727b0af15
     ]) (by decide +kernel))
     (br 75
      (chk 8 3 2 2 5 15 (p512 [
  0x492ac920c7aa324493ad53a93b1026486aa04ab33aa444d563e866649c49dc2cdeb30b52bdea09ca91eab50fe4f7c853bd47ac2c71598812ac4f2cd12275a299,
  0x68be32469145220b67f7a821896b529c2d4857a8e244b242d9f64185b3f50b25b546a8e27d04366b4417d6a7e8f53f5924d4796ac65020e23f9eacd2547ab464,
  0xf524a7a912d515e01866ab0d6c90448fed50e4a5ceeee3345b4d94b4de264f548f52a48d2e24d91a88a12b912a528f94256aab68cfc68a121c47949cce1fc5d6,
  0x2a5560f755992a916af9898d11c4be14ad107aa9666b516ac94dd9c6a8fb468fe8587aad47ab245ab55371bcab14a6a8fe55a043ec615796a32a55f225435ae2,
  0x294f74852703f528f93dd27558134d8d13e4d53dad4938c2454f93d56ac913a2a64268992
      ]) (by decide +kernel))
      (br 89
       (chk 8 5 2 2 5 15 (p512 [
  0x11aa58a946a8f24a8d5204c92e93aaf4dcf790a220da5be5a4ea9c3ecb5978df091315297311042a949153c566a62d2910637df497a27358e8a50f752a9da319,
  0xc92c495274ab7a9ed4e28e831134959aab325ee7f16a1b87e5590ba789ed1e268f8a558c7f244a5cbc428f2549bd4f3715e3f4ab4dd927b89ebf4f7948a5588b,
  0x32af0fa848a9588a942d6a3c9314c8a7c450b5593f2e72f8e9fa32464b1494d1e2632464956c52a63ef70ce0912192f51e9689bd4649ea4a922324d55898c6a8,
  0xa3a44529874a4c614ab542c1496a16d873199e4e1b88292c7a9ec3d9f2624f9a38fb3265ea50ba82a425ab5489a4a3ed253565f295384b42c18cba4aa0a3ca9d,
  0x18c7ea1442a742d49d2ae4e255639d858d8ca910e8e1a4def516a5293a2d68e07ab5318852a4de7d0fd1c5564e8c63d4d1444f9
       ]) (by decide +kernel))
       (chk 9 5 2 2 4 16 (p512 [
  0x868e9ebe426b4f7ca7a8490990a56264865e3d4a51ea7d8fb2daa47ab4418c5aa227dd8d523d5a2294ad8fea93448f370faf77f8a904b7cad53314a649f55f3f,
  0xfe4c4cd1a466c7c7c952a75898da3672a26295613d52295a2324ab0955a9fa63344de2e44c68eb1264419420448ed564c9b5b188aa484c864a1bc8e8ab18cde4,
  0x56d9b1f0d52955e14f317ca123e52b1327a11b13538a725ea5a4ea1aa45386357a562a144791563c92ab198bd64212598ac4a5162978aea73fc56cf91ea5e7a9,
  0xa1898570aef742c4aa623ba7855b14a116aa7156af448570c64ccaef74d89b2046f60d5f14e4f9ec7df245457ab6650af9389b98aa458d5e356627c9632bf27,
  0xe66bd44494f119895112a628def53f485c469a1544cabc53c7e2a12a54ad6a7475372d2185291565ac75ee5bc7eeac8ea5f69538893d44d9ea1954e4498d1b13,
  0x695c295a32f09b2bbe4909a2ff0f95a973137b91353d091eab13147a8b57c84b44e42d52662baac98a42a69522a4d19787d2bc9c9dbdd4e4f1113d53229c6295,
  0x696a8a89516b153f45799321548c515e899f73d22497a8ef57c915294f522aa916a7e9eaf95887c9eab52a49968a9c9a91513aa920526688a509968a4227721a,
  0x21888d17e8d14252147632345213f54356e3e2922f8df3b56df2152234c950ca97c95ca59be26f7132194f5578f744cf549cfb1278aa227bc855256da2ff1ea4,
  0x2227ac85473e45892a57a964d5
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_9 : ClosedState 218 (0x2001020000000800000000000000000, 0x2000000000000000000088001ffe00a280080000000000000000000) :=
  (br 69
   (br 138
    (chk 8 5 2 2 4 14 (p512 [
  0x75a833a424151981d1d6204c963479095d5eff28e14a4bd2cfb3d92f28e97933c3c0c54bec54a5d9e324485a6578af4b89781a948cac63e226239f72140dfea7,
  0x6c4fd0380a633517299a131997b3c9f9f60a939936b94b8992c44c8b53da5d5f1f0a935490b5c775299e0ce9fd1cd735606264c90de3a99c9f8571fccf90a06d,
  0x5a95d53e07473da94a39062c32d0ef4b9f88ead5194ec9b4b8baa9ed71194168f331416bcfe061f2a94853f2422a56a58d0df617297172296026ba0aa91fc5ca,
  0x2bca916b3d152fd24254a5a7eca40af179a469be68e4bcd64fe060d34bcbc64be495a5f1d3782d92e48572
    ]) (by decide +kernel))
    (br 137
     (chk 8 3 2 2 5 16 (p512 [
  0xe54a58cddee575412c4af9f82ccf9a08a13266ef727f474cc7c8f9ee3da0a7e87b579ea3f53f1218c93654972f74bc2bd524dc7d4a286b53e4b31ae7baa53297,
  0x833dd6a7dc84968b5889fa957f842952b512a5cbfd2f3ecde16c1ec8232a545a9924cb5c549fa58bfc3f68e3fabd433f192539f62c4a519296d3c649bc7c9fa3,
  0x6a9fa42b25191622d5f2a13c8a510ab5264c92a4def716a2d4fba38fe4856f1fcf62543335c888bf7318b3707e3196235c662c4a9b9a6ec97b9833f4f73ec51d,
  0xb34855aa324f44ecd4fd24319649374c4a292a489452d4957c8c598b242cd6a64a64335f259a3264ac6920fca11fd731f2286967f91cbe2c4992cc1b47d4058a,
  0x334fd0d598bfd6f53d2f0a77ca5a3fc59
     ]) (by decide +kernel))
     (br 140
      (chk 9 4 2 2 4 19 (p512 [
  0xe94a829494a8fd20d52f723a5aa0a17d9e61e3f33959474dd1f3fc82bde421925f1e5663dc373fc7b93739936b510a4d9e48e93aa687b7e9364cd3784a8606b1,
  0x8a48c0cd116a9b94eb38e87b9a2598b397a94c93a83491d1a46b2d4dea52cd0a2a5031128186b5299eff25daa8111f7ea4a8287b9cc9b23a5c8f792d75499987,
  0x9206120d1f7b92eaf598b92ccaf6a9d4978f62f84f2a59233d03368f50b540cb3828d66d206599ee35bf54a1eeb31ee6b86d1ac4d348b397a958a3f5351723f5,
  0x9fec9103539fea54a857a568199e99d1daa254b52a45a95e54a3ea50695293a4ab24d54b9ec9791d3d5fe6b892a3ad12256a579052546f1e49b09d8192eb5679,
  0xcf72a4445ef250599a33d2e9032bc612ccda4ec14152b5284d37b8ee6bc74539ae2a5eefd528274bab520a909036ba95ea0de50bdcd71ee9a8dac9628b32e47a,
  0x19aa63578b199e25cfdb2ae4a72cc4cd9ed52d60626af71013460a0c7037b82135e5eb929c25cda53d1f81952b512eaf26e5a8deb38ea94599032a484b256a13,
  0x678dab52cc28a7a425aa4ccff7a8957e8d73dd2910a5d252649bc534de21202d55a898bdc4c5ee3dd2b2b6283497d6609734bdc1a4e64
      ]) (by decide +kernel))
      (br 142
       (chk 9 3 2 2 5 19 (p512 [
  0x1501508f74dd1233deaff5a899cfc5a92ef90f6a9578cf3dc579c45ab1566990b97b8cf1523f97381a9ca8936f75a86794ed11021fccf84be4a88a553c0d42b1,
  0xc87b1f2a5628cf0d3528f682c0c5289b80c857240444a42a557a84295057b82ec050527e6793f224cf7b8d73dd2f0307bc04f54467f211368499a679eaf927e4,
  0x57c154a4145ca0aa567a0c528909a2a52060a0f640a94d51054dca91bd9e711ee9b5a96607ea9202d557a5c6794a4fccf05d26cc6a58089b9a64da96121eea57,
  0x548c56b8d50897b85d549a63d4d3445aea52cc66a6d6a1ee6b936b51fab90fd5296acf16a1ed52d52ce0a6f1ee22284bdcff06f7b95e3ddfeb51ee3dc8e7e8d7,
  0xe6b9ee5c98c7b19e33dae49511405eea91a64052b5a5ae19a892a4d37b8ff4466f351ee1fa6d4a2044094a33d4f016a880a951133c4bd4a6acdc52b5ceab50d5,
  0x5120a16c7b6b8a78fb14484a97bb54828a9274ba47cff1f
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 18 (p512 [
  0xb94acf2022bbfc448971756a668631e4fb4aabd324acfd0ae6482fb3ca528efb82a0c2799a33d034ace23fca54ad52a88af3fc714dad4579fe136d15a9e56311,
  0x972d63e7d9ae3f656404fb7fa955e1aea925cb4966628d1bb8b32bcca28ed729cf73d91f35df2a5408cd12b3d8aeb5252908a5335f24256635c9b54bdc4053d6,
  0x9a03e9e8bf0506982869b5d4a7b5c84fe563794acf0a57bc7d663dd1f23e20b031f31f2fa958a0e23fb3c7bb2440e0a1a54ab92ccea2a47922491136489d429c,
  0x9aa57cd49b9f9533eccf2eea699e96cf47bc0440cfd8299eb90cf29cf782ac429d4a2d4cd80abe3eff152368f752835cba210bcf90322f8fa44b244cd12a53d9,
  0xf0116658cc54e315350b597d14fd334b9162af94e7d92e648a915444ad4c52e4f6106f731c155f1f15281909a69051aad340d72989313dd6220a979f74d57866,
  0x40ccf91a4349f25a98c5496a6f829450b954e5e2e4c305809054c4b33d9050cd82a02b52cd3226e4185f40c156216a58c1531649030974de8b05678b12ccc51e,
  0x373f20a14a5cc14b592bdd6226e1f239cbdef094c4f50c65488919f09a6b5d4e52d2b1472ce86549254ac6ba034d97bdd3307f9fa66137251369720def0957c8,
  0x6995235e06a51aa40d094f54a294a9409f42667a9b7b8cf207634ed661b4405ee6b98c4b8fa691a64159e7b1055286aa94a12f8d341536815c84ea6ca916b031,
  0x26c5096a817bac49e9ae678f75981d354d76287ebdd62a70b17ca9a2d52d3f54a2cd02314956babc1ee7e3ee0a81899bd4318ff091477aa1303679014b495c14,
  0x1030f67c903405326abdc35c739ab3c35d3252a047ba5c82a0633d450d552c0dee4a9aeb90b55299eb30ee2847f
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 129
    (br 83
     (chk 8 3 2 2 5 16 (p512 [
  0x392a19c797aa3f052ad1a0f74d33c2d64e3fc242960af91f315508b52844556a2d49b3d0a5338fe8d29655a625990a52c76320ff42aac528fe8d0e63fa85fab1,
  0x89055493a21c52c7cab245669910e0d17b9ec809ea6b18d4a3f99e0d24a902ff12a992958a8d07b7b87f08f2b47d37a19379388abd438ad556102b51f4f21fc3,
  0xcf35a042e87912e7c8de5d3990255831c652725d4a3f8f52958a599ec698be23e731b42798e3a34df23d87b93d5618d1949d9e0ba4a94aab59a1c8a8632acfe4,
  0x34bd49111f698c61b4852263a23ad37c86f3f4895986d2758a1b4b3314faa50da7a8a562833a942963b1f33d661f2b519ccf318f506d5a8cea53fc
     ]) (by decide +kernel))
     (br 88
      (chk 9 4 2 2 4 19 (p512 [
  0x44894235cf72964a7f9312923cc9c678cf49dfa8ebfc67a9af7688439aecf0f768a94939ae3a8f31119ef54556a4f51d19e8aad47f8815a922a50955aa761319,
  0x1d42c52c9da24ac143cc563eb50ff10acf52a9a52d370c72b849fa11a4ea9b0520b15294fd4a85aa8f0511a7bcddf23dca53e4cf19a33c52cae12475f2b540a8,
  0x2dd2d372be7ba5e2ba8e8891d63d11a58af9ec4a9527d3368235e6f4f0f951ca57ba6c8a9cc3dc7f67a5e3d54aff24a28a9a4fcf74259e33e0a52a6f279583fd,
  0x25f4b679fe4fcf92a62a2833f2763a4bd05505371ae998a59b8f797c2c455ae5359e3de3aa92222753f3dccfa094a9bc9c7c8f6a09ae9b9284fd154a9525b0a9,
  0xf7d1e4994e8791cc6114af7264ff8fa0c679ee9e8f20a5688facf7a854936d10fe958f87f6b9154ca344a9058f9154253f7faac8594a9094120452895a09cc7f,
  0xd733c8abfc4e937111f2811ae7f8ff3f52a528fd2129542866a3af73d5521ea6b9f
      ]) (by decide +kernel))
      (br 89
       (chk 7 3 2 1 4 13 (p512 [
  0x8a833d27451e165a9473da94918c98b53c55a4b0534e4159f410cf93a3f198e8809124050ab52445aa54214aaa50615599ccf4384056a54a94910715aa1d32f7,
  0xf4529063cc9c979dcb60fb273fc146885ac147916a95938ee43c641524eae4919295d222cd212a5c049155882c9c3d956628cf41c95015284195693c15018f88,
  0x2dc9c8712a4e9521
       ]) (by decide +kernel))
       (br 127
        (chk 8 3 2 2 4 16 (p512 [
  0x28873dc7544d348fc548ecfd6a205194458a07ba953107f5a98a3793a6f1984aac8aa3e4a91535d1f22a4460a9bd3d52294a0a4282bd5114243d50e54c556a99,
  0x28812a49bc25aa07367ad3273dc484854a5eea3a94a6cdc90a826a93da2a24689021cd424a8a54d93a878f88714af54662ab513152a7e345113d4439ee8f8f55,
  0x41b454a6a9154c433d524e8aeb3e3e8ac14fab9087b989d10c7f1f4a90d12fc76564149fc75197a88d474a90e61f490a228d1ecbf2b23290bd488a33371eb2f5,
  0x41482a120dc82a3a10b05465114691941485
        ]) (by decide +kernel))
        (br 85
         (chk 7 5 3 3 5 14 (p512 [
  0x3251a682892943054058a15c2b99b2714a9b1369b8f6875a825c943353643ad4de29498a3af9405331f12e4047525c952a56a6288495252a3ab5a69094766319,
  0x5eb5379414cc749e85acfca55363b094848294f63c7b4fd361a63f2654a19b0122444a1ca5112809118eaa43f91262a042059a955a8b52669721288cfc84cc57,
  0x4d4057a790f4b5056a2
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 20 (p512 [
  0x4511405ee23f053e515678f76aa327aa3419b25295ee2e4cf888cd7c94f33e0223a24bdccf8c9ea815a8809f24460af70f98f9ae202d73de3a4693f7aad532a9,
  0x471a292b3d15829f54a33c509eca56a915464414d337925414faf723a37b558a3348eb3c4a5ee33cd71eb1d336421ef5351515485198092153515414cd88a943,
  0x448872deb0a0ad77a8892162bb5e6e6d0814492e475f249e0267c7c194da7c99e242cf3e5ea8aa3e954cad414768a3481828c25088cc74f720a224927e9848a9,
  0x4d5444da9d469010fe25c2b9fe3a2e84a63a2ec942963b017ba04cf142404528ded74d89b29485b3c9735c3cac2a10d734e02713285510e4d9af1d1ae9d1aecd,
  0x280a2212632414f523a7aa4e6d679116b97d5ec80a325f1051acb6d740a9449e5e0bf3d1ec448f7012026d444f9345ee97172358e6952828e82ebd51d4d45ca9,
  0xda8ec654a3448ca959ef72161ec69c2cc267b5c464d37b9ea6788596e8e47d017c86b99e5b50a0495039b3e4a8f9ea42cd733c79354893692a9d438f9172949f,
  0x51cbe4965f2b1f31f4043699ea3c65eea517224e6b904388fe5d678d752a5c20d3f3d52e954086327e2aa94a5a32730da424f90da5cc447cc84a107b82c7d010,
  0x12e7317239a74da25df2756782f4441fe0a889d46993f3091d1ed724ea6ea56b839a74f7444f94a87b2e46ba121b4b63fb3c69921859634fc6b3d8aea3b0b49c,
  0xc04da1f249d0b9992541b448e8d18492547e426d089688da5cc450113a0f685d8c5f51cdb19528d120a6aa74a108cc2c8c8866d7b8e64ba943f8e6508a54b8b9,
  0x294284a57b9b42149d11a4bbdd4a4db44d71ae414fd3dc3db4d2e1d4a50c6679b5424746d18d36610ee224d112735d11959a21dd0a4ec154a7d04e
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 59
     (br 104
      (chk 6 3 1 1 2 12 (p512 [
  0x588854046d3347f0f9589662cd3279216529be0af71fa928fe474f7938234892960af75c9cc448dad3125678495197b8f305979569396697
      ]) (by decide +kernel))
      (br 89
       (chk 6 5 3 2 5 10 (p512 [
  0x13fb24fb1134bd0564c2c80a167da5c9786e3d9262ac4295e870b63d8c540592618492e05b80b24973e83c98b052ac488ab528974ec05134cbdc425055293acf,
  0x990f23553218a5b3e89
       ]) (by decide +kernel))
       (br 64
        (chk 8 3 2 2 4 15 (p512 [
  0xaae52e1729b01f25d5625572d73fda66f0d332464bddf22269fa42c93ec6491af71923ddf244b4d522a434d5ef933d220c24324a6a9eaf94b8af14aa934d727d,
  0xd5e69bec2a4955588613c5d3da5c3ed5e22685cfc4b9ef0524b110a8a0a9298b2d52c055214a3a92aaf2ba8098aa1bdccf7ca645c87ea0a96992a92184cd4a4,
  0x1c8f644bdcd718ac9089316a53355664ccc52a5509192254cd294b13255e2c4fe266a924457a54a52c5ee2559ef905b15c2b9
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 18 (p512 [
  0x53e882bdc7f15e648af1fc9d0fec990becab099398ce7d8fb1f6a5578cf3fa352a2128ea16f50b6a5a6685a950524a24b054abdc64a0a192954c4cd7b9fdf2b1,
  0xf24750b5494923b310f24b9132514a6ac055e89a65ee67be429442df6186564c51590abc4690a7f7a8291852b8c86b9fef54851115e24f1544642fb19e7f9ef0,
  0xaf4c93f20a88a2656c979ef2e25eab858c6af528a532489a0a7e8444da7ec9442a123fc758aab1225286315c871e4ab30abc648fd3143c9930528e2da5d5e7d0,
  0xcda1844b4b830aac971f48d4654aaf0fb46525829aac990a54378a92443ea355e24d0b03795a16af11144c93309f73f12a3ec6157cbd562a48582ec251166a0a,
  0xf8aa645598a234c93e857d553267c44549563a8d72ad2e57da66f9587aa0b25124cd0f2445ee20aab699bc529f46a94b091fe18457082848cc559325b10c6a9c,
  0x534d327d8714455e0fa309332733c7acbc7e9eb0b115559f664c4c1fd8a2acc54955e5cc467e2bca52e4414a50322b96cff558a549897679849883caae12828c,
  0x54829a6232c93558a431726aa5cde223250939ed1d6291d82c05324149720b2114a648c942e7ec52e4faf711a495134b8d524a2a9aa6f8cb3c335ee245a624ac,
  0x1925916c867d086613d8651a45d2592125e55c2df623a3099a469f6ab15640532649723e92c5c9bdae972224ad2180a3206d9f95ea4a42ab3564a1363d912c53,
  0x66b0b939fefb11a4e87fc55aa26a959211f69b2782b4c4987fa94fa7d915115579a6ff1b4d74c9cc2acd762809aac1b55646c547da255e7f0610d8651c4909a6,
  0x1213265a82bd46493a46c04528ae3d880cfd0b2165b559843391329297cac92c85927d0adcfc7acbd5648490a0a4b
        ]) (by decide +kernel))
       )
      )
     )
     (br 89
      (br 75
       (chk 7 6 3 3 5 13 (p512 [
  0x8960712dc9c40c4d72b529d56f712216c20ab52a50b3f502d557a7e55857ad4fd1135a92253aadef1f07a9f4ae37906274d516c6a9f4ab1bce225e573de1699,
  0x612e47d0c23e96c3096a4b0b510c5492d024492234b2405922632af44d6a7e8b913d8
       ]) (by decide +kernel))
       (br 63
        (chk 7 3 1 1 4 13 (p512 [
  0x18b72742caf41bdc3a86e648c948888c151324a49556cd19a91157191fac97bcdc0c25a8ced520cfb29d5e20c41b2488a4a80aadee2ac6690664bdc3cabd231f,
  0xd4932543c9263a9f44aa444d4c97a9263491948a0d9e55c9c10189a7ab527a80c9556424ab3352211c5b578499921f3e919067c96128cd3cbfa9e488c615d1d2,
  0x3187d2b8612d46707c5a91daa2
        ]) (by decide +kernel))
        (br 123
         (chk 9 5 3 3 5 19 (p512 [
  0x5c0482a6e55c7d0623f530ab5aa2410244a9ab5558ab2d532c514f319685a97d8f14b2f26e4bd729311253d1f5c92267963491015156a4bd1f558a567cd6331d,
  0x98b124e9ec0493c7c1f90e9785b899278fcdc829fa88895dfd3f80a274b07b1d46701e8562a162d469265534114a668fda0a455616a1795662caca28d2651539,
  0xc52124d58a10680a960a6d08358a3efd428858f6a51e4b10a5958b115cb68302604cce934ec642664e67a7e979452652992a262171114b1f4ad139b92b49d2fb,
  0x4246712f42cdaa59688912fa5a721b45d9585d909faa52555e1b4fd0da7e8a6c94fd5c8a5578a596c9c53cc4889fa53c4d52255493443f50964b152216a53c14,
  0x50129ca089153a0a0cc7b44d115ac9c9390f9715248a655608680ddc5599a5721d0616b50d132d95d2f21c5883743a5f639bc7c2ad115c94a424b925e85a94da,
  0x3992fd2d42d556cd14e4c8c56496b3d9b85dc57a5a6e54b1440511a592a85a6eb51414456a1f8ae2d4a5244b685aae5b1316a324ae18e5e2d4c944d2f4c8a932,
  0xac67e4d3792c2c4ad35649274d4b0aa64fe56fd1113e64a958c53368a3e52ab5a58710b72b16a7ea833d28222284d059a4d5294067a494a77ec9d0b558ab10a5,
  0xb95293257cbc959398ab5127316563f4ca0c2c544aae4a4d52f27ac913244aac9aa5b2525b2180c245a95e449054d4d122552628b52945293a8980c4449e0a5,
  0x25e58c95374ac1f4ae2d4d141ae4c2abc1c52780d145aa423f42564e83314
         ]) (by decide +kernel))
         (chk 8 7 4 4 4 15 (p512 [
  0x4ab53396c43a0f0e0f685a95f61aa571ab5f226232d55df0f27021caa549ed4afbb187da1c0dcb7479f84051d4442556b879386e5b13d4051529e4e43bed331f,
  0x22c916a53a96562574d4f47a9749d90c64a4992264254b54092cb189687177b0919948a51c4a9a59ed4efb099243454bd9241c2c3c8d516a672d9061e44a93a1,
  0x1459ed1cb713af81f5252b13d898b747a59310da54c048990b24314199ed4e255aa16b052262d9c532791922d8868328e2246151d4a40513648f2295062d4539,
  0x4049d14e30844a9caaa50712dabe44c2d91338c5511a3a6497af6b18898fa9925e89ae7472d82b899
         ]) (by decide +kernel))
        )
       )
      )
      (br 104
       (chk 9 4 2 2 5 19 (p512 [
  0x3504e64cd392671d20a90c9c878f9052eea6a95411fdfe62cf904f358f695ccc1ae0a109f23d9b5ee10ef712a3f9ee7307b7ba9427850bf48d7b8f73fa1562a7,
  0x8499c2442657195a88ea940f297d9d2582cacfb1eb3f12b4686d4091d2346b2a54a257053dcfa2948d414a4a0c9508d529ae4e1d46f39ad59e4c9569708ca8a6,
  0x90a1829ea225560b67d1cd62ff47d6a4244254d829f2669fa4445aa0a9b142739284da627f96e3e0d24db3c4dcc632b17b937699fc4686f1ec27c444ae0a96c,
  0x8cd3f44ac951f508a90be3dbf632b17b88324221d7793c747b0874163a4753a4a952cf0f54754a3d5194159e33ca5335eeb17f9cc1524dc14a167a3e2744e943,
  0xec265a214a998ac63241532f714b2a6020eb6d84a2228aa50c68514a46aa60a50d7b5ac8d23a7ea0b538c84690a20d4b0533420d4a7c8a520d5251c8733d1f42,
  0x52820ff9b952a51ee0ab18f85291a2350a3cc142764a1850e0d54d2a627cf4849292765e3dc9493a0288cb54ab514d1761221c9b106852a60a152cf7e8a514d4,
  0x93e8a54265b053e4cd3f4215fa4e8978d2cd19a7ea149ba744fe6ea2cb6122764224f4542c95416232558831b4d371bc3e53324a1be7a6d829279688d3e66eb,
  0x2524e3e52792a6f11256404cf979253d88584a232112f95a1293c2d4a0ea9d10b469370510197a22107211094190b99cac42b1699a7b2582a95720e2508b9859,
  0x8c90b053d47aa3a4753b214248e9ea2328ec151123b1f938fb84ad41ea6d3f6ce9faac9910a3e9fe8092d2669a89b3d9f3
       ]) (by decide +kernel))
       (br 140
        (chk 9 5 3 3 4 16 (p512 [
  0x3a628a94a5594ed30a75899e699fc1fe37a8acf2960af70792757209f057b882ae63e971276a88d08130a960a989ea2352b2c4494fb162a739906a58aabe4295,
  0x631522629b053f62a7ba6e37a5e2453b7f83565b273dcfd1fa911ee9784a943c94512e7982a22978284b157c162b1f0835c8b12d5ee3fb3e563fccf096b52e49,
  0x8d8a9157a8735349d1277d88d53abc9da2a7accc4ebdd63210af888a733e664cca73fcaf8a888b14b57b8f71ee3de5e3c862bdcf731292898928eaab7ba5c509,
  0x99f0514e314b52346f50cbe2b3515b9689d8e2b52841954a4d95e6d35457a74528b23dcff5c95e8d828c94148516aa095e538b52bcbb4d0fb57a56678695392e,
  0x9514e6032f0a189a7624f136b8a78f92d6792558c545a94e92a0a888a5445059c89d942cf4444b9aa67a9c9795efb9688ebdd2f0ab7bd6c82b3e661feaf1fe53,
  0xa534c9a4a4a3f4b549c045299e294cf368cf126679b5493564a127279d86792ef7274af50c144159e49caf528cf14a5abdd2713276184b56aac44757252a727f,
  0x52493234a49266f29c8ea9
        ]) (by decide +kernel))
        (br 74
         (br 136
          (chk 7 2 1 1 5 14 (p512 [
  0x72c6420fab527b212a5ee16af94c44956a82a655e7f16a67ae62d45295667aa47f958ab98846aab3f27f1f33c958cf388ff210a557be67a22a37a1220cad7297,
  0xe55e67cac9599e5c884a7b25414a57b92b2647da9505296a09f71557c84589921956a1953d27ac98f89927e7bcb495ad49ebed5ef9067ad4a71ae7fb1531958a,
  0x2bc4ecd44c5156b9fe216a516a2ee5cc9e0aa5c544c9
          ]) (by decide +kernel))
          (br 138
           (chk 8 3 2 2 4 15 (p512 [
  0x1656b1679fc0df2b4f4a0ad59220a46cad720fa7b2347312b8291ab9678830e67e9531d48325c9c14b2716cc29796aab57895ae45aa9c829f63ecb555abe3e97,
  0xf6528da7c87320c4c9b4f9a0bd55f210a942c868f9fe28aaf3fc5ab162b9ee4e29c1f67b1b5ae29d23276486d3d47a853bd642ff15e539a617c7d321cc7d27e4,
  0x415a696cac7da5655be63eaf11a325053eec620ab52e4a51497a8b59ebfc9e94f1f69913494a49ae92dcc2c4f9295ae898a12e4f98fcac5a94a54df634df33d1,
  0x4d47ecfd5652a3e35c50cd5fed30b5829527c95942ca9216f958a6a18c831f67d5287ad1d0b14f3529a9a90b2ac992c65a5a875264a52c60b2b938f57f93529c,
  0x52cc995b5ccf3fc1e54e5a8b91a4508c2f9
           ]) (by decide +kernel))
           (chk 9 5 3 3 4 17 (p512 [
  0x9b2f24e564b64224e26f73fd4a4944089266aac7b1aec91021c556b52163489144deea506d6489696b25293137bbe45c93d648b5172d342d561a6f752c852f09,
  0xd49d16b3d0915898a4113a2199a6516a49c1e9e642d32427c8ff5a98a5c9cc3e5320e6b5265627f1ee4ea9a7ca66a73d90b1a64194258d2482c84fb0ca0fc6f1,
  0x16b13a58b12d4ab4299a437b8ab24269bdcff1275396a2d642c94142bd5618a349ab252164399249c4deef90f53555e2bc7f0d721d5e7bc867e174b57ca64da2,
  0x16acd12b3e56a2ad5ef51f62ad5e7cbf433d492952f959f3054bc4c2ad8a0a466a64c55796227e58abcfe484579625ac94334a195a7a2d4f264927130b12bcb5,
  0xa7e7a9053f4a71ce561941e4b96a9632b4d4214a9216ab6296226acd4956af97b8ab3ed051567a94a82a5f2b0ab7bbe55e15e5abdd4b0f24e8fe579567cbd642,
  0x660a7d9fa25a413e8991f497c9deaa520a4942b9f4b5958a3a5f2b4fdea975796f33c16dee399a652b5d1f266af0a55895e650655ee67cae4a98be6430b14a7e,
  0xa5a2a9e57ca4926a51f5ae8fcac657e8b116a415319386d99cac36cd43f93349d6a52972cf7a87d24ef5414958993d4b104f296b9478fbe4468509f32516196a,
  0x9e16a156af296b237cac539952e2bd217cc7c5c8971334e5eeb9272698679e4932964e33ca594b5d1f9592d1454b5ee998c54b652d747c917c837942a9276378,
  0x16af506592bdc275ea959fc2c5aef912734dae7fd347b9ea67a9419e6bae4c91a693aae5632a5c3e43f95293c94f5958caaf0825c890cac90aa54a485
           ]) (by decide +kernel))
          )
         )
         (br 84
          (br 62
           (chk 8 5 2 2 5 16 (p512 [
  0x98e8ff89bd435c5aa26fb2272d5292d4fd3313fb08af7aa62fb5884055e7fa94b18281d33c652c452bd51a0ba2d505209732124311699053153334caf25d3315,
  0xc97b99f054c43dd8a46a5a5ac2d139790522658994cd4c5f6f90da1746d959f218d311aef91fe67882b4c9e2edc54a8907cb5d058590142c3f95e46ac4909629,
  0x9dc7d13335252c6924e65e14b4d19a26e9b252e643050b53293642d1f20880bdc67c760a6696223b0116a66c442c63a6694f82c7c62a0b0bbe852ad4c90a52c4,
  0x16ab11625b16a64ccc27b4c1ef615ac85362c657110af3291a4b8c526ccd2c6e212e7d9949b334da092c4d1fa4b24b195bf433c8d264a580971444cf8f96219e,
  0x6f20482c912b89b154d242486172533425aa55a9a71d14a2c280ad4cd14a64b167e
           ]) (by decide +kernel))
           (br 138
            (chk 8 4 2 1 5 16 (p512 [
  0x6b3c8929c66835c9d2f6b86b678af33ca589cfc4e174cd1564699a52b5c2e47b5ab3e56184d53ec5a91252b5ca7278b926c4c899959367dabc8911a48a9e3e97,
  0xc4d71aefb0ba46a655e7f18a5a9f2379634ccd315e34ec2414b5909f23f98c3155e6b93cca314fd101829fa62abc96a465644913162f9484991f6ff7aa9c2649,
  0xded717226b053395e9f84ee0ad350cbda7e57bec468e63d4c59d95e66a664e16b211adaeff29696b3c6783133ca5906d75a901086ff47d322c47a912ff7d87b2,
  0x251367a8cd2865620c731ecb19290149438a02574c96f42df7270f597a569094a5892d14a2d91aaf19cd37d8a54448d1ccb15a8b10f590962831a685928b7cbc,
  0x9f933
            ]) (by decide +kernel))
            (br 136
             (chk 7 3 1 1 4 13 (p512 [
  0xcc1602334e21c5720c6f71566bb34de9b07caad8a0dac53794e1c436c951f5a86f0dab525c57bec93a4e2606d92ad642294cf11b711b47da4a36c8449cae0a89,
  0xb466c7e7e7c827bdc9f99e7f27eafa7c04a78f79f9f32519e264ff2d4d7669621cc7b294cf4ccd349cac6b96a16a992adee24e2682852b34b5264b1c4c9a96a2,
  0x13f24cb68fd4d6c31f19e2648999a1cc
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 17 (p512 [
  0x718a66abc494fb29e4ef515e53a562acde4fe4afd0af52c165a14a2252b26ccd96c052511a528af7dbf452a02b1a5f1d12b5c9275792b53c144c9f653bd52f13,
  0x325a8a594ab58ec04404a15a962f97b880a0a7ba64a70f54ca0a53d247aa0b2f24e3d94efb579252bd0124ef51ea9d20257c764235ccf234959cc648c533692f,
  0x7b8f98289b1eea53e495b3d6a414a5578f54bc05323d4508ca449fe3fdeb052624b89767c054f1d1fa2d59e55a3e9898a2854e3f45cb3ca54ace62ad2529c539,
  0x833cfd3619c73449053fd012026a9fa92d245c9ae80a4c809ff2f958d524a6aad54112b218e6cf31bdc9799e296b52032f95a5cde53d0b28290c148fbe43e4a5,
  0x4829630b929fe29262db47bc952114a8f87f679a61133f25aa5a94cf26dee14a7bcac9b4bc044d9255296267be42254a46936d714a859212c5fef55a92f26a7c,
  0x65ee4bc336a646a9b339dc1496c2df229b2d334249254b5293e5430515f0b2c5fb1f20a4054a6a880a94d55c9621f295aacd5628d72c5ea504b117d5599e69c0,
  0x9c809723de9e578994bd4995a944c933265ee378a1538b92bd369709b4ae4ecf30e978ff2bcfbb885ac9d9e137271f6af3fd5625b496aa260a174b515ecd0615,
  0xd720a4ad013f52e49ce6b96783e5aef55893f030b3e0b273e4a69f233e4e98bdc4db5e430b09aa95214be5a1356486f5283dcb532f7628a0a359a16aff2e4af2,
  0x14aff33d274dc0450bec9399e7f8cd13380dc572294f957a24f509cb14b59292b157250ab929926f7e836b14b515e5ac0493b1ef59792b13256d42a8bde0a414,
  0x19f273346693ab916f3fdee67a4e
             ]) (by decide +kernel))
            )
           )
          )
          (chk 9 6 3 3 5 18 (p512 [
  0x5689468fe235eab54ba041854b2156a7ea6210a5acad6126d42284e2244494fa3896c830c96b90f3f52d5e7a8b514e3fa1429d5ef51ee710f75a90b7a9f502b1,
  0x5e91234404897b926b528425ed32adeea7095abdee679ae5389b3358a993f8528f71ee46cac9b3360227aa5424fb50875449254750b7aabc202979f4a1959121,
  0x4c942b52441aa57445132d9062d4991f655cf4cba167da250e16e8eaf8f899678296428e922d318a474a51a662a3a615aa724892f57bdc23489b14937ba154e1,
  0x8c50a58ec042dc4d6a2d46122637c050a2d46f4caac9118a508cd448405564db14c210646a9491324fa2d43565aa1202ab4cabdee2149932443a2646925528c5,
  0x2cbd3f48656d30a73249969bd451d2f20289e1e574b5798c429924750b485091052354a669227d266668fa99579114d446c0480869c04c54399a990daa5a8446,
  0x294e5085293c7d214cd3289929ca599a8fcbc669fc52a1512226a49099796d36b57b8899937b13264922528994d9474bd2521ee65b256831136ba5e43cfc5045,
  0x458a57897b14af99967534872446b8d784c84a995e95a6f1d2029292f1108e4b95610c7395c4dee0f6af2d4c516a62a268e95ef78fa9c0f67d4b9ee43b3c1015,
  0x26c9e9957bdc648c537932474cd101669518ec1466a3b111563fc4d6a3f47ec9466a244ac9955a0a324611f4992bbdd3f51c52922178ab449f68757c7c157154,
  0x63b2518a8ea4a2baa5aad0f13136a522226ca58098a7d1134054aa15a891284175424891a6108ec0525559aab5142314c24ae12a507e9054a4d912489f42e90b,
  0x6f23a92a149924484a5c22ac9509332a6fb5283d4f6a53e889a952219252bed2b4683eb342aa9532af089284de848a129442c4c7f4458a4c84d99b1d11222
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
private theorem m0_sub_10 : ClosedState 218 (0x2001020000008008000000000000000, 0x2000000000000000000000001ffe00a280080800000000000000000) :=
  (br 59
   (chk 8 3 2 2 5 17 (p512 [
  0xa55a3460966182ab2cd0a3051a17daa810d7061325367556a54354ab968007434b5a22eaac3552255a4e1e1cdae3e60e0fc5689d205a2549f6ab3dcd741d66cd,
  0x5435473569f5f2244a92ccab68a4c1f5ea16618268aae1e3ebd49b33e0a6b813dae4dab4b32adee0ca558f92eab4b3899d4354d706c651527c8ca6a9747a9e55,
  0x256892c4eb04819aa9783cab5363444c834acd3a17c733e55af506a28a6c8587aac4e82eab4fa898be7b9ae488ab0d54893c32975520ca7313cab0a97a93248b,
  0x2e9ccd51ae1b1aa7a8f51ee67b54d71ce0648cfb7c9
   ]) (by decide +kernel))
   (br 64
    (chk 8 3 2 1 5 18 (p512 [
  0x299b0f35c4c9924f7aaa48390743e1220e67a545599e28927193460a286951329d26e4ea9cb3166688f2ab7a905468871ee87c14f51a2998e8a72cc8d255fac1,
  0xf2d12721d9ad559a5443a86968874c9266aa020e71d1b5f220a8390e80b347e9aac959a843ec652d6322cccf325423e4b333cab4491d2cc9b244cd808b33248,
  0x224c933ca6258e28710e1c45d29e127306d1469a1c59e55bd56a2ad1a2cd2235d3f32435cf521d6a7129d33030e61ce5a1cd3f21c959c443a3f2d6499a0e25d1,
  0x853334b24fd0747ca743df6897cad4389a243d2717daa21249c1d0e6490f7a86d6b8d541c5724cf70862d9aa83bd4d74e868b3522b30f5424d1558c91d44b17c,
  0x13f87838a1c696791a498f522666
    ]) (by decide +kernel))
    (br 70
     (chk 6 3 2 1 1 10 (p512 [
  0x4e956d11151946bad4ab548ab1b4f22259b2b25e6b96a7a88eab46b444796886b9ea2ad4eb536c0c958ca398b53d59240daa95
     ]) (by decide +kernel))
     (br 74
      (chk 7 3 1 1 4 12 (p512 [
  0x940c2b8e2b52e85306d4e8e2b5649425990941c8cc848cc0c85a32b326c9d285aa87045124e64e9525989b8e6195f28a9ea64ab59e1f67118443acc91285aa75,
  0x890743e12730a92d64a50b5c8296a4d826a527bcac5aa1f033989d2070f3dcae11c4e96ad72446b9cd9e47c298df3f0a63793c35a3e7ca1f036a9ec19457568f,
  0x9b096d52442b6624
      ]) (by decide +kernel))
      (br 129
       (chk 8 4 2 1 5 15 (p512 [
  0xec241d5ae9d0871cc8ed10e6a95ab3c439ae5090921ce23547341c5d13ad70d639a1d5a558870716aa6f2f1a687c844ead4ab7a8a09aead2744ebd552245a299,
  0x1456a6c56a45527b1aa8f9ae7b9a3324d535901202d51aa8cab4b33247a909232ad2cdab0723ed736a1ca39112d61e7a93ad10f63a84391cbfa74da4ad0f6883,
  0x73569666d122a927e7b8575987ab54da6f09e2aaf743e3a47c3cd0cd5568f7548ad2a5224c4b3849613553750ca97aaac2865aa6cf55587ba6c6496a736a9ae4,
  0x2843f0
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 18 (p512 [
  0x483eb560e335ee6ba4c2acd535d266f083bd4f735d26751aa325ee6b8ab35464956ad35a1d662d43367e139670f0731d49d1363e8e634ab66ecf19a3aa65a26d,
  0x9e270498d6f5446422e84c8ea4993e269d0d726c351d53a3289b6abdc7b8cf3245d4e8cb2b0ca6a882b55eeb5080a3295a6deeab548cd1ea334278bf096a9096,
  0x8293aa967cac5a8f72d6562b4ca494448f7808b510e7932454c62999087326c7d2649327e2799e7b38ab5aa0899fc3c4265a87a563343d936bdc7d6a64bdd561,
  0x8a1208d327ab44eaacb56885d3dc174e6b51ea49cf72229d96857918219ccf75aa64b304352d135a93aab5492126f251e41ee7d3293ab52425a9f226c3d99652,
  0x819a733565a4e86ab347d9f9ea2719a7aa3a6b875184696a83d44cf52b93c1c5aa7a8e6b54c89b355051747d9929d1016690146536f755aa427e89bdd5627488,
  0x6d11057a9ae3989d324f535491226399226a974cd3a8335ee89ab4f50cd6aacc3dd132cd224e8f76693d2624a53a1e271924849d3ddaa2b93c41d25669eab53d,
  0x3f9b8fb399d44b5253d67e21ef94442795e521f53a21ce6b5678559014442d8d33f13ab4a71561d52556866a3a55ab67e4f4c80d3434b55a4e8277a87548c3d6,
  0x9cd702726e89a1e933243886b1c50e4e912b510a2b52548984a755bdc49d8b244f55dc5696a5dc3c91213348ad26c913acfe1ea983f50f372522b8e6690899f7,
  0x9a9073d5f23344ebd6422423ece288ab4a496a7d8fb7c84753a5f90bd493926126ad848c2915587aa4c49d49245eaab6497f41c7d19a2dc4d3b37c3c1a49155a,
  0x24249d9224d21275ea668a11e53f1742d6123c90a50a4c939ad0ed526e494f5
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_11 : ClosedState 218 (0x2001020000000008000000000000000, 0x2000000000000000000000001ffe00a280088800000000000000000) :=
  (br 85
   (br 87
    (chk 7 3 2 1 3 12 (p512 [
  0xe7fa1e43c9d225352653f3b92f22a90a469f9de4efb091209ea958fb42489314ee226a12a6284c52d502265532b202772125a91a890ee6a96b257b8911b50ef9,
  0x242f71073f1432b12b91a2a43e9e80a64879ee0a2cd484b119aa1354913084140533252b
    ]) (by decide +kernel))
    (br 67
     (chk 8 3 2 2 6 12 (p512 [
  0xd7c880b25130e51118aa715a669355094e62c9444c7eb5022ab42b501388b285848f95aa4d660616694e5aaccc5089a858a668cd8096af916a2d5f259a2502f7,
  0x674e8d12d51a12551449b429cb12d6469fa0606ff1aa8ca3e809011646b4c53a54449448b546896ab440e4ab115a80a144e461b1c4c1667e9318a56a24628ca8,
  0x11d244bd966d11cc68a0a408b52b456a763a2b51548c0cf911f9388ec9e7e7e88fa7e7b2244253f5690a3d53f144
     ]) (by decide +kernel))
     (chk 9 4 3 2 5 18 (p512 [
  0xf63993d3689548a11422c4814e849d3c52e6b0f2527cddc495262d95e264be03090c280ad566032324b142acca923458b3406e898d293a4d1184ab47cb5522f7,
  0x6a4ccfc358ee50495c4d3620697ac29b2360250be4026b51cd364e91a0e235b15327b1424c8a13d888cc44fefa6a9ec89be488a0232a32b52c53725030b14186,
  0x95b0312d56cc44ae6f1d142b144d37251825699a11b31404898989924c5685958a6d13929dc09699628cd03b629fa53c4d014d8a184862a6e4a817c899192315,
  0x555316621092ca56bba6e7f25368d518a8ea629b3fc26a7e810e67744858a9c9923f1d0612d485b1a57130889e4b1214932356a4cb349fa5690c2495a5e1125a,
  0xd5393a1e26df218a689633124658a4f1d2a2919a2508aea0579344b17ea2aff15a58a4606275671f24a4951f9f8793349a90166a3b310b0a6e033f08f9e5362b,
  0x48ee1e5212c4a3912773466250e2b192628ea4f258188135490a060ecc5415028e9a48959903166f5226bda062c5fa8523492ab4d548c3c489119891218298ca,
  0xd4d1a88b13449150c0c7a892a0a9b274f56887aa747aa4b3122489a461127348e5e2c613a5e9bbd51356489c7be4ee315272468aa4e62d3c98a4f370d6671ea4,
  0x15117c1e582989632b1194d8471a243c986b4ac3d4d1349274ad1a3d9e4359ea68df420b4f21e4cbe554c54c4891054f58b4d26244b
     ]) (by decide +kernel))
    )
   )
   (br 83
    (br 70
     (chk 9 4 2 2 4 17 (p512 [
  0x1648631ac3b81d8f3274c9929515e64a2c7aa628fa5e0f6228fa28a1c3f588554cc0c54a3a62a07357f91302f89be48715e2bdf243854c3c871ff0745c85ab15,
  0xeeaf2b5f29912a4891943c87cbdea7e8551f4ff0ff2060a56a231d0f241c7ba09a2f5286488fa40bf5621ea8e8829e5512764644bfd330302a8892710e7b17d2,
  0x3dc3c58b4cca1dc21ccab142be48783b43b442c5ea829aa2570743d05444c515a9ab552a4e8ad6885d31436a0e6b09d31449254d5838be4498cee44c1bcc6918,
  0x3d43d48e83a6e91bfc4a87b91995632b12a438a998e3e808a90ba4ac3dea2248b1de262c41910f64962549aef51eb1d05f224c2549a47aa450220ab13242a4c6,
  0x4d51a4c621c44e1f231fe1ac876ac1c2b4a96aa3a6493b31458af0f6f54447d06d57b54c94a8952b5011022f8951f4961fac4c93bc842a4954465a629fa1ae95,
  0x2d4952bc5d0d23e88132
     ]) (by decide +kernel))
     (br 55
      (chk 8 5 3 3 5 15 (p512 [
  0xbcff82a46a995887bd48eab5a2990e644820a544aaa5015688912aff20462a84da20aa88cb374a4ff3d4fa2447d2b5fa1f27d0e254c744a9929b90f7fab53303,
  0xfa50912631b43d4c626889a3f532855e56b54608c118b1d26a5a354da817c9311ab21076878c6fb1ee2545d57c15523d5151ec508ad284c6368c131502f91ee2,
  0x7ea0450a0a5a95a226c3d4d5e455a6877c81850ea115e3ec3d661fec92043247cb4ea69b27a8e8faa1909132bc57accf6d50da41d236a9823d85d1f42e8c52b4,
  0x9125684a1e4d9eb3709b2455287bfc07a952a49a1f2893687b2cdfa810b540a6e205294ed2a549fe4acf9485ee09f7b879cc7e9928a9ee4951547c4b49a224da,
  0x9ea547d2848712a
      ]) (by decide +kernel))
      (br 76
       (chk 8 3 2 2 5 16 (p512 [
  0xd6487b3c84aa5a5d1b47d27ad518262a04797c835ab456c8552fb1071f60a20e3ea4705456560fb2915e2546d9a8c540d4c1cd8b2b7c83189ac521e0621da2a1,
  0x16061ee4748c4a95e11deea90732755b0320635c3cf6c920a24831606f58786d3453a1b502315f22c482b44f94391515b030816293b051035692b0f3d9e4408a,
  0xf90766aa123b8fa73274d11e98c5790726ad57c90768a068711d6288a6a95e3147ca564b354af238f91ea042bcda1462a2bc1ec3cc63fd05424438da474a8633,
  0xc53444252a688f413a564707d4b46d11df2d51ea9d1aa8193a688
       ]) (by decide +kernel))
       (br 61
        (chk 8 3 2 2 4 17 (p512 [
  0xb0ff438fd39a85630305f16aaf6a96218f90a54f92cc569ea175124ab547aac4c6224d105d6a96aaf1921e4d5325fe4ebd5162b4ff3d42629b22ca17fac6070f,
  0xa8950e6c99595f598b5354c91422cd926aa549b7b916471123992312345bfc7356848d1650bfcda1370521dfa41c829fa88c8d3a1b4ad063648927ca54349028,
  0xa110e896a8d55891f35ccbaaa4a4732862a24a4a3d46d2b56248dab214ad2a12b3516b2112aa9966c9166b112a58cad532705f5463288850a55626abdc0e6c94,
  0x6b936508e7291fa5a8f2810ad2a516ff121a59212e9f69d14245ac4908c97f88b116ff91a3ed510210e
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 15 (p512 [
  0x79aafb7c8ad0c32334c2746d174715a95a6916a255023995af90fa1167f9b44747d92a3ef95a91d7a86d568791923cc7dfab181883a3e7fad42852afd2b5a287,
  0x952bdeab108e3dc1f20ed3458d32bcb32852ad59087b897c1ce7370895a8d34aa04a89663191621210a0b0735da648d5eb12c6458a3a4307455a6d504b23e735,
  0x254b584b55f2810476a96217c6a962471632323e57bee4e1a497cdd454a42851f3ee4ed59a8b54049d1672515f150b5459a47b9021f44bea6458217f9b52a598,
  0x29d255667ac85aa2bc4165a7a8d37ea546d1ae7a9228507e4d8f51ea894256a4b47ba1e7340d2ac90b3579224da3e09157b24a12d49615e9544cb528489244c6,
  0xb2134823b048908aa91a496274629e4653187918caf1661f62ce32f5444ba285fa951074a92285588c93f4578a1224959a87eb315e4d95584a02184a92564614,
  0xd9ccd5489166308b5a9f63595a32896398c6488698c654a2cb36a90a691227a93624af583a3e9094524a8cbd5011227a95e368865e1b4b32d49d112598db0320,
  0x4a2659b54459f259bec24e14a1e730539589e3d11cd54a92c2e8218dac92d47a5082b1b490abc509ae57c242ebd4ca19232943216a87ca3b371f69bbd4569ea7,
  0x7d254912d41ad2a599949
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 64
     (br 84
      (chk 7 3 1 1 3 13 (p512 [
  0x995f19334a10af334823499f0138a2c2355e6aa2410471465aa4e8259926f22c9935c6493ccd6287158a6c599924c93613264963052342649d388ee44bed5ef5,
  0x244c52bc24caf6291a2bcc9329dc489ac43c994993a711fa3995e2bd9a35a846a9226b99a3f4af335421bd1335820abc5
      ]) (by decide +kernel))
      (chk 9 7 4 4 5 19 (p512 [
  0x3cd5112839ab0919b114164295071369424b51d5a99a474cd449ae0f2cd1096a9ea669345d4a93f27a66aa30707383916877dbe40f4cd4a8f969992775798a99,
  0xcd3cb443459af91037e992285aa1eea1668cd325ea8b58a6c21df225a8733466be52a20e6b842cd0563086ad5112608cd42c6f18c57848d77a8b588866914574,
  0x90a1e6ab346a88735d6262bfc5a9cd26a10de12ad527642648838954ace67b9bc8b18479335f23f4c935c184f636c0ca10f7354a63092b2519aa690e678f529a,
  0x8de469fa84a54809667e84160e8f8b26ba132166a2c4745a8f6722d4e62d48b6a9053f482b3e52f957822acc3d1094e9ae52c3563a7e91cd37ba1c1270facdee,
  0x47eb14d557a441234ec0c92a13270a64aac4c9829fa192fd474b543893c246890510f374a61221dfa45bdd9a6a893c145a9e48710e3360a379fad53242c56a26,
  0xabdc7d966cf68a4c669f65a87c90f3e60a7a8f57d8b50763b9cd9e6aa555e8d19a1ae15a75664695e8b07ab3c4252ac91ea45bed661f658a55010b14a93a64bd,
  0xb596a7a7e9056a9623f549355a6f957a5417d6a6a8c90e2f73ed6208a64b3c2cd6af734c318ee64a56309cc3c99269b5ccd4a8c943c495eeb17c86d24a3fda65,
  0xf516a58b5cf2b324a648b51bc827e96242435c318a6cf2ead47e9bcfb4399a0e2968bab516a631cc33d075a8d349c471945b90ac430a4269b543996a6a99a6f0,
  0xd7449a27a841344712e9016a8d621262abc16a3b8ce5f1a59e
      ]) (by decide +kernel))
     )
     (br 67
      (chk 9 5 3 3 6 17 (p512 [
  0x3c7b935949aa3b04c68e0e8f98c4a9b6a6f9398a89c46a93142632166a2a128e679ee6a8a11f4b133c7ab564e0cf1d8c68d174d58c88969a55fe05c6d2253aaf,
  0x369bc2d92df2991f21426f484b31760a41450c863295099285f2d313b3254269a45aa355291aacf2c46689a949aa3b04c3699e6323e9485ea29293f4829a6d50,
  0xa34846a2295909212349164962324950fb22c8e8fc842596267be4ae405053249a85322d4b2394b20ea5c546122cdeb31fa5aa6a9d83d18662f919e83841cc6,
  0x6960d2b54147910550ac47eb248ef70b54a897a2609d3c6319a56d2c8299214d9e477b8b5184cd2c433e4664a8606579488180fc9d26a1254fb095819bdaab32,
  0xb15ec624d630dc53238fd2d646cf93911244613dc4892ab1818951222d5424ac9c23aad5092a7ac0c8384fd1947d437523e9fc1d1d81b5c18d6281831a6aa132,
  0xfe0eff0754e91d284fb56b3c274f2568de699829968a4c64895185393343c9923260e89d2c3365e2846e28e934e4cd52ca64591dee2c47e92a19248ab49524c2,
  0x97ad59f270b5274d5285fed32222b4b536982f74a8d734c3e93615d2a0955a99a655898232464b55292855a39bddf20ca39be4a59a64e97c328b2399b44c4da4,
  0xdb032067b83699562096d50ca9522d6af91a634ccf4e8953d5fe103589d4f92655a6087f9eb3f3e56ad12a22d47d305a66b99e414b52b5ee11543354b1182508,
  0x6b99e33cb593892916b57b8991fe98a3284ac5a6951624e9323fcb13de8e34cf741cbe2744c96aff3dc4ca252a47c1f496379fed535c988fd4a8798cac46aab4,
  0x4544f6269bcfd111843267ed727230bdc36b3c
      ]) (by decide +kernel))
      (br 70
       (chk 9 5 2 2 5 16 (p512 [
  0x16aa549e9523e4fb2a5620ee83a4e68ab45aa741dce63ea54796784159a24516b1354c9304489a2609bc5699a4aad487866994951f30558867bfcd55a9f5ee93,
  0x42609620cd90a4efb2587d319dca2a564142a643154c8b52564b589212646388c1dfe0ab053f4f51eab1328fd3347d0f51ea6d7c984828f5285051eb19a0abb2,
  0x9d99b2122a33cf790be48296311092908b53ec8641c631dc82b05320ec774d52167ca4e61824ae3e5720af7095c644b3d47a93f5ae5c8e4863eb12569f906cf2,
  0xee669627aaa5fe3345d0f940626f70ae2e99a770a92659a2a4ba4862b076aa2c58a222176b48d3518d9e1f7151858219ef53051f3ee4220a7a93b1d5632b115,
  0x9f42c4760ba5892ceefb15a3546a8ae7d1353241942224356625d0e6b1548da334b107d94975112526aaa4913bbe4568f52b55262864ac542484cd32877162a1,
  0x1752b22a26a64b10399ea2b90ccf58887c55052e
       ]) (by decide +kernel))
       (br 73
        (chk 9 4 2 2 5 18 (p512 [
  0x4cad4a8569629c9f5162d4a13fd53216a8c1142649313240a14a986d2bf896d312a66cbcff588c92c5532b0ca958a20f4653555a1f3092649d24592549dce6f7,
  0x5c4ea4592284b514269a1f2511166bfc6999a5aa745496a2d5f31d095142b5304ff2b93a54c153226ccd16a50ab4c91133355a82aa4b116a3090a9c942424ff4,
  0xd6a82c45a22d51616a657c8d11a282a74f97e9e45a86892b2949e4a19ab38e89d4a57f137073fe0a27505255fa3f4ad12a56995f2a1589012528393a274797eb,
  0xa32ca493a764a4acd13fe32b5256838d3232fd33484a3ab5243054e8b31f44dad4cd04eca69f053293b24254c9490c661e2626d7fa0c66a628c83ead47fc144f,
  0xa64b4d16d7041b5d3a4d505344a97e91d43c953e47ca855a2858220c344d27c9f56a2b44955ad13e48c93a414ca950ff688fd7ca148287b3e47cc4d076887d12,
  0xa3ec7da024c8657aa74275f729548a122a7a9153d55a67c842559250aa4e62529b8caad2748a8f542d0956c84a1699297c87933c9d44d073fc1955a7f982fb12,
  0x424e8dc549dcff0be6787a2c414fa8487b4759e15acf20e899f65253c8e8c92bc244853f5899f259b8b111c414c93ea12b30ad284b332841563093d47d4ec852,
  0x509d89a0a4aad4599e5a223a8312a56bfc9e8b32b4d28ecde5623aad0e683a548e9aab3908792449d41482b45211aa955084c96aad284911fab354c9c2a4ee2,
  0x2d4b305f89aae671424ea428cc1c1f641be489acd5a77226648de5096a338fb59aa4898914fd3a4a9
        ]) (by decide +kernel))
        (br 69
         (chk 8 3 1 1 3 14 (p512 [
  0x526cde324cd54c4743c354c5508d55499a334deaf3d87c8d2270e41cb54ff2527f8d543c6d3fd5a629bccf0a16a93990850a42d519eff4a837c1552af27532f7,
  0xab072268fb5d5e4ea64244f95792a354b36793a4d85f44c669429d244284da4460e7c905354792859e9b1fe495319099a54a0e7cabc6a98d622a45aa526ab249,
  0xa10bed52c4082d459aa10f2916a8a158c1c324cad7579ec7c8a26090740dfe9f99e6a857d1390a56ff15a4a925949ff0f0ad2b8fb649dc544ad908fb54931285,
  0x19cd7152254a96aabc4fd0f5893f2bd923ca6d9e750d5579825a859b5c4d95e3f682978952849b0f2fd2bca4568435792aff0f2d5649bc8185f09d2db5c91678,
  0xa112af52441529d878da4a9aa9b1fe3fd299095247df2174951523c95cee544a912a34952ff83abc4a952249aa0d53fd52576489b2bc7918dae
         ]) (by decide +kernel))
         (br 76
          (chk 9 8 7 6 6 16 (p512 [
  0xa87a9b45d1f60b2106f82a6a1bda60e33523f0b8793f9185042a3cb4ca109a3ec1642d54a9153d4d50e66b9926a81f463218da9540480bd60a6f549051753aaf,
  0x2d5bc7d16acf26a8595e52f9282588fb8987d8785ab347d1ea66ca5f20cd7c9832919aff8483099ab5496222868f9f6b534c3c9351d8faff21e668fb2919aa18,
  0x52f70be7b8ae248ad2853548c576a90715cf7a28d50d53eb4cee3d43ea2a8f9e5313689dad43060a849eaff48c6099e41e2b291258391294b4c968fa34cb5319,
  0x96a609fe58c241253fbda063ec452a34c6f20a4160668bfc7ca0240cf9698b182b54da15c2bc3c7fa0a878832b99eb1304ee1cc7f9aab54046692b1de0e7fc15,
  0xc2b9dd374fe1ead16a3b95a549a60ee1631d414da44c0ca97f898c0ca12b4f92a44a52a7b01b9b4a1819f2549bce6d73549f9a650982828b12d43e89b050d39a,
  0x790474a9423f
          ]) (by decide +kernel))
          (br 61
           (chk 8 4 2 1 5 12 (p512 [
  0x15ab031015a9a667be4da4ed2b40c93a429eab41b64ab113a7f8a624a37b4ca96abdc4fe1e60962cf4a8509520471151482bfc509cc4e95a669432958bdda29b,
  0xc90c982c1ccd49cb17daa53a1aa5d2cc790a9568e2f92c522af0656a9923e4cf13a27b2487a46308df05928710ded55a86aad4cf28448dae27ab52b5fe425414,
  0x92495092a96266a549128e414888baf73c9f621eb5344fb0f52f8aa48cd44156a7d907489751167a7434b5443c104b6878f4fb4e492a122d5099aa42d50c9508,
  0x1
           ]) (by decide +kernel))
           (br 55
            (chk 6 3 2 2 1 10 (p512 [
  0x368c6d50634aaa454cac4150f3f47d4dd2ab3214344f91cd5a54a6c8089e4a4569129b13f4da06cf4a84d9aa35d2b051ad42152af4883e98a911646d225eec9
            ]) (by decide +kernel))
            (br 58
             (chk 8 4 2 2 5 14 (p512 [
  0xf5155089d3f5a72b1f63f496888aef91063e94220c7c9f5aa3ece63edfe2ccf2cf5792b15a830e632be4c90fa34473418f2cf04e9aa185a6b1258ae3c9b53695,
  0xca846683cb159267858936a9345fe07dbd59eb3344c94e8b1398a11dca9314b140daa91192274b132522668c935c67888ac5069d3e8836a89d354651233fe0a3,
  0x6d3e47c95c2327aac47941a0acf68a6c2759e3fc1b9ef033e4da2744eb5d665786b882b3d3a42acc7ca6c13a9b67b4482167033e4f72bc4253a7c93668a06cf3,
  0x8d12a4fb112327a9f62bcc6689e59eb303296a511fa43cfa308d47eb3d621523dca9288beb133c67909949aa2c4d33ebe4ee1e43fcd5699f2b12d4da16a66a0a,
  0xc91fa4199a7d4d415ac925bec848ba175ae344693c9f646451344175621c60a8316257bec20
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 16 (p512 [
  0xb9584e92194b5c3f592f7599a2415314d85aa6c57967297c8ff35ca38d74a84e9aa7d33506b38192313b0915ad73349493af7084c14fd07325ca4d54aabcc6a1,
  0xfb031a26d4da54424cd319f61f46a9ae634aa147a9ae7b8ad14cfb2e8fb348276cf419f6ad9b84a9ea81c3cfb4e87f8d395a54d51a4f9578614da4448cfd1cc5,
  0xc694c167644cb098c7aa128acfc82a7b29878f5424454ba2b92ca2c464b2120a5a85a9a65d948aef9578cf24a41c2733e5289c84d110f2d5ee57be46b9f2689,
  0xcae159074493692def0307d418be3696ad134a6c2a8d51ea0b230ca4ae6aa0cfa3ec5a9fa2d48aa0ed3928922747312441d3a94c94c60db252bcac2b895c5511,
  0x4a267838944cf90892a0acf688d115e878d33b8cf689f5f20dc7720e4e8e28ca62f78191940cf93447e9a27cb4cda0db1909d3f4fb253d42486d4e83b9447e1d,
  0x5f212f70be1033f64a7d1c60a571ea5d22682947175ea414829f5ee10391c15ae79222fb07e9f5920fb2541abc1c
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
private theorem m0_sub_12 : ClosedState 218 (0x800000002001020000000000000000000000000, 0x2000000000000000000000001ffe00a280080808000000000000000) :=
  (br 159
   (br 103
    (chk 9 5 3 3 4 19 (p512 [
  0xd52e4bb18f57f89d4744a85b90962f513a282f74f5215c89158c95362ccc92349b0f25996c10cb1a6dee599bc4d51d60a12474b57c9414a8a0bf4b554a5e270f,
  0x6225e3aa988ccc929922d94114190aaaa1bd47ea3a3f51da08b94892d476571105b54c2c496a68ec252f270f54f52e26af9172a90a9909f2933443eceeb31ee2,
  0x7b9628b88aa45a8ee246fd28652d0f1135d16b31a27c8d13e702344f9429235b6de474f97e8fb21cf78588e9825caa247cf97e91d3896a85a5ca785b6ba5a2e6,
  0x55a5c99250a6e12137258891326a88a2cf73e5098ec8448d35504a0c2cc94b83f4d556a63137c9163ec7dae44e9032d172449032116aa79ae92936f711d909fa,
  0x84bbed162d5ee92c444992d494fb4b885a5daa22c44e16975a88b58be4858ad10a588a168a6e123fc44d2f0b0b6235175f96cac16a5295a8d26dea22c973443e,
  0xb94b4f724abb9630942c7e91684c741957726c332e5fa96
    ]) (by decide +kernel))
    (br 107
     (chk 8 3 2 2 5 13 (p512 [
  0xeff14264a268b91755899304811924b94225d029b2ad177c8a9264873e4c916a64896318d31f88740a6c21cc97b9fa93916b324a21892be4b3439a68baae231f,
  0x58831ac418fcab99911b789b1924d87e55a5c8b3389b2062f4750f772de458599f28b43c4d172421f5521f693458f7818a52c4672ac7a9ee14a9345c847bc0d0,
  0x1ac41886206d33592c20dee3f1560ad362ad0616a8326c7e4599c4d4d33264a919f64752315a62963110b592a47031eea19a72199a1c2
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 18 (p512 [
  0x124ea88cd4c92752ad4d33244587cd8c8b5bc5c95a2b26cdf1340c2e666b5888ada6fb185b474819bc25521336daaba22a5325362d55d30735506270f45e3e97,
  0x6a6f0f785952172b528416e1646a64c937c1c9089b14afd50e3a1565c9924752d30773cb9366f9ac3c858f766a427e9eb271ea9693146a1717898fd185252654,
  0x4c91d849fb2511d26c9299a96993117b8a92cc87858a94750b4f44955a5ac450949c1e4e3f43f03f52932d389b43a2c50956156fd335722ad921214a9ac7d285,
  0x3ecb58fd928b57ab343edfb3d052a54cd2ae669bbb8b6a069b0f74d89b1c4a9afc1c3d4d3a6c929291e53d1c4d63dc964dcd4debbc3ec6424668668e91d528d3,
  0x8225566a87d3555a5a9214ad0337c941aa7ca1d317b843ad4c985860af256cb4d54c440b246a992a137c1c17a162e52519498a16509845a9d4c9266ab37c3d36,
  0x7a3e213033e6629b1f2c5558b6a6a8fbe542474c51628ebe5a613dfb250f545d2d254fd1359094384868a85fa474fd336228b49956345ee81bfc5cd5b52a167b,
  0x49540d362ac509571d26aa8c845ab46266f1a2574ab345f2a093350464956b3484d1889634c6071f2124465a8e91f50cd57c98a4cd27498a55996b40d1f2b63,
  0x14b11324475a62d4d393a4c4a916bc98a3e50369a6c484b51dd564988ed2d666894b3445ac7468cb69e16af9344a624cb33251713062942f92
     ]) (by decide +kernel))
    )
   )
   (br 103
    (br 153
     (chk 9 3 2 2 5 15 (p512 [
  0xe3d509464d72326ba2eee2330942e9e052926b91760a84a5e4e2544aad5050fa6bc9c6ba128b888d712d8289b45b44f742c2847d5c962a916a58c4454be63b2b,
  0x56bdd6d58a764a3ed233e5254467a3d4b5464a9212afa62b12128cd4e5a3e47a9730525a7cc25aa24ef58ec84aa962568971eec12c612285723d45895a5ac25a,
  0x7ba867ec9652444d78f892ab4f52d47a92e8291f6090f5a9cc87ca63af90bab3a1226c8d4251909ba8a32a1a2c4aaa7277a8b52e4285368c91154ab42d60a888,
  0x2aa50a0b5952c2c61f5b5164a2c5058f8928937e9ea8b25287a1767ae84d94e8fa16a5a9c747aa122d622a99073dc3dc774bab47aad64a26cb3a1e3d5314bc2c,
  0xa2c415ea216f5949454163e13654ac4415eb6512b0b9298720a85c954528288c7e4f6708b59c8cc252782dc41364bc264e85a3e285094c633530b187a4e7ea16,
  0x48d1920a7aa1f5d0f587a4684a3224b0524692bd5191fb31ae
     ]) (by decide +kernel))
     (br 147
      (chk 8 5 2 2 5 15 (p512 [
  0xd497468b52c45a92ea74ec141369d25e4b114a821a5ca714eb114a40c45522a68716d67210b926d060cd4546482a42a90b638a3208e4352d2a83232934b94f2b,
  0xa32d3dcc91932514e5452f1112e538b929c9b8f8a526e4b0554cd44994e20a29d6a733dc36a7a2d64a8293ece2bb053d543a9967285294f63a21e94a476754c2,
  0x52926f50b71f20a5ac948493b1d14a062a5829fb534bb448e94e14e85ac662ed6733dc5656fa0a16499238e93ece0635a95aa722682a5cf7a98a5a1c5b598951,
  0x10943bdc2187ba0b871cc4f20b534d893056b354c4aa0a7343841686b48b2a998c8e9ea3d6d36723ab4c7cb39fa8caa62d60a7953818c142d972
      ]) (by decide +kernel))
      (br 57
       (chk 8 4 2 2 4 15 (p512 [
  0x7458fd0d4488f2d11a246a5487a5a469923ed133d526f9119458591f447529879ef13689254249296531152469ae42b9119236261c48d909f21a3197bb04ee97,
  0xd13e4a953ad44988d2bae44d96a6f45c3c4155244dfa44cd78c852c4c7cc75057b8234a982c84b29f3112c28ca132f03f389f25491d24c810428d5cc3c8ea5ef,
  0x32479484d12a5621024acd4f9112a95aa9c648a95a91d3d4b93b91d15246ad4b937a4c3f51d2b4b168a3e83b382b9647d0e28c9fa549a2a711941d432121aa3e,
  0x58a3a1e48168a6a26cb529cde3442a54e991929312a4887934536b12e42c5a249a34833b8ad234b91ea92913494a52a4b9b59dc648c61d9bc2a4f947532529a2,
  0x41cf9344a9304458a1c164254c6446a3a44c8c9920b3b8c9b386f45a4c
       ]) (by decide +kernel))
       (chk 9 5 2 2 6 18 (p512 [
  0xaaa52445616a58bd4468aeb91aa91078309a254a9dfe2cc573fcdf3b0ae952b14d4c125a60bd44cc744ac15a2252b1194a12a5f24251d2c658972f590a6d170f,
  0x9d363d4d13e45a9c498aa47e92e46952a705941ca9496427ca4c3b94e2e5093f50ab30a93b88d4d43090ad1232a953bfc549ea2986b4b87d2b88514a9715e861,
  0x675387c9134947e9f254cc47d2d9dcc587a95c971dd2523e7aae76924a8ea643285758952f9109576262a6d7352d83786f3b96ec6058b44b6f547c98a132590d,
  0x20c194834e932274993e8831e5225b3b87e94a5483323a862a4548acb5d0cef674b86a99246c4d194943e696b19fe6f4ec09ef9b3a5d260a6498c120453274ef,
  0x5ace5f3529a26ea2a2a77670a14c536b193b10eb31de5f211264b95216e1642450ac44251d50a32ad4d91d0b38c90b0942e9e1217ce4e772b92bdc4651d10b63,
  0x88afd3c9b83c1443b5424e32fd1369a93b4ad194d5527c88716c43a8483598a1293192d5631d4584b9164ec24fd0ad4d821ace162b4b597be464d664b8286128,
  0x54a6e0a9da266acad2e1425896a6511120a88a5d6a1de9e445354ae82a91ae52d0e414eeb38e8973e5113fc549432daa7d342cdaf2b3fc2a5fea2a126ba6e328,
  0x9ab9395ac6b39bc649064b4c9256ff1fb3b378829fa4671f4b4393d2641d19119829057c96d634d91307ecb6263f4d78c8f964c5b2785b3bd4c8ce3c25468a32,
  0x331dda2909093f5f25ba9c4c8c91a54909238b92d4cb9bc96a123ba4e272b2be6b91913ab1c14ee20e8990b4b26491438a911989bf4d5226909133548ca127c,
  0x8d304a982c84b29f3111dc3e4a990a3232f35848a913c77212416326b16ea72f12a54898bf4a92d926254f90caad2e4ee1fa5abe4a9
       ]) (by decide +kernel))
      )
     )
    )
    (br 143
     (br 83
      (chk 9 4 2 2 5 20 (p512 [
  0xe57c4d93c2856246a1e8b54c259322c54a4884f43b46663f5a6182589669e8b53fd0ed1938559aa0c66f4f54a4d8af0f1ef451f32d166aca7b279a8874f62f1d,
  0xec5f54b3382893a94b31531145c8bbf58a45cb196917415ab1920a44553284b54152d7c862a6c60916c7ab53d13252a3248b444d96255922304c79666f52d261,
  0x294999ab45210d643a1eb388c9c2ad1a7b87fa7a93c0d17588aec0d215ac91d1431916548b151446a92a52ae06ff064d21a99b55f2a6a214ac0bfd4259c9c90c,
  0xa2e2606fc798c31ace770f058d2925eef594f533819aa2362625d4109962a7ac1252a512a5a96252b4444aa44ec84899ae87ace0a2eea09053f4c64958da9ae2,
  0xc441a7177ea06908f996890c44fd9292d40ca6bf4496cea9a2f1198a0b330de3e4c53982b8defd15bb3b15364d4b3966c506f15df246a8efd0c659c142c48d2b,
  0x6a2ea516a7ebfd451fb3109d529323f6632562c0c589ae9ea2ed30f9908d11f2ab398c94850554925227516ac7322d6311b454b890cf4d19c8d148468bf4c569,
  0x51239e942135ae9b4a12927d2745aa3491cf5fe294c9095bfad2f94f455a34304a514b437f89eb17e84d963053f47eab45a5fb31928f9264b545cfd1232867a5,
  0x27ad54e42a66a68966fd0c5398c6344892a5fe18c909fe689cd4a64d6618a59b5cb13fd164ed494f68b0
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 18 (p512 [
  0x709296d03558f922282aa53297044b5d1320a7e922c94b8689c4fd0ac5899289a2c64956c5438fdee334fd4746f2c63ee2693aacc90f9bba8e64a4448a661eb3,
  0x1ef90f7a9a1e2772543df2275832188a2e972923f493c1482c84494ce4590b22d0ea520a1c51943ac42753d82a660622c938560ad162d481864c4d16654c9568,
  0x7c91a4c513c189b278219949b379414c4a5649328b878475170f35d5334d453f4494b57ba1f271328991aa089e13252d9e1ed1192458c12a2b54e4c97b852a2e,
  0x58210e81274b945c145aa3a345fb1328235d1da99a22e4c9459fb197b82db45210a568a427c88f1320a7ca664cd4a64a6c649724a54a50dfa98a428c9f30323a,
  0xc4cdf2d745d56871f2304ad1363793d99a4a568a15aa942960a998181c60b0344d19909311f2819254f5563e5325b54a235412ad4d5c8ab295922e44cb4464a5,
  0x95fa6aae4588b12d5fe3fd722c505324d17ec66062867b9fb03938f94c5572627ca2c263037c9254b51990b5e66062cccb513be47c91936c0c04ea0c16067bbf,
  0x4d4a7c84cd632b5f29089c3b37a2eab20a5ada289969111b7be5314584ea8a7f917051a29893afd1924c94a919f2b51579e9a22c5fac11aa2c4c97eab40a54a2,
  0xb5182494a582c0c3356252be498982444f952c845a8ad2d488a0a9923516116ad504a90c956a0b252466494ab58187c99488a647e902c9999bc3
      ]) (by decide +kernel))
     )
     (br 151
      (br 129
       (chk 8 4 2 2 5 15 (p512 [
  0x8da6294b92ad37091f3319292151c27a64c90afd164294b553d15a278f5548f754ca74dc960e3d435a1ca78b883a8268982988a1a96738b8a926d3d92bd61e97,
  0x5cc54ad239a853e127ab4c29f0945e6248b142d487838c655a6c3d4ab2248b1b8f5438b50ca374d8fc0e709629ea549074d9bcb19370f136629eb0592a9c10e5,
  0x9e972838ee599572524655bfc48c988d3234b126643071a234ebaa0c3c84ca439a1e43c5dea25291bd52b9e8c14
       ]) (by decide +kernel))
       (br 165
        (chk 8 4 3 2 4 15 (p512 [
  0xa8fb424b907cec2e6127d83c8de2f329cd16464fb08d660e45dd266515a5c8fc6f8b9213dcd1054c84e6770849628cd4484c1d05908b168a2c82acccfc5d4f0f,
  0x49534ac37899324e6a9838a929c878b898c1cd78c80a66a8c5169712a8cb5c7cc5c5955b1cd2b8387ca2f8356dae9d93c45956ff69c84ab8fb1f94311c2a5195,
  0x9598a6bfc82a9a839fe41e3a4151d1dd6255c25a31905a55154d2927a9e1211967cd352cb446a32b9b168729d2f17053c660a0f783be5054665b3920a2ce865,
  0xb4d2e5396662aa64265707034d2e62be60e6b9fe314b34d4d126a1a32baddb54984869be5492b6f596c741524b9aef795a5a35d4f1dc8e9ae3f052d3dee6b8df,
  0x4d516d30a759b152b0c57c966d707c
        ]) (by decide +kernel))
        (br 171
         (chk 7 3 2 2 5 12 (p512 [
  0x31736293d16152469a6f525b199088b5ce6a22c9b15c2c5164f2ac6f6888b59905151898a99d88bb1be4469522a33b7d93622e33212c6458ad4cb44b1acd2f0f,
  0x2a4d122cb320a4152655921464219bc8c9a21f27337c254f2b2327ccc44d9094a8f568b4c971527b9a64ecfb62d6
         ]) (by decide +kernel))
         (br 177
          (chk 7 4 2 2 4 13 (p512 [
  0x71568ca5c5b1fbdc57e3a8c88ea32972acde1ee4bc1c3591622d0e4bbe5a67fd4c3049b379691eaf94589726c6aa2d4e7f90f3fda64c5ee4145b0de53c3d6735,
  0x2a4549366f1aa1cc8e4da620d5b6ab4b57c8a568a2c54a3237acc4b9fe294b4ac4ff45966a700e0ad4e463214b8d52c61e6b9fe43eced307
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 16 (p512 [
  0x64424f992a327395d6c8c9164650eb37b8d72766b8d18ca468b88b59d1743860be483b45174bc25392124650745d172d0c6c1850e77097ba2e3f167adc3da76f,
  0x2d485aa8b9d89326cb9c1c89acc529362f12e2436745eb63e4a9a188b9d9cd4e136a71192e612a29219d921354cd056be536829532546656971526884b9f3254,
  0xa8a9f5309b2a4de7fe0c8298a7fdce564752123a90cad1912badabf2524aa9d5b5c598b30d15297964a2e263d4f91693e6868b39852a2d36032a82f9345ea829,
  0xd5831656a9c2422d4fa989bc192f0745c2ba9e2949da9e43c25ee8b8fc918d184bff0e56ca1a6d73116a1cecad8b9a2e768b9362f87b4c45aa68c952599214e4,
  0xf414a6c64a0b0f3b45884d6d73212a8a865659a5c3e4e69d98721eafd0d165993b3575b20b4f95a9e4af723a304ab24c572a695a5e127f8a9a1c4b91643a6cff,
  0xdc14adc250b2a6a793609f1d43ce623a73d5a9c39adaa8a168783859b1443c74548a18b3a6d7612256ff47672534a6c26a3058c89b4ec50c4e83a2cb315b3990,
  0xed5b41c62aa248b0616b1342479139c59bece45be48eab717398912049b2c426ee62f3fc4edea8293a2752d4c8f91b5627354a9c538569cc9da6c2e4e62d48b4,
  0x3d6b7171725e4a9568fcee59cbf8cab3d0d167306f0f54155246a329345cec2b84f1f30b06cee295169b062b062c45768967132869b1f226d431f22fb9ced164,
  0x10b1195996c10cd13b9521ad6606f54a32a51f29a94ac94591d3d56751ee7132b625ab4d6d49c5b3e56c
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 55
       (br 83
        (chk 9 3 2 2 5 17 (p512 [
  0xd31454a6c7ca834f2ce9093541df2266833187941232a8952629fa1a4f543d4a43d56730529b47d3f582429520d2435599c3d4c539a65fe4145299c9925d1b03,
  0xb4466128ea63217b92523b5323a8c9532b5269e1f7672331787ccc339552a4fd3989135862be54a1c4a92853246462c5d564ad19232f741c6495648953254d87,
  0xa56ab42be43e592a96289512b133fc54b255a1f642952648f9629562954d3e56b6702aaa4855687d2856b17878c5c3d2e730494fd88a3a8ccadaeb18416cf254,
  0x9562acc1314354da46a447d159379333823a5ac4cc115d9d174b8ff226909a218d524299c21a5ec64647ea15111fab19f454a5d670f068c65214758253cc10a7,
  0xe632be29956c7886b38ecce2268ca966890ca90931585365e974f958b19575359d2ef70ab8994b10cd1318b48ee3f54b21c4ece45c59cc68bce45a98253d3b49,
  0x226a7a9618a3bc4cd1496ce16b094c498a5a8c956a7c4dab52c9e54c5a90759d022a535345f
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 18 (p512 [
  0xccb9cba2e760fa2b96d333245c8061647d3048d326ce770ca50aae0b52c95ca1205928b1fa2b4c11e4752048d325197ac0d365c5192cc00d162b40c5992dab0f,
  0x1a7e8e6b94582f4cf1e52c54a338b8b846952a515c810a53245e7301ab92823ed9a64932b31ea46e3f2e2a4179729512b038589915a294d60b97215265264c92,
  0x2a4cad71cc92a1307242829ee2a502c908d2a5ea2a64a992ae061094164a8ebddaa254ad3f5668ba5c498d148455a52909ea8eab4b5898e605e7313252ad4c11,
  0x2b67cc8656918fd0ee89c75334b41decf252664c525416ce0ab8ea5aa92268da9c84476a7352262793630532d109b24a99328c92949b5a8d15ca2dee136548b5,
  0x855ede33a2ebeb3056414b632449ad516a9845926a56882d5572522e0609b45ccc5a91640c0cb36ba2e2952154c339197b8733dd5635c0dfe870172ab3262295,
  0xe55a5aa648e91a7c9215ca4d16f718290a0a448999fe3eb04cd192a90b6b55293d27b052bef51933108b7b8b51cc81a7c953212a82b04cd2d439a64c946c0c40,
  0xb0ad4f6beb7935047662f9484e61dd7ea63e4912a4ff95860cac630f992a2230642950a12d6ce53e56a94d8c120b21076988c6a923a82a4af9498b515aff2043,
  0x25521959f75f2223ca429
        ]) (by decide +kernel))
       )
       (br 127
        (chk 9 4 2 2 5 17 (p512 [
  0x361a48d35cf545cc6a5628a51446d13631482a2bd556671eabb889468f5415235888d11a7d0a61ea77c292135cfa3f528574c8179cc2c8c16299ca155cae06a7,
  0xf560850b25121a4b13d54a7306e7b919274fd4091a2b43491af541428632b552854e1d0f247050a90df0e87bd5628b07a9a54a508489ac8b1823695d62033469,
  0x3d6a6476ce54c632a2bca528eb053190898c84a99a9cc295a2f7119219193d45293255b44a6aa4e72b938d38633bc64649563f450ca12ae0a62a6b1924217a2e,
  0x85690c633454a5496a2c4954e48cc8535345828b2427b893458992d5a22d452921344e67bd2c609563b95a8511990a2f3917952898784db44a923aa49625351d,
  0xda22c4fd19cd111944d2a68a9656324a15489cc84d115a330e6ab2a512162499cc670ee8b8bc6889cc5d35344cec112105e8124e2e0ce7716a5698da2a509358,
  0x963289a6c59c7ab4d26ab6888ea224f3f47da478704f8caae2e162449ab611dc5cccf470a58cbdc2c582988fd9195c68a2e5a9931adeaab81a1c60a62458a544,
  0x4d2132516f71095894b031aa4d8829ee6a924cd3b8d3b3aa651c918b53561293444f745869c9c8b1a67b8d3528d33f4dab10d3589427b95a9924e48c459a6a3a,
  0x7a893458fa4ac84b9957171059089b1f5522
        ]) (by decide +kernel))
        (br 75
         (chk 9 5 2 2 5 19 (p512 [
  0x680e6513c7e14c449025b15a548a93e4b2770a72d5ea15d7758e4b03558428f582c0c4144b81b1e51e6a7701ba089e2550313d052ba2c4c5419294796c85929b,
  0xb23a4a5311c4477c9a2112ab2a45d204c924c4ca2cae15c344fba39dc7e992b32b23e521648ae8b1f849a94234e6ad2a44c94ab507eb917c4ca396a414cd08c6,
  0x99cf6061ea571417aa3ac114f31908bbd2d0b50d672709e909924c8d61770fc9e93a5ac63549ecb52109554c1c4a9822a48d9093d8ebd42a5723d59252c65173,
  0xd2411d722e62e731ee23d8c2acb57ab3f03258fc2d8721ea7ec5cb32b6fb15a324f222a89513b84094a23a46e3cef3329da24cc7ed64a7272a0885a964b0514e,
  0x5250e2418288d3c8fd2349288eb919a475723e5192355b1716a8b212528f55694298b24689677daac3e992558ab2966303398ade0cad9a27cacc2cc86999dc99,
  0x2262f511a3894e3d4cd2b926ad28684942b52628493ab98b8992348ca0a3ca4d1673172294b949909294e76331648525b1947aa8f51574b15b2198c0c40cae3d,
  0xd11ea218b615c5c42d56498a724d5a2ad9
         ]) (by decide +kernel))
         (chk 8 6 3 3 6 16 (p512 [
  0xd53b44e0e9b098c4c2a5eb2d7c9133d47c8f59889c98d6e429312c3f471334c5ea50d4b8e87ea6af529509c58f50c57aa3ab9cf498a127aac40575b39d2e9f17,
  0x54a92c4e656d362433152c89dccee354b11523e562731113990a2084862273184c6a51ab444c69b458c51ea62cc54f8192115a20e699cc532092d1b50754bd43,
  0x7c9a309162648a1262c9398f52628e8b12049313cc9b9912f93ec4c41c815891a9b458458dd2716a628f9589cc5893a4693230641279f483b4e7aa6e06571022,
  0x30642264a9242d53184f59cec3e47939936cd87d34c6887a55890a3b597c86496a54bd509449cc5ad33c9a6c9e2c4c9192410b17c912a90fa39a0e3ed072c481,
  0x4669af51a27cacea5c743ecf54f4fd9aa0a8e8649aa40a2c5ad8766d0950df2731532112c3e1eb6b50c98dcc5f1311d7c931
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_13 : ClosedState 218 (0x2001020000000000000000000000000, 0x2000000000000000800000001ffe00a280080808000000000000000) :=
  (br 75
   (br 143
    (br 76
     (chk 9 4 2 2 5 18 (p512 [
  0xb07295a82d166855aa4d127ad3554469a7231670f8ec446aa069383cabcab598b540d1a698af19a97b54ab1aa3aa0255c94579f55215b0145ca940d4334d1715,
  0x88891aa85841cd47554916ad242b5345f2cd12154a16242a949d0b158ad2030b2256a15335153254f4d111668a360a15342d4598ab43e9c52b3e4810fb48d5a8,
  0x91cbd5215244cb6262d4a526b2f48df21f34915e6acad3d24e8191a89093a06b3389f2a18284b4d397a7a89ab446c15a22cc549253448d82ca49d3561f1d1526,
  0x872b33e40e566469f2d72942755e29656a980a7a2748d0e246ad6d7449032cc71509a224ea4a1e713e4d1234a989c1456a5e3dcaf4bd024b50b5987134d162ac,
  0x95313166a095345152a50b333e4e98838acc912968ad52066b95e2bcf76989d14ab554c9406d7b90ed55793525f250fa56a7aa59d8a96b8ad89be42a4b35787d,
  0x85
     ]) (by decide +kernel))
     (br 142
      (chk 9 5 3 3 5 19 (p512 [
  0xd34444da2ab4c4d51571528b1996c5ca4a06414fd669039786f45caf3f50e10e6b94cd129c415117b8cd8788968a2e539c46b93a274cd40aa492a2e53a4556b3,
  0x14c4d196d4c43da292ca5f2ab0ad4f52f6992f8c90b34cf94554a2a456a5e9eb4c14a54bf5ee9ec6489b45562bcb527e7e9a289cd56b12f4f50b8ca2aa5468f,
  0x3de6b190918084dad4fd35513250ce9693ad1548a71b43dccd998f74056aa916ad195843ab5052d4bc90e38d9c5ac0c568e2409a33f13f448e2a91826b95e1af,
  0xd132e9f94a82905878b5538b523252c045aa9cfd1130f4093d16b0544c5060a44503416fa4f6530f6882ccccb52665ac044148dcb87b936b527602616628916a,
  0xb2952be48191a4585aa0a439a47ea0a8d5c9532353a5665221c66c9d2d10e4151146572cf20a89a9c5397267a629d3170f10f44d2db190e9390f4b5437cca54a,
  0x691581c1caf0b97ba5f195282a76ba0c152f15582b3ccd19a3352f25ef7a9a9433ca582ca65640d051bd130d60c25d1acfaa53351aa90fd3052d098d75165aa4,
  0x7a8caa26094f054044ad198290c9152a040cc6b468fd5149d2d4ba4d8439727127a4f52ba186bafa359e8b21e2e67e40e5e828f74bc4dc15aa24682ea430ad46,
  0x82bdc7bab4aca5e19cd38a9fab90a57ba5e7ea0a9d0f75a9224d93a8c9fa87895a
      ]) (by decide +kernel))
      (br 102
       (chk 8 4 2 2 5 18 (p512 [
  0x13ecac918ab3e5151574148c55b2621cfc548ab91a87335787ca7aab7b8a914a5989eabcad55cc455c565b17087579ee234af408af48cad1a25095b2d9493a8b,
  0x5ad109b379a2952786f2d426e02a902696a1f211f254b467ea515e6894a1d46b354a54aa348091a7c8751ae8d21482bdc429022fc9d56528ad2ada21665aa468,
  0x111f6fd0fd4a966389112b5f6f99e857a549d12a4d9f23e67a8121e82a142e536a9908432d49d1367c966389e42cdf29168aac508b54965a688a97d8a926cad1,
  0xc0642811057ba1e1c421f0b889faad10224536a99a8568591ae664f2cc4d95ab515afb7c9491aafd42c1949b40aa43ed5a4d8952b56af926aa19fa24553339f9,
  0x49cf926c9520a3688e7e92aaf16a4abdc7c93d389364a8f95493d9a8f93edfa0a12e60ea943cf94fc59
       ]) (by decide +kernel))
       (br 137
        (chk 8 3 2 1 5 13 (p512 [
  0x343c8b0d193a1eb31566894a4daa60b2d05492b355582e66a4da0aa9528af3f47116a56a547eaa4b37c8fb3e4909f28b4690f494af2a52716a4da4a54d8d9315,
  0xa41b4fd4f59e55966d1939432948b324ab156b30fd5ca52a927437a361f05135688ab59941548951532a53ac92a68595a216a9abd52a527e5299e45d928d7e95,
  0xc926d52a524e879631fb539f8fd09522e228ba75296487ecfcad49d233250f528649ed0b54c8b9cc2b67e7bbe49f8d12ce4e549ef1155c943253d0b529ea659a,
  0x15343c9a94ec93e41ce1e88992ab13a45d5667c8c2ada2102c93ee2e275168d24648c8d29cf78ba1e40488ae4
        ]) (by decide +kernel))
        (br 147
         (chk 9 4 2 2 5 16 (p512 [
  0x120aa5969052d4ad0b9204d2a520a50d03a0a7ea9aae4ad10334644b1aa1527e95d02c9579ae42d5303e2fa2a829aab9559532b4c9488fd17b38972d52ad0eb3,
  0x5c6a9aea6a1e4165ab51fa908f788844c862a184812260b2521efb55aa411ac11e5722346d0db59528c118b9e8db0f5588d4151921ebbaa6ab7e95943c82b3c9,
  0x8891ab9324399aa35d0f2bccf52993218a91905b6a96a64a520dd293d94a4f0a54b49e514b944cd43e96a64c0c2263280881235724b56a4cd4b2b828491d50f3,
  0xd8236c154e5149494a464da324ab4ac156a2430540464a02ad20a878c953aac2d3054dad64b03081c3cfb7e9928c89abf45c92d5aa95ee324f72b6422bcf76a8,
  0xf55a94c98a8a2993252e48d10b9295a87aac56a1ea588864a2a898c8a12351912b3eae464aadab2120a414d5172952b4829b4a0982569ae7d9988d464c90a535,
  0xfd4142ae2a82a9c2859e469565c8a760d041f4b99990553c4485a3288a2a26c816490555ad452956b0854e9a67a864f928715090f20aab1535c90
         ]) (by decide +kernel))
         (br 157
          (chk 8 4 2 2 5 18 (p512 [
  0xab244860a80a94908f96aad5ee40515484fd9fcac25446aa7355ca4a5a8909691f4b52368af70f6219f33309f0f13d828f991c954ad11fa27e8a9faaf6aa1eb3,
  0x4ab59aaa2c5553211fa15f6f1ef536a887bde52216fd43cb5454b7d9c5a99243daaf75494134c52c54d543e433f064c15112429c9fb5d538d5a085cc142be0a6,
  0x330af2e6c2ad89b34e22809f2a516a2bd3aa0b264a33c1a687a951150516a9ae4c93e62a59d5b2821c4f743c9ef96a88ca94f923456a0a64c941f2af82a1ed51,
  0x536549fb3343ef60c152c14b5234cf203511529792a10554a6b333f51527b56a609e85a94d50fd56d447e89f3994be42e6c28c93a608b94652a2d4a52bd927c9,
  0xfd43c9199269a176710f52c14416a6469aaf72be7e82d
          ]) (by decide +kernel))
          (br 152
           (chk 8 3 2 2 4 16 (p512 [
  0xb92c4456857b1b35528ad1a67ea2243e6a8ca9572648b9324444c945d195295a96a55562e4234c9b3a423251997a94acbf5524bdaa0d2b91722a4fd6a8ad6715,
  0xe9214f5551573f2167109eabcad4a942a527e85a6cb316685bf5ab2d2564f6526ac64689f29f88d3447daa47d9a27555891a327daa4f95293f172a53244a9eea,
  0xa9528b4a94cf2524a4ab468f952c3e7afd046d749a8fa6d64a468792512a8d2a54a48d0b4d8af42dfa282f74860210eaf43d66d50f95593a3e47cc2d015149d7,
  0x13f216ab2a4325165995226df30134c9493a7da463ec7ba342be1ef95585355981a5455be45c9ee
           ]) (by decide +kernel))
           (br 162
            (chk 9 4 2 2 5 18 (p512 [
  0x70f740e0a56a2ac91154152d57a06d5388569aec92ad522046baac64c2cb394ed57eacc5487d2248d99a4241469205fa2064a3dcaed658d4f491c953552956d1,
  0x2188ab64a8c9aa4453f2acc93542551a3ed233ea962a1aa52abc56d9cd77e888ccc99a2b071014cc80a9d41958a5839212568d4554d3f632af82aa49fa062bed,
  0x85ad4ad12945abd156488cc5c5ca55156a91740cd52b40f630ae4af3ed162e51929cfb4ac1492c443eccf465726b85cc14c91729abed194ac554b21141243111,
  0x4a5193f43ddfa5ac5c30833c7d3568305b3a54819fa8b0c14051745c55732b11a2ce45a5ab1c15114a882a02b52b6064952d9f88aa0a2bece92a5503558ab136,
  0x2468ad6a94a952a2808fd1c5432759e8b20aab5cc0c23245bdd0b59dfa97a2a34d232250b4643aace45a52a0c14b3917154a8a4c1445c546490239c0dae41535,
  0x464c9427a46a3288a9446b04ad7ea54625fa92a2c699171505295e6abddfa3de4a3dc7ea2aa527a7bb552a3f51545ae44f60a8ca2a4555a4951741c7bad49b10,
  0x7ba7afd44
            ]) (by decide +kernel))
            (chk 8 5 3 3 4 14 (p512 [
  0x315a54d3f4a96725056c95f259cb44f47134d2ab1967159092d13a4abf47e96a90c5552ab045d24f9828a92ae2a052ad46d81a5a55c149f881caca95cc56da8d,
  0x8a8c142cd6d81a7efd25e9fbde4b2912d99aae324ad1ee9993ea61ef259f8f913f1a56a7c8be379c50b5987c967151f2b09672d27e4a9417ca676d958f916ab,
  0x7ed4e064a8ad54838c0c9b4b482952fd4659e2d4b93161b481406a7032a54a9d2165653a34ccf9e9592b6a77e8b33e65a1f30520696ad4529533e536a7b58b5a,
  0x7ca0660a945396a7ba544666664bf45290b5a967251fa08b5ac0d218294158d3f8888ac852b09a1d20a5aa6634e422d656392328591c4be2a7eaa54ab90f620a
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 135
     (br 70
      (chk 9 4 3 2 5 17 (p512 [
  0x642b915e49992539525aa5a4852d55a04409725aa75ea3ec6b52c34a4e1e4a91728b978812a4b52e6422d53a2d4af2e52af524f118c805f274d77d55bd63b17,
  0x38f52628aa3b3d0ad2d5ea3cc8449e42a5a5633031aa22ca94862a33622254d52e4c11524abf4d19396d18d1ea5aad25a17435579411c56a68aaca8a2aa09355,
  0x1d408b507e67ae42f8f54664254dcc689533f4ea2ca8a7e3c9162ac5c957435699222d6a988828f235a7f434c53a354b91326abe51107354c543d5aa4a62a958,
  0xcd62ebec689ee45643190fd5c9924cc4d5226cd11a28888cced1d67ae4d5242689fa7d9aa2e4d53460fa71a2255f66f398899fa7dae41e572f51fa7aa43191ef,
  0x9a23e824d4aad2bcca0d63e94ef53ecb52944c9929d8f5294355696b216a889c14f54fc6f464fd1ea6a86b15ccf414b6af9ee88c85722e4c5abc294fd6abd424,
  0x114e591a2668bafb0af7d94e950fb5299a5c9ad562a47b9fa4e95ad12643ec9a358fb3449667926071f43e849ab5f68cc2c3e932688d52e62a89399dc908694a,
  0xb1136095e5483dc4d9e22aad4c86f1f457ca93dd1968a95723d47b464578d62fa4e254f6ad2e5aa1ead13eca72a4af0a64da52cf32457b550219ed1204c14e8d,
  0x6b1a24b24c988689ad4759c35d8626a
      ]) (by decide +kernel))
      (br 77
       (chk 9 5 3 3 5 17 (p512 [
  0xea322e5ea3064ea54a98b324464f52caac8eca6423042095ab9274609a25c91148632112b992aac45455c9c8b929eac93c82c9423dae4274b2ab1fa7ab250303,
  0x6a754e93f19e3786f909532f2667b8cf90c757223a4f46d978a18ca943ca26476427c992c12bd028b16a4589d938b9584c97a893ca4f51723d53a8ca7eab15a7,
  0x425a290c659e2429d649f2444a924a378f2538f57c95259558a92acf90b22b4b92a4d1529a4165566799a528fa81399dc908399bccf528c9194573a8cf344a91,
  0xece4ed33988cf3e9bc4ea528ca422adf2294ab4857254a041f4ab4c481909f2c9bd88e8376744e7e4f092a62b9464ad688d11bd52172d10275733368a42b1c94,
  0x3255582764ad13e5073d852956d14842ac55c4cb683b0502484f91f333649770bf2f3e47c8a7339066787f8b1a24a8f94285f44aac5594a3d507496667b2764c,
  0x33c6894789aac97a167c868cccf9c58851e43dcb7130f24295
       ]) (by decide +kernel))
       (br 140
        (chk 9 4 2 2 5 20 (p512 [
  0x33b189529210c952aa43d592b3558a5424fd4e864ace53130d208b849526b3dcfd15284a7a7bdf54a103174f5aa2054b15284cbc88cf5561a27aae6265fe531d,
  0xa95215ed50b32bdaa55a54f77e8d5172f52124e9ea4aa067bbf43d4398ba070b24ea95292988a0427ad52a66a50c57daa28ed52391554a2c22cf2b3909093f5a,
  0x9c59903254b3345fa14a6b25452bf4c9548f52bc3995e7b1d49338a74295fa9a9031834b4564f2917749cd17e96b111726484e92aaf2e5aa172d505d9092a717,
  0x566688adfa2cd032063250339b54af388579b4fd0a53554d3f4ef3154aac4a96681a423253d1eca94bd031092ac7956a7b2124daa4c454a06d522e55a074d52c,
  0x509b1cd42965e9e82a54a2d6c61e55f2f4f66a1c4b308b56966f545642185210f664aa47105291c719096709212fd4a839a42ad2ce06d52422b566819494c435,
  0x495214c49eb128592f62
        ]) (by decide +kernel))
        (br 137
         (chk 8 3 2 1 4 14 (p512 [
  0xcaae7e3247d16aa50fa7eae516334b9093179eeab0fd5c9eaa540aa44a4266132f9a8b924297cd552324ad5bcb92ccd17e852ae5298e8a72d525425413f60a9d,
  0x5e2b4b959a5556fd15e8e84f3dd4a1f2f7126449eeb30b2192593eec2599dd561a305494579f27bb348aab49a8b32860a90cb4bdab22b52652c765213264a427,
  0x359faac3b9ea6493219ab3484f92147ba55568114a14eb315ad13ec7c8ad41566648e43e51d568f9429c47c9666494a3e4d1b0cfc669722d9f268a043b94a5c9,
  0x4f24e5aa64b9324164ee1f65ab348919a9159866acc7726b214a853acd4719a4a9dc96a126f688fb1155f55a5a95e5ca13
         ]) (by decide +kernel))
         (br 131
          (chk 7 3 2 1 4 14 (p512 [
  0xcc7ddecde2bca5324745ca2c2bcec90c9c529722b4ee7349859882279f6f51f2a119b2924282ae42e4fa7da95020e67b15c8127e9319a8ec4459972adc153aa9,
  0xc99288c0cb334494a461ac4f90a069f8f527693ae44a9a26a93b49d73290f71ad163b9cd4a40c2bd6f1ccf648b55922e4cd324ae2b4af15e399bc6695c3368e2,
  0x4
          ]) (by decide +kernel))
          (br 146
           (chk 8 3 2 2 5 18 (p512 [
  0x5b2d989669fbd47a912414bea5af53baac528a54fc8b6a8773d48955c55532115a2045c95a2b558910954453141572a50964eaacb199e2953a96c9c56a6552d1,
  0x49111aa4722373216a88b9444a54eaa45c94afd93c0c22f4d3349d5c96a335095992716709454679093d91752926b9238a5354c289d88c9d310b52bd4a2bd321,
  0xa5282d51ea45552c915657c462e951662bc7ae5d522ccb09153f4b3d86624463aa955cfc52a3a172f547467238b94745c91dfa22c9d1741927398a54449eb055,
  0xc551d9784eaac5ca95ee15acd112cecd6223d4449eb3582aa4829ea20af54565e22eb92cdfa8b0e6649563d51627893aac2acc92595f35598949ea8115e40972,
  0x19afb55992fd444a394725349bd88649d2f15b4945c720812fa4e2e472ab7eacc2b4f522452cb49d8b8fd9a98129494
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 17 (p512 [
  0x4335295336685caac3795eb3344cf15ea54abf4908d13d4f9444fd5587aad44eb344f4c87cb35aa3d439aacd54a9c459a7ea1a9227855b352f5c8fd50aa502fb,
  0xea5c86d524ce5789f95f671dd2a26a98aa2f5978cd262af4eaac22d4a55652444cf4e87b24c892755721549611dc485115ca524722e68a22354d12ce96091559,
  0x59b55213449087e68a948aa427a9a29993885a5ea52662cd2745cce7ea7e20d164b53f8ab54ac8a79d8d593a5f2913f22d5a94a644c5aa528a588a521edfa9d1,
  0x1aab322a276f92cdaa714c92d3546a94afd0b36aa22344b34c9c53a1a2fd3e4598b53f5a20a6772d4b93995e710ee389433f50b578a71dc9695558ad25a2ad17,
  0xb3154a744a929254cf1bc7abf54a388cd344245aa2e45cb54a54ac2c94a427c87345cb92d5aa713d8b302fb55f30b1214596f59cec94916485725a9cd260eed5,
  0xe49f4340aa4578770f27ea54d15599e33caf2acea1566ad0d0245d262d4459ac7d345321c449ce46884f4ca2e9fc8459a042bcab6a8cd15a9195f214c8734994,
  0xbd514fe860b2771f25bd2a35a0aa8a42670eebf95e12a77988d12d44fa1cb556485513548babd3f5c85cd3faea5a7e92d3f662d5525162ac7d0822d4991f59a2,
  0x751cd164fc792bc59e4e578ee2caad2a49c6b1f531116af1f2ab344b54c96f3545c96a47026c2c6f559647d409c420d5e598b32bd2a2553f978af908178ae99a,
  0xa1ae422ccda18b23585699aab355662ada21aaa52ac40accd14a8af0a8acdaa4553d1ad4a8eae48efd156568559e53f818ab06f558e653c0cee16aab6887b24c,
  0x13b2bc7c95e59cc45292647517
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 139
      (br 70
       (chk 9 4 2 2 4 17 (p512 [
  0x71928c893c85f6224fa35bd4112fb1f5eb2d15e7aa4f15978356625bc5aa337b3dabcde2748125a4ea6456aae3a3d47e9ea4ea949914a2bd3ab515ead2ae26a7,
  0xac88a6a8e8fa3468229592b58086095ac93351d262ab02f57a7e96ad6262bd2f4c632f704ae7e621e499232f73d87d8fb8d2028acc4b6bd51607e55a95294652,
  0x2625f4b4fc9696a1f4894453252abc919eab9668a514b0322c4b45d3d49557aa62a0bd0b0e635a4c4b4d39493a994663b0706f15e938da40b24579a6fd3351d2,
  0x4a8b51843c9f68b2fc644c835c04046f95797331465aa2bd8b0fb2e4e62975157cbc989922b6be859e42f9ac4b65e3555e951f65a9924b616877a89197996bd6,
  0x15a8e9fa5c83ed153114acd21e0251531194812e4529649f9f5ea5bdf68b0ae0f8f53ed4a6a82ebd4fd1f6a5354d329821956fb1f4d53ba547ea223c9023ecfd,
  0x3ee025c9dc891f4b38fd8997433489298732acee2c8891c4d536be42d4be4e9aa528f93f47a973130b52f8eefb2e8379dcf281
       ]) (by decide +kernel))
       (br 83
        (chk 8 3 2 2 5 17 (p512 [
  0x2c9e5f132d67e9293f4f61cd1311952dea2b5232f5592f4acaf15e68a4af945457bf49288b44e3247528979cc34d1997aad260de9385357b4c83a5689cb5331d,
  0xe4f64043ed4b464e22cd4d54bd4297737aaa72d0d154a0669c942a6031597c9c1cc1c8b259aad5328aa9a58ad2d49d12725a2989ea97aa647ca955e4b45edea9,
  0x73548a1935291aa22a7aa64d594aa43e49537902d308112ce6a55781bcd6c0b55311f642521a5a66f58ccbc32479398d32a5324844f1faa1bdc961f8f7294991,
  0x45453102a91c64227afd34d2122b0714a6ac66121e4f70e6a5988a91fac9295ea1ef293f4a53d85d3dc7950cd30f754c94949ea529ab154cabc8a8d141e127a8,
  0x6ac242b5aa54a327e9cc1f2fd5289d1021f916a53c8fd14b19495ee
        ]) (by decide +kernel))
        (br 140
         (chk 7 4 2 1 4 13 (p512 [
  0x924a6aa62c912a85952a5838a92267ba62a53563aaf24a7b852bde3a83a262946885ca854352c74c92625989aa3a98a0e352cd5ed58492144c7d9c44597deb2f,
  0xa14c489a1235a63072cc408fb4a83aa7592116fd4c4fb42c1b8f6395284342d310f2b36a8d514a5a8c2810693559252a2c37b4cbe2630
         ]) (by decide +kernel))
         (br 151
          (chk 7 5 2 2 5 14 (p512 [
  0xda66772cc85a7e99a2a7ca26264b3354c92c26ac54f983aa444cb37aa2b3509fc4d254561727579ef2d060a3aa58388ac1ce6bba4e0f73342cb7a17253ed5ed3,
  0x4a899eaa90777a877a59c452d5307649312a54322a16553412663bd2d56af2962ae811522b9f285a02991f2929eaa55783d6af0b93bec44e7e4cd52a8a962047,
  0x4041f54180afe958beb5296c91ea9f8cfad55289c1c41ce245459e
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 19 (p512 [
  0x4b92ad5efd2563ba0e4c498d4c3babdee54cb92ae7f0b0ee165317b8fb1acb325a7b9f459ad53216b253f47ebd5920ee83abcb51eeb9216359ee7d52aa6266f,
  0xa50aba3a17254ab4cbd8992b87785bed5e334b90863ab5441ea656d56355733108685acc84a3a98a4aa119f85bee7e1a683abd0e25af71ee9924cc91565c864a,
  0x4859222341122448aca65985314a329927d2cceea91aa1ab237e87d3c8afa5a99cc47d7a9c499b1f070a14095616cab63cee255670b2028387741cba294813c8,
  0x5113ed566a8fa77216425029195225b150fa8aa12d32a54b074aabc998be928498d67bb4d0b14b326021e495046a942e0e73c59ea25a649f4649563902b91942,
  0xa02812cd321b47da054b0b07d529920ee90cb54144ca5ade9fa2688dec2eb4cf6a98383ec8a3096a3ecf93f4a6ab29410d4a3890e56d474cd572310ed31f629,
  0x4b13918d52740dd527e9f65a54c9fa430b2adf67b3b8d51dc7e9f68113f40a2a568a57d8859dc6abe64b210ae36a1da61dca28f28121c9887290921648711ea5,
  0x559927c9cc5b0fc64a5ad5409c4648e2529328b2f8a514a4e8334c8b630a0440a247b9721b99a298911125994d52354592cc7227f0b49cfd2adf64b1522c9011,
  0x2ce267ad2d6a56d4722aa911360caf57107330895253199c9d25918b315d272a5f6454ab4b4fb0816494a55880a26813e4ab1cbf44c83a95d660ca90aacc90fb,
  0x6494b5a852b4e4a324b51fa38a76265f1aa2786d2ce163591d4b44eaa4b989c1c449135144d6268aa4a7aaa4a19ea898d50d55995cabaf9c44cd5259adf27648,
  0x475412d498b2434c80a5aadb996b25283771929692d32662a1c4c2cca5
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 70
       (br 129
        (chk 8 3 2 2 6 16 (p512 [
  0xd678bea727a22d0e4c5273d46aa24aea673f14f1d24256972485aa2663a34e2a5f97c1c548fa5a90551c2a51d83cbc60cfe521f43d4fa80ad5022a49522daa6f,
  0x4e074d64587c3586ba09238b173b395c2da020ae5b1d501cb88e8791b3c458952e55a6a8594c53a16cd55288e88645982b524e43c8e029591d345ef2f06ba2ca,
  0xafbdc1adae872ac829929f9ee0895a95af5404c99090549ca5a57358e92b3d5410e6c94162a12aad1fa82afad12d46a93a689d495a2e3249d3159c59e
        ]) (by decide +kernel))
        (br 74
         (chk 8 3 2 2 5 15 (p512 [
  0xa1a4238fa611ac4ccfb57c54cd2b4458ee3e4a94ae5f293987d184a7334f54087a9528a9bd722429fca5924852b0faa0abc5065a9195af92e5191215cc15ab07,
  0x7256993131ee36994de77145829fa1bd237d8689eb051eb159785cc84f94c52b9f8cf19e99a5f193e5ee1ccb9172a5325ae15ed7888af19a64bde268b0496095,
  0x8cabe232b23220b134c4f5226a76795e27e7b95f133d4fa2bccf44cf5445ae49c55cbccf0a594892559aaad15e3e54ac17d8713dc6783a66ae435cb629a04345,
  0x3d47ab3c20a7ebddaf29486162d493bd52d156fd0af93a5b058986f33c90bd43045767956b50ae55a9e2a1d53b2941d60a85b3d2f0ea7e8de97bde3205aaadae,
  0x3ec55c543e9f7131f67a90b44d9e7bc843e59ed11af110af49c67b46426b905
         ]) (by decide +kernel))
         (br 69
          (chk 8 4 2 2 5 18 (p512 [
  0x79ee5aaa521648d717c6f0f557ca49d4cc4c0b32157a627d9219992d2627ac84d14ce5e4c5130ded1838652b46b6b91131a6bc14ad3f47ea0aa926a29c75ef19,
  0x3c544552b3e60e6b86bae47308183cfcde20e732055e1faf7648d71bc9fca49d4cc44408af54829e3a66d2c9f94e9795f2d24315838989a2569fb2d7b8813dc5,
  0xa7838f53dc20aae96b213f5730167827603454a49493a91c1d331d1f22a5723987d243237d87d9f3433f5ea304ad20266aa5ae1f66aa5e4cb4c5c8b96a932a98,
  0xa2a762bc83ae4670cd1f683ae68a9d9a221c68fb2d4c119e6b2bcde0deb92d4af1a24bdeacf919af053f4a28d21f3016b85a95af7082d74d197a7e932bc2b65e,
  0x1947a99af9534569015a8f596b547a99a1c8ba9914d6aa5a20256b55297c8b97ac8c50d2b
          ]) (by decide +kernel))
          (chk 9 3 2 2 4 16 (p512 [
  0xf7a8f7324cf256d73ecde19a82911354fb52abc14a7b99e7d95ad46aa8a6b99e19e7d5a956f50b517592549aa35d56897c83dcdf053345aa0a304f2cf2ada281,
  0xf5224b238abc2395648d1232b55f233c21e3a19f1d52ae4992ada26d2267e9f6888b53247d87d52992af0b52eb3e02414d74bc332a2f714e778c92b0ee6ab353,
  0x9d1f673082b3d724655af71055c8e64e94e5493256c1cee3dc7b94ab919460819b3d075c9dc7337b442acb93b94e464b90decd1acca1f6af274b9355114487b8,
  0x9fa9aa5a6abdc33ca5809132cc142e4fb6a9ae35c48896b92bcca2e6267737aa42b5fa7ca0225b137b85cc14679054be328992d9fbdc294592fc1e5611319ae4,
  0xe5c90b0449112329679f6563ec992324497412cca44c144c8fa6abdc24ce66a8fd355ee1ccd535ab43292f7d9eeab20252ae4ee57ccf4fd2f48433d262996494,
  0x4908fb85a2aad15a4bdf62bdeeab30444cfd4747baacd556994558a52ac7e22483bec7d5787dab4c92659e7306515e7b1fa6abdc5aa24b931aa707ba0b293355,
  0x192988ba5299a7a9f
          ]) (by decide +kernel))
         )
        )
       )
       (br 140
        (chk 9 5 3 3 5 17 (p512 [
  0xc4f590aa4a59257ba546b845509a5af6d744d57559aab3958b92849d0eea9c9d311315ca522a53b070875a893dcc4254a82c9436a05721c53a4f652cf2ada32f,
  0x7d902415169d1eb2d52aa642354ab1aaad4b49ac74b90af6a9560b0e241daa9a9e455c4c49d4b2e95a96ca5660db532b484a027aa74d515d4955e699017b8d74,
  0x839094c5ee9d2767a87aa2acf1ee40a94aba187aab455a75aa2d4d53d65a951071bdaa414d51353a1057bc9cd75592d2746a935023dc812e49d9ae5ad348b0f6,
  0x9d882a96d513a28e93acca122b316a8813548b202a92754b2157c1c48ccf8ea26829ea192d74c62a17257a94c9174ad15ad51aa83cb498893204d526d9e35505,
  0xd133f45492a1cd29569facf15a528957eabc4ae9a9e86baa455a6e4a515014248196ad4de18549ca5afb3c4d666256cf93aa4b38ebdc90a16919926a8d581949,
  0x10ad88a834516a56a74b7a0b29929110ba4ea52b5968ad2a49d7e8fd2950533c52a0b21105242612964a53aa4528952b4a5909134c5528b25256acd5e40c82cc,
  0x52a860a8a850d54474c626494fd18305688b929ca58187e93b039e8a987b29657054551390a559f2716a5c8d11af279e8da172711729b4e847548939af114154,
  0x56aa64240457c1495895d4f2e1071a3f47e94f4bb984720b2b92b445a972295a2368b954c0c2945a982811b6073d1aa6494a1c502415a213a95c151554c84554,
  0x35d3b9e890aa4d13f626cf1026a92aa58ad2cc0bf051e4b5408f6d513a415134aaaca19aab9830c95526ba96560ba3890ed51096a94d3554a950f54e9aa2969a,
  0x38a6a2ae574b40c7e87b0baa990966af1a25dcd7818af2565620695d04d591a762ef030d17dd1491b5e0a0d2a0c8d2b12b6bd1495cec7acc6424c503
        ]) (by decide +kernel))
        (br 129
         (chk 9 4 2 2 5 17 (p512 [
  0x99923dcbe42cb343a04ab3887ba0f1d3d494b5c3260e7b9aa6796a559cd524a46a8e6afa7ead12a6a90eb516a50911305052d54af7102d724a495052caad366f,
  0x4b290a9678be9909b92aad4f2f0ad6b8ad57d474fd2f8584aa7f29035b54732526aa02f7b1b166bab49789643aada62847a95c2f9423e90e5a966d535c4c94e5,
  0x1728769c5707d1f9cf3e15a6abde4ed31022d4576494a9b1ea26c7d27491648b552aa60e3d4f710939b3c424a9679ec3d9a6a51ea22af56490534d4a324d333e,
  0x8e41cc652e56a9a8b54e890ad502212649eab580a56711a2415012057248a6295aa45264e98a02959250dd2754c8d9e267230a55c95a17256a8ea53547e0fc6b,
  0x6bbc948755cfc908810d342cbe3ba942fa643b852b4cbf739290517782a829fa97094c6562a45cb4d058e9670b94092a95ad42e64aa110532456d444ae0a9d92,
  0x966c90f51fac93555a0bc1f2627cbdc3e5ee35c1d4ad316724e7e87d9f23278a548cc92647e93a6989b838b5325ee42d72346f793841bddaa872f869a671d1a,
  0x143dad553271ae7e8b9cf5014c49e9eafd202a993c8c7a8b92555224b53a58fd0f585a059259c28327b3a4a959521f918f726c9526b4b1017b9253f53a608714,
  0x50c54a82a5ad5314052b1153f5ea95d1c28b2b4056a6095a649254a8b91295aa045c95a95238a19453565705389057e868c
         ]) (by decide +kernel))
         (br 64
          (br 136
           (chk 8 3 1 1 4 13 (p512 [
  0xa9c52acf20a2036742d137b99e1527d1eeab0caa55a9330f96b8faf7668b92025caa4d33460e0e244ad43ba94d34c8f935cf70af3ea6c5a9730b1a27141d2a6f,
  0x4963a669149ea92023edae93bf54a03e49f1d17e02b5344cd203254ccfc24636a9b254b552344e216ad1494af2a53a2164f484d1528c12e44e9f6fd42c96ad45,
  0x8e38ad45489a9f27daa6023f52aa515244d123e4a51f49d20f2b8099a990c22d4b33e4fd16a956b9012e466c95ee3e4d3344cd2d4101
           ]) (by decide +kernel))
           (br 142
            (chk 8 4 2 2 4 15 (p512 [
  0xa5727acada62647168cbc7b8d326df2688b92d43a89a7d549251f244d0534d0926e5ed7558f516b011297ab4c0f56a3e9c4599ae7bc2d322a4fd216b31f5aa6f,
  0xa7013d5323dd076a860be4d54d89fc04f91254047d295ee939430520e999014ce4f235492741c8394e99aa49b20e94bd494a0289a865a22c539167c8b960c1c2,
  0x13d4d74c92329e0e15d0721c2f8b624e5b0f4c12b90e9959880a268390e2cd32f735d1641cf72a41c5ee83a65f21c4651847b99af92d556af1ee7c90744c5aa,
  0x1123ec04f5202689ea7142c294fd3d55268ae4529ae7bb04558a52acb5a29aa3dc5c96a42d322cdaa1f2ad0e3e47e5f1ea2927d529
            ]) (by decide +kernel))
            (br 126
             (chk 7 3 2 2 5 12 (p512 [
  0x66781dcfaaf12b7b9bc7bb3d530b1664159f2306f59941275526894e3ddf251e0a284f527e2694255a759229c9d2a4f9678a951ca724e37a7ed73dc4eb3d4b13,
  0xa12cdf23dbdcfb1561aaaf599a22e59e52c9c1bca53555e9f87bc95f21aaaf1bd6
             ]) (by decide +kernel))
             (br 133
              (chk 8 3 2 2 5 16 (p512 [
  0x95087da267716a649294fdf65cc1cd77aaa40b238ad42d4969927e20e4b93b555e4fc1926a92d5e17c9c080d25252a496af93aaf2d20e959f2f79793f35cdeb3,
  0xd4ad8f7124cd27f2784c8496be5569512d1b60a335ae7c83ba7e33d6b01202b97d852d14296a694c94b91213e64a8099296ad4cd3e83e972b50427cb54931aac,
  0xb97a8f507289ad5f20fb57c14b9909073d4f924e929a7211ea92ae4fb6a84fc8e7d27592424f525a66be44b4fb92a93211eac11ee84ae54a4952f25aa1c2493b,
  0x8914a6aa44cd1aa9483e9f65096c8e284e266a642c92b41d4213d2b15e4a67ecf142f73e8a086ac1e02509f457a12831cad4529927baacc11252e64e979354a4,
  0xd3ae90796a94cf324
              ]) (by decide +kernel))
              (chk 9 5 3 3 4 16 (p512 [
  0x965e26c03a9457a029937c8e0e20b014949919250a02828f70a2c05927d96ad44aca12acb326b2d82a741ee67ad4fa4d972a524259a7e4bcf9294c983bd626a9,
  0x345087d1d54a598b52cd32649bc578e25c9424164e414d76485a8de2b966f516b014c8b32e5263d5010fab92d54b210c9294d31fa4e16c611a49b0f93247e4d2,
  0x285362559f232432720eb36a9c4668cf528554a52aa52d9d2ba6967273364a49df67a8529aa9a99f27918af2d497a4f0512f5a95e4ec04a8bd4a4a7e4ca0252b,
  0xb365a2bccf0da3e93a53932d12acc9132f903eb459e649f26919e838cf68aee7c9ec2d4c9949a227ed78484e9f63eb3e2683a55ea13707142cf142f920e9515e,
  0xa6c9e8cf3e8899a32748d213693d0de679a27d4a850a54b3202994e8d73dc68c147bbe47c96a9941d9a20ec925690a744a91321c7d7b89983ad42bc999392683,
  0x615641523157214e895285f245abc9e843b3cc92adeac1055b35ee678d136ae6120953e94245b54295eac10b2b98383e55e529721a32782b3c578af0725af789,
  0x922bdaa6f4ac8449e5e294b92be0e28ef91f217e56689172f20e2e4ab979be0a17245a57076ac8c57982142af2e516274d71f52a1f64e266939ae80c84d13e64,
  0xa9b44d51aa44a02509825583d5055ca94a7458a0b5cfb1727a87d29daa64c1c9387d4b65f090fa9695e559
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 74
           (br 136
            (chk 8 4 2 2 5 15 (p512 [
  0xd528736490b3453a870612d55e21c6d4cc3096aaf9f92d12152e12538cd5ac4c9095e4ce164fcaf41553257b8549ae89bdc929053096a13a2ec94a590abe4eab,
  0x2a94679ee9391351d2794a7ec909b12b929fa909a45d67a74578af8487b42c7332652054c4dfa82b3d3a7521644cfb348ad3ed052d5a23a9f22469b33caf1ccf,
  0x14b1e50519c8b1524d87c7ea165d20a3f4ca2e45707cbb291cc569fa9399e44e5233c8399aa927efd7d8fd1ec4d9fab93e6463047eabccf8
            ]) (by decide +kernel))
            (br 55
             (chk 8 5 3 3 4 17 (p512 [
  0xf86621b3e5620a84a94359360d4b97baac3595c7b9f69781726dae839947b8af83b549e4fd6626c52abc135ae57936ab0d75599e52ae4259361eda621994ef0b,
  0x3c57b54ab2b9c47b9134fccf7c889bdd15226cf52891a26cf3dcab829aafd1134cd474fea6057949aac92e4356425093f2be6684a94b382e8b6339cc436baac9,
  0x5e10e55c855e44c6a94a57c1c92bdd525649287b2d1b47b8da591f4d14dc1466889a2aad4145d1ea829d4cd6b843c1d236a99e2b4569eeab212d51aa4db34ca3,
  0x9788735d5e25e958fa5ac943e95f52c1c335f2d707d135073545797a7ec94dc246695a19ea5ca4b92ae2a325ea3dc9f9eecf1f2ab32537131535c8c9354b91f6,
  0x294c91aa64a6d2334c439362bc69937291f6b95289164bd46499e26c2a60e6792b33ce6a515c2bb26523eccf26d724bd57151727b9aa3550735cab
             ]) (by decide +kernel))
             (chk 9 5 3 2 5 17 (p512 [
  0xb63592c7b528d52747b294ea4f97832a0c730821d52290aa4a3a5e9f89e51e164b578c903445e60cbd4a13d5ed30f727a6c90966a38b3484ba1724f52c2d0f07,
  0x422a5f6849056889b538a7152af1dd2f94c9c949fa64bdd4b1307b6a94a294c9137093e6be274b51161cc8b269055494e4da9426d4a4e9526a9d4b309d5a8f70,
  0xcf3dd9214195c9d2f1413e55eab0a5be59e6ba1e0a15acf12f19aaf6baac1f4c92ae0a9d12757ca47c992f73a8fb15efd42c3f6969789ac54fd9fb3c5597250a,
  0x24a96a7e9a9927db3c6487b9aeab2e6626093c3e882abd2733c64c564a4fcf9415f62567babe132152c2c5a94b3de524fc5796af75592725e4e93c3b8f59493a,
  0x62e443929ea9f9f614cb93bb3c415727b9824142cb04715a93cf633d2f4fc9fca46b9aab31f67c8fb4fd316784f59cb36ac850e1527dc9c30bdc34d5598aac87,
  0xc47b2672f0ba34abce20c2f90db0590b5d57150e67b84ce5e93b549d1827d679470c93b8b6325291e49ed70fb09cb59a8928eb2b484baaf4fd562ac64cad3f08,
  0xfb828fb4d5054399329256b9679353e52b1ea7da562a4fd678f59392f49ce7291fa828cf4bdaeb9528b7aa4f54ad250af94a5e829f21846495e9b1f6fd489614,
  0x4b4f96b8929f74d57aac4adee51cf95783ecbd363ed253d467c9d52a590895aaca53ec2aafb35d566aabcb28874ea526ab3c6bc96470516a20b2f1dd270ca9a8,
  0x3e438922309a24f3aaac398b54e92d19c9d279eec91ea909fa0d34fcfd5695f257ba9452966979a22864a494939f6929ea4db3cd51a65784db3dea7da1c56c4f,
  0x4b49abdcfb1ec48491929f65384d48a48e5e5995ed77c8cd
             ]) (by decide +kernel))
            )
           )
           (br 84
            (br 137
             (chk 8 3 2 2 5 16 (p512 [
  0x516a897baac3b99a459668390bab8a52ad079f9012ac458cf9f96683a92ababe5a4548a9eb351564eb2468ca483826218b9679011f55ea508633d259ac164f2f,
  0xa1579672741e0a9d1ee14b073dc7b992529ccb9378c92b864a8257938b53e456a96909ef471054549f2767ca449c48a64613ed5e3781dcde279ec9116ab90ef2,
  0x228289088a3d9f467a4682bf433d079f9ee82c754a57ae43a95e5287b24c3ab24a57e83d932328ea54e8aad29452bf64a404cf2954520f238e852abc937a84ac,
  0x1fa82abcb5082abcdf07089678ad296563bc9c5a85d1f51d3f6
             ]) (by decide +kernel))
             (chk 9 3 2 2 5 18 (p512 [
  0xbca424dea6b87b99b474c4fb57a75323d41a4fa20a7a9f4fb3da743e883458ee7325e0e67d4fe52b53541f9265a8b57b91d23b012e87d1a63ecbcfb82ae54b07,
  0xa4414d51d55e9fa75921166f2d44899a5790516648abc7d9ccded50de0f98e95e459bc7b5696a06f279eead26249c7437b35aa116198eeaf24cb539866ab4b32,
  0x91a566f82c4419a7ba0b4757808a84fb1acde2a282a4eaf91894c141ccb91731d97a7ef50d67ba4526262415367a9ec82a4c7ba44909ea829053dc773989b2bc,
  0x23a295295a93f968772ccb922557257b9554752d3441f4b96b8b99f85699aaf33cb593c944952d2759efb0b5348fa52bde4215593c04b92024052b93b3cad99e,
  0x685a3a59c8e9a290e759e48468d9e5f2520244bee4e1564c8ea95883b588490ca495a42a57ac1492837aac930eea56b8569d4a5286989318e8b92acaf33e4f01,
  0xf93c548e8992948ee74ab9292b224908a54d913253465e184a11f31d4844754b01344de4ac3de4a80cbc26e5657d159e48df60a15799e418af858d144c045296,
  0x923e501379ae5e4a444aac2032f5c956a5908d742d011723e64a989ac475169188eae4d59f901a3c859e27e9acbc26642669566a9213354aaf2029a8b5909fac,
  0x34e67253352d24a96bf5574fc99bd43f6627dc9e5225af74fcf58e8c935c992bc9d33466a3a67a9451d9a568a16abe6430b09155849aac24c895592939974559,
  0x1ee755aaac4896a49dea991254ad2d2656a5f646174fd4964ea51321dd491f32d97850956f97b857b55013f59e14a4cabc1adae33cb34fcaf80cbc98a4af7938,
  0x2d4b913334525669ea
             ]) (by decide +kernel))
            )
            (br 69
             (chk 8 5 3 3 4 14 (p512 [
  0x23dc828f2289932167882992142b991b3c17256cbd135299ef710552c1d0e34c5c983310b448572609f2329842d942329aa8715ac93785aa94c92bcd133cea9b,
  0x73969929929626f709d3050e1aa870fcbe58cad0fa4987b8fce64e8b924c7b32c84a2be42c693569f2d515a999793d4742f8e6265aec589968ab4df0714e4bca,
  0x4ea651113a5c9ab2f51c6abe45a93ad19a8b93edfacf15a688ad699661aa56a627ccbd3f1aa274d5829c6421a72912f4fda7212ce3a494f9486222747109d474,
  0x1292cc4e88acbd2b529297cb4c7115a2b4de7c8b515e7315a27a74e2992221ccfb28f0523b11909f2252
             ]) (by decide +kernel))
             (chk 9 4 2 2 4 17 (p512 [
  0x597c09355992d784a267d94e8392735cf785cbc2427bab49d4cabc4c93f859fa6f5987d1c49d13a5c9ec3e9d41ccfb34d5a59a6421572398b94b5eea52ada277,
  0xf74f49fc1e5aad1fa55b06522242392260a4c3555acf2bc6795633c55abce2609a6991072ad5e4da94e62ac648f51c53292d7d772b68e9ee2ac69324d53ece28,
  0x4b53638c8523568792575f19a931ac5783cab4e20ad3cccd372f14a35c80cb5135686bab64a304ad428ad44bdd5633c919f47114aab0911aa717d8af91855bd4,
  0xed72bd3a990809eeb555b2443b5421c6b29c9f070fb35cab24c87939278387ca53254c5077bc2e5e0d4b92bc44a7f0b3f4deb31ea67921242f733cfa1367bc94,
  0xa8aa65072bc8ab2424e0ed505f2832b49c32612f7559aafd12121c963eca09f657a64c9838ab2e45f7bc2e7e12335246949f23e65a2e60ad716a488abab6520b,
  0xb5284bd3a7b95a4f19a39a52714c956d1093b560a899ee16c79224939ee3e9230b4c8404fb9394c1c5056ac2c6a9eefd439110d21fc2449d6af711321c93bde3,
  0x5e897baac3e8959f6ad0f6b534891ab41f56a569c6522b4e63a923474b54e81ed2f56c949387b8d65f0b97a9f25693e7e3792795c1c475235c8e64b5051cdee9,
  0x5e968cd908a720c71245a648c44ad4af4dc1c569124299a2d8ea2b52554ca79584f26cfd21244b2466abe7e2d4d30c97ea5e4dab44c92f2655a710ad7e9aa5a9,
  0x2bcad5a5011014849b1c55a4256acf1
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
   (br 83
    (br 129
     (br 70
      (chk 8 4 2 2 4 19 (p512 [
  0x748aac1e593404f7414879ff1119c1650152a464d880aee9899cee0fc5f444daab1aeb0a22c91a699628d734d21474205a64599f051ea8ec0426d8a35c456a9d,
  0xae8b25222dae93bdc3792343d16ff5a92f1ea4d923351a6489014a5059c8921ee91889eaa562a0462819c574dc7d0121cf56991f06b5290c7f99dee3d47eab48,
  0xa521e458f27d26c1fa44ce1ee912149962bfc91a221e4a922e3e35c9b8c89122d277e885244459363e953053f63a3fd2343c4da2dea3243d54a649ac8e91f33d,
  0x8e8f505e6ba3a8b5a8f562864a2c854d95c2c60a05915c7d2b46e7bcac8ac5c4aedec387c9891c9a90564cdaa888ce5c9b2dead2d70f230f68c91d88c3d16246,
  0xd31a687c75273dc47522549eab108b3590a82b1422dea
      ]) (by decide +kernel))
      (br 55
       (chk 9 3 2 2 5 20 (p512 [
  0xe9b06d649021ec8112a7ba447ca6d4a3d44d9a640a94cf3e89133d0a01f1b552950d29107f90f22b052a3f51d48a958a2152959834d2a7326c1cd4a42a455667,
  0x5a6a72f699ce0e254c39562d4ab8f87d2f7f848cc51d15998d856f0f2889524863b292f6ff8782aaa597a3ed323ec993347e32a0aacc291d4bc7b528c54cc15e,
  0x49515569eb1907321cff56992fd55a4495a46a9866ea6c51a72920a731a65f54552a827c9923f653311124c94a2d50f1d8f91f0979b4912a4c969a044552b125,
  0x9ccd37ea1c528f53f59250843d1f529ea43b4ca133cc931464aa4548a556d14e61b4fd51462a64a912a62b250f4087b8c943d8a569cdfe1094455a0d5ead323a,
  0x54273040ad4d629883a04ab9786116a1826d1e4c61da04ab27881232ff0da95232851a68c8c94494a46542b51922d63242aa2ad1316988eab398812ac9495642,
  0x92b5a290f7f98c5694a42bf512132649ea7b20489548c92945aab6112b52b68ad319e808624090a44aa44aa0afd3e88f992558a5254c922632225fac12a431ad,
  0x2ad31124ac654a3d4beab20a414a944a224abfc34cff33cab4655a304c53d902204cf4287ca94cf215fa252d32acc532452ab53222f093d456d1436a044756a1,
  0x4ca14951a6572a60a6a51f5a6086a7d5c628b52152a185124f6b8be12a9909a36a94369f5ee810449027a9
       ]) (by decide +kernel))
       (br 135
        (chk 9 4 2 2 5 16 (p512 [
  0x9b3e45c65fe31445bfca923a939eb2509f079785f1eb2f20e8c8ab8eca458956ff1fe8b4092f0fd3d55695294889ea19cc97fa5e79125314f5559927fc153a9b,
  0x9c205a62a8e25f3fca893a224c9389a67355a44908678f97d315ea325114952318b31192f52ba3a3f507464558b12bcc51d94859d5bbcd1ca922c7a94a628913,
  0x27476524743d294677a8c51e4c91626299c8b16aa97f9f49387eac5fe4e8ff2649d2525693a1b3c942314979f21a27c9cd32315027927ad324e8eac47fa84c64,
  0x4c5568e9274c42df054764e7f8892f8e6ab7a992214631ec928d37ac8424a418ec1418cf67904f22d293fc832f528890d3528e62255af5444ff4ca743f4a123f,
  0x4959888b264e7292a23c96a18295338412d4c9458952d5526287322a528f23f54d4f4ce95121648d2474f54546958902284b552a2c19cba5246d4f52a898cbfc,
  0x214ad1f23d8823266b4c4d29517c890c12153264c979023da8e39c9edea51fa88a0e10255982a12663a26
        ]) (by decide +kernel))
        (br 151
         (chk 8 4 2 1 4 17 (p512 [
  0x96788123aa0bd60f270c56993549d9e8f8a52d51d284c91ea93952cf20b1f4e8809019893d572323e1e56f24eb7aac829ef1f399352a45288e54646373dd16ff,
  0x8ad39ac745296245d1f5595952d5551e524e8698be458db15115a5aaa7acd4a599eb48aaa97292ac6f256487ab4ca922a7aa6e8331282202b9aad4545e4a7a92,
  0x355062e67a0af50c52a69629707494aaa872924a6895a9ed1430a2b1f11f94902b10d16096256a65a6169699328f99f29275423148bb4d1f14b05558cf22e8fa,
  0x94c54698d39493a53d56192a5b4e0e67c944e966908c58399f2b08b62887204a55ac044da0f41192204871927d3146295a996994f2a5
         ]) (by decide +kernel))
         (chk 9 5 3 2 7 17 (p512 [
  0x4d6c6493d8cc9c29d3e462d5193dc1ecad1b9057b87b2c43e4c48f2b0fd4656f19d925bc671fa7b508c92846708f190f29b589525bd5a27a67b0f195ac8d16ff,
  0x3744aace60c12a4c54a9ec911629b0c927a6887b504a7c76327aa053a4f4b112a40d0522204a11b44a922b13150aab338a0a72fd0f61dcc6325362849126d625,
  0x1dc3719893adef547c93a963b86f7d079311785285e8124e7713a429b6a200f42922470bc370b17ea0a3ccad4218a82a047e9374109d2d50248c9cbe24e3c97c,
  0x70ac3b09a1e3a9b1f258a4e4654148e3a2b4fd929414762a9155c7c8ea2e2551f5589535d1f3592b3b85abd4f703dc6511648a115d6206e5696a6352caca5a82,
  0x20d64f03c7b19c35c5c448fc878e8399ec43c7501232fd93a9421c57368954e92580919324b17e8b1404d13e51598818281a18f633ddc572c4f70da3093a7b82,
  0xa2c458a3a4e8b14745f28b7751e0a8aa9480a44c63052107d4dac4ae224a54051526d3227a7cca41ee0a9d1fa3f53b3120a3f53b1d9184ea464f24a8a901a99f,
  0x749e8b232a688a8a4ce46a391d0215c21c674741c4f0c62d54a4c8f53f4a9a0a3b234e851c6641c1f15a86465432a56a23a0b3339b3c2549b22d0249c82a953,
  0xf51ea8cdbcb4a467ad167a1ea3ba23354e69623ad33164aab1eaa3893aba56ac54722c319fa349334191933a5893bd4d72644752cae3f4a513c339162d4fda09,
  0x125849a64db244da0a6991124682c9d924144f4cdbc56891c75275a8b38289a9ef174ad7348d923dd054cd1427901314
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 70
      (br 135
       (chk 9 3 2 2 5 16 (p512 [
  0x94a848aac68c6529588d527440b146a9f4318a23d96290c64588f2fb57850a86ff2bca198b114c5ee49caf699151ab3107fa95fa98c648a90a4e8ff54bd51717,
  0xaf54bd5aa2bcb51793ee2a8291522aa97a854bd469324b13ee622a49da96a3c56332114a476322d5ead17f8a94ea2c2f9f2688f9344f215f2a5ea8cad6421f4a,
  0x204fb211aa56902f9548f52a4d31a6ad689dc3f4c92b55e3f5222a521889197b8fd1ee2b4771ed0757861454fa48876f9052cd4691f51589a0a296332110a908,
  0xc841ed5e348af24652f95483fc9d174f752962b52b5a2631f63e9a6559aa12a8aabc7bca4792ac295ea569aa857c8569128292a7a9f6af0d5445053d4fb57929,
  0xcce3e55efb112255362449b939292a63b1f11526d5e444d33de526a89c9ea3dabcb529ab39677bca5f20ba7b8deaf1a47f8d54450520a569bd5e699051acb17a,
  0x204af0d64c46b7f93aa90795ae42358fa950de3fd2149
       ]) (by decide +kernel))
       (br 138
        (chk 8 3 2 2 5 14 (p512 [
  0x62b4978a96ba0e3ecc98babcd33291733c464c52ea0223a4682abc83a6c90c4daa11991c84262bc953191f698cd642a193550c958bd2dfe8b25e47d2a428eeab,
  0xe4876a8a4974771f4b13d43b8c64da54f994c846a8631ecfd1fab1548a526431bfd2b170ee7c857b5c3b9ea6baa42855e9594b4c41d9e979054452311cfb579a,
  0x31952d749c8284d8ee9595994898b1c4e3e26a979f2828ee5d54b544c8ee6abfc1323b15cc64d83e8da5098d52194a13
        ]) (by decide +kernel))
        (br 139
         (chk 8 3 2 2 4 16 (p512 [
  0x37e841d212a69691abdea2266b9ea5f1faff42a2c2154a7e962295ea4c5074049ccb5f23f4b5295a23f4f52655215a7f95e6121442ad4409fa7f9337aac5171d,
  0xb50afd0d530a4e314d71dc6f3196d14d2a21df20fa7b0a69554bd452a621ee48a960222657b552d35df24b4d70f7899fe3ee8a262c57cb54c258511405524ccd,
  0x54d12a47b88994544eba515139c952af2adaa56896d156af90d73ed5e7b869bdc529a6ab3e457a558b1102a4de7ddecafccc4ab4d5e5589990eaf1acd3588d32,
  0xac5a9a657b
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 18 (p512 [
  0x9b5408ef7254cf57962fd07720441e328092a2f1f55e3f627050b125458c1d5e699aef55483554a5f1eacf11f33d4a43ac452ab443856d353123bfc89b150a8b,
  0x809eaaf40962204af94be4474ff829ea464f9142329aa3890110c1482c74c9444f557c8423aa544d027f9ead10e2002d51a6f547d119092968ab4c21ae7fad48,
  0xaa24c65162c6ae6299a6324537ba04d57c86995e7ba04712767fac4899eb1d326423f4ff20e679feb5688a1354f50e236ac4c518a7b83c97d1f222649aa1e459,
  0x19e489ee369474bcf715abdf249c5886f415f2f74289aa5612ad5989ea2b4d52c9053f4f97dabc1b5ee3d5623d5017ca44649053d5621f265488aa7d549dc329,
  0x47c9fa888ca6315a889137e9749581dca4a61948152cc7050638389536912d30657e848be5056a8d5414633fd32f737aa444c7aa22490f53545721578f72c5a2,
  0x845337abc4311f558a583b4cf295058a04d634c671fe5a9ac95a267b7b8653f46a9faf723e509122c4993ec144adfa355f25260a5d1073e60a569fafb5792144,
  0xb482bdc1e90744d11308db397c91304d986923549b8cc15110fa7dbd64218c432564d8c69abfc8111f558f583b4c41cc99d8928c8ab7cbdd6a1844c831912529,
  0xab36a145296aa78de56837ad49d0de2d45bcbe37c450195a6c7ea463e1b417a0430cb4ad1fa26d0232ac4997bb440dab1338f714a7ea233b1faa13789b23e88c,
  0xf635d4cda242969225ab542d4c580a04fd31d749591319c3560a811b4b10763d68a7ba572957821e2640abcb148ce437a0e18a17d4c979a72b7b8d316a69b54,
  0xf53144d98b450f662b552920ed315e4884dabc91408da69bdc5a88eccd8a3dcaf
         ]) (by decide +kernel))
        )
       )
      )
      (br 55
       (br 66
        (chk 8 4 2 2 3 14 (p512 [
  0xed2a48cf940952d562966fd11933da24092a2944747c45cff0ec8e8fc3c34c8e6b952f70d2710f67d5a850a046d0e63e9227ab558a08ea51aa7d14a3e90d6667,
  0x8c871f5323448111d40c654a1ecf92541f2ab699fe38ad4a9829254743e52b559844ac64712a5263e47cc2436952b56abdc3dc797c891528951a687be43e5231,
  0x9ec534456aa47c8c11347d4c9aa132f535d524146ba1ef9122315f24ab54da08762a64ab3b909688439823152252c741cd0e6d40b4c12ac51c4777c8952d5025,
  0x810
        ]) (by decide +kernel))
        (br 51
         (chk 8 5 2 2 5 15 (p512 [
  0x91eac10f55ab24cf4092158c52bddfe14a1ecf4cf6a8a54acd51922d5aa1ee52f92a5363f4d50fd409aaf92cca9448731aaf91aa1f30f279527b8c539a05227d,
  0x896952b544bdc4a98207bb04ba95192a93987315639a54f2255a20c9629aa530c1315fa5918a609ea9540a446487c992d33f4a933c3f55e549ee67ca4e618c6,
  0x2cdaa67abcc17ea042049b5a94a324529fa36a05a645c6314ad112a8ba04a9879192a4d36aa240f5825596a2d4d5325261cc368c2304e61cdfe95344f2182fd4,
  0x1172ccab3543d5667fa4caf0ab879a2598f91b4c12947e86d1a47cbf556d30fd39abd2a791a6598e234dea6a839863
         ]) (by decide +kernel))
         (br 72
          (chk 8 4 2 2 5 14 (p512 [
  0x525a9b18c1f49560b4c3f4da06d4daacfb3555b0f7c87b9aad344ccf0da3de56c55487a8fa255eec1314a9409cc21e47e3ad33dd4a26c2649539b4c4c9e55ad1,
  0x1e958d52ae724f1aa84a227c9852a1fad53fc7f9f4895488ea94d519221e60c5e964f22e57956611aaa940bdc84a0e425ee5090915a60bdc1e4ab34d5b0f8b89,
  0x83cad2a3147d1ac3f52a55102808559833d23b2f7c919958f67242455cac3b956f91fa438d655a04c23e49554b4c6986ab24c19c95a4acf92acb5a72432bc92a,
  0x12f1a4d54ac1ea7d64aa4508ee3e936f90f90fa6298d927da046a9091ae
          ]) (by decide +kernel))
          (br 62
           (chk 8 3 2 2 4 14 (p512 [
  0x64492a5084cb24cf82840992631326d225a60f721224cf87898bfca126c897b8c933c678653d5325092aaf1054cbde52a9099548fd255aa2644c8b2551e652b3,
  0x65aa2249936879264c91825aa6c64a2e22899305f26ab4c34d82fd2852a2249914244b244492a592424a98ab50fb20e8bb4d2a325eec1409cc4c8ba908899cdf,
  0x4c8991ee2e81132439095a89b03d57ce4629aa3dc5d02136af304574a9b43ddfe791325a9122bcf7948af2
           ]) (by decide +kernel))
           (br 123
            (chk 8 3 2 1 4 16 (p512 [
  0x2a544a96ad50e6a109b5798a254c560a65032b06d409fe0e73d1fe6d6095a3fcad4cb441cc93265fe2b55e3147f8d6951fe933b84d9fe64b14a12d50226d12a9,
  0x4968af7ea547e936d52a61e4c1318dac539a04448b5272ab368af3b898a4273105314e6c13fc4c9aaaf1fe558f6a10ab829f2b54a852d6a890ab269fa304af5,
  0xb515e89a3e39c5dfe415214d4776aa54608f69089545c9b07ab53f4c2255010c526862a95fa6114a60d2cf23044398422687629124f1124c98a50c5cda225073,
  0x568af34cb50e679528e2194d54c87350a1c5a8c63d8ee404b53ca4c1cc63b7a728915a3e5825791720b21212b544d560f2578e72d0b52b5f3250ca55bf652464,
  0x1b4
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 16 (p512 [
  0x309a254a12d42555e5aca4ab7c87fbec4aa862f0f4086322452a6c45d1f529ea45d1f25a4090ea55a95ad3688d320a4482ec5e1e7b04d0bc99628cf5aa055273,
  0x978ab104d2ad698f9304af7e9e52a3149b18a4d9343d09b3149a9511931c5c4c8878bc741aa678d52a287367dbf43ecc58393b2ce9dc84f94a8b5424d74762ed,
  0xd30f24cabcc6284b514a8bc647dbf4c507ec95198b9f69d87dc5e0ed30ad13430aacd569a6647caf878a5305fa891427b15a2646786352ab44d57894884c8517,
  0xa9e18297c5d566a917579b50e09e1f21847115b2f27b5d2a3b9a20ee4c47ce1c9e9b17e1e3f50f3463eab1fa528c90f4da813cb4c8798234caf265aa22443912,
  0xaa54c62556a7e9842baf922e44c849e6d1362529b828d644aa5020fb4ca54890a6165362bc8eca61e2562ea921ec13b84f45cd722e83cbc7c8811562e29abc5a,
  0x526432a547929840c643160e9a86ac0440c46c6b326a31502f9192adae6294c5254590c23c902a1a5c5cc61b499c5c8aacdfa870f535cc1369aa5484a98c4a87,
  0xf52a810d526c4f1b5323ed2a7712a12a9b12a6106326cfd4a8f5027914a4aa24448299e4612241e9524da652a12d3f52a5098ca92249b40bfc238f25ec47258a,
  0x1aa82aa46d1fa155aa36892a026529532508551f63d4aa4d3
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 142
        (br 144
         (chk 8 4 2 2 4 15 (p512 [
  0x9cae4e2a4a9a4e6ab4ca1c4c69a82a599e7f94b2b948c3a5f014253aa120234c30a05f23b9a27f844b451752c26df3138790f5988a9ccd312368967014ae4eab,
  0xb443abc93c3e522028121e82a2257a942055268a653ad31a2548d3414b30ce3e9670126aa1c4daa4155b35c555a69acbd0f3fca9408b32a468a829ca7b071fe6,
  0xd12ea9499889346aa48e7a21eff45cf789cd443d334b54a58889c3da23d4d5549457ca6c3e8819390e2662e294194a92060ed5117453465e2a457bd61e294f52,
  0x2672f43c948ff879ee6aaa42a5013993a5995e2ccad6a8d158c9c95ae6afa1e52d0f2a8
         ]) (by decide +kernel))
         (br 85
          (chk 8 4 2 1 3 13 (p512 [
  0xc448f544df23d53d162d10589acf733acc50ece59b02a5c4ebe44cd12ce5e47c97b44b3949aa1dc737f8a52ccd51fe93bf4988ad9626b339aaf50b17ec962f0f,
  0x2d4cc9ef94565e3f63e4b43e5018f901285fe17842bf4f962a05ee4bd013d4fd0c117e327abfca68c17fa5ed193c5c33ac621843a4e499194152b406964f97ac,
  0x2b37715d5f27d15530b195bfc294b540b4c20b254c5011810fe0b1f7bbe43450184a2a182811
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 16 (p512 [
  0x4c5c5290f7ea8621c58a2da6f91175a8fa59885232f7528c54ca04848852bd667c8d38a94b99cac439095293a8cb44578936a9f240aa457909689ee8bc9e52a1,
  0xa2ff1fa57aa5023f469a1e7fa948f92b43c856aacc2bc916aaa42950f7f9fad19385a9665785abfc829eeaf3d8fd2bd0ed54e91935a7b964578b152483c55168,
  0x2bd0f529014566a8b2a62e4641f16a98bdd0f0579ec916aaa44654ad17f93943c7b84e69f6912dfa87c5c3e55e15ef99c90a20aaf346975321e3dd2d43e969c9,
  0x9178c8b57aa04689f22047e3e49187aa4548b5295f2af0f78b8f92d2a5c54814265e14a58a055f2b14a958a57ec7e52d31fa1652b26443cd55e1ed5210c8785f,
  0x93454a931f28a8d52055e4563e87a662e0f49187795a648790e97b44579aa409fb174e8a510997a1e591fb491ea5893287be42d49d22e5e8790f98b4449da28b,
  0x5f22d55281a291520a97a2a8fcadaa162810fa329023547ea535c3e54a14a58a049787a57d169a38a4462d01408838ae7ca047397848a055e8715a8a9fa4bcf,
  0x2443cd52b578a91ea8aac4b33444091259a945983e87a762f27083a124f2bc57a65017c9624bda241c48c7ca90b15491652cbc43952af10e2c4b55289795f074,
  0x5b3d5258bc3c6a99e529a23e48ba94d1238a519ea934696204d5919178788cc5cd124b0f94ccc224295125890e73689ee2a46724af79a8b147ccf162d12ce562,
  0x21c20632a53546ba0f0914a44c543150294be48c9620fc5c2242752959c64f926d4a549173e562f72467aa322a6524548cbfe6a4569226ca97c9
          ]) (by decide +kernel))
         )
        )
        (br 62
         (br 84
          (chk 8 5 2 2 5 14 (p512 [
  0x9628d73fd6a112b54059e58845c151709b3f55f1343c25a7eabd276496a87ac5ea34c399a6c51214155e195fe3fe1ef54ca04324b52be0a7c90f27482b2502a1,
  0x1e90b24f77fa64245114c9162c9621323d4cab31057ba6691cad216481fc1ccf3e49389b3fe1e3fdee7b5aca49c9fa24480c5c474147ba5e48c4789cac32936f,
  0x9e256c92d4f733e2622dfa4147b95f2b444cf4e8495370544457cacf91074c4fd7fac4cf399ec8a84b1ecf932a0a6499e44480c9464a27053d53a45c6311793a,
  0x22d5e4347ccf1077aa62ff12a4d9
          ]) (by decide +kernel))
          (br 139
           (chk 9 4 3 2 5 16 (p512 [
  0x4bf64a0551c55f271aa7fbf445b4e2aa1116949aa52f2631529889f252cd57e92125a8b314952627db55ea15e6998ad5928fb28692bf4ff4243cab26abd53b0f,
  0x515351557ace5e48c7b2c45a9627305a93af539a54f77fc9c49cd315f4d0e2f96aa1212a6aabc898f27dc7cff1922bdaa3ed1f94d246ac0424c82b17e8d53e49,
  0x238f8c914b64b1457a3ed397ccc2cc66919a60f59196a529a6631ec264f6fb1f618c318f67d94521a586321acc3196695578a52134d07da62f5399ee9534d150,
  0xd303e6092f80abe22284cc5a6296c534d6a3fcb530464a5a69a3e314d30ecac6296a699942634545ab48ef718a19a463156a698d72bc22dae2595ed308b579af,
  0x99211618e5a9cb24d562d2c2b9264c89312d4a424254c6af47daa18a18d0121d5f451014f52d57c250212a40c1c62a4296be46ac565e102529aafd4c498c453a,
  0x1dcfb454d52be44d237dbf48a8fb324e27ed0c6a
           ]) (by decide +kernel))
           (chk 9 5 3 3 6 17 (p512 [
  0xa9e35d0953e4ad3212899fb4b15e97acdee296839a67babc20516444d7afc7c45a96cf9986b98c57284b503b8ccaf83bfc0f3052d4e6415a71f33c7bace4f2b,
  0x232b5d2328a572390114a64b1521a59254543d64288a0445a744a87e354811397c8af4ac844ac565f0722a8292d3f5154ac7da60274dc8513226ff20e20b2f9,
  0x64a1e6b8ce274eeaf3dca386121c77579ee555984dad4f510f3fd6a4b2cc2b5074592f15e953e5a6d50ad5793a992122ce4ea138c843b867b551528e8fca5161,
  0x88119c7369c7c45bfc5892f204b13185abd49d16b6d50cd34a9f30f4d84e9aa52c942d4af2964a91c143fd4a82c544093b111825896a6a8af3fd399e93af5938,
  0x27a95535545ae9079ca2b2f15f0f7c87335439abc82c7c57c3c7aa752a1a70720af724a809014960a4a62a1532795ed357e0e34cb52bdef2f0d55a8d53248123,
  0xf4c589c561e1161dc3d052bcb521e399234cd0f5aa6c2ba1e7124687bf491a1e38a8652f9082e7e0e415ae41e2a073849ead53061e22a4ea0aa58f9071cc5791,
  0x224951f7ea5a4b50534def3911169882a94c9628d37e84734dee610fb928fd5096a699cd021eb2347cae8a18fa273111642869d76633d192254fb629a73915e3,
  0x7b3eca5136995792f2bd057b8b507b7b9425a91355ee6473ec16a57cce0ed31a626e668f9fb23142459a7156a888b4c459a688ccc64bdc92a2296ad4416468fa,
  0x315ea8288fb25094168a7e85096a84c9cfd24715415aa3144c9ab153f50594abc4155e4168a94bdc62a5e9292740c3c7d88acbda633c6322c
           ]) (by decide +kernel))
          )
         )
         (br 135
          (br 139
           (chk 8 5 3 3 5 16 (p512 [
  0xe55e9912f9aa9459b54b57aa743d9fa97842c9cfd7a8fd24e2abd4d31a7314892115e48cc458891264892559255bd5aa1154d948fd18b310fd529326abd53b25,
  0x5e6a92242c648b6291546653311fa7f8b12945596a737aa52d1296a193d88a42988ff445311162b4c9398c957c2455a44458f64496a689216a87b97a96321cc1,
  0x5e0c652b24569f6a3bfcb545bd42148b8c842966ab3fc2cd567f8ff45c646a90a399562aed7350d6a97a8b10b3939a6a5141649aa55ab47f952f58a8af0ab4aa,
  0x58a50a549392257ace122d4c528662a952788c64a78a97f8b32952a35512156315ff3d0ab35ac5224f5275d52f52cad9f3510a54a9527c9ace6204a956cc52cd,
  0x732bc8b2a44a9534326aa1a5b1115e1ccaf4a4ab4a943548d5182a51ccaf7ec9ca5a5a58a7a34a7250d3352e4e294b53541fb4ba69828b3143568629
           ]) (by decide +kernel))
           (br 127
            (chk 8 4 2 2 4 14 (p512 [
  0xea91f67a8f52b4e63ecf5388bc91532a6a3d535c3cecf71eb4752e3216315414f54d905295191625abd5a22d4c916a8896264c645abd49098b9693aa4bed528b,
  0x905796a73318ee9b1fa5896a274b12d5ea3d43b1dcad399ee2c632d11f6a7a86988cf1353393a7b9aa4c95e7b12656a244863262a928131890c547da32c9344e,
  0x1427d96a63262a0962524af4c5eb270c95a9827b95e354afc786724d2d354ef1
            ]) (by decide +kernel))
            (br 85
             (chk 8 3 2 2 4 15 (p512 [
  0x3204f72548f98bbdb4d4a2943b344a08773d0d193a327724efb0e658927688d37ccc44990a4aacdea55c97d6c2fd0c47e4e7a8d13e6623e4f51dd9c929dd3721,
  0xce59bd47abec1cc9f1348be414a4da5e8113660a2433a444a9273d682224ae97dec9e1cca520a5914a414b37d20b293b89159b442252a7c8d1354f9414ee2147,
  0x65111ea3892347113afbdd2f0912f8c53f6be7bd243894a1a68a9b4ad4b44c912314ee7122a9b7a83bcbc59c8e262ce3e1361dcb3899f634dea859889b131456,
  0x93a46f54
             ]) (by decide +kernel))
             (chk 9 7 4 4 6 16 (p512 [
  0x989aaf2750920aaaa124267a4153aa11aa1327b57893c1cfb528d58fab444e2a8fa0a9b9089b2942cd42102a525452a6d6a48cb4ad1352cc9d26e1298c95a329,
  0xf7534f23056a226218fab42469ad744d9e8b12949b7e8a53f55b317c8a541cfb15a62c4c4a9325292249dfab31fa3155e1fb659aaa43f5f259cc6924153d16a6,
  0x112427dc249087b59c15329d19e0acc5459ee22c7b579221f6509ec810996aa4444d193deca9b5493d31441ee6a518a6a8a1315f70918a4dc4c4894a282b0904,
  0xb25053446abd464abc82a6c8495e32553111aa49511424c957935355ea325368108bb29a262c739788b1ed0511639cbede6aa96422a4909a23bb4c689e44894b,
  0x88b294af205eb212629691244e2a7e8d3324a17ca4484a0a1950941539339ee354a5428b52789b0c93555e813d5520b5a0a5e50a04575355a8733da22a568856,
  0x534ca50d340916af4a91334cb53ed2d10a5796a2248196ace13351250a52bd2b4d3692347c64925aec25059689cabc529f3159e84aabcb50f73e52a2bce28b56,
  0x496aad12a53caf41cfb3d4d3458c52950b3d0c52b4b552842a62670e642bd4af2be1c5417a95e8b89899116ad2cc5696a59a94458eeaf9784f63e97be5ee22c6,
  0xf5534fd0b37acb4a6c5447d5e102c536857bd65b3925a8f92d7ba5e899f62947bcb54d50cc4528a6a5b31455416
             ]) (by decide +kernel))
            )
           )
          )
          (br 147
           (br 84
            (chk 8 4 2 2 5 13 (p512 [
  0x14593bb4d5f2315e454f598a4644c2bd933148e6a325662549307a9ed5e1ff153d55a992c6424c4c90637fc84b38fbec1ec5796aff399220a68124d922759ea1,
  0xa889678b1a5aa59cdfeb5069a053a4a9121aad31a69d2866899e8fcb4fd4d99723f2105519ce6b57f83698b072cc9d7ac148384c922a8a0b3545c8095b211433,
  0x1ee33c812cc7f9ee7baf91c13a812455e2bc737f85d3147b1029d13a9519d2c4890a45526588d53d50244b4c454c927840b4e3e6
            ]) (by decide +kernel))
            (br 139
             (chk 8 5 3 3 3 15 (p512 [
  0xbdd2aff0d27a8b534d62a09fa464b53ddfed116a344438086a9ea3d4d52fc25010fb4c5ea953989925aa6d2cbb92a598c580bed5e1aa62c65a63d4b34062b2f,
  0x9aa090e64a7450c82b7ca5f6af0fb4e926314f53ed822d484a027da84ab528fb264d5294ab448432c487918a12d48a9fa7ab0450c24649aa9d1f65aabc6094a5,
  0x8ca5acc6a92135d2545501699662d46090e50cc63da04354a9a525148592b3a587b34c8716a950875aace463146ac0480c549190e59a52fd508a08f64ca04c4a,
  0xcc3d556199cc80b4c80c
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 16 (p512 [
  0x695e908b511c39b4e760567350c142ada7150b52ace7118f99e264a52ac559a6f53f451481348ff5599eb52224cab424c794088120e989cd0ab16887b3dd672b,
  0xae4a2b5052c4f77e85899c0cdfe1d9cc94b4d42d110758869a94b5a293a3d505285aa2628aa0ed315ca14c857d2d2129b3b262608fd52a8452c6657c1cf57f8a,
  0x5591f48e76598528c659c7d23406ce4bcb39acf60a2c45ad253520a69cbc54d435ab3c126a6599628cc7e5a47c9d15f25a56d14e6294d34ead5052026987659a,
  0xa963248633d1416a508cebe9d23252697293561539ac252197aadeeb302a9acd35a9561e4ab10255ad4b31563fdee304692c4e641c7934cab3d434ab31fa69b4,
  0x16969d10ed51e9ec19502274797d9926a9dc89a467ea3e7d8f53b8f7299a8889b5291aab28db3d087369154248a9746d9e9ec9d105529926a9de424d52d47c23,
  0x18c8d52ae4a354ab494f72be124c47faac55b55ea0b5679572588a7484a9a1768a7e8a5a1c956a841df626626f53f65222289d2c4465a7ed145a942d548c2d45,
  0x787926aa52c5ea444579ea8899e3b1ee8faac63929aaad14558a8220eaf3fd1559dea3fe133d079214ab7f9ee698a51e4355781aabc6b929dc2bcc91ab3b1578,
  0x20f252245595f05156528699ccab8a8ab9286319182579a648cff3548241d317ba220f6a115f1523e7faac57b569a6d0b3bfdf655907698fb444995
             ]) (by decide +kernel))
            )
           )
           (br 143
            (chk 9 3 2 2 5 16 (p512 [
  0x4cd569c84495024eb46764449534d1717d56122ab2222ae5669915909114562e9515e698d6399f650aa44e94ad10a250a2c8a8c945952192d3958fd68d166333,
  0xe5eeab1921935f8b9a615e5614a409ac8b24a1fa19a04994e880c5cfda2d7ca2c8dae254f735c41d119ea9a202af6aa46f904ec14ad3556baf9193ed4a6b840d,
  0x953e44393633cc5130d6698f616a951ec33a6eba4c50e611123e6625062612b2b7f9cc44a4a80a325051998a2620a957fa14888d795ad63162610cd31f8957fc,
  0xcac82b4413b054e5195298280a2a6ac867611715444d11a23562a252ad88ac6622b53118244b5c35d0a409ac9b1154a9524dabd32d31fa494fd4a8d144662222,
  0xa102612156a29496c860b451535160a414f996a64968af9e95a5a936d523bdc12aa540962224954d881162a910258c844952b82a2a956b829305a2a727b91554,
  0xfe2a92becd590d8c599f2136612156a1fe63314fd5087ccb5056a85a90a56a2c9110aa15883d943054c8c9534b14852d20a5a9526494d908c99c8b150e5aff18,
  0x5cf9406bf3926a54ab698a2613b054c5133e4a29aa473eebf210f90f964aa6468c9f63ee923ec94be5532023f5528c9f335968fb264b33e62a1f32d02a67323b,
  0x1072567cc151928a97a27010335099228a8b9187b2c5f6fd123a2c54515163f47ed15f64
            ]) (by decide +kernel))
            (br 153
             (chk 9 4 2 1 4 17 (p512 [
  0x24c8f50ae50aa464b142b4e26288ac25421fa58892648b9182b9dcd517c676984f58a50b4c38c04d1034edf7796a6b190a580b5c83bd4409aaaf93269abe5f17,
  0x3983b4c83a864d904f70fb7a9aea929a698a5c25a282c9519948699363549b2761257a2c5494526d16cf35e46252d322ccf20e6a9572115667cd62b2f16a2d56,
  0x7bb448390a828872ae42688f53453ad32de42a0e2a6199575f20ed39084ebdda29b13b57a12c5045b3ca5b4c42a0aaea6e4233da335242a284d345ea6baa64a1,
  0x2a42591c325534b57956f70f5368fb96a024042960ef52b69da13054e8f75587ac1c9da0f016a8cf07da74d556d9e83c84ab20a9d93a55b463241c67a0e9513a,
  0x4549cc96a0b295799e2a49b14b3565a929ea2548b2766234cc928552af9090914a4eb4ca96882648131536d333e5707131a29114165257d117ca5622290be519,
  0x2bca58d357caca58f97d931484f59191908f2b578f92967ca324a4ab88cad236bd1c0b52c646a6a528b1dda63ecd354c91b5
             ]) (by decide +kernel))
             (br 139
              (chk 9 4 2 2 5 16 (p512 [
  0x318a579a61923ba2ca154e96aec6416ad7d4da6f944e5a162528b129642fb109649071632d7dd2dea325352ee4ac3149583c2483cc49e253073e4a957b4e2b2f,
  0x95a6232c1294508865a8bcbe9424c6269555bdc3569657d194d452d43a6a6ad56998b4f431b55251928cabdee35c7cab4465072034523335848d346662d5908d,
  0x2596896a85624c821d5a62bf4d518a405aa58ad42bd6626582a1282629aa212af14a735087e960aca59aa569cc9596a4990c5696a536968b2385a98a949ab094,
  0x1f23f52d2c8a5455f631462943194061218af945662d3438c9192a924610eb3a590150da64b542d51f23d511a58d396c9438892b4ca14a9f22447b54c5532af1,
  0x2319192327ea85163ba543c8ee91589432c58f0c723354629664493a0aeb31cc3e13a5898e46224a535445866c55a862a2b09405422cd2118aa50f58cac5f74b,
  0x8d4a41c50a0e956a9cc6a99235511968b5296120fd89b24b51e49198eae8b4094308723040b152118d1644d2c15a8b2eb54f628650c64a91193f5427a9f7571f,
  0xf90693c9f21a2fd4556214aab4a50e2b5ab09142909a60be27a2c9d254d3318631f84896644b24a51134484f1
              ]) (by decide +kernel))
              (br 138
               (chk 7 4 2 2 5 13 (p512 [
  0xabe55a1f33528e97a0eb325f53968d73fdfb291122f8369e4892140e63c8d6ab2795e94a542949e8b252a99794d1b444aa43c91202f39a549895ea997cae0ed3,
  0xed4224254c64c583b547d87da47190a9919f7351420da41e7a3555a8b0a52c6de54a56321f71956d314f66b4b90bfc7a98a4bce6839217f83ed32a92869ac845,
  0x2862c5054ac84a93ec4594d1
               ]) (by decide +kernel))
               (br 144
                (chk 9 6 3 3 4 16 (p512 [
  0x49092628b2a6964f2627cd5c6a96a2b719344cac960af704f7a94b3dd0e2a6371ee5fb184ecc537070f9415193982850f5d4e44c54543a54a90e69b83abda72f,
  0xa4598fb285529d9183fcda80a5b052b4d54c4a2c94a6a123564a98a32274b528450a645ab54675f25646482b5e9b278a17faadee1174b28659d6522cf9aea725,
  0xfb11d311aaa3992b315a6aa5427421829eaa9262415192a5af431aaab9ae33ca3bfc6ba54e61f74d56e723d55335a5901b18f520e4d8eed54e450ac6ff20a7aa,
  0xd432a69647959630d53d4da9e95b1950c416324f1073fe0a7aaa646af2224d82c9dc509312868f2b83b4c20a96c65452a5f62d49ac144ea63196b850c1c1c5fe,
  0xa5b2b262425058c93628eb1c65314a9055486aab4ff0ffa58952133d4470a3ddf2b513d7ca847abee262a4a12d60e284b335c274ca50aa5430ff7b82c516ff33,
  0x202d54144988655
                ]) (by decide +kernel))
                (chk 9 5 2 2 4 18 (p512 [
  0xc989aaaa95785feeef735e9e07c7b1dd9f2d13a92855c65258084d4a97fa32a7abcf71ee7fc065b391fe2d4a9acca9969a7110811dd13142a9345097fbf6972b,
  0x4eaa683d753d59abcd131aa685f28453ebb092a6d703e4eabe0a568a91fec58984f5664bcaf4ec244a6134515f1392bdc8c9521aaff3dc4495c3f20e7bacc2be,
  0xd3102259262132f69c65131a609f0940632ab7b89b12a30aba51d1196a72d313d92a8b2f3de0e41d09678fd14289a54508ee89aac8b2a5fe1cc839624c4ae1f8,
  0xc8c1a6f94a519579a27b8b16b93589cbc2760a415aacf1f67bbfe5a44c33ce24487cb149d415193eca140962af7eaa44665e91897c2511033c8e12952a5a64b4,
  0xc3989493ab5a5abcab04f559aa53ca995709345318ccbdee09e6a86ac650544e5b2f51c89be59e464997fcd44bd9211319829aa35caf92835c5759c4c355f26b,
  0xe9fa9693d3f52d39d14ab88be45287aa53099784dc4c5a85aa049d92cbc94bfc50a764c5fe2148ca04ff97ac43fe0a997bb4424ad34b65e898a58667b5987c8c,
  0x132f25f074090955bdc4e5293ed2f5781aa5d1b4268dad797b4c1aa2860a5ac254197a26f710710750a82d397cb457bf64a34cd72b42ba9ca2da72d3f6464b49,
  0x35441d134a63262cb4fd1fa4a4466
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
    (br 67
     (br 129
      (chk 9 5 3 3 5 19 (p512 [
  0x71bd668b0ba1c86a9c50b4c86d4a882a554b48c993250a324a1254859bcce2d495464fd20ea394a255fa9a8fd1fb29cbc8c6f4592917245c64c912a45a0522cf,
  0x953147d337b85747c9fd0dfe14946a3aa52c4f74ce322326f3de0e25f05475151922b4fd22a9ae0d93b0d5c7a8ae9fb611deae579182389f4b25e4bc8ef748d0,
  0x7e8df1f948465565523ea0a4447c5db796252a5452b24a0a9664a65ee23f190a1294918f8719fa0c529bc45e3e244391c506f733acc8f8813792f109a18d39fc,
  0xbd42d9a218291ac4d54e8b11a62d9327aad4919aa9d3688c9ea64ad50a23e91ac4ce577f858a522d53b1f12f69a321aa5ab4cbe254c12b4def783a6c1e54a1f2,
  0xb429053453a10a52b44950f2fd4544a9fa8a9b42c4b92adfa9d2dc7c918b12ae3e294b1162649569d2152a0b18fb446f1627d3699c28ade35e7ea18b534467a3,
  0x612554b1f8293c2856a414d50c668ad4ad92a6266e3e5f05a9a29ac163f1914a2247508eab0d5369956a2d55a6f7b8c948c3dd43a385191c645692a0a3055a8a,
  0x1a4093a4a8958aad63eff0b50be66698b10b15a9b458a326494281103298f840c7cde4d49f89d9a925889014954f1653155855a631d4bda64d47716a58972156,
  0x8e8e9af0c152e5cf751e4ea7869d5d179185911c8acbcb3a9e1146f2f891a0a8b8e6d1cb92fc19adea2c52312b1523a05b1cd1ac12c60ad11fa8ba826f05f48d,
  0x15a66cc44684f5de4b2f2851908e388b54947e08f191c502294f94ac7c178471a7319fa337324a9786b34c2b6629124a99a7e9512aa1a78714fe3e6f2
      ]) (by decide +kernel))
      (br 69
       (br 77
        (chk 7 5 3 3 4 11 (p512 [
  0x5c3885294628a5308f94297c9f9fe35d199796b8393da634c8ca76c58772f0f24bcb25697d1f08cd0da6ff2384c902a533c409326ab346698a3ace452984def7,
  0x7929304b929919286420b968c170e7c8f94044ec7c508f590c8c6f242b99fb3c67a462cf2303f472762f69a3e48c9929467cfda2ff16a8c82713e5e67897b3cb,
  0x204ad10747c6f5a9332755b212ae2
        ]) (by decide +kernel))
        (chk 9 5 2 2 6 18 (p512 [
  0x297c3eb16398ee2f93c3f5726f7b8b1284f73f41731d3554a2d45f304514e8a5144c15089527450c747d58c848ea028891d202b548e2a2e491982b17ec5dfed3,
  0x67e5c9a1843160e2b4e640be48e32555314033babcde3144718c912645a8997cb348c8778b9f26112152a0e15df2952dbdc4bc9fc857220eb92d4528d5588274,
  0x2be32b51f22e5663e535579ff0522289a342d4c98c98a1254758af948492d0c90c655e1298ccbc50e5eb3234bf732388ec64649aaad0ad8c942b519e294cd0e6,
  0xc8a8fd545014654391c7c83d1c6faba7f1757bfc172713165e9f90214251481628c6544faf914ab306d2b56719579fe1f2af17cff15a5995f190b33898a4bcb1,
  0xb013d51114289b062d5aa4c53b6793b44e8e505052025c89956a7b638fcd456883a12a5354b523e2bab54233c12ac4d52de96c7d2b19031d9caea1b06234fd1d,
  0x6f0e91cce2e0bcb902f3054ac50de3986693532629c422e4d175431922e334733e54267bf459a4502af0b97d8d550889a84fb1a62e2c48b96206a84e2345fa19,
  0x73232866a8fb4c9013e480a4b83227475097b59c3be0c7aa325cc8d473eeae570de162fd486525c8fd2e67f1f20228a5cc0519a18a1838514b980d0c6a9726f1,
  0x94c8c90c1c6a92a2a9fa35498a12a128a6aa56431967827aae9cbf47eae43997225a82d8c82ca53d2e66aa187da0e95142b98cc8466a0e8ea26f98f852b14a11,
  0x5a89e1424aad59e162a516323324d745ca17e98a83acc948727c87cb141cc66962e646464a29aa91be6662e482921809f63ece231cbc978b33f62a308b33ed25,
  0x13aad2e5333ec5cade2b69e6f14a5a92346471909f2cf192
        ]) (by decide +kernel))
       )
       (br 57
        (br 73
         (chk 7 4 2 2 5 13 (p512 [
  0x69fa89278810762945ed114a60a62474992f73b58da259e2f930f5475a3079387745c318efaf7bbfc2d4a54a9ae26223c5dee999bc23ad11ad6a649ee379f2cf,
  0x1a63ba0e287171dc9ef70d15a8fd2548107c7dd0e2e275433b8c1294839dc3
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 17 (p512 [
  0xa8f71dc9d1c58214a50abc5330471449af171fa629ea3b8c544d017b9a61fb171135790af734d2a42cd34888ea2e6f34d42f94086b11f63d1713b26a3c9da2ab,
  0x2eaf15e5063e47d0b34c9e1fb2547e2ef70712090b3f62e294912164f21717235ee09f2f2bda66d2161f8a52342cc5d5e777c8ff34c7119aa50b2268ee509725,
  0x939ec3da94a5a4e7ba24d37f9316b915036c7c8fc5c7730a940e317ad84e8905e49cd38b8939aceeff11797b5c44a0aa694af790827cbc6689e898a0bf54b34e,
  0x11a1fecf1b5f6669a6473152a45d2f4d4c528a5899e8d1f64c9ee6290752c14839eec90958bb4df27722a4494a425420ea892962247c8cc245063e37c45ee454,
  0xe8f8d38395a5a98c1e8ba19cde81508a394b0b4d4a290b308ae630e22b9b44d5f68926a698d344889508a138a0532f90c2274a57d84659f2f41d2725f0b0af17,
  0xa9f6698c5a2a2502568c647d4b2c4c50818fa2e454712359e58bec7da3e47cfb5898a3151f3dd4b050e240b541782f8bb4d2a08389ea68ba94859419da26d505,
  0x2d19425a63ec7d943151430947c7dc45322546a9fa08c652d0a56993a593245296218c393248937a84405429920e7ea5a05ea541e162b8fd8fbed03170f54045,
  0x6f49c6120a49a98c64bc8f9f72751e7620a3ee4e7b91ca98c707928c150c6493a0e49e16d312548507528fd1548d0de84a8632216a57d8fb494a15a90729e83c,
  0x12d3352519e36d0c88a5b1f093a0e99132652c4e219f1541d114688fd4d0985bec8391258507a49437a8633ec528c70b92c14829ee42e1260a847a8
         ]) (by decide +kernel))
        )
        (br 51
         (br 87
          (chk 9 5 3 3 5 18 (p512 [
  0xad298fb352a244859a618cb3b79843b12acd83862a0c1860e8f9f4858d38ba3e30a24588cd184d5378fd335064f4f55590769a541d67230a443e9131ea8502f9,
  0xde6998cab0c62c956a50ba9130a046787d20c4193d4ecc6a111f30a45aa20d5633c69896c5d1347e72d52164cd4a36809ca7630bcb0a43318faac7a8184a529a,
  0x294cf90bec8a0b6334c9448a11cc5c8e9aa678c6b33788316c158b345e4e0e49ea519a165064aa741bc83598a52ce2ea10952cccf839077a98cfa19e58a0c418,
  0x912d390a544494a29509508ab15c697d85d354404aa31a956613a1eb3cab4a8c518a2caac91a12a120ed3083679aab30ae4e92d42d4134e2f2119e9384ea962e,
  0x945df62c513889aa82855d9dea8d0de919ea3d4b66311a31a3e7dc1c8f8632cd154460e44c2c99859c15098393b2cc9d967158fc64369626a9567131e7f82f36,
  0x6134de7d8d53e8d3065699f683c2d1f0f596ccc8fc8c17a168fc654a2c4572e4ff6091235467855c9d3d1719e5cbed2320a7e94a415ab6314a135987d48cfb08,
  0x1852105e30b548294a648cf6a875246a53245cb545633cb909a841d46152a44629a
          ]) (by decide +kernel))
          (chk 8 4 2 1 4 16 (p512 [
  0xb0ab4a9031713c9d82f24e2ea9bdcde2d491a02ab354a5127278c68b9172846b558a52d5622c60ed10ab8ca0e7d8b12e4499eeb51a28527885a98a531a55fed3,
  0x9a4cc9e8318c4296df29b1076789f97ccf999fe44d013fcd755a4c8592a7c8cd6a8952442694d564c4a109ed145c31c1cd74986094c61409bc68902294b18b8a,
  0x6162c94cd3e5195aa563e2d5177f8c5122c128423f198ea16a52544a96392a2eb31ae28450b14718fbe502ab105589aa2594a7f8b617c13cbe7fa0da22146d1,
  0x45c83a2f531425c94a6786494ab53069f7b05689a6680842ccdae2d482ac65aacc334a64e8da3092545d22
          ]) (by decide +kernel))
         )
         (br 87
          (br 64
           (chk 9 5 3 3 5 17 (p512 [
  0xb93b3531857699091f4cd44450a0e7d8deb345c59c04098fb8bbd6160baf50524c266c2cde69a542aa24354cd859f41e8de3ca85f220ed5224f50d532954e299,
  0x6c378e3391e5420b6b1334828ab9287d8fa9438a85fa3f4319a6f540522f91f641c9148cfb259172d86496ab32542ccae83a851f1426a9922027a8f2b33046d2,
  0x30b3cc93e97491865598ab2c52a369c43c9a622e830de89248c5608ee1ea5b0e4c1314d33e9352c4588c6184d53790747d070519a3898afb09238aac83b4d2a1,
  0x33cb319a5999efd4492416a3ba949524efd12a7d8b966c11726499e558ca0aecf4a85534c449228398317122b30f28ba848a0b525a7a9ab216790555a54c2254,
  0xc5b2ccde45c6a992b33092c7f9ee91aac5092a142412562e0b23b8d295404a1228b322ea13782ad4a67a54c2076b306d2cdfa356163545769c5cfa01a445a717,
  0x16c890da5894a0b552bdc2f107369130b41c5c7b8de2bacc3e83d5092224566c90d54186d5992a1ee83c5
           ]) (by decide +kernel))
           (br 124
            (chk 8 5 2 2 4 14 (p512 [
  0xab1e773f64a23602246c50a54458a8d11a4cd064488d389b49894f898e27aa541de16fb0a6a18b88d2947e99a3091a3486a96b3933469248379238538a563eab,
  0xae635090b0fa63166790fa3196cbe9663b9845995d320ee611e411cee568e299368610529850b83b4c1b4c242d3250c152a1430b12a3b9d522d52de4769e53c4,
  0x1e4771c4609744aac48fb3c2a8f2308615a87d6988bbf50b1845edee8f8618986115539988
            ]) (by decide +kernel))
            (chk 9 5 3 3 6 16 (p512 [
  0x9488928ad8a9351122a6116a37c744ac1431a1648bd4929154955a07d4ac14aa444c21312ac9d0b7a95c3d6f619e319547124e57a594b378c91bd4982b5532b3,
  0xfd414a595daa5282ab543d2e4ea791f64b632a1a1627a8cb5602296126150912216a53546ac2432c443559e8294a6d061528d2554a81dd4a348c93a91d309732,
  0x31a2ea10f567a2a448b13ed4a50c96332124242cc2184aa0c2848bc8f9b47d0613ead45a907196a9351c47d16a5722a75203170ca495173ee2a354a57eca4454,
  0x8983850c9d9e52c960a05593c948d0fb0705b234ab3356a82c7ca1bec6686d569c49292d559457dc2e221f6f54146a94a829245299e424b27dcec418e219471,
  0x4b1558b52acfb00ed322f431ff3519e1647d3ecaba58b7137a8b514a36b4c369c48b9a6a09f70b8497d0f5939fefb284aa8713fd42b3c1c7d16a17327839131f,
  0x51b4b1304a58c83068a7fc7cb3a3f131f44494a58875072e51a1f5a341d331123e7d913585319a9a634ca4bec572fa9d94313949722943fd4a5b588cd1f685a9,
  0x8e26839a7090a134e5a7da461aa912c4da2358229512fd2162ca6299889304589f6a57e85296275286131925a5c93a5a8491c4da3f562608b152a0e174b9274b,
  0x42d311f62cadf2720f330ae5a9f47d9ea948ab13394a352f1566095b0b528c1142ff4c8a523eff41d0b58c549896a1b489284a54
            ]) (by decide +kernel))
           )
          )
          (br 105
           (chk 9 5 3 3 5 14 (p512 [
  0xbc9e379e455a14a78b54c65e2d60e1029493c7730a7224a4f1dd0af77c9670f73690a471f44296af91625c92d1b54327e7fa0ed71f56a41c54e5f054ec852a9b,
  0x3a315f2f513a3fe467b912314b57cc05020d71751d2f27a3bc9c59c9ef520a5ac05a2ab24224c578e927266029889d09c4f8c92517d311bcff24e7724b3f7b80,
  0xc5294b10a52788937bdcda266d74647ea628abfc424b5279eaf91ae7a9fe8c87fc153b210f7929f21f2611c50a1fb17489bd2a2745a83a8c29351cf77ea23171,
  0x529fa182b1408b12952a2046894aff10292a6280bdcbe1f45bcfb3f4c4a19fa2d4b94087dc54fd1d52aff278ff1297b9fea5379250f952b5c9d41e5f1711a112,
  0x50116b094e63a23aa57a9faff14a474839627e9829ea6329212d57bbe47b87aca4d597852ad4529326d1ea4c9629d15d3fd6af76887f89936ad4609ea9d4ac84,
  0x1314fc8886582a949914a2d4a5278ee44
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 15 (p512 [
  0x8ad2243356a9524a278b562a1697a05f23f18a359422d4528f63349f174abfc5292218a4f0ad368ee9b28440a45f21541844d36a52850898f9aeb54a9bd565b,
  0x141b5ab417c84e8d13e56a4f2345a9bd2a14ac51054291221502184450c5308f26d202812254a22522f91198891f7e89fa3f2590881226b516285a45f2950925,
  0x792389fa5e464fda5a6647095559933109b18c955a9927d37a4c33c58bf6322224694a9d2065a2942c56a4914c2848d42d4a85828b14b532354a10ca588d5b6c,
  0x8d564750542cf945c274a6770a62e4ab99a0cb2404753fc4d9f5070fa5d4641f6969997f4cca0cfcff5593364a144c55664a443347fa0c755a8cf3fe0a1f592,
  0xa6f688a2b04a7925bd8853068296aac80a266a8cd215114a9a231ad5f29b0b34c5196485f41c15acc2cd9e7fc1441cc67eb2417d667fc65061fb2742c2d6172f,
  0x984b368b13da152a47c52dfa50496a032f92a3eb30fd96a8253e16f91198ba0522ab24a9d8ab4ec3b8d5c7c960a2c43ea74c188852ad45ee4e33d3f99a0c3c96,
  0x156a222b54a922b910a5aa164150197a3e182792d480a15f212485202f92250224a66b153a3e48920a45cb19299a7c9b4849fa988f642c4990a74258c904a695,
  0x6696a30a9464a0a9916a64a542d53257090c643cc
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 59
      (br 89
       (chk 9 5 2 2 5 15 (p512 [
  0xbd0b3c8cd0a5931edf63ec4e9e5021e4339947d8a68b8fa9d94a94d50416a8ba416522be87b5529859ee43d930fa4150b4e8c2631c4f2252c992c7b7da655f27,
  0xe41e53a4c8893784e9e4830fc3c378cf1f53a2a5054c84eaa46194bec6aa6a388c23cb2430c6464861325ee3ca4502af04e94aab3265e3253f40cbe1e4f70694,
  0x20efb14c7d82a943d88ad54e8f71e50520a5688a9ea82b24fb9493aa90796a93a8e93527602449c43d86f9495355df67ba0a25f7b64cbd87e1f0b4c84c9bc4c9,
  0x37b5c3d8c2908c51eccf3f5aa3dcd51ee7b33cfb20c414cd6a9723559e414ae6f548f720cfb1e4b9489121057da0c79212334f22428319a797d8418f2fb14e32,
  0xc354b11edfa389325f45c3c409124592642d324ad052059250d0614a45899132459032915d9222ca526506cf8181f3dc8140e7e099428b6265121fcbd5622c81,
  0x4b51c27a0b2f084a948124cc98282b85725d3d06f729ea9cfd13113279524c92223aa52e48111d7b9aa999480d97cfb1a2c9a96388c6794e94741
       ]) (by decide +kernel))
       (br 77
        (br 104
         (chk 6 4 2 1 3 10 (p512 [
  0x46415a9452a1482a5a244858791c589722d87a4149d2448b20a7d3987bc150a8d1166088d3de72165526f20a1861e2048d2c87d275622155a79
         ]) (by decide +kernel))
         (br 129
          (chk 5 6 3 0 0 8 0x2b49d588573dcfa458c9415234cbfc246ad7f9022b4a5325526f (by decide +kernel))
          (br 69
           (chk 7 3 2 2 4 13 (p512 [
  0xc7f85ca52549f3472b9290a296964988dea91f4f967c3c0d2b92c8fa2c5433147d578996b8cf0af2e60b210a537aa632424c5699433e4a910733e427cabe1ef7,
  0xf8c9548b17c9643d4a9959117c9f4998e64ea7e0ae39a66af22b3f97b5cab86bc1519678c3a468cb3cd799a7f070cf0bc554be42a3840646cf35e7eff0ff37b4,
  0x7cbd4abc644465697a7f312564965e9
           ]) (by decide +kernel))
           (chk 9 4 2 2 6 17 (p512 [
  0xcabc6bb4ce6262cf10767ab4c513289aae1e50515113234c5409aac92163265e1bd07a7983918814a6670506f1e55e54bdc2bca91cdaed316241d0567c3cfaf9,
  0x56698a61071404c55794a4a55213c4aa0a96abd56f70ab13c852a4b16bb4c6984aabc8e95e6693dae67a6502152cf17c4152a5692d0953150305324c2444814,
  0x1112a4ad0646abcc115a2550157cb4428a7ccd2f579256a8429529594c15ee2664ac999f9ee09962d3cde0a928b14c12c652d76989504f9c895668d711d526f1,
  0x55e1661e5b3787aa26838cf1ee5641642af1214155f0f0af4acaed307b578cf4860a3dda66f3eaa441433666257339f89fa565e1b51aab6b9aa4144f33509839,
  0x251d3391a0f054c89320c9aa7e33c96414c63247ba428292a64a0e839990515abc8392b484956bb4c324cf1923d99f350b3211029957c3c4a8c52444c9b4cf16,
  0xd6789587c83c8c6d12954ca236b5ca515acf929154447ab4cc9055c54f64aa2331156489924091d0115e32616485fe57c831a66d15f232962229602d715ecf20,
  0x4cf15d4e48e2b5aeaf035578c12bdae6d156cd3784c972cf334335326d1eab1294c21626099252b5cfb210c9559624892a2b8c5408b118a66944499b5ae528a,
  0x4a8c95642d4107385a13056b93367bdc7f88d2ad5e670c11b55a5886d57b4c9f9fe3055e5284151a989ae35cff55abc9694982bdc1aa530f0da498f660b4d323,
  0x2d93349c308b6369d493c960a4cd278c90b1cc031846f3fd56af2
           ]) (by decide +kernel))
          )
         )
        )
        (br 69
         (chk 9 4 2 2 5 15 (p512 [
  0x185d414fb549470baad33c39c051a990ae07920e87478ca0e4ad3115295b06574248e20a7aa0ecf7d88d3ea5446a127e9214be0a8791722f1d08f058cbddfeaf,
  0x211f6f987b3ce6296afac4cd0598c9822f14154b24354a598886aa9bc1ea8d41df6849051f4b111b4111a3ebed5248b3c6495a144b93a8b2448c933cfa5719ea,
  0x196a84ca344651b1716235d1a3320a4711a265ae1ae8d198991f2f723d7c4cbec5493246c3c484d7495ee20a808d7afa3484a32fb9787dcbc7d8ae0e0b294973,
  0x3017bb242b857589ee255151724a9eaa946838984f30f12a6690f7b8953e59e83172628f5314e2454474c8473152a3ec142ea0e828b11e54a15d2a4c4549659f,
  0x59e2c42c5ea5699a993143d99e33e0a19f2b11a518c8c94cccf919193243255a4ac4e1ea92b88292a90a34f512a018f241ac5724e51533d07086264ae212ad13,
  0xa22a39a1e8d3f4358878de6b35d1aa927572cf2c48b8163ed05324a521e6bd1c86192a57b890a2ea526483a2e669924cccc52bdcf6484a946446552fb1ea591f,
  0x3fc6988bb4c8d7f992ad2a410c325ef2f568ae34dfe6f20ab922a399f
         ]) (by decide +kernel))
         (br 65
          (chk 9 5 3 3 5 19 (p512 [
  0xa1ef193fc35d6799a1e09252e1f5735ca2d9df64646392c847e91a2350b3f502569aaf94a92132505274033fd0f49a06cf0573fc737b8d30f758bfc5f4999e99,
  0x160c21741999c37330a391c664cc0f27c2d2aaf04ac84f957bdd563dd2620a8d244408ba06d4b55a541591925a64be52199bdc2bd52d340cde414f72adfed71a,
  0x122d556855184bb0b37a541f68ba94814e8a945d1a22e30a04f62e481318a50ca1345d235624520a5298d2a22e1f68d1848119a2053a4486e661029d3e48ba36,
  0x5eef95594331435453528817cc9458902274a52046a62c24c62440399401e2e7faac8bb26184f5114c521b54558ab0c90541c8a2669891e42f7156468555299a,
  0x33fdf6b121e82b548a35423ac48d13afb29861444a1b128b915a29056a8d4aa9527b91c4e86d30c6436bd49aa2efb14a2bf3343cff45df721216998fb8790550,
  0x3a6680a232124285a0f057d83cc05073ed029d0c23047b7b9f63c8409aaf50b12963283a02f7548c9184813ecb17ca4445c49949fe4e8361cd2343c8106a3e55,
  0x8a812285d334109f26d378ab1eab120f0510f668deff11755a8a83be48b8de817da3418cf712cb2628a518c752c64a13f49cff94bd4889ea4466acd09e91a1e8,
  0x14ca92427b92d4f4fd7caac1e8de810811be2eff0ba588b1174b2628ab14a589
          ]) (by decide +kernel))
          (br 73
           (chk 7 4 2 1 4 11 (p512 [
  0x58bef797833d0c90952f77f9cc6486498a7aaa43e4f5548f295699bc569051227d468f220aa92447913cc9378f92a45c95256bfc848a964891468a95c9ce1ecf,
  0x7cac47e8ad2c5520fc48e7e1f1d45899d2aff1927f9a6338d32fbdc2a47d8fb90ac4ab17c11d625
           ]) (by decide +kernel))
           (br 87
            (br 74
             (br 140
              (chk 7 3 2 2 4 11 (p512 [
  0x591cfb6790b15c239f7253fc3ee2f0f5591728238aa429ce5aa6f06f99845dea3fe0b5734d27102497d90b19ea3bd47dc561e2043519e8aac4829f6a1a964b21,
  0x7134c62c945352d455563c984568a6445292048d6290b7d8291f70752c5c389111c51245cff10d4a51daa4c5ee2359f350b67f9523289
              ]) (by decide +kernel))
              (br 144
               (chk 8 4 2 2 5 19 (p512 [
  0x6c465acd0de88888aa68211c8581f54bec632128ab4cca2ac3522481112a53c90f1543d51155aa46315658b4e5a0d3588de4cc1c58952f90decf0f955a960b25,
  0xce7d7acb44c5ea7c8d310d0b15d052ae121a6532acde11c69c25051a8fad506d5584b41c57224a513f2948125becab46856a94d53282968a4e9fefb08d7caac5,
  0xfb1f7292e61e1fe3fd137da4645d13bea1e9911aa57aab44d48d0ce7d7a8711e6623d4c156be42532f7da1e2348389e309253126af91a687d74829624694aa90,
  0x2ac79504d30a57da355d0a69d0ce7d7a94d4ccb93d439b06339f60a416237d1053d5323d61214aa09419c93a55bd5297d9051a8fb0f11a1557da34d31984c94a,
  0xf2f524e318fa69c1433e0a1f62a1310744cb94c511286f546839bec7daacda4153a210c245d47558c667167195f6
               ]) (by decide +kernel))
               (br 55
                (chk 8 3 2 2 4 15 (p512 [
  0xc8e299294a62e4ff678f9414f541c2446a5b6a92c3c8aa67894d54f5495072a61e20ed542da61ee264c27519e52a232503e8f46115467d2d028abe488aa60a63,
  0xd9028d08d5c9fecf20e3e8712449896c6288eab131879f5f211c3ea63137e8d32948108e62aae121c4811f60ad51174c5321179988e1586cf734d56444551c40,
  0xff29aac528a615dfe3ec44df3552e5562e4bea52f93cc3c7f8a601c6d55b4c369324bd0b529592944cb05f24447129553050a5155fe5c8224a9219ee38bfcb92,
  0xff072992a42b94c92a527a8b6918c53ec88a26f71ee
                ]) (by decide +kernel))
                (chk 9 4 2 2 4 15 (p512 [
  0x9a2afb315f218c48d567518a85a667bbe6122c4491e4d31a6750ae298c6a09a6308f2f93e8b128258aac409e4588a7a5ed7558813cbe4b0cd41e6567dc464b05,
  0x995595b13468c53f4f91323f4f28a9171e6c27fcb65620e879f7173e52b0ae4ad1218b655295f3f5f2ab91c44388f50d77a8a5246f53aa665628a0edae992468,
  0x462045718a87aacd37dc242b9522241b4ae9933cf21fb550fb98a4b3f0b10e8348751252c5c3ef12aa803554e687be423ae5563ed071f683c5c58a8245e2af90,
  0xd0f41cd3a59fa669e502f922e11c89314f924e7b9fe0762e4d4fd7ccb48bc3d5649d174cc530897ea2a2e8daab14bad98da63e495a66d30f549666c19832baae,
  0xe526a8d525283c3c1cd3252becf21aa25a64b1699310993ee6335294969aa9298a612c48ba5e89a1e7ec8d563ecb115ccf0d52b9f46313258b4c5847a46aac44,
  0x59630b306457127e95e2efb16231858aad522c6564c4ab69858aad4d2e5410fb2ad4a67ca441cd32c62e95a662a2044ad0298a94cf156b17ec943ecc1123c495,
  0xc889cc52b30aac4ad392a51a11d562ac87c5d354ae2a314469f5fb230f53f5ae0477aa64fd2587a9631531b4c6b8a642d295599e1c4919a8389025289880c735,
  0x45c79102528c5298a510236bd4894
                ]) (by decide +kernel))
               )
              )
             )
             (br 72
              (chk 7 3 2 1 4 10 (p512 [
  0x6f722a0c6650fa817a8ff7e9aa194711f47a9fe568cafb1ea98a362646458a3462ac656c45017baa444d5a0fb13648b2698f244c795148d0b2d52cf1d3f502f9,
  0xac4f0c661114318de791fa3d88ca950785c4c318f
              ]) (by decide +kernel))
              (chk 9 5 3 2 5 16 (p512 [
  0x7626415ef0110580c442ac6498c335f687992a90a232992717aa22286698f2d52aca53ee0317152239ae11c717da1e1524d22471559a60fb056a84d3cbe53281,
  0xfa628de308a53ebdc37b341bccd308fa2946f2ad1a4eaa408aab10543dee6b90b65e42839ec675299e64be5121076687d2acfb89a0af51231ff07828c941455c,
  0xf20f6a516266bd4cf2e43559a7b8c66f5487d8b9399a629603175592b4842bc5c82962d32221ecd30f3238087b3e9011f509839153a3147d28e90a943d5568d1,
  0x52f6291120a989ea94aa4d5294fa73468a533cc91faa884f8886140511a28a9154f6298a52a43cbed1a4caad12f912380a1e7e8797aa3245cd73ec6ac046abd5,
  0x2247015288a94a18c04cd144fa11ce2d50a62c64645d014c90542d134bc295eb0f217177d862a2efb26622ab152528ab388a53ecd51c499808fb08ed54ad5a4a,
  0x12267da42a533e2225e7fbec52c94a099e5068a7fcac41d272acff7d8fb2182a24568d51bce2319a61cca934c8787569b54fa34c6308e5b0fa56aa4288a091d3,
  0x4a2b99e732e4334f7218ea6485758c44fa20a5c99b010ae264a57f9731137a340a67dc4c279192ec84f7528513dccf2ac7d9751a698298c23edfea53788d44d2,
  0xc94c4d75887b7b9150474a4d71356266bd482c053220e1ec863266685bd49a91750602cd2029ac1458974ad7d83113f91905334cf33867a2e2b9ec632abfc839,
  0x368e21c5562c5a73116287a168999a1fecd2962a2b6221c60a2b4a580bec809212c5ea3d63a668f51fe368e6fb8a8648ea92c04b124721829f47a89d15cba808,
  0x90bd52515682c04
              ]) (by decide +kernel))
             )
            )
            (chk 7 5 2 2 5 10 (p512 [
  0x703f5f3fc13912a909e794a9bc9292b425fe0f64e8a94a8f925502254a94493e5e264950a6255a6a913234d2a7937bdc2164247f5b7b8892a4a3b4dfe3e4be73,
  0xa945d4717c2767a9082fccd27988999591717e4b3f0797c9525651
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 55
       (br 89
        (chk 8 3 2 2 4 17 (p512 [
  0xad072948e8b12aa5a0cca464a929691b34309424ac248ca26ab992fd40861216952a4fd5cb5c19c997a98b4191623e23a2c2da54991194194723917296b95703,
  0x54f6354b92545792a9da2c9387891a774b26284a272117344d5e456770f8ca161fa9520e0fa4caf12a4990c8796c82a2cce2bb3c142c926516152456327e92f4,
  0xa90363362e2711c2a4a545e8e2bb5454b251655c8ba0e85d14828f94159a30b14c94482383e434aa040f4638b857102fb4151d09e829ed5285a648e9aa4ef2e3,
  0x14a4305095cb7ace9fa1f970ae9fa1e8fca4b98b88fa960e8b224458ce0d250a0c796aa54668
        ]) (by decide +kernel))
        (br 73
         (chk 8 4 2 2 4 14 (p512 [
  0x72455a9922e4fd9d882aa50f7fbdc1adfe8b1822a6669b278b908b3dd1a22cf78c93695083c3d5af921e7b94b4ec64a0af71ee7dcce423dcb57caa482b44e6cf,
  0x1aa5142953e48c9552856a64aa4319825cc3cce3dc792549f9a2fd14a3dcd71d11223572454beb5069124a1469fac108ec142cad46b43dee838ceff4590713f1,
  0x889f68ccccf7484485a650a0b1d5ca2c7c9223c8da0da4aa3480a0a7f9aea91223c9523692b19958a94942d5434f0ff1f5671d91e7e28452a54f90415caa4c61,
  0x2b4c918d5224b053344961613705979057fcac5c98d2af709792b1730eabc855a2242894b293fd5215ac91a63c99a5bd5797ca6661532b24b213e5ee25f172a4,
  0xc695adeab8ad20e42a92561f32317252c14fdaba2e2e4ab156314fd8bd3c8bbfcce9512145c754a8a92544a90a54b24ad559b4586563192b
         ]) (by decide +kernel))
         (br 85
          (br 107
           (chk 9 3 2 2 5 15 (p512 [
  0x1462a1682f71321b51d7ab4c5084cbdd331e58a3247142cadf221654a65131e48324444a423c922d38b905085a823cbe55ecd12b3ed4a20aaf47df244bf52a81,
  0xa59e47b0c461699051123ca64a54dc852a6d1a634d362d9223395e23a66c8646484a096af734d121e523092dec9ea9cbc52933a9c7c54c3b42d5e3159227a7eb,
  0x9296a69a14991116296a89548cd1cc52cf23db4c851921e4ce325121c898be4213aa44488f2328f9325057ba841d4997c94a612c6858f97bc447b905112af858,
  0xb3d2b5f21416295af9212994487ecb6221f285b4cf752cce56950a141879488a131441882c92452d7b89169850a2ec5448911e4cd568f72465293d1719a9134c,
  0x4f54444251569ab457915424ad415a64251562cf4245114494a454548f24d2b5f229679928f63150550cb42bd1f7c8a55088929444b14ad3a8af92bf43f48518,
  0x34309348fbf49e02c76af10b4151596a467eb4df23d48fa632d48c84a274b0613e62a495fa84b4e2e2d4b3c94134ce2e8a9175123cabc7c8f62b4f93cb4e4241,
  0x719a9134c8e91d294b97ba1444d4a314a52d455d4a7c93c7c96b2b7b824a94f96987b9a6a5123112ea2433475529114492519282c7ca9cbc64c4ca7a3e89841b,
  0x4f1f2992851
           ]) (by decide +kernel))
           (chk 9 4 3 2 4 16 (p512 [
  0xd021d9d1f34bfcce1f2434cc88c7c416ae7fa1e47d1942e2e1b4f24099c82a7a224991e4da224baf790853121184993693126905164f5134ba444717ea24ae95,
  0x7c889f252d6a47e0a263414144446939a1f1f7ea25ee51d0b28e99d9c1d44ad430b3554a4c498a27177cc7c1a6a58b876554d37cc3c2945d1a4863c8471e4ea6,
  0x1308944dfb1f3361653d0f41496a964b68af92aa5ccc4a0a1e5286d2948e4b491a7c4c42454c14fd52c6414d791c5634c487c4df23e4652a499528ff4c4f995c,
  0x4b544932488316568b9cd42f907b0ed362947533471264918f8f950aa431495936a11c5f2477b8cd244ce811fa3e4d51ab4721a661aa50bf5111890ebe63e535,
  0xd98a85ee8b8753e525454f51ef2f4894a0ae714053220a3abdc7fa628ea8451e2697919404abcc47ec5d257ba9512a914a294998999a4887e942892169924431,
  0xf22098aa110648a6c6284da2ec57b9ea890a1ab8cd7fa1e4cc710d5988f72b0c
           ]) (by decide +kernel))
          )
          (br 77
           (chk 9 5 2 2 5 19 (p512 [
  0x57bb443e88b4947f8eaad4a94254a0a494b51ee4cd2960a8a8116a45919414b53de562d646ff528b54c4893e482ca47b8ae918b58fbfc811fe4a87366aa53303,
  0x622bcfaf51ae678a55c99240c943d47d57a4a648f52a59e4654a2957305272548da1b4ae23254abc573dd9ed5129204d557b3642951190b995c152d15a50a0b2,
  0x2a632f71f22ba0f0f1ae414afcce5687a7e43ca97c8a92e5ee8b67830b5d1347d5d222c92a452a6622d9e51d5e19e87c1d33150f2528813fca5454cf6b8ff296,
  0x94734df21b5522d59b85c1c458f9224c18296af74c8f9444a916a54b245795a3d8ad7c933649523054b2916a69bfc1faa560a05ae26691a332b152f918254a22,
  0x2d519250a1e304a17b88d2bbe4389725094aa96783c91aa2b24f7264cd082d64c2a514a66aa43e94a8c9425499e64c85ae810ae99b0715d02454ff1170f1aa8f,
  0xe8a12a4595cbdd9e8b14d6287c9f60e468f93fc2799a54a32142f996a123e48d13ca990c1c2a490c1c7b82bddaa0da26be4a911250b341f60e87bd532294f514,
  0x5e57a66c91521a682be423ed356942669f260c85325fc611d54b2914a3048fa94c928e64cec5abde42ff6b8d50213c9af212a45708d4ccf92a60e6bc1435e0a7,
  0x242d37fb5c90b3d321ec634fc3d532ff2e4279ee52b3e1ea9151838ae1cccd455f243c99a3f070e2f724a2388a8c30721ef756c84a94c8ff43d9215a66c84a92,
  0x57c3c15a991e4f63151a4899e6d1ee828ae2b47d20a488fb1f226ff649123a823280ad5eea56b880bdd05294c9678d50cccd0fa3ac1c910faf70f719a911f652,
  0x264cf2526a99e8d39d8c2644f07d829cd5e52bdc
           ]) (by decide +kernel))
           (br 76
            (chk 9 5 3 3 5 15 (p512 [
  0x29924151d335ea80c2c52b4ce61cccd20e7c8f70b5087b45d122d4335ea5513c6a99a648ea335528b3883eb4c25a3d335f26099e448b534c27a2efb83c2d2a81,
  0xd5fe45d050ecd311769bfd121c48d0577da1ead1aa0ec4d9a8a5194cf355521711a2a4821358a9f321108ea41cf93891d16950a9829a6489ea64839324294a98,
  0x8fad6163d5498288a99e54a347d10713d177d9ef0b07685a2f0f0f2d3948d3104a11f43ebd447c7d2860e7bc143ec25aa05744505468fb2104e2b96c234ae67b,
  0x35cca6a8f92a5ee086d52f8ad2a4699527d15a3ea3444616548828cccd468f2459d445984e6630fb469a63e8fb41cd33dcb6234d32d5ea12183d4c7ac5cd31ae,
  0xb1746a2c1ee8bc7cfb3d8ea4887d8f646c8491091456c31123f013285708611bfc648c93eccf208ea189ccfa414d50a64f1aaf71f6cd1ae3248e8b38aa41528d,
  0xf67d1f210c5f3de2e6b8ad19ef741c8a9223abe42f9ae268d533542389e
            ]) (by decide +kernel))
            (br 69
             (chk 9 6 3 3 5 18 (p512 [
  0x31ee471217b9527d81dfe22a2a4fd34d4c548a93f46347dae2d4fd7ba34571f20b9d59e1e4a13f450c6423217838ad2b8f9484f523a346788e489d5aa11ce295,
  0x23155248a0c2460e809c4d20bf214ac5094fa3a6299c5c5494299909989098bc1e32d50a93f48a2a6427a9053ec4463e7ba0b211143ed0f83886485ef293988,
  0x568ad1c62e404f57fb24b54168a44cf53fc4955a32bdc50852aa4c54682ca846540c1c838ae62a624951341d422d5731719a2e915488b5649520ec5f409c65e2,
  0xa34b567bdc419153fc81648a567871184ad3147514a41bfc812e62e7ca448b9ee3f602839173e42ed1c7bccd8a20c713266216af71ee99b24548ae812390715c,
  0x53d24283c644844541d150226a7ea842dc6652234a915a470a94ee3e484a995a0dfe152f90a91134d52bfc39905909f232d145354b294c592464a90a9829fa7c,
  0xa528895146d235022571341454931898f3172aa5aa0b219483daa421a3e2bc5dfec90a58f9f2548548a92ea347914a54c660e284b52bb3c466422282da43052d,
  0x2c1c998a98f8a94642396a7da33334260e224838b8c53f48299a83a2a04839213291f1528cc1d174191722a399346150ca420aa895244d5d2b8f88d20e2eff11,
  0x54c8c9136390a662
             ]) (by decide +kernel))
             (br 74
              (chk 9 5 3 3 5 15 (p512 [
  0x3c3c3d52540c244689a28450aa60f051ea7ea7a82c65aa142398faf910f41652a2945204658c9197fa9445e1e3e60ad50638796a14b0b4d4a9829058cc85ee83,
  0xe63f4f540c5d097f91120b573fd0709e4b50f3f4a140be431a16205ae4c60e102674b633216790b2a4fd1f22691a3a8f93d502d304e83c8c928f53e4ce2393f8,
  0x9296b1f31b3c82883a2f338898206785a42a11a4c19487aa4231b5d0f1ea85a330710b7ea0e6ba127ac5d0222e0b9ae8d23e6906723f0735eae36c2cca069c7c,
  0x8296a20e7b95b2118420efb90a94309fa810be99d3b90931485f22fa0ea7692c854a1ea8d42cf9409197bd4c762a521133909f3052d49e3dc94c3c83a434b21e,
  0xd199492b5151949492c24ff82bdc3c8fd099c860a8ba330702390cc21abe4174c26d468f514269be4509ea84c1c48469c2e0f050c226a0f1940b543e9022047d,
  0x93390c233213e5f6999253e68e415114acf98391534d334662e58c751f32d4850f94c7c0c128521336af1f43cce1179090560d15292846d83c2c3f5097fa8a43,
  0x8e94c1d0f24245d0f3e445d1a82a1e6
              ]) (by decide +kernel))
              (chk 9 5 3 3 6 15 (p512 [
  0x944d404b97baa47946815ccaa92568c92b465aa649cc8c9f223e6a9aef9153177b99a830c56681654a737c99e54a25424a418e1e2a632831aa64973131e52281,
  0x15fa233053d47ad5c7a9113167a84be47d99a5a9a7171067c9a654bf6a60fd888b58ec5dfe3dc42d1f33a246316b2b00e628c566c5c859aa3186520c7d3d59a1,
  0x8e90732972914184964280bed194146991a11a6741d117dbfc7e925568fb234f939b3d12a919e34c8327efb839ae34cc53ddf218afb48cb534e2e45d1934cf74,
  0x99a15a61135ef5314a4ccc91f4a52ecac3248e3e99e194da631ee0a63da84ad6a94b173987fa3a5c95a829aaf73347fa0a104cd20a66c1d25465aaa10c27e9fe,
  0x14a1927d19e8597287c1c52c5e262b4c9086ff7b865464194ba668c30719a571425694b170b93e8cb2b14a8b8ad6a8437fbdd1a05c299426735c6bbdc33c612e,
  0x2849114256a825a9cc2b47d33c75185226d
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 69
        (br 51
         (chk 7 3 1 1 4 12 (p512 [
  0x91ae50952813884ed47b3a9e9ec8c7aa0e14d2a41e420ba3759c7dadf5f91ccc4960a17cb3b389517850e427ca0a5f59eae51c54be4b383c3c9d8e67fbdd26cf,
  0xba6c2a4ae15294c7d662f8b349b24548f74fc81a3e7e9525b14a839ee9f8d2836b8a1274891ec35cba43e0a7b962a91f6fd1b8f709c7b0b1ab9eefd2f86b9d4c,
  0x2397c2e5f62846b12145da69fae5fe9313c7
         ]) (by decide +kernel))
         (br 73
          (chk 6 3 2 1 3 12 (p512 [
  0x69e7c69a13213dcf95691754572325663dccd182669669d1fa811f67bae67e1a6508899f65ccfe2ea57f88d4ccd71fe9d9f259bdd9e5f
          ]) (by decide +kernel))
          (br 77
           (chk 8 3 2 2 4 13 (p512 [
  0xcc3e0e35499892ccd2b2d890a3a5295f2b2670741c1447507829fb0f1392a5422c8597ea3b197bb3c2d4cf324830c92b99e33d072911a1f2c5235924ca055ed7,
  0xa32514a2a2614ee64716a5096d0f7c8ff448a2c14b524a41ca50f129879aa8ccc482a3287c1cc6f702fa47212a491d8c7a9194b6627c95295ccc529ea15d3a7,
  0x1735f48c8997291d5c54bfd6f4cc17d232e6427cc3c419474444943c4183517c0ed59990f2820dc79285331f354c70706d5
           ]) (by decide +kernel))
           (br 87
            (br 140
             (chk 8 4 2 2 5 14 (p512 [
  0x554c8482a0e2cc1e4d2f7528ae1fa5abdc9e8bb212a5622431548cc128a679fa88bdc0ec7f07468ff13c849fa528fb7aac62e184b1294cf0a5236428bc1daa95,
  0xa99256883a2eff44d316a8b94c42c5ff0735e2a2cc92a1299b54b125ea2c14929ea8fa131711a5aa4af70dad7528234b1839af15050c1cf746c152d14a46962f,
  0x2094b478983f506a51425ca3498ab5ee35420e569abdd078281c62e8358aa4388f23a88ec5d077f9722e5622942b0b31854a20d931709e18d06a940a449d8735,
  0x1e4c2813546a8613f4f640a841f85f3989e18af72c43c962634183f4e566474c54bc1b98a7b448a6a95251ef0116a31c249298a6a985431725645c83a1e43d92,
  0x184
             ]) (by decide +kernel))
             (br 135
              (chk 8 3 2 2 4 16 (p512 [
  0x94949e89592ae28fbde6b2904c952f5909ee7dbfc41a664a8a9254ae1b85b68e0dd9dfe315151cca95c8d5294b923a5c9a43d5ab871eb2f17295928b93fdf717,
  0x498a2a67f251022a60e2b883284792544acfd356a8f51c562b91ee7e8ad1076ab1447662355427d8f741aa42bbf5f215262a3e3b9f8456268f9f6a9908a7b54c,
  0x4c4829eb230599430754a732d4542058a39a5a3de728acf43dd074551a2268a9eb5d505532108d2d4773f2624a9fa7a8c553ca7a353d7bcd433d355
              ]) (by decide +kernel))
              (br 35
               (chk 8 4 2 2 6 14 (p512 [
  0xa9425b436a93149192b628731f42c4ea38a0ca154cce0e3f452bfd2925e81172254531792b3fd074192141c953c88ea230746c148895257e26c912a59ad5ee3f,
  0x5ad74c962255ee0ea234a94ca3ed71665899298bde523dd72152c94ac991522a532d7132105f2a6bdd021b42995af96a83051a54c85314acf77f95c9595252ca,
  0x91c7c82aa299354a898a6ad051b0712f5dd4d41daa142f91aea94097247d1144cb5424529426abe45c9b452932a0c1ea6295fe22690cf4389452560b4b39bdc1,
  0x7c91a811cc40a9439826a53352a64284a647c9523e48f942a9828
               ]) (by decide +kernel))
               (br 126
                (chk 8 4 2 1 4 13 (p512 [
  0x32b5f216e2e0a7aa4ae9fa6717918f735d131ee2b9af399687b9731f35e0a8d0574fe2efb1fe91923528577d99e3fc7ca94d51257bac60a1173dd626a95d1a95,
  0xed7f33d11548b135e2a910a96a9ee3999a3347325af735cff52844daec929523408898cd1cca71758a846a96223ef7102a2be4ff5291f23ef754c1420dee5891,
  0x92ac51323e96bdcd7102198f5588d745c3389856a231791aa447d621ee4f2c6721
                ]) (by decide +kernel))
                (br 70
                 (chk 8 3 2 2 4 15 (p512 [
  0x354c14297357fa463e4a9252c9295ae2e42d4753c99301286f528691a6a888798095c3c94ad711f2bade6bbec2b9aa5cb162e1722e6424ac14d71aa4ab160f15,
  0xe5016686692a7ba958a265238ec44535ee7a91d3fd013d60e20e31a0c608d529a0ea1265f23dc7ca42999ee574a8ff0ea1d8a11bc1c29bdc58ae67d058c1c7e8,
  0xa966c040dd52918b133454d152f16a8390691ccc3099a54c843e4ae52a562e50c83ad4fb2df2d8993f4cc816bbd47fa524043fce2995a8cf91c744c94a2947d2,
  0xad1f6a948cc547c1f59a628a12d5ab170b65a91741c2cb36431312962a044854d106736aa5a5a8570faa50696a984f21aaa13e4
                 ]) (by decide +kernel))
                 (chk 9 5 3 3 6 16 (p512 [
  0x9c6a8b113c8cc7171f3072f8a94fc80ccc9f836998dc829aa1ed422858b071f881354b10b5325324893c649ae3258a61152839621426abe5073199e48a0dee71,
  0x199e33c19efb4c9ccb915231906816b8431aa5b3ecb12967dd0cd73245ca0ecf096d1d1f1530735c5e152b1419076798c6e133351227d9ec630c52c542489f60,
  0x649aa47e6b232f8651033d14a2e92a58852c84952c63f1714a4a9537c84d2446ab3445e5667993399a8c90faf913552f71626a943074198c64a0e41cf641e66c,
  0x98a28552ad3283695c4d142a51d4a91aac54a895037529aa58902a12a43cb24b21927f95c4c6ce83bdc0be2e8387c6490747d8a284b99ac8ca613564c5d07129,
  0x16488150c5c50c1e4647cf71aa678c935410cbd02a10ea50bee0a324649a4730fb2c4ea144d30707d3994264bdd06a91ae5687e608669ae608c11ba848f96a50,
  0xc96c528d52e602837b8fc6a8818b95c7b9aa950f9205aa0412bc4c6abdc508752cabe2d9113297494a022b4814a4a54064a44dea7d648cf284c935df6454484b,
  0x334b328a3089e811427310259b245c43750a0ad50a19996641d6f25e66cce2e2d4a125a82891285025
                 ]) (by decide +kernel))
                )
               )
              )
             )
            )
            (chk 6 3 1 1 4 10 (p512 [
  0x484a110203aa44abf450929549faf71ee50cf64c8dd3b21e4750f38906275fa2b83f5071f15f3d876238ae41bdc23cfdae5f
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 73
         (chk 8 3 2 2 4 16 (p512 [
  0x6a167939fab392d8d330f8fb7f85c9ff632231932707059994295153f5676fb1c94a3bec5cccd530f152389f612e1e2a47ea54549f284c3c41d52fb279cccecf,
  0x8b9991935c9de4c6b9a2c5ccd3a831725287e9ec6a8f6294c65ee3238c845c8f5495aaa0cd566285f244d3b3d449d4b091ea2ce4e133ec7a9427c859c9c8d3e5,
  0x6496af9398a198c2193c968c97e8ff8e8b56ae8cb3ccc465720a4c748d5aae55238859ad4a54952a2c65d10c8d50dcc49d3b3fe56276b935ef662cb3218b9295,
  0x2cc7e9f2598f5225a87ca44b530882b4481172408e2b31a263428d143c59a1e409f23e5934b20c649067c9193248352932432322d4a52e507332785691a473dc,
  0x2c68691c5cf71a6334d3294ad2adf24a5662acfd16255be43710227494b2566f79f8fd7f97c
         ]) (by decide +kernel))
         (br 77
          (br 51
           (chk 8 5 2 2 4 14 (p512 [
  0x58f95363c1f88d1ed0607e469d11116b23999153f63e4b55f7baae7e3dcb14fc8926a2c5ee9fa543dd034ac242c4a9506062845aa95ee163033dcae7d7fb5cd1,
  0x4891ca49d12c848571a4daab4a8a515e3250a3c8af48848aa4c32512134ca1548a5369f454d2b55a52b50f90f691ad5561cc82992b51f32540e52324ab3f53a9,
  0xd53263e4244f2a4889924a8c67383956f90d54a68e1845899a7a9f4895486916a5718c4b11a41a127caac69956259f246b552b2124a8386693ab124a3ea0f215,
  0x9d88d20cda8388d6994741e46b10ae8f9fe15c695aaac1133d9f5926a95615654e3e93d1c87c1e4a24b271224447a8e50669ac4ff24ed5958833266aa902b896
           ]) (by decide +kernel))
           (br 135
            (chk 7 3 2 2 4 13 (p512 [
  0xb9cd5e2f854ac454c1cf72423ea12af17c234ae1b848ac4a52a4469ef6b0de52344a97f9ccc615a4e88c982474186ed1073909f2344f91a27cd9d065727a7ecf,
  0x298570fe427b13255be4952524a5074c89912564933215497b0e62ba65f2631f22544a9f3292e4773f0f904c549f27
            ]) (by decide +kernel))
            (br 129
             (chk 0 2 0 0 0 0 0x0 (by decide +kernel))
             (br 104
              (chk 6 5 2 2 4 9 0x11a20cbeb92c4a90c62344f2bc64508a582876105276aa98a0c9e399051cc2160a39a3482a84aef7 (by decide +kernel))
              (br 47
               (chk 5 8 3 0 0 8 0x41423ac62b8f7398cf49466a6466c2502234b51ee2792ccf11a5736956af (by decide +kernel))
               (br 87
                (br 144
                 (chk 8 4 2 1 4 13 (p512 [
  0x91f42d51a3ec1446c642b87d1e6c723318632ac8d0fa55873354ab4684e2c4c64713d062e4cd27a4e99b0918c48d06699f47ca0e679563ca332519a31a650295,
  0x28919f48d20c6695aa9948285aa589ea7d0cf7aa02610f53ec943e99a9940be44c8f707e7915c2b9f44ca13351c8ab1ea8aa6483c247d7f8b123413aae221c47,
  0xab99bd4649624e9aa408d37a8d71863249cf741c8933e0a414992266a3251533455c1623250369347b95cf615cc90e51a076959ae6d558f7192732d466aa4aba,
  0x2c4990c933cf6ad1629d3543d87b55899354
                 ]) (by decide +kernel))
                 (chk 9 4 2 1 4 15 (p512 [
  0x859f2915d3360e495eed51060fc4f18a7b839293365a157051566793dee24664a34d32b984334fa6a8609cccd4ac24255563e9a62ad2334c8e2b87350a6502f9,
  0xd34c96b3525a7b992a396a69a0f113989515c2d5aa390c6548c1969a73525a998632b8a955c8e524753f1aefd4b491992828cf7e867c1e5b453dc3dc8d829422,
  0x91c1cf73d891b34a90f646bdd06425251226696788bdc3093295aa442461998146664f7ba0d562d467a27451ae6a87d31b24f72ac998f74bcd533e1264a8e2ac,
  0x4cd2c5016b8f6324d583c967e254cf324679930507b559a4d59a891c1cf7246959a6571ee4086d0f71541e567320241c9e1f60a634caa446ab23260e9184ccd3,
  0xb6499e33e0b4107b649a667cccfa3dccf19e93984d71aa4060a9790789b24369ea2c4cf3ea052316267a4655c464a324d70839ed9267880b24c67d142419a644,
  0x12c60a20e5b1522a8293b5a8b1204d5848f792c6431c8c1fe9933e4e6b91522556918ff2ad062d52383c4412cc9445565c8c92c50235cf79499e2467b224cf07,
  0x28eb525b133fd0734c1b5563fd062b8b131c242261269bf47aa529d841b3c898f883848cf898990b54ce3e8344cd383907266cf92c144d4e6132c
                 ]) (by decide +kernel))
                )
                (chk 4 4 2 2 1 5 0x20c16d5aa9234399f242952f7 (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 65
           (br 43
            (chk 6 4 2 1 4 14 (p512 [
  0x4305229546a9fa82905354993c9c53acf17c334b52745f2663e0fa96a053508633a54ad086991278884d4aa389fb276b8be3452b3ea759ef71337b8beab43cff,
  0xa93244c93d1f4f219c5b0fa689321
            ]) (by decide +kernel))
            (br 103
             (chk 9 5 2 2 5 15 (p512 [
  0xc456c464a4e4a193c0ac9e2d97c2a8e2678293f20a969432724b3516b198e905465fa9d0a9c9e0e3f6620ce21c2c87bf64a2d42953a33a3a68c14fd8cca5eeb3,
  0xfb9d99c488af4a87b5083f47d818f52d70e674e85f1474eccfa394c9e1e14b052cab50825f2444aabc3094a2f93253c958bf274e461578a548a0493a222650b2,
  0x27828d51ae9d19c2745d1856a811024e8ca44a964220451e4e2872727886d71424e8a528505688a1308a13244a94255102713e99e0648451f160874348d5e838,
  0x3f48f9fa7b93c8d39be44d6323d8e231838a74a11ab1509d5a9421e9f6451fa7d9e90746511232fd173150a5ad4fd4094b274a94f41c1ecce2384aeba94ad66b,
  0x4a5bec234c3338295a1546323431c3dea6a90b18c31a34a58a899d4d1910b409546392c8431a0224551838a133846bd4d510b5aa0aa10c6414f5354fd9ca5502,
  0x20e7559ca11fe47cff339ea4450b83ad48aa162350b8f9937a9f413b113d64e8a9052d60e49c4385c942954583a327fbdc234b146
             ]) (by decide +kernel))
             (br 107
              (chk 8 5 2 2 4 16 (p512 [
  0x943694a674462e184184892294f227461d09f557c90b152270cf1790a555e2a52124259da799a3e4cd1f2d519a989c4e91a2d533152c7cfc848fc9e677baacff,
  0x6a194faa523eb12facc13886990be23a92ad45aa16309e4809424689d4fd62a5aa441542549626692246be42d4734e9422029d28552285f32103a89df6205292,
  0x7cc2ca9235ea11441d113347e2785b3e8c68152a545a8a10554e902238c6b51054e92a7d528370ac430f64f2061927d19258bdd3f54e3e578fcce2840f69d18d,
  0x1cc9d5889d324b19084f495ee090bed3f13a2e9d2848d25aa4298fa2827d424b51053e96a2a4a52d479a296d025c98c3990284929206424e8d318c65102f9828,
  0x711edea88a4a1eab1494c9908a121658914613c88ba94a1122469f4617ca047d892a3281
              ]) (by decide +kernel))
              (br 74
               (chk 9 5 2 2 5 16 (p512 [
  0x4aac3e5562e94c7d0a63e83f2e934c0ad48591f7ca320e4475894a3e8f96aa049e0fab12946a856072567ca0e598611f4b53fcb6471aa528a614e325a93cc6f7,
  0x9632ac45899a334fa84a048ba360e63216848a13e4b58b8b12348bad4a58c8a90a684cae0e1f5662d454c651f07d2d60e7ea12294a5e3e4a2aca58ccacb32388,
  0xac4812789c48519a985534e56598d529502470b545c2e8d25c1c858529f31f278a53fcb92388121247d0b8bb540893a5cac4ce284ff1948a8f948d1192a1213c,
  0x69a90a4eb527446bd492c1562484f911b312847c91a82aa5aa22eb11d4b32048d356323e517274f5414414fad58588bb4cff154959aa528fc529026a85614a7c,
  0x5aa59dfe1a45d2127d89a7a86909c3329a943491a17469219b42688fcccda1a4528aa5d8ac844c63e205218bbe556670e67f87319475698814a64e34d2719451,
  0x19f8c11ea5594b3f90881124ff04d3694a2296aab14a55a3e4b958909b473294452049e5991c3ee2e8787a9ccfa0bc6505e23bd5195892107d2361ef54150946,
  0xc8c262a048589ea42ab1a6a58f92c7d8734653369a420bca9484949fa5a8a97ad1d3307dcfd2721e7a949939ce9f0b28e8585f195889ea7ea5a174f59daa3f11,
  0x44ae5211622088a309d41
               ]) (by decide +kernel))
               (br 124
                (chk 8 4 2 2 4 16 (p512 [
  0xe8d05094af711a7a96a6d558469a6a5284152f75299217c4f0b9145598502891aa24aa913c2a466611aaa591a30844cc50154aadee58843cfaf54046a9e50291,
  0x14c921e83b56b6315568118a5495627f332d43ec7d164717a94236c5c5a98d621b44092920642a12e81f8f70716a63828405027d2d48098d1f2623551d80c5de,
  0x156751ec3ec1433a62b30425ee33b14a6209b46994a3a8f79898c3dea63c8d31eea5163293
                ]) (by decide +kernel))
                (chk 9 7 4 4 5 18 (p512 [
  0x5543250f63de2e338cd7d8373dc7bc15568954816c4e8c9924043389d19185aa0e45d5ca84668aaa585adee163d5018e8fb49ca98c95328f07153176aa756721,
  0x7e8fccc7aa33172028b9aa31bdc7abec1f7073fd0f32f177a97226707989178c881164ab326029d1aa809190fb2b18e0a415eea12227a8da569aa4660a0f7054,
  0x8488980ad42296a4760222487915024951994848a0592b314180a22a920a3491a649aa539abdc8c9aa1439e942d523469c7602496222941397d077a8ad10766a,
  0x98f2323f51ea64651f0be81233298ba95662243ea04a514a949622b622509aa294529ab0128a55a8258c45031713a409051a44542e56b3928a5534559925089c,
  0xe6a49d07354a594a7d99249e3260a847d902849928959c14474c55a896a32fd8f9191faab354c980842d92589f45291d1931f465fa4652d4c51f88c5d522441f,
  0x92028387f09112405114ebed4a43c4094aa12243557ba380b8bd1f325020cd529ec69142d52dcf420e3731d2cf2b3142449079285351458a34a13e9fe1f72751,
  0x1a4749125b5103ea7491a7a0f292ea48e0eaccc62e0ce23a34ab95bd414f8ba56fd4e929514ab3549fa569d7ac9453dea7e8ab99e571958aa4839013f5422048,
  0x52a86f533a348c9fa7d88aa10aa85839a74938e645338c27921e7f88643cfb83850aac8d93899aad231f65657c13df727355479a833a0e8ba3a9d0ca6a8fb4e9,
  0x109445250c63edea7d114495fa52a320fafd18d077aa443f4
                ]) (by decide +kernel))
               )
              )
             )
            )
           )
           (br 57
            (br 87
             (br 76
              (chk 9 4 3 2 5 16 (p512 [
  0xec452a15666c2d3d34c2b974355ee6b92d8589569a841b5a6891f61d4d7699f5f23d47ab2552554238be258d34e87b44c1c90b3c669426a8d32b99e44be4e281,
  0xc98c469aa3e94511c9ad2c94a2f0f3197c41d427a91241ca534c3d9f49e1f4ae1746795c471f46094a17496558ae1f643052428398218275278ae44c249aa129,
  0x571ec2711ca51b4faf909e468571924691c3b3e88a9828386a9b4c1d191c5aa42278ae790a5829a615e2e909f52a1a69aa224715c888ae8d2227b111238ae7d7,
  0x9c4653d8270c943cf6369a65733cfaa919a569422849512d45d2a711474a6564ae2247468c1057e564713c9688c2c2b9c4d33c8b52ac5a9b4a5448948f2889aa,
  0xe2a3c95c8a982234468f25793866956896b8d5415ee2344493e0f2104b4491530410a24792bc5c8ba4236982679f46b81d99e95238570cd16c4e40466c54cf2b,
  0x11c27b4d5f22a448f2ab11247
              ]) (by decide +kernel))
              (br 68
               (chk 8 4 2 2 5 15 (p512 [
  0xdaa43a942469b41b4fd4a96a16a2fc5d1b115599225a8e99aa53245a9521fa27528ae64914234b533a227b88da2862b5c5f559926107bd154a7d409452a59ef9,
  0xab8bc4404e3b8f8fb0d47e558f7228fb0fcab29c852aa507fa34ce1389e40883c1433a344f54b3c7e91a50b244aa623e8a9838b27b87bb14b512a45d4a9a88d7,
  0x8d0d71e60b4d4c446c542e60a2362b114ac848ca1e2d59a279a634ccd0fb668fa278a66719a3e89e0cd33a347f0711a3e89ef7548425171f9844f20e9a9ee43c,
  0x3ec1fa4e8ea9588a3a2a43a8d229a549e2fc5c124752125a8c281103250753c9251d62b114a8228c3171617bc95522fcac2794d4c515548
               ]) (by decide +kernel))
               (chk 9 5 3 3 5 19 (p512 [
  0xd21683a4e41d9e14b052568b99e31c1c2b8cf339aef54684318da6950d5295f2368238c695274a920284c5e0ea12428b81fc5e0e18c5a9a631be52a67904fa81,
  0x74c112d2358243d354ed9e55a541f2678b882a7a43304f511acf35408c8662aad2a452a4e21f282a54d5295422c4f720e2c4cd7a972a919212558a26b534e2e9,
  0x2699a228cd90882bf4d343c66984b57c98234c69c84f983c2496a323343b0fc179ea455289696a46aad0f34df229453e1669be5f6212d3464b583c5d2a0d583a,
  0xa43d9e495ab0711946a5ac11194949aa5828aac95052aca5336232129235d5687905928f541c2ba0eb12ad6a20f2d33452b146ba0e8d7d907162fb69be4bbaaa,
  0xa2ebdc34cea46a94234ea10cced508d11ac12be54be4389426d5895c6305d46a223a8f2cf3ea5405e7aa95071572520eb50b53ec5ac659e3ed25529823ed1925,
  0x8d4219cf711cf91f630905319d6223551108e7bab642a50c27d890bed0522f29258c6c101c91c879f63f468c63ec8d2d5f2cf3c8752d48d0f51eb072ea230b11,
  0x47d0b41c3f7d8cd96a1e6752c54699722ba266b9f6fd4647e8fd2d5561f6673dd4b11156a790b15d077d9aef58b82587e27aac19e0e959f20fc838ce4b125969,
  0x352b43d4f93099cd707c339ae21e7d8cf211ae1cbe59e7b8fece2aca29eb051ef193547c8431b4f958a0eb5958f91f294ac4c6226611c4a3b34ad2d426a52588,
  0x509313d47a95a50ca4fa3251114a1d8be3886a8fb2950c5cb531845ca65acacf5354daf914b3ecf719e47e2a6a99b07908fb2d4678b555d4134e0f45355f23d4,
  0x4a46495b2b15a50bec6a8fd0a626c5542324f756c5c1622999cc91d8f51eac9216a5958c9069d141733a5e7b8af0b35e2e679f46a898b54ab
               ]) (by decide +kernel))
              )
             )
             (chk 5 4 2 2 1 8 0x16f49d3356cf98ba04469224a85aa54f64adf2287173ddfe3e4be67 (by decide +kernel))
            )
            (br 103
             (chk 8 3 2 2 4 13 (p512 [
  0xdbfd32274a11f2319432503d3ec794e43eaa53a0fa7daa51b050792847a3095243ca12a4917cb544e9522449d3ebf41f53a309121e5321f4997c8e246bd502af,
  0x7efb548889429d0fb2e51a235aaa9142548f2f94888283138a744688d3ed5582a223edfaa93e5122028aa1e13c2bb542bc54e243e16b309d3ec8d569aaa921e7,
  0x3a31843dea50a752218c7a9ae3d4829d2450216a38c9c5a8476a9f66493d325f02e87940a74992d88e03e9fa814e9325b11dee571aa3243392d326567c9f483a,
  0x2e43d40cd72242d4d526a7ebee1e7ba543ca44355424a87d0fa952461e284957da045aa0a23eb3d8cb796c68c1c2d90a488de1e152a1818a93f48396df69d1
             ]) (by decide +kernel))
             (br 87
              (br 64
               (chk 9 6 3 3 4 18 (p512 [
  0xa0b271e4208f735cf9389174493c95912274d5918d57c95e020d5649f4668bea10ca2fa264a0c25f0a9649227d0be559922d8ca890ae3ee2e35c7d7c9c5ea99,
  0xfb69a94c90ce54a85f2891722c8b33e433b4cfa0f96a9f4279f25f838b38c82797c44c2ea360e699f42170734cfa59985ea9123a599f2668cd0823c99a575082,
  0x7ea124eb34413388bb4c9e19c1859a83882279a717425fe274d32f8c508a528c213c69ad4612fc5d56648d72126ba2e5a82fbdc55a570546866a34ab35df6414,
  0x8aea92285299c6a94b171422c5522f8a92962f071521c4fd588ba66bd4fa0318ce0e58be4329eaa930a34668cd41466a0b45308c534841d2543d53214d42a602,
  0xb5294b12f92d48d0f3eca51a685c1cf53e90955c5c4ac82c1d9252aa435c514845e839ea5984f35cfa710ab389aa529f20cd17cce19d42ab3e47132464a0e7b,
  0x6317c2d4fa1e612d5
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 17 (p512 [
  0xf9f42c4c983a2e711eeb320a3a8f5354e256889a430720af7648f55593c299ee6991a34c326628ba3af513b01388ff4a47fa5323253153e4fa49cf75995d5299,
  0x7b16d6b211152856a8ea0b2920e1b52180a1264e0ad53890f8590b1a66326a06ea509d35318699c47d36b54054e2ab7c87bb24d3121324f745d3a4688d34c3b7,
  0x8e261152369d6263cb55f29109e3292345d076a85747e524a5ee2744eade2d85b2095c4f0c395cb71f252f704f569ea1e43cc5c4f6a84f45653353190509e6d1,
  0x917448faa97ca34879922ac6a8d58bc4c5594a6abdc1b9aa7a8fb1f5924f22e295566a8fc599123e99c7aac5523d4a52244953b5095a20f0f3e87d14c710a950,
  0x8ff4491d11f8b8a52b5f71506589bf4ba28493a0efb8285d324fa06af514c655892b0a54495b170aa43d2f949f5ee07b95b7d52c5cb515c389ea6a9b4568c27d,
  0x9ac145d0ca45dfed313a274a589927828c514b110452dbf41bc14ba294629fb1713a52c95eeab2023298a548f2b3324218ae6a8aaa6a393fc89b554252
               ]) (by decide +kernel))
              )
              (chk 6 3 2 1 4 9 (p512 [
  0x12f48cb929216a9daf8f71931f8196c2745b8baac42d42648812a8c92381629d2dc7dee13c1fb1f8ba12953e43085e166b58f9097fbdd5667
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
private theorem m1_sub_0 : ClosedState 218 (0x102001000080040000000000000000000, 0x2000000000000000000000005ffe000040108000000000000000000) :=
  (br 70
   (chk 9 3 2 1 4 18 (p512 [
  0x43165a10df2164be4484c89e7baf4cb29da614ed31fcc33dc698cb53987992bc475a665a660a2e4fd8186510590c1ca520e7ba7c619271710e1bdee90c0e328f,
  0x3e8511265aa4629f241ca53e50a4d62399538890f929cc11ae89bf95e659531d14e7c97a914c8d7164c50b26b98aa53e4628b2314594d95d3b885538b46545c1,
  0x4face52c0c329232ad37528ab28d131753bf49593e5489b7c89b448a927c4db16661730732c6b997354841ac875caa5862e4c335c7c89f3897a4d623270f95e9,
  0x62e5492d89c7632a514a458bd22c939ee2a48b89c8caa97aa2c657244d034d832a8b3d1471317a4da12b92942a4e648d13474a6cb4493527b392142266abd2a4,
  0xd8a53853a2ca9968c53e47728c62a363dcff41e668b113629f31701de6ac15852d62c24969035bc4f223278ea9e4609f7ba27352561ae22dee51dfe0630b4d30,
  0x7cd75e944c545a6c27c8b7b946246559f2f7237138ea5a4d41fe9b918de3fd56f720e2f8f717d3684a8c8e9232266b2111622ca33fe627b9358bc4d7aa711722,
  0x7d8a772462644588b669ee899131e4f79ac8d2d6297a7105c956bd32a8a65a24668f7629235c891cfd2b40c32a268231442944c1224448772067f03848c56184,
  0x226ff35c839967b8f78ca7c609193de0e8b0bd45e0e246cd7c8c328a0444cc14d58a1ee89aaa60c745ecd6464855569ae42f99a6588b9
   ]) (by decide +kernel))
   (br 85
    (chk 9 5 3 3 5 19 (p512 [
  0xfb1c3bc9c244de17e9e7f8853e4668ef273fd8c429f31b1ce2621ccd144892cc3159a3e4e61c48942c4d161124c9f32510e4d8b3a290b1d262ff0cd92c7e42ad,
  0x2d5e8ff82c7642a719a4f4cd24a42a24889332365893cd44b4f746475228631d265661663b9141fd66f70a09156698cf60618acd11247ce63f9dc37b1df20859,
  0x46cfe8b898116f744e563dd378bc75417f91d1f234c271f3fc0fe69c9c928ca857c8f934cb395dfc35c795145ac982814a899f26faf93514e3e7faf4659550e3,
  0xe46a50a53f8de9100b37a6dee3f452a471714af90e68f9dc164fe8b4394f3f51f1f2849223152da7a3e7f24625b2748cc9d3cfe2ce3ef712b53d1f5e9f31b15d,
  0xd167124e6b8c55e9664954117cd712244af4772ccde214d72247bace123dc6289e44922439ee6f81a6c3294a0fe37af4fd358bd22c224fe24e7f32e5a3792b47,
  0xa6287324caf244899285710a328fec5102af2242255e69b5c913786ba042cdae7f923054c859b36121bcc516644a7e27b5c733fc47491414f9598d76293f85c4,
  0x4a6ba2c7b8966bc5c8da663e206931ac5289148e127f2363fc7cbe22ebd1531317c0c4ee8f8a6cd35c9e9328b87f47e3214c85669af272463f99b0937acc59a8,
  0x51bf4f91134857a4846f1e55e51c741fe4f44d7a518458ea2c325164ca43056ba24336062268b6b88b7b92b244a50cd224a589a2c4f437938899de7f093f8899,
  0x4392314f93a728dbe4c1182c782953099579fe811fe850a64093244ccd1a8b22962e4fe065f659dc96903918a923f17103097ea0a25a6f42422eaf46d3f89a7a,
  0x1091278ba134f3fc124a22f90abd26452b2cd72265e9ae45e4644df295a046b8ae428ba379163e484cdd2d6688124e8dbe4c7
    ]) (by decide +kernel))
    (br 130
     (chk 9 4 2 2 5 19 (p512 [
  0xe5a66398a4d9677f0fa1f58a66b251e0259fe4e998e669acf7f3245c88917d862f54628d1330c698d69f2a73230d9259caca095f53cf728df29b07d7cc6d4e6f,
  0x172d07d4849b9fac6132164fd0b3052b3f97148d464d8c112393a8cbdb1c1fcfa92aa65a264c790dfd1b59844af4c50e69134c4eda6d7085458e67b9a66b84c2,
  0x6535cc9458d313e0a31f45e64af17a34c8b7ca42d74495b4dc5130457b5d1b06b449ae315f24dc8935d1b8eaf43b9162f573214d8959fca324a42c849297a9f9,
  0xc8c4c98e92c86feb32161fcd613f0717d861acc709f9597a89a4417d46855c89e98a9a9729f2f5ae15eb92164f8d60fb2b1ad8a8da8cee182b944c2a4315c9dc,
  0xa9c919961865b0b691b35ee518f9095c9cfe7bb0c3dcd621946a716893a8cc718e24d877b87f6187b98e5132ca53e95d31d3232c99429275196c335277b8c551,
  0x626af962996314319f4c33ca6c478cb4f9077c88f11ef92467ca7f32112a28ca4b4faf9648a50be9b0fb1b19669a369f3c86199252be45fcf29f2fe1c4f31d90,
  0xd34852d1ac93659256b9e53e64889548d3081938772da6f0b11e359463b91b319929cb15f27d18232cb904ca23287c986891f28f0e6c532d928b0a64588b8598,
  0xf990869a3c8763b0c7c85b48e4e3999227cc70aa8ec8ca5658f9039af49f69a6ed7294cb4787c93e64b5d129915e1457291829a4251242a548cf24acc74fc528,
  0x20e20e8f85a3ab915e4f95264b2c638f964a4c3c865a250723cd73e49ab4d3e2e552494af324
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 14 (p512 [
  0xe8658d717439cc5e8206b2873dd122e6462067b3913d44889146bd5c84110e65c8e3a857e85f3f525245273fc9f2828e898c749f1726b22cf4649458ec855ad3,
  0xc496a26424c5234742248b92a2ef720ea320e2c8e6a99121ae6a28c4f1ae3a6f11e4951283c85722049911e45e7e31d3f9ea1c5e89f22d4e658b913e409e46b9,
  0x554f432d03aaaeb417e898b165a5bd030d7a0b3457a126b99aa312ba09f33d9284daf4cb4ac26d467bc0c939279bade8911362be4c79ac8c9a91b47a3a41cf91,
  0x4d65af90d621cbd7ea5a40cfa0fe7ecd5454b54ec11133fc89bf422cca3f66a17a6517b351168505b5c669fead9b832af48104f206436ba2cc337a243e916aa9,
  0xe4fd8abd31e5a31cbd0cd2b64a429bc56cde7b071ee5f45d11e3ea168a13790b5c21d3d4dab64a46d2724e9ba8d5f6289b1ee3de3e1ce1649e26c59a89eab545,
  0x4cc7c539fe6baf4c715a334a3c264209b5eb14d751866c0ca919ac3438cd14
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_1 : ClosedState 218 (0x40000102001000084000000000000000000000, 0x2000000000000000001000005ffe000000040000000000000000000) :=
  (br 158
   (chk 7 7 4 4 4 14 (p512 [
  0xa18f154dd47938cd98be452a32b8a2a56d0717a68b1c2d48aff88a821c5f217a7ce2ca19ba7c55a1224e889f2ab2854a2a893916bd31e2a51ca09a32b52636b3,
  0x2bb115045aa4a3354a24b27a0b44174718a8cab29ee1a54a1ad11295253dd1e425133dcff12ea521289aae865c54149cccc4c194d2a598af4a7a2
   ]) (by decide +kernel))
   (br 124
    (chk 6 5 3 3 5 9 (p512 [
  0xc5a94a4b91b2ccc993a6353065cd4b58e8bd93aac4891f9991f458fa1e489011adc6cab5a8688d2c704b1e46f3288f9946f34aad4a22422cf244d944ba966ecd,
  0x47492a628e8a152c6
    ]) (by decide +kernel))
    (br 79
     (chk 6 4 2 2 4 11 (p512 [
  0x163c1cff0c57fa0ea7069a2dff1f1fe6897a9b20e47ede9396a54a3c9394d8fab654c6c8dacc444a93a91d44468a225291639b1c84916ff11122d8e7fcdd2ecd,
  0xc70a
     ]) (by decide +kernel))
     (br 89
      (chk 8 5 3 3 4 14 (p512 [
  0xcb1c689327ba4aab93d14558aec94d104993aaeca325124255d33d2b24e9fa128f12e63a3eab89cdc8f8d16691347dee125bbb25912e2c8a26ab1eea195a931b,
  0x948e8924bd0d490b72b13fb198f1305b44d1ef7938971972711692bdcb1c4e3eab19a4fd928c9ee334a924a9723a89c651e216cd256f71ef1f558974646490e8,
  0xef72169584b9064354c17d2f619fc4c44cfe8b18e54884c55254b9a20971896c9b22dee3dc9da5685a5d192328b89a3cb1a5622e260b645cac9fc8c95c95ee4,
  0x24a8492588a3a9705f419
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 18 (p512 [
  0x92941da486918e8fc8c1c4471cd1129447a3f2534a5cb5688ff4acc70ea46d264391e0e647a5d16c912b0de45a5ceb1d0579fe47c451d4b864d0c8f499a552cd,
  0xbd53d3593d4cf708ac9cff3de9ec717a7f9a32b1095d923295a2c9a5626b091766f5ecfc3794f639a31b09125ca51a98a47a2d57130648d248a3ab8a5ca5228c,
  0x378d8a48a95a98f074c4a51525ac8cc912320dfe8d912838c947d075ea5623d1963c54658d64dd459887baa4d13e8ff639378f8bfb1ca91771f3dd1e97458bb0,
  0xd6b4516a5086b21d0649a3d52223074ec939cc939093452e64af4ab8d12f5359385dad4d153d2b9faa4574a15db1e6e256a99498caf4454a941b1c52b4454a93,
  0xe9707195a0cbb6389754d2b18b4c5094b992c7a290b3248590b326c27fa5c5092b41b1d1e48c9fcac4192f3b2a69f942bb1421ad065db1ca18a0c752e6492b3f,
  0xf5592754d1f52636bd20e47844a0e91cad4954c83a6691992559435d39b1c4b8a9c748c8698e9766a0fa2abfd6a5351192aa4919066492e454631152349c2fa0,
  0xa549d5314a5a922424a5279168f24f1b18a4cd4a9f9651a6ff54c4b8e68b4792726a534a531632919793163b2b56c49d4a4d9231
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_2 : ClosedState 218 (0x1000102001000084000000000000000000000, 0x2000000000000000040000005ffe000000040000000000000000000) :=
  (br 146
   (chk 7 3 2 2 4 13 (p512 [
  0xf4ed2726aa19094ee9a9752c6431d924ca163e5912ea8aa8b19528bd0f3595c8c9668cb2d4732bf1f3dd36ab05d6496a426323e4574ad0934e6e32cb32a676a1,
  0xc94531e1245cb356d459e9098db244aea623d3f6687322ca3a5d3619ec92e5a64d56a2d53e20693b25f252cdc4ecd228a4e26aa6d4d0b2ca43abc59a6d922e4a,
  0x23c57af4b90c77
   ]) (by decide +kernel))
   (chk 9 5 3 3 6 16 (p512 [
  0x49652d67ac99b8d106ab51925acf54d1929996b159194a45d652d51522e7c94a8e838c74c94f4ca51d1d2d6561a5ff373068a8b350cb59f8b322cfe7fc8d56cd,
  0xe66e344cf1366514246932ff14f1b19e69976add0cab918278fad315e1f51a8ea468b3e47fa7c43aae2ab50d255d125756b45c69a2a12535659e8226b27cc743,
  0x1922e53c8c69d65722f47fa26c931cb317a99c641a6bd358ff5089959c8c4654a439728b55c54a18fa678751e46893d3460e699128b176508a7438faa912e9f3,
  0x234bd8f92b1e55e56c8b09eaf1fe23f33a9a6cf928b136495b1926994f672ce6992e7d13ea124e458a122dfeb0b1e4627cd313d93ccc3e91f3fd4e99a2e32267,
  0x4af48b3e51e44d2349e862f4ff27ec7988752156737559652ea9a895976c713652aad328da672312b528699ff35166a54c8c734e2e296673750c745e916a9ab6,
  0x525629e6a8dc8c5c85da76cf2b65da5e6a5e54356c84b3cad88697a2cdda60ca47a5697226b7899917317f9435348d9f9432ce4f2317a468f246d3f234ffb384,
  0xad1f6488b2be321c5ee06b4693f3150cb391a6c6897a13e691ac8b4285cd9c7fcc5439a8d132c85528458c749cbd3fe6b5d266849fe854b8539964bcd483a7b4,
  0x8d27e3e1945d912b289e8d9bb4c5c99e8496621241a155fa68834cd4b1905d44d0611b1329d791132ec4f46cc6ca59c8c308d242b24b2a32698bb91abc24e4f1,
  0x42a355b0
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_3 : ClosedState 218 (0x102001000084000000000000000000000, 0x2000000000000000041000005ffe000000040000000000000000000) :=
  (br 67
   (chk 9 4 3 2 5 18 (p512 [
  0x12945299a64cdc298d6977f89ac74fd494228a525e3a59dfb3d18aa18fa1f507579ff1323eb311a9ec563247c3dd232463e27acca70653889a7f0778fbfd568b,
  0x197bc7d561ee4f31d1e2ac4c93d455422a5499fb1c8cbdc64a127f8dacc3786f12e40d6a3e592294fe659b8b322a235931f3de3615e8d1bd7225d8e31d0711a5,
  0x1b23e4796c66c2d064548a9fa8ca3576a90627ba2a424fd40d25466166593f9186597c791224749e0f2225453ac7442c4503a0903919ef3f24e21a0649d033f9,
  0x8cb3f8cb39be467997035082ee7e849acf92127ca6c8f9ff3b19f034b98c8d839ced0b46e266688925c25d237ba7e2a86f23d8e4fcf79d9ac4dd9a6391522627,
  0xa50a44b60e6ab325370fa65b1c678c966a3f03226d142850b1cc9579dc4895e4562624a359964dbe447b1d9213644e366686b26d1ef95a86f16c64a0c730cb63,
  0xacc9348c5326231941b1c0a2ab639364188611a515d8bb838cd0c76491acf1768f0cb63bfce62348cc2c31d071b0cabb48826b1c2531455aec5d90c2791e7311,
  0x487d3149ea864608aa514a88cf632424d124418a46679fe97246425232134f3fd56a10d6c98991e50c50aac1e49701d961d8b68dc8c488798d8b625cd667cdc2,
  0x733d6b411256593629efd476262d4a522252c9488bf67b1920624c735d93626a88bf4cd085468ed720e64bc748ecf5fe1767ecfc7922f0940d57231113c8a18,
  0x9726c679e4f91221cc7f7c92e10e3eab1222189e4d5257c9
   ]) (by decide +kernel))
   (br 137
    (chk 9 3 2 2 4 17 (p512 [
  0x9cf6324554514588cdc8f98e47c5e455ff41149938b33ddfb1926259cf5564dcff8e846d249bc7459bf4a09f28eaa459c253d50822caf64a331526f1d4f56b1b,
  0xee46c244ae7f1555a2c7c8a2c569e2f4f9132c7276af13b8a9fa8ba084454f66d166e263155161231cbd9e89bb3d5b2b6832b652a34514abaa74193c5447966a,
  0x9abde322822f4c77f9f23fe3ec91fe638ff91a32464713e6ba41e12970c94fc717f9728d27e7cad62a47cc711291cfc3f91e8f919a2a7ef714a638b9244a59f9,
  0x1fe8f9fa84ab7235daac5c8fe7f9093f47e9ee534b91f48c57cd42cc8b3d1fe3fe46a7bdca28752152e29c259227acd4756a53c9596391967173fd0714951656,
  0xe1207f31ee25089784d04c1cdd2312745531127599e44c52e63c268249cc79b9ee47cc73fe47639f93f0bd3126a8e9fb0b21227a8ecfd8e68cdc8e9278aab719,
  0xba473f59a843fd9a8e8e61ff1d548c684891a82a98aad42cc7704bb19fcc7938bd26a9392e59c648f9667f98f237b9350c998a9e47af4b324659bdcbba468ab1,
  0x668f4b8ff196a931c4dd8c8a9c50b1e55e0e70913caf1e433e6e7f863d8d1e975dc640c8e23f51d20e6e4d63256d9217664b1d377c9230c77bbf4a0c55524549,
  0xcb0ff689f259a129b4b89b32d3726a8e8939ae6e8aa5d732326a26d7a59951548478d683639530e68acad3d18ecb93826d7a54bdd571964dc9cb309b3dd7a639,
  0x7f92e12e57a3cffa098f15166454c74ddf249d2b5ecf426d094796115ec715e4d98b4515e63cfe8218e739bcd43f5095d838c55fe4f5376498e0e67fa2a6b166,
  0x4ac9b3dc428a94268aa4bf4c515e
    ]) (by decide +kernel))
    (br 158
     (chk 9 4 3 2 6 20 (p512 [
  0x71377c9e4f750850b2c8b07f7c9a249dee45aae462073745c528f74248f42937a2c753b15623dee3cc9e321fccd48c3ccfc66936c9292a114a9297a8ac6636b3,
  0x5645cf791a82cd1173c9ef2724e63c755620693b349f8bd336671d9bbe41c4f9668f924ecd3dd1e0bb9fd3f2fac6c719a4255f546822245d9bc9cf75582154ac,
  0xcd295a24fd4d33c67b4414a8f6393e6b9a90314a4f9154234cb3aac29613351f4428fa308d322d09296cf255ecdc455651169b2bd1e19acb196a122cc99188ba,
  0x18e8b9a2574d1929237ea2cd6494b533cf234c7fa2e2a455090bd7fcec3deb6a7a2b339a85e9275398f4f8dc6422d924947f93e2ba8363d9cd64445ac7525246,
  0x763a85561fe4fd366b3355b8dc8c2859647492a7cfd4d94d41d2350d1631c2961269b4452af48888b9a54a2a62191238a157a2d53e50d274cd8f252224f98efd,
  0xda0f3323a669434da573f7f91729cadcac4294a5048d5e9a24546594f63c59f445571a6d0c999fa93a064d6fa7fcc5723fcbd01216e4f432663362e81a23310f,
  0xf47babc9b9ab24194a54758e13e35b4cc922a842848a68ad246d63346824d592b51ee669153de863dd42475353f4bd988bd58c69967286c66493653a87273dca,
  0x3c9168d1741fd7a639a27d1166397a1fe567335895a0e195eebdb4842b443e8bd45d72455fe6ba0b4c4ba4a1064ccad8e21212a6695d7d4126d253dd7a3dc795,
  0xd1172689367f98e6b1a2cd29a215a20fb1d495437b97a194
     ]) (by decide +kernel))
     (br 102
      (chk 9 4 2 1 5 15 (p512 [
  0xfc553164834b251d1925c8c488b449d8c9639722ce36a92964a4ac7f4c4a08f2528916389325c91598ff4589722d6b1d166459891ae93150d2174a568c955723,
  0xd63a1a41a50b92a3ad111b5a63b491e54a4cc2ead51b7ccdc52875214b90c73454a42995418e9431f48b2e4ff8a88d99e83a3f3723eff237155a88511659e367,
  0x4ceb32524b3108b2ce4a21731a28c445d03a283ed95415364a1272553662a923681a2e114a998dc5496491b31d27166424ea88a5c2ecc43148f15369224d13aa,
  0xd24f0c7348bb1d3248b3164d83a90b1d325099391192acc525922ca7588cc41cd1d3a9220ec555647cab2cd4323e5accd4d7cd049388e1a52e41d2746d035a8,
  0xd4c2d62b490f2448de4ae92f922228b2b525439391551443226661e454d14852254d9888dcc454c54858f94d928cf0ae4fc550915d0d6a9114d13ac7464c956a,
  0x11b3f51515325109ae9522cc933e8aec96ca6911f4cc2b9368fcc68a23c8b4c62a25c71222a6d750992
      ]) (by decide +kernel))
      (chk 8 5 2 2 5 16 (p512 [
  0xbae4ada562f536ab1671b919330c7a888b31e8b1d59449ecb43286b2a3b4d213358c91b284c71424b92b2f90757a4e514b94d94d8dc6430a4ed34f8c7475f325,
  0xfcc72ccab11a63966c9294849a7357e96a40d0720ec727c5998e9993388859d6e6aa4c663b4517d5c8a9444690c765a76a295645d7cbd8e8d30798e852da4794,
  0x3527e3ab49514ed3329452a9c95bf42cd8e7faae9da87359192364cc48c99246a462acc94658a1e5690622f5032a51b46c8d198ed34598abd34b38c899c65634,
  0x1726389b7fc8e7e34cb55251b9dc74476b6678af648ab23a559fe3fe3e83156b32924ad56a1a9c4f97a38956b0a6e4642481a9255d9e91c7484af633351751ff,
  0x64ccc64d25111a6918ab46d6a629235985eaba6991f919f22d55351998afd94b5
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_4 : ClosedState 218 (0x1020010000a0000000000000000000000, 0x2000000000000000000000005ffe000004040800000000000000000) :=
  (br 150
   (chk 9 5 2 2 5 13 (p512 [
  0x7132529028f9bd7a12710269caa62bd146cd2a592226bd2949298ac948632256464d13349bb8a475f34a21d9a2634d464fd21d4a21d8b1f558488fec72ad431b,
  0xfdee14566a1cd7125132563a92b1d57a7ea5c1d52e5c5135e9fa6294b27226515279283fa949153932f78faac378834886311cc70fa449e4835298b107496284,
  0x2644deff6b8ec154a10b1166f9f8ff0562b1c2f8ee6283fa452b4554a4ac9598b3f57e6e19a65cfc1d4bd6698a529fc3a9091bc890ded15ea5e4e6b91322645c,
  0xc14a1529fa0898ea12326262fcfc3fa73275e9273258b3712610c4f4b87d4188585e9ba5cde22a3a9fc42d2e4191705489134e448c547c986508f242cf9938c3,
  0x8febd1eec52aa929254883ac7cf75ea5c47d4a5e8c5649274bc64a124e345112a60a1a305494a5668c9628d14943aa0aa94bd14414754b8831bd52648418f253,
  0x5345
   ]) (by decide +kernel))
   (br 75
    (chk 9 5 2 2 6 16 (p512 [
  0x9fa0d147f3e8409f4d129c9d1530d220d65356c42cfa419229f0d1494d6339171f0531f55b9f9166f0de3f88b42922ab1562bafe238b92ac858e87d85a057b05,
  0xfe504998fc9d560ab2e49f939278faf633151477b90222c6f428811bc4fca68f8df252e8b92be7b9fc344c99f8ab93c7c9f91644927689bd5216c9b2ac42a3a0,
  0x409fc6694230ccd648ab5f53727e471f7ec94668cd2f502122cd11d15c5ea3b5f378bd4f93f305038fae64644c14d2b2f8ff17246a08bd81c7c0a76744d2b9f8,
  0xaac8499a334f75582da8c5d336468112128e4e7b93f195e8cd10a5e866dbd3791946508638af234ed53849278bcfc8c8cd40a7c428872445e97d56224a11425f,
  0x248b34212855c8eabd19a26c7f7b8cd2f64e1ef3f40e3eab9188fae45c875aa9039aa26bd8cc74a08ba4fd0944646485923dd0924681a123dd3d4dcc9938c990,
  0x72aa2166a2167b2710a116859ac7d564650b12285cd42f9364d4d22e6168540af416f5e88566cfc6690a7f0cd93a071f1137ea3e908cd638cd2f64f37558c715,
  0x32491992fd0fa91122446466487d284912e4264a1a089b85a0466a7dfa851410f48fc650a48c7f172488bf1
    ]) (by decide +kernel))
    (br 80
     (chk 7 3 2 1 4 14 (p512 [
  0x6c9131e4f1d053a131d27d0a31d23159185c9256387d29dee8518655a460a0f731e3a85a14cf27c55a46320898e81f29192c76460d655c750b8c92782b1cfea5,
  0xe4858aa84956c918e991133dd2b8e9138591f4da049f122122558cf95c758e81847cf7256c718e9b96d0a0eec7488cf1
     ]) (by decide +kernel))
     (br 85
      (chk 9 5 3 3 7 17 (p512 [
  0x3a6dee1a29126c9929c9096c334bd48919529fc5ea4af793889a2c8924422c9b21e6e649132517a3264a829faa7216991256697a136cd225195362a82d06371f,
  0x9b3f1a22e88ca0a66c9d7a414829354a5f489fc64a0a58d0e6b9218992b22c5e99a2fc843b8f9475195291942a1c2da6e0629d631538c912870ff130b72b0853,
  0xa52822fcfd0e24a8bada0c3777e9198a893a272324e7bc657a2f5a249e0aa54492724f3714aa713729e4f050f73364e26e53c9d1546e275f12744ccdc091d5de,
  0xb343792b4588b8d97b13256d7893b3bde8226424e3a85a832714a264912fb1c89885a94de1fa2c4c916f782cfc0f78ca96261c41d4e2a93152642829d4393a2e,
  0x77e8c99ac2c6389f5306f668cd295fa62837b1c48a5679b488b31eab1d9b89e9330325689bdcd70cd2b8d66f0571acf25f918c507e17d178198e458de2154d4d,
  0x11717d1314e44c9c93ae4d723663b3460a6c45936899ae314cd2f466c96aa31c24b115359a5e9351d4c52bd944acacc9d1
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 17 (p512 [
  0xd1468f9264d98ec927c28d1d27cde64c150a1165d0fb0b2051d27c5392193a2a409e42a4ce23ef746c6f4590e5193e314bd11ccf0a38f8be67bf49f40a0d4b19,
  0x6b91d4a1fd8a1394d99a52c6cb95ea2cdf0523a3f881379051d51111681102914199222c338fe248835ca24648cf19e831bd163fa042ea457a18f1d222fd23eb,
  0x31c5c9029b43a8c5eb043450b23a9920c8952aa4134d13e485ae495a2a8129d4a2045c902a35ea142b8a72f4a914e8914a9f4098e7f10a549ae3f93d23a6684c,
  0xa14f21fc678fe33c8e64a8c931469f1a24f8fe27c8e64b144fa3e13ea322d723251b40af46793e33c9f40a95060a54cb1c272551e5020f5452471f4c8cd56d3e,
  0x82aae48f8154b691b44917b8fe9f3247ba36648b91464d99a5f9f8fec5236618cd10e4cb1c2d2e41564a4ccf64e222b98aa94aaa4a23ea73e50b5293e649824c,
  0x5a26d74249aa4a8aa8c7f5e815e2a92a6d9a1344ad1649c95215487142c628e29b24c35c877e97a992a50a8113217b15334a92ba7a42c6299a90cdd454089363,
  0x1f49290ecd1135e99a10efd3347d0895e99a574d8a9485130c7929fb37084d95457e8cd9298b4195826e2abd10acd9ec6c1153
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_5 : ClosedState 218 (0x102001000080100000000000000000000, 0x2000000000000000000000005ffe000024040000000000000000000) :=
  (br 126
   (chk 8 3 1 1 4 14 (p512 [
  0xb9464cb1ca9408b949c37cfe0648ca74fa145285ccd515468a53e8b92958e30c91a2f3513246abf41819350731645a8114a4ca149ba464de6a45d1a6b3dd3f3d,
  0xf13952891a94c58b9a54f92e5489913284986a511d529954692f1722aa9898d710c5151a0431455cd47f0e94f464895487bc750b26a62c4c8a94aa714a8d2827,
  0x993245052b265158e844d965dc74c352b1c7d234518cb449eea90a5419a68f89b47cb9234b69
   ]) (by decide +kernel))
   (br 82
    (chk 9 4 2 2 5 19 (p512 [
  0x945c7f8fe2ecc79ba320c725c8e8bb2cd726c750a20a2bc1b391ee29e0a0ce2a854685d9ac22a1c5d867359cc43a0a2bdae5c96c2e50e971324b60a5abdcfa81,
  0x4f0544d8a7c87a31c22eff23d3235c8491a32f72a63bc4c7c9722653f7ba262bc2ac954d43925359363a40d4d1af374652d2321560a1fdae5c934928b67a4550,
  0x3b9724dc6c828510e4bb190513e67a31cb946cfa16c8c1ae5c9763b371ae6589b5d92f2d0a2478e65ca364241d3b46c475055c8c57f91e8323a62a6dee9f18e2,
  0x29c20d4f2b2e4c78d8b51e45c98f234b44fe6631d2b2d9f30506b2e8fa7f91e155721fdaf370b5456e24acc7358c782c6e7a49463863ccd25a69f40d4ba7cc74,
  0x4c5536465a862a2648c741cc972163af940cb59bc5c4d5391f69a18ef98e8af4689baecaf31c9723e5a31cf923cb98a855d4f96973353e4a8a3c969863eb1e4e,
  0xf61b1c9691a6b9074fc82c4d312268391ec563831def1d4553da99272344164e4b51d31a9cc78d8398fe31b043f91ac535cc79bbe48e842a9ad0a271d6387ccf,
  0x34dc484bb49c6b3de3aa6a4a23c90a571d82899a131d42e324ccbb9194d20e43982928550f2438f422328cb2e93547c744fd0e47c2d8a42c90a6b1948d723fc8,
  0x874848d85cc851b2
    ]) (by decide +kernel))
    (chk 9 6 3 3 4 17 (p512 [
  0x744895ea0ce4a9237155c8619febb4787cb5cb905d2d8e23726a5c9535510a8f1f2bb484e69f2365c8af9c8e22e54e28c5d12457ce4713e8b91726f42a060a8d,
  0x39463b89126caf44cd723629c499472b4859e24e7bcae0e2ac9ca9aa74491b32df29faa42be560d6bb2be6a29e420ccfe1ee9b24cbb488ff1223fa9c4935e361,
  0xbb21444d8e81837932c745c9fc0e0e1758d18e8dc8c93a0a89cddf22651322e870c723a2e5d8ac744d44c9eec78ecb502c522e14e2ec75ee47495cb42ec653e4,
  0x7077ba7c8da4e92a8646cc79986595ec71371b918c70c326cee4fc9c3b93695ccd139bbe63a2131d1440e94f46d0b1dd0e9906123a6b26895c8d077ba7e5a45c,
  0xcf94963630e06192ff30e2a48c8a9414953318292a2a4ccae0a41513207071dc60cae468c86f12b4191e839d443a65139bb1c839224c8acb06560e2831365f13,
  0x49f50249d1b82b5c4252d2e8838bed33fc5d82ea162a449971711e3a11b2a50f1d7c9214d45da7c41d764ccd74fcdcf92327c8c195c6e0aa71fe23cd77c93e31,
  0x4b4a91f257d3f21243dfc8ca4a69c5e3a175179e8839f26f33cfa810479743ea3a8154bfc7fa361753e3289b26b214c90945454e0e6762a32d131d0ae4
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_6 : ClosedState 218 (0x102001000080000000000000000000000, 0x2000000000000000000000005ffe000024140000000000000000000) :=
  (br 75
   (br 77
    (br 64
     (chk 8 5 3 3 5 17 (p512 [
  0xd4281eea51e622428e2d132c6884714d725e9218ca2e0a215034862a8d0852f5a289a0610a5e84293522d11170305ec764696993258f85c99ad140d1e344fafd,
  0x59927d14a3349199ab932c7ca170510740d727fc75162f4693e43457a6106182a328b7b8474c72319acb34612851720f266c45395297a2e4849a2cd29430a131,
  0x9965191e4d114b26192a941bcaf05742e4a6122d7a4cc11d7b259089141489018935f281a9596651133dc61a950519a91689d4828bd415395292220aa5225236,
  0x2223dda3050f927a66cccc3036723dc8b0f927e7fd0c8f269773325ac38883d0f768934bb04728c8f2688e
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 20 (p512 [
  0x51094288d9a9338a884c75155295550e0a2359b235c852a3df32111d688b91a2ab9f8b54dc8ea2a7e97d17b3123646b92425eaae3e41c2f4d18c956f71e51f03,
  0xa51e4c3828a517a511a65a8f26a91a0a20a8d7f8bd09d2b8faac939557fa861ff5550d563fca549d1f1d68884af424a9aa66695c57b1911d42ca55e88b3451b0,
  0x3ca3cead115e23834a951e50c5285b1bc279fa571f19e2ae3e7b866aae6673037ad4a53e91142a3da2f916a2951e24f1f33c45a573705730e0a9ebfc2356a234,
  0xc15c915ca360aff19a46505358fa3c87f88ebd34a3d0a2248520a8995c912942463e6791f33e6e2f4b57f9cc9b91f9584e415137faac15c697ba7e33612424d6,
  0xf0de8f5a9f4558de399fe9588b234d223cfaa53f63e172479562a626c7c8323d22bd23a51a964a0d6899228d0d6a52864ce3e2fc8c82a6b191098ca3e9ba2615,
  0xa6177fdfc379fe438f2aa97cd62940b227a34891e47a2d4a53ec4454d2b1e8bd3ec6422e0a3c8a566c751e09aaa9221565152d95b0a4546c145e91d46ad4488f,
  0x9a49e0a599b8cf20a8999e7321c669e420d7a5291a3c92722d2d177133366e179668611ab529422d1a379ccfa33c7bbfc4d50567a4e399564151d1272674395a,
  0x1f11f25959272350b9ac148994623d1528d13958cf9a9058fc6435a3eab89bd554329ab1a6f1f9f884c4c42a8c8d4166b230de49cbe48c8e10e82bfc5296aba9,
  0x23ecd44c4264e44e3f4122a939378fa4a1bc8f11e8b14199917
     ]) (by decide +kernel))
    )
    (br 71
     (br 92
      (chk 7 3 2 2 4 14 (p512 [
  0xa2f42a656638bd2145d2bd042e90b1d6681bd0a3eccc3ec954a6186b1cc9fa9617051fa558791cc21444659f4529bcc3828ab25627aa5170f3038a86f3450a8d,
  0x1f45f4843782f52b2a63af724f1348632a517a8ea168981bc8b5ed8c7955a14484411ac35a157a44d0952c5442a2a12b45a166ecd0ba16d37a09258e90
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0xc91149c998e986a5286424c39592b1e482c85094649e4dc5450955b34790999fc14529434ac9e5e895aad033d8e890a7b374662e8d1052b91a3e88b52a15fed1,
  0x230922a50574757a7e99a7523a528d27d0a58c9a6850ab2d46a2ad35389fa42a361218c730ae669525a87116b112663a651022f4b5559327508b3a9524c9f48,
  0x17a3ea654b051520fa99528996196b211025556a445524454a2658669a34790ca3a8928e2cd2f60a3ea4414a7cd44d3939254ccd340e7e1e62f3d8e88125a8c9,
  0xcb44cbf4fa16cbb20a3dd055e8529f2cd2f65a2f4fa3ddfa3cc7c188f3170a55e9fb19489174ad273f488a9a38cb427eb52a4cb4116a9b9d42d5023a9864952d,
  0x2a50f4fd4289bd7d333dc5a927196571f41c1c9525e8d32126f1730c10d9a4851730c9e359eea54693d117371165494a295867cc148fa42379526183313c6152,
  0x2c654a2958e0b741464a53362e4147d1f234a950a8b0630ae7c8be811c56a549862f4359ee1fc474dd9a6919a17df261a054a2947b99a69186573a89baf4750d,
  0xd068124e1a50b4fd4a42b1c52ac23f4a5a499a8a88e986b521490a26a516acd4088563c5c829213e50319a3ea7e9dbdccf5a9fa47c7cd143de8b051ee8e8f79,
  0x3a5059a2d4cd9094582cac3358b46a249f8894ae924ac898ac4c1bc1f4954a48c645a89397c6f206bb219862bc49e56a940c5295f192d92b414334c395be452c,
  0x4844f3dd032
      ]) (by decide +kernel))
     )
     (br 92
      (br 53
       (chk 8 4 3 2 5 14 (p512 [
  0xa8bd345174554b194fc7c3dd168b8132f8a8a7f274f8ab2147e8a93293e5e8d12ad0af71152ac855e99b210ab9593e58517058f93f2ac730e69320a7ba2e268d,
  0xd31d23291a9490c2e2e13f999a2ab1f4448e641aa45e9a291a947fc5e5629437a8c37cec529462950590cacc62f468a56a9a16a5459611743e8689f57a52c8c8,
  0x792149b91c3e952429860a830634ac52c659e1ee57c2f7f4ddfe22c67a1727829673449bc8d052c655d7ccf37c4c68a6e4299a19667b445289e7e26a8aaf42a4,
  0x548ab2a64669cfc3caba3e90a6f08aa964e8ca0a9f2325489fc95153e89f2a4bd1759a1650a33c3c99e7fa86456432b32c24e9f33d964fcf7476572352851174,
  0x1233dc
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 17 (p512 [
  0x7cdd4b1f2869da562be1618ecb4ac58caf659072782863d8c939186523f150ca8aaa446a2a8ea945e8de7f8af41c64b1a7e4398f05458689cd6322e42a255713,
  0xc8c9232159a04a2eaa60a22d3e0d14ce9a42c1642cb4691d41c832f441a8c8ac8430e568596f22c9f659065864b05116415964760e32e572320a3f52332aac6,
  0x61a1632d652be5616d4327f0b4f8399967d45c1d1b050cb68a4220e5632c83ad82dd6e4623a82995560c2a30fa6688b485334960a27cba835e863344812ad0a3,
  0x1bc15f0b3e9025f13f2bd192d8d32be760fb2b67419c65162673f55616835e87bb3c9f2ce9fa8632c4fcfaa197c85994c30719e7ba0e8352857aa43ea2c9f1a2,
  0xc60d159e88bc5642cb0f78ec1c4ed96519072b9191746556a50cb238d1454839064991226a7c92c2cfa32d0a1969f28c83146652884fe4aa09f4659bcba34c81,
  0x628e468c9194862b071228892b2568b22a4fe3acb0bd4c6d30791b34889ee2bc8ac8cf7668cd83a3442ccd20cbe55a1445a1641a5641c8aa9b213de86476aa22,
  0x1f4ca8aa8c8591
       ]) (by decide +kernel))
      )
      (br 101
       (chk 9 4 2 2 5 18 (p512 [
  0x7a2e8a08684ad4fd5587d1fd8e4b4f71fcf92ad1722cc735844d16688b2b50a9578be3fb34334598f8b554aac2261eb3447d9a8d5a9132e8b533cfa8131ce273,
  0x5c1f5435fd5e41457b34418d196a32a515eb58fcac504d38ea2a7e953031054654a4488940d6a2247d8e91a2253d4647baae8bcac34c1c9090e655793b678cd3,
  0x2d1679f93e20c6f0fa9f968d145d56916685322c90a272d13f0552b1c21c5d5a8a57e837cb59a3f82d4ff1f33c4654b270c93ea6233469a3281579193dcd38fc,
  0xcb47ba271934e3a2a519224cd34cc97ed4c1ac46abd6a7e90a47c6b2bc8aa4e8e8a92465acd11a1a2a96690f0519a8538aac57c55cfcb793eafaaea3892c1e4f,
  0xa2e24e7bc7485a4241959958f945c14faa525a66992324cd54bf447d525291f28e22695dfdee3e4a58fa4f2d0fa6693d3365b2525b195a97b3351313e7ba4e90,
  0xe68a0a5da1222c9333cf9899f449e3a445f290a2e15e93cfc8f9131354922cd0fa11d68a272b22d17668ba0ba82a267d54961649228d0be2d8d10ea3cc151923,
  0x21c410c3389744767
       ]) (by decide +kernel))
       (chk 8 4 2 2 4 13 (p512 [
  0xa905474b6414730ce849ee5ba18a548d41464d72b226505236689f4fc8cd060b3b7f8839ee7316a52a049bb3d3f242999ee35a0e9b9071a5379dbfc7bc4d1683,
  0x9f639ad167d19e3f8e6a189b99e739d83193e81cdc3f83999a7d9b8cd63cacb6294cd41c2f9fccf10566b1cd613f3727e4999e33cfaa1cad0214a66c1d4317a5,
  0xbb0bd2d65613266c1432ad576194991ccc32a4b64ed4a5383828a7c9334c264a98294a668d38f89389bfc5299a5db1cd60e2828e6b52a421e3ea510503d137f8,
  0x89bf42eca308b90a4b0725a428e313668ff16a17e6e7fc1c9bc4e3a17b0748c1431d46618c73fd1f5d8931478b47c7fcec84a464dcff9d96c2d4997f98e16d02,
  0x559bc5d9571f19a5a8b5258cd1cd1647c16b1d7f98e44d02bb2fc1c698ff31d9a2f45ec4e12156b5439ac66855a1d2d
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 77
    (br 85
     (chk 8 6 4 3 6 16 (p512 [
  0xe0ce9e9965916a91b1465bde7e48d311025ec54b1a7e8de7c3799a0bd02f711b669ef210de428ce539ee878f8c52e47cd0519256f71f252a3217e3e7b96d1f03,
  0x9a418b9344d60cd1cae22e4d13599d27399052e52157cae3f1b08d628cd528b929c296f21fe7c944a5628c553caca798a89cfc1be665a86f53a7f1f5ebdc629e,
  0x4e14a46c145ac4c3063a96c85fe11a91ad4910de6b9052d4917f9cda20de7323caf17a68a4a8ee05f219c82854d4e4ca14ce772bc5e9a2468b5b88f95790f3f1,
  0x235724549fa56893060a5851f3fe260c28920a9991f2fae64241525314469dc62a05f2af12366a4220aaf44885528a511260abd531cd190ce5799b4911e98cae,
  0xd1609ad3120b7b25690a263e4774ac4e046b049182cad132fc7c4c4be919bc2360a9e898cacc513d7aff123
     ]) (by decide +kernel))
     (br 145
      (chk 9 4 2 2 5 19 (p512 [
  0x7cbd46947279a83d2f44dd3e3dca78f87bc7d0e8d818c10c144d4d8e8459ad7a4d52732c8da9e0a414adaf6320d72766d54939ee4255f430a78ea6a52cc642b9,
  0xf482a3a5e6367e86b3dd7a8d9f93f13e8ebdc44d05334af9f93d1ad3147c68a946697ac57ba34a6a8eaba6f199584395e8d13e53c1429a8d82ab2415ff3309ea,
  0xcde0a0ce519856ad113d35e6f039f91d20a66d3d313ddf216ad71aea70d7528d156d1a56d375ac746bcb49f99ecd90c6c5351d3a87722cc1428759289f4744fa,
  0x46a4e3b882a7e9e27d577f86bc75411ae9f3dd4e294f76293d4155f3dcff14f3367b890ff8296b1d2ab41688a757e0619c6b94ac50a56698a53c7113d938d767,
  0x4811e51332d5e234834ac8ea5646a9d46304424a2608c182a3a4cd0611b333dd4ebd32c6089994cc146975454a38ca942cb05475a20b23e993333dd4eb545bfc,
  0x5a26d132c9ba7c5e9a34f20a5a85b62bde7e35c8e98c5a89ed11214766a5298a18a53a34838293d14ea798a6bcd46bc856a9f20e772d2a7a7a7bcfe665343bb0,
  0x70a1c75415a99232482a26d1484d72792d0bb9ac9c3984b58a8d8f94ef71159aa933d09ba9d767bc853e34482992a724cee41460a9a52b149da9e5621290979b,
  0x23576d19f9551f42f47d82a6aa73f42ab146698a41a0a814fc9c3e63a669357e846cc606177053f5034f8cd345139fc7c24e0aaca424d4c52be8fc960633e7ed,
  0x14f22ca340c4cd3ea7b14459094090553b3c9a8eea799e176bd40c
      ]) (by decide +kernel))
      (br 144
       (chk 9 4 2 2 4 17 (p512 [
  0x291f33d72bd9a864906cf56c6ba4e5cc1c0e4c983ad4a68b55e8b596a964a3047f93356d3d495726baf43e97ab50bd4596a35cb9608832d48d4294d92a962b19,
  0xd5a32d0ff424a514ad1112aeb5d7a16a3ea34688a756cfabd1a2215395eae49c88b4697aa5127aa8852d4fa57d3b5ea7e0a1551960a8d1a25356d848d220cb55,
  0x5d5a866ad54a3248399f0514a67c749f9ee5d8b5a9be452a7d962244091a47c4f55c8d5dc1428992304bb295255e9f246ad54e4755d334a51820e260c153528a,
  0x95ca514a9f3e49f87352b459a12746eaa3eb44f90ee7c99e5551b4fa9c345768d8d1899f2b58e8bd2569da2c9aa8c8ec6d7337105212895e86127c47512cd0fb,
  0x898994d7648bd11aaea7e7d61446d275eb5c49c6bc6d7a2f51a1f4ff2354730e66a78293d2c27c96a4c465205091f298c6d4e2953f33da24c4d14fd46bd928a9,
  0x21f4d729c659ae55c5bb98af41bfc6b99635ccba29fe8f26666a0419a5ea24a5306aab9133ab8cd07e564e5ae3fcd7539731b12b2f4b9b0a37254fc149fab652,
  0x1aa7408cb33c8d34445a949395e5d99632cd77f88b51cf9a2a375f2fe9f8cb35ebe6f478cd234668591837146a2c4491f235065288937af442a4a42d1d45a057,
  0x3051aa523e57d4e6baf447d07afa2c47cd75e85ed551a3e8f752a0dfe18685c7c6891f9d986929739cb5c95a3e514bd46a9c8ebe63623a6691a8b2f51b1f22f5,
  0x7c9f437ae635a369ea2a46cff53af442d7a7cb342b9f2358f23fd1b2367fad54e65d7c93a869591f4ada216aaf3dd16474608894ca34
       ]) (by decide +kernel))
       (br 140
        (chk 9 3 2 2 4 14 (p512 [
  0x520aa5133a48c116a4935af48acd441d1546907039e8a52f47920a42a0e448853454a8d1fe5291e83ad48f8a2204d15291283a0c629fe23f4523d4a44cd5ee9f,
  0x6f71ee799a834bdc8b29a44e5a92c6c2fa3ea310b829273de26bd16a41abe47c0e56a511247e560a53995f2b9392b2ed278a8bb2bc688b95ec7d07999339a90,
  0x470310a858bd40e224f5132274940e3a44ca6d244f48f3790e8f947034686713d68a06a31e48e8a35ec4cf741868a3a854e60a414bd40c8aa0699cf5130cf45a,
  0x4cf9690792d4c5aa67359e841c6c2460a51a2662a2c629723fd079ed4c5da3e99a27352ca49e272b8aaf4a2a6a4196a112b54788f11ebd21cfd9e8baa6b734dd,
  0x9374ad35608a7524d74d512838b523a224c1468a75acac4ad9e83a2dee26a3ab3c5f1828391b54eaa3fccfa1a9c2459e83ae4c5898c12d4415ae3451f4926630,
  0xfd045947536569ac14939ff130c58296af73f51ac118d8d
        ]) (by decide +kernel))
        (br 129
         (chk 7 4 3 2 3 10 (p512 [
  0xe6b93e8aa0e4dc8aa4ecd3debe112d741ccb1a2f79f99f0f96894ea311668a1cf70f9688c28f8fd049ba361f22fcdd8a658c52f45aa1c98a4acd8f8449bebec9,
  0x8d88db5e7acd20e629f29ec944f64f352b24399b1f1e
         ]) (by decide +kernel))
         (br 79
          (chk 9 5 3 3 6 17 (p512 [
  0xa3148314514cb68f29dee18a96d14a51f31f35c6bc54628d12153935d8235e2a0e67fb454a1ae733fd4f0514e7f9ae3c882b5d828acf456d4529df260bde36b5,
  0xc25a8eb0507939763454b3725645ae64de3e18ac12963a3162a29506ff18a1a25117c795d9ae2675f45a3e0a4dd070f235cff289828b2bc539ae3457657c9e7,
  0x4a14a60a2c6087c94ad139c9c8f94ef71827fc5429541524f96894f1b4687f8928b14e7f8ea7341a1452a2a839ae1f2d11842fc9d1e0deafc9caf4cc1f64e57a,
  0x183353ca94409fe5c9331f4c22da4a42c66c7c99c1ca28a6f70c2ff1728d9577fc5516172cd3c860af48aae42f8c52e45f8aa0e4dc7160a34a539a0c1cc8135d,
  0x2539ae8923a2a98a53be45ca929f94e4af0f1546c6c444d74598247c1114c75398fa204409723fe2a8b1825dc6cf704a1fed8a92d1309cd1a1cc7c90265cad49,
  0x2889270d66b92b1ac772a9cca6a3a5749a6bbfd8224e551d4be2e51213d9a902b98a891344f9669e4455726b8c135d7a6288faed3908f9cda262cac579325ea9,
  0xb5822bc9b9fe5cb063a18a35b053f41c265831d858f71bc37833399fec13e49aa7e49df3378f8671fe5cabcf71ee5db051217d5b3041be569ad1428bfe2a8d1f,
  0x24e5d9cc4548929982b90bbad9ae8f1234515b95837a6f274
          ]) (by decide +kernel))
          (br 90
           (chk 8 4 2 2 4 14 (p512 [
  0x95156b90545582a2c7ca2bdc475a2ff4591f22c479417f91d4b64e1ff738f88f9bb46563446f17c2c638c55255e87caf65a54d1b1f23e7b91f41a6e37cad4f1b,
  0x5b5dcdc8ed05a2ff14168a2a6291f7c83b08f6b9828fa82d131449da2f9a98af11e35e6ea0b44c518af9125516e62230549492af66f1f9f93f54c6f14a60b442,
  0x5ecb41bc797c90539c9da2579270e6bd344c613782a5a8ac7c6bc1d1607a34561c396dee8f22618ca544cf795863234a59a9ae13d88a268d0bb22c3b1d133459,
  0x454749fb5c3192753be460882b051a3a927528d141df249d0717c3786f45c7e6e730
           ]) (by decide +kernel))
           (br 130
            (chk 9 3 2 2 5 20 (p512 [
  0x68faf9858a3222cd25666a92730b6c453d61d379991ba4a1408f9cd150ab0982f9468852e48da16bd3e46897a7f8f7458ee734182d334629967319a46a04f2a5,
  0x364091ef9468ff24c398cca323646d263ab34539ae33da2185f28d41a144788b19cc111ebd3347d7c8bb28c6523c45a5725534c18e810d249b8b6f9399273346,
  0x5f19e2f8b933c5f2d8e2315f3150af5ea25028d085c6cff5e8f249cf714e6bc1cafc54c10b92b9eea489ea6a733dd1b1769fa36958b945ccd82d115f4dce629e,
  0x5163f936086bc6d393dd0b679cc29982b917234582ff26e89ac2314d72e57b071827f9457c9731545829c259c8ca38af4f9092888c57c9a238944488913995e,
  0x13392b39a249aa565c93523cb9bc8994d6c69f8e3155e853d13689961de6e73035cac773983f3058a53c6c4c85f6287732a3df2304f94cc4e5824e4a73459f1b,
  0xd1fe5da373f18a3153328aff9391daecac39a36776089fb049faeccd4487d1c4d129c1ee88bfd1b68b0435e7e2e4a33fcbb939ee4ad2747cc199c1c578bb56cc,
  0x5e595fe1bce6bd236f9195223145195e2263a33c732bd1b85af462be5022449f95e112451548ebd11b7cb1516334ea1f29112267a0e56cd78d91d7faf4fa8315,
  0x7ca04a298262a2d221f2912caa09ae7c93f22cc19b8d74783d23d72bd449bc475f2969225c875122f9669e41dce67b8d10aa7faf54611b2be5631af51211f8d9,
  0xb1489859257caf44dc8f6b8a62f8668e83ebe47c9168da2a23cbe19582bd4c91114d25474d15c88d8aa1845745507a08cf1c4c18eaf46b99af9194750aa199a2,
  0x1828a9494ad121dc9b
            ]) (by decide +kernel))
            (chk 7 4 2 2 4 12 (p512 [
  0x2c7c224c58aa5a9ed248a91260cae36a71738db5c0eb1b49d151498da4e57a048da4e8567a0e4c52d45512cd11b4b4c52268924e899ae855e8854b51f4559af9,
  0x5f20e8d9fe852342662a41cff2fc4c939fa49ce611aa344dfe49c5122493a13370d689bfd021ac7fc4caca5a9
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 83
     (br 85
      (br 72
       (chk 6 3 1 1 4 11 0x4745111303164f911f11c8f1663a8aa0489b4423ad11e8bb050b24148768996415721fd328d14a85 (by decide +kernel))
       (chk 9 4 3 2 5 18 (p512 [
  0xc9434c61247dfa893983b9a2a507952a0a5a8ff2ca246297b4ad0352a3c41490a0a13d178da06d152a34be23a7ca945291734d034688d7eb447b8e22ca2d0e7f,
  0x8f8cc4c3491a4d48dc748d4f66e1febb3de5b2111258dee3dd278986b90c8c9385e8ba615fe3a49d4d2ed21469ef05528175a2408c2a51c48520a8f9ee08dfe2,
  0x3ca3d0e14ab510a5aa0481af4bb2790511e52a0611ed343ad4be8d1a21ac629757a4c48d9766b17a608bd96bdc179fe8d8ff3dcd149e5a5dc8b5546f2f48922e,
  0xe2ebb052a14ce5dc6c3491548e661e6367ba2dfe12c1ac5a259147122a9696b211eebb8f791c4c45b5c909a2454895c9af058f88b40cf704b45a4e8d9ee3bbfc,
  0x88b12b8d9ee7317b5d2267faee432d1ee528d14c8794792b40c7b97a3de271d8f87b8f28f4593d0d78ca46a5091a82f75ea068942bf45c86b1a5a65d8a52d423,
  0x4d2b8d8897bbfc4f1ee3de3e81a3d171d24e22ca6a94878e8d72968a7f9230b5296f695c9cff9e85f35c93c7c54c4f4ae362ee4ebd898a523e1a5023896abd7b,
  0x7a1c4b90e2bd9e85ec9d1795c545d843c24f739a250246c5ec9c44abe699bc10a409ce4eff0a52f52b829a633a271f3b84b10ef719c182a52e92b5e91f4c5764,
  0x62c54a0c169a5d11e30532448872d54a14a39926304f78984f3de424dd2182a241bdee5da3d7a07ab511e819325d97aa50f95a97a5297c0f4bb529f34d20a899,
  0x1f3274264af70bb40e6e8c871486465060a54d23505319288b1c48914b054862a4c5230bd3791f252825a94a506a71517aa0c167a112854d47ba6ac507921d12,
  0x8523c183279a8449767322e2b13172a09f24088952c145da0664d4da98892e4479ff3d8a81ad0a8f47e4a1aef98291517d03212826291948d419a8a5
       ]) (by decide +kernel))
      )
      (br 150
       (chk 9 5 3 3 5 19 (p512 [
  0xf55d60c756a10f372be8f27c20abd469452475523d6aff08d2d5fe61c7d7611a8b30c919068293747e367b9cc8caaa9888ecdd23838ff20e89ad5198faed4b21,
  0x15237ca9421cc35490911a4965648e76f758c5ed2b7f9ae9dccc8c8d782a4b1b5e8cf107304faa2bfc899ae919f2a9246839f29da275d424a199e919f2674e22,
  0x4de0a27e7abda48bb24e26eff23c5d4f97b052329197af79a86897a65bdc8accc8d91d2f5ee9e914465057ba2a99d343f4c393a67379592712b22c839b98f43c,
  0xd64152354d4189a13493e8a346d333dd233048ac24608ffbc88954c4c4cd1b48dfe5d513849ce5632cf746df2b529a8e91b11d7a474899eebd5a93d4e52723a,
  0xe46f723a3058aa2931494c5958919ee8d9a92b9ebf49aa0e41c609768a4d4a4a26a9a6a23546d705d235a2873de3a2245267a899cc8d23a8784889b3cc1224f7,
  0x7cac874d49a8ff47e36ab9ae414d793af5531311550d5524e20e369bb5ca48d2b6a56ff22b310c98ac257b3d0f954a0e494f941d7a5158a9885e9532b11a8b46,
  0x9e50ee22646baf4c5a4cde3a46c1a9264ca22a9a2c14414c147d8a918a99f4ff4ec466a668c6c22a609f64e7f905abcac91992ab8814c48d8d8ff51a2d7a0fa4,
  0x40af4a08fa33c4f9ae7c9f57a22cbb1e41fdfe6bc6c6ba3c3e4cf48cdc45a1c438ff488fac346933524a488d20d27959af1b2567c9
       ]) (by decide +kernel))
       (br 126
        (chk 7 3 1 1 4 13 (p512 [
  0xb14a5da468f9fc52a468b898912262245f33e369e994618cf22444c4d526897a815188b5bccf23c23d768dc4c45a8d0e4ad1b4c4515728490e9aa2461a95ee8d,
  0x2f45ea2451c5444b3c8188d88184881519ee735eb241467bc448ea0572d323645dee43a7a27e06a50b94599664852993174ac5f344cf358d108137a364789eb
        ]) (by decide +kernel))
        (br 82
         (chk 9 5 2 2 5 15 (p512 [
  0xa9e94c692351619577337f8215ef2b13e454c5469035e90323481a0b158ea2d72494afc9c5e9a2cf1493e60a0d260d9d174467b4f1051adfe3fa064fb5e3723,
  0x1b4f88381c662a8d13e4d57744c9ea3ab529e45a2e32a068d5d90626a68c9c4fc0c086bb93a07219da5611546c84bd2436f1a231506f709aa929f45d7641c9c2,
  0x8d91646e9220e8b14ccb20e561ef1f4666a9f23a22e6e8dbe49b9965d9068728a9aa76176471fe9d8de61a688310a8b0cabb8ec860a29a45a375f20c2ed27425,
  0xb2145c0c3596a62a2b1b23a8d8faf70bd27c2153e8b8d8d17b91c64d3395a4f1741c644448523c45a06658655d88b4ad357ba27198e91b117330bf2710635a14,
  0x9f4f28b8e87f9867cc6c2e8faf722a42a7d0705095d351d4f91d0fa8ea5665a7cbd378bd045af537218fa344ba89c742c8fa1f5769f5a890af48aa272b04acb,
  0x990f3d073484b93c9174d2e881196f91f227e9a7919630ccb35c7f4f97a6f3e8a6a447d23ebb32c7b8895dad45d8d65c9027917648a6e6897a3c994486be9b82,
  0x89195761772745ccf8d821a2d272ee671d0bd3467a7c8bb4f63b251127c8f94586f24e9
         ]) (by decide +kernel))
         (br 70
          (chk 9 3 2 2 5 17 (p512 [
  0x3da27c93f1b0ee8da6e438ff46d371a8a2bb489132e443a266bbe499972b2c1c43a46cf17241ccf7fa77211a634cbd48572ab9fe205762e4cf3fcd78dc551705,
  0x7f7fc84fa13cd14386b106258d6225ef2b24667a2b1b0d6790d16990720dee855c8b91064292b47da71b32c46d86699fc6190ebb3b83dd727f8e29ba263ccac3,
  0x8dc4e2a8b0d332e4e5194d33cbd8d883a2a4ad1b4dccaa9256c56192b0f71e49f95bfcf92569ba36224cf549947b97a549768f0bd339ae7c8a389976810a92f4,
  0x90c541f62648887218b923669a071d679632e4cf35ca217a4ec877ba2648c9f33cd390c760e424b924251c64c910e1c48748467bfcfab531457c815d8834acf9,
  0x67ca1d6a2147bb14679f243ad6361a28735da71d1fe2f92b5e8ff6288cbfcd707f9c4793ead4b99e87f3e4bb2a49399291cac5d9de26226a9438bd2e4551e4d3,
  0x989f221c3f9ef234c626518b2a5723226d72e57b351468398a7b91214681cac3eaec7ba265cb14cb918a332c2f923889f2678812e9f46890367a4
          ]) (by decide +kernel))
          (br 66
           (chk 8 4 2 2 4 15 (p512 [
  0xfa0ca3083225158da2c0e36d4f53728d7a2e891a2b211c4fa6bbfc8e87108b8da3cfa7fc4c22cfa9ea1d6b05071409164742ea0b1522447637236b87145612d3,
  0xfe839cd0214646e267baf62246d23455f21071c4658ea0429f378ebe50eb52a226e9f1c49311e7f8fa5c976361f4b951a66544398fe35c6d33172a32ecde1154,
  0x3b9b851974f77f9151fe9326e6f89827d1d9b9ccd71ee51bfe1228c849fe9327c679132514638c563617a8acf51d17c5ea3a91923475158489323a17d7b2333d,
  0x40d3346c609266b22a83a8c46e9e7fc4c454a260b14207
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 15 (p512 [
  0x7715408bb415534ddf31d06128ccb4081e205f27d023ca97cd3c40a263a2071d9ec6c2063a3e90348d9e3e49bc74738f81f26ecf47e36266919747d7fa2d0eb5,
  0xa31e517530498be47c1d1540c7444d3d3e8f220f751e63b41083a2b1d40a7c11639c1d158e992710a23dd133e8899ae3d23a2b9f50289848548ff2a635a2f071,
  0x2b9022670733cc12365194399c55161965711d19a05127d23a4f4f25491d4085717a40c85173ea4c1e64e1f45ecf483c7646609211e5272ee2a9f7f9211e4484,
  0x4fa46c8132e3a8924e8d8cb20693d1481c6ca0c5e2a8f2429da369e86b9193d60a7dae454a322c51a7b331332eca35e8459e4a32e8cf1118ea24a3409cc8397a,
  0x1ae87a5488ea6b8d4486931444914b2952609f62b1941af44ed237ba42236f94760a3031d9e8bb20ca324c8fa2e2a23681b3c7f23ab2a37150ca41ada2f490c1,
  0xd525629251f50309648518d7388ff44c541f50990947250d684cd46086b9828b19ca90d67f8d8b95185cdc4c13266633d070f933e5683e94fb050cf10745a04c,
  0x9f3ea64812450705206c914641449e76d72464c98a2260aff1760ff99cdd167ba3c9e88b45d237f9376ba4b1b19e8a92654cc5415fe0aa8daeca32468b89a044,
  0x7d4740ba7cc75325c87d23a3e667372e4de1f24f8
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 92
      (br 154
       (chk 8 3 2 1 5 13 (p512 [
  0x9e0a455fa8d4f88ea15151fa465551e63aab0ba5ec14344c114cd65c50e99a4e3f51581a354a305594149f28c82a9b7528222d1346a3b1508ac654646a158b23,
  0x4f5ec553f25693a7f331337fa4e9f9ec1434e3a152af4fc57cf51a256a348489aaa2a4d2ab15228d13a09258ec64485528d5e8bd2e240aa4ab8290504fcd68b4,
  0x99d049f26627e2a8922a999464853385a157a1fe8b27e52c9c8f8cf2964e272658aaa4458af938af27e8b8aa7c18b5d8a91544af461a6622d0321468cf12b49d,
  0x8aa4a4ccc69716794b2128c5367a4ad47155e915534c15d58a454c789c644f909466262ad4628c5182f89aac2dc662a10a8c91b1562d044cd4a2949111f49e2a,
  0x15b42c8d1828f909344c151c9c5e91e62c0c40881aa9174695e2aaa32342355257931226aa224cf9bc857ad3189baa8a2068d
       ]) (by decide +kernel))
       (br 144
        (chk 8 3 2 2 4 15 (p512 [
  0x39bc5f24ea1cdc8f5291d234bd19d8e91b331235e8a5468bd47a2e0a2121658ca0a855293798af64a102af28d31669051273fe3aa991b332471723266c962aab,
  0x5a3626668a3468a671d0cb99a2f155485560aa6c746bb35461a219684a151b1d1968bc554a3346090732e66334a568c153d0cb99a2f154fc8caa91a534be3449,
  0x40a942aac1ae965109029f828a913e529a49c88bb4d19a68bd42a062a8d18e2a59e0a344d65a227ca311baca0e4a46caf5c51d42c579168d22a839be66cd2564,
  0x698a91ae9d8a9295070b266a1a771d22a83a3ea30674745baca7e0a15d8c9a5591594fc153d35e69c766ebd08b26668883cccc30bad1a6a72a91b15493349ee2,
  0x8bac9020763a147592167d10e519171d23a164fa9f3787d1749f22d070509e9a64a4969ab88a320ea9116495338cc548a8cb1d
        ]) (by decide +kernel))
        (br 79
         (chk 8 5 3 3 6 16 (p512 [
  0x485eccebad122b2b0ff959ae2f4d74ae6f3f828bd0c52f912cd2948c88db469a9c93995c143452b27e95d760b3d196fd2563048db3479575054ae9abcc551b23,
  0xaf418c149c6c609ee8d87715f07296565e9cc41841cce0e2a52b1e54a8b24e45a9e8f86f20c5b1534d9fc551b0512b7ea2a316ea535ee2f67a32d3d4dc668cdb,
  0x5184341d1737091a29821ad1629cfcde23a9ca4b2b3fc88a4b33266bd095a059a5ec54c10ba0d4531545d85a6e184a91757a891a2a5418934ac8325632cdeaf0,
  0x2517b150ba62dd46097b3d0c12a54af71153c91f23d072729ed35ee8d11622cf744a2a2054a4cc8da4eaeb4483982116658ef5714d3d52cac22516bd18a41cc1,
  0x2f41754afd113
         ]) (by decide +kernel))
         (br 70
          (chk 9 5 2 2 6 15 (p512 [
  0x22568b232a9a691b49c40d0a22ca97ba271914f9fa12688f761657238e845c0d8a30293afe959cc889028ca142233f4ae9a8ca7246e8aa98289fc151740e2aa5,
  0x32af1052a63e6baac20ea921e7e95c4d162ac2acb7051ac55a0a0afa6a730595aa6a91570308f48d9b170cd8b9e45048ab197b1340c5447a7e81855c5cd65151,
  0xa3e8cccccf83aa4ab45c144ad17498a0b342167b09415561a7052f482ccc39941679127d30c91c5d52156848eecd1e60619e4fe8a8cc146b9062f6564acc191a,
  0x23ca0cfcd11cc93145939ee49d454e6562bd333de7f0710210986689454acbd4fe22534ba8923246d19a6a7295c8d524cd1b122c124e47ce689558d74647b891,
  0x6aa4298b23514225fa2f4fd579551faaf919a620489103092a48b55bdc304cf554857e8fd23b55316461177eb047ea2557131172448b97aab3290b3d10613d26,
  0xbd02ae3a9cbf
          ]) (by decide +kernel))
          (br 85
           (chk 9 3 2 2 5 20 (p512 [
  0xd28a2f4f7acad33f0d15298a3797b2b22b411830b9991b2564fd2b8ea948fa4e2154a8992899d9c91847c7d1b454f78e8bd346833f14a608aea0cac8fc2d1705,
  0x7aa54584459a3c98a47d045048bc8dae48d612263f3f22e2f4d34663f530cd4763f0311684c4c5ea468ccad031517a95923112a51d4cd0a52f63aa0c6da2294b,
  0x1d52c8c47c9323d0a48941669121134189814ceacd4648ea952b225135485497b331618f91f17818289d4852245e819552cd3168247e47111123fe4669c7428d,
  0xb44bd52922295026697c92848a56818e834a3a4487795868a44898fc948e94654d557a1458a0d67baf4c1428850fd44d3d5e98b651272267baa5039f925959a3,
  0xe3a444d160c64d30f744eaa1ae4a11f68a8d133f48eaf45e9fb3d22644d163c94719528f70ba3dd135e91328e6f1d21254bf50a890348ca85ba93d92d0416460,
  0xd134c50906951c944cd4689a1235e3628e4e3cc743463a7ecf4628d18eb049597a0f7a6a2cb1a3cd28595f1755554599a869bc7cff17743c9c819166895289a3,
  0x9fa8
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 14 (p512 [
  0xf8187929a43b2c819968b2270b8b91f5d4ff0c54769af71fa8ac4e5623c8b24e116479857f9588b9fc743463a3e88b9fc2c5490a22b1d9fa0c42902439e60aa5,
  0x2c0b705225a641a3c3493183a8cde10e3a86b070aa3a875959a28911e8a88f22d12679bd9a146bd7eaa499a4e21451a2644d4d7e851d362b535e91d2f4fd28d1,
  0x1f64a912c68598e61c8f14d7195c15a6af20e23d1f9283ea3c83a4c7ba568ca2e0a518c74ac35a8e2a27f07093838c64ad13054188cc547d45e2620a8322682a,
  0xb4c5ec163e4dd07414d326f2b22a3463b1f256829833f37c8c47502245135e8aea4417ebab89f43e87d4991ecd2161990b08a85b35265183e88a41a44debd828,
  0x85f25620e95a162a1f49198af5a64ac8b25618d0a4397c8fa0c22c835ec54c1829bc22f3741a0e2f4959af059f89585ec760a8ba0cd37f90345c1ac8acad7a8b,
  0xd8e8c19bc7c8a98aff0b24093f47c7ba131d2b68ca0e46657150d2495551950a48cc57ad30ba3a98a5e91923abd7f9158f97911685c7c8cc55a61f4f30520e8a,
  0x2f4770b
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 71
       (br 82
        (chk 9 5 3 3 5 19 (p512 [
  0xcdae84a270b0a96598a689172f4d73464e15262bde071d558f72428d9ee7f214418d28e8af62d966baa43dcaf8e9ae688f762c5c6298665a7c475ee90c0d1b19,
  0x5e629174859695921314cb84c9c27d7a1958a68c6c204a98e9173153e50c4fdf70ef7087909ee6289090ecb42e2e7ec0d0616362bdc6b997133443457b2111b4,
  0x20d0ad12722e85d418d742be4309ee9f82a346392220e8b31d274f9278e91d7ba1622e8b40c44c6f459970b059205169f10e49e0a899ef1d5a9173f482abc969,
  0x292d10e6459966b9bc834fc147b95e164812bd06618408b2d130e6e16acb31493b45090669fcb5689af37558731946f1dc7d236175ee29aab20cf73f92d46e22,
  0xe2658a5e9ae6884cb153d3dcd745aae3a49c8324e46d279bbe445906688df210d6c76191b315334ac264ee3a906af4fc559066b9fcc70d731506378d755a2e16,
  0x796aac5798e21432af53d1ee57cd556334cb514d135d164fc54922af345062bcf71bcc712b629ae68a0c679335151bafa6e344d74198a328d7378d730a2c548e,
  0xbcdc818693f91b22d039090e40d1b2268b21d8a4cd1b6b8c535c629ae8b1a27f15e62c6c315095e997130af3e5ae65cf446dae27ed7578ff212fa9092b7c98af,
  0xeef91f28ec84418b661a164fb5c7b90e9e88b20d0248512d107ba568b23a3eb468a299ae6f1523f9024fd0346c8eab228913214588b1169f2270b23646d171d6,
  0x22cf742c20d
        ]) (by decide +kernel))
        (br 85
         (chk 8 3 2 1 6 16 (p512 [
  0xdb34af21466b2d23150c502d7a658612ed17226bd44891988b5122bd0d332a04408b569a35f212224512d11a22bc9132df28aa04fe33448a3a24512d1316065f,
  0x14485ae8921c695485e8af6b90f271525ec7df235c3157a65953418b8878185aabc5121c6910e2d68d96c8357b5d02335170cda093f899217f91744e36d74588,
  0x2d24266a5a82b5c4696a2d58aaf8e88b2f445caccb35e2602787a668f22d99502b516a3ba3446a14a943842a0a6b99442af522f90de1fd3d484a24492114d194,
  0x2445ea8246a3ad79fa9b050f22059662840b155e112bd0cd31516656b8cb14945b5d0a24ed145ca78964316a0ef4162abc4155ed7468f71a3271173723e658d3,
  0xd104f6b995251a25791d34d356b8bd42d2d234659af1dadad45e9a2344ea92996fd1222f4d36ba142a50e4887635cee9591d
         ]) (by decide +kernel))
         (br 79
          (chk 8 4 2 1 5 18 (p512 [
  0x5234459fe69aa445a651214cff08969b5c6b8a29af513cb346b8a6c548c1449e0a6384f49dae49d8a22dee24282952d74486b4849ea42b52a446b2c48b162b19,
  0x2c9ea2cfa30c4ed0b93890bfcc399aecc70f92357663b14d70c33fe666ba2c45bde0e18b2732c3e89962986bb18ac71ae95c6c41ee25da7a29a2e2a1bc4584e8,
  0x2107d68933458e62ee432d504a2a82f72833d8385b484712f296b162ab532c4dc8d2e97a4290220539628c5619966b96d31462b0cd7938c332cd71866299663c,
  0x54912688693e5ee8aaf44dca0cb4aac7422e6ec5668bb1cc45b15
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 20 (p512 [
  0x7b074fc892d4af8587c9028a9e46b906bd2d4898ec14629a6fd4c8b5102afb346923a2d59a348b543b4435b5c22e689951afd22e325327faf46890e6ba155293,
  0x7a99214cd2a60a20e8334c8932c7eaa63291102103277c820d025ed05198b8cd42dae638658c57ca06b52f43f98ad70cad11ae3c90e5a95e3e4bd2bcb52b9131,
  0x19345fa4552733c22e32a7a5634d12ff3e48ab1c1c56a428890238d4cf83912ff29a2e90a8746932d182aa441d7a34cafb1c893e437a2a13cbb24e6bbe4c5455,
  0x597135a83e912ae95d1d41c8aa3a83a172127f130f992a6a89a2ac912144c1ad023790e0e1ad137ca0c7c88b42e0e8c89aa2b3344b4d7a1136bb3c873dc455af,
  0x2688cf41c8d344cb889457c841996812363acd192468f73363a33c90a6a44b5e5a20c65c5c8e997218abfc699122247d33c5d68a1c4fd16938470f7679126f3e,
  0x596af9043b1cff62c545ea263a35c628ed2b2561fc239f27917c9ed10f941c890d77ca0e44c74fe579dd1b0512532a2a02a652350626f1d1332d11253d072359,
  0xeb440e6d73fd7a3e4c53453d1a2bd24e49e5aa2a7a315f244b5caa2baf92ecc710b6b8d15d906bd3e86f1aebd2d4f71af210de5e9af85133a8a92959132bd7a6,
  0xea628c53e81ce42424c989af4c596921282a78812f45f0d3908d40d5a6899c60e0f4bd44ad47d3163ad704f314f71dd7a8d089b148d64bf41cc554953d3e4f75,
  0xcf45490cb467a2a408f734df31d08b3dd7a41d035a9f2c509a15e7312740d9eb524ed309a22caf1c643255e8
          ]) (by decide +kernel))
         )
        )
       )
       (br 85
        (br 68
         (chk 9 4 2 2 5 19 (p512 [
  0x98a93d0871d6269eb4447ece35c5ec7e27171a29922ef77e8ff2563bb2cd70ba5e96a3fd831d0cb20c31689ae7c976a51a2998287f3fd550715a9fa4cb5e128d,
  0x3e8b2a5fa23a7ea3e31e463de0aa53247bad596852227c88735c3995e81164a98e8690af89b5cf75e8730e6cb1134f439b2e222ec74bb528bd44ca52263bb2c9,
  0x8e97b0b52835cde38a16910a94ada2a532cba24b1d05d68a94eb0513f29a1224da27b88f9259693147d1791a12cb4dd4afd122829262f51d5a9334151b5289fa,
  0x18e6b5285d1acb52263c946a514a49a0413d7a52a3a8b6bc54264458ea7a116d70d11aa4a26a44a95e893b446ba7acb1965d84cb44cb2697b1d23e6b90ea684d,
  0x8a8d135297b1f68903344a9206968e64452d2651326a959635cd11a265cb432a654d2ec74294b2a197a14b1d2f63e29509959193dc2063a96952b5485972511f,
  0x554ca51a64242c84a4c916885aa1313153210d749d4a48b465a7baf4236a945926359352266b9f25ead427ea36ba26a510635a872b06b1e6422950e751162564,
  0xcb344f90734262642cb
         ]) (by decide +kernel))
         (br 65
          (chk 9 5 3 3 5 15 (p512 [
  0xe516cd6b91948c7c9251bcd19688ec9646cd658515f25eb340e2a966b2e2a09a48cd740b2cbd345fa226bd194c74282fa867f94a590a32be7e294f945b5e0a91,
  0xf499484c732c8caa62a1135eb166209965aa4c52f54a10c99886a54591b24c9927a51236399174c90e10c7f45a95a2ff0a50c26f3fc7fd0cb2294345463984d3,
  0xcd3e452c5da2344493e499053348e62485d4c9dc45c8ba8c7f688d1309641fc736694643c0c688af3b8af8ba06812fa342f51a4c85ea343fa4c8ba64be2266ba,
  0x32d4a850b5185f222d4a438670fd966b8751845ab2c8da4ec510908e8b62a8c65a1c8b90218596f70cb7c9826b84d52c155e2f440d165ec7d173dc57b2cfe294,
  0x833656a5578334f78fa94e64ac7cbdcc707284c6e261f27ea068ba95026891d42c5954a54c5452902f911b17505219bdae8b0f92a4de2f59a2f4cd35ccb8486f,
  0xa1acc5344e62bcea1f2c5165033ca944c55222aa91e4c52d55e062b356a672fa4c5a92332d0515268cb4348d13f9343150568974409aefd52881b16129905666,
  0x5f6b98ab51966898
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 17 (p512 [
  0xdd8b0946851b14cb182204bd2158a65bfc0e640a34bd6297d263fc3cb5c3f9238ba2a7ca0496a7a91996414d14b58a345fa414fd469dc829f22d502549c5326b,
  0x2c774dc398ee7547cd72150e20428cbe7f97a408a9a366b9fed11ef178987f65b14608811a4e63331b548c53c913314cb3f9233e4c532e2e7727e6b89197b131,
  0x689163e48b3463e9592b9ba5a14a669af5514a389828b82b142bd4a62b2c35da295c2435caf829fa99468733e4cd21c4694a34c7f7f8a537b2cc1429dc6b8863,
  0x6818e6cb44c84b44d74086519662884ea19ad132c2bd09928d1889fa810f962a267935e16a54391d2a4bd2aacd20aa511f529fc998938ea3fc163e46e2666bfc,
  0x38e85e9848cb5d6531cb2bfcd2d1528c52a52665845b5cff0ba6b9f296c14829053f52d3f9022aa89a422ec7499cb5a220aaf4247965a95320f945c516280be6,
  0x991f91a347951a36132f94597a3e4bd428399168d26502d74ac4096a2051a5490a438ff102c52148d4991521468cb522cb0734b48fa2e6ba8c5e9f3051054851,
  0x8d8e68d264c72f4499328109
          ]) (by decide +kernel))
         )
        )
        (br 155
         (br 79
          (chk 9 5 3 3 4 15 (p512 [
  0xf246236739394f48d5b9f8c13e546d711b2f95b2347f30cd77c982c50cd31502a541899a2cbb08b52a0495c6c2057651c7c5e8a3484ae22dfe19aa540b5d1305,
  0xb51bdae236d18f9f42d48b4b5a2378189f29f97e0e46e3e716288d266a1c2c5d9863c8bb15c813fd1b1f1f29592730cff8f8dec53b846e4e1cd7a54b34288bef,
  0x891dd4a13d5a9131b464294ba6692356cfa34d133b6bc8424d1a3785da16aac9d3f2f91624c85be48b1028da95ae2d46f102378cd46c1c4c93f4b48d2f92d464,
  0x2d4f248d9a3fc91d6c969fa46512474bd494609134f9189152c6c919a6448b291252dbe367fcedae45cee83cf43364a968174fab53363a4c8832d66a0e68347c,
  0xd29636d11fa89237191a27fa073b6ba0c49d1b419127e92745d1f35c7ca0e6bce4838d1315071d03ec1c7346cc547da26bcb4409112f4d19194b255ab3459e12,
  0x714b46b8d741e3a344d7969f45e96ad32241131d3f48ba6b196ba34468ff296323b87322e40a95a2448a50f
          ]) (by decide +kernel))
          (br 82
           (chk 8 3 2 2 5 13 (p512 [
  0x4e3a9aa327ea05ae24e8bc4d030a6b35354ad138ec8d8a3328b06a3026149e227d12b51a2499a368327e1dc6b35d1641be43ba563fd072108b3b9fe41aa60a8d,
  0xe8fccc35a16634cd7c9e58a314f94e4a90c599aae733fd07051110be3e53540cb56a3b83e9cc8999a91a7b110fa7f9748cd363a4748ec8c46489549a2ff16a4,
  0xc31169d96748636938892f47d409ff1d08366a270b6bad42f82270b3ba8c32a2cde0c342c568e932651468127232a4e8d902379f5ae5350b30c1ad4661c9c93a,
  0x8f99e68d9c9394f8dc4c5ea2e08f3b46da33d0d734c8422e0e8f8ff50c334ea3e47cc954344a2e3fd0a59418f944c418be7ccb4fa33c49d1732a0c8112196902,
  0x11d45c852a503133
           ]) (by decide +kernel))
           (chk 9 4 2 2 6 17 (p512 [
  0xe45c471163344746a247d4193f16aa317a919a6f90c93f8de831219a9332f519235271135ac6e3a6989fc4d2111d5aa9e2eaf4b1812cd96a2428d9e64bf5aea9,
  0x832b6629126baf4773ea360a2aa8f9a68d11b59c856897a2f4cf10a46a247d64b5c84b15fa9908d3f913678cf2aa63cfd1210a0e667c1c893fe0a4459a8d34ce,
  0x47452539c0be52d629f408da2c938eb5c7d5ea2499a7a8da5a20c2f9c57a1a2837c90b46c8317a49e0e7c982c50be60b5e3a116d72a88e976d14486ba8cbb0a2,
  0x4d19e92d89a431d4688d941ac8d73146b98a6f489febd18e1dcc55e8eaa2cb4418a4be421cff0729f2d1a2c1628bd3e48d921609f2836bc745d8d7419922f523,
  0xd3b22f1b25a4fc9fa0d6b131a644e764b5258dc857a565134b491a4a3e90796b258a23a65494a368868a12818a334468cf57a90cd42626b6b9f268a432d16a2d,
  0x76280ee367f33dae31467b5c3f9f43798a911ae314f98f8df1b4584658a912258e144309275eb3c5a93b22d9ed740862ced2b7fa0c448c14962e81899c5c96d6,
  0x362c6d163046291245aae22e3622502d140e76d712b6785eb348719e47aa8613f4f948c39c1c7ec5c958e6cf3e86f4ac328ae37cfc7f12244d7a9dc7c898931,
  0x2ba792716a64c1c93cac89c6c0ccdec79f889a35fe18d3f45c649de3ec50b54092306533d1a429f4890cf2256a48a06363f5331121dc5d133fc60823ad4fd449,
  0x3046096a414e6639f41cd1a4890a2368d23f0548d13132127e848af60a770d61dcbd45c378bf1331c1dd83
           ]) (by decide +kernel))
          )
         )
         (br 82
          (br 70
           (chk 9 3 2 2 5 16 (p512 [
  0x9161305a32107f96e222eaa4ca34435ccb1a8d12d622892665a8689ae8a934511648e8317654ac2329ae4b4d79c8a2b44a9889f43e9a23e5130b72b8db150305,
  0x6c20ed132d86122d131516770a26295e65a0c3085d65a7262854cae227d0a3084b3b622fa3711689f289398b0bfc5d2c22ec6c514cd7fa5a8dc4447c8344e36f,
  0x4fa2e8935dfe3dcd73446898b118dc6432c65a2cee4fd3928cc535cfa2c2211a31144846d1662996770d7444d12725d308b27d12365a2446cf76898a57a0c764,
  0xb449eb2e224488ecb4d72146bbf47bb15150819a3112163a35d2b7ea2a4e49cc4d8b454094d4b462a5a549a31d214b50f78ea426892762a0c4fa431522a7ba8c,
  0x50222dfecb26ad7099a2e3a14cadc848ec9d961fdae1fc4f8ee45b2e2a1ee418fa9f344776285b21c5e4ca1ad0243a0e37230d23dd21a68419a2699a88ea7645,
  0x1214cc449068116144
           ]) (by decide +kernel))
           (chk 9 5 3 3 4 15 (p512 [
  0xc8cb1f4bd549258a8bd244796289f48442e369ab5c5eb155e1273de4a3e9ff1d2a6bd07d7bb162e3dd1d2569e9ae51d343592b7b9465b20688a3a877ea050719,
  0xa8909a454c444f5138ea0ad113e68a26c508293e7bcad133458a2f50517ac5344cb1b13996a2a579464748b345ee1ccd145e4e4448727d8aff087689052f4d79,
  0xb0cb57fabd0705242938c76591d30cd73e8d746d1242d1d6293d3151d35cf213e61c6c3599e8a90e4fa044290e1648145b4490881379533fc8197b1b6ba46895,
  0x46bc2d1618e85b2d3e793e88b30cf73148a9521347d28d3e1a3457c91b28e16810ee688cba299e32c62b0dfe7318242c9f6b83508b1a9cd1126a90b5d1ba2862,
  0x31d11622d96858b6731a24f9fe6ba3a4961681087659864f8af3dcd12ed026b86728cd71fcca30c7c98ecb3988727d8a6f10b628cb1cc857c9126b8cb31462be,
  0x58be7303f4597639c6d124accb22c3a9ad8a31c9592b639027f86bbe4c33fd96771ae32df2890cb44a7cf23351d0cbaf9cc899af1b17a549a2ff5a8a927cd107,
  0xc8cd4d44cc764249c889f4669069ca4e44525a2a05a22be41a2ccb6b845af5491460aa662f8d744cfa41b46372d1076392740845b1ccf35d9624285a2cbb0876,
  0x8b182d135c839ae9f0ca578d151840a0d3f1b11144d167b87ba8a817
           ]) (by decide +kernel))
          )
          (br 79
           (chk 9 5 3 3 5 18 (p512 [
  0x6cbeff4193340c0ed06ff27e5d909335a2144c5a98837fa0449e0e6b93d46468a429e946372317a414791ace21ad5b908a34158b152368f91b3461690be4fab5,
  0x105192da1690b0468a325f6b8669052b3e63f1b22a1d4552f9f22125790cd711f4ae365f46868a0b070e65f1a2f92ea04628346673b4ad2783849ce63dc8d409,
  0x40e462f5131b46c648d9178aa4612366a0a81838469ee46e0b1d10546cb4e2484cd0e28b22e6b086d1182c527695a0e5f1a2f90f76686095f2745d8a2b222e73,
  0x1068382475182c6daebd1eec5428d723e8389596deec51a2fd1ee54d8a82a048f9964accb2f8939dd82345218391217693b162a6bbfc6285a8490320ac58a8a3,
  0xa8320e9599a1fc773e9ae07f6b92b7fb46368912368a2a62a561a2993345190b2c3e907454958fe6bc6d8a658ff225528146c144ec828fe549231b236d13157a,
  0x8a6b2f8d71dca2a366b9166b1f283a8b51022a2934a27d0d7609525799a314c347c1cda2d78d88390717daebd2a466a56c57f86b9ee8fc6c308e24c8be1abfcf,
  0x184ed16d709fb0515225216ba571b31da60be3bb44f21a6bb2467c88f1b11f8dbfc474e28f9ae24cee23ed13e435cae36c50ff11c2d15da21cdf235d2b42c4c9,
  0xf77e996d30531fd2b1ac712f60e35ccd8d88920e9135e8a0c317c7331e3a236d75ea6468aa44087f0ed7a892365e88e408f9549f40e6d70a7c6daeff31d7a854,
  0x4d4d72aa6890acd25a47dee4ad46c51ae628b651a422f67b1519a0b617b35471b13b24b1b6ba5647d467b8c108531c8168a8c
           ]) (by decide +kernel))
           (br 84
            (chk 9 4 3 2 5 15 (p512 [
  0x75feb52224450259d2b7f8a28ca969454b63711175a305468731150a116b52831348434c66dc44288bfc48d1a24e4222b1948e26815e86b8d74690e51c65fa89,
  0x78750fa66a041a8b2ff0597fa4c444a38e88e99a8b40b5c4168288b456a45441c6c21d39a09f24b62230c7d19a51b5d0220c5f5118aa5a8eb5e3633427b5cd14,
  0x454088b27f3b066aca5ec5676437f83fa2c918d840d9a54cf91bd0241dfeb53f41d499839f241d020ee69c1c637f98f0565882a3a93bfcc768a0c409a21a3453,
  0xd16325ae8131d1b7c9f47f8d10679ccfa2c9137f822e6693bfc90a5acf68a360a2368b5e88d19691a3266b3dfa7729e07e3fc1d6a7e83f0d4f922a0fd6a469fb,
  0x45a97a5160a8d4582d4d7345fe8d3f891833bab5c8ebdc4b5a265c4c1af1b32c8aa051afd2f446881a5a5b45b34458870ba8d215a30567857c5d0735c3350533,
  0x23a20a8eaa70733d1642ad46683fc9e6b518175ae68ad
            ]) (by decide +kernel))
            (br 72
             (chk 8 4 2 1 3 15 (p512 [
  0xdc5f35dfe35c5f8da3532344ff2562f4d18d9157fb143e6362f5fe8d23a42d7a609ae7cabc1bd1362a0e8f9ae314cf47cd739868b5d0235dfea341868a8d1305,
  0x3547191a25e9ae1ccff03285c4c62b5cfa29ec546cd31e4ee0ff3e9163790b22c279e58ec53e55e46c6b9fe7d2366b8ee1764730523639024587d3797ac50fa1,
  0x8a6baf462b346697b1b23e6b97a10248dfad15191257996d31133051541a0e3b91b6b9136588517a22688a3a69629ae40a0c62a3a8a97a38857a3f1b3fc8141a,
  0x811dca304f3dd
             ]) (by decide +kernel))
             (br 73
              (chk 7 3 2 1 3 13 (p512 [
  0x6d5e2fa472718f17898a315e51ad4c748e0ec51162bda62d9463141e4a364a3502d70834c88121441a644cad58a47441af5a2ff0ff3c99210644a04449cd6acb,
  0x102639f5230e663c1c5e9dc89a642359a5189910b4
              ]) (by decide +kernel))
              (chk 9 5 2 2 4 18 (p512 [
  0x86688bd6b868bfe271b8e85d8fed135c5e847689ae345131b0be7f8ee7ca7e8d913453ea360a23ed31452167a519020e646a2c81236bd64b5c51a2691b15fa99,
  0xd12041911bb2c8c63c547f90231e2a919448e893c4d1f8d902f9629f43fda230cd74588a46cb6acb454480490e7c9aed11a26ba2c1fda23451634506449aeff1,
  0x2f4f910ec7969542b6d135cd66596a1a241af51617a732be560bd4858244b5c62cae3620c3ba1cbd63c74205f26bd14658225238daf5ae43a1448dae20dfe638,
  0x66aff46d2d495a218ab523a1fc3fb44c53dc64a8d7a5a8d713420da28aaf516ff05a98abd484f9968d10b59eb5d138e8bd1de2b1b468505ae62af4314ff5e8c5,
  0xb92a2b3d0bd33d151965ea2483b156b1da0832ce232c5b21242899139d844ad5258daf515116519ee5ab165a3145a85ead63a34bfc698bd92a5a28d8b1b9185f,
  0xead5ae812b63c88ead525908a99fe7cc75968a91535d251f422cbd92a2b3d64832d071d08b42e428da4abd13544cc528d155e8cb9eb26aa24a6b9a68aaf446cc,
  0x19a648e360de91c4ccd22c69a4639a2421d0967a2e835a8fd22445a2e81a466988babc5733c679128d22eff418d140c44c755910e68a4644a0667c4493a43053,
  0x418ef2b2621e4fa3b88b35cd1418f937c4d0b1b31c5a9ae106b51dc82a463e439a356ad18d98e892266684ed0689ad6421fc2fa327d424308e63ea158a63bfc4,
  0x20c2fc8c82b3c33d3f415828aa2e8b29e35c62b4462af6e6345a71f0f92f460b445f41cac23e8b7c8830fa419c521688836bc4d1a34462883458fa3bb5c3e4d1,
  0x85067a0c6f46884ad50ad11dc0ba831acd120643a72688cd454c5329f51617c7f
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
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 79
   (br 75
    (br 140
     (br 136
      (chk 6 3 2 2 4 10 (p512 [
  0xe3f62e8722e879351a6a58ea5a45dfb3d15e49cfd34ca92bd4a83c147e8a53ca6a15b1d9e857c7d3741e0a8d172528b34f4af1fdfa2bcd114357c7d3741e0a95,
  0x14afd24e8395
      ]) (by decide +kernel))
      m0_sub_0
     )
     (br 135
      m0_sub_1
      m0_sub_2
     )
    )
    (br 63
     (br 70
      (chk 9 4 2 2 5 17 (p512 [
  0x7e4e12393a327dbfc9d83c848f9aaf9578c13440fafb3d6428095e6091681bfc17512d55683046d238ce2d9a6ff40caf558c52427cabc93a9c3c8ff44ab62287,
  0x83a2cfad50ff3baacf21bcab16131476a5911224c18790f24f0702e893ebfc1db5cd615c308616a8a5c9d077fabd2aad24e143013d4448dafb22c7fa3e11c5b4,
  0x2f35d05818fa1f5f22863390c8b1aa7d2e92aa71aa405fe405ea3d5561373d5072bbfc30b54ab909ae304449018a9ea8190730516ff16c8099e06b21404993ec,
  0x245a2ab0d7459124a4fa4c86f1f4baa919e609f2185356a8c124f2b3edfe24eff3e62211c7726411ccf97c9c6aa228ca5285c1e4235c671dd2740a54455223d5,
  0x94217483284cd6a86122d02f91014c853339054544cc04f51f60e274d5334669f4334ee334fb2f93907405432124e0d341484917a857922ff80890bfc912bdf6,
  0x8b3fc9d19afd4543ec9c2659a3c9163ec3ba028a99b2f939236b8c50a68913a832860b3518a60
      ]) (by decide +kernel))
      m0_sub_3
     )
     (br 69
      m0_sub_4
      m0_sub_5
     )
    )
   )
   (br 71
    (br 139
     (br 75
      m0_sub_6
      m0_sub_7
     )
     (br 135
      m0_sub_8
      m0_sub_9
     )
    )
    (br 63
     (br 75
      m0_sub_10
      m0_sub_11
     )
     (br 155
      m0_sub_12
      m0_sub_13
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_1 : ClosedState 218 (rootR_1, rootB_1) :=
  (br 78
   (br 75
    (br 71
     (chk 8 5 3 3 4 16 (p512 [
  0xd30e5a19a5e9d458d862d93b31d214ae3b05bf87524a3ac65fa24b5d484bd98acc45942232fd334b5658a0b24b5568ad2f5671712b42e0a214cd5694a5a942f9,
  0xfb1d23b217b8c70faad1eeb9899214fcc9828b932cf74da2c31d5a5a9fb0308b42a421bcaf22e0a14b7f3f47e9bc8ec963221612bd27e90986024758c87ba0b1,
  0x5d1a4a52629f8d6cb222ad06f3fcd61cc82a646b65aa49b0cb3259a1a4c342cb91971d909412
     ]) (by decide +kernel))
     (br 80
      (chk 6 3 2 1 4 11 (p512 [
  0xd6f0c79a9f226cc923aaf193099296aad1eec48c7648752144d8fab340bf495a168c952288c718665682b32e4fa0c3549024cd8f2b2df3f484af8e8c3475f305,
  0x45
      ]) (by decide +kernel))
      (chk 9 4 3 2 5 19 (p512 [
  0x1986414fd8cae42d5ee3cb2c5aa4a2f5052d6fe2f66264c84a1a56415352164e81be63e2622c9bd093e55e3341d4e25ca2c1e4eab356884a46bd414c32b5fe9b,
  0xbc57d053f4336de7ec756665c9c13d3d24a3acb5666596a64c1e7e30d030f730d27a08cd45a477f17a3e987311eefd0452991d4464681c94458818bc8e9666f9,
  0x45e7e1963ed058efd07bd1596af8e8b323ecb22ca0c747ea6a57c657232cab4fcb9196af3246384acab9398f7f59cb60b1313126281accc9939ee0532296a5f1,
  0x224cb4294a2cc3995a7f09956875204fa4b54b3f22e2fabc32cb38bc7dfa5a92d5e8a096a90a473f47c2152166acc2ff359f8997b96a8b8b545e42ad186a295a,
  0x77f2bcbf8c72895e7d5c93f30c92a7f212768ecb49389fa426f0a690ae64a3e4c73dd864c9411eec32e2b93edfd6622d93052225685051156967453a856d1555,
  0x50f75e9fb255c8fd1fa754d5861254d57ab91eec38cacc1ad3e55457a7ce24598e604a524ca922c25c8483b1cfa24b1f13e5e8d65f1258fa242584d358a627d9,
  0x9a7d2248719a9f2ac631452ad9a5c86b7fa2c22d0364c863e19a6b7cab448e3a21484ab49ca2e84cdca0a1206b1192cb449475b18b61ba7693c8d9a12b9fa3e8,
  0x56d0740e3f2591ae48496a19a45246752d499889922128bb34104be8706e34c84f78e93b27d1633466b1c6590ea2aa42a592214b58ec843e8d32d51935a2e0e1,
  0x45c8fa2d6a4b59a7d28a91890a2f1d5a9c4494d62987b8ba46b2dfa41c3f59628b1f95bdc83c863227afd27f1d14b070699adee66a6b1f14a8e9410f29f838d6,
  0x11725ab53344388b5aa5a9099a31e471d10222d6a4299b09242918870ea52a04a97e91d
      ]) (by decide +kernel))
     )
    )
    (br 90
     (chk 9 4 2 2 4 15 (p512 [
  0x9205033dc398c134d4e479642c9ee0d6735391e71cc8713dc909ee69a9c9a98a8f1038394a53a47258b907578814dc7529c5390562c8c40a9453be4fa34d5a9f,
  0x87146731be4a890a36b996712225295f8e9f4225238ea84c58185f20e959ac35a26829f446d0e52a9df2811ae3988f94d074ace20b3213dcd3538a54783991e9,
  0x3991646a6d7a1e489a9c89ab542f920e48ce69c93d21645a73354740cce652a0ea75e88d29d0b20eaea4e52c7483b1429e369faba7b8a593c962e47c265118e8,
  0x932878188748462b0cff44d3d9ca2c24c874d9173588e90e9b29451c4d4e24289a6d5a06562944491648929d1e1f4992249c8e713294474ca3eb0d162268ea24,
  0xfa26d178398221cc335c56bfc6f23e4207e37b0490a2f23243070ff1bc8f20f8190b4c8ba4652c6ce64855f1466b94b3f186c48bd88a83070a34853639c8c60,
  0x13c731fc968890e29b2ae7f05041448a51d53655c8437c4c8da067b8ce389038e91746d033dd5623aa0aac713f88e8712260e9b4691ea7
     ]) (by decide +kernel))
     (br 80
      (chk 8 4 2 2 4 16 (p512 [
  0x3828751415c90e47caf6199305548cb194d71aea72e643250ff2ad8e5487b95e314c92be4f2518e27b2591a5b1d18e7d7c8873f4207352158e5489b59c74eaad,
  0xdd0204264cd4449664d67a4d5ee817e8cb14e6bbe4244feb30fe8c9672b224a8cfc3dcaf325f2448f7598645c992574fa32d4e850d77cce43245918e4e8e9867,
  0x7cce4409cc32d8e54a14fb0513510a89946818e8710ba2b1ee3faa453a153f1522e8c49ef41428429f67f9982acc41c6488a77186439364298df231c5063a2ab,
  0x638c76491a45c7d23503144894088154bf46190730d3f48e4e428638c661b043254e61864959361bd022c8ee731873914e857c94129d3f14e893e552112a9152,
  0x4ccc316be4c724681256228a79191a10af744d031d4b4
      ]) (by decide +kernel))
      m1_sub_0
     )
    )
   )
   (br 86
    (br 150
     (br 144
      (chk 8 5 3 2 5 15 (p512 [
  0x72bc98a7765649091a4638eabd12e50a969a1769b295f3252de25cbb9f86f4fc8f25665a26a51669b7b89aa477914aa2cc4a17f8a54c5252d4349f238b363eab,
  0x52a65a2972ce8b1d0a554ccf8e9f251592cd0ff47d2e3fe4650e0e1f48eb345d99a64a1c1551d4c992b2c4d523353e68846d9e83c75f2b51312bd2e69885c248,
  0x2ea50ea34caa0ab4384885a5d4a59cd434d325985d66268a12a1a5d4a2269b9fe44d1e9726ea1b4cb39a8bb26a83d74a189f3e54b3314b09508ff42446913226,
  0x4256d595
      ]) (by decide +kernel))
      m1_sub_1
     )
     (br 144
      m1_sub_2
      m1_sub_3
     )
    )
    (br 89
     (br 71
      (chk 9 4 2 2 5 17 (p512 [
  0x3ccd849d4b0af69d8895051d8fa2e41541425194b64e81c557a19b631e5491ee668f31d19a4d92281cdc1ee85c85135ec649092210c8b5ea17050fa44b250a97,
  0xb1d0837ba7d0b190f9828d23dd924748e87d1be4a619170520a474f948c54ba4451d3a8f71a25f4841fcc64752d1123ec9c8b37c14858fa2b87d48903449131,
  0xa53f98e30d0513d1331c4dbdd1642c899ef1d5483aa4481174f21f44d956bd18a22627aac835e8a517a831e4c92e9a463a070b2befd045c7d569eabe8992731e,
  0x94a7f083638fe64aa45147f14cc7668831bd522649e7ba2e0a12252c9c8f8b61264e438914da26f717126ccd21e3e1fe4f1b55cb447c2da0dee122bd0c21a506,
  0xd0b44c3ec5c47d36539524c98b1b31c3ebdd922652542d3b28267a3f15132c70a92950b29e8a29ca93f9571b3de0a8b1155e99a638fe1f55231c6698e449e48d,
  0xd17a489528505ec9c9e75a0c0c5e8d12159a6292705d6698a6122648a9e6e152cd30d921f4a50a593aacc3106558f27ba9e0a7f28246c4fd1b6698b4189866c7,
  0x236cd0435498a4c8a94199249cf3051924244889e2149a9f22cc94f219a91214eb410ea295323894f05558a92361f4b7052ad06f71f24d49e858b
      ]) (by decide +kernel))
      m1_sub_4
     )
     (br 80
      m1_sub_5
      m1_sub_6
     )
    )
   )
  )

private theorem solve_leaf : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H2 := by
  intro c hc108 hc121 hc217 hgap hdisj
  by_contra hno
  rcases hdisj with ⟨hm0_b91, hm0_b93, hm0_b97, hm0_b99, hm0_r101⟩ | ⟨hm1_r91, hm1_b122, hm1_r128⟩
  · apply main_closed_0 c hno
    · intro x hx hbx
      rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr101
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr101; subst xr101; exact hm0_r101
    · intro x hx hbx
      rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb99
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm0_b91
      · dsimp only at xb93; subst xb93; exact hm0_b93
      · dsimp only at xb97; subst xb97; exact hm0_b97
      · dsimp only at xb99; subst xb99; exact hm0_b99
  · apply main_closed_1 c hno
    · intro x hx hbx
      rcases init_r_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr91 | xr128
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr91; subst xr91; exact hm1_r91
      · dsimp only at xr128; subst xr128; exact hm1_r128
    · intro x hx hbx
      rcases init_b_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb122
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb122; subst xb122; exact hm1_b122

end OMA.W315_121_R2_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H2 := OMA.W315_121_R2_H4_R1_H2.solve_leaf
