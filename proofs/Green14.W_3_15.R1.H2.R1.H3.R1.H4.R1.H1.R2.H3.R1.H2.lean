import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H3.R1.H2`

Credit: @Goodideax. Builds on reduction `R2` by @Egor-971 (@Genbox, @minimumnz)
and the 512-bit-lane SIMD `reject3` propagation framework from
`proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_R2_H3_R1_H2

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

private def rootR_0 : Nat := 0x2001000200000000000000000000000
private def rootB_0 : Nat := 0x2000000000000000000000005ffe000080000000000000000000000
private def rootR_1 : Nat := 0x102001002000000000000000000000000
private def rootB_1 : Nat := 0x2000000000000000000000005ffe000280000000000000000000000
private def rootR_2 : Nat := 0x12001800000000000000000000000000
private def rootB_2 : Nat := 0x2000000000000000000000005ffe02a280000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 93 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_1 : ∀ x : Fin 218, Bit rootR_1 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 97 ∨ x.val = 128 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_1 : ∀ x : Fin 218, Bit rootB_1 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_2 : ∀ x : Fin 218, Bit rootR_2 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 107 ∨ x.val = 124 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_2 : ∀ x : Fin 218, Bit rootB_2 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 99 ∨ x.val = 101 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem m0_sub_0 : ClosedState 218 (0x4000002001000200880000000000000000000, 0x2000000000000000001000005ffe000080000000000000000000000) :=
  (br 131
   (chk 7 3 2 2 4 12 (p512 [
  0x921f031f2a51034993ad44058a4f43547e9a48cb57c88acbcf92133d9492d4c87ca2f2f2127ca9440517409f2b58e84b54a5ca733b43d1d102529a27cc9e0aa1,
  0x81a2e2e63a31d193e52782a943891ebd08b438f240d7d444f98483e973195289ec24b94d92d8294b40d0f444a4cf5058e91120af
   ]) (by decide +kernel))
   (chk 9 5 3 3 6 17 (p512 [
  0x68fab9137529f31d5a893acd4d48c34d4a37a46fd29ea28c32f67b118c86abe5154447caa288a947e8d540a226289c9027ca22fb528898cb0c246227ccc65b17,
  0xf665da47a236f912a8aa05352e4911f248972fd5087f3c834c552f5f67908db4d4b8a9fa5c8fd9ba3a34e4ea12365cc8c93888d65277dc3d4a3ec8094a24e413,
  0x40606a4a2a1257a4152d7ca964e2f5054f45dc795e9f211ca9aea6b331f2c3c54a9935344d3829f32788c7c30d1d1bda65c86f34c559029ab0cb94745e8912e5,
  0x15134d0382cf63a404fd08ec0e028acbc8acf461a3a7da0305202d15c8b53f49aa9a59a553d293150fb2d52a9e8d14f65af914110ef9a68b947567052028ea7a,
  0x53fa1f376187325ad5214828a134d8a3e55380cec7e937399aa3565e43cc54a1e481d4c99869c0ed2a9cbcca9013451226e73355370518a808de699052ad4277,
  0xe62a88a0a032a611d88a63433566a49d198185d5ecdc949f66a97262acc8896662a1d4b0f0d5698f2282828f250d6462a82509f6810fb8d9128790f98d9c2f50,
  0xf29b1029a93541542889a3274a9052ac2ecd5aa2124dc8d1515b68a467dacc8a8919371d49da27ddcd035a811becd1112628065986f3bc2482a6d7a2e469c442,
  0xf20d73d1e5f60e6951e4915586f5dc629a248aae5e0e6851ecf982c9c54942344458ba43c5443937234145cacd8a0e63c97c6d224889f62247b3ba3265c24398,
  0x4a8f3032067dc142cf094c52a4253b82c8c658a11e5059b93d969053463a1872d8a8371ccd1122ab416462027ea94a68f7050e648aac4aa0b238ccbc4b5194a8,
  0x574cb26a9dc6c404cb
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_1 : ClosedState 218 (0x4000002001000208800000000000000000000, 0x2000000000000000000000005ffe000080080000000000000000000) :=
  (br 144
   (chk 8 3 2 2 4 18 (p512 [
  0x76a84b8cabd34c5291e4bab48cb568b071435658d574a9b2e76a38a6b54a507d3e5ab013ee4e3561e266d530e0f050368ba814b9a6b90fb46c40a36952e60aa1,
  0x5b11a28a91018aaf4a3ab4849f6a58cc9c93a8a294bd324d54b6024062a57612404fb45e332f117a9a360ba4a92ed565c3c7d92e404a90b34c952c911659a2e9,
  0xa7672234717a378a53f9521f67f2a5921f2d5152ad698a2ab46ab2e8215afb3265a3e48f204634ba331733a4a8c9294ad65a82899f6294a91ab0108f5ea02f91,
  0xca43986fb4b4329011f4a564a82405
   ]) (by decide +kernel))
   (chk 9 3 2 2 5 19 (p512 [
  0x9bec69bf51d8794120e69d2c95073648f269cb498c3c389a69716f64a1e69c9e2215a62e2507141475fa8887b96d145698a25d1f53145475fb293563225d7317,
  0x157d9a7411a7511a7319691b34c282fb1bcd332e8afd404649a715918811aad31c43c9a7011aa6322b074b98912d62a3c7ea3b2922a7c89cc052b1b5098924e6,
  0x4a912872368aa3a7c8f97ea647c8c2489faa5698d30f96488152a448da2a8088152d4a698bd56a24528ad7c9278a869a1e0265a64de3ec649a6fd29656cf91e5,
  0xd113556680a947d9f2ad0fb47509b4a9a88a26808fb1e662bd9ac9cb7a0eaf9815451315b2722a8da269380c97a363c8afc6d4593dbca5c1df6254f92247c8c5,
  0xe7d92eb32b42e9012560a969a6d51a67db3a47cfb44d671b20250531314a57d87dace5a69d1489d4df2111b4a623569a6d0c5599aa80cf42cdab1d236fd1f646,
  0x2a0e4cc7450d4a4acd5666a837a04a0a22fb1925994954df71b355075ec3c64a1e379363251d2644c94aa9c54d51aa4cc24878954652f515f63551583af6922b,
  0xce3b050c92858a514a926cc97d92e4cd314042949997a46636988a993192a50507150632bd1f6f9a4c1c56a0a628a52549914a506cefd1fa6292b0511b52c246,
  0x6c649f63e62a968b33e6de3ed478dc4c479020f31544ca09f26f7d8fb80af432547a9a6b112ce3f51b51e2669972404b91bcd39d89ea02445534dcecb99985ec,
  0x2a6619f6f934c3ecc999a5a2e4619aa5ccce6b01292284b34aa7a9ac
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_2 : ClosedState 218 (0x4000002001000200800000000000000000000, 0x2000000000000000000000005ffe000088080000000000000000000) :=
  (br 142
   (chk 9 3 2 2 6 18 (p512 [
  0xec045297313212d15587ca0ec5105808d341537202b38f8b3878f98b82a8cec74a60ea50d17e9f28dc4c4dd8e3e60e59c253240c89a7b1f1f281c1c7cc5d6aa1,
  0x7b2f20a7ca326598b270c74a5970f2e62ccf982a7b1f20a9ca1e62909939055ca529bc1c68537809f317123232b37ea37135288122ea7c7c2e8c5465051754a7,
  0x56378c534cb58da4e49c93a3283ad537528a1c9c4b4b88098aa50ba5062651a5c52b4c5eacdfa4f5697cc5c41cf9414916291b26e4254b21282cce322cb33546,
  0xa2665b1c9190181c7c62a927ca3f070996b60ab34890720e5a9073ccf48fa1e40cf99ea968744e2209acde02ab34d0f12ecb0ca7ca23131a687c1e62a50d3465,
  0x487ae626ab252628c78485caac977e90931c9740e0e204bd3e50520a59c9c53e4f3709781c1ca994d3e55191a6f1f25e938a8cbd378fcd60208ca4743414c580,
  0x262826ead488e67f316021cc8753c8898a5ecc523878889fad10d381cbd3d16a62be47c9a22248b2e56b050f2bd8f8c50d662922c78c8912f4b521e5e9f263b1,
  0xd26e979a22ccf91e468a5e3e61e0e0d124566b5a0f051966895a7ea5d314461e47c4a607071a2973e5a644489936236c53cc146aa06d30d148a2687a5e469921,
  0x1092133512ec718ea90812458a6a87cb4cfd35552c30d1919f259884a053704144b0c405363f9f52e3450711187a0ac3237133c9071f268a6c68c4d6ab
   ]) (by decide +kernel))
   (br 139
    (chk 9 5 3 3 5 19 (p512 [
  0x7a5ef90b5466be64adf112eeb4d464e15623324bd102316a250a9415663919ba9474b1863f3f852ad447aae9e12e99244ab10255a96be57d895be4f113565b13,
  0x14c7649514bd1f5bc674b83f91e97b1cb9508c9294505022958f5112f528a5b799c5ca968b5595f5bca09921f6211c4a93256a0fe8b2a55b11466425bca52beb,
  0x48557115c88122ad511e99658f93f4d50ef0f12e7f1f32f2be9796f5451b6487d2f56b010d587b2c88888d7d49b4a9b1952c9c6197a52a5e2f4a5378a094a5ed,
  0x3e5a28c843a3d0f1fdf6404bed8cd3a18d14b5010ab3e52f405f6a7b547d9a2c510e97951a1ddc808fb345032655a7ea5c479924aacc64c65224042ce0287b54,
  0x34bc550f6a87353cfd0b53ee0234e2b2f1fa8a9159e96f438d34de431f2630f1fa87a5f19528689a662903454c35167a2b45da5a42ab22a81a42a588ae4649a6,
  0x858a8cc1d4a25454af52f354908ba9a8ab25d7a0d67f52c048d91ba09079ba5a87b1462b444552daca1f1198b0c4551b6296a18ac39a88146c45a3623c89338d,
  0xfb1f18a7e8c934e2b2fa2842a452116f48a43454457f26a484977d8d5484bd9bc041f67f8089f2f069d14fe4b4d362a0607f6340e031f43c44501a7a1f190792,
  0x225929b8f9225a70143c9688969abf1f113190d569a6f07a79014643db144b9f2fd12ebd09768a0252e868da0e344c51f8ab818bd7da3c8aa06889155e8971ed,
  0x92efd2a446cca3e5154de5a3c9a4809f57a50cfb203154bc5088ebdd358a2152950d010fdb79414dda280af48a9f281b163e2529bb160e15650be496c448da06,
  0x83b14d34b41a4d56992d43d8b1520632523a89072858a3566b0125b111522a50a80855
    ]) (by decide +kernel))
    (br 135
     (chk 9 4 2 2 5 18 (p512 [
  0x92321fc71459531314769aea3ccc4c0c9e2a1cd35294c354c68c6c811a30545456ae5362547daac990f6bd1a282b0c426ca7daa661a9456e6e9b14a61ae62321,
  0x425c8a9a8727a68b5b69f4afa6aa3aa6529573d2863558689cb4564ba3783cd64692b2349854aad13156cc64c5a249cc383af4415967d95951d3556a66123ec7,
  0x222f2c3504899a2344791f50a53d4983c24648e26ac5452d8711988fb25cd12a6b39072ba5e41e0b3729a988c5ada471b4daf4838c320ed3938b541c51d4a429,
  0x58a82b0d323153110e38b0c83a4e98a647eae53624ecb4650725e8752c0c628c238a323f4d11c5860e6d11f4618494a5543cd3c344f631d87092a241e1252c9e,
  0x47ea2507226254d547b5a88c241972f51d8ea9884cf4fd9ac9c5952fa4a6a5253584a23314c843c4d1168acc628fd22ac525f07619234c4b7b1556414fd11544,
  0x51872f9b9153f592a5192295aa294b93d893a26a5326a62d4fd2be32d13a1a94d59a8fd22a62a327ec4d3111341cf62bec9c4e5e4be6251cfd93a96921f67e99,
  0x9226549275ecc7505a231d8a49c61a4e8718a3e99661b1c63a46a982927186c7888568fb1330e2a1f68399261a6f7332e129915a22e2a1e52d8892730e0a30cd,
  0xfd4a489a4e47a6f05123a7a4f114c48292e7ea62c310535586122d5414c55591330c81948952acd53d89130e224549564b1c254b9619924c4d53266a415a2a
     ]) (by decide +kernel))
     (br 143
      (br 150
       (chk 7 5 3 3 4 12 (p512 [
  0xd5e9053e566a50a4c54fdaccc43456146c64a7a8da4ea1d44a4d060a5062b1309b80a272113780a0a18a5ec164e3e4bd549053e642564c534d6f515f641626c3,
  0x2aca9be43258ab328a12f05a9a6c8093
       ]) (by decide +kernel))
       (br 144
        (chk 7 4 2 1 5 14 (p512 [
  0xcc154a296222945493149c6ac04da68d753d4cb4c22d3649d4a22a88c4d274c90149c88a95a63e56aad07f5ea2a6a8973ecd352901414713ed721fcd12e626ab,
  0x153658d378089bd4c9abed0341d862033741c88d44fb93a944051520247b257a535ab3115346df2888a53559668c4c49c9b52901415aab911b3552a5a89540c5,
  0x1e483d4440507105b3bed7a8a9516ab0c4
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 16 (p512 [
  0x88bd29480a2a8190ec5346ce95062a96067c9f668cbe6220282ad43f66aa0a52829a256c0d7211556a7ac524682b4422d927d91b619a2bd186a994a5cc9e26ab,
  0x3811a5d6f20aa0ddca2cde0621ca6c142f60262c0c46df23169b673ec81895689f69118a8083f98a775e8c54f50581a964e3f5033447e8851ad7a10f01818916,
  0x4aa5efb32480a0e39a94c3988a9c6cfd1fb350c95bc9e47aa44091e3791b3cb1438986d12f6688a55998b2789af45363699915a3a6e0a52792f012367e9a705b,
  0x9a3278989b2942271b7cbec3f50325e6289c8d5a9914635a0a0fe364548d9fb6726f0540d862048da6f0141c8da0ac307ea56023c901a8a2327528d507e94665,
  0xf03618fd1f445511ae8b33edfaa526e389f664a6e624f47cb54819033fb0c1b67a3ea6c414f99e8fa31606a509b9f7674f5058dbf64e324a9c54599f268c6c44,
  0x1cdcb54160646ccb41d056988dd9d532d48dc149aa92b3193032027ea233734e4ea526a4f4fd7c93d09f33515150c53ee0a3e6036710534eba3167a34e8a34e9,
  0x16cec316a629517e8fa3e45a8fa9ec6daa3f48dbe58668c4c7d93d6aa527ea36262fb5685cc4d053e4a99f26aa871520a809fa7ca6f1b59825d7323080cbe626,
  0x6ad52025347d24f114558a5d5514dc2e69a3ec9e0a08162b2447b4e44c1462cde06324fb10140d417c8f6c53544dd3d8daba7e8d13166634d1b9d94d34d5193c,
  0x1f60a8a9fa1f4fd4dc9c1f6ad4164e33907415662ce
        ]) (by decide +kernel))
       )
      )
      (br 131
       (chk 9 5 3 3 5 16 (p512 [
  0xba1e062033725cad3ec988f94164e1aab389d7c325192ccb51aad33ee1242431b549b3ecd3938d326d7245469b24fb98861cb54b49c7cb4cfba290550cbe42a5,
  0x4c3edaa2b4c9414fb6389dd7c8759c9df257d2f2132754498aba9ea4e56be422b273f89ea8acc99c1498af6920fc426ba34d5a48d7a5aa2b2f2461fcf45c9029,
  0x7d9a6ad90863af4d32b456a5c56a3ca181a6488a1225aa14ccfb4558a4254544cc38c95f23279343099389ea850532499931319094a5394cd169b25e2790945b,
  0x344971f65092e5f0bd849fcc60fe479872722a18b05456ba7cc4cae8c928e4e526a309638a90a9a49a27c9228f599270f289a123f936bd10593a7a9692e69b54,
  0xf45ad45ca5daa23d867b18a3d8c931863a48810ff2131e261c47da0b2f53d8612e5ab54485f681992810ad4b98d36bd1521a77941496a1c977c88744da2414d3,
  0xba6e42414968fb318b5458ee59be44ce5e47854b24b534a0b2143b5453df22129692231be52f2a5aa828fb63897b4ca181b0c2ce526392144ca92243f85d17c7,
  0xc3c9c81b14b50e7092f640c8f3e49b44c81ca56a8a98a8717240484a02c72cd92455093e56a244b50bab94b83f91e4bc242a56a82ae44
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 16 (p512 [
  0xd0c4d3cde4b919a1b265e4149b9f72128f130f29092a465093f5119bd7c1226b9e89129aa0a235f51d2a346274f2063f83c98a688fe8629498b449789cbd5727,
  0x7efb166a6a43191118c8fb3fd7ca6a6a7cd3c1f6599fd2a3ca26c90f91ecff05528bd294a10d1b3a26a39355a489a96a3051f26a913829055e8f9196974154b2,
  0xaa50c464defb1218ca030944d7a28d13113254c3478973fbec61a1262a8424566424917cc153220a954245e89130c7347859b54fefb649353e44aa12c9a792d0,
  0xb5505109416be47becd16192f24232cd197c244507f84a228c9a2c31ab41a28a52126a90991b2cd130e761428298a7da9573370f9415fa1fc54986449bc7b25d,
  0xd51f4fd618e698a462947d40cc34c69e59b24978ad314bd1fa629968ca941b8e72314a628a55e8842582f60265d8e5e3151951953828cb90b561206b2f46c8d,
  0x14c8fd414d561961404b34843150565ceca1b0d4a3148a9bc7ea2b5915162a96272d068d6c9639a862869e50420a84a1b2cd18990940e624143512e829bd7323,
  0x199faa51aa52a5cbd14d3549757e120b3536df0940ea2a58a6d6e662767d30cbd90c1480a2644e0a42452b14d18caac65a02205223e90
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_3 : ClosedState 218 (0x400002001000200800000000000000000000, 0x2000000000000000004000005ffe0000c0000000000000000000000) :=
  (br 85
   (chk 9 5 2 2 7 17 (p512 [
  0xde8246541458c596bf62f1322e187631bd2f23c9f5bc9393146bfc50d2f52986c79b8bd344d545c87d0c31ca1c5e027f0ff8086b23d5a18e45bfd0f52a362721,
  0xae2344645b161e235150de2f4662b57ca8a5a80862b444f5317a56a027717a7c8a5878d12f45e9f3635bd0fd5a2e3e3f491a628d5c89c8c1294b4d9ca19b9394,
  0x7e53d1b0d118ab79fe964b69f6318a68922314d130c1faa5629a2453f92da188ca5a7fb1cbc2953196a364c5a23f51b22c8d62cdd8e2bead464bd17b050d12f6,
  0x850c0498b166effa584790a43b14569233058b0906bbe9fe5e8ff3f69a27cd12966b21e47019789f07ea35a25ec7c62b1c48da2a49497f97d48d8f3782c64344,
  0xd468ff295495ecde0b1f246608ff21d8a5a54d14d35b1cff808bd344c528662a96124cc9ac24fd1319a852a1c7962c3c18b013cb1c848c759da24b50f4c523a7,
  0xd202f9206bd95a99a9e2b4bd68ab656d5f5154362881a34d3206c55cc8e5e234689f30118a3148d23c857ca06872025ad236294a3150154d4222d734d18248cf,
  0x5a237f89fb9cdc88917345113e58a3155113593cdca1c8ca5808896a898c0cf93fc2470f7c9fe3e622870c58789a95622a2b467a1a2fd262ada873717a68a2f2,
  0xbd4f91663c8ca787330c2b31553968bc9164e10ea6d2c9e90f414be2e82d0c8da4622d1b97a0a2958a7e92f4f41e46f52a8429c6c35bf4305fa8da1d338b893a,
  0x1038bcc5272969e95ad310f2d0c563a4f2f0
   ]) (by decide +kernel))
   (br 80
    (chk 9 4 3 2 5 19 (p512 [
  0x4a52e69a9bc163e31c91c0c8498a7e8d114a8380c454de0a6b8c9053f47c8c73e4ba828f9af86d61a943ea644652d5293262c5e262024060a8386f62b0d468d,
  0xfe4ccbc7ca42424f94052135a9430986245a226f0156c27cb952dcc89908c77c8af4cc160e32c29471314999187fa965a9b9012e4fd344d72f2525caf2206ff2,
  0xe1f21158ec52cc224d163bf4314d17e9f317898cb314529a67e9fe1ce461a2fd9bcbc7e98a68c4c3458aa31668188b058fa6497a4229452c85177f95e13e919,
  0xe33031013fc854b0525eb98a9d3c60a6259cdc31d0332c8d4a1adfa295123154631cff3160a345033e5093fc31482a73274c4829858e31d23819374b62e59a96,
  0xf219689ca0e938fd554c5b7a361e53e40b1e46f913e24454972488c29f628fd52c268fd1f58e358f28120e1fcfd59be483aba49c7f11c613f58e7c9b45994d2c,
  0x749c2166e7f1663fa029cc1e424b40df5d9ba6a2ebf5151372e5fa80acc1045d225fb1722e59c8626a51025654a2963e7e862a94fd2a62624ea5405a64055520,
  0x7b179b880a7375040884c18098a9ccf48187d42982629e4418c8cb40523059c066b731fb191973d8f8c712f0345c12455408d70910345e5e9e8b969c560e3051,
  0x9f22a22b171ed353451e0c32e4bb2f4fb147d1494d4b350e5e3fca1966196f2791ae462a72f24f3d3fc9a94f97a
    ]) (by decide +kernel))
    (br 75
     (chk 9 4 2 2 4 18 (p512 [
  0x549e8bc4c345fa6aacc3fc91689372ccaf44c146a9664a4813565e7f9158bc1d32204f912d49cc34ccca7ca070112981a0a7cc1c80ae41ad965ca0289c5d4b1f,
  0x724e65a7f8809a29b91af491b554643c8a891c065a87af626214345499baf48aa92d507d5eace0a344688d1968f226f0140ccb91cbc5ea467f9aaa309b8e2654,
  0x732c65cf5aa2344460e9a9358b9517faf444a467fb554631c93a0ebd244c1344405075e9228d34e5ea950382c6415b075e986304918ff3caf4808f2c3978c12,
  0xda25ca360a0993f4639f6f30106f639fab912d90a6ead45d4b1311a102fd404304d6598f28506580cd57a1ac3e9bc1960240af47fc0c11e02659394b62717529,
  0x156a632d8bc1c568ad17a56bf4ca2f62a1a2bd18e6897aad172688ad2f62a4d5f28d878c720e68bfd3720e879fa4dcfd4895e7fa664626e43d36598ff7eaf41a,
  0x55ec639730f1aa638d53288b3e4808c791aaa632467b568ac9f5732f18e8197a3f08d639013e4ca2032131d733131a5e86b26cbd45bfd4a30c7cabc6b1fc3fcd,
  0xaa914c8c72cc61af448d7a5ca360a30c7f244d51c46ab4c5e9866a8e30f1864897b054788b3e4b317a2f438ace427ccbd5e5f5512044b64e91b1c4da2dfe4b50,
  0x7950ca183f8874393868cbe5a8292f286afa5eb1c8d059bb1cb78de57c5c82a424b66a93a2eff1666398607d40a468d1fc3548191a1e9b5e8b3202c31
     ]) (by decide +kernel))
     (br 140
      (chk 8 4 2 2 5 16 (p512 [
  0x60e4d5815454a21d133d09f529a2514af919122f4a583d2e12315071017fa6e638c73da0ebd225461a2808851b53f23206891a3070c52e47d40d0236a960a8d,
  0x8c33f4a526aa99e4878639fc62c3cff8195b9acf6221c432d4aada0f111a26191145d0152bf45e94b0f8989ac04d126a91d7cc310a4f986c514a7d0f644a3c2,
  0xbd0c260c0c80b1c63a1299982819e4d35292334c8530c42a9522304a0a134940d13050c32952f438fd41d234d4a69fb4b4f4ad13b838f6bd11f535078ba6aa58,
  0x9a8818815454984a949ab567a14a6b314c3344c68f29f0d162bf65ed31013457a5c90e6a91f2bc8727d6630cd518a42ae69a2f485608c3345a610abd3c840536,
  0x29abd2b4a8922a529668c45130a527c83a2e2e
      ]) (by decide +kernel))
      (br 137
       (chk 8 4 2 2 4 15 (p512 [
  0xcf9378d70f09962973056390743cd130cee48cc720268a0463c44a58f287a0aff459053f53143d1118a4163e80a0e87be47c8af4dcffae8f9879872152a2e8d,
  0x44af5c8b33e45cc3cd13fd1234483a470f46d153e4c4982a530c29502a08c2bd081608c723d327f1a252a6cf305137919051f2c548cb9879238387d2f47f19c1,
  0x1431636949fc8da529b242a79f2618ff5e8bd4f5074cc54478bd3548f548f92cc59d04611367f98f0117a7fb45325450a314d14885e93cc72cc774f54a31d753,
  0xbd28630ca24d48147b
       ]) (by decide +kernel))
       (br 143
        (chk 8 3 2 2 4 18 (p512 [
  0x92929ea0f45292b98288d26aa5879aa45481cf50520eb927ad569c8c3c92f1e5a680851bf4d34464630433a5a62af54908948da231566792b65264652a360b37,
  0xde2051ad120268af45298a37ace0a3f446c153569862a657d17cf92f4b351cb4889fa5188aa6701262fd1515ea8d3d7f90341d492a4d15c93d18799a9ad14054,
  0x8acf66a344b495b152073d8bb4c6889f344167293058a449aa345726f828c518a8f14a4fae43160a56ca4f23151132d074a41a28f204b9b588752c151b0f0a50,
  0x5e9e4536a2528bd3e4471f34daf9152f4f907b689f34d0f93ca1c5eabcde8d1312b4c353e5e49e7a2048f6593183a0251529133072533110583a3483ab5a2454,
  0x2e4d10b352a9a277734f48614b4d2cccf51087264814d8ee9e8d1449665cb045297a49d66af08740cb34c9724a54940d4a22459a6485
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 14 (p512 [
  0x1e1ea50fe5784da7d021173731e461f2c5528d13148b7f8d14492143cc55c8c4c045cb1cbd18e90a64fb051a25687c90297a96c52b456c561e27e0a7fa3d1b07,
  0x3f2317a4a5094458a204bd2b50a4bc63ab4bd8a884cdcb9a5c3c8a9f2408815c8b91733115a62a22c728b03242809fe84a7c2b58ef991862d7d3730d290f6b92,
  0x9889b22c8aca4b2d16064542e52d8aa2d038b929205f2a51a2204a98195a6a9168f6986530d2f1a27c848b1cff5695f0d63c92152e128b3e57a0ed731febd485,
  0x98a305f2a5112bd0c72f4f962a929081fe429ea930152a64851f262a6e0a12281174631f28190318e529b87ccf62e9915218a808fe818bb543ea0668ab45c8ba,
  0xd4346c14439f2d318218a7e95a991fa36a3492177a7b06a2459f31715a4dcc7528ad14ab934452b1cc5848637c8a53162a204a518a52c2462c56523e49e95d93,
  0x2e45e93e65a6e555519086351868cf521af8bd34552ff1379e9a265923091c9ee7377f8cb578a513631cc130d8b3750cf224222e6e5ebf
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_4 : ClosedState 218 (0x20002001000200800000000000000000000, 0x2000000000000000004400005ffe000080000000000000000000000) :=
  (br 139
   (br 90
    (chk 6 3 2 2 5 10 (p512 [
  0xa5e868af46aab44492eb494a8d9ac24478e63fd7a3fd562a289528811f55f1cc8c91a62a2ca184cb49697a6aa12354ab2a2509fe462f52e4d5454b51152c9cf9,
  0xbd1fd16d5444be95a2ce7
    ]) (by decide +kernel))
    (br 80
     (chk 6 3 2 1 3 10 (p512 [
  0x24592a8d0c948cfb9ea028cc9c8ccb464864cd47b30d4a192a514a81225562ac31d924aa94894694115f397c897294f92243f91e57ce49bc7cd118a9abfd32fd,
  0x4dc639f
     ]) (by decide +kernel))
     (br 150
      (chk 7 3 2 2 4 12 (p512 [
  0xeb242053247aac8d62864a646293244a6abd0c162a6aad2464ba3465a95fb5111a6587f91efb888bd3247d9925992e6b7e82394ac91e48d628fd35452b15568b,
  0x13515a68c8c9ba96c926244aac9715f8ca4e9a837a3459b24c32ad8b110992f4c9598565f664dbd823da462251a1accb4bbf448c9
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 17 (p512 [
  0x9192315593f4bd608c925cfb57be67a2df0948cfba88b3da5314a52108d6a98a4b9390af5cd9dfa84c8c57e464b9233ed513f89747aac90ad27e98a91b266b27,
  0x6291b258b352026095625cfb29ea092fb39f2506126f212608b325cc1199237c9fc0abb2a8f41848aa8f2466086ad14c5254664654132523b39727cabdfa3050,
  0x5e8d14cc8cc11233ec87b2a5ea511657a5c55932234d15e850e470132dab0921280aca5288cc04ab6ac855a1ec21cfe2f55f23182988b2a86a52e646ab09a46a,
  0xaadfa50d1f15e35a3e7fc8cb3121b1cc45786990beca08ff8ca4639b457a235091f64047daac971567dda4ca2e42be468b46845c0592fd12e648fd7daf54a2e4,
  0xd57091727ca022e5563e5923248d143afbe67b21131469562e4c9848a92644e54b6abecc30d52ce02c9304649722650a4aa5c5ca125bc6722d2e344c92564660,
  0xea56322827e9a3451374c4fd6a8c53f4af5e94552c644f58a7eb251a23264dbd2e2028d2f4b90a29fc8f97a46fd1498ca6e4a6462332f4a52311dbc918d594d2,
  0x482ed44af4b92f1022790e1f4872bd2b232467d90a5ca949219caf2acc97c85ca95232143de9c2e435c44c952954bd3e5168d1fa91a52988b7a62c59e8a52449,
  0x4159c3d8aea0d449ba827fb044a99e46354c548c6aa32b911e8545aac5e8af9fe4de8b51428ff2acc34a93d464c9978c94653752c7f8723fa6f2352a5c4c9234,
  0xb189157aa24f53229456a64d5449bc55e7a505014451f27a7fce64623cc7272a8dbd4b9b8712ea62c647dce65ec9182a08fb4f5118f8488cea53e48cb065e4e5,
  0x4f48c88f9ca96d513d9ca64bd0b2ce541
      ]) (by decide +kernel))
     )
    )
   )
   (br 144
    (chk 9 4 2 2 5 16 (p512 [
  0xbd0c91a1264a229b4a91f59507444264d2889869b52868cee3248cc74dd5b9a9374a47317aa0a3c8897aaca32a9bfccba6ea9c3c9ac7d6a2b51919263b2dab2d,
  0xd2468483fb4e5ea2cb347cff1724063e939ff3520f3d6a865967a1ac24d5fe83d2d1f014cfe5e88d4bbfc64c7d1647d67638aad491a129da822ab013448fa1e9,
  0x31d1a4dbec87c1c3fcb94d8fe2bc9498e7f1fe9b7da9413df69198e998a88b1170f4dc31d2791a1f092125cd05aa3fca52125cb5421cff23e7fa2df65cc5556a,
  0x28b13d2a63c551a2028d1fe9398e3f8da31c8b46aba3ec5441d27809663ee6abd8c8fb49c47cff46b550f21e938c943ea6399ff154da94ac9756255380a22152,
  0xa0e2047f0fe7d59c54a09191f48395e8da12425924cc0410952b94689bc7d232e556d508f8b39389ac3e86fb8aa0e6a89ec04b91922e5fe87a0e49df21743244,
  0x2624aa4e6395e598af919a4246d187a4f091a3110a9565123fc7fc65313e8919f5591fe9b4a91f52d5749cc780
    ]) (by decide +kernel))
    (br 150
     (br 104
      (chk 7 3 2 2 4 13 (p512 [
  0xb829424b848b1d1a990fd9798aa7830523a1a622f11a972531987aac87a2241cc74cab491ad454d864dcc54c5361de0ebd11a5e986558ad2ac3bb0c9b4b9971f,
  0x12f414a998e46a630f31462a93070951bcc
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 20 (p512 [
  0x1ca4d062a7eb148918e7e97aa8ab43fd23a4993310c3b0a627ec661e3545a993352029a96a205f683af464a0214c7b5ea35163fc953242a91aada47352cd42a9,
  0x1e60cdc20a7ed2596a78a9c9d372a6479aa4bd854f448ef1f9aacc7fa0e598c7444b341d8a9883291abd568c94463220a8c992c741e762d4fd136838489bcc94,
  0x828b0c3dfb41a481fa92ae8dea506f3ed8a389fa99262d5638c7888771bc8718a509eca4a9e1f749448ef0f132314cb52b1c4b8c14261f1930aa7953284c5466,
  0x47d094654f62a022d4a53142f4d57da9efd20e878b55ec24a198a9b9378d8cb1ee1e83c1422c576ac8c6283dc3d078aca443d7a6a8fb42501628bd354c542686,
  0x622414c5465092df1120a972829d8ad3165e18b0f4be9e53d4b9399315122554bd50e027da8a2134f09d456295b2356e6a544fd324ad8e264a4f0f4de62c7115,
  0x78a143ca7a1f79918a143d1597c9c5dc4cde60b5122a80d0c9cc66ba18a91454fd54447c055a58c146b2b68ff286c664d2497d76821517fa4ea5119234715ed7,
  0x6d0745527ac862c151535501918c519315949014147fa4f774648098a2f577104e24647164c547fad21c62a970e27dd6ea62349927281247012843160a80a2aa,
  0x8d1369aa2a7ebec3da0ac58fa2c12b05455358f95350535878408e62ac9c903374bc7e027711622d2797a46a087fa355a87c1c5ead282905658b4cdd8aad92f5,
  0xab9aa9a95726f51456a62b6a0983538793c2962a91b2e9ba625dd2f4dc80a2b494d5f6454a5182fb4c61e2835323cab3fd3726e
      ]) (by decide +kernel))
     )
     (br 86
      (chk 9 5 3 3 4 15 (p512 [
  0x720e8788d1e4733b956715e83e57a4d44f4c9bc264f94050e5ea34b5548b543c8f98a8388d2ace2bd156478412949132e1ef9458d52ac9721323116fb43d8f15,
  0xe50f1fa8b7f8889014c511528f942522c793862cd46aa82f940456e46449f6fd27a6a9234c5fb0f1fa5ec9e3eab28e9e8d59191ba08c121cc5878fb9388fa0e7,
  0x3608b62a94911513e61343978ac9ab093e47e87121cd584cbca3aca1ccb93889a8de44be50f3126a4d422d0f3162973230f94f5ab2926a505fb198788dbf5011,
  0xa50f921d8a0baf942507468fd4b8f914a88b1484a364455b5e98b3522284d1425c9efd7d90f3f443e6b671fe2f837c2437c9c963987d1161ec791a645ce12a7a,
  0x31b0a238a6e8cc3d1a404a95ab5498a02424d59e8fb235497e83166f09202fd233119a9113f49712e404629a66e3dcd57a4a47db5446bf4808fb43d8a7ecd5f2,
  0x3232231909b6889b4b98a7dbf4199161c6b63fe32609373ecc54661e2bcff25d0949d0f91cd44f5f2368893e49b1f2873785517a41c7b919f27dc2457d124c63,
  0x424fb22
      ]) (by decide +kernel))
      (br 90
       (chk 7 3 2 2 4 16 (p512 [
  0x27c9493e60e2243594a88a1c6f3e63f2713d58e3e2054a648c520240a35f207d45c04ff43d075e8ab29484880dcd168d28280cf43fe0238a82bd9a87c9fd4315,
  0x6e3e3e44697a2f6127ccd4d52a33d918c92ac849567cb14d5949358cc3c8f888a1e7faf47ca360a0dabd1668fd267a294d534459af452a366b1b27a6892384a3,
  0x3e4a0a7a4e4a14f6a2504f93c89b2966a5053584811b357cc15393553d5
       ]) (by decide +kernel))
       (br 85
        (chk 9 4 2 2 5 18 (p512 [
  0xe89ea62247f49c9a9fad1237010fb939014ba948091a255a2872e4ee222bd404f91fe2e5a2345f2fd0da7e8c5324ff5ec548d9f25ea3462895315a25ec3d171f,
  0xe47d9a26b25d1a284b918e5e83d91ca71b1fb0f1f64bc8d5e9731545bfc345fa2257a2830faf8bd0de53158fd31443be4bd4690f10f1b14a809f6bd22a3e51b9,
  0x8b628714dc4a932316a64158ec31fa9108b4aa1da215cc5105a198a28b4452be48aaf51a415730f20a42a221e51b128a24c602525018a87ea2a99254ce18a5d1,
  0xa46c53469f2714a1cc715e8f90e2bd09637a147c97aa54487ea954223645bf5151fa8a8e2bd3e52a4247ca3660a2b5314aabd3ca988563c64464bd5290e21eae,
  0xa4ca94cd92e8da0a8c98639c04d11aa912af153f89edbc5154a619a2fd456872f1f2918aa3c99f5dca4a6b091e4528dec5122d11a3239782f4e25f1fd230992f,
  0x8ca6a68a930953d1b0e29892230d316886f6287e8b
        ]) (by decide +kernel))
        (br 80
         (chk 8 3 2 2 5 14 (p512 [
  0x44d54a3ecb9345fa294713262a26437cde0a20ac34788392c85264fe20b793e55f18e7cb25164552341437b0c3db24096b9639f268974639f280a0e68a54ee8d,
  0x8f377ea94829150a51160a7f1c47c98e52b167a14b371c5432defb0a532c048934468bfc8095eb37ea64648a52660a2962a264a512a1c586fd0a5228e315639f,
  0xc11d664dcc3828c57c836be4979927c86d175670508cd4cc96391f26aa7a12aecbcf959c567a10f82accc30cb63be47cd7446c9ea9f2f599f33523e26a7f50d,
  0x314fd0a93f4c74a8de1f33d62b
         ]) (by decide +kernel))
         (br 70
          (chk 9 5 3 3 5 15 (p512 [
  0x5ff310e248caf7da0206b3890b017fc557a21caf2f43890221cbd1c52b0f31df222ad52023eaf480be55217b050a0973236ac2443d8f1583842a6d091eda28b,
  0xa544be431cf9245aaa90fa4daf4d1879311f47c952950a58aa0a5b5315e8f946d53012e4d117a5c9a30f8f9dc3682f3ec2a8fd0f5290f6490943c43cca6a98e4,
  0x279ac30cb937a3e1e1037929e978fb38c6c3150597a0f0921ec98ab1c529525ea3626df6659721966f344249967c9a32f638f91f2d54244bc560e3f515193790,
  0x9051ff1152ae5fa22511414f918a829f6a58d927105bca8b2f23c8286f1754ab93ecd114a48905359377d9a27f8489146c489f41c49e4b2a42b84b994d1378fd,
  0x48980972a917b2e5fad122a9186514c9b2f5f218a5ebe531455f65c9292649887e95d325ed9da30f10f7ca2a68c1c7c8a544497c16a20dea509761b4493bec4b,
  0x26a82905b3c6cfd2627c8fb7e91b8aaf43e66226a7c99
          ]) (by decide +kernel))
          (br 75
           (chk 8 3 2 2 3 13 (p512 [
  0xf936ff18e479fefb2924dc1d7a0fe3eaf533151f69b8c732602524fa25440c04b1a52f94d8790fdbcc8c259797cbecfe215723f4ff4bc7f1825e5f63daf632a5,
  0xfc2046f4dcdc47acd7a64bf4182957e8da648ff4c4639ff230849bc699bb44b306f4292a91ab659bed7b350af3fca998e7f1f57a38a643252a1fc47c7c9b2bc3,
  0x1367f9670f0d141cfe5793727137325360af5ea6d021fcf69518e272d14a8c743c453
           ]) (by decide +kernel))
           (br 60
            (chk 8 4 2 2 4 15 (p512 [
  0x14c43fd034f4644488926481cd93d1c5614c489ac90fa1bed078aaf452909295014567a12a529012467b05638c7524610c3054447da1e7f86f30e9283c557a7d,
  0x3291c14a89a24d6470914a7cc6c26f0f84cc58a225090c12660a266130f3f89bc150941c9ac3e321bd1b2bc5721e2958a83b1c428952260a771a3119394150c7,
  0xd13161f050b35292b15069344f94c5094c992154b90c260b1459c554a25527282a49277c8c93158e315a30514a29495a48817cc54da186d13249b3d0478c3295,
  0x10f14a628
            ]) (by decide +kernel))
            (br 55
             (chk 9 4 3 2 5 17 (p512 [
  0x18298541531405923248ac3c2648562a02b31f64d9dc43d0148e0a43c8dc162a2be13495e95b48c7ea2b0f22aff1014c8b3478994898652c1444a6280b258e7d,
  0x1325314cb1c53d3243d12224fe20a8942acc639224d9f2777e95d2642e4864cacc4da02f93687b1f6fd1fc128c53d90a448fe9909e9b5ea947e94a3f5aa2050,
  0xc76182ea033d4c8a9bfcc35e8b331d123f4bd3b85c9a24cbf4bd172b31a24495280d444c966671a25cc260a850fe4da32154c510e44acc591dcba1f620a3fb15,
  0xde5372ccfe20244b1cff30d1ebd0ce354bd8290505497afd175f633b54c9448b331cb91aa89478d11126893c21c8f80b55323e55d1a263b15226d1fa8ca7a172,
  0x9925d1014c9733d18e3f9a22e4a326c43a6e599f664a65fa48b142885517c62a662a598fd132732a4279c45d1f264a0a354e654c04b30e6d14484cabd0f3d822,
  0x448f6a91724caccf90b35c
             ]) (by decide +kernel))
             (chk 9 4 2 2 4 15 (p512 [
  0x94bd1016abf58f493e8890e652912c72a4295fa8c8fd938713f5f23f47ebed8e254914458b3d26e18a9b2947b8795e254774c4a3938692944b1ecaf8faf66ac9,
  0xff4be0283c542f4a58cbf43687cb54e27e92f1fa38c64a8c9e933d6387b21247df680c1487a4e4167a5eb1c8292747dfa315292267a1072b8f7055e91b153052,
  0x7cc15311fe849f2a486d82cf48fa4e7e888c7cff62d148f9fe47c4d9f684a042bbfea649df247d2723e93d24f9a28fb46c93d14a9bfc83c251f155e89bbec878,
  0x46539938c529422acb5058a4ac7d071fa6a94a80afaa8c9e7a0db41514a8a944544aa6cfd6a953505112058a3f4c5528fda2cf5f230aada734915b8c939a4a12,
  0x5121f25f0bcc745a946284b528aea95f261a1c3e8738798e31c63bfc5e2f8ff244179f51e5987ea3c6399ca309e6b6184f2ccc72b951424a33e50e9911987a02,
  0x2bd21e63952113356192a2cc4aa025d1b4358972321e26cbe895e8809124ab55f2812623f8b3304bd408bd3e60221e774d8fa1b4b3174fd3e52231cb31f4bd17,
  0xc72a47d254358f92a4b3479363b8ff15d1654ca93e91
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
private theorem m0_sub_5 : ClosedState 218 (0x2001000200800000000000000000000, 0x2000000000000000004420005ffe000080000000000000000000000) :=
  (br 144
   (br 150
    (chk 9 3 2 2 6 18 (p512 [
  0x729663a6f072aa29551a6c7e028c94326c809667d9374da5457e02a515b1984907689190af4b94b2975512f634ce12ad15f26e0e2a51f568308e31984b2dab31,
  0x734d5761852becc3579075a95b45809f31f1954aada5553551a762b56a0971021d8a193592951c4b565b547d304409126aaf4528bd354d2ad84c648b8c78393,
  0x84a2d510a588c1e8a41da29d8ff4056aad1669e821e8d25cb5aac255ad512a46a922a55132dfe578a927c4bc1d3711a8389f41d374d9529aaf483ad4bc8b9ddd,
  0xc1444a0a5ebeca8ace0e20e9b8954debe8d4d4a8a6a5347fa1d153b031e87093fa76bd05ebfd43b0a6ab526e658ff5160e5aa6e02a520e236225489b29535848,
  0xe87d0d354a96d414af953074dc64c60a2d2b094ee0241d015990168af49b8b8af459b24a1839238095132c9790991c0480a85fe9dad4a4850c256a3fe0a28450,
  0xa92be9ba6b0113e4793563a1e26b017fb0d3b4241b602af09930e0229b49509a29da128d083d25053e45160
    ]) (by decide +kernel))
    (br 86
     (chk 9 4 2 2 4 16 (p512 [
  0x3e2b118fa640a3010f643c1d16425f2b52121a54108b3e4fe8ca9452ae62a4648d0d64788497317a1b547f97231e871517a4c88c9fc8d5288b5cc7e021cda2ab,
  0x251b34c23646698d34068b076a8a2a4e23602d32a63fd318ba86998ff1a70f939f2fb0ff31d457d9a7238a9a21ab0140ca522a839a30f05e9524943cf98abec2,
  0x4a50c6a9728d34c1a5fe6393d50d4552bee4654d2f2346912aaf15e39a6c3fd1613ca34b9a6d518217a3998e51808b931e8622daaa58cc5407aa2c25117d84bc,
  0xacc8eaaa094134e32534d380d160ed50469e48b11a38abc8fa4e39a6df613d83c3d016a90f172989aa94a4e354c74a61f0712a639292e4c7469f2fb11a7cc05,
  0xdf6a51018c92350d597da830914b111a68f91a2349b87d2947ba193750ca1cf54d46c8c45b4e0218d91aba97312a091e8d232999a7013e4ae95d469a6295f33d,
  0x2bc3fd5e609a42b
     ]) (by decide +kernel))
     (br 152
      (chk 8 4 2 2 5 14 (p512 [
  0xf49b64db47d95e638cb2e5aa8d1665c9f7190d58ca025c975286a99726d2bc997dcd54a25411052ec333a990f14a8b8b901595539abec6aacc254a57daad7b15,
  0x7d34e032311a5e9f30f172808b3234b991d1410a8d2f60238cf60e1674d2f4cb8cb5447c46b2469d2e028c8d343d4752c5cabb73153598382e5553e95624e69c,
  0x739b937325370114307d638c98f8599971731c9aa9b1fc29dc6497a5595131e468dcf493a3609f4ab4cbd8fa6e020feacd7c4ad2c529525cb4c6992e4697a57d,
  0x6930449d124aa86fb1174bd8e52d3d45d1f7f9674f55606552987
      ]) (by decide +kernel))
      (br 138
       (br 92
        (chk 7 3 2 2 6 13 (p512 [
  0xa35441672a68d26aa3602ab0ca2360a26cd646489429820f36318d750f2238c6ba982695648fa4e9ea6e0227d2911b2f11f8cbfd590ffbfaca9b18269c9e0ea5,
  0x1011165994d3691f4684f08b698c62ca970e2b5a69f4939ff3d17350d1654a360ed53ec839164d42227983d8d015a8ff09b40c05aa9f0ca448d
        ]) (by decide +kernel))
        (chk 9 4 3 2 6 17 (p512 [
  0xf9aaa50c94692a3048fa8e83a2d4a2a47d1c57b458cabc264a96aa52a9883af4d54068a202d52f6764647f23280ceca9a524a4f2204fb4051911cd557c9d4ab3,
  0xa1d157b3d1fe5e846a64bd3048f829a691c052a30c8d23e1fe2364f497da02a5508bd1970f32ab6d2c82a547f8d565cec6a8bd356ce3baa727065a54306028b7,
  0x278ca94409161c49b5e88d2f45e91a7d052ecebd1aa8b828f2ff09e8b9168f0d546d1415f46bfd167c87da297aa5808a50ff41d4a54d7afb0791cc657d83cbfc,
  0xab307508ada974d28e47d168d305530fe83a033d14b80cbc809ab351fe3fd1f254c765cec57d3b8fa8e6399650d3d83d1413f5f48df66589532c9fb18fb27da7,
  0x77f91f9dc046091269996182bd4f60227ad0bed1f41e93274a9012033b10130c9f1fe7aff022451af99c857d99647e7669a343ecc134eda828c134ccb8fc9c93,
  0xf87d608651f4f23fd167f1027fa4e0ca40c7df66492791a6c3e9369d88b49cf93244d53b45d2c8bc8ec68d8088b87d26d17a4bfd59292cb4ec3c89b13d7dcd50,
  0xe6cb3ee4e099c9df681af419c9f65e0281dd480a068b7f8afa86fb47e1e204c30fb99bfd2909722cd380b560e9b1fe438d39393b49d964f46d2f42f583271124,
  0xcb3066a2d4d2dd42f6c67f43d528b1824690f45d4311f3e6c7274d57a0ce1f52e55af46997a951825e9aa408ce3cd0c5e9a6828f28d80b0c27daa1a7531029f0,
  0xccd03d28fb4bdd42669daf6025087d9f6329ab04468464c69f404ab5a8bb932bacf5334d57a790fa4147da8abd32c5e9563ea5465b545b4d23ea36320715ebec,
  0x7324e83c652327a3691a3e93d5148ca7b355ebec6a93ecb1016a97a1f683
        ]) (by decide +kernel))
       )
       (br 82
        (chk 9 4 2 2 7 14 (p512 [
  0x9d3b32a9da4e6d10ce42ccc77d87dabaff368339fe7da85432db0146863bfcc322e0e8507dc9eba9db060a214c128a42bec42acc60a9a4a849136857dcd57b19,
  0xa92e37945a68da24e27d7d7930ca6a7b45468586d6bcdce764ed271bc536028d32e120cb1da545ca02515274ed2a8d11ac08838f74d2ba8da2a762be4e5154d4,
  0x5e6022d480d153da1966b9838a6a6f012e63ed51f65c4c141caf26ea191f304af939fc99aaeaca0e61a4e9b808952464a8ca29aff26f2747cc647d37019aaf45,
  0x26cd35c94528a4ce9b010f687ae47f912a146c1c50cff3fa364d93526caba68ff17d28b3da193d4d66f1727b1b468c145c468b34d5148494d21293c8e0259a54,
  0xa843e9a64d942254d350e92fb15e3f93623f3550c3ea6e9b012921162e90ab93e43b912a17d9612147d8614cd578fd36028d1867f8972674d80857996a6c9d42,
  0x93
        ]) (by decide +kernel))
        (br 140
         (chk 8 4 2 2 4 13 (p512 [
  0x341d395e939224938af4d18e93c8c5c97a61c1c5eabd1a15e7318657d0d096090720227301414c7a6a348391b3d2f5aa26eb915caf212d50d2425f659af66b45,
  0x258215e60c06724244686d53502608ff41d4d29a82cecd22ac7d4ee13016a92356cd12033b29a56d23246fb536be45e663ed5e59c266abd07f902b54f9864ed2,
  0x8d7f88f8488392e8d61846bfd0955a14c12124246587d8491f9dc048f821ee646c25179782791b09a0c1e9a5d485102b510a5aa367ad518e426b6839662247fc,
  0x2a4b5254ab0b0a55fe578826d127ae94d3695d52c578da952d41b3908f2a4
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 17 (p512 [
  0x1a6c23cff41e02af0a887d2bcfe469591f5370580b542349bad9669994d2ce03355e8bd9e89a952939451a48da558617a4bbfd4d235361f487a768d5cc16231f,
  0x9f83a35723fcb30fa46ae48383ea9ac12fb074a82eb05074f94d1fc7159c04a689912ac934be5aa2544ceeb070d2c106923527688fa46d2ac3266818c13464e6,
  0x56069a6a34b541d3e0d2a2864d646936d343b9f42a4d23e9428d61907304c92067f25c5a9a2609932730d363e4c31825094d3050761a555e1f4b688b3ec9fa68,
  0xa35a5c698e28f1273ea12a2a36022bcc959a54109405028bb4c633e8da584a5a1f4d21c3e9fe87c1497a9a91a0b01468699eae60ed52ba3e8a940d1a5a889235,
  0x8cb1614ce6eff46d360ca991365aaf47f95e8bcf45cd59304fb4513e4153d7fa128553409e9fd2fd4bfcfa848459f499a2a3484a7a27b2726c57b4c578811ecf,
  0x8586b983c149a9279e846d54ae9f26511a5acf59617b0527b1727ab3135555334f5fe63c8e6e1c4a28c363cdccb3b8afa7a5aa6f4529a31d273b8cb0924705a1,
  0x1a5eb1c9b9528b16a4a94228a4cd3780d44a146a7c23da62a57a42850bfd1146b0c618a89a72730e029b1fe3fd4517b49186a14a84091f012851aaf0fa469822,
  0x4abfcb9509231274d9129aa54a6d24acaea4584490a20936bd60cdccb0fa5c949a6a347f97a9ba4e5cb1c2a6ce658bd234cb93abc91d0e023055111a5092b8f1,
  0x24e14a87090c98b92322ec914391994852d61301123534977f8459128d5c8
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 131
    (br 86
     (chk 8 3 2 2 5 14 (p512 [
  0xbd2e5aa2e2f1525a255a63c92d4b8a8c5cd140e224ec2451a4b891638c594cf5f22f44b57b4912e5eaa24ac5d0310f2f67af98490f12ac721f0321c84c5e2a99,
  0x5c4aa35038092923487a4ed52f42347d91b274897b2d7ca94469aaa28a325e5e9c4a523280d342f52a51d258e29b0f46463af606294872f4b514a4f54b7d8ff2,
  0x478ca4ba54795155e45c2569aaf23240d176290a6a9f6124b4918714ab5446bfd36bd27a96a961a64bcbd82a88255aa354ff8bcdc8740d222355157503888bd4,
  0x91a2f2f0af979364abe43fd2a979f293c0449e5a4696a26eb53ee2e54a1c3e4a94388d4a9ec9688b4b51a316221aa
     ]) (by decide +kernel))
     (br 139
      (chk 9 4 2 2 6 16 (p512 [
  0xf48d2905d25f09a29ff336a89f22cbd11a6998a315194f943099689f1a71f4b4ff0c57f9aa99d2c4f97a64cbca18a8ff29b090b384cb410ed35ca0250c554ab5,
  0x112e4d55149ea5a4aa361251602c51fe3fe662492d3265f155287fabd010316fa233e8b33255f090af649f7151116289745a957b4b212213114f85468a5e9932,
  0x88cb53312b0964899c450112a47967094c88494d64cbd3d08b84aa32d1194b54d84cdc8a94d3252d848af48e8a3fd2e51633336a8be89745aa30912d469923fd,
  0x11157a9e809ff231094b4fa5295ea183398b2456d33968f23161280c667a1923311946b0caf3ee5e2324b99c4692e3f8f67d1153e9864911ef951af496a2a508,
  0x8870afabcf4a182e65f63af8a196b4d4a1932f1437d99296a952f151427d8fa252fb8a8a1454fb465119690931cf913748e132d1f71546a8c7da864b831e2afb,
  0xa74d4dd45b1896cdeb628a96d8caf4bc242f262c25a664a028ccce5ed50ae3297256df6446be264c927afb24916129619728123499509572f6d357c205a72f6a,
  0x26ec3103698a13266f0955c34cc9889fe848ff2df099bccc2353311a64d448b9e88b464c90a52346a68a852384cb448c97989fe254af30e5a94a322321
      ]) (by decide +kernel))
      (br 129
       (chk 7 4 2 1 4 11 (p512 [
  0x24a51984a5f3709b949318897323276ac91e639414a5595c92f065a365f2914d445868f14ab9698a52e463a8b19172d32525ca6d2e3242ce1e8ca950e2f54715,
  0xc7187294444264e8fa3288b4cb50a34cd1a5aa5
       ]) (by decide +kernel))
       (br 104
        (chk 7 3 2 2 4 15 (p512 [
  0xad44a126e91aa33343c87987493e51a9f19510e912236d46a644dc7cc9d0f61af44c88fd65112228d6194d202c34c5194258a2c24ba3c43cc64fcdd7a1cd6b2d,
  0x444949f21a52a6d1412e9fe3fe928d2220857f9021
        ]) (by decide +kernel))
        (br 94
         (chk 8 3 2 2 6 15 (p512 [
  0x730e022233d4be1248ca69334b67a9529b2f0f262a5e51b1c628d557a3c13663c8d479e92797d15f22834b514f95644ba965151f97b54325997f9aaa2c569331,
  0xca5e1124451f3d7c891d048cd1429b2f234d54aa7a26e87a469546582356822d519236024dcd52951950d672d2325aa9650d277d92759c56930904fc55237d89,
  0x5167d46c0692ff09c97d3b30ca596882bec974444691eaf25a82a6c88a95f228a951662477d3e65aaaa3f0129a4f4c92d67687c56932718a8089dcf64e28e468,
  0x2d4bc3e65b451115652f013148092e3151e4ec99986d5179829f345a4abc9d8b093b80c1431d0315a48c57ca948098a48e3222cd4c14969334d9520664f86b25,
  0x27b
         ]) (by decide +kernel))
         (chk 9 3 2 2 4 18 (p512 [
  0x52f94461e18b2d1f496d26127f20a25b09416931923225a94c669262c54af87b3f8d5095879422bf3b9ea97154269252531192808793260a629433d7cc9d4ab3,
  0x9d6af90c58296a25d0912e2d5055c8af1027d1ee13490f6c76a88f2464bb544b64e3e58b0924532212d54145096af94f8879f6c7098a24a17ca024c63e3e6222,
  0x212814aa022550110f988814aa023b9eb545290e4d922534871429110ea593a8b050cb98a022049b4067a1a4a58298e8913682a8d1a4b4a12926ac2421e0262c,
  0xcc46590f225513166280cf462a6284a1e889094b4808f30593b1c4b4c52867a4f53b82ca421e0a989aa5453196a1288d154a23c204a5949116391e3b28a1c541,
  0x46a896b563e51e52c325263865cb52f6acc4a689b2849f62a5a4c54d25c6aa0b2923d2b273689927cc70c32e8a936b5426cd39e98705429234bc8732c12ecb4a,
  0xa264a996823c7aa1325452469884f48d279ea9a0bb7b27a968f59213254cb4cb404ca096d25f647a047b4bb5443c4d4ce7a564cb52501968afa2c152a23c974a,
  0x455293e8d29a9545c5425e122648d3265ea5a7a52c80cccb94ec46c3c9dc660a49d4b232878679dc149990993cf496a8e2b491391868488127cc74c8896acf4b,
  0x3d18a25ac597b552a40c24a68fb5c9922a6031112faf93b1972f276bfa9f4b1115f51a648ec62a8c98931314a19ed665a3eca195f9dc9e1212e50a9482a7c0bc,
  0x294b914a5ccecc30bca9b5107f4bea3270ff43ec33b6289f14b27509294f573230c52948593c64628d512a62bfcb991c040f32d14b3d28d8a50559282ac943
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 143
     (br 150
      (chk 9 4 3 2 5 17 (p512 [
  0xbaa680be44cacd472728e7f9172cd0f8a86599255a3668c3d177c9173f4a0a8e65be47cb450e1f7171965ebe4d13f67a3ed17284fd2ccd122ef9518b33e60331,
  0x9a264c34dc9b4bc143e53782a1f3d688951f33d20262a86a9c147e93d4149f62a4443e2a82a7a7ca02a55991b203054f418d4d82a3280b443469aa925246d053,
  0x7c93f154a5193f67a55e0a5444f8cc17b613060b356284153f5965854535a9d843e4a9318f94fa647c89a943533e53e3bb06022d30f1825e4c665860d44f9566,
  0x24697b054a5a262a3227ca9294c530603350a6d5e0b536190529e7dacc2dea0ace024051baba8f35464a4d4d5e54456ea2c322c176a22f516af8bd142566a7c8,
  0x53722a82905456a67e9379a9378caf4299f665a33174f89ac15190fb4157a2353e8b13e8c8a38b992a154bfc27cc1809fa254c55e8565a3054a4ff3151940429,
  0x98bd3c416a2a393324697d44979797d98b7b09bc16a2a3d4c38a6f35318b78714de6b8741482a6a8aa3246bed16254cb28c5f58a65c562e25f632f6b7c04fd41,
  0xd26aa111b7c9324a54d21d378289b136a8a6aa09a4555eb442faa6285519a9a2c527a3e535688332853962c5c55a1ea987eaf4c56892f3f50f9a8fd405f257cf,
  0x2370545536699fb3
      ]) (by decide +kernel))
      (br 86
       (chk 8 5 3 3 5 16 (p512 [
  0x93e5fa2f4404fb9aa32fd3e66645cf96a81be9e80a6e449f6fd1a33d14580b56362d4ab0dc971a68ca9425dfe698bd40e629b12e59d45919a6af20654ae62b2f,
  0xae2a43cfb23693a8a69935acc05aa950ca3ee4e4b8a7a468d40d537f880aa25526a7c8c5a98ef1b6aa8c48cb93e66a40c24604a3603354f45ca9e9ec5d1929f2,
  0xb288852aaa6514a55be4659f6808d12acfb9ea344054a3450191a1e7b7e96a234579364bbec699177f9018da94389673e5f61f6ff91a1e991fe9388bbfd2780a,
  0x1a73110e81d062e40cd120668a1dfa4d5413143fe6255972d10cb1e5195297a629a3178892943cd10d526e1e8b9fa818cb3ed4b31077628634a5f7277ccf499a,
  0xd52d4529359885ab54ab939faf92224cb44345567c933170c11c5f60ca1e32d4d504b9818ff
       ]) (by decide +kernel))
       (br 147
        (chk 9 5 3 3 5 17 (p512 [
  0x920a4ca84b56894721c8f1821ef0e599bc62a028dcdc7e8fd80a5e06534c93f42f4fd34c146aa533d2024f501829fa911aa4c90a0ed03469fa9b11a6aad5f2a3,
  0xc7290956a90f949297dabe7af91fa4048da362aa684317c9a9151ec64cc6026320a7d86f25cfb4d9dd7a26a5f26ab92f5662764bb0c5f12e59a644b8974ed871,
  0xac90f1bcee32894c154a1e51b4db1462ab24a96a7eb444d8c5a692a4148f46bed0e544c120a52986c51424aa1e206a53058a4c49168aac629f648a3c629f661a,
  0x2366aa09153f56626c30c9b9aa8361062b0e6a48b469a2ce5206d61936c518a8095e5360a8d09b2962a82af482936acbf45e922529fab3105a6b452a4144aa34,
  0xa62acd2a2545052ad4a1f4921e40e0ac59e8506936743d050ee9a8ff4a89982b15113c88ca824d5459bb04b320aa0a32304979d87987a54609673d68af4324fd,
  0xab311b8ca82454b362a8a0af59e143b936c59a9358189acdcc53ec7d9312091e2949ac55312ad9c9d9f6c11f680901202bb876ce27e771b1f662a0aaf1f61954,
  0xca7a1aa954f462c166a10ec510e7ea65224f5055c90521cfb224a11e450a453e50d1b4ec46e7a4ac55010d57da0a948cb2e5fa88a0335192544b946e0a80c0d4,
  0x2e93261cf46d60905304977e8244670521c7ea644caad8a43d4d44662d10a8b460a6a86f43cb93d9112223f6ce9598882cecc912aa118a659ee2aa91aa314d5a,
  0x3b9ec305fa0996098647c158a808ff3f443e525360ac518b014a89521c4a5375167a8cc145589f4f4c382a8ac54054a4f4c55ac0c25551284b51864296a97a68,
  0x3f47a1dd425aa547911b7da1e80a227ea1c4a67a5ca021dd8b05069a362a6a9fa21c3362887cf5053fd9643196809055297240487
        ]) (by decide +kernel))
        (br 94
         (chk 9 4 2 2 6 16 (p512 [
  0x108b193358aa2e7cbee7a4f4809949b88d1ccff316464d4f97d8fb8da6c8aa36c311a45df71951847bec7ea9501355662231943d370c397a229ebfc4ba6da331,
  0xcabc2acfb7e8713262a4ed0f9a90f3e48cbf4919924566b01b38fd22ac914a7faac8a91550556919f27eb145cdfa7cbec7ec665e325632063561ef923600a1f1,
  0x19da948a9f62a288b24586929ac0445592116929abfc6ab0c8cd160a3fc771f4978fa8d0d2a088b7f89a9948d61bec7cb152a10f408e3154143147139916fb3,
  0xc8e7aff12f4d5f68290fa7897a6afba289ac04fb43c62d166e4d5391339bc144de6a7ea2b2f232409115251962cf5fe2a2c921e309e4a48954be2a7e8ff4de6b,
  0xa9bbeca7a329db147ea664e6ef235181c60282a2b351019196a64a2b39115809a21a58b199789aa331522a4da6b3320ad122255a0a8cb149998a8c8999935182,
  0xa9b8c51a29ba7d538787b2248dc150f26687a5e333b20688a2a8d91599a6a405051f64d6031513580a2b392baa6a2e9ca6b110fb3168ab6c652a465054dc1c66,
  0x60a8898a7dcdc46d03829fa4f5f66289ebee2b4522280d3c9a8f226cfd4e53568862a569f0f1358291557cc59e8c599915344892ce97aac62c3e9f192028d98,
  0x4553d3e51111b9ea23055044
         ]) (by decide +kernel))
         (br 70
          (chk 9 4 2 2 5 19 (p512 [
  0x5d160611580a7ccb2643d8894f932d10d1265fe5cc0d5221ca5115f30510125dfa0c6d140e0a2558a1e51b40cc58a86340480c5d03315fe31462be4fb34536a3,
  0x4912234507b8d87b25cbba6f459989748bfc445fa879571131b43e9229a33a24971ee66b9688992e4d127c4b9121ed8ac3185a690e8f1029195122edea18996,
  0x528ff659317d8fb3ea848b9f31114a579232bcd38ba062ac973f4b546523979f3018aa5456c56e37674ddfe10e47a6e65bfcc39d90122c11cfd338baff4ed726,
  0xcc56927646d863550ea511e549f28dabcff103246fd9a8af3e51b6acbcb5808f924622b445293e688f67ca1ec52d62226caf3ec8ba0659d417d9f28103b87453,
  0x90155cfd202a919698a024c53932d92a0c0ca0941809fb1716af98acbc154699a9172a4d140c28b1740d4a68cf59643d177d8a11aa9b1faaf21f3b7c8c526a7e,
  0x4315f20d1a69f24de066acd4819a253ca922c9f524d12e9234c4651f50efd809030c3689f6fd4c5293e62e26e7da5243bf5011017cb56364d468bf6324d4f95a,
  0x311740d4a5a97262a7c4c881994d1659177d97214a9f40cd12e50efd08b8ba6a5c8d12e4cb43865c5e2a0ee9f26cd162c441e58a7e8c54a48f18a7e9fcd19dbe,
  0x204ff122989964ca830
          ]) (by decide +kernel))
          (br 62
           (chk 8 3 1 1 4 16 (p512 [
  0xf95e650a36aa25320c94391934d373ee5e4a8fb2552f50bf49ea62564d59196a2544ad253169c554a53c893f4648c92558a324794554a4556b3d09761a8e2317,
  0x95415a6414f24147937b1491992a6c054b032324bc13d5cd1632648977fb5469a7c4a8f64bb0cbaa85fa4f497b4cb3a5c69ad62a3f4819fa50d3c479aa2a4fd7,
  0xf6b914218b3b2e4fb7e87ec6602277193147f8aa948d90f8aa03311924296a989510c364881324defd1231562a0208182992c5186808c14da553213e4dbfc988,
  0x354951aa4ad146a9
           ]) (by decide +kernel))
           (br 82
            (chk 9 5 3 3 4 17 (p512 [
  0xea5efd8bc643ee664ce2e59a364560620aabccc8ac5cb340cba48d172329f2cc4de068ba925d131559352ad4248cfb285194ba543293b64a064a93155a1dfb01,
  0xe8315f265c54fdac93b2cd4582c4425e4521d05444da4dd3528f3d4c42acff30d2a6560ac58191543c88cc5032e4fb26229f3b2e4fba4bf56609f2bcb930cfb9,
  0xff98b2c18c9b7f9faa28fd9c8fd948a1456620af8acf5317c9492e48aa93313e5662c29ed142a7579ec54f98bbec4d4af3c87fb2d2a5c91b3fc64967556286b7,
  0x7f8951727fc54f9918ff9bc5c43a0a5650554d151f23552987a8a9ca2ab310f4ce0a7c9aa9f9d90519225e9b9193d13efd9bc0c64a2b177f835c3d151f27322a,
  0xdfe61ca49ba2b31159509020c2fd2528b54c6aa533d9d91b40e62f926241482c554228469a0a43c566a7c80330d3b174de9f22a45551245922460ab30c94a8f2,
  0x82cf453e2a26ec39ea8b490fd4a9733912f5a
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 19 (p512 [
  0x38bb54455112032f36a0a2ac8893e2ea0ac53567a46421e2b1724618b034ce0a58d038aaac266d140e0a58d334450345e2a207054a6469f236809158bb55feb5,
  0xaf9ecc5f2232fb08d8ca877dcd44b9324aabd6628c9eaea57c652f1861ad2f69d3c65bfc3594134e5e2e47da9b6351c54576ce97860bf480cc4ff628874bd973,
  0x698f92ce0a9921d5e9523628cd33262a94a321745652f559a715262379a6fd4f90125c950aba895e2bcde264449234d176024551b7db0c8d9fa122c9579014d8,
  0x5533520a31448a84a31949732dfa25c82d4c4b984da20ac532c97122a19e833a04c98cc0c19e668192346433982c532dfb177f8fb18b1722e19552690a9285f6,
  0xa22a88d360234c791a634e368f1a2659d9111497ecd503a2c158644505060c151923c6c22d1155905509054bccc55897a2a72998a11e418a6926ccf674dd3e28,
  0xe67a5d11b8aa7a1922ed35f2326226d04bb44fb1a6608a134e36999aa2225e324c49a952fb948ab305f2fd1f288a529baba4389ebe511a688d9fb357d87934d8,
  0xe440d3d5ca527c90330e0aab0e282b2461a627ca64f214246e2a3dc142ac443e53d1248f619177fb247f8f93fd317ea6546c50f21f6fd4c90e64864a6a325113,
  0x9109164a6a689674dd3eff1fe4893343cd34f89161cec2048f4f9614d49f2e6761b49161a8419c7f21c8f40986ab1fe3e468a92ff7ea660a4148ba0b154c49eb,
  0x206d35062a1fa99989354a501325fe22efd579015c9317c84891eb311e23c7144522545331711e4dbe47c897a7b174d68a27d177fbec11148d158ba0572ab438,
  0x43154d325c54bec284ff2e90e9f2227d9427faacb19051adfe51936439f65496680a64
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 152
      (br 104
       (chk 6 3 2 2 3 9 0xa7b0c9f156c51fa4b8a0bf535425564fa34213353c819e6a792b66b7f887cd5118baf422f119ea972d (by decide +kernel))
       (br 140
        (chk 8 3 2 2 4 14 (p512 [
  0xa4c940cb362c3c1c5fe2552f87b1e2a43d1b1524aa874b192a388cd44b5aab095a64963104c98a9fa8891154887cd5531921ab0f9aa66546a74b2a72f45df6bd,
  0xe94643d9244436a951565c0c19225a87a1c5190a9588cf4d562c5c5699614a3d9928d14aad214c110ad56288da3446e5e9f40c65cec235aa4a95a2b4d5658c12,
  0x27b114244f61288b2cfb1fa4bd156165212a9789e51bf438c551a19e2264d747e8a6966a508d2cd2b119
        ]) (by decide +kernel))
        (chk 9 4 2 2 7 18 (p512 [
  0x1f1522a88cb4f212a5999335267539ed2c5445f9a8918cc5f22a91a13270df37638a8bfcf98ba8c2a623691d35379ac25fe7e83f637358791b8b89b7ccbd7afb,
  0x4e3e51542a5a4b48d4553e49d5144443e2f153c86193671324d622e45a1e3fce31548d1b21e8dc4493a37099acf4428d62146b3287149d921dc6b27d1a4447fa,
  0x2b547158b8a2cbca695a22452ab50e51d4d97c3c8bb1c69a5e9689932496b0c969124695aa587cf5f23f5271fa7ca4f1b1fb1145c7e8ad93937152028acd487a,
  0x1aa528f222aa557c9c4d532112b931daa1fa8aa233513f4952c3d660db5134cbe9972b65f27112264a55692d0ff6495a42a54bda1e8da2cb310f52a7e7a5d593,
  0x87132494a468a91b4250f938717fa54790d5379fe56a8c8d91243d2711b43caf439474b5d62a808fd5d622a905d848a12249b112c77e95f2c7278aa7e6a212d5,
  0x35038baf66a2649744497aadfb3723648d1154c91cf58e54caeaa6c732dfe4451b9bcb464aa6077226b2aebf5094447e993154a8f222ad532480a1249dfb4951,
  0xd9526288b98ed54d64657d7b52ca924735a088d32596ff05449245c5e36a59fe46d1799834d2a51c5d27a29112071721250b1c15abec5cc784b5452e4e888c52,
  0xa7b4cb193d2b4ee8191535686aba097d052a567a51b56463243f9cc3e5236492ea530d7b172465e887514d32e66a46df248cd50956a9158db4cb98babc6397a4,
  0x9f21464a8c6b1e49384f69e4bdcccb50e468a94314d5e8fb4f14a6acf5932f1153165e53c99cf4d63147f14d325ab3d0379933d6ada5a630c6a8de3f8d52b46f,
  0x46ebf4f156
        ]) (by decide +kernel))
       )
      )
      (br 155
       (br 139
        (chk 8 3 2 2 5 17 (p512 [
  0x67513787353c8b4fae4316964f666ff0fd8496a7fa8602a509aa343ecff1b1fec7cce023fcfb14d80844c25038ccd47dcb57a26b014f55b4244452f33c658ac3,
  0xa1244c148e9e3c8c14394f21d7206c5c52a5ec245367a43c45fec58c94d25e0892d4972f21dab454f429b2f21dab350963790e8d10e399169f1435592e5a8359,
  0x4fcd60227c077dae462860b1462af6125349191aa6cd53d27a62cce024d5f625cc118b1919709968891124bcf4449824ba54a37ebfc4f89ac3dfe2bf4f2f2ff0,
  0x2d4e6305030a14b9125992c73488a1b042d4feb312fa191e59a250f0118f40c46c244fa4659d158a31410e81378b322d1ed5212a78e69f18291843c25aa53c73,
  0x4d41856660b14cb0c52369e3995a911aa324d5659a246912871126094d13264bf53d25851912fd
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 18 (p512 [
  0x35488f2845091ed12e41e58247b1442912a91f4415425a95a5e972102672b482c8d8a088a34cea53ecf465a0ab38d12f42ad4ac5338c13e88954a5460a8e06ff,
  0x42361252cb53565b1921280ac68cc8c60a1241632879fad120262a9a29682c450f969a2979092ced13163216362957093f646bd9a880c64fb14d4cd39829fb2,
  0x33a69117d9731f66327d8a2332d5350514d93bec878818cb1484a0b23a4859e470504fc9e0a2ac0ee4f236292e22d1e20a812354319688629130943c9b14d88c,
  0xa065ea4ead17a27cbd479aab316781a1259b041e57a6288f284794b8fd2f566d124e849aa3c88d212529369f324d59e8c53565ecb8ca0b0f052cb53d889698c9,
  0x2829f7094f89a901a7aef095165f2309ec2527528938f267d274ac24c36395209ea1e3694a5a93c256609b30e3627b113046095a9b96c244f93d3cc9d7a4d43c,
  0x7111724f4829468d20a80a32d5938bd9d884c04cb20afb212aca7a4ec93a128c8ceba5966b5f3f87ecf4b98f251c069e11946e0a888794154b271274ee0ab923,
  0x9c4d55b576c693c2493bf6332d26a20aa524ecb8c9a3291724257a569292bf3524e969169ac043155fbcad2a1c654a5a4a9bed190df034b8c9135939735f53d6,
  0x721034269b01618a69fa8da5e569aaa513ed132e771920a52602689432834929b352deb31669ac04d1848d51a262d344154a64ace33272868088098682d26364,
  0xd52065265e82a9437acc82ac25966a4793efb16625479529224d4fd2369acbc25a8e9e58ce618a82a95
        ]) (by decide +kernel))
       )
       (br 139
        (br 161
         (chk 9 5 3 3 5 14 (p512 [
  0xa9013c97b4b12e6284f1a5539e8c54051148c8480f123549ebf5a6958c8459fb4528ac7ca4b948c3f6525c8b987c9df60d54f613193ecfd28a8ca12d34565eaf,
  0x3468a6a4ba1f5b8c93d13da2a4efd252f97d843186284ad4897341212b50a55a98664a5e2b2f11a3c92e1431526b4d698b991852b4c8d48cad1e4bd27a34d0f6,
  0x53d4d80996d58c869a545464f0f7d96340d4b1663161e27c64b193e87bed1e8728257e7a9a93d192fd4d52e544d14f53524e2f529c79013f54a404cb649099ad,
  0xc593a1f4f6194519293cf46298f3518a56966a5b56131924661aee086d34d5230f65aa469ad3d3e4252709f5c987352fa2350f21eab4f864b14d13fbf4325fa,
  0x462cc25cb3a5c256a19c6192e59c25928f0c5a2ac29ea521a67ec3ca5aa28f938c55cbec305fa34c7ea7a69a554a3c92722cd31e57218269a547909fb3aa345,
  0x2ad771514264f2311661d7c9196a59855aa6a112384a34b54a859ad4f29f
         ]) (by decide +kernel))
         (br 140
          (chk 9 4 2 2 4 19 (p512 [
  0xd9e55e10943b15221ac5aa12871ed722d443a5e7d8f2b92445ca853e4b494a729aa5a870afa28fd9395384cf41964e849429516753d6384a4e56e1e7dcbd4ab3,
  0x8a9f2064093e3fcb98889ad9e024d4c984cf43049f235fa316123048b80a550e2b6a686b18a93aae034f0a131612cb142fb97a947e8d52f5013e8d50655ea547,
  0xc10af93a5a2de9f2a9134d2f46a8c32aca4489825e4c96595b091fea295b2bc4b9926b27e9711192558fd50864943277dc052a1fc7d95432cfb6aa055b1967d9,
  0x404558f2c1202890671ddf69729ec56192314d80b5462cb4fa3143f5f662a555ebd1fa62aa296a0253d721a74d325864064e534c5848bd3144258a5ed2cf25c4,
  0xf096aab44f64684828e47016aad497a1265a961e4a10b588bed12142569a2fd0fab54b862a547db54ad325832d11e80a4e35880bed5b246d10da4492e7d9a5fe,
  0x59f6629239ea1c791522a5aa62a551a4cd2931462a029993384b544051a62b25474504ad74a35353d9198218b096acd4a887b2b6fd469234cc4a94632d1232d2,
  0xb93067b274ce02d515b32dfa354c564923344c546c24204ff7e99221c3d9127d93349c7dca52afda5899bf4625fad5097304d57eca43f4c53eb267a324c52b66,
  0x48cff19632e4ea795b53ca7cf4a30ab629f681888c32bc9ea151a64bf448cc9a7927658c1254877d8c313eb68
          ]) (by decide +kernel))
          (br 125
           (chk 9 5 2 2 5 17 (p512 [
  0x8c3f67a9aa528ad844f6be97be44bdfa7ca2aa143d4b49939dc2831546d4722b234a52d12a94afa878bda8c9c405fe578512250ebcd1457aee22b5f91be67aad,
  0xb745618a8d7c80cbd0f3e48db0ca592964abc354ab286be4fa5e87a945794a96af44fac63f87c99291d1529578a11ab1540450a1e9f25e3ca34c2be5221fb1b4,
  0x8084a946354e5fa3fc61922951e62b499384bca37ed25728925e03aa522abd9e923ad92f272968fd9ac6c96a729aaac97ca43f6ce7c89ca6a94d9c49454f9a4a,
  0xa5b4512a97af496a5e525019aa958612ad32348089546952bd23643a5efd5786498248c04f915ea089287bf4285fa8aa9480ad47c8ba3c91abd04e5239e97ad5,
  0x56756d530c9346a58abfc55c8f4a5fa12aff23e2b2718a256227ca02bd12a7c8874bc8b7e92748e2a3157b4557cf422a88c6d1a96901548a4c55019a8950f98d,
  0x5ad6a9a72ff0ff62c4430cc13e64e49d1a5d66b01528c53f47e9949693eaf8fd97a944387e9fc6497a528fccac314993880c9d754b48b52ab6919514bbfe8a28,
  0x1b51d239ac54a8a5dfe25c9798296a1e9126a8da4659e83151329196660864b04877e96a30d153057b0120246986f9938fd3e49aa7296a1e8a84fdadf327171a,
  0x80a5e7c86ac54b93e54630c732e5fa22cb308b80972a53e50f492023e58a22ac55e887a46af8b6dd5
           ]) (by decide +kernel))
           (chk 8 4 2 1 6 15 (p512 [
  0x79fe93c54f22bc6ac9ca5cd449e7aa794b9ab247f94ab529f234386f52452cf425ca584ad65ecb246849612d4d12372329608757ad68dc9d2f6495f91cf6ceb3,
  0x266a504b93265e1ec3dae4a19382251b672854a7cad459d2a43909534b93fcd512a7f9673fd5652ca35ccd42964e5ccf4a135c8c93a12a0a9a698ff6494f0c54,
  0x4d3066a62d4b93b24a5a822e5aa0a5a83156290e4e18b8557c35ace3146bc9c554d9ab4ca0a722e4913054d9a8c534d397e9354f52726b4b52a84102a2a06b94,
  0x25e59cee81c54d521266d4b59ec6bdcd460837d7d595062a54e7a2bd
           ]) (by decide +kernel))
          )
         )
        )
        (br 140
         (br 87
          (chk 6 3 2 2 4 12 (p512 [
  0xc61bfd051829394f08d19c651c5fe2367793bec9cb152a20509414178e2478ff45becf2bd1f64243da94f23eca53552a2546a8bd4a8f22372f514d552d264eb3,
  0xb3d3
          ]) (by decide +kernel))
          (br 89
           (chk 6 2 1 1 5 9 (p512 [
  0x2c6a7a94c90916487f1ac790ff050df2f52c9c4a8d54d6125c9111115aae509172d54f8c55e84d52f9db2cfb25aa8a1288c9d4b0f
           ]) (by decide +kernel))
           (br 94
            (chk 8 4 2 2 5 14 (p512 [
  0x92dea595f4bdf64058b3540e4608b051fab3af26b23cc526a7e9834f68bfc205413261223cc16898a49cc58a89725afb3162230445504a0c24713447dc44f30f,
  0x8c9ab155b9d94f14a7da0445497358fb3c9b41931b4b5f63898b4920a25afba4a6ac1978a525c9ea8e4265e4fd264e405391c4a7d7cad90597a8a4be4e9ea734,
  0xa4bec9f53c4052a5367a82c2450e027d95a31622a52124244aaac4b96722d2b4380cbca98fb45838a2252bee6a1ab679c8a593e952
            ]) (by decide +kernel))
            (chk 9 5 3 3 6 20 (p512 [
  0x598ac726a64c0c94b444f87d32cc530d8e8190968a34438fd1967d9434d3258e2cec581a948d98a968c9608c13f69693c452a4d4c519629b3d32e0715444f30f,
  0xd515818c10a15073269983154266a29592295391aacb2e47eb443f5354258a389f668a7c4d62aa99788ad3c84b0efb1f6a91fad140d0e18a6aa7c425fa5689f6,
  0x24ecb234c32e60a51c0c438058292d618811c5ab355494f4bcc125c8d8a1918764d69eab1117e91a9f68bfc94a2225b15426a649d291c692305a222ca6c44712,
  0x8808c32f3ed1b96cd4138951e6ba4142167ac58186a9b446de66a18ac720b35a2c8d3e234ad25e355294ed2f8da4eae8a14ee5b151aa82951aec8c2551a88a24,
  0xa49cd519c712ac8d8a8f66b10a3d9e4558fb2864e24f738da54468f250972ad8c5a4ceca79970315b468a5ab68d4f62a7d84bdf7738da0620265a3465a033d9d,
  0x1613232ca0b0d354a559aa8d2473d2b5f71b11b628976acec518c532ca1979f68dcb66a1ec46a94c313d4d6474f49c20b6f49cc991b2e0632c84c9d1b0de46d1,
  0x1565a964bcbd27a994d454cb20a469963e9732f040922a53260a51846bec80d3ccb4ac8eba51d4d29b2f111324a1a79f75314a62d765a354c5297152962948d4,
  0x27681244a1848ad3ee369529a7913e7dc154b2713b0da0a9e8cb12a51db64e56c51adabac553d4165214b51c3588e3693bed4f9c871324c397844bec46992829,
  0xb2cc92e6127e90527da33b1f63d98a829050d17ec2482ae4d5919093543551e91beccb4b96d54c6a98a1355b090e256cb62a2a34d4a4a69fa80cbc285154ee5a,
  0x284d120246ae4ab20a628ab35448c5ec53469e2948125cd148e864b4d52b5964d59309133659721aaa4
            ]) (by decide +kernel))
           )
          )
         )
         (br 125
          (br 87
           (chk 7 7 4 4 4 9 (p512 [
  0x7a73a9b0c5e8ff228e2574a8599fb093fd0f0f05d21ca9378870de3e50e4317ce606fb3c5430d2f39b471b1f261ca4ee1c443a644168a8daf43e6528da956727,
  0xc356cbb96752e6a125510ae8b999094065e91af418abd849fe4bc38916bd2ccf21ff5534c2
           ]) (by decide +kernel))
           (br 135
            (chk 8 3 2 2 5 14 (p512 [
  0xe96727d565265256be52b2714a61a2a938275486a92f62a7b090a59e894cf5492ad2a4f5122ce628ee4356c9df23f52f25aa887d84909a5c9d66225112a5fe87,
  0xa3c54d513652986c57cd0c4d4bd2241758aa12f9154252e7ecce7a2922f4f235c2515a58a1d24c112e25cbd5040ca269a608c752567090bd2a4b3a498f1512d9,
  0x549e859cf6527f8ff8a8324b3849f31b293155e88acf52f2863167aacc245657a8498ac3969e4968bd2867ccb435bf692aa8f9115afaae6b1f24f98e454d2790,
  0x4bd9e912c3192619cc9aa9a598c5167354ce37498489aab44566a2f58b3d17aaf95262d25fe44488cd47e9f25647d30cffc98f92fc6c2f6127fa04549f3294da,
  0x25b154258eff26cf9296c31099a9f29485ec24f90b550cb529a4a861f2a1a92c3c24fd2a4d72f0f9b98fd3e5159e9420fa52cf431
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 15 (p512 [
  0xb424f33529ab3d44a7c8088dcbd1528c5e293013890954497873518bc809c64631489828aac6d2d88af66a2c22f5364d47d2f4b95845ea6e46414bd44d2552ff,
  0xda96d8488ab6ad236203275292e46d059185b5598aa4f5f99cf4569154a8f289127296ce978c51a52940646246a9d9d36454a4905355722030550d348a9aaaac,
  0x14b1b9ecbc05e5fa48a4d46365257d22e2b2d13d80a1257c9e93e97c9ca2a349ea5e99a6c8da5a84d46932304b53662a8b3351d01556a7115e88d5555b25b230,
  0x5498aa52316228d22b279995f4ccb391696a2b3d10962d6c829414b6e64151b9e84ab555144d264622a12b15406933d1558088acf5058d893cf515a4949aeccc,
  0x4fd414b3236aac56be3e4892cede8f10952e0a48d1b42482255129f105a494996aa29495513db1c245285e25ca53290145513499382ad5f9e95b154a51129257,
  0x29682c6caac5426b3d414d255c2425491af261d1c62d0e120f2632ac8aa3684c8c48acebe7f15a5182f94315a5a0a35
            ]) (by decide +kernel))
           )
          )
          (chk 8 5 2 2 5 15 (p512 [
  0x2a848a8c582896a5f0522a93a13234f90554cd49eb4596ff26a142699dd4318d2a1453b9a7153c8a51429520a3c87965cd4f95989ea92b311b0ee9ef9439feaf,
  0x5aa0cd45e992638b550aa62a52c64863d2d3d96cccaca7b1b8889aa5ebd0c39a31b4d515b9b1c9a8a9344d6555368b041a49a25e66a4bd529f9192318a790656,
  0xc91498ac8c48d7f6269e65cd6125547d0c58a9153ea84792ac7cad684a22a8d0c628f29eb2d0596c9c6a855cb4b55e9a225b1b4ccc525ac70259422956b2f4ee,
  0x9192358c651e49745cb43254a50d499187ed3e36a11560dec92ae2a4b68682a12c329e82ae4658a34147988a064f41933d919f34f8d9792927cd3e2a1152ce82,
  0x11517a3f636c91e49729e50d9258d2f2318a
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
private theorem m0_sub_6 : ClosedState 218 (0x80002001000208000000000000000000000, 0x2000000000000000000000005ffe000080800800000000000000000) :=
  (br 140
   (chk 9 3 2 2 4 16 (p512 [
  0x39072ce12a52f41cd7b113c90912e7d89a25265354ee35566a52a4934384bb547faf44b9075ec264224a5e9dcb314a5990e41d7b0917afd1fe52c4459a4d2aad,
  0x3d2a3245ca7a4b8974abf51d94acc928792561218291b245587d9969ec9cff948cb1dd012e51a957e859a94758e83ed4a2954125d2afd58a843557a354e22cc9,
  0xa098b137e855a5e533557a950bd6492e5c9aa0814bb549124c9f438d51962f52f09444f203e87a1c27d0ba2a4e879aa81528652e436a5a5e86ad9dfa970f24bc,
  0xb5562b928e424ee6590749d2512d21e1250f44cf51346c446a8d5838cb89c258a2acb9030511a2becc59eb2c9e9161dccb628459dd731f0b97dcbca18873ed72,
  0xd1648552588314c2814889f18a792c51a0ea6aa34a93884091a84b142962646bf512cb0fb55a260fa8fa5cab0fa8e99689c25aa18aa2c7cfb07755c4dfa1564b,
  0xd522ca9202791fe3ca2480901494f67d927424f27709f21d020f2d51c
   ]) (by decide +kernel))
   (br 89
    (chk 9 4 3 2 4 18 (p512 [
  0x4973257e8c93184fbec2f5025cc045ec4c633b9231aa514b94c62a8ea030b838d526afb26b1548c8acb49e95a66a3a899921aa4c97a64a034547513b7bf63e97,
  0x4848b14cd1f219e9ea0c6c62ca5921f6fd49492c544aab67da9f1b508813ed721dc4b265aa1921f87c8c56891c05aa1333d1aa439234ac04c297313064c9e8a9,
  0x3e64efb1fa7d9aa64c7c6494313948cd544fd4443c9427ca044a9947c837a7c56372d12a3ba22329fa2f49f3787715c0d8caada4e3631424a946522a3ca4e999,
  0x5c9926a8a7c6c668cb312967ec9c37ae5f70f0c9658bd7d9852f55b27f114851d426262828932c6297a6f44479484f918ac9a284c54ac543daa28458dfa53d3d,
  0x657e4e2949f3bc94938fe49492548cb318d852cf9a7a0f4920f250a592ab4195fb3d22b3144c97a7a5092a1e5898aa427c915484f93155b27948c55cbec5293e,
  0x5932a52f64e2172747c9f27b2f7e84ca2a654a858e4aabbf49e921a2a9f150fd8999a3cc46a62949527a3ba9f15444938c53368b39484c287ec9e7a90a233529,
  0x1214044047d2a6968b50419480d2d0e991014c848b16a61fa8ab143ec068a20299224a137a0462a4a122c5334fda0ca51b17a3343ea953d2f62a3349c8fa6
    ]) (by decide +kernel))
    (br 137
     (chk 8 4 2 2 5 18 (p512 [
  0x6b91560b97dda4f9505962aea525cc1404b93b87755e463e5231f27e9653bcf43f55694cd4b79965cc964e4951d908fb1dd4f968c52ac2b66b2319683cb612a1,
  0x2c7765a023fcb7a424c962cb202889017fa52ad7d9292b4ff1dd2e25b4f225569520266a3e1136753c7eac47eb2df63f50125c55871848b125cab7ea4a773ee4,
  0x54c850927a8087b54c9e461f452b14a29253159246bf52147462c265a4a4474faa53252ecb1521f296a12d54a4ee2f4772a44b57a54bfc92ca5f6194ff4bab42,
  0x1b4c12247d3fd070ee3e9417e83f1f34b2127ea44999e8711fb454a66a14afd4464a3e4fd2a452982889327c8fda9a04ff4a5f61ed5713d4d51a
     ]) (by decide +kernel))
     (br 143
      (chk 9 4 2 2 6 17 (p512 [
  0x71bcff1165e887268537fa52a51fe9489729a65f6216d519625dab151325e98a8e9fefd9692d2a47eca477508173e4a910e4b9aa9526620e733568a5c9de46ad,
  0xc4cd485f6335592c422cf4a7a7a9fc5466a6258cce46222c53552142c9e9fa454fd6a962d327aa296259eb7233bae480a0e5052f548fd4055f504298ee634a87,
  0xaacc14abf65ac523a57cd32becd04ab0d6114df683b14abb2e2a3155713553df691b34669631d12a66bfdfa224669f63d9dc41d9a4abfe02a10972a4956aad22,
  0x4c94beaeb1d7c659fe66c8e2a3252325ead90144495a0a46ab0d3a29921fb3d4bd1d6ab2c7c9926a8ca839fe53998ab3fc7d9ff3d4bc98b34529927d9965c440,
  0x866a04d54c52e951924a8671f4950ca66a24c17d8ff254cd9193d54cb1ab6be963cb8feab19a92ab60a25d19d56496a660a049fa4a659924d6b669957a1d0450,
  0xc97b551d3f4cd1a68ea52243016a87d1cd9b3122a1ff1547466bf5126acf42054a3f4d3242a93ec9421d0b668cd7e81629299cff2454afd6987910e45a34d391,
  0x3f
      ]) (by decide +kernel))
      (br 146
       (chk 8 4 2 2 4 15 (p512 [
  0x70975290e5e9de0ead0da5493e5c91b4a493d846199a8924eadb388aa02c514a3f637274c47ea02cd2b4ee3e458a028aae4648fd474f9a7ca596217294060ea1,
  0xf41888cb195fab90fdb3a9e3b8d51d5113f49987898b565a3e50110f292e646095244ef1b202889694b6364c652a50a0a5f4546cf9596ce997d89514a94bec9,
  0x8a99a889fa40a1e95058aa4815299a34d2a7d398c507925cfa6687925c654ac551d3e4b799a1f63afd94b2c58866a16d52c596354cd838d32acfb808334eea7a,
  0x33cb452a02489e43c99a14b3d2228955945586525308134e2b071f2246024b8ca34c9722cc9474fa4b52a0fd529f24cd1444a4ec943c974081928934e8aa5354,
  0x15c4391648b24
       ]) (by decide +kernel))
       (br 131
        (chk 8 5 3 3 4 14 (p512 [
  0xb1f49199a7b21c515f635646a52463daf4eead0953162a3159734d399e8c514a66a029522ca615a4a997154f5214e4f994858c557224266b2ca0a5b292e63aa1,
  0xf666848d54cd09a68cd31462c465a324bd2023ea7a9692a1025ca1c4fa558a2557a1f1ccef2307e138d53d88b19a993e5f6264d508d2e3e5091a6a51a6999188,
  0xff266cb22a9eb2682255f62543ba2275544204774a90e69866bfe2afb22284b265ac51331dd3f4752f109454b22a6636908184a2a3ed05aa4fae4a299a54898c,
  0xd310964c04a08fa29e97b4d33398c93edff310ea458988fad36a99a95145475aa7f8ff648409dc
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 18 (p512 [
  0x5ce28086f202574c8498dd4a15d2a3465144925a549104b39a94ef1b1f24c52a53cfd4cca55a3f47ea7c8a88b66ac27e88d4483f69e954853e2c2fd5894d72fb,
  0x55a2d9a454715889eaac4b53da6a6a80c6c3b827d4a8adb64f294abf54212b153f444a469924c254cd3b9211450ea511622ca614c256825297a14e033db3bfc1,
  0x9ea547f9563c8d31fd2b211960c902b1052956771fc2062a80b0cff4a869903154052d3cb145288d2643fa86658ee8b121a98718da062acd1499384692e77102,
  0x3457ea044a9164f68a3e85322a891950b08d9ea62992c59a2de64d15fa7313e459f23e4f297862a9421d49a78ee9393e58bf52a98ca5964f49890269a0230499,
  0x593b0419cc152952305226514a488919f2871e4e2182a0a228d1a6794aca4ee22c66852a7ca914a8b8ad9c7f9f28090144477222992c59a12a2550121d3d5299,
  0x71014994545d9d2a102ad92b151033511b110872553e4591a1228d02f55cb4798d82da7c8d325027108dc043c8baab4693e0fa8d16c34c96794a99c3ca5e1e49,
  0x2499204f212e528eed53150e505fac908d8a8c59a83d08c4f55b3c9dd4f6a844a04a90a98a9aa237fc8c449f224ca5668498ff1540480a2cf213eab156306525,
  0x1647d2b4c52822458a7e9728707d585323b95b2122a0faa52
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_7 : ClosedState 218 (0x100002001000208000000000000000000000, 0x2000000000000000000080005ffe000080800000000000000000000) :=
  (br 144
   (chk 9 5 2 2 6 16 (p512 [
  0x62b570b9a0a6684d1e6a3543c94221c957da666ac54a288d2f5f646e6701528ada5e5ec1c9ac065a51424d2e51d2a549475e869966612f54a9a9a46ad064aad,
  0x54a2051b12e7d903074052abd10727698d16121bc8f898bedfe3fdb147af418b54a38bd3ec95939019dcce2a1e43c9bc899f6971aa871aa0ff2e5f75d4cc7fd,
  0x49df699a4a6ac5596a524a4164e988a5aea7a1c46324a2060e46df6a51096a88123cd582a54fa96acc7d94393a3ea2aa655d478d8d51014b88920c1479408fb4,
  0xd72848cb58a851a4e43a94c6aa2d090b18aa464b9f43487f9aa8b46b2caea12368fa40a852b0512a609253062a4246d235331020e63b9429da2d3346c1420eff,
  0x46d28625d060e8fd349993327e2b3d0da469450df33153258aa124ab2c405721d4a922c182fb23ece9dc04548c1354754fc1c3488fd15165348f9db2c505274e,
  0x20f0926b3312523
   ]) (by decide +kernel))
   (chk 9 5 2 2 6 18 (p512 [
  0xf6b98fa5d3e32c5c9aa51e372f1729894784a2223c792aefb1aab943c3c889154b6ba2e49ea5f577d887cc51d514a2c6e831f15a5e898a1e9dc552d8fa5d6735,
  0xaf0128e89a3ebac447fa9a5753944465d351a3fd7b055488788aa0ac50deb98f8794d9dca09fe2033330cee4147722d97572128e8cb879fe20a6ab2d671dc659,
  0x23c47acd2efba9af412b47478671f6794163e1f6677f815d227906a9dd2b0128a478ff4bbed5a237471577da5e8f91e8711a52a54978ad43852a566610eff2e6,
  0xcf4294d58098a3ccbd5a47cb323a7fc14a38ee1667d339aa9521e16695a3d6c8e8ae2cc9b4164f25023ace4e7fc4ca68c38f8c344e5e18a59c7d0f23e5999eae,
  0x5139391347c9508f9e4652949593aae64a1f1b0814ab548e99ea3a0f051f61bcfb93a0a48d3b8fd15661ff0723c839fe41cf31309743d169528a6a87f93e0284,
  0x2bec40c56520f6fd649aaa50cba39674ee3e47e0f0508728305314c12a5aa32cc54f894a8a813554b1d0ae1e5050a58292a678f9158788ae1d1f08f3ed0248a5,
  0xcb0faa0a4b0747c8fa1e27845bf5aac907d6a8d556864b14ad126957eca43ec7d8f71b408a
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_8 : ClosedState 218 (0x2001000208000000000000000000000, 0x2000000000000000000180005ffe000080800000000000000000000) :=
  (br 146
   (br 144
    (chk 9 4 2 2 4 16 (p512 [
  0x4a68faa08da0d5531952d264c91168f27e3ed728390747c1427d6264c5501668fb528cd295478d95346ca533d5aa10a94a94a19a9519b0119a4a95288c4d72ab,
  0xcaa920e54c45a626aa69a46aa37590796aaa68da641e5aaa9973151731187945354698caa91aa310e647c448dbe68225f0728b4711f111f683be44ba0f0196ab,
  0xfb6686314c9b0690e952d519a69ada9a9532f0b341cfa9582ae4a697a8aa2226ca906593a0e994797259e3649c9711eaac1d010d5838a55362a6447980a54454,
  0x40489528811a6b1404892a454a1634ece2268ea51016a99b27a28d329a96c2426d2ecd11f150b12a5aa264b147c152acb2023ea1253498c55138794144488962,
  0x50f2a44144cc3e4e796a8bd3368a16c8f5145e92b0b1475ea6d2f07115a2953b386ac3cc983c4c878bbc7d0f43a8f1b0fa1967a9688725d9a27ccd589522b6d5,
  0x414cd19a3e68b270715e8bd4a87f52a043c87d1675e92b056a8a53552da28b0af5150c96a91f1f4bc046692a1f
    ]) (by decide +kernel))
    (br 154
     (chk 8 5 3 3 5 16 (p512 [
  0x4d724c9aa9f6596115664c4c47b2c8fa2644d56b988c9c99a5e8299e848d512a30d1d354b999c7ece10f1f4448f99664b544c4bd4758aab0d5369fa56ae64f01,
  0xfa9f335563ecb7c4c9e83d9a4a540889488a09231f3ed430515a598fbaec244fb351d6282a60a849ab131053f53efb5c88f2e4d54745c8a6fd10529932a91091,
  0x829114161e8faa4b365d1c42cfd1361ecd34c4917e966a3c7c4fa8f0f6584da04652e499c7c4d90f4fe525589f5cd9df69717a569f2164019a666a8439ab6361,
  0xb923a3259e4bc379f70f40b2c55a0a22659a1f054258a43c6292a66acc32ae4b6922a0ab5f64bc99c7d968719a7e95a6a931286828669529dc16369cc7d8a4cc,
  0x5650f1fa7ca121bc9f43e3643cc34fe523f50f55bec3f50935626
     ]) (by decide +kernel))
     (br 159
      (chk 9 7 4 4 5 20 (p512 [
  0xe466c5466c047d93d7ca1ece2f4cda3c7cb397a698c32f51e2f4aa97e2644c53d1ea927e8617b2f53515505f7276287b20a6122c07a4a8dac58fa26773ed72ab,
  0x49667d845986c5334ad478cd13e4d89f54c14b15c8829932751c3151d2b64ea3be44758a56aa6360ad336135118a69be5430ba5692aa994a8454843c4c7ca7a3,
  0xf90caa912ad3948b3a4e8499efb19b0f14d9390eaa99ef98dab43149b879f66790121e83a7ccf2023ec971bd3e67c9e0a1f6ad05d82b547da7d5258ae4629275,
  0xb5432da64bdf7451416aa0a3163a66ca46aa7e0e9b0c538a0244c83c551d4057a48df25487daa5093e445513475092ea44611a7014451e50c79283154751118a,
  0xe225024a62280ace0aa918a679960cec533e8e47c8299afb29e1be3e4440ec16267db1488b2e4e404d5324cb4b83bb149732e1e414cd192c520a12c93698b34b,
  0x628b6749cbd7d8264d36aa523b0c962a3e0e2267daf48fd346292a89b2df28e9132f45720622236c929469a5602102fb1a62371f939f67720ea1a2644a3c32a0,
  0x10953365ea88bd0c95ea44936284257a24ca56993e64b1464861d32c927c47a5e4eb3297516a8b591e9792e32bec889f2658cad3a295d4248aa1eb394c1c8999,
  0xa2bec4ba0b11599055bca09931f236fb34df327286658fb192888c94554114daa4451da29050bda0bee36b33e64e2544aaf44a992237274b60a50d2eb332e3f0,
  0xcb12910f13629964bc3c255053b9111f612a818288f88b149712f4359941324fb7c90569c7c44c7750e0a8a91b7d91388844e0a8ab149709cc15098d94d
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 18 (p512 [
  0x28bd0bdac9aaa2cb465b26923f6a65cc9c27d0524ccd324bda4c3d2e4254725c4bbec424fd82ae450e2a3edfa3f63b291277dc6c93882cb45d474fd40be542b3,
  0x652b30f50d2fb38bbc7df2871928f9132f61f472927c89b2b6266597327a986abe5094e5150d596a8620a64d24f919a80a2683cb6df1f12a12b072b5aa3ecc9a,
  0x2e5fa8dc3d1d2365c94b20e4f9732f7dc245cac24d94733d073f8bd1bcd5314892e65e3ed2a2f49921f291f71b0f2b948c16923ec879f2b1a0b1f0fb87cbc878,
  0x495b3c6e4e09b898a3c4d2fafa471f07ec4d15628facb1aa8aa53072b6bba0e0f9a29735f23f411728dd364e2f493bf51f41e5efb172949292e4f264864ca527,
  0xe89887a5df7531a649df680c6d5abd1369692d58443c6e3e67840cbd1f22b2946df651ca3a5b1f41e0a2f4992b4950bd808a540592d520223df7452762f5f651,
  0x7bf5113e47ea168899d050bf13a38a0a028dbec4aa7b1f28a8d87ea563f492864dd4c44aa713939052a449a2264a8282a3e0e1236aa5c0d3488e2d583a1f4925,
  0xec58513138ef53105558de5151b7da0e9f13d64926354954fa6d8b2725e8f8ae49d678d90749d1e26cfb46d01283079691f3552f91ab4254c941482a3a798f89,
  0x24c469c151525d2a152a58093127680ccc37a2698a3b1f3f58a1f69751c4fa0a9694b0733d432f0a58288fa3d492828991e8fad68390734e5e25f0747cef675,
  0x67a5442d4b0123a0dad3414c927688cf6663243ba8f155bc6496751e9b1b0c9b39f682ccc47c1e3ec522a8d9f64a51ba38fd2952e42499a0a9cca60e44d9ea11,
  0x20411c59414976a8a94b63e8a9fa
      ]) (by decide +kernel))
     )
    )
   )
   (br 86
    (br 144
     (chk 9 5 2 2 5 17 (p512 [
  0x50ee4b9533e50732eab331f6698ff2e545aa8d3a4d047f99e52a862a3551b08f4bb34284ff52a8a9ac065a1f71533421d0743cd38a99a7320e8da3c54ae6231f,
  0x4a7cb348da0e41dff2f808266629e8d384b55453fd111fe889f2bda3cb42660e23df65097a12ad519a43bee022f4f917a529f23ed0f4c90f45a343ed7aa69f35,
  0x4a5a623a9933c6aaf4934d9949486a984a184a228f0874bd4b4b9f669ada3fc8f88a83458384b89fd0e1250c1d1d89869d151b4d422ca54d53b7fa36bd1073fd,
  0xae47dc6e46247073ec839dc4560ea93224c8971dd1a9511e8a9f679698cd46d4301136a291e9f9fe514971c57a3345499a5543bd0e12d54442f5a654bfc0c2bd,
  0xc45cf50f2e45497287c74cd83a2650452c74bd45647112362cf15335fe0f98acd4cd938cd9784c9267126c239163ea628d0cb93a268392e41d274dbfc3499e7d,
  0x851a9e9f2fb10f6a99b091aa4d6128e87fbee2a9912950e2a6aa3a7c9523e67a42693419187d9419491f1514b0950c4ca2941668bd33421dfe66a54b9ab8ff49,
  0xeca08aaca559535417dc568b071aa65953388994d84db2cb94b854c5484a82b91164ca13074682e66a94c3cff1fe7cd5c23cb0a8a998a99a4a54b277d85cc545,
  0x8f598a4b557a525314f52a534b5ca494c8ca13edf24fcb92827d966549727d1fe6aa2ca091a2a4cd22ca17fa6467955528add24a13ed33298a94329298a3b233,
  0x8a91533494a961e770954c94a3f88d3e43fea6a51fe949965991e998aa1c2833f3e4b32ab298aa1212b155e83fe2a669f29552c9c6a94a474cda88994d84bb54,
  0x14a7cb3405dfe5c89947c544259a
     ]) (by decide +kernel))
     (br 143
      (chk 8 3 2 2 4 16 (p512 [
  0xe43cde4c5073e62a354cd23afd948bd4a68a808b317449cc5404ee3ed0e733563621c45913809fabd7f8b32a43ed2abd3549798a898ff809ec3e5f66aa1d1f2d,
  0x36405f27fa950efb0ee9492f44c7da3df247552a11967da021aa9922cfd7ca9244c973fc872e62a4551d5268a43e7e26c770b93ba0ea920ef999c8c247079ea5,
  0x270f17a194730e62568a89af4a58d9354a4296366fb391e3e60e454455febd3e52e0ee5ec4c7cb34668f93f67a4b9389715259c5446bf48d9fe2351e7e99a992,
  0x293073f5112544c9ff0120297aa4838f916707314a497265848a82d523df241e233d3c9070c64bacc8f2e4a9438971aa8ac1d2a23c770ee93a345ca5e
      ]) (by decide +kernel))
      (chk 9 5 3 2 4 14 (p512 [
  0x50991a342664e4590922e46977c90f3ec43e631512e50d249e90f4b51a43d3d4c5234b83aa344ca84e612f4724c8d2851e7dbe41f6999f8a17caa454c465307,
  0xa646a3e1240449e1323454a159a1e354ff26c8a84cc54f297b4c7fbecd3c3c4b90e498a892f0f405aab32028887b17afb285fe34daaa92e67e4244593225b314,
  0x14a77166873c8a921c7c97a7746c3c4fdf64681f51ad51aa39a94ef231f2404b34c91a3ba845982f66afb479729793c4c969334b52a0fad35162a234991e4ff1,
  0x4b41647d46967294cf7d9730f3b9fe22afb51c46df6252fb354ee1f49947c3cff438cf2cc8f2e4ff4b84d91e3995c59a6a4d5f24d53f43a642cd0ea50a594972,
  0x6479730f262ff438652648f0718aa02bd17aa90fd4565247a020c2953f5015e8874bcbd54cd48a84cc55358da7a25652f993bec38996139165c8fd424a1252fb,
  0x62548f598cd50c9cff032c55112027ccbc9a9fa66c3e3633cbd254cd516ce0799689a8aa02ff11ef911eb34b91b23654973154b43f63685cbc599524a8c53f63,
  0x2f49732c872cc5e83bb4ccd1e4974d99
      ]) (by decide +kernel))
     )
    )
    (br 131
     (br 80
      (chk 7 5 3 3 4 13 (p512 [
  0xfd9659d25011164f891a7cb146ae4555011b64e61a560a3fd5d1728d1723fc8f93a16cd1f6a52862e9823354d34e73298a9414245060ab923c659729cca63b21,
  0x1462c7446a5a8ea7a817c8a9105475f259a12812e67f291f63245658a46c152d475f25ca3c829868092aff1f69691e5ca728f8b996ca9564ff13e334be173a8b,
  0x8ac153f0fe4a99a287053362a24ec0c
      ]) (by decide +kernel))
      (br 71
       (chk 7 3 2 2 4 14 (p512 [
  0x24057216c7928240be4a915245962b90bd4c8fab3828b34b471234d34b80e347205aa49be4a916254ae423926b31729787a545e89787ebd4a9313351225572fb,
  0x2a129e8ca4258a6687d2a5aa31652334c535448ca411d164cc145e932a49130f3c81d47ebd2021fc2c714bacc12e7d2a459921879528b6aae4619f294a3e8495,
  0x47499f43f0f2c3082b24faa922c6a88d1e4778498645be48
       ]) (by decide +kernel))
       (chk 9 6 3 3 5 15 (p512 [
  0xd9774a43e92f24ea2a7d1a66962fb2d62368741b6a0250ca909b0c51a66962fb14db6a3b41a489726c6095980c9c175f626d9b4909b7d9019399b1f99c1642b9,
  0xec4f941829f63b5bc102889fe6ac151a69aa4b19f899c8cb991a0fb4d635a709454456ba8ea7aa0c3c879627d8b11f64dc8c7dc3d1acd25e14d7fa8a9f334b37,
  0xa1f0910e7d42d2a976a85d3353d47511122713e4329aa2867925e0a12ecd27ea4c167a3e58a9521e7d8cd356928ea227ccc652b31161f6cd3562a43cfb8490f3,
  0xc50bd829f24b8c23ea1213697127455f682a567a25e021958a2027d07d2473d80a64a910222a22a7d82a660212742d3248517054252a7901e46d38a660226c91,
  0xb6f1117d9093ed364153e3f94112a89a032d1934d4750554bfc8aa3a88a5e43901444fa17b11195093e5f745109469a6528c322d0232c953e51d4450554ca67e,
  0x9c8d131a67dc9e8a23461a053124e84851234c1398c3409dc425aa40a6c2e891b551a549c65242460a6240ca63a131619160a6c322d528ea123b2829ea3e4163,
  0xa6969ab3d4a91519252846c8d0934cc93e952d51f2455f6356463565b4513325c8b6aa2a7f8cd84a56632110e80a0a49c8727d336190544d16848425392051a6,
  0x99a352d47c7da3f05216cd94be434d4a47c4f5aa8fd7509082a64a5a89528b19a84cce02515332648b3350f0c24bedaa68fbbe9160bafb5ae8b051ab090cd939,
  0x7fa54894750135482a3e1a70f2671f263234a923202b39237da0489a3a73a28
       ]) (by decide +kernel))
      )
     )
     (br 137
      (br 75
       (chk 6 4 2 1 3 12 (p512 [
  0xa111e405118f936cd4750f08f334a55152965be4b30cf658cb19e858e24d9967ca02cd909669513d4792637aa687a3ebd
       ]) (by decide +kernel))
       (br 147
        (chk 9 4 2 2 5 21 (p512 [
  0x63ec7d26afd54ae4648fb30d2928294c252a80a227c884acc849095cc3c3e68284c8c84aadaa10efb4244a5f64f612b312a47d538aa854a04aa3cae37bed7b21,
  0x5c2a592676287d65a6c5753d8295326ca79376727a9529e9e93681628571fc52932fb2bf01598fb30c829968d1f4679869554a842bb418289a9370528495679f,
  0x5ebec67a3447aad122f47ea5a46a0b4529e325671b29eab80aa45bc491e52a2f4cd98864b543ca3ca4c6e021e4c92cc7d3ec489526f20a8491a4a8412351e609,
  0x93d62ca64642437a1c29652fb87acc405924ca1e405558a8fb848a51aa94c2432912999a87f0ee339eccf9fb2c5989323c082c959d3d8a15cb33152a0e640986,
  0x52648da8afbaad06be4d4955954152420ad537c045291b515123269e415454a494c24f99e9442b29abed123b9921f7359e8c5a7d569608949bec4c90982b5482,
  0x153d9210584a94993792f4d53f3e40ce891dd3d9787fb1c6c4057a6693f4990e8f18a4c54b297d8a2a6a4d48dcc6c210282d15359ebec455f74f27a53d3d2889,
  0x504c33ec7d91f4f33a6aa733d1121564797cfb9f93fa984267a7dcfd531f74f2baf46294
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 15 (p512 [
  0xc9fe90b2d1225444952c532cb31fa7f8f9254b387dec90967431522a58a3e596598909670fa18ab85d1d1e2946a9161568b9a90f90966b93ec6a9664ab2cee87,
  0x28912544a9ab21658fd3250527a64d1c5c9f60f6c9354952e69e51e7b1f1f651d4f1264c994de3dc3d661c454ae46498a294921326f325025cacc3ec99255025,
  0x4c4274a9130f65882be521065458f6b31f27e9664a495225970fab8599f41e52a44c3e8e2bb051aa43d173504d9be0a50acc4261e8f84ac3d9b215c9dc7ca7a3,
  0x414aecfcaf993212f5fe599413fc314fda0b2c3e92a549fa8d93284c145caac6589347d6627c8ccf4706799e0a6691b809fa2944894254c05661ab3f1fa84a52,
  0x91590aa4389121bc99408b932c7da2499548a12647f598c92cd3654d2b1f1424c57a11b5ecf4a953d1e0f96aa5290a2d964fc84c857232c315f25ea428b2e536,
  0xb69f68d
        ]) (by decide +kernel))
       )
      )
      (br 143
       (br 144
        (chk 8 5 3 3 5 15 (p512 [
  0xbbec4b943014aacc438cd1169b1ab3da089b53511998ab444b111a4a88aa34cd4488d4dc15f609b575331169f468fb05136d580ae45252a9891e0ef1b35602bd,
  0x8e4392ea287dbfc8f8ad252a3fc8aa02d511e879aa96b366221e52a8a6ac544ac467acb0c980880b548928b0552901668329f680c15155084bc150f19a8290e4,
  0x9a2a45f1d866c1457d57153bd5c4154a6688aa0aab4a4ef271a66691e4152a94a5c224a91f2d546854bed453554a6692f0ff5299b5511654c54f90cf01508cd2,
  0x26a4db34829
        ]) (by decide +kernel))
        (br 89
         (chk 8 4 2 2 5 14 (p512 [
  0xc33882c9df68089b27ca50817d9727751c949293fc9d9a1417d8a69f4aa84264e27e8b912a47af4871fa997d8fb1aa7d9724dc9d2d08ad05aa5c87c4aa3e0297,
  0x2df28893b828338066f57d2343d97471116490f2f488b244d8be3c99226e02549be8210f0532d3205c4d9bc3ca7c4781fb39dc3e51b5291e4a8954c93e877dc9,
  0x5299afb0a52649631c3cf24b4fd14b0f252648a59a9411fe2a3360afb329114c4cd115a28cd8d972fb48c549330f10f1f79718d01528fb405336737a1c3c843a,
  0x3243349b40a5232bec1bd8a3ee028b19a414fb87d04225364c825a6df63e4fb0b94d9124fb34a98809f31b7dcbcef57262204cd23df64a646314b9081
         ]) (by decide +kernel))
         (br 94
          (chk 7 3 2 1 4 12 (p512 [
  0x45417d9fe1f6635751d2a20a7322a829dc8f3c99c7d8470ee7327e0253c7f85c3bc149b0c34ccee4d5417d937674a80ec95a4d9c9f4fc64c146a93647be67b27,
  0x1153e48ec14828c3185051e8a38451d6ce978f505559153e51a950c33e5318aa0a21e82d9d5b8e9e47d91e2951d1dd478284
          ]) (by decide +kernel))
          (br 159
           (chk 8 4 2 2 5 16 (p512 [
  0xd8284ac54a19f63ed29b99370554ae4448c57c8d50a57c953271373b0a29dc9b23d526aae4b7a6a54972a1828fb2645098a52aa4f918b2d4a8b7a3647b159b01,
  0x7a98846d9ceeab08b30d8a65a3d42f90baa38ce7d8c50ab52c55110c34ed4762c152a1ab31588222711ecee47d643b91e9543aa49e90f3ec958a9aa5048b3ed3,
  0xd52c226a343ed5671071558469de36890ce4386a9dd561dcf29526c4c68261d1c2eeab43a8e45a3c66855c55f682840982fb4ac9d8a32cfb18a8eca43bc6c82a,
  0x6690e659362770543d1db39054464ec5222659f73112a8aa3a65a233d11e4450f4552a19c
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 17 (p512 [
  0x49426aa5d3623410e82b0c8b5588b5491ac5061a4f054bc8b629f6a111ad51673b8d54b8a932d0f0104b24ea3b0c8b6292e25d96234cb4388291ac580a551ef9,
  0x7d99cf2c51f6246c5988c54eccea120a282c32de4563629e9f94bed8b2729e24649c6133822a83158d9dd8a6ac0432df6559aa80a5d2a11bb39921e5aac532c6,
  0x65a258a2343c912469dcb111a1c47da2c791fc89404ee659cc4ee0a938f23ec3725c3d9dd4a0de774687980a05423ec6aa1c43861414ee0ee8b3ed1a234c1354,
  0x4aaa48a91298a523ec2890e9f1fc296be9790e4f8d537a345f07b5591a809528b10e7d84456f4059afb10e9f469c43389f234e220aab2f85f2a49f2adf63eca9,
  0xc29a5e4efb18a1494069a96b1462a842037346ae60a0ba829dc9b32c7e8629dd0e21c7782d9c829974797838b2cc50c548c145cc445288f5c937010c33699ea1,
  0x34149b49e22c511a298c31bc99ae4ee2e471504991dd274dc047ea0a3f54520a33a024157265a1c61a5ece2843fd42a5314b3ccc143154a8f2284cb528471997,
  0x45a24995152935453112872666720a6ac9c97986458534de43ccc8b30e0a43cd
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 128
        (chk 9 4 2 2 5 17 (p512 [
  0xec2f5f664c26cf1b93acc4f60a668426873f4d4f9628fb1f6a95c9960d53ea6462a1c3eb344ca127d8994a9e42657a12a711f69b14cae97598c522c952f5fe8f,
  0x12315f6b920a5292a2949525cc940826477226168aa05f62e698cfd35a0d1482a9627296cbd41a4915254a59897352c52a83499e895294f95084be7e7c81b91b,
  0x93c84ff2f52e9b23619b1b2e45fe36c9286ae334d5b385359d2324646df6774247d91b64a1e5e20b3d26c4f49b3e92b5d03ba95930927a3b99632687410fa286,
  0x133829a67d8cd50c84339fe6a8cd6590533542424fb5c9051aa66c84bda1cfc54a5e630f27d88d285f21b5521a682a7cc93ee4229ed55e9de4e35440aba84895,
  0x934d0eff099c8ccf82a1221ccd8e8d53362a212ff3554b272de4265e4f5fe8b1453fe0aa9908d57cb2c45942389962e4fb979fe29ec51a63c92332e0b351aabd,
  0xcc6e4e27a9522dfea120a0fd4264e91a35119a9022c2449428d3364214d82b909eb543fd4a6aa1cc51423ec81314a59399e49d4597c147fa4ea99a87dcbd5708,
  0x46c8713e3e86546e727e88abe4ac9394a8f3352f4e253d83270f92a4ee13e90a54cd1f214ccf6f12d7
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 19 (p512 [
  0xfd4f4ca9514b319489918a9c8e24a8ee365cc9d663f482996335672747846e6b090c24092a13f15424fd38c9c97894c864ecb14a458fa4488121acc59a3cee87,
  0xc81332748ece891fe97845c8c3fe0acfb3833505329129593c84f96589ea9482a54325fab39f259e0b2f0cd408955c8c5294993791b3fc3c85a7a828a92449f0,
  0xcd598a52ad0526b091427715582897bf4a11fea59aa7c82be43f53eb39384168a8f12b0f5ea5c1052a3e84869a669fa895c8ca3e454cfc4d11154a42b9254e24,
  0xa82aa66a1128d33642ab13eb15cc9c33572284ee243053e45cb36660cdabc86462e44da7a48d3d84c14fd9784711a4d59a26d5750c85fe32c479967cb34fd878,
  0xbd651ad24695b6122860a20457136691263f9940a69f33a852b1b08aa37494f56d5e832af52a8f598a912a4dc84fd08d7e8fd82cd446943828f290c548a88922,
  0x522a8292141552224990677f94d3f3520a2053efd6584a9f3495552118a9ec55051224d93e1e47ea652a24c7713e3ba054b29131669429eada2622959b497e84,
  0x29424849fb1b3ba5479115b6c149e96f1e4534798ac6c5beda978f3296289548e0af90952e9320d59a9c9f282c847e8f93f52a90a0aa95081dc9f90a95093150,
  0x1c6cf494267e8294113e181a4cfe36183494f68b154e505149a5884a547948e7a82ca5f220b3f3e55246cb0c55294145862a5360a672a227e2aaa9c47cc266a1,
  0x8d9238abfc414cd8d911599964150b978e62848dd3ccb059bf4bd4463665cc61e4a484cbd2326a598fd94a4223428566629c4cb66c3ece77123848a0d9d0f8a8,
  0x46cff4f59ca9a0a90a172f292284b9
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_9 : ClosedState 218 (0x1100002001000200000000000000000000000, 0x2000000000000000000000005ffe000088800000000000000000000) :=
  (br 150
   (chk 7 3 2 2 4 13 (p512 [
  0x255b07a387dab47d1f69b4a8d525e6a8d587a5c9f33d6a25f0751c6ab1c6aa7d4ab324a9a93741c5288f83acd1f3fd7a6390714a4dc52b1e6a4ee4abd2d55b01,
  0x88b1324a53456acb16226a84515174bc31ce24ab2daa0974a97a7f95ba2c1c6596a68c5c6aa4ac7a68a5344fb9aab42b49ba6daa1376f65d7a2c426cc95e97b2,
  0x4ad34c14d483a9a8b99e9aad45293641cc91e49720e648f227d2e4d4a8653
   ]) (by decide +kernel))
   (br 86
    (chk 8 5 3 3 5 15 (p512 [
  0xaa514522b654d4839964a8955c907405374d28a8acf4d2a089b107a3a6a695057a5ec69c54cb17b4ba2e935893529a9a9a48490734c04a112e678598aac54b25,
  0x2d1e262ff1f4b963c544cc6d80897084afa924bd2783d35352669e90931cff8b90946957016a865bfcb912e4a90e598859629745bec839aa9dcccae8a126b1e2,
  0x7f92659becb51076a9667d4b88796ad50fa499aab11f6405fe3fc7fa4e0e3fcb93e855a34b189a5d1617a81bfc80a0f751fe2d5332a5aad30ff26d7a558fb58a,
  0x52745838b52ac5ccd62629709212b507d8bcf408d97a7652507d28f6134d20e37a6a59a9a4d6125ad1463cce02d51822828d284d30ff8390efb2d59e2e533156,
  0xe6679821f669506be33e670910e25c874a8cf4d8954992332c9507d1e96a9b28e8f0731e96a930ff1c4b19ba86988611c
    ]) (by decide +kernel))
    (br 89
     (chk 7 4 2 2 7 13 (p512 [
  0x3797c961247d824fc1c9aa2b0f4daf49291589a4e8289546c4aa8d7a17297aeb154246ac5d0f4145a905454d593a626d2f53e57d2f0fb91c150f067bac558ea5,
  0x1d0f1e5aa2e4c74260a951092e60e4a96213691c9e0a9f13e64927405aa354c133e0a6d13e09f93c1cd13f8c610922d1f07898fb324951944ba624c51626ea69,
  0x8f43c2c45c93658d0d0f8385892f0731e7ad509ec
     ]) (by decide +kernel))
     (br 94
      (chk 6 3 2 1 4 10 (p512 [
  0xa31e432a5425c8392a47a7c9b7fa14678a2a128fa1a2683c9423cfb1dc7f99e9b84a0a0f3091c4694c74226cff19e33e1e7f95ca0856be33e6735
      ]) (by decide +kernel))
      (br 82
       (chk 9 4 2 2 4 18 (p512 [
  0x11623047fa2df665a5c3ea6a46a7a32e762e6621fcd33064e9f2ac7da669788d4cd0f1f6838fb9945b1e2a29b0733c818b94f8812c52eb527665a2664c564aa1,
  0xd54d53e2358f3d8a9014ed09069a5e4e4fa766d92b2c838c925463a15f613f4d5ac4b99f274ecda49d09067658ee9ba0ec71feae909118c13592a9f468fb2e48,
  0x1229a952d44053b49e9a9aae4d50b94592a608c10c1abbed992d5336788b43c954b9051aa4d2553e22d8e8d2662e4338ee83a8ecf1aa9745841d9efb25d334a8,
  0x49527809b44f59e0ff4698ea3cd4d58a8d54d64b1313350d179e8da3fe9a19414c6127dfe951dd3b20e24837a2cb506f3ed16a896a80a1c9f7fa4e31e768d82a,
  0xf43eae4398e50d0593963157d84b404a288bcbd31a6b544f9377f865404c193c14338cab183a34a185a8ed25127a6c560e84cf433a621a632c9d318389aa2aff,
  0x13052f1509680b5493a8a1a5330ce81ae883d75430e4b52047fa2b013069a21562fb0a6d2450e4e998ef07829016ac7c4d8eeb6a664244393e4bbfd2710ac70c,
  0xcad589f34e4ea2c14204b14f8ee6388
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 17 (p512 [
  0xaa4e22ca924e45a730508b1e475b1a360e51483952abbfc34eda5ca7a468f327658814d4b150c54828e29a8439c479504fb3ea7a33d256887d4154265c269ab5,
  0x6b093467a4d425f5d5c936a3a82689f4659414d53922c755cb528d28e8f9234e5fe4e4fa61d14a39a33b2f647cfb7f86a4fab93c8cb3ed076999e584aba8c9c9,
  0xa589f8399e586a32720e69d14388ff2e497d8471b1c5433e0a64c9422ab936a8b35ae867a0f71494839074db2ca111a44e6a1994dbfccf2c697658b150c5464a,
  0x8988ba4a93ae5311724d6668ba3411e8b22a9f2557258cf596d50ea214814953e34562648839364fa14b3905116cbb1c551a54d470a38d5235cce4468cb36a14,
  0xe9a9988d2ac8aa8d1e2128d1b48fbfd361b53d08e456628f8ff24c8147a6c4b89ed152746884a2ea0a34c17f887d343e9168d4990591a7c36aa60e08b4da34ab,
  0x7cb168d147d28450a4e2154d588ff404c10cc751fea122d3eb911612633a54811fe8b4cd7249d429b08f4f96226c23cf2a09829f22d7250b0e0e8d13e1dca32a,
  0x735751ca5cdc23d5268946690c3505678fa469ca8e574c34066f45075285a265869a8c9c4bdf7096792310b271237f8b921d3ecb4dc659f68f638950a9459122,
  0x6910ac32c5a241d0913eff509f4429823ed562ac7d98629a6e4dae52e28f151ed3725c571b51e0f2c12a47d936344816091eb924e9ba8456d239ba4ecb1b53e2,
  0x192ae93615642b44d2ff1433c95d618ea4096229a6992e
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_10 : ClosedState 218 (0x100002001000200000000000000000000000, 0x2000000000000000001000005ffe000088800000000000000000000) :=
  (br 139
   (br 71
    (chk 9 4 2 2 5 19 (p512 [
  0x9ec622502899930916f96c460e192cb59cfb1fa7db0e1e162bd2d4425aa44dfab90951ac4d44cfb3aa1e42484c74fd5c8bd28d133e97d48ab43f58664a85fe97,
  0x1c912e5f6498fd42491648519ab09444932e428cb135612c93ee0e1aa7d90e7924e10287c752d2f61288ad53eb31466a8fd474d5588c33551a648fb5e93312d5,
  0x972c588a34fb23a849227fa860e4cd4d17a6294241cff5ac242c5275a97b113d90341c8b535092a4468de2928d84b14bd2851228431556519f650a25fa9f12a2,
  0x56251cd12051d3fd47090b130cd196c451a2b5f64b45e95292a8d9208e99309629f6c32c4ad50c1c266b930cff1729698b0920618a93172810c549902518487f,
  0xe89a6284aaca31036295251a26b93eccb0c561992a117a7ea02848bd45ab51244c44a84a924c3f93189aac6aac4f6ff109588d55c9015698a474d50bd7f9264b,
  0xad101569520de88ab57a4998650992892c4568b1344c52b51a7b1276287ea3
    ]) (by decide +kernel))
    (br 89
     (chk 8 4 2 1 4 13 (p512 [
  0x51f67e96237a78fb0fd40a229703f40e1288ad50e1aa3a92658ae45a98a3ecb6dadaa2d6fd58a04425aa6297b231017d901509095aa946597262ca4a7c464e9f,
  0xf08b24c418ea4a3f56241d923461f2f0fe18c43a267f8481ab6f3fc265a2b468a0e7f1aa6f6387f59cfb2ce98a3a84a1e1e972628ea124250f354fb13d29612b,
  0x52b55112850924cc913d1eca352d7c354b17e94f938fd425076490910952c4c3469f27509fc22c9349e7a222793250f0
     ]) (by decide +kernel))
     (br 79
      (chk 9 4 2 1 4 16 (p512 [
  0x898683ccd464c45c9863fcc35150e1acfb51bf67a10a285967dbf5622f4d54c503196315861f64bd9d72fd0c3272ff7e96aa14a8c532c35bfd3d18a68b0e5b1f,
  0x5a5484a52229222146e314505fa951e452ac5fe53c305fa8ecf462a032f9389193d25e4efd7d9012e44aa02c54960e4a4fb5aa8414a6b7ea6a3fc359f76340c8,
  0x80cbe4ecb1865c94d358ee988c52e501ad9273fcb52ceb94b85cbf64640d334f4a5a128096ac534453d8725838d51fe49d2e4f51afd0ea968ff3f67a3c92f116,
  0x1b86b26280b54fd06946b15fe204d51aa7118a89102a51aa52a5c849e4a19f698a3a6287fbf51d3169697a350e53cb11e4fb0c17ea628e98a3f4c584cf48e98a,
  0x9748cb17e8fd88ae47e90f122fd5ca245ca66688075519ad5b968fb5ab1461a9f258887d344628d1314873b8a68d18ab5848519acb914c973ed1307079358e2,
  0x12ec31563eaf4b512dad8fd91982c5
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0x9d4a5acbd964751116280a0e7d972ff8f95f4bc68bfc2130732c37a5b13528ff425631d19689a0f250a53fa3e7fad5424b5313fc358ee1dcfba5a5ecb4de1e97,
  0xec4960e7da5ebd0d6b54a87f3b8359f6ff14a294b54ce0e7dcbd725bc8712384bfd2f1077fa5e7ebecb3884c8c7fa0e892d52735c4c6a909979dd5a26a1a7094,
  0x7fc1cc9848a7bfc979bc7f1627dc8c52996891093f52952b14225fa404b165a0e162cb316131d0b1528a59187ea2c7ea4e7f808b129612ad50b1c7716a969863,
  0xa25f6222a8a4aa52c52f0af9fefd4cd2f43d4a1fa8d1e52a8b1fa3ca4d962e488a1e3cb2d019b83fd4ac51e4c9495018394f404b915121c8d62972891aacb102,
  0xd072b47e91acb3edaa9518a5ca5a25ac52e54a988fd43d271164049aadab4b18ce43ae4295272e5fb234c44394a48e220defd25aff4c434aa3275686721cc35c,
  0x681a243ed0752956112cb9e9672ae265188ea94d528d62b908f9f6ab688a543cb52acfb3551654ab41628d2acd643d093f4cb628cb41ca92c4ab2b4b53ee5a47,
  0x54c7b5291ac51a22a4d1359467d20e7d8454759
      ]) (by decide +kernel))
     )
    )
   )
   (br 89
    (br 79
     (chk 8 4 2 2 5 15 (p512 [
  0x75c90f2848125c5cb446f21ea8ac69ca5ab516a828de8f8e8fb2849741c6aa6a37c56623f501314b5162d116abea0668cf468c144056a829f6a51bca9c464f1f,
  0x8a5297293d4e230f101ab91d1432d48d1b9b93721c8da6260cf48e91d2f4c59bc247d96a9dc547d92d5a97a9787cd45aa0e2cf4f4ec3b9879dc3c8794f819a30,
  0xb0a5281ad50534543070d64292a4748724d2e294de1495aa048f2c4d52f44a962930f64897aa5849274c53b4bc6add47d97ac12932d8a8fd11d3c982aecf54b1,
  0x2c715475050432f4559ec0c2e4798eb444a8a5b56460871d4087d2f54b091714a6932d5a85a8fab92445c83c5aa0a2f5222f52f84c9c4bd6a6aa1d2e07c84c74,
  0x7d3448e8a53697a818aba6e969f448d113ea1da2b524a46e0232e0668a84fb24e52a2a43a0a68a06
     ]) (by decide +kernel))
     (br 75
      (chk 8 3 2 2 5 15 (p512 [
  0x288efd21283b54a4b250e24426d7a5aa045892a8f2e6230f13149d36195222c5724152db789b4ec5ca164b47864a1c792f48a8d52f672b112d938b15ca561f1f,
  0x88813ed7a6a99226ebd0915e902791aa6b2ca3ed225c9aab11aa3e9fa3f4bd3547e41cc6950815e9aa5c8d6b58484d5aab91723ea6c3ecb424df63ea462a0e44,
  0x7a10e48902a3c24c941448a0a354b58ad7e9228252c6ac9e1282d245eb465e1921f50525b1542491408b120491454c9414eb490fa58b451e4447f45607071024,
  0x4243ecfd93927478fd1a2b92465eafac44252ac91
      ]) (by decide +kernel))
      (br 71
       (chk 8 4 3 2 6 14 (p512 [
  0x581c1c4064e4145aa54fd26d72324fb489114163a0b6b522afb20698d1d1122ac983c7c6aa222b484a6ad57d895648795745ed24c90bda49a30917a64c460f0f,
  0x7bec2a5aa58909648ad3543248236884b5693277db1c2e4914252d68992404611aa5ea045ce2b4725a8a922c9416922e4c70c99392f51e1282d25f61d44daf4d,
  0x5a25456c2513226bd2231d5ac9c4a97a49ccb648c951c875acbc1e57a4a8bd648752125ca0b490aebd5a85cad5059a85a92b0532468cd6373710e19c878d909b,
  0x213130b568c6c1e57a4a8bd649
       ]) (by decide +kernel))
       (br 99
        (chk 9 5 3 3 5 17 (p512 [
  0xf3ecd122a649ab0921e629a33b9acb452926296221963da02a510aa3212296ba94a0679828b90a7b2e26a51030106b204b152c2422d4a4899f0510933a4d431d,
  0x5f3b236a88f265926255472782a84809013e9227d913222790e2a1879096486acbd292262954d8a9a280c9c2c65b528fd6ac269214d8a98aa514329444c9ae94,
  0x5895a2b6161017e95a8b4265ea508264a444588b2254a499027d15aa38a8931f43ed091972958a82fd4a88b0b997bf497a6f1b0fa3f52b090fe94a0e32cd141e,
  0x2950e22c6aa6b093f4caad20e494d514b0193893a7645a94910935892a4894a7d8286aa94951626a9f511879e48496214a7f43d4115c2960268cbdfa08b3ecfd,
  0x2839078992325938a514a256027d41e12c92ba5c9251276abec7b41482cbc87867bed0545905929b47da4a41502326627d528711f66a9f42a8d53ea15466f0a3,
  0x7f82962a50fe40a54a321e7ea4e414fd19d2a51a1c838fa7ea021f6fd0e27ecf443cfd7dd4d35899010812fa1ea8abafb20
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0x31d1027d96b17a8168a8e1fb374a441e2a80c9c2d553408bd3566e43d27a3c2484a53452526ac769217a2d66e8122b29ae85e9aaa3c246ac74889aa80c4e6b2d,
  0xab0941448af456c066f351525e94a28ca518471087aa51633a12b9146389956a2e4d5444112a0c05aa5c91649ad484a07053c8b52950508b26d4ab9509273f65,
  0x5cc145e92f4f69256c268e3f5051295a9fad109b212458ef01408cabd9bd4ca3889996a58a91b8294f6a86ac5488c6d5a1224d8af131ab315e85ec3c56d1e121,
  0x2926acde1327094c4c68a528787a3e404d12f4cb9418fa9f1b16b68868d9c5acbd41a4c24a28d1828c992d464e2a3271a33b1a331ab89e97a98bec346363464e,
  0x68e4950515b5d0d132e0a87943499bc2429ad1828a5246a3d054f8a8b93550510592b4549a8901414a084a68a067ed26362766aa0b030fa5c90e2b54287d255d,
  0xf68c4c5c892c1c5a942b99e8515290fa8e8dc54fda4843a8f033f6cf3b2365c9fa68cc43461e48c3e95a81b545a94ab9838929ab0724aa8aba2271b5e8d556d2,
  0x21cd15247dbf4508d520e859f6924bdfa889a34f21e43cf23394f506362da5ea2a5cc6d0f5468e4dca3c6d0
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 71
     (br 86
      (chk 9 4 2 2 5 19 (p512 [
  0xdc0c4692f0758c44689031dd133789a9ab014456a1a2377d91111d689126a98a8d0b187a4efb638d521249c79678f6d11fb037f877222b121258e2249c0e0e87,
  0xbd428bd8d9e425c8d24d7a55a8e7a31cad99e9398e83af4932ae261d4ab2f42f66aa9bfc7e93741dff3d17a63a0f134a86399e7fa5ad144c7f90f3fd2f5326e4,
  0x7eb448ec0dfeb11fe2f44f40c8197b071dd4640c3f5fe83b446a97b014a9093eca113727a06ff58a4c928ea5a8ab429378d8c72e4ff54d4611239af4ab24a5a8,
  0x91b27a06a922a83868af49e81a551a40ccf3d845a5d2740d56ff2267d8c752503679031ce0e3f45ca4efb18f1317a68c1c689098389bc1e1e471c9074dc4c497,
  0xa898e46f3552f0f0b98181ed22bd35613072127da26ab1a21a28a945611a2289f6144a934a44969a67d83b37917015e8791a27eac22128d93c8980af449d6735,
  0x1474743c8468e46928e6e35c242366e8f8849368d1ee6b0112f9a973130ea5368efb0de1a5277d84b18a688de7d0deb9468a38e4f6c72120de915e8f612
      ]) (by decide +kernel))
      (br 142
       (chk 8 3 2 2 7 17 (p512 [
  0x54c544df5022e47b41c3161265a268d1fa65c3c5ca85262c4c31e4972f622c7142425fe88a3e2128d26c912a44dd6ab9284cb67833da2b519ebd4b8a5b166335,
  0x494251ad1197037fa7c1c5627e8a20cafd4e42ac451a24c5063eff0ff68ac5070cf41ea2a3818ff41d7aa918a2a5aa196fd468a941497186a118a6a88d3552e3,
  0x988794b622d132d2f0f11225ab53546ac25058382e6070754d37888d11e4de0bd316129ca5ad11aa62c0c17ad13c99651b3c5ec3d265243da0e2ceb52864e59d,
  0xc443456a62a4e0f032225a8a324d37838971364ba6eb17f9375588920b0762af4688b94d8d15084dc0e222d57d6787e96ad140dfe8b18a688b3b45037f87ea0e,
  0xee93444b398a8896782c1c83ace2c44da34c5a9bfc499968f8518a696aadb44c582c7dfe354b1344c517262
       ]) (by decide +kernel))
       (br 137
        (chk 6 4 2 1 3 12 0x65aba8d4b446962263115c99649c1a4872052a41d2746ae4cb8288aa1daa414a962b1c234ff8aa0e3fd0754956bd (by decide +kernel))
        (chk 9 4 2 2 6 18 (p512 [
  0xf08d5cc44c91114698a344b984a4d8e4249e92a810b13ea4c468ea405aab502551a9f1e5099e88aa3546c52ce36b460634464b14369a3051a282a9281a354307,
  0x957e8fa809058f9f69abfc2cb09588ffad92d4d6630f5ea5c215494ecc309baa28d2f53e1ff4db3c9c515675257b2525253501a4cb5a2344c51395c98a2e5538,
  0x56eca809429c9277d997053558e16a3e84f4682c63e671f5fa9ab45fe32cd142426cb96898e8d111689728499695196d512d68ad61e2051124a9b2a6a32d4414,
  0x4883d9aa62912fd1aa62cb45c98a1aa6f4f9f43ed33829aa22a9f62a3444a86bd84b1c235052d65e8f8b53f64e47c82a865096a92b445ab2e063eca1324b2ac4,
  0xecb3ec888fdb3a6a3db453f0f22a828414fb4a942cf1eda22c5311bc6589f889628d0f650a2a32d371ed1a42c144560a8895146d1ac55c8409725098b050f2bd,
  0xb32c58a124fc0c40ea2499364a8fd27cb133d359896332cf6d143bfc6a87925422d62cb819f62557a26e65bf5351eda22067749c819678aa544266e8aa1c44a4,
  0x514245096a4fd353181b2c68bee4e4d4445fad117a889a26d152a490528b4d42531819094b66a19d3565a028900f32782d4c8b6889b5eb3e6e424848b554b14f,
  0xa22c57afb17222df6518659a29b3ecfe3ecd11ec9e2f47ea0a98a5ed12769781916c27a06ab3263ec526a40e7a9db2cce0dd01504b510182a62d113168ae4989,
  0x34e86414688d17ea2a80ae4918fc0c13e874dc755c9a2969861375ca128d1b60a425032a5ab350f2205351bc9f20282a6c7ec251a5aaf498867133a9a1c589c5,
  0x4f9095a89536c152d3f4a29051ec655049b7e96a5349b84a345464e85a12489472455f
        ]) (by decide +kernel))
       )
      )
     )
     (br 75
      (br 143
       (chk 8 3 1 1 4 14 (p512 [
  0xf7f8ff2452d1de6e558cf3fcb3a7a558c47fa243559e7fa7a3fe2b2356af43e9aa344559a3314eca99fa68a229f20e68af4a9c767a222d110a56922bd42d630f,
  0x2a42bf45690aa35893349c82ac52d5a86b55b4445a024047db0c99cee6a5cd2724eb9a04a3688c1254fb1f696cd5037f9053fd0383a7c9196aa982547d22c152,
  0xa323a988b593b2cc31dc4f5318aa3b073fc5090513d8eab435a8ca167a0e1113fd
       ]) (by decide +kernel))
       (br 135
        (chk 8 4 3 2 4 14 (p512 [
  0x756937658cb8e92d2b4a12d28b3049a95b09688b52ac771f49b9a27dab57b1323a50962475111d484a2296ac55a5a91130c50d730732e060b144da2ff2057a9b,
  0x44930879ea962bc44c597a63c555a15ac718e56a4f1550c1c52992345499da4e575359783555b09207153c94316a6acd4849aa27da281c9d2acb0b97e8312c50,
  0x24639159a93522aad3452f7f8fd2d47fab46898eb984860a5298b4463ae64e950a52b5623c8714a8fd6884aad4ad9aa84848855e903253151a284ad4d55c8c73,
  0x5a9f4424a5639a2b921223847345fe5eab431d2d2d5a2544d15cc9c638ff2f52756a
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 17 (p512 [
  0x3d8e0ee2fa4a7db1cab5ec9c9697a68bfc7e8a2c245e98ecf41e86182bd234a5809372ac63c45072945abfe5a9502725a8ac1e5e3447d96b2d10f157fa2e26ad,
  0x248b18e344bda49ac9192363a0e68aa6fb1fa40436bed7a83a6d037f8474ca5e98ecf17a26b6f63c250718f152a65bd0714b2f638c79492f55cb48387ecbd153,
  0x2fa94fb639091234954a222c7488d54dd7c5e923639aa31cd180a2b2f8390314ac7292244d5296be2f46ac8c65a965f07094b44c640d2f83a6c63bee4e344ced,
  0x863a949136c1458a0a52bf493a0e898406c684cf47d829faff4a8ff0ea4db450709f839ff035aa84848cb1fa92cbc88bed724b6520b16a9a29b5ea064dc2365e,
  0x5074d893b3c0d68d5c8e284b456acb2261f4c33fd8e938ff32c379f67f91d3c8378d63ca7d2f65b1c83879658c7829630352865c0cc719e7d8c6838a340cd13e,
  0x720ac720b074692f41c40e4663a23274a9092345c98248d039bbf440b550e4dd224ec405074dc4264e83a553e20a30a365ec724e63845a367a83c0d4a11a474c,
  0xbc95116608a31c64681147291f644dfa26efd5897aff4d8b93fc3fd093e9055c97c6b0ff41c7fc9e0a1f65afb19e2232d3e972939ff1315393a069b5ab449792,
  0xfe0fd2faa2b3c152d2f64e1dc0728c978a34964e950772c66e7f9054faf60e414bd1bc7f252cf0da4690a1dc67a5475215fa838815eac44aaac4c52a3ebfe261,
  0x3fc7f8e249d0ac70a33e88b5448ec2484a2b495281aa479ed0d3181c1c9b1fa7f9151e50a1fe8538c4c10f099782fcbd
        ]) (by decide +kernel))
       )
      )
      (br 154
       (chk 9 4 2 2 7 15 (p512 [
  0xe53f0f0358ff4f926a55082974f7fa2d1a22684a960b2f6590910550af234686cf14784cc4b7c8c878ad475058490f4264a49509474a7c3c84cb53e6ab2e6ec7,
  0x5a62ade15b01979a32d2e2314ad2e4c3458a3abb311aacf849270f8983eca1bdd3c33a0684c8d47212629aa829a33b0446866acf49544d4a23aa54986a92b3d1,
  0x4054a872accf0d54b5011fdfe21d734b2126aa033d28d5a4bc1ae9e97a2d4715d525630a1a96c66b97c242b4be17c5c9b59e234bd414c3346ce314d197c6c455,
  0xa1f1f0a18488b1730947d8a505098290f6ab2e6e9f19ea38b2a1e43d234a8914251143d2344bfd8a4cc9ea5a59d1a91bfc62c3d42296a50714f90f1c4d68d5c8,
  0x23ba0b334543ee2b1f0c53463e11c6b1f65aa6c0d68d7d936b91f6d143bfc98860ae50e1aafb50c4da1e130fb39034b468b3c8499f0f2068dc144b51d2e59e81,
  0xb21221251a360a4748192b44415363baf468c045e9962f4b52851f68cb66ecf08fb15365059668882b2c62ad4d1438a34f491a3a98cbcd36794322b1f32e1e1a,
  0x1ba2c1421d235160aa7a03030ae80af4ba91d9e9453ed338294580b46ae15a11ab92b5f689c54a7ccc69a1280af426cb7d1d2f25ea2cce128fa721461ed1b391,
  0x74b518aa686a9ad1a8eae4ad212d12469b9ab0310e99a0a97877658ad8988753e0644c795e867054416d29ca5b49172a7a8665ccda210f154044c62b2f28c8d9,
  0x115575414
       ]) (by decide +kernel))
       (br 79
        (br 80
         (chk 8 3 2 1 5 14 (p512 [
  0x28fb4ddfb2963881505290ff65c16069521e838fd4c507475fe4d87f8550e5023cb2c2e59638a5419cfbbd80f7f95685638455053fd291031d52936cb2d606b1,
  0x5e4ce0e6705f7d996208f2856391f1024687f99d2752936cb81c143f43ea348182a1219ccb10220e97c54fd32c1fc14cea514a32cfb3fcce38a3432d4a214cb8,
  0xa550529818fd68862c0d6b3d18e40d6a8a9e411a42b05077f99e136cf41d02234851ecde26e93bfd0711a94ae291918811e4574da49817468f2a52369da6e67a,
  0x408ff575274a54acb3f43f58ad12d44756d57553658629fb4d4a5f62024263a
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 19 (p512 [
  0x55252f54c79116378d53cc0cd108b7f86b136a8aa72720f336895141c8b63c145c85cbfe0a4540b48c71638808e28b81a1c43df649c60bf50f4b5a281a551acb,
  0x5ad120e80c0c7e90781ace5e8bd52c3d2b1f26e225164a87ea55a2344459a2b14be1e2546a9b4848b982b1cd13c8a0a1f031234be0a1e61ec70d131e0b37378c,
  0x9eacf0f10593a1e96c1da229a7d21e999371d1757fa0e3b86b1dc9b3387fa0f052d65e389052d67a8d20e8096282c0d723ed0708148e0a1fac148c7b7f92783a,
  0x6897a21c24cea2670512a671c4f2d1678d5088a6d8283a628497a26c7937b44b9083b167b03879dc5e9f651a0e4389b90e9b2631b263271222051a5ab3c42911,
  0x118aa4b047ea6f1d91891cf51d98b443048d34cb59bc0dfe314d545462ad4b12f60e1022347ea22956090a30662d118a3890a58c0e1e9b0955c82e4ea3c92a8d,
  0x252ad10c1829aa19d1d29ae51a3148d0afd0d234dd6a988a62126b222b562cf4b181c1c0812b88e4389538a35a256c48d248e869b166e7d8fd17a2d4792fa147,
  0xff829fa67c8c91cc5a28707d8282f52b056885ca6624a88d8c790389ccfa62c25392230f8e91d5e8935765ad15a86b214516024153911135a8c713e8812ceff4,
  0xde2e4d1a7c8c7f90a688e25cc3c524b9638ff6882ad5d628f2c71027fa0a63b44be1a2c52e4628fe4a9a218a85414792acbec791c9c628ce212c52f87102164e,
  0xab29eb93444a91b2fa
         ]) (by decide +kernel))
        )
        (br 99
         (br 80
          (chk 9 3 2 2 4 16 (p512 [
  0xd07937a9596930ab4c4897e8628b14159629efd43e268b2ac1146d33a4d4a17313344266a5658ee839470518b09468a51fe3ec4c3fd6246c2444d1655c055b1d,
  0xd620f1356a34fa1f4295137ea0a2962a551628294b0915a68909658ee7dd4c468e35d39822ab462a34c90aa68c15227f17233c7f1b43694e0e1bd463888d172f,
  0x9543d1a4a5059787fc1d2345456aba5f0be6758b2c92a123fc41cd68d42df62ba452526d56858aa6aebed0a48d093fc63212114892554942df680a9482b247d8,
  0x682b11fac93145295b298985352952c5494b160e8b11a11aff588956488d678d11a3130ef2f4dd563fc918deb7c4d372670722a235f69b93383a1517051fe3fc,
  0x1f68d1924686f7d912fd31422612988c329452a5246cf461ac64e3148d345fe3444a9f656ac4c9294c514a56ca626ab14a5ca2a98858a95fe1ad9e3f492a2a3f
          ]) (by decide +kernel))
          (br 101
           (chk 7 3 2 1 6 17 (p512 [
  0x432a2a46a3a43c3fcf2476266f17c1162fbedfe9ba5e8752a44488cea911a809521dc7917252a3458c3eaa22a8da1905454911e48e98a3fc6f4687987a96ba93,
  0x2c244a48ed55310469acde328f2a4ab4897f95f9b884a67059787fd353704e20d261e8b0ff4381fcce3465a87468f225e878ca3ca946354954dfe3fa1eb145a5,
  0x1e6033382cbcfb25a91a4eff24e4bc798
           ]) (by decide +kernel))
           (br 155
            (chk 6 3 1 1 3 9 (p512 [
  0xf98b14878fd9899eb92aea799e53cd133cbf23262688a5444689dd1a2acc51ab098795749c5f91ab499a1e56a92818a52a5491ab0318a8190282a226b4699307,
  0x235052122152
            ]) (by decide +kernel))
            (chk 9 3 2 2 6 20 (p512 [
  0xd0675286514a5f43bed722e55f19e42ea61f6872ad458990921e7da2a8b4060ea51257da3a44d56254b91fd1346c44938939168a92784d7493d24ee2fc8d5b43,
  0x114682fa92a587c1d16ad1452151a28f3148df620e49df67f22681c3c44e9e10b134261eab087c4d56a914aa788d83cbd8a3148a94a205113589ca2242a960e8,
  0xe244688ee8d404455fe938da08d8dbfd0ba9bec424954544ac0c8ad251b073f8a2cb4d15749494d8492da7a630f0989adf64686b97a1f130fe3ec771fc52c55,
  0x14a4aaea2b86f35a1c7d9a2978919125f4be4e17c38bfd2f48aac488de3c86125549244d155c3c1f4d14250e278de296221f5090aefb2acd13ba36263fd113ee,
  0x23da94a98788b1167708b52a147108b4448552953070ce58867244952c47143bed1ab9131529231bdfe21f092624ccd15744498e1e6b439462e248ea35d938ff,
  0xb0772151b3111a59e4e878b142bedfa0be91c4d8ad10795299e2463ca94cf3b8a53160e292a52c432bf43fd4a6199e4892a294b135a1c415fe83a1658a2df60f,
  0x2a54a8ff156528612049b49109a0a22957d8ab28ca090255a724e692ae90a4c6226b89a34499523ecfa19efb1561e4d26d1f488a0e3d9468d4a84a8ee91a34a,
  0x8da5e9ce82aba4852bec519535062a989ac5190a95aec4d072668782aca554e36ff43c91a02ae90b277d9094044252d4954a6721455a1282a5ea3899e4518889,
  0xa13234b50fa494ba9bfca092a42880b5541a4c9c549fe558ab3ed2d4741ab015291651923151f655d6cd698894a5a595415be4efb4bd0f0c21acfb4088abf48a,
  0x1099188d
            ]) (by decide +kernel))
           )
          )
         )
         (chk 9 5 3 3 6 20 (p512 [
  0x9015a92d1e6229556865a263049124d2a92c9d1b29ab513689858c955a408b15ac24948b95290756851c7d432e60a524cb2e483c25018e858a530792c0d42cf,
  0x261a26f0c69ba0e6b51883a8ca53ec893caf47f94a234cb588659a254a34b543926518529528d2d42fa8e3f030306828d68a06949a63ee2a3c85eb445e9f7258,
  0x8ca8d4454654929212654891328d271d049d163a7d9094456b2d147251fe839a20eed31bc495a6910e63ba5e8d359470ee1dd228d8988d28707344fe1a2773ed,
  0x3c8d0f41d969545c7c49d0735a8e0647d070e2618fe8982fc4d3747d4695037a35469b07d82a445aa4c3f936775e832d011fe87292a9cdd1b414442127546894,
  0x30d54b431533123ad114f458792c5053fc19c4935a8698a1d4a19c7f1314696a23a1d2acb172688b92551b54883ccc6f2d54a21d07404658cb82aa482a0e808a,
  0x2741468fd29aa9c6d11828fd4465a2e64aa918238a0296a6c469e52a12643a3eb53f482a6c1f48d82a5a9296a95518b12a429a2c93116549623b9278b16224ed,
  0xac56c0d56d10877f9025c9131f63d8ee755492626e6f24cb12a29b24e8d9624dd3445b060a5341ac87495727fa2c935a8873fc32d1b18471205fa5aa5a8d1941,
  0x2d5091626aa2c51d165aa9456a445696a246368f6b1294d545a540e2fd2d536215260daa4c152a4255a49e0e1455d6828ebf66222c82bed1f1
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_11 : ClosedState 218 (0x20002001000200000000000000000000000, 0x2000000000000000000100005ffe000088800000000000000000000) :=
  (br 75
   (br 139
    (chk 7 4 2 1 4 13 (p512 [
  0x5cb459902b51f284a5aa13f92517b2d096b516ab912d3f91a5aab51f070afa0e8d5447f669354c65a2acb94dc8f7e83c96a508e3353346696a4d57256a3602ff,
  0x633f56880b1636ab4d64a966162559fad12848e0f27ebec43ace6e7f2925e98610c7d2d85e932fb1fac9808c35c9968f08142e6ea197225aa1c265e424206be8,
  0x8d2f46595664cbc4b6168e97a7e86b27a873711c1
    ]) (by decide +kernel))
    (br 127
     (chk 8 4 2 2 5 15 (p512 [
  0xaa12460ce4149efd4fc4063b2168819dfa90b448a9a27e96aad4a84754a23b2d48cb556852c54b550c8461962d11591f523bda765e8b982c3c2c4c368bf5169b,
  0xb51a1625688735b45fa8b1073ed7a40a3c689162b51e4b47da825ac0433a0287b444de4263ae66a105ccaea60b45fa951157d9723443ed8e68cd4fe11663b45f,
  0x9a879fa14b353f58eb92f4688c72f47d98e68a466b0c78097e6a17dfaad055af4cd0d70f3f5a217cfd2f55a892025c9a2486221151ae4263a0eb90bd454d683a,
  0x2c5
     ]) (by decide +kernel))
     (br 69
      (chk 8 4 3 2 5 17 (p512 [
  0xa8ba3d932ad83a3c475fa41652294fd112c1408cb1927d30d1e1a2fd50d564843f52a428e2b111eab29572156d132c3ea049f9fa3e87d90ae42ada2bd1bd1b1f,
  0x8e7515a5c9bc5cb0d1a14c43b443bae5570f0995697a4bc477e8c9264c319497bf4e22ac349965c8a664a6c90b0c389fa619f61e1029b2c4712644d96a85ae43,
  0xb94d42e58e328fa6192afd172b538834ae48aa3a9b9f2a50e294ac4c92f536424bd294919a2658e48e9f25e8757e8fa9b0d15a982714089b2d4b90d15cd7c329,
  0x14ab92791d2f5370bd4d98e85c142349b96a4b090b931d2d9fc565f071a25e9431f4472b45290e34beccb6397921cb3344c35c8ad32cb318652ae45ecdd2a2c4,
  0x569430111c89166569c4d132c2b4a12e6168297a528ad469bc2b4ae324c3294b93b996264689665c9dccb15a8d14a6b37cbc4de164d9966890b485091a281
      ]) (by decide +kernel))
      (br 131
       (chk 8 3 2 2 5 15 (p512 [
  0xf4a9a224a82a3a8ac3d6249484a16c752ae44092d43c38a8284b24fa588c212c755a87d4c87f212879f49b26e5ad1c5eb625ac455a11a9521e30e0a56ac5728f,
  0x6f0b10a3e94a8aa358ead0c94a9232943f6392f3b851a34424fe87b34b56886892564b34b526566243093443e52184a949792f43cf24bcb384a655b2904dc3d2,
  0x1c9d99a2644991ad132e0a2d602142a1b442f5052ba1eb3059e8ebe97986774094330d7320a5ea3b5d63cdc4257a66a3a50c3f1625e925474f94565e7f13292a,
  0x1272465ad0c90b2c0aebd21c932d4fe4cacc2d5a2599f42c4b33fb4e11aa524648c9382b4442c7f66ace5e20ad1284b387b
       ]) (by decide +kernel))
       (br 77
        (chk 8 6 3 3 4 13 (p512 [
  0xb13d0230479283092824250527b44b35c8d10963794ab91964e4cb37cdcee1f35120a8eb0465a2b2d1234097309948b91f4c32b8ad0aeb11e48d30ccb2e51f0f,
  0x46427c8fb1968119668ca468ae6de4f1025e895344529e48eb064232cad23e5a42ccb1a27cd26124dcbd1a265a0468ae48fb19dc16e12658b34e5230b3a9becc,
  0xcb2b482a3a7e89540b44568fb4b52a68c84424608f284a05a23ecc32f4d1908cd7c8ad2f51e20432d02f926ebd17ad11093eda2b909cfc2e4ad6885cab4cb3
        ]) (by decide +kernel))
        (br 135
         (chk 9 4 2 2 5 15 (p512 [
  0x2474fd26a52b1c7ea2a950c78a9facb12a5e94d5a5d52d26a82ae49115656bec499bc06a94529f4b2a46346be244b1294fb59693093b88a8ad63ae4f932d1e8d,
  0x1065a94ad2c612254ad212b16890959915425291824a612d119ab338ae43596a1a4c114c60bed2a3e8c76589199705474fd2c4588e242996c71439f98284a557,
  0x659a27ca3b295687715b3f149598ef0913566a3a8a9e48ab050a2accf32440861d0c7d84855a065afd1297c962ad4a84cacc9f899598cb162d12cd2b094756a7,
  0x2cca995e522cc2c5a265a5465966890f25994aa1408448be3bb455649d372cccb479fc31d42102b12ada2658991d4b113258cbd5b246174531ddf6ab1628ecdc,
  0xa91997431f52b092462389baccd17d8b365b045297a3455a5052f598bd17a59b44c9284a52b6a6166952946898e598fb43ab66b2d0a6295f64999620a58b44f9,
  0xd1174891a2c732c68b3a63cdc65a3c2c566558cb56865b1cd13e8d132c47448ada5ec72046891d420b
         ]) (by decide +kernel))
         (br 99
          (chk 9 5 2 2 5 19 (p512 [
  0x4282aee7fb1aaf3797cb46687d1323a9fcfd5690b1fc1fd9a7ed24389b461a654230c37ab4b307f56a66021497dac4c31fb055c8772b4c94b4a346844b35968f,
  0xfc56b3e4e1c47f1664167e6796f7eb44415f68e9a27ea845e9fa4d49ac255d8091d68ab456a0a52b2e6e112d132cb315a5985c59871246ad68996771a2359963,
  0x862f5554550923b0120256a844a905468e2d19a8ad2a6d115acb2cc3442fa854932c509a2996683faccd12360a5e9492f468a132526aa9c54378daa4a4a4d56c,
  0x9fa5d612779193d648265432f4fe414b348c52b2edf094e66f2f05f1f6849dd5a4851d4150122542334471fd66594c919a5ec44594b13f8866791b231a261c76,
  0x668a3d0ea32b064930d9a4692a2b54a2533d0ba65c1432e0b2524735b797a67c9c4755a5ec84f27f0316882151a7eae44cb443f91acb828b10decb0dc68a4a3f,
  0xb3f05d82a428e80bdf665ab5052ce2a5e8531dc4a94a56912a12cc4a95ad108a9754a285325ec04494438df3f56b2e1233d3d51d2948c67a7f05123252f43062,
  0xb63a3ec4497c8e196f9243112873522236a03371625599f233246786f4c8da1bd2526b15919114066ead3885291556becd10ba51c14658689accb3e8cb499bd1,
  0x3f49aa86a59dc23491dbe12234bd47643371724a94327202a48cd37972678bd16118aeec395664c5545988bd336422
          ]) (by decide +kernel))
          (chk 7 4 2 1 5 13 (p512 [
  0x5973270b92991d3710930e425e9fcfd13a3c5ea427e8953e6523ecfd2351e4dd7211a7eb44469fab9172688d1969fa955885ea52ad2e54a1f29515ad12e54277,
  0xa1ac9e8d2127d9c5a2b91f211c5b15cfe5c967484f951c415a2a39f34b27ca47e8d12847f09c719f8d12783891a909f2b5294fd65a045e9f2242fb32cfe4fc6,
  0xfafb16211b054d4a67e9094153f65b4421da290a54808fb858b12
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 71
    (br 139
     (chk 7 6 3 3 4 15 (p512 [
  0x32b462c251d968a94b509084cb66e6a9f292b1501648ad19b094952d50c1cab0ad9fada5e8c518a45cf456c1c5ecc65a2a454ae45aa843c91654ab6024d5faff,
  0xc8912c4b95187ea22b34a97a4043eaf4b1166449f2908873f4652c47d2da647ca355afb212369fa7c8cd2c55a24d8aa109380a22355723555a296a0cf61230cb,
  0x3eb54cd1257e9013e48d4c99a5
     ]) (by decide +kernel))
     (br 131
      (chk 8 4 2 2 5 17 (p512 [
  0x22a4c756a845882e912b38a8b3544b926ca893662d1c5ca061e0969930cf92f4b116654972810ad2cd325e9631115aff5a8c7314a93e4aca1e588f67fab5428b,
  0x2ab126ca987ae4848998892627f0154511087215489909e874a9297c859a43473e490a127cad41c83e96b214dd268d87ab43358e5488d21e2061261b1c5aaa57,
  0x6a1aa649f43e515414b56497a9b0f213b3cb550e5a8891f4f6990fa1856aa90fa24c7f1ecf242521414f95aa561eb327e8a8a946854a42b311554b54c35a8469,
  0x60a7d28ec8887a1915416925c509908c548a659249c953147506292f8096d261f8673aa6c5195226cea499f4138fa549264c9ec7ca4e5766e49d3768d2a97a1d,
  0x3e43e9870528294ad48e90f2f47d3fcf96498ea91622464a08e43915aca8e88d95323e4488c51ba430925a53e122c33f4a62252
      ]) (by decide +kernel))
      (br 127
       (chk 7 3 2 2 4 11 (p512 [
  0x75e865a22952f4ad90d1c809f63885aa023ea25213ec6a95a354b12256a64a6c3156a649fb7b54a1c909fa8787d8cf8f32e7e4d5112b4829fa7d95aa92f68e8b,
  0x6d12d5497a472436343c4059a6a8ad11d7a48496c151154cfc4d98a56899278fd5749b2b6a615d1b4c4ad4467e1154c58a5
       ]) (by decide +kernel))
       (br 99
        (chk 9 5 3 2 6 20 (p512 [
  0x68e65c996a1369150caa1628d53f46abe485a6a37c55110871be1ec52e55a8d0a91e43fcf60a5689ac3d0540467ae49130d4231443e6a88a64b921e7d30d1b1d,
  0xfa659733d828449f2991b4cf40491568f92251511597b358aa11127e8fd5c996285f2306b93e60a0cd50cfccf1f6b927f0f8a8650ca50b2ca94c8b90aa455056,
  0xee4f52a265122547eaa4713e87d254772a602c90fe3885f659720ee711f67f8aa022c487c544ca2458ae4cb3e5fa27e7cc94772e4cb102939727e99632d2b611,
  0xacc598a337b167a42c549bcc55cc14629f620a7c9e47d8fad54c87c9e4255f65cc9cfd5889517a58bf47c884a1cbd629e55a1f43e4fd6a97a314b9829bd530f0,
  0x67f4c91b0a2530f41277cc54fd438fa66dc55b0872f64e264fe790394c97a6536ab43a9023c98658ae42c4a93b92a22a952a50124ebf9dd962a58a4544c88e3f,
  0xe3c887ba8a32a49121c669e46a9be921aaa93683292a1e4fad54cacc1e46f5e84ac2cfd43885cdca3c9f163e50b0a90e64e22e161cdfa6f12a1f552859fa6528,
  0x494951f23eaa44a8d
        ]) (by decide +kernel))
        (chk 8 5 2 2 4 16 (p512 [
  0x8efb2da6c22552935986f0ca3ca173f1fc888311748d2547f9b95d5a1bc37aa4955c9dc9390526c91548b912254c1480b352a2b4a930c91334b90f982a54eea1,
  0xd04db35f6414893793d5a87d222ad46c4450f1d15a6a8d52056a26e0a6f1153ed051da35522b4892cc2e902951419bbee42b912a3f49b4147d54a4246cd506e2,
  0x3ec953d5a89fd3c8924c9b428872a51a3ec415155a9fa648677c8fb90a1c4f5667d4ab2c7c9524bc952229792b0b50d0e10b26d7a5b286bd8d55dd479fa1df6a,
  0x82a6c8d8a926e7e4fe5e121238629ca6c3f67a95139b1a3632cc66e10e651529522a9ccc68e2a44d9223fcdca095248a1d12fb10e589522a60a3e4a921224ea9,
  0x4dd5316b091fa2f17a217273f47f2a682266128910942879
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 59
     (br 103
      (chk 9 4 2 2 5 16 (p512 [
  0x69f4389e52615c932442c5059ba522c49363b342050aa510a33828a947524d8e549f484b44294d15888566a34fe14a48c153726acd122d10cd7d8fa68a4d2aa1,
  0x863dacc2a4a582ae4d11fa4dab45694a174d154a35266f2862249185889334915692f1f54a21446a369b8f2ad079408decd10256a953607159902cd10463a944,
  0x6d5a659f53612ca91aa65a6c852446a8d52a51d7e936494fb85a1d4a1d4f92f465880ae4fb345523e5362e4da2e4a952a1c7b4686aaa4295f6828ca6381fa94,
  0xda256a5487a94fe1a2a914768a130f324f62b454a94cd2e4689f252c246894a7d1a22555a7d94a9b49a34688fb569962f4ad15a9120265c145eb244092265c3c,
  0x8919f6ad0fa689725d54884ae4a9528732a4ad115549743ea952a295921cc9b97216e473f0b9a3c6c688fa84c3c688d132cfd58a04c92953628e48986a920430,
  0x8fab3528ad13d0f049228c3091aa249f456be4d14d83ed5a9b3887c9a481344668fb5694a91224fe21eb92b4f914a7f4a81c5667c9a29b14a7f499e43f51587,
  0xc45d52a1c599527c8b31455515321208d5114f9368714d8a53555a9315249a0e5e893152818089124c9b3e90b4489b24a95294849fb371214aca596c927e1f63,
  0x2942955a428e2b30e6950e2429234d5470faa50ae7556a6c2b4d13f52a0e242ab5362
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 19 (p512 [
  0x11223e8fb22d4a2ad12ad46812d0a4aac47d89bbecfaa519a599a2294ce334e2510951f54a559d42ad9a52a04448fa5690a0aa8519df63460e8d14a38a4d427f,
  0x7295730f49852ae452b2c28a9156a2ca11723e94293142d137a341f8ae2052245845ab5563ecb31a2529565ea4c52a0a9115a953c84aac41f2ab2550758952d,
  0x299f4dea13261789e19c5d09ec31cda209e162f968cbc414b168972344b9848793ec3ccb438ad2e4d12ac5092a6482b486952aceb0f458529563a8d127cbc3e9,
  0xc7940a3a3f87858a8cb326e6187d0aefb87bf44d461bf5f6569c4689664dd5a4ac2cbe2e48092d24cc956cb38288940b34ad056c04aa238855ca947e8c92965e,
  0x287488d11216894aab3252a1bcab0ab7da54c90ab2b52a71458414f2b90b97e9f465972891729549c3c4a95a14afd49e4614aab0e2930e293852bf4ada887324,
  0x69a2a9052c9d5aaba7868ab4548a9658a959880a957305979bc1f4717d83ea94de838a907f0797a9e29e7da9512c91fa548a95c859bec792ad122943f15a6897,
  0x6f2f8588e2c45692aab2f4e27907dd24689b4b9156569c64e202658ad32caa55a9493414659a282a44b985828e2ad530c6ac14bd2ad522f42b64ea515a52a445,
  0xe480a9495162659674f13c4986b2245f4a82fa540d2351ac7238c04fb56aac55905344ab2b4951f74f2f8a3344952b4cb1a24a95a659549889e2da
      ]) (by decide +kernel))
     )
     (br 139
      (chk 9 4 2 2 5 20 (p512 [
  0x8c6495741244df091feab8b31626ba899753c4c962529fe294fb5155cce53cff45880b14cd3f64e404cd908689f4ff96891264b120e62cb496aad23849fd42c7,
  0x1354b19f86a962fd4a4f9a79fd6627e4f4fd809bd923f45494f15dfaff3e4918f94b4c93596614d2f06b559272747497cb69e3f52f4b66e6f20e294f92acc94,
  0x9a848b1535448bbb1445aef3d18b255285869e92962a57ea62fb14f888fd688a513c7dbf59690a132396911222a535428c8b7e9f34f1224aa02294b12d901459,
  0xbfdf683893b14b93fc3787f93d3c9f9fe126fd21cff46b2d079183c9227f08d529fac5254404bd90bec1fc32e9efd7dc8e6e224469514951d3f4ff448dac518a,
  0x4672e556648c965bf49b9ab0111234522368c54686d4a8a30bc15a51a64ab6697b210872acfd93d3c4f24a58c6898a19b3d4d6033f3f64e3346b346427f1019a,
  0x15a32cfb62cb44b
      ]) (by decide +kernel))
      (br 80
       (br 99
        (br 142
         (chk 7 4 2 1 4 11 (p512 [
  0x5054d2e9307828529129980883d252959462cc452c055a2474f2b4599170f4bdfb2d0be5b4c596a369e9212a4c546e0224698b45410b4d255d52a6a91d3dfb37,
  0x9a42252cb41d270f122448cd2958a4160243d050f28791243d16c515b012faacb79660cb9abfd2f7e9054bca4a82ff8a8a09fca990c8c2647d22d964e4995997,
  0x12f2971b115a5cf449a970711a5
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 17 (p512 [
  0x3d2a52a4c41cd124ccf8289952855569d4fa22a334da7cb2c6783f1443fcce9bd25f665851628a9369ac3f4d1359968922a91926909f24548b3e4d684c1d1a7f,
  0x868b254fd15a22b2384a0212783d5501272cd8285f7ea644550109b94e8e67bec96a51322654a0be99295fa5107965882c2d01529bc4151526596127829fb373,
  0x4a69eff5289894a56bfc98a4a97833533054065a25e8396d0b8a9f24b64e551024990726b4f256822c4933294a29f2741e2b09398569157fa948a9d48dc15222,
  0xa0f1522b219482d97d295e4fb50c68aac9c9124cb3e6a08550e7e6797c84a8694cdc4d62a7ed3c20b2f3e4d62fb14c9a130119e3098a4ca024282597c6b56c1c,
  0x2991921944742d4ab337a4c7f996689f608b151949ca142662a7e85542d056227ed12ac93a1468a6468a4a8a9ff0733e0a1326d0d120acd261b4852830949465,
  0x7957790dec346868a0f051c465bf4c9485017fa2c368cf29433ca597c8d375988b6590f1233e6f213932cb116b32b92f05d629fb091f442ca72526e456d29e8c,
  0xe50212a4144948d0f97acc19a1e2acbf377e866cd4f918a7dc54b0a0f050c32acbe599bc2e4df2f858ab17c3e4b1265072f8cd37de4c33886f0529bc378ae6b9,
  0x52a44548733e481629a28937854d3cff0be214de53ce6651fa8910a1bc429969ec510952932ad80aac4c843cde2fa94992280d72f529566f17e6e2ac979f2a52,
  0x415a2629f68d19e838ce448c5414fd2fbfc3785897dfe979cc244952f840b34ce14d2f0991c5023e4ff42d121c5225f1fe9799ce617c4dd4f4546b7da148a95a,
  0x1072545c922571fab10961399e3f4c53a962670fd6197230cc9489321d4993e9bc2246f2c59a5c83f19c6f35a04
         ]) (by decide +kernel))
        )
        (chk 8 4 2 1 4 13 (p512 [
  0xb444e692a915a59c0456932415a248c265a2e4a90ba6087f5987f548cd2bc163b372421a305475013f891a0a675c905345093e43fa3b3720b232f693c3e5307,
  0xad19489b4f496ab44fcb38296ad18d8388ae4d8deb31264daa57327101295355995157d4342c9e93666a47350ff3f27e24d2a5ab444693faeaa60a3ec24cba6,
  0x2a4ff4843f9a3093e45299a4555246c14415961b905688a49322bc550503b2ce
        ]) (by decide +kernel))
       )
       (br 131
        (chk 8 4 2 2 4 17 (p512 [
  0xf1acc3908ad4748ec3df234490a461a69eb31a27d25a8ea2b0f1464d94b053c892a028a8b590accf964833a54a91f24f468ad26c173512a56a64c845ab45fe87,
  0xfa1f4c53f91652c1445c3c1fda26189545a1e6b468a90ae216672447d96a7a931ad92c70933f867d1a9e84832acc3fa4cb3a55a22468793732d9d28c931bacc5,
  0x1f2d559902689fc57879e48aa1e9b909496425e9f2c90ce26c84d9c3fc3d4b27a3451af22c4a532cfa42d4b5253f5985894a7f0bea3938571c42ba4d27878f90,
  0x155264b4a1c2c7127893acc76671a22aa12224d519493126689f432a55667f146388be2b4d110268a42b33e4fe2ced101fec26aacc9ba4cb45ec560a2b46a929,
  0x71132264895196f
        ]) (by decide +kernel))
        (br 70
         (chk 9 4 3 2 5 18 (p512 [
  0x1dfe2b456952ff314a5459ae1e8722a888260268b404d54452a11136ac5a21465e9f2471051cda21cd2a2e4765707fbf45190b056884f1f6618ea6d4aa1d9e9b,
  0x638fed119e528a582b2dfa957f8fd26a8aae4ff22cc51a2152b93447627e2455a1a282b3cf91b4154ba8954cd4c92121f4b654a958e3442b552688ec7e9a282b,
  0x9f63fab4d6a919631ccb7e9f6d10b914b2134452bf5962a4711157dab4d62e4ad2a4d13ea2c4044f19d478a9aa8886b295054458e688ad345522acd16281b516,
  0x4da3b0996893c9f9a22960a64b1c46cb9358569accb19664be41c8bad11d9053258e27a559e2c4315f6a522a91088a0b3554488a0a588ac88aa27f7d8fa6b080,
  0xf7d8d182cd46295a2acad44c44fe5c85290d374fc54c14c937888ab41154467efb1f54a6f4bc1fd63056585cb443ed235684cb2c6b16a828d73f688d1112a929,
  0xc2c53455687832d4a6f3fd0f459ad5a0fec52a4a3146548fa6683faad0f6283fcfe29612c51f55a18aa5379acb91321fb2c52a4d12c71a2122c51a26182958b3,
  0xca1fc736886545b14d631465344912a297a1e3394a37a4c992a44a87d549fd961b40fc6f33a949114a2c4ca68a4ca95c8794bc572547f14a7c9513e4c53f8228,
  0xae4f01fe6e65aa48e93a4c15c2d66a91aced193a8c6785128cfa28c8b1f4a52558a1fc73424693343f9f4f92123ed0952871218da0c248a8c42469558de489fc,
  0x4a96a5291c65865aa4a59395a2b8c10decb2b46595e6e06b6891c572b67e3b0
         ]) (by decide +kernel))
         (br 77
          (chk 8 4 2 2 4 17 (p512 [
  0xd9a2fb1fa9e8952960225596c907d1b51d21682a3a96b5566689e47c89e3f41753cfe4288d8feb3344f24fcdead05f12c6f2b45693df66885cc55053cc3d0ecf,
  0x6f324658ee1e579b8d12e4519735f1b437a122b89565b264e1324284980972b3344829965c9a3273c8a9146a50b11c42e482829b4612156606d12d667cb54de2,
  0xaa145521e5a2649371a3051a30f324268b0892e40d527a656668851acccb3460a6f0de80996c9166038b789e9f9aa5b1a25c8a665c14de12acb648fb3263620a,
  0x2d4b968d113245c8519733f8295a2b456c7c7d3156a1f592a90b1879fad110f529
          ]) (by decide +kernel))
          (br 86
           (chk 9 5 2 2 5 18 (p512 [
  0x73f86aa4c99598448e3011f224df6650871b137368e60ca7f49b2c7c87c9547f4260227ea97d9ac35501599296897c32873889f23e5118da5417e4254bfd0eb5,
  0x52b1e2a4558a2032d4c4d14844894a355322a47f80a226f35a1df62426f1fa628fd1c4df971220e6c78e298a648b2f9fc3f58e344fe122d12548b2fa1d56ff02,
  0xd167e5582590e184923ea94b1264264de25cdcab3fbed2f156298d17c8918a8730ae37bedfa17c6f0de7538c3d16c710e0ae3789906f1965a8ad3cfe1fd16c70,
  0x851b14d19686f9bcbd561fa6b06bad9bc278c52f8711bc5f849e42b9a224b315048562923389352945f3150e26290a9493a44deab878628e33f1cc2945ed8a85,
  0x52e84965aa50fefb0ff01448629be473f24a9191d1121fe869a8bcb1968fb13f62c6cb491d4d67f2d9b92d4dcd1058c465a7d8591fe833f0d128aab2393d3c19,
  0x91326794a9113f49d374a952428cb1f42bac522651294c8a533cb348890922a544852d3c914a9e4fe68c912ee93ab67c9ac0a6d12f8531ad1d444809b4a0a5b1,
  0xac32b446a89935aa43f9fa1fe1680a550efb06d2146b678890862799639a646b052b152735a44de13c294de2b92227accf221c6b13d460e63699a5322a9ba94a,
  0xcb1668712a4886a8fe22b3f85aa246dfab31
           ]) (by decide +kernel))
           (br 92
            (chk 7 5 2 2 3 14 (p512 [
  0x98a348c14de3348ec2c7120224a4ac53c83c8af0f27a8e90f4152f7ea166f45b1cab116588a532f052c54623aa9678528d1559bccb1e4b50658a8fa68bed0eff,
  0xd2442081bdf6fd4f48e912a9529a22d47d4f50b4aa1c668a95a8f2294a9438fd1962cdfaa937a4c1fab3679865892251885a942154aa312542d1d2154a222a54,
  0x7
            ]) (by decide +kernel))
            (br 127
             (chk 7 4 2 2 4 13 (p512 [
  0x62d42acc95496a51b14e20794154ac52c44cb4468c846386b68aa4fa1562ae227eb145ab441566b2d58aa9448c519411cd162aac6898a31552b508e45bf52a87,
  0x551e4712fe5ce63ec358c51aa62995f6a90713ed8aab095225f63ea94fe65c3e9bc7d99c2265a98905159ad4621e794987e912ab32ca545b1c1bd292a58e6895,
  0x931527eb444159632e7e0ec68cfd2651cdc264d14483ed3242b14670
             ]) (by decide +kernel))
             (br 99
              (chk 9 5 2 2 5 19 (p512 [
  0x23054052699141659a20a6cb34612b1196628c3544b18286187a9461862904d13786f24d2f1a30b18a4a9a32782a8cf224afd255091fa8b0e21551245c05927d,
  0xc53f50b5986aa17151954a8727a688d521c85a7a8c454d151a44688512463aa3ad14942cd1517d8b014c8a95e851b152228c61c054b05379052128093d195aa1,
  0x9318a66a7a5e855cf5f290a3b0f0be7da8cf22643f54a878fd2550e51bec9164a242168718a7f10f0f33d4a105425668792c5b2c53208ac53454f13d4614a990,
  0xa5e10f98a22fd222bd5284bd2afd1b47e8fe4a8da5f438a506f5297c8b14e3a445152228aa6217ca34389925efd2f6122f96b1501558d532cc52544a9f268aac,
  0x89a2c582c3cf21279ebed9295067a94fe618c50ceb327ea3439163143167e878c551d271ccfe4b50b0d659d4d0e5ea943faa4659525e9a2913792f0932f61ea7,
  0xc521918870ba588fc88a5f310732fc8cdad1558599fca31a252aac33d865c54a355230514a91848c1499688fb59c044fd56598529fe0a5ec4434556598b34984,
  0x4097d9a992a487559c40b125cf566359961622daccd12a458b0c9ea94fe4fd461359eacd162ba5f0814454a3694c7d887204be21ca536cf48788724e9a9fafb4,
  0xb1d1272d32a658b0f3c89964acc25a6aacd321fc27e688ca6f13cc7c3d662a4b16a8b13f8489aab345a64669372f58a10e5eb167ea37d961405921f21442e8ea,
  0xa2280a94a914a7f10e42a8c0bad117d8a80880a1227a4a88cf54a1ad530537868a7a7ca02c5202cd0be4054a5882fa4ac5335230508b3545d1f284a9e45845a0,
  0x1271f33f43c8ac950928c5290514a8737a44489e48886f9b89e9966f1e60a3ec7987a2c66805d8797c4f43a6440a958a92843ccac54047e
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 18 (p512 [
  0x3a98405aa889018eaccd1085344d559c145a8891aa2d8aefb34566425967f0890475ab4566a31f6688fa35596294cb16ad137880b5450567051971d43a4e7f37,
  0xcb4250e93b383ca254f4f41952a4cb442552d47512a7a7a548952d5a33524e84c848097a68901345522cc3ca1e5ac1496996fd4a9fc414fd1a2448896ac0566a,
  0x344577d99221ccb3110f32d12245a33d1a2c0c066a4d4d111268c045051268c26424d42cc6f7d992fd1a24a9aa7d16668c74475a2a315287a4e344be20268acc,
  0x4143f6a293cf480a1e93d04615fb314a4584d157e1658a022dea7a1e5e94cb47e9016a8af1d1413790f9393d5c6a22d50585c26923f4549324897ad1084b5479,
  0xe205668706f07d51ad56727688fd24c454d13e8f9445155d67ab327a7e94a2d86f598b11f6992a4913f9053dd4c26afb43daa88cfd974717a5a8b126502948fd,
  0x51a21f4d162d491b4bd5aaa512294b310565b2411d6668896967292051b43ad49f9aa59e532307fa99670f4ac9c548a51f4fe27b355450e095829f4c31fa2d4b,
  0xb540922d116b0116a7e94b518b5498c94899a52cf56616a9882f80acc829264cb4465868a1d6a16ad137aa4fa13d1b56a3eacc23a461ac87215a22fa8c4897aa,
  0x2c29e7dcfd1f43d6668a244a49332566688659a32946d6a9516a0fd40b4501598a529e549a28129ed53e87d8fd4760298acc40b451219d3f0fab53252b671520,
  0x4a443d0280840b453d1aa4054a4892c7ea4df6b3085accd14c8fd52b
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
private theorem m0_sub_12 : ClosedState 218 (0x2001000200000000000000000000000, 0x2000000000000000000120005ffe000088800000000000000000000) :=
  (br 143
   (br 75
    (br 127
     (chk 9 5 2 2 5 16 (p512 [
  0xfc14b581a6c448a6c0515304b116280a0a9520a80a7c66ae2608cd4152a4fae452962ad90a062253523c2b66a69c062e19c3e9fc9b68905264954dc9f2c5faa1,
  0xa88d1864292a33bf419d7a4aa22b126a8e90558ad5a213545c54d52660fa7dc862a8ea5ed32432d04fac84f9092d4391c689fa8ac8cb5568b147425563231623,
  0x5eab42e51a7e8bd2b4fb69dec9e2d4568d67db4ca68e2fd45882aacad2d6061f6ad344172ab3252d46cccfd40e2e34c3455f46c5c8b83a3c5aa0a1a65ac55054,
  0x45c459ae0e49ccd11217d4697af46690e2f4d1358be1ae0e64ccd8ba549a91a978a5234d683a2e020abc85339abec2f48b8aa3a89156b5889faad1a6224b5688,
  0xa66aa32127c31c9cbe234428e2cd2a2458a3318ab2c51a6520b3d046c04fb4f95689358a5545271a21a2639397e0e2469f2c4857eae42557a668b14589522d49,
  0xa669054064e08e8d1fd6a7d0853052713e58c1c4f9626b8299a4145eabf35141359832788a542f8ab27d054a82d3ebf426acd6893e20a9f2ad1234489458368f,
  0x1baf499a6e2d19a810fb5eaac2033599a4e83ad45ea3
     ]) (by decide +kernel))
     (br 139
      (chk 7 4 2 1 4 12 (p512 [
  0xf88ae4455f696888a2a8d1730b61a3c8092d1669bbf4b5688d17d88b65883a027da1cc36a877112875587ea22d132c35e2cfb0ab3bb0c66d8c7d93d55c55729f,
  0x4a42b616a191acd1a71d0a1528dc4452968b0c406c64750146a2248e861aa472cd0185a1c4398652861b4cfb8a97d3352524b6
      ]) (by decide +kernel))
      (br 142
       (chk 8 3 2 2 4 14 (p512 [
  0x1f6f59b548d3444167ea4a2a81ac480a95723e50543c599f25d0c248861259392d5a2509052c458987155ca04948d5afdaca2b1f11478d140ca120ab93553f07,
  0xd13060a4f62337166245324591a8f65c3c5a962889254056f598a5658b5202ad246bd1234b4b54973230901b7acdaa102d12d63452540be4d59484d96a415232,
  0x829966e27c3da34cd3047eab5721f482c9c9b2e6522e44b222334fe4451a2b5226b558172e48d25a45bf5353e49f97745c451e3e48198242e527c9ab05252cd0,
  0x20ab93b8a6d113d82a461115aa0a4fae529688d12233d2072f9a9f2cb1aa415a27ca6c819f25c8ad20a519bd356893f19c4da2d962d6228f13e5a8c12d505264,
  0x3b97ad509bcbccdb995ab90b50a4915c8c3
       ]) (by decide +kernel))
       (br 150
        (chk 8 4 3 2 4 17 (p512 [
  0x512b053e48296b2913e3baac82c95a21aa9f65821cb56aab55f112bd2c2a28630bc8585e1f43acc5854582a02d11a29f83819cda2061e80b449fb2c9f3559f27,
  0xca0e1fc83a949b48c56aa64fb2cfd4544553687acdaa43e6e15b378087eb45573109f828cd3f55a4059618b689664dc1482b0d3183d147c8f93f549ac9579e93,
  0x80be55a324950b5569a232e0b2945482a528f4060e34455a526aa6f3542c529664c93ecb1f618692a6d5d4fd2142d056a8d194c1c7c942cfacb348a921879a27,
  0x484f909b136bd87a0ed10
        ]) (by decide +kernel))
        (br 131
         (chk 9 3 2 1 4 15 (p512 [
  0x796a9b56905217473543888e43216648e27915ad34894124a61c44618d52d49540c54255aa58c144a96261a357220ac318693888d7c4b40642688b182ae4f68f,
  0xd5565a703162b31054bd4a4bd6229aa3ab297a94a2986b14a9594be078b27e2ab90a38287f0b182a1e5ae659a1fc92a021f96a58a6d6633482a2a4cbed421a68,
  0xb127d6620659b541670534daa8148caca7c30d2727e0aa5808c308d1f586588b130e4a66c84b31622bf2520acd90dbe224bd312d6c31367dac4414fb52962950,
  0x9196a92865344c311ab7c3c2ccd14a9964fc9e0a49d21496232911a6193e186a535445b3430d4a6a9741948151e8a2054749d494a9a28d2b240a7e4226c63246,
  0x4a5829a7011631526299936254b527e42819274842d59240a469b09fc94f94f50f66dbd6624efb43d21242b52469399a52a8a5ac042cc3e81c555ad510f535aa,
  0x24e9534430da24d8d126566186d1b7c4426
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 18 (p512 [
  0x9cb919a56c464a35451e6a8f49e2a79659054d45ea0a4e48947b0c7ca22172fd288fb3113e12a7edb47b4554a4451523e62cb27e0faacd1d57b995199bed170f,
  0x826aa7e0fa6aa552198ae44f9f21bc993ed1560a7ea522a207054851560a6c4c91a9bb344f966294b92ce4e253596686ab348f7c8952944c94acd2b62223e624,
  0x3f3f49a9fa454fd5c91550b0c51d379a8aba6eb9cd47cc2e7e7e8314f5211e6a33115a5ec9c7e9aa3f4d598929317153e4d593b05f64a5511fa27c2353f27455,
  0x6189ec152919a7ec45231825ecb31c51f4720a305515c99b379d87d17cf920a7e86b26d1a222fd2f52a56b064e4445eaa2fd05cdd4a335496624d49a8d17ca23,
  0x46aaf62a9b15a15ad3326067c97a4f88acfc5296a64c0c2e60a9f65823ccb30467af89b32e66284db0527eb53f5a32709b82a224d67e7e8791fab920a889fa8f,
  0x8a0b255cb4420ab9689a6173453345c8b9669aa5ec04f92b480a0acb908b9172d132e6632c3f4569fb3768ae4589726695a8f888fb32d0520242996952b461be,
  0x8848e06b94ec4aa7a56c854acb2421dc9f40c8f80b0c615032b64a3ec4fb360a7c8b919a98972fb32e2aa12725193e509114cd0308d16746ad4b1a2c142d5025,
  0xfd14a22af97db552923c7e9354144689667908772623bc0cfb05aa24772953bb08b540d5b2115a81a3e02b910e329219e95a2589bc86762469f9
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 139
     (br 71
      (chk 8 3 2 2 4 14 (p512 [
  0xe404fd0cf330c52b4cb41e2a80b348aa0251b0dfe1cc68b0d071624f8659a280a250766986ff8e8c927d29404f90ea64c1d2241c3148da0963153f49ecdd72a1,
  0x5f629e48b19d03a0866c55319692d101314f2458d122ac5339119ba5b3340d6a2aca928d6359ccb648354cf150d58aab52d20ed17dbfc90a7e404fd668b54a60,
  0xd13e53d5ac74299127d8ab475f23e5fa314b54b4fb32e2a30c30e66c532cfb1155a9f6b988a34455412e511af88891acd11a85ae5f61fcc564c1c8e87f40d121,
  0x18a619a287061ccd8a316174127e66cb47c8d55c8defb14f3ed015c9a253cd14b59ab51fa21654c068242cf9968
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0x4a0e0ce3ecfe956286b3ed7211266a0f154760226e589299e82d94cd14ab2dfaff50837a427eae4438373fa16405aa29f154057258d378ead41f74f40a85669f,
  0x2a4fd4127f1518aab9e9013456b235c81029562855a062a55dfac30813458639b347c855b358a839971d1073b8771623730e2a202777eae48e93d4866a6696a5,
  0xaaecb8a8b583868bec6b80bfd2a53cd10c535682771a2b50b1a25fafb0ee5a89a8d66710e61cfdf7151aa314d53b99a4cc889facd469f61e43b9f6ab11266a36,
  0x4ee8122b3527f112027c9fa25a929dd0740a52d10ee2ad294b4531dda216cd565b3461848becd36aa943e443494ee838671dc43669cc918d3659f658c48c4769,
  0x32c5a6358fd4446ac8462b351aff658fd20680a227eb2cc512d629a222ac5619fa3fc9790ec552bec6289e96280b2c7eb45fe1fa8ab2d9b232027d98ab53e823,
  0xacb5f614dfe2f41fa5d11b116199a7725a7ebec5a8919a6773edfa18a4399a7714e668110a2457a669cc444c5334fd44bfda219a40a3a891c4628908d248d4d2,
  0xea22cb0d12c5fa83856856d5a5cd5e6b15545f62b47eb45563f5926b0a9ab9592a4d66589a99afb90ade324ab99c0425a4dd2d2ab0c33b352334cee2b29ec548,
  0x629722e4c554cb1b1c54d116aa78a516b031f695ab98a1924aa94ad7
      ]) (by decide +kernel))
     )
     (br 127
      (br 67
       (chk 9 4 3 2 5 19 (p512 [
  0xd5a29b26e7da94207053f5a2a93e8b940c4854a4c8cf5acd4469a2a924668bf468aad2a3ec9093654a0e1a29094a98cd60212146bee22992c48ea52fd2ad5a8b,
  0xa93e19a5acd4fd10554481bf596839f6a511a7daa42faad723f505484b520afb41c18267b0b054456f4696ad10995a890a668dc151a8ea5b014d88d3f4819052,
  0x688d17e8fd455528092d404d162a34c99192740c4f8c949d1e65921ba99c13efb9aa071b0be4860266a2b2d5a92112d23ef64f11258da21c6429f20b0355a545,
  0x18d2340c8898a80c6d2d54ab423f0e9b8d12a8994cd828d8cd41482b443453e31866c46ea2228298b358d8d1334aa8d7d8c1264c56484049f7dcd4a93265a20a,
  0x8fb4f507184cb909011aa5ab1521325520de26693a7cb146c144685bc7da8a35fa9cc8c58ad5a24c4b92d441562d1326069b16354cc12466795690c0491bf5a2,
  0xeae4d63ecd516ac510449cfd6282a8cf053f4fad1173475a30747aa48289f45572988c97e88f2642d4faa90cd55952fd68c0c15936d860206160c8c91ad58a65,
  0x6a60c16422463ec148f7e8912a24708d4f9ac988ce27a3d566783041d91e0a416467ea353254c4c8cf47d4413d1afd58b4496846b44fa4b51211a7d1a2b688d3,
  0x236c50c52029998aa5445f605b36b2d328920a14a8d334b9aa3071573d5cc84314c146a6a07dc1d1b052d64e0f21ed
       ]) (by decide +kernel))
       (br 79
        (chk 9 5 2 2 5 17 (p512 [
  0x8c1416cfb0b67d9633eece8d8282dc14fb5ac9da211b3349cb92c695266adc553d2f52d12755d2f829415cdce4224f411275869a66c8493c553d4b51d4054307,
  0x1e4a9a2b526a415a265cf57218ab699632df659d03a0a434d09ab14da8e91d46a5ac118282a5afd12160ad298c048099a32d2a4c67a3ed0111ac190c55432708,
  0x335251d067469fa4298a34c792148d19d3609b33c14fd4a8caa8b0590b0488cc5a2344cb19c909a26f08eb4521bba34829152248d9a88d68bec7ea6248512ab1,
  0x70528d8b3333cdc8a99a98a06334a340d125e88acd5033f5319e834e6a46a07052d53628ca6a2a80cd5f658d414dc6b3ec4cc0c2962a66a0b21659053f4829fb,
  0x95713c688d127c8482c0e662235758c689411a2fd18252c860a61e22cb0d15accb7eb145b53582bec35c043054d829a67ecb42ada28ea22545727e90117a52a0,
  0xa828d348c9b229233893d415419a866c7471688529aad390b2c2989b22e4644931314532ae6591e2fac641582d17e941222d1909f626e021827ed8d012a77396,
  0x12301f51b052f491b348e1f4fed112f4744cd82a6c14b52672368881c158a9b22
        ]) (by decide +kernel))
        (chk 8 4 2 1 5 19 (p512 [
  0xcc56064c4449fc4f17a196fd988a92ac67b2c68996a126265ac43495658ae68e67458a9314484fb0ad909a333bd93c6982d4ad69abf635ae421f6ad5ea2e0e8f,
  0x960baa91a2658cb3468ecf1528a92a4b13d4cbda6e51c964f338950be345133749c3459ea689515250b2c3559662d364e264470d132ea34d9bc14828d3659565,
  0x4a844b2c2d59e98b446e19e9099ad114cbd17a548d12f6424a91c7727a989e32c90936a92f4199a60ce8e1a244465d9c5a924baa90f29b1a2a1378fd2a4bd49c,
  0x9a28d324548acd30d10ad1a549a6a119668c1cd6674dc529aa56a4e5e9332669b93c8e152285a32737a6c2f60ea30a926c548de4e0cb9096219f05485a224253,
  0xa1054a6a2851b05246b1082d7c6695ab812d829fa330677ba9ad691857571d87d942d33f4be11aa0cd4d32989e
        ]) (by decide +kernel))
       )
      )
      (br 142
       (chk 9 5 3 3 5 18 (p512 [
  0x6535938cb4066ecf24a7c90307135238ee207053359e2024699a87c0e0eb947a843096a2627ce647b245a249c7f358cd24a871054699a41682698f65eb44eeab,
  0x852c050525e80a0ab308d82aa5721cc3060ac508e1e551b3c9c6888e334b17ecdc345253998b2cd3f5cc1c2cd4a4de4632e6acf4f894997670cb82cdc28694d,
  0x2933c9b32d372d705112629159ea0a1c60f0f20e87ab466a6e22a7ea7cb1879525ae0ab94686784c9760f054dc174bd8399e888cf9bcf5a68f0b34dcd182a2a8,
  0xcdc32d012e537a0c4481a5a3da221845c8266a9322e43730a047b444b623c1c308a92e502889075648398b113e4a99ab150deaca6a7ca22b30db374fc3d6a4b5,
  0x382a35729f19a7c87131462ca4d583813e131ed666888b345730717a5cb3cadafa4558a658b9202a928cd1679be0a4d50b5dc8a959828d14065b2705ecb60265,
  0x8ccd54c1c47b87a4f3f19f358890719e4dc9d3380859a070720f018aad4669271dda2659bc628ceaa99643d07919074de5e26f352929ac567a206a510168a072,
  0x522d52311b291ee0e8168840c9c91a1e8d1bd962d42d50f1dc1ccb1bcc516a3f4309fb3716b296899643c6886b1c56a3b83a056641cd10e268c3c9490262a822,
  0x37905404ee8d146b56885aa0a415668765cdc438e62aeb3c14873b9034a50516a733560e234b5247071bcd307767cdc829a637ca4448f6aba4e3066e1dc871ee,
  0xc054a2955a41480accd14d92f20aa92c49996aa5262414cb549628b1fa82a6d1ab908d41c37b2c839a2b3828d17cca46985aacc82aa64e2d4b396879194ad0b9,
  0xcb20a5aa22d120abd21e828ee54852ad505598ad4154620282af4a932d36d503ead5166991141481c1c82
       ]) (by decide +kernel))
       (br 71
        (br 131
         (chk 9 5 3 3 5 16 (p512 [
  0x5243152e49619afb34c4699eb916293a432988ab49296a314955047b828a940e2a0da2dc152231581244a49f61748d4aa4b05948b111a66953055c890c1602a1,
  0x544f99e486bf05136d3808cd06692b114f9370506721f113ed3e41521255531520a282a68b47b408a988c044aac51ab9282a496a355f20fe62b3469ae4ba122d,
  0x6a698b36288899e61ad4d324233d663155d3c9a67d16d2453662b3493cf60a4844f9ab0f24efb105315020a23aa7cc38886d4f682b520633d524ab4c66ac62a3,
  0x93e3b96c44931a4a4b0f4dacc4a8cd688d518a26cc56696b9389f4ac143ed4559c54255a262c047cc44f2174892c311525153e5924049526da6911224853d335,
  0x5451f294c0d6a21d5227c9ea5a94b24afa5a8a92d94c1546c50b53ec9509564a1e5a9c64e51529628fe2d49fa225bc3a90f636689fc95635ee4efb0992587e34,
  0x12d51488911519630507140495468993f8b1328829f72750c82d157acd29a38aa296a0a16d6199b6134
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 17 (p512 [
  0x64688d14cc9c68cce7e19a619a33f90c466e0b59fae41b60a6a96a284b520a7ed9ebf27222137053f482cb64e9fcdc208d64153e58846d05154a9055099d96cf,
  0xc326727a2b442364e7d96a1dcb50774dd0491598cd5095d334a146cd34857213699136bd0ee8d56c049895a6888d34d7259c470f90193bf43694666a7a1b5312,
  0xd1df630ccd26cb980c1413efb5c9a24cc378bad182a342b53661893c14b54c5a219a8120b2780cb42629b7db250e46d330875c9433f17a10e952d44d48ebd938,
  0x8cd2424db4d2d56c9e020c3369a79f0da30c2f3f14211aa928572677d885953015cc8aa2254a16345fa09b59953151a2fda3bec2d70eb992a0f2b9194cd1455c,
  0xd8a7d8f919a43b14fb07e6b4d9dc3f48d04face41af8da9991e0a5a861a8f053b92533839ae53f2be3696a1bd6357c912be67599420cd106bf052857253c9b69,
  0xa13668d047c93c7309b368e239c549ea0a938b666a2aab628b934459b54fd7d844cd4cc82a7cb4490bed1a871fa234b3af59a3f4b9335221fa7ca0b670c23ea1,
  0xc31364d62261a43312b6446633b0b932cfd1ee0a9699a5885332c3b26c7b238f93148ab4c7c9356297b6591ece35c9c5a89b669053e9f
         ]) (by decide +kernel))
        )
        (br 79
         (br 85
          (chk 5 3 1 1 4 8 0x12a5ac9ccd1047f18a484d15c92d938b935bec4aa0a4146f6291b4b4d1669f677 (by decide +kernel))
          (br 80
           (chk 7 3 2 1 4 11 (p512 [
  0x168c9c26d9668882b348a9154a9f282b14fb3b868997513045cc54fd3e439972239ae4f0f20aab8f641430e0a66a5471494e649c5060b8b19a3360a809cd7307,
  0x334b91235ca367d9a277172668aba7e7780cdc40a2a0d6812e60220a8
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 17 (p512 [
  0x392f32d523ec4c5f6a0c1c93c3e43155ca342e5a2628c59d86a972b33ec62a669099a7dd9c344fb5c91e4e3546898a315ab2710262b344690562ae4ee26d966f,
  0xcd7e89b32c21cf3278287e8e266b44ef0f14a88888a4687c15a281c1c3352724f0f16da6abea0b1e52c1e0a6a8afa67053ee032121e33e4e338ee2af5346e068,
  0xc50955282e16a5b35491c0d8a49cc3122119872968a04669363b90548d1122291d15a2738387ea1cb50d17ea06999339399b0526680a729fa072327a1a244cf4,
  0xc64793868c9cee67b4c2e96a82a4626cc34092349c814ed962766a91c6b32c2259626c87398fb40c9c7d8cd49c3e64e81689de1e12a3ea95014152310352a46,
  0x4354cd3149b1db16399a217c2f8e28726c416c64467e955c90509582ca4d596c1c5990e688b9346a26286898b05454d596c3e4eb518a6a8c532d3354c6299767,
  0x667d22b4f7d885ace82444fb354714d90391ae60e3445ee7e2373dab8c37c8c526e2b4f18b3b2226a845c557262d414553d35677071a2334c59dcde1e2e4abb4,
  0xe2b954e2a49d07042c6d9a9384a8bacd24502d110b26e0a8aae4ef0f172808a69e83ec1501689114150b30ca518a73216629868894a314e72920201b54315661,
  0x2724449d66d534420a8aa064e85a54bd83bec2e6864d871076b3172d13ed0e32c8719632d9a5ec466e20ad513740b44cb07b21d0782a426aae64e4944d8e6438,
  0x730cb9e8fab90956885d294fa0fa68b2e6727166cd16619c334765b40899b45215c93391885b44e7070c31dd319a8b98587d30d31278b9339
           ]) (by decide +kernel))
          )
         )
         (br 80
          (chk 7 4 2 1 3 10 (p512 [
  0xf0111b3b88d2957249d5a4d4a919b4712a294cd8d9ddf626cb5658fb1363ba954183c541d4a5c89125a83ba6aaca16b340d9a41c910d1609969b26683a8e4f05,
  0x244b50b913651c9d07928b32d50749e5a091529922b5332524e32cb66
          ]) (by decide +kernel))
          (br 81
           (chk 6 3 2 2 4 10 (p512 [
  0x21c4942b378ce99c9d232d44164e21cd12a65b5995a91927242828b53f4d54150eb3246ad9bc0430da20875aacd022d4b32b482c8e5307
           ]) (by decide +kernel))
           (br 86
            (chk 8 2 1 1 4 15 (p512 [
  0x79099a222909320d2cd7c9a2fb1a27ca3487c0c4cad50e354669363bbecb5599bc4692169a0e3445c9a2791cc4dd2d43d2a4cad50f27083c3c5b244795c9667b,
  0xe4d12a915404fd8d89907d66899405317cbed03344f209b2966afd3e4988a93e93315468a91e47309b42d017db365a234d5494819113e52a80b356a870f27c87,
  0x454d3266406f63ca9e0eaf96688d2e5a63e4444c23e9a21ccc61e2a480a23319187d2145292217e1e79599dc80a2a858fd3
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 19 (p512 [
  0x3a2a6519a40437bf434a83157dae42950e3ba4a26c998a89b101529368737b5662344444d15a9fa82cdc48c3c9da5b0720a225051e60283a6c43c915c9ee4eb3,
  0x6e2bf153f647451238a84ac544550efd7dd3c4f4fd57c8226e923ed9a4547e99afba79bd722166485aa260268a1e8721f079d84d59a7ebecd119a42dfa909a28,
  0x1c50b83a1c83a2d2a2544a925388ba65405222c683bec21df6838652d6c69507b5a9163f495244668fd4851532a2c9b10e4d9e5f61e4b512a7da09213f5491de,
  0xd4f136699b4a51a691c1d1b015c9dc5c8379053bae5524c8b9068a0235a3572a9264cb439ec7e8871aafd80a0e1dc6a97b01224978ef074d84da167ea2232602,
  0xb8284da1c8b90aa57206b82a4a39a1c9b2f499689bc6090526c8d84aa160aa96184d88d3f46f2a4b119e8b0543c8a8f243cd3458d34148d4dc1c5487d3360a26,
  0x1c854a0fa2151a38ae44890f41492d04910fa46a24415c9acc954931344828f21c4a3a347935642b9196809f6a52a53687021d132140d4a414cd2d46aa2a21c9,
  0x625f1521fa73469a65a8b0a94a9829ad726699d3706d354cd83a4e659f268a6c324b50ce61a3468a65622e432ecb41d732343c8aa0a87a1623493a228ab2d2a8,
  0xb140cd132c3ece64084aad440d4a54a34819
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
   (br 146
    (br 139
     (br 75
      (chk 8 3 1 1 5 15 (p512 [
  0x70b57da0e7134e22b90fb3459a3451587a0e3ec7d9a24b30c689278aa3b0f223073f8fb30cb932c455728ec1c5c9870f85845becc94b461a4e459970f19dfa8f,
  0x32cb10f078e986d110748daa1f665c2c58a1e809972715ad38a8c30f4a12c5fa49c9bc2cd321e3f4a643d5afb1f65aa03075290f404d31fa6a962b341e3a4c52,
  0x8a9968783b345a8ab0473fa1ed7b1c9f33aa17d88131d0f444fd65c9c5a92731d0f658ad5060f1d0ee97a1e7eb0c5e9f27e871195294047eb1ccb66a0e2d50f1,
  0x43d2f2a285c1c43c8785b2c808c78aa8427cd52b50eb183c9fc4fd2d439fb0f7d887c5443bf53565842d5a7f216
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0x79f654cb932c2e5f7153e64e2247780acd3e24c628914559a7f252809294dd01619154a53118ec31cd4a4a4b15ca7c619727d8fe54899808c57ca3c69c760ea1,
  0x9c589133129a85890802a9a94999390b49dfa7cb2c30df2d10d166cdc32df29bc745a87dcf53732c8919703408c54c849e7a44bed4b0112946d1d14af9454b9a,
  0x8d957013e63a1968b2ac2ccfb669722ae4e6f1972f02f7d9fc44a02658fb32dfa2655a62a3e2a43d7f2acf90b57c972488638ce531dd4a0f99ea5ec52d48f9fc,
  0xd72166b952a7d1d5a87f23c8ab14cb649a70725224efb3148f32e8232857809227c8fd618b15c8599fc3ecfe390fb7e9722be4cbee02650727ca454a162cb23c,
  0x4334d54855193c3c809f28e8aed31bd969f22a2e51e63aa26284f15a8f21cca888c545488946c325280a22b912921d8a8591540d8627aa5c444a4d5ad9f6a942,
  0x95c8c51e49fa6e9ead47e8f95a8c3c461e2027eaae6ed1112fb4786a8b922a5ea964e1465ec9cb937becafa6a3fa4610e8117238c44f9689f6b5598529029ab5,
  0x3454966478af9948f56c9cc33fbec49c1786b3f89ead11aac14afd4459a6bc8f9382554166cf53158602a7b2455a8a445159696a25f415dcb59386f0f2379fa8,
  0xb91bc3c8deb3878b117a58ab432acc859fa5489937b2c195fa3896d1e12c88c3c6aec6c590e6f45803cdd5b13c2255a598b32da3d4621c7306f21c891e55a59b,
  0x56c9c15a992559ad12b6938
      ]) (by decide +kernel))
     )
     (br 75
      (br 77
       (chk 9 4 2 2 4 17 (p512 [
  0x7a525c90309166790b12965e3b8d22e52a294fd2f6628b7d891acc58a2a2b91ead08b546b2b9166bd8392723a5ca6ea513f4b50952a06425172112a3ab45970f,
  0x5e3fa949c8fe1fe4e8ea1291af50307089444c3475051e5090815eaceb228e4b4445e9873711658ae43890a9ca044a95a79a185aa3cad968bd4845ecfd510b34,
  0x599319093c4dd4a2c566162cd2b642564d52c4b391cbc58a3d7233489112d50b9255aa64a0b491aaf90c930d9a32dab21193031965ca06355054dcb93ed0348e,
  0xe46d51013e9223e46abed628f56881cdcf92cd42242296621927f3eb5596425033e481d450b1097c9a65aa46ad2466199252a846a9093e65eb7b2e522951140c,
  0xaad116a1809272e5a21b4ad26f2d22d97211aa0d2310fa3aa3c309957a1d46aa556207d64b550e212bd474b12028493f295f6454a5485099696a26681a027ccb,
  0xa10ad65cbc65c2c918954bd23988632b2919a46180af4b921250a5a1fa84ae456ca646d11f24b496a0a40cdda25c93f65c9c4a9655699d3e542334456c
       ]) (by decide +kernel))
       (br 135
        (chk 8 4 2 2 5 14 (p512 [
  0xf0711623a61bf47926a32d07639052c5725583eb22d298c2482a42989fac321e8618631d0c4c687278885e90f770fda1a0ec3186cd0b3a1953b595388c9e5ad1,
  0x3785b1c7f1924cacc1c8d548885d9cf69f14a5a95a8ea2213f093fd445252f3f58f2d93b2c2b46a95a7113d56696b5a222125ca0b4b5cea321063d0a2b4940e4,
  0x2726ab2c2484a2dfa07142d8f2d1728b4fe2aa129231d032389bb1d037e8fe2054720647192fd2067f2069f21256a2a2b48e296a1a7cc97e8573fe2cbe133525,
  0x1fa7d2453216375524fd6684c99a588fe4ac251593acc669fa454fd388ab4d4fd16663996c24449aa22713f51231cfd5689a9aa59c264eb9252294b53295a489,
  0x12ac75dc470952f4691de128ac9c428bd2c692
        ]) (by decide +kernel))
        (br 131
         (chk 9 5 3 3 6 18 (p512 [
  0x512634e12b11425ac746a8d53290a4a9a70507d4c53e479a711939052d4ad0da4bd9a568fc8293ea2a5f49858a140c4ac251141490c2c40cc7978634fc9d4ab9,
  0x8493ad63a24709404949036ab16d312d485036a8fb63c9d4a3ecb33e45a9a69bd7c295f2668c78acbc5746993a3e16ad25e2b429cbd055891e50847acd21404b,
  0x6ad120221cb126612524d108bb18b27d6982c4d53f8ac4ec256aa4c509f61f8d53ecd39783f34d1f590b243df4ae9f26990e499325ac464e08f44522d319a58a,
  0xc144fc05039b9031f68ac2cd3948f922cc72451ea120a17a589fd2f0bd47a6223d8643c449316f3fa6638a064e4152d20a80c9d23a889f088a065a4991138c9d,
  0xe8f0cd2c5453f8e2334936aa7e4e35480a221fd4984ad49927ea4a0291a88370fe5ac9d0b8eacc52865455412cccb9387f14a2665acb3ee1619b5d48418e4e85,
  0x4450566c9c8492aa8ad4638938be44b1d3e5a89f7cc2c2f85f2565ed3242b793e204c72c45e922354bd4259a5ad744245905aa059a7c9227142ca
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 16 (p512 [
  0x17d90927c3ba5a7f59c9dac73751c4d6133f0ff2107f829921fe427e89f25443a6e7f3f66b276588eab4950b58492d489fc2f66e28522147377e97238a3da2cf,
  0x2332912c708f408b544c848591106f474fc4d61285af6c6439114cc954051542d2f26ebd9090b7cab46189ac2461c2d8e30c7f34c3fc150b9093351e2a30df2a,
  0x6f16238a8a17a61a5545b79099fa3cab19a48996294995089915d3f1b55a7f27a6a91558489508895ca7e4efb1025a8bd099488fa66d0d5a2d4fd1b4528a55cd,
  0x90138b34569967d0fe7eb0e5a8f09a3366aa88ad5157720363918ad246fd27ec3909389fb3513e252991b6c617f16619fc65c2e6e355450d54d59a711aaa2a0a,
  0xe5a9190511c4f95a2853228495829fc57c874fbf44fa17119b84ccb4d519a8ea6f234be7ecb13261880d84589667f21265bf60a38899648bd32cd11a24c90197,
  0x819fc0daf691cbc48a641fc931bc2991295669412b5aa1ab090be914cc04979faad89ed0c4fd7c52cb
         ]) (by decide +kernel))
        )
       )
      )
      (br 131
       (br 80
        (chk 9 4 2 2 5 16 (p512 [
  0x9a991f2b1b59743da043998e9318a40606458da54ae51e42c3da052315d9ba1e175264de46c52820e66e91ad43158e408f6a510940962575498283952ae53f1d,
  0x590862e1d8f4d22a1f60b3d52ae4879528587c90b3290f94a95224168243d2319a56a454121e69a772919a8298e60cd352ae4849a73767856b44f920a87a6e1,
  0xc75ecd318e7cc2c43e5ec2d454a30c68b3466c3d3d82ca43e90228cc53362a22b275453748d0b58a023148598acd4ec90c9c9d8c31f4cd93cfe0a34c6d136859,
  0x18a93478a6a0a7cb1c3154163a6e415093e522fb1f249891639214266ed139a7c98a2a2e9833151542d9a1a2629a70921266c556a19e4c9f263c2485b4315568,
  0x6277052b617990fe7c9864150185a444b61693c558ea52828282160a849f29110b43d27528c54cc558e154cd20ac53ec315f258dac829f2335a2849f63353681,
  0x898ecd1f254a6c1746d33cea9147c146898a3330540462a17156384fe0a809966e19a8f3449bb15863154139893a0ac73e83258a8f4da04328ad1fc671059398,
  0x9992c716a6795a4987cb159231c56be46395b1558a3c9090b32465504c3639610ca90a070915b0118a56be51e9919a116c3132cd3158e0969052aadd641ecb16,
  0x3244559a3a98a4
        ]) (by decide +kernel))
        (br 79
         (chk 8 4 3 2 5 18 (p512 [
  0x33ea7a36c4642b93893b4249490b88b34bd22284cb45c8f9b5a828897b2718a4dd45939529ca1f1d688818cd4268a94972c51a2a918a2ccd527a825ea6e46b5,
  0x2a88a1e4dd0461036a3cfb26e22b5aa488937628a3548d54dc0c54a1630d2480a163353684c8572222c34244c97a9487d1b5022eacca89462e8a94f5038882cd,
  0x5222b1147509277033e4888aa20493849372927d8e87d52c9c7d909b590190a935111e9ba530b0f28292a0c581a8a8f8894a9b59822a6740a021031136b149b2,
  0x21e829fd4b2717a254932f41f65e448d23f9214aa960b0b0409f2d55981ab3f96a92b3187218288ac0c82c861e9b136618a6a8b27425f2223378185933454c46,
  0x212a7b54cd344454bd31cf96a890a2ad53461e2e49917268a5485166bd829091fd3d6652d454a88c7344bd88c159a30e1ab54b9414731221ca2a55
         ]) (by decide +kernel))
         (br 92
          (chk 8 3 2 1 5 13 (p512 [
  0xe42cd313654b5463b0df63ec6695a9b1c50b58a3c314f224eb5335a24dc295a63c88f3ec9c51b364211f3b3344d9a71da490f4cd211a2c32c4254c53cb1e7f05,
  0x524a9174d5a8b33ee83212022cb444998a18a8b7db1c458934d9524565240c9bc263a52cc3186811d622242ad12a4d91654b5481b0da62a48b1e459c245ab0e1,
  0x109212b5474425aa2b4fa9894a2944aaa47111169a13275ac0c809f68a9a15949e99a56a07111
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 22 (p512 [
  0xf5262d4da2cd023c93f4f49fced0b1a682ccc5ec25f234c935648181b143564230a22223211e5a62cca92128ac84f9222446427c935f61b436ca4b387ab51e9b,
  0x244392140527546128e99ab51323a8978992c52643c9d1d6a887669e420487b18b11e45a96b4ecd58092f44cfc96be64e8ec150f0bd2d56610e88c9d1d548a92,
  0x2647cc45013461213743a13013e49bc463a8f5aab47c923b1a1e3e515569094a5920ef21698d5484f92f45e9111f4f910b01338bd3565a4dc58dad214ecf984b,
  0x9a228e889ec84a65228f69888cdcf90fe39a4e33d4148ccd424cac70d384851909454975924e4e8f7d849c99599f254b5432cdc88a12689f28eca44464e628f9,
  0x943d8a345a6345231d5484a858c55770cb2f2f6127c94531c8710ea3265232742ca97da3c938629743fc4493c551e0e721254212d58192a7f05d908f22651139,
  0xaa6566184bd1f25eb1459a7e8e8930bd97a827ca3ab393a1662986b50915e96a12327475662ccc712649ccd96a673f62c15463e5a611564a06c53447ca22688f,
  0xc90e21ccd10e4153279589921930921e5a99a0714de12808ba9c9f43da5e594bd84ad481c3c64c164e326169523a206c58782458a63a430964880aa288c750b5,
  0xa944a8e2911229912309969010ff09244cd3eb2490893a9444b349115d3e64e90c14fb3fa1e79598913542f60a7d8fb415221acf6a520aa3628a32c5a2c726e7,
  0x59a3eb5454a4f375a9512a592545493e50b94acc5192726e94c750ed134c3f90b12652ac4f254866c15154249d83fa169522a85a249fa459a21252a7f279e83a,
  0x2a4424a95ac0c4c84ac9d0b52c844c54a848a53e5092124054a40
          ]) (by decide +kernel))
         )
        )
       )
       (br 135
        (chk 9 5 3 3 5 16 (p512 [
  0x3d3708f2e6176f212a897a5c9fb594452d93a7d6621c8149c1bca13b8814386751e40ad3359397749d2d88acc37a2244512598f33117243a5244c8c50b3d36d1,
  0x3c2a59eb9334910ee0dd122b63bb34be444cf93a7c415274f92299658a122c7b2a42463a9916a50b3cbd0f2a195b25a889fb4f9b88f2e484a2296949c2ad50e5,
  0x8185cc9c9fa864499f379a89529436ae6429f4db2c20ac350952588b10fd61a86864c4c71861e58e93a248891155ab2968aca7e40c25311865ec44fd44cdd3e3,
  0xafd2a479638ee4dda74f09adb47b5261231e5a8a852cf484a0a7720a88a25153c9111ab35525a621269c1459a62cd45643274f8b14145c95b210b914a44cdd29,
  0xf508fd328de7318a7e97d1624eb92041fe4e45c0c379922b8933564f3511659cdc3bcfc1cd27848d54566321678fd40c790f2cea42ade2c3c9a6bb9dc454a0a2,
  0x2448de0992f8de793d8a9152508beb11ec6f0c59e8ca1e46f28612285129947896a1223d6253d4aa11625990b4d59a628a8ae69bc9e0a25489889e5260c64548,
  0x93317e96a4bc38a6cc714a6aa25722855b1426aa958a156c74d431e2a989094554aa10a5226128aae64e17c524f27716a8713643cc45249984a2a96c9d669f0f,
  0x4aa422646f39912870ea4c86b558a545a84195622b54ab90892b52aafb0e9b8fd254ad588b9a09156aace6212a334ad315564397359c240d6931593b1c31c9aa,
  0x2ad4388a428a88f2858656c8b1425c97a628c54d522a51323b86543832a55163c8c548acc38aa25084f2f50288850994ab2f48b4c859d652289848ab21335484,
  0x8aacd2144450acec31362b4389634910e58a656616a4c912b34588b50c248891159a122cd7a14743accbda48a92cca5a7f479a9355dd1590cc4a0877
        ]) (by decide +kernel))
        (br 99
         (br 151
          (chk 8 3 2 2 4 14 (p512 [
  0xca42425533e7430120a3e52261b444254a82a86c51534861285cde5a26ea792c8191d2a515a784fc266ecb1ce46a122a8582b3b8cd21c8949ec2425279eb24ab,
  0xccd11968ec8e6e10294a94c35c9bc7e92180852ab66f16d96478fd2070132c598b318b5d5459624603090488ca7ed8e131d0a54c59680c866e29ea1c250b4147,
  0x5b48d5b2e614c93a13672dab6a587791b2c32884b2d015990991cdc93a3a689093344d67a474eea52a59631484a3a9da
          ]) (by decide +kernel))
          (br 101
           (chk 7 3 1 1 5 13 (p512 [
  0x33ee222c4a0aa3051326a89152a0b09277230fe4eeb698c84b1a4f1d2a69094182a5a91c46be246329fa93c269e26a655b44f96249e3aa1087506c6bbc467f37,
  0xfd457d8a54c65b5f2134f0cd2c6124f68a2c4849949f9386f2a6661629ac9c48c8cbba762c54193a6654c551d50cfc528919b4b92960a314991f68909ea58492,
  0x284a51475994afb1635994a1668f166989
           ]) (by decide +kernel))
           (chk 9 6 4 3 5 21 (p512 [
  0x954207f9f9dd56ad808cf132b327c2656679254678cf2261256dfa1fc9159a84ab688d11b46289150602b30cf93a165049120602334529329ec0566a12ae3b37,
  0x148289e6294230cca8f09e325052245091291859aab308f818889aa64c9e7e40d4fa691b49e7a7ed047daf4195416a8655e885a46652f54a2de9096d320cd85a,
  0x6a16626aa52cec25cc14bd2b6422cc9f504af859c24a52dd4c6794a599532130cce90b3cae454cc317b3f84a9735888a514a66a2461a1642cc3cc8a548a84afb,
  0x33c6793e528caa115ab93144fa6267cfcb3224b19864fcc53bd4e121633f99e50cc59f93f099193d52c62a4f098d85ea6213cbd5470248f570942c7ed2c6ac6e,
  0x2b910e23c912647cabaa521735484fe22ad55368a454fd2ad2aad7da9e5042bb245c95a2862a2ba43a9309a3a02a0becd128e8aaae87272c252d277e9314cea6,
  0x2a95478953346f2c4ab29452a64fea1212a28872843baac3562a6f9f8d5264a0aac48a825062b5f5bcfec52e621d562df3d18aab1fc20a55429f13e1952aa296,
  0x8cd1a1cfc15ccf298c5335a233d6112aa2cf592264a5016c968f3294644a542b9520ca43a54a9ae9fc4893f1fd4b451677e8559dc4e4a5559be7e1facd0da3f6,
  0x2e4cd628cd2e55d9ad8e6619a5cc25451fd863ec31612a0a0a416ee1e5051be02873453b30e51431613635ddf668c8d66a79852e4b6a1c8490921cb3476eea7c,
  0x47aa650ae47ca6aad1513f6c72350c4266a549733320ad11355c99a8498a28a5f172a9bb88913ea12b418b09514becd1452fae6462e42233d2e4cd2fb145c96d,
  0x9ac2466a84c3116
           ]) (by decide +kernel))
          )
         )
         (br 80
          (chk 7 3 2 2 4 12 (p512 [
  0x9c0497b2e43371092455a5ab4452d963789b688ad26cc33342d597614785ab463628248acc4f92182b2c2460a5ab466e10258c251509ac14a59e8ca4dc057327,
  0x9a952619f2fb27e14b0930c8db368e2e53f809dc1231b3ed36a191d415526587d99a8e8ee80880ad51d334cb4fc266a0fecd0fe4d9a63bc2446d05328c96
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 16 (p512 [
  0x4432e7e969a2a2d2c8e1a33f32daf4b66f435a84c9376150ca1cf4b0899448ba8146c8a94d50e422067e4866e3f66a26606cb6485aaa490921a18954dab5a727,
  0x61505479f893264a5254a996b2c2a6829095a5e935584b0af5415989f2c35512a3990ea2d9c4251d5150eb3688b6c251150596444bd3465b37081a7ecb2a6a2b,
  0x17b512a5f73f1435ab4647471365285e912b30a35eb466e61d4b115b0a8b3f296b0d45091094150ed110ba5d3d2d0953d96db391da093544468a6a90c269611d,
  0xab53249b84a0b2165cdc828fd26a294b126a9984836a1d72b31352f6125cab42a6b384a2337262425f25eccca5ade1dd5a5ccbdf64dc26f3584a22b5688b1acc,
  0xa2b4a32168f5ab44de2a6fd4e5214449189938c2484cc4a9a4248cb58494a23d4198c059209384a22aead42a5f73f324409222d5a26493e1f66f325fb35056a5,
  0x57d905444858ff0923685c742e61296a468dacda227f1b42c48d0b599868ec144b4a94d98616654c45052964258c9b1fc8b24261aa66a4f484a62b35ebec28d7,
  0xa89b13659c24989091375157d6626c88aa484af55b3f2125a952136cd5c9a62ca58c45535055b2121285a0a3356a09efd1b4cd5c8b31529096532cc4b53355b3,
  0x48e2afb1494ce122cda280c1480b4c9090132d9237856bee66136fb3254f476463eda6689de7f6712a5ca42102a9152ad1214d65e8586321d414484f5055ab35,
  0x4856681b2452e8611d96196a5335925b4b5111909f284ccd2f7d884becd182cfc2a9922b545335057d8fb919a62b465a6633b24ee1234be02b332c5299ac9136,
  0x294b30962d8892b5337dad4
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 152
     (br 142
      (chk 8 4 2 1 4 18 (p512 [
  0x8b4c528cb196979fd8e4b5fe9b9ab234b95134c5295259cb4568c352c848b8cd28d8e3148bbfca969852ae61e2a481952d394c54d1065529862930f94be54307,
  0x86a48c74de22689f343252619f288a6e9b253510ca132505173fab444a42cb30d8e225696a94b7f9a32d15a32c57d4a1dd5a65c862a8892f2960625e8b5e9f26,
  0xa099e2e466b2d8e133217f8999bc8d1a22ecb172a93445ee92818ad22b215cb3c979034847fc549ec455a35445ab445a6d7268a3c62be5a631cc3103266baa09,
  0x243235c8cb25a51a5f371214f95287116977fa6c97a5a14a4cb1cb950acc0e262c557263a6e334b913d5cc44888c52b51693242948c721c9f5c98b889f2a54dc,
  0x31c26642ff18f2f1ff171a62ac50aa48b22e3f552b927cc531e6e65863b147fb2e5a8f1a64b92f54a427c8d5658d3
      ]) (by decide +kernel))
      (br 150
       (br 144
        (chk 7 4 2 2 4 13 (p512 [
  0x319e23d2e508f987a6d5a41ca1a6ea3b3d5f20e7dcfc42d4384c3cad92a84c5d6611a4ab1c8f6589568b344fa2e4ce124256625c8792e43da643e8699c255ad5,
  0x41c29b07a294b0914a1f6a5b2c04848cf29602163093e60e9b11e26f073e51b4053652acc2cb074ab444054a41c8ba1e3e60f0b4dc7ca8b4
        ]) (by decide +kernel))
        (br 139
         (chk 8 4 2 1 5 13 (p512 [
  0xedff1515f3fb347fa7e3b99659b552e1f68d25c39b44b319a88b14a0962316129b9f2a14f91112acd15266ab4c92cc66a849ec2459952a8a2a3251550b151f07,
  0x8c30c8749e1e1bc2e2a69a229728a61a227f9152cdaa0fa449aa50a93152f4b352a7c8a98a2b55229e279fe88becc910b3fa66316127ca858e2b44ab4d0b3e43,
  0xd485a94659519e8ad4f51251b54bd12a52ab6549272948b6588f49ca9508529623759c5461c44479574fd1b19658942a934e2aff27e5289fb361e5e82f1dd575,
  0x569
         ]) (by decide +kernel))
         (br 104
          (chk 6 4 2 1 5 10 (p512 [
  0x4fd29a33ea64451b0fd9ba370f49d7a12f113e59a9518e9ba468da4f451a63146387da644ba3e7ecd4a8c50a3d2ccd47af44aac6127c85ebe466dd4c549e8b07,
  0x10f66be
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 19 (p512 [
  0x228aa65922f5493e5151379db2432bee1e0ba64c55111414d99b5f1479da4f0f4ba3e0e0cf939113f58e4de36950ad63a37152924467eafa9602324c74058ab3,
  0x2b279f8a10de6ac3ca54f8951159fa1e9710e9f0958aa1224685b3452993153f84bc9c4aaa61e4549dc3e7ec74dc5288b3ed9b11212524798aa222227d355152,
  0x6393247aa2549374753e1e0cd63b554517c95938859fb27236cf212639fb0f14a6aa3715a484550b43d8f274deba4dea618f1126e43d1167a6c639aaa927a556,
  0xa472722aff22a2561e918cd7c845c4509314f25654124f093e54222287a4ecd24f154252f070fb8886d4c8977cc058e3f42658e18e47c54fd3e5f69540552cb0,
  0x251a1e50aa67e31d072233f18e26e63cfe0f4b33602c52ba27c9e99b078799e27ccfa2aa651d513f5432c62cb1154e873f48c7e94f4fe23370cd51d5d5062a84,
  0x8dab0719a20ec752c0491aa68da1e9b7c88d1f250a8c951f628c8f21eb29b06b7d8fb5e83892743c550f9fbfd52ad2124f61e918a327c6694150b1c889164459,
  0x879f67f070a52f67e7f9091f499132a1838cd1bca1479753f4cd9bc058e19ac733c67a1f43544147b6b1daa4ac9c5254a1c549668fb5448d132a6a8284c9c63c,
  0xa1c45090db273fd3726e7fd4c111aaa12951c45ed8e161b53793cfc52bf42659a1c4950faa38a8a0cf6129b8a09ff15a496353cff0cd88a2a7f8cd189129922a,
  0x992b2a08b15361280b349194afd2a4f911149d152228dd4d2a3888f21e93a6f094547128e3562a87d260e2ad3f27ea9883a951551d2c3fe7f3d808
          ]) (by decide +kernel))
         )
        )
       )
       (br 89
        (br 80
         (chk 7 3 2 1 3 12 (p512 [
  0x7849320e2c7296026587f17d2709b8da16cf18e9711741c929f7d89f30f5d5046792e12e63c2d2758a824fbee1f1514a4c8a52c64e254c7334b187897a9602fd,
  0x54c46d93012e4cb4a4b1345072833512
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 20 (p512 [
  0x108b3f883c24f997b54bd315924447dcf45153d979274fb5483883b34fd97b1d2e1fd4f4449f2f4349a25ea8627d07afa5c53d8ec98b8972ba22df290cf61f23,
  0x1163a2e83cdc85a9a1fe7a3ed3d4559f1b64c04849376889bac694c6e6a212cd9081fb519ba8f630fd8d8fd88d7c49cfd4d612889277cd3d8e41d3e22284bed0,
  0x1142c908f33767a5e17252c5d3e5f463a0f2f3ec97c0caf9359fa763ee5f2120f110a914a89639362660e1aa66b1d459ec9ca08a515f1f54a8963c5c668d5425,
  0xf274d4bd8aa231717a7e8d51223ec3d0784a652e08ac9d1e91294b91091f29ac3d176a97a9722a6a83c97aa58b9fa6f4fbec334875291e294a34c88723d2e3c9,
  0x28a866b548aa36a9a958e657e893a130721266a2b0f172878ba66a4c24e123f652909f28886a9fab91fa958aac445616b1a4e1aa47b349126e1ebd12f43d9a21,
  0x2e1e53c9b8db3c56887cd50742d9e798a90b195614dcd50774d90f46e2a8590f9790b4d51590b3d7a2533714a43d272650e264a551b1d2f2a65455344a7a4de5,
  0x25aa354ad1aac9032cfd0962d0e5b4b95490f214b948452932919a832aba9ea94ad065326dacd0a34f67ea78d3091a1a791229499326ca58c6e4ec727e26c3ea,
  0x3762b244490b52884be4a542d1167893c5d0b46cadc468a24f1743c49d8ea9c25111099aa4e90c6e7a31d1b43cab95aa529a87a6a2255126e36838a6962c793c,
  0x1273351108b5c8b114c995251f150991ab093887cb55153f9152f5369712724265a2e7d8488bb34bd224d58a8256128bb348ab5488ca67a42484a55
         ]) (by decide +kernel))
        )
        (br 77
         (chk 9 4 2 2 4 16 (p512 [
  0x28c39088b7dc54fd878ff22a88c1c90a2a455117f91583bec4aa0f0f1fe80a0688a1e83c8d7a9710a56946888b14bc99933230de4b91e4fa230f7e85f2e59ad1,
  0x423999e314a9484ad4797b1583c3c2b60e26e8b3fc2b452a168b8aa12fb32c454cd5c95a42484b54576be7dc551681c1e42242cd25206ead6ac1cfd7c894be45,
  0x32642d53f5fe1299bc24f910e13d9e81c066b2313525ea9252f92128ac859e478772b4cd3f54224f2127cacbf4cd5c8ad23c84ae427e525cb14bd19a528f254a,
  0x70d36793e9b84dca93e4eecf27df640ca9152cf27ca6a073d3e60e7ea848195f4051165972315427d880c248495a379963ed0966c8511679fa2026285699701,
  0xc80856aa452a6b218abfd72fb1924dcfb9092919b21162b912a9388d20284ab6427cb4cc9678b92a4bd25e2b4f21aaa94388d24cb990b4c8a8be9bb251e2353f,
  0x13748456c9c9b92132e4e27cc543bfc2f4a97fb249fa2a9792f21d5251df242d0945642485470d59ba3c90a1dfe2a52124257242234ad9f8cd4a4fd97a1c88d1
         ]) (by decide +kernel))
         (br 131
          (chk 9 5 2 2 4 18 (p512 [
  0xf6284269ab0b348ab1481a2f292126192947be42b31563a027fce54212f3fc958aa5ca098b03147565418a91145461cfd8f0f1aa1446988c8c48daa8ac85733d,
  0xfe18f159f8cb405233e62e234a5454f943e42d528e1fd4aa2a12889274461e31d0144646cd5691143c8f34c29b0f63a94c918643a46a314a88a52544c1256469,
  0x939f632c6a8e6891c4c57cb364745242a298e3fc4f8eeae9f24492aa52c5aa4851111a7dd448aa1294c9d9a2868b22e90888bfc73a2b4c88c3c1170f48a028a9,
  0xc852914af949c8bc04296425487f20656ae59e1ab2114a9514b032f52e254b952c6ac8481a425eaa51f156989f15a6b17ad33ec57d5a5c93e7fa5cae97af9266,
  0xed313e5694a588b16395227c2a48b468e269987034386ab0d4790c3c6298e9089fa9387255f6cd5cc54849494862a444b910b88ab44491156a959a59d2f15a65,
  0xb461ca60657e2e8f12645b1c608e243a7d8a2355d28c9f916ad0f2296b3170a54a90ea910b2c54b2114b529524859e3b95a3fc52a55030be65cbd2e15b034851,
  0xcd22df68f28625d8e87903698a343cd354ca55a09fa12c963bec485fe196b12645f554d3948ffa0ab40053943eb2648c97f94334d8700652a5509171463fd525,
  0x34cd53ea025b5128d528a543d9a18e992aa711e46783fcfc8b639aa8d18f0f1677f95281b4c458ff22daa13c4abfdf61ab4349e1e9704c917217f8d587875424,
  0xb36671715aa895134cc98b92f32ccd7c98b2909784a0251d0f54411f5d46c04f956887dc44fc050b5c89764c845895231c699555b4a9ae9f42a5168b89f33d0f,
  0x524bd1266293ef911619658c258e54c8c7f97b58e4664891
          ]) (by decide +kernel))
          (br 128
           (chk 8 5 2 2 4 15 (p512 [
  0x16999249c8b88769b541f69f325aa56a2cc515a97aa5fe4541c4a98ac5c54bfc2952e3cc9c1bd0e3ca658e45c3fe9a3fcc78bb5431cd59eb344258e6abf646cb,
  0x487c9358499a254f93249f50becb96398a0cd56972fb28644a7a7d937335429f3262e45c25d164389924ab4a118aa68ad284c545e6a88cddfe8f25e24ed58b92,
  0xab4591111a5291667c555245c9545422f356aa22528fd8aa253eb90952958e49c994d4a52343e91a9f8a927146997ea8484895425f62a4fb13e5495d72335426,
  0x18c77499f2cf1279f9fe3352a33d7a0faff458cf7c8ff97a5c1a4de1887f13e9e294f9355156793549c93b55fe49ca97ea1c296422664b90ea56389a9aa7ea94,
  0x13f3fc42cfd379feab115335229092a7f07f908f2991fa358f23f9fe8b0a53fd8e46952
           ]) (by decide +kernel))
           (br 92
            (chk 8 5 2 2 4 16 (p512 [
  0xe6683549a24ec717dfc5891a4aa3d2e224d54fc5c4b875678ab8ba6a1d5525856d22e9aab4895292954c2370f46aaa51cd5fa0589e46f1455ac7344a32ad9b11,
  0x8d55d8e5093ea57e854a92a53542a495569fb5918e7ea8c568574a8f28d8a8c766cd42c451982652241e6b22966aad26acd8ac8458ab23551e1b4ac962a530d8,
  0xa4d04589fa52d745284b8daa9ac4cf56ca62a4a5415d4cda2b1ca98ce688a523541069564a36a92a52cfe2aa90892551a1bc87a7d270d12b50e43d2797a34194,
  0x11b43ccd21254e36919612baad94893d1c9f9fea4856cfc9fa934752d6454d5a
            ]) (by decide +kernel))
            (br 80
             (chk 8 4 2 1 5 18 (p512 [
  0x3d8e4bc5d4a234a9a96a57f89528c9e861d2d3d63bf653350c94a8ca0fb7f17c0690a5892ac72ac2647132d3911a8f272ab9fac6cd0731f4e231d96ad8ac84f9,
  0x586d1bd09225863359e31d3e27c0da3fc55092348563b347e9598799ec312e61c5d3211a4c8718490a44b1d922ae2b4672662a84b34792548aa369ba7c12b7f5,
  0x2495aa5254a30a59ba4e28e92a9bf652c70de4f95aa9066dec3254166835b267a1fd6251cfc6496d939531b216529fe8b6388b116c73fd2e2c53d4fc5c454393,
  0x3f42c46692ac39f91643c4acfe861873f43c1fd92a5282ad469fa11566a7b095440a56593f6d5062b3f93849d9238c554d29aa9bf6363f64629e
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 18 (p512 [
  0x1cbe60a7a99c9dfa0fb0918e3e93591bf4ff042e7ec733d4a235ff150b127a4a88742cfaa58ac5c3f4c784a1611ac743c7f98f5926aa0cf62a5662e90c9d969f,
  0x5521444fd1f21bc3f6ee93c3d8ea5658c725465a4e21c7d188758490f5e8cd12d2a424ff09532d0e6693516ad8aa5c3fd239ba4e45e2229263c6c97c8c97b0c3,
  0x621fa8f518cd26ad5247113e4669232f5aa0eacd8892733df21f2cd90a54288ea4a8b132893a468b909b692af96a9fe710c193927448c791bf55a0c743e128bb,
  0x77f98e84a647fa2d2a8f8a87d24ccd294a911b9ba1e2c4949f543848b10ca9532c4dc568d5291b4255d93b1dfaad26a256227c89a49cc77e8cd264fe11ea9bf5,
  0xf5589f9fe8491271255460deab8789546c5292a6d2125591a893f943109469c49512a6545b1c46d8e5486b2a49532d0e2a4bd49b3c153177f99a3fd0933445c8,
  0x2847af4c79ac25aa3e47c9bc8791b84a233d2128d8f993cd43290f4266b2114b4518e97a460caf990b3d9a22c3892aa914b45953210de3fd4f8d8918484f2b66,
  0x3cfa1fe8d44846952f90894396254c55aa10f63a95277e87d4544549137a1ea52559acb11b9e84799e23d263b50e120e29128ccf0f931d1a18ef954e8233cc7a,
  0x46a129513588a1690a12a32c49ba6a1630946e4e8886f91bf497a12cf2f4ff1216798e1fe873
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 89
      (br 75
       (br 139
        (chk 7 3 2 2 5 12 (p512 [
  0x52526391f3d938cd5450b838fb31c8f80a44515fa11268a7cb1a48888d2409111aafd43a169f8082d6168783ae449cd14dd3e1227f07f4092642e5a8783a1f1d,
  0x9526e47ac443a4f0f01e4f5426895a498d11ab232853f0103c9fd0b43c1c6a8d51929bd8e8649ccb0e23553eb519266a84838d54fc8e03091622849
        ]) (by decide +kernel))
        (br 142
         (chk 7 3 2 2 5 15 (p512 [
  0x3e872f4912e64e43c91336a30906e2f522993185aae421d6a7f0b52664e43a7c2b5228f8592d43c84ac4872f630a0442a8a5cc44b526eaf8b566e5e87c8d3707,
  0x1e1f93f2310221d3e225014cad68624c938d61bd0d5110f4a51113f435461214cf2cd0815e962911aa0e280b552651a1cfe0eacd2b45e99443887b549f3897a1,
  0xd54390a48a6442443ad53e354b14795a212d526ead11156a032d19aa12
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 18 (p512 [
  0x8c6f24cd541c6a97a4c9f612454992f49f488b1454d55cc9c12c63669fa037cdc8184d4d7a9b25a11dfa49e2a49d152aaad4f5aa4f8969faad244d14ca1df70f,
  0xb493a7e3cb3551137669ab092e50e4248f212b125ebd12ab94d8fd1aa5752f525fb0925a9f949292fd1fa94aa29a9aa18d3f8b266125f0d57ca169ba0e2c5491,
  0x92257938b53ecb15cc543a9492e562649021d480d94b52041a475669624a8fcfe2c44d1327d102889923f38c251f0707f424b9a192957c2f23c6aa7c49ae64e2,
  0xd0f2707da04b16681b5f6b127ae5364050509b4099258a0a3fb3480ae42b482a44b993c2c5884cc04ad939722c4c90b54d961554af272e6bf110ea7d90b2544d,
  0x888ca4415aa94c8c3a9f71515d3ec4f978ff2112f8aa22254adb5890a46d519a649ab2924681a1856b56a3091094a5214569250a024455a3240acae7d8d73f4b,
  0xa44fe04327cbc9f1ab271518482b48f2722a978ac9149884b54d67f19a6a8e227866becd51848090a4ac24fe632024f94549c4453e97c557249c9f265230b43,
  0x2e4e15c930939386f4354427c6b18e4e9d9a226eae9aa570d540a7c589154f8c72912f93aa33b0de123441ae127dc9cf2cd15a668951d4936386e254ca424d14,
  0x84ac423d5a999b84a9aab12644c9bc239fa264de8f10e27e5709c87589fe4efb0b9244cd0dc9799a13e5a4fc2e762d48aae4910951b5723346d9498c5e96a66c,
  0x4dc22e2a889156ad04933446a864b54fa10ec94ac24912e4445292fb3e1ab35919230fd259111fb23
         ]) (by decide +kernel))
        )
       )
       (br 71
        (br 142
         (chk 8 3 2 2 4 13 (p512 [
  0xecdc9babf41838bd264931454bd07a5a6e9f8b9274dc4588126541a2c1e5a2e4c51aa991aa354854f8894c89f24ca967ad451926548a92653d63a5e4f9be0b01,
  0x142169f24d7256c841aa815c937418a84d9e4909a287132518fe81849f227a9f2825e93290cde22b50a1c9e96afa5e504bd9b8b916c938fe90d75093029d9165,
  0xc53366ed113662ae468916892524f4a198b099b8c55c87f8893d344c538c3c878a0db66e9e84da1eb94f6923
         ]) (by decide +kernel))
         (br 131
          (chk 9 4 2 2 4 16 (p512 [
  0x21c4c52224c959444f27d92d8ac9c4aae522314ad3ec6288756c9c6296ab94d87f1c5290ca5a97a648950b4bd62cf4689f29f936192a3cbc5aa1e867dcb6130f,
  0x8ab94883c9f53d18acd0654c99a68a450e11613e43ad49ba64f90991e6bf2193c053d09f22a7966ae537050fe2b4524aa38cb64e6282a6533b49c8aa0a629e57,
  0x3352ac9948ad2544a9e4316124cb243898a1c4c5849494dad4335495ac065b151a22a98a3153ea48553144f9d43a9ec454aa629e5723143258a9e89980c9c859,
  0x4cf88b344cc241f66e3352a62b26032d2c60d52f69a9ecfd49938d52665e0da9eae44d98b09a08cd172254ad3a99b277d94313d4da12d56492116a4a95afb091,
  0x4fb8b8c94a4c588cf44aa2e26e38ad4c98884a993113ee4e1328b85ec509562a922044aa6e7f3164e13e7d38ad44892924c2f1f4ca5abec5255a629929b8483e,
  0x1264d95ab532421e8290be490c041fc9b84a4e7ca524049398a9cd2d9a1f321425f7451f63ee962d58a324f916b474a4d5406421fcc529690b2
          ]) (by decide +kernel))
          (chk 8 5 3 3 4 14 (p512 [
  0xc8a08c94d8e2cd9fa431b0fb4b59a4592d9ac466e2e4cd19a6a932fb1125c9bc3ee4ec91aa4d4d537866a55930963899212c927a245f627a939f6b543a7e2f01,
  0xe5113f62e9f216848b915e96425924f60a16a47a18b58b5326872746ca1cbc2963b32505939bc90a5a48bed0e236b3a5e873b9052d45ac2426d095ec842f5052,
  0xa3264be2b464a92912644a95a3c8cd2b49948a1c6f099569a23f852499329924b4ac24b993b1c16b0b3f49b9b85a9aa5c9fb3712252e12909fa8ac9e1e2453d3,
  0x6522a643374567ea38a93f40f86e470ae2fa6e362433f29e4dc6e5e870952b66a3f9051bd7221caea36fd1fc4a9ab4913d2b50e48a6612524cd3f4b92124a972,
  0x1639a9524dc6c42e6a4f4cd254b90ff354fe3615a88933099485692acd0dab990cdc4242e
          ]) (by decide +kernel))
         )
        )
        (br 79
         (chk 9 4 2 2 6 22 (p512 [
  0xea469a95f48e7a2e4d17dc9d6a0912e5fa16b494f62b2713946e7a44aa70134485c1d431712f5a9212f46291544902b917a908b914a5e9e64e17247a7c3df66f,
  0xbd5a9423160f091fa284d1316522d5aa454fd5cc9e1efb08a97aa506d8aae5f6212c52950b18a239119b94a3154391a1ca29073466e9191b4d623012169abec8,
  0xb92948497282b54bd2be2e49e9f45c9d49993c5484a0a4250248572425aa1675cca52109540a43278aad410b1b67eb98a93f484d182a860e454fd1aa4f52d354,
  0x7271c4fa61e122d49b42642b917248a8214a5d7c8cd1a31d4f612264849325b43e2b2950c1c3e9aa5e86310a21e03375a8775090b4bd7726c368fa7ecdca15c8,
  0xecfca0d75490b94dc8484b02a6c766f2922222a6aa052926e3a13d4547b314fa40c449b5c8b923b230fa8109b2d849c56a3351d4250523a49e0a4151d8a8858c,
  0x59722e4954d9230cd0b43c8441459344fe62a1655d4d9b9ab2d2226694a20ab9154a527e819a2a4e1cb621cb90ecd587888a0a84a549ea0ab991909534849119,
  0xb96ac9c8e911475721fd030907b5c9ab0f1725167225484a82b928a5cb1f49938b942481c065f1518a6a90580937354a4ae6a2355513e536415119ec8c4092a8,
  0x471025cb4455e4e5766b3d5a881174712654337126888b96888121c914c838936b9264d10fe5c9a28187911282a5a924a90120acd2966e223052164dc753d5c8,
  0x3448142d1b4bc2d9a24392746e7b41023d0c4d56a689e43ea864e3448da1697ad50f050b68dcb48289b16a50c9d2f5ca37231a215c
         ]) (by decide +kernel))
         (br 99
          (br 142
           (chk 6 3 1 1 5 8 (p512 [
  0x1344f2e4628a531573051622654a52c3fb2e5a415095be46212499fe6e2e61ea113254a7a5289935493294f21099ba4682a9417c6f52a654301
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0xd31425612829a2204b12b4a9295f642465c147d8fa52c5543270fa193153e54222cd182cecfe1e462a4c628a51a27dcb64e454d15c91601b97c9d4f849de1f07,
  0x37c5d4a414ad67c9c9926a15a4cc9e2a455534ac25430122a66a160c98aca51148e768490920a7b93896a8a6292c285038acec16cf7279791512e7e14a84a22c,
  0xbee2ea51a221df6b90fe2651182a464e19f4113c7f244528c8a64a59f8fe6f12f4a9164c89394acd264fd1f67a3ba46c98493f12c4dcfe85d6446d0a4a9261fc,
  0x42e0a0a6a5414de42c97c5c458879e912951724542f93f8abed05529266f20a6292346c829934596a06796689e9128bb24c52b43790e4f60a1ab1557c7f7d83f,
  0xca5840a94a137a26e21e4d12e4484ad529726fa283297d2a15ca12b4a92c49120a90852a44204872ba56120f2952844aa965b5d1224a992379491b543293fc9c,
  0xfa845298a911493167e95849fc3787d4c9524899252889244c93b8cd05097d2244a94d52983714a4c99213a1c848a52645caa42743abe509bc38854b14b943c3,
  0x690b43d379089fab462a9462a2c810c55296264a44528de89122244be244e2a1849dc45e462849521682a465a21e42215151aa64a542c65a912c82f1f8c52242,
  0x7e888b154a58d3c328fd42d4a48d15725146915a484ca8a98aa514a56a44659123c8e2a114f1fa652fa56128b29221d639a865628575148799ea7cd48aa0ac59,
  0x93f90a946295a993785ca16a5324998b89aa429687e8ee9ecd0992552130c2452889246125c9e61e8714f2226f6294f1c50b508275690b3f46a90e5f4a865254,
  0x17c7e8aa5c9326f11544852616919234d4aac2cbf3f27e9a8c53f64696a433732884cfc48eba1c6533525290c2cf2424c91f242e8a356e242cf988
           ]) (by decide +kernel))
          )
          (br 142
           (chk 7 4 2 2 4 11 (p512 [
  0x9136504d18296a792fa828a9818b54253d90a8572444459a305212a0854ae642688cab5212388ee525095ca866e32c68c154124e62e770f242504d182cde5307,
  0xf49b0baa193891c24d197ae49fc6c28d3d225aa2957296844a7ab510a6aa2cccd060a1745750cdc2254a10e93568551c67a11282c04ad1c50f3c85b516498caa,
  0x13251927286ab90f4144a7ab520a8193b55e462d4a54
           ]) (by decide +kernel))
           (br 155
            (chk 8 4 2 1 4 16 (p512 [
  0xd0ae97a1335669052a29ac24b9a28ad414712a26ac2488a0ab983882bec91a5f435445e8d59ac2466aba54ae6024d45ac6ca19d868c15091095e972abc064f21,
  0xf52da4a2216b0527a9692d64d2496872a085ead4ae97a5aacf418285760d4164cfc82a5a2d613532125c8b52e60a64cd45060a2065aa180c9c829359689ea6d2,
  0x4120a84cd572546224fc7e92f2e4d59ac244d6127ecee023560f231054d4fd84a92839a32920e4448dc0507669110822ba226add54911250a6507406132d20a4,
  0x35551516129c8829aa57ed69b2a67e0d5a49328921e26e12356c6cd5166a4e4a0a0a9c9643f952082dde8284b34d54dcfe031b20a2c49a9a2ad20aa1848fd425,
  0x28a282fd
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 18 (p512 [
  0x850b5a92380a834316a808de3ea827d8a8bed0128d373d2469fa5e3e60f4f66856c2c4ca526ad1d0119307848f919a7cd24a4b54a4d1483992a1aa68dc064f2d,
  0xa508b5415099e90f4862ab910588a2a28291ad6a34521e4267aa2a223250f4862a3e4d182ca60f2725e8389b20256d54808956a90b0ee53071375b163a4cd42,
  0x15284c91aa828b9415126890914cd1a9d545289fc55215ca133d2824f60a64d16ce17252ad4c920a509056ac8c9f9a2415aaa2d2e8625505132528a59ead4346,
  0xd44fd4d6c652480cbd0f2934741e12264438ee9b58d494f42e60a81a1307a295727a88a130751e7655d51444a8d1c84cbc84c1e9f230fa7e8d5a485cc55099e9,
  0x8b3d2e772122a43eaa509a29e9fa22ca4a12454fda7a1d7233497a6d572a54f42c15e92a2a7b3b0998ad0e0f29135aaa869ea0e5750151c7dc1d3641c949214d,
  0x39428115b1baa85ac06b640446df683a6e924043555a8751ca2c1e1212a83884a2a652026f4da6acd1f688a026d5c841c8e87a82cda18a2a1f074fcbba031b9e,
  0xb767172a1c1c978a2aef092aea3cf4b186697b4926612a2cd4a49495cce5f71b10725e8
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 71
       (br 131
        (br 139
         (chk 8 5 3 3 6 14 (p512 [
  0x64450154b2462846aba688919e99ac52e61280866bec4ca52c5192a916b0b12966a022a9728d8a88126ec34e49118a4f4755aae4d18e9093fcd109ab12455aa1,
  0x18c5a5a7da35fe972064de3aa085150952e67119e88ea234b2224fd0922e829f30e2a27240b344f56366a7cc31a309212669171522b1d96b146190216a952f54,
  0x1535552b90873691a7f916152ff0da849fe8733532ad1fe0bd2668acd6883367e4855994c5572fb19a2f48d569468588d5c85cc2484cb4fb1b89b9f6b525ad16,
  0x14b25e9c8a39b9f31d504859525873b2d16b3fcafc451a45616519
         ]) (by decide +kernel))
         (br 86
          (chk 9 4 2 2 5 17 (p512 [
  0xa4a5f242cbd05f125325895c2c4cd476867b2e8b511c668ec970664b6b29b19a4d9724568efb2584bb35294243f92ab12f458a1622264a693390a6ca91edfe8b,
  0x853d24da626c7b07f7da163094368ac52e4f4cd5a89b1452565a428fb1f62ab1468d3152b50c7aaa5a629d426c54438f30119a8a91a2d612954cc441eca92f62,
  0x1699674685096b1d688b5173213ec912849d99f015484db4cfb202aa915699f61f5014247da032d90cfca29018a92f9ed9d7aff22a5e9031fc8726e1e3443ac,
  0xd64bb010ee5889fcdc5f5e9212d4a181881b54bd4a850c74c512ad57c9492e47dac45c8959fc84a18a85492a993e4d50baa6a161252ad3146a180a4c13d3f133,
  0xd621b44d508fb1747d8cd2ecfcd390c542e9096a93d1a2b51a2a11a251c5d4bdb4be4b4d528f29a489124e66ca52af90952445ca3a8d122bd23a6aa1c484d169,
  0x54b24293af449e5a951363455d4849b7d877508969f67f34cd1314a12ed645e8b5544a119a6a9764347147258ba1330f19afb48863cb4a485ebed0faca8f3f40,
  0xc73448718a688b462a066898
          ]) (by decide +kernel))
          (br 80
           (chk 8 4 2 2 4 16 (p512 [
  0x3151094f9264890f556527f84cb1d099b862a650916a146c534eb633491424cf28e6e5f68884d2c2d4ba42c14629d442ac5723e48118a31612b913284b451b1d,
  0xc88b2a4b926d2d235ff0511a96a129e8cd236430129249e0a1f682a168124d72808994258a2c645a7acd19a8296227cc346ae64210969ca4b15060627cfb2d55,
  0x52d131cae9a2c53e41fecd07ca564e63b16133d02c32d5361643caa95ac85f1347b05f68c3d9a4f559335360d14ac9c629930f4890b27f270f63369321292a95,
  0x336
           ]) (by decide +kernel))
           (br 92
            (chk 9 5 3 3 6 17 (p512 [
  0x227982c3d3e1095a8f24ac0c77344c74b8d10d11f4ce254ea24d1126ce70540d622050f42c9084d28c5427d3b82c043e83b8ce9f2160b1d10f82a3a90c45528d,
  0x212da90c751516a68e3d2613f90c9cc57f86894b1ab350188c1424f054264263a8a6abec908792433d9bc0c629298889e8e636ad63a6a911144d516c819e62a2,
  0x5aa42c34d893a7c9b58c3c0f28542c955883699b214d88b345035a85ac3c5ac2cd33da5c444da49a1e40852e4ea0c7484a5e675398ea2227a8eb366ea0c8449d,
  0x6a82ec14a91aad34a84fa6d9b2109f15269945999f4cd0b0c84fa66c9e0a13e588db21334c78a9aafb10e81a4227ea910f0348443a4271206174e2794f8909e4,
  0x99e4546d22ad512788b450320a22b3f40d3e6ac756aa921662b1c3c89a27cfa183405023aa7c4fa8c9b8e885a7ca320625916758a813eff24d6a40a6cb120aa9,
  0x10b05524e9cc74cd4fad4d322a27b119ba3a4bc931aa8769c0c45
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 19 (p512 [
  0x549ecdd1d4fad44063aa9818308e2414f9288ea9f0c2425f2c931cbd08ecfc30ad5a2b39924451d4a5f263a3494c0c6489b8592d2d63a3e4c9949038a9e546c5,
  0xc2444e24bd2d84b456a4ed5131cd126e7ca6c52e7e7c9aa4565e829294dc9b344f95ac7456501889274463a475a2ff5488ecfc888954bd0f4dc9bb349b4c9264,
  0x9bc2d46058d550f88926b512782a22ff245531d1fe3fd023362207d9fc4461a04930c224ca244c261e081b0c1480a531d1111ed0f6691d7f887c7488c1466cb4,
  0xd6a7108121c80a6f115aa0a4053724f057fa345a97b0b4f87341442d6a9f21c994987f20a0e2814459a7fac52e49d5150484a4eb6cdd29093468ff0510288a5c,
  0xb5aa5c0fa39ad4954687b1cce29f84846c44a31114f9623885ac3c791964e406a2cd0715a9622d64e69c250e2f45ea7ca9335232d20a88888a8a7fad42227fc9,
  0xf2c60a4dc589053e53f431378289f5ac9c414995888d4fc3c2668e50e220b5a1c468aaca032166843d11a1a4eb516a933342f45ead64ea334c4a888d95464488,
  0x1a1f48d4a92f52495a6aa642334c31869517c0ea8d4f9864dd0166c9c6993f2a66e2db2730d2b298893b1e449e22acb0c54a461f050974052a329f2444236229,
  0x49cfb4cd295ac445ac9b97a919387f9261323499a45bfc733fa16b1019a550113244d45fe85a7c46986a30da099b6d45
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 125
         (br 139
          (chk 8 3 2 1 4 17 (p512 [
  0xa5086e5246d2f499938d11fd864d50b2025ec9c49cc39fc5522454c35c8218a6c316b96c9e1e40461cd4d51462595a15b211af1e2da34509a23443f3c9fdfe97,
  0xa27ca64b1669012029ea4e1fd279f9b446a4e35552897fab46a8fd0b16393e3fc58b1ca74f11a5498ead8a8d51164098e4fc544551a63bf47ea4256c4512b91f,
  0x113e548cd4ac54d113e54a25fe455013f4cd48b2c29e50446b0c40ac4999ec54d118701669f23f4814f84d446932409173d29a4c9168966c55fe3f522a112a1,
  0x162a32f4b52229699a5aa24445fe6d19afd1
          ]) (by decide +kernel))
          (br 75
           (chk 8 3 2 2 4 16 (p512 [
  0x998e2c46b96a5e94c243ea2dfa4d4a3aa35322dfe255773fc7eae4cb2b6225dc50b0cff0ee569972722e2a12d2f1ac5c95a9b93c2843f589dc2d4ff58a2d370f,
  0x4296cce221a7218a96b292b59330915a5ec54284ad258bd4d9056989e4eff24e5e96a659425682865a30d273f8facd3543bab4bd0c36697a5c95a8d848c3544b,
  0x22109142c385cfca393238a6646949554cb968cb2e4ad1b67f278ab1c6993d4d49f96e6e26cd31725092d4d85e8b927cfcb7378284daa2698d12dc852d066cde,
  0x424c38597b152aa619727e8809e4f920a5c9f33f15a5253312d62379865e8ad32d3309938752545894228cb14ac14bd9087e8ff3715a991b442c9642c71b1cce,
  0x10913661885d665e137592e48d51445a822b57a69c266f211366194134c4e26e668584aab5751b4ee17a5ac24cd45c4425a42
           ]) (by decide +kernel))
           (chk 9 3 2 2 5 18 (p512 [
  0x46d4a89111584a66025cc9c23612404b91328d212658a901668891948d2c5fa876383366a4851196a526acaf3745445501549a2871a25e85ec56aa9bc9dfead,
  0x7eb93366e0ecd153c7cb347e9f3094389abf4a09379aa026a867d550135512235f233e2b0912912b154859e66ae499a2a848aea6acf9b8cf484b93367f4529a1,
  0xfd3e42e62a84a6e22a4acd5fa9f878b527e87819b21829498acfe4ea395c27c75828893087f22c716686893f05468d127f274dd2a677fa844a8fd09b9faa6bd2,
  0x46c84895669de6e113090cd23636235352a52942c6690b46d873f19b47679f30524efd27aad90946899a344492a36a0a48c9c7f669497ec558e11a93c5466a2a,
  0x6a90c74f89554c3c6392731d1233537218a89b35446d524f91144a4efd15251c87c9d6a31c9f7e99a1d48d4a866bfd571536ae4548cd4163609b3361261c8501,
  0xfc564ecb1357e8c74fe166a826edb3721c469a6fd336364dc4fd0f1b9783aa344db36420ea8d3349fb54c70a927e369398efd4484f91ac724e6388d18f932491,
  0xd4cd449fb0f11111b445562351b44552132a9a98ab45c15fe639b44a88aa5562345775a99a09f34532235633751dfe293375484fa16a6a24548a963854c04954,
  0xdc889fa82ac40f246af53e329222d5262c68e136b143c24a29fa84824eb151b35f233512c72368899e4cc9f90f2146c558ab5a9522f532898299aff17a6392d2,
  0x1760a88c
           ]) (by decide +kernel))
          )
         )
         (chk 9 5 2 2 5 17 (p512 [
  0x698acd22d6a10254c74c55091d354c5172894f84ca5c896383ca0493c45351133713f68a7a3e6829bad46296a9ba8444b1c97a199210e6a9272a592ff27d9717,
  0x62c766e9b4385ab44ad17a4f1111371d2962cb1dad937796894209b2acbe669438f56cfc8ea224451d4d8e28b4bbfc4aa6a369125c85ecd55a628974fc25d514,
  0x6888b3345698abd2a2a99f8cf18b2d9ac466e2435b1acc52b4415a249d5acf1524f9326685aa34cd3557256a244846292782d9d2d4fb2c2e468c249a9a31125a,
  0x1f6fe54868b3c2cebd9f93358eb633c9b4d5725088b3449aa26132113254936448b567861ada9a1325e91c688a92f6ce93568c4a6a8933c8b16a56aa57262c74,
  0xc9a8774fe6eada5e5a11a4cd4d3750ab4858cb378d154946224cf4b4c327b053e44aa64ad509274bca10812b5423f44aab5052865b3732d2e64b1c1053f4f899,
  0xf5a234d059ac9c84cbca891666c6c8e8d569a5f215ccdc4884da7b050c382a3572a112735899819524a94b5049fa5c9fa168708d6892b375a89ad0c9b9a73f1d,
  0x7cd340c97a18d34d8a590342e86b519a45c167e2348124c8712f4312e9392649d1d65c165eb917a2f45f59e4e2f63a4148d0cb095a9fa4fcb54b90923a504913,
  0xa8a34b525d4f1f29392e549364fb2c54a7a4fa9e2
         ]) (by decide +kernel))
        )
       )
       (br 77
        (br 75
         (chk 9 5 3 3 5 17 (p512 [
  0xb7e84255aff2057a060ded735949c77252f922cbd8a8609624455a65c740531d42686c314a49ccd415722c55a950b14a48130d618ac0c2955a50986f92f60f0f,
  0xb58a97227ea5205428b7f909212a0c74848fb1522afb04720321525fe455096acb44047d849167c832c25418e9093fd0196c8d7b071a256850a04b9668892e48,
  0x5c9f2fb11569a6e808d5918872c480a2aa59089e8d6d52c5f2ad978589aaad14256836ab49e4fc4b3bbe46a87d2d4439955b033f88ad54b91ac7d07d6a962888,
  0x55a61a2c2b456b548190a22f90c94a62b031033e55a449054dd035cc749e2d49b8a122c7d4750140a9494b544754a4ddaa28d6f112918b34319a81a8642b90cd,
  0x32f62a8b7fbec5aa0a7d99a184b556884a3aa520a5a996d522ab6ab4a1942c3458592845aab4fb7c82bb4cc94de063ed59424cd32c309f65aab4849967d884a9,
  0xcd239b81d5154ac86a6270bd6895a2f6a21a2ad3a942344bd2f8d12f5026309b98305689375693c979af555379993f84803426461054b66f214a62227e9ad5d2,
  0x454254a50d379acbe42414234ad2f5a309294cd082d9d9a849434d4779b90997c86461424ce132113590a5b110be5ec541a287248d53a8ad9e882c851124296c,
  0x4ed1650cdd433464323105b0882d85a23e91d116bd11d5e9a27d4455a50bfc284bd8a9093453794a5e2ce4aae4a1213330d12e60a5e95a4a48188cdc414a1409,
  0x14268ae4d525e9bc2ca19375e9f268997271a23f596448bd3e8a550a044be12a188ea0ab9688
         ]) (by decide +kernel))
         (br 131
          (chk 9 5 2 2 5 15 (p512 [
  0xd3551534c6091612343cb28d4f96b431153351a254dafb5c8b52348b56893354cb1026aa7df23ecc51f62e642ff3e4429728091d909f2d322ac954823ae60687,
  0xff20b3750b2c4451a87a7aa093748daa50cff1f640943834060a43d2315d82a22350775291aa18e8a148d1166ae6429f157459a6425152228acf52a11a9f448c,
  0x3cc3c5c9aa52ad41c57247438c54f98788ac3d428d0c5285019e9458e8c56a8b95ac8e0648d1522280bfd035e88296a84d2493a1e21e82a543564701469234f4,
  0xeac6a16204753295c774585722d525650b2a542b92022027d972b5829621aa204d546d5494884b551d183291167da0466c2d1ac50da8e922a17c84a62a222b9,
  0x51424d5aa29aa2b4d3285520af67184c33eccd4a84169229596a13549545c842cf0949c3592b1569a1e3ed11404469f709909f2bd186335f62b8ee1b4fb33459,
  0x5095a3368f29
          ]) (by decide +kernel))
          (br 128
           (chk 9 6 3 3 7 18 (p512 [
  0x8b2d9a882cdd571af9b9f6294b6429f0d1a7896c85f6415af4b66e8b06d2158a24705689054b6429504499c859b94f4dcc9978b933c895188ea5b3790aa50eff,
  0x448bed126ab9338990da8d2ba54173056bd1d4b66e5ad330f2cb20b3793c853e16b053144163a16b1d426464493d1b4c555d3318b09444939f7150b52358b1d1,
  0x2867e25b574595e6e123979a74f1358ea463149f98250cb60a97cdc1e48d97e7e9989ac8d2d3571d2e684a3b3d9b9350ce7965c9c9f846c4484c8d2d9b8bd17c,
  0x246828da9e861c14d38e9053ed9ab9246335f634686ad19a1dd7256a866e424d12b4a12469ba0a415a34393c849e93f284d10a19f9bc5f0abc16422863a2e4ad,
  0x64685aee9689517291a124163ad12a44264696cd454a866e19a56bed1548c8dc2426e35c8ca54693750c765e7713f205f6658ad2e442d239fd0ccb43851a3495,
  0x342c8ec466a5726e4dcf917e0a50c9eb4c54a855a20ad1246414912866f355c868c14d5204a965c9c829a67d842a3495688cb7c8fb3e55a173054bd528711d41,
  0x9528c7d91d4157239b442b546a91099192d88cd44b4a3255a228d2f54aa62132
           ]) (by decide +kernel))
           (chk 9 5 3 2 4 15 (p512 [
  0x1a0a8ad048122a30902a91214153e14b212a4dab90b52344499c91a660ad126e13f353458a388c50a28d5cc45fe11b7cb3509344a922a1531590a1268bfd5a87,
  0xf92fc3e4e234a1105409ab6718a528855e8a1314a59b9291625090a3c97e4f0f3ba7c7e88110285628fd5c8a91356a99a711594e51654a142151a4ab44996789,
  0xc16a3233393f02fca539b392a5cc8c48e6a3e97a2f65a295339ec24a4aaa99c543e9729b9352853d4ce2a4153d5ec8468a427c8c1214951a27e972470dc5096a,
  0x30953e7f237f88db142d2e61e1ff114bc96a5f0f1a65096b2127e67a169784acb52f87882a34952d6425b2425e8da9314226a90cfdff232b896cfc5ae7f210bb,
  0xe50b44af371520d6bd1c4f9236cd2955a414a5335427728a9e95a5e909416c2595059690533466a0b2d238a919a4aa2aad21266a84ef21048a35724852d0c530,
  0x20a6f689521fad13f89ec247e8b1848d
           ]) (by decide +kernel))
          )
         )
        )
        (br 59
         (br 75
          (chk 9 4 2 2 5 14 (p512 [
  0x45aa1aa7f34c6aa4cfa5f5689f24e32e161624fc8686590cd3453e2f9467d0fa1aa0fc9d3f2316227b4c42d4a9ea2a0bf0b27e0aa10d52a284a364e25c3d7307,
  0xa524cc196a4617a52d7d2f07d5297a6525eaf84b3eb54fe35452d44afcb42f0bb8b4de1f2717a9194a1fc713448baf92334c5ec051507f1848b52922a1328a52,
  0x32902cd03f98cc393a8c468b12559a2f98638a7da24a48aa0a8121638b1c828718acf4618829fd9ad14054249c9390185a95aa0dca8a164bdaa4dc97b546e7f0,
  0x95a2b65a449963446aab4b14889327cfa32d4a292a5344b10daad15aab4a856a12254c12b4ca40a949327d432787bec8785f8590540c5f4f8814143d8061c84b,
  0x34de163f915388c7254c34a4669c4ca33466c047140a859e354d12847e9566a8dac38b8fd15168a1665c249694265a7e3450b32cab0bd3f5a25092b8b8497c42,
  0xb22a568f2829b64e20b491b5861630910b49cbe3fc1418c852f8e23fc554248c88a4337266659a23450132c5699669cdec64b242c31373f4ba8da8ad8c96cd0c,
  0x25acf25a7ea66a527c69c5c68899ab4d1258d1bb8c
          ]) (by decide +kernel))
          (br 79
           (chk 9 4 3 2 5 17 (p512 [
  0xd99a8498656c572f8e23448bc05414266e8118a06e029ca7a8a8469532182ae4529224561248d0f2f8e220ad145d019b90545cc55c95745462a1467669cd4307,
  0xa56aa1c33493689f21f2d12e40e9f64620ad17d9cc91a225c8cd2e502314486228ab2cd53e915355f6204d52e4958486690ad135490ae4e70f469051f4c33347,
  0x5cc9c5c97a7187866ae491172810812a572489f4a5222c306b628c54a4b9122529f496c2484b564f231f21e5222f4d1618f934612fb0716292a3148894b055c8,
  0x9fa4fc710fd979159fa46950911ad8a0e6954054b1b2ae4f1733c1758652c1542fb1965c8cb344bd294953185ca9423a4c818589132cfe08168a54897d868912,
  0x2304a51cd8a65cdc234892948562a1c62a9a6088a9f2811a2629263797d22314468f2811cd4b27878f92247d2945dd223e91557c8152c9c8582152b154052f62,
  0x8af48a9014894a9685f4a2969228124c8da96ee28d0121c952ae46c51027e87952b2e4e0819fd9d372221ce0a4dcb1849e46ab2d9e354fd17a2358b1b4847e98,
  0x43c8d3f09ec9d7221cd569c5c2565a9a912224f92729ac54fd2a32d6294a2444
           ]) (by decide +kernel))
           (br 103
            (chk 8 3 2 2 4 16 (p512 [
  0xbed97372164687f3e62a2350b1fc0ff3742d2f11b1b459594ac859a6185ca94ad0a53455a242fb668d1334d3456127f22a30e0a6689091acd7d91d68a2e0ea1,
  0x8198e7d3460f1d14f4bd217db34fead28a5ea1224cc7354bd12d3f5212547f63b355a2a43ea2c2cc840ca5d5497ad10d55e98e212d3808d388ab60e475091629,
  0x2114a951fa7c9a3097d88ea3490a12fb28b2383909254848da46a0e69bec2363a849962f5f72308d84865c25f70f0e2809bd262945707dc8d0f6aa2b0732c1ac,
  0xfd41423ae4cb20a10e458b2b932cc30d35ca542c996d52f60e3f47e8ca7f4b5f6a923a848cb25216c80a13232130f5ca34c9839f6a5080d2c85be480a95
            ]) (by decide +kernel))
            (chk 9 6 3 3 5 19 (p512 [
  0x290a955a1cc9138c24fe18b0f1c40fdf61ac6714e1222a7cbecd10e256c256249d09649fcc32461745315cc32f89515ac524c718787d92cfe8b19258a8e0ea1,
  0x4c1cac8a52261227a9bdde4e224712f8551e461a24de2244a98a752c4618cd559bd4616255cfc6f0a64a8ab2561e37c25164dc5299a4055a244e32729e2966e2,
  0x2b4f20d31d2ee2c52a34c251a2e4e30f45848ac4a518c828a5162cd7d852a464aab61224d16425a28d0811f6ad4054a31456becd124d054887da0aa54a9e4fe6,
  0xaac489111d54a2552144a2e1e2444888da230536cfc893f586fb06318a797d89e2c4910c519c9152c24d11a217262c3d055294679498a1c8c3ecb12b4f25f151,
  0xa5488d15ab1325221747cafa918ea36ab54b273f85d254a909a488fd84a4e294654aab44ab443452a46c444e72da7862a9443a5a90a2612424a50a5bbab4d193,
  0x14b1a9e348ad194bd9ba2d4a1a4f94546520487558a50455e87156a4481345470937891a3666d3c9e2869bcfd4f4545594a56a9e46c90a369fd7e6f0919a2c52,
  0x9125555849e4449627eb4443b2e9e2b4888c52b51ba7ccc56c2c346368588d90cdc14a55cfd0e08ad160238a448aa154621452a1c4294aab569a32710e15b3f4,
  0x4bca91020ec5322e1293852c9c48c24f22d81750ea52f48522cca33466ac4916888765895224439449ba4f2d2128d994224
            ]) (by decide +kernel))
           )
          )
         )
         (br 86
          (br 131
           (br 67
            (chk 8 3 2 1 5 12 (p512 [
  0xf116689f26516cb51a24fcfe45a5cd6fb1264a868a64a53c9437d92d5496b3ed1a49c207336a97245d0c5c964459a27d13d2ea22254d5349a26b21293bed2f0f,
  0x6d6a9f4c55a97c7fa6e628a9255115a8d50b5b69a27f1a2ff4b9ac8592d68a2e459f213c8b4b8235528491668bfc4564268b3c278a9345fe4599e7f2385498af,
  0x1fc485033f9f4590b22d497688b9334d54de072707f4bc2cc508b979fe4044c87d454cb293fc7cb565a49c8b0da45d0c518
            ]) (by decide +kernel))
            (chk 9 5 3 3 4 17 (p512 [
  0xfc3c7fc8463a5a69a8a7f8ff0bf2d359f6bd1217f9f662d3b8190f25e58cb58e6d09a6596a9525a9f89797c388d6ff2ab8b698529accb4692f8585f87a2e2a97,
  0xa52d5330104eebe6315e862347f359122f2529adfe5c8bd22cb93ec442f8a49a25f4052332cfe2951a49c3f8e265cb4b594be63a2bb27292575f68b8fa4ccb49,
  0x52a8a5ac065a26e8197c5564635a5a7f2344b4d22e68ad1081b4d27224bebd0d3a188d1c4d665a2c519210d67b0b590a4daa0fec722c8d45d4a0d657646d522e,
  0x21285888a867f2530bb1b343e9aaaa90b1f2d552888a867f42d9b3b0d65090f7d96a16b3d556128884cb34b568c9c5e89eaf5a62f64e16b553ee22ff10b29b09,
  0x4a52aaa396a4bca8aaaa1c8cb5a2c24f99094d21f092e65258d3b12914a58cf6127f2427c8fb1f24ac2452c067a88911a2c9c3f8bf0b668a1b1c55543b1b54b5,
  0xfdf6659fd161cc26e992446a68a7a8a80f3291aa64893465a7f21606a6898cfe8b2f88d0dc5f87b1cb3a2e2ce7d972aac8c892d47f9412c647458493d5e42fae,
  0x4257359111aa5890949df290a2218b094451a1230925521328913268d8abec588d6475412835b4a5013e65a162cb9e9592949ebee2aa13f8f648c4aa46ff0cd3,
  0x6997cc6424f91c469a125a90943cb53e8cb46b56067f14240c6393a1629f6740cd6a31fe508ae194cd2e45187c699a25e8f24f0f269946632f8b51fcd67b04a9,
  0xbd909154ab4c7fa847f85ad0c7d344be474ff6580ba44ff142
            ]) (by decide +kernel))
           )
           (br 125
            (br 67
             (chk 9 4 3 2 6 14 (p512 [
  0x2a4f3329e80a4e2652a4040145c5c88a121b58ad1012a8d4c98b4f8a9aaa97f821e639a8993fb3421e3f9174366c5496a128abfc7faa4879558aa2e63c9e426b,
  0xc734612a2ca468c8c346129fcbd9e0868491671063dd4998499a335f2cf0b22252345cd13190f459bc08e124c8da7f4b89aa031b21280c9c62ca46a92e558ab6,
  0x93884a2a8da54f966867bfc7fb365b0f9091c9392724e3f4686d294f93284d54a9113549d22549565d152893792714b090cd448da93d3cfe2c7351099ba372d0,
  0xa523ff0e16cfed10d17f93d345174ba54345fe7ca2e1e454fd22a074514c9aaff49d5248ca5405151153353295344a6a1268a2f272a43e59a3fcf92a4798ab3c,
  0xd8aff1f27fcbc4cd15212cf9fa5e22a96a5299295ff210639f863c54b3cf537345017fa5f2725a46c68c25f227a2652b154b4c549c4ba228bb45fe0da7117267,
  0x111173171fc688d229f2d0f24bc24b91789119a6a88cff3f0fd68972cf0992952d8ba1268896c5
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 16 (p512 [
  0x5a5485202908698acfd2327a90879668e2f919aa8a42245f2484cd34a244a932405fe25469529b47ca9a2b937859fa2c4cd1b67e4dcd17f9378790f8ba5e4e7f,
  0x8092b4f12c84c6d294dcd6a508aa6495968b1cde124b5fe2547fac64673045cff2e1324a8e68b917633fd9b21638d513566a16c726e370a534e6e6898eff4b82,
  0x5ca2b0f4ba2c354fd3343f5a26695e6e27a8d22a4a932cd29e848ba9ad9e44a44334967fa022648b36899449f4a184b3fd2a12aff12c9a9b92d42d1b4a537298,
  0x9ad8ea3095468235ff15879f20dcff0d76d2e41fe591954a42cbd26512425019093519b4f62e2b450ff59d9aab3786a8d522aa50d59b9f48e4f45c99b379abfc,
  0x249c938c58e3fc931f59b1590a5c9ba4e1728b888a966e4054114a8d2169e2155f9f9bc2ac3ec54972788d1d44291a2e446b15339391cde11c732be7fcf54f2b,
  0xf61264ca1809154b46b26ecd19a7588cd5fe28b092024054a88cd41c5019389918ef910b119a84cc468a2247d96b347f89566932809f2b50938ea471f5fe59d7,
  0x6e1a27cc26524dd231ad0b34ec64b67a5e12263a525298c3696c8b8c735926608bc7c9a23e4d1359be1e22e8aaf4d106b239a2425014de7e8bc9c344bd17a8ac,
  0x1e444c24a549c8489ecd52144a46ff071488710e27ea242a9221b636859e89942e426f19a932161b64e4dc849a6a3a
             ]) (by decide +kernel))
            )
            (chk 6 3 2 2 3 12 (p512 [
  0x4979527f9aa8a9f221c3cc9d2f42682cf1a20b568a1c7f679426a8a56387eb441ecfe37a5e4394ac745d2f2334c7f89f9fea51fd8e2952f4b82952ec72a64f2d,
  0x26
            ]) (by decide +kernel))
           )
          )
          (br 80
           (br 75
            (chk 9 3 2 2 5 18 (p512 [
  0x2932c71fa678b5334a59e87134c7f83a05960cd9fb1c63bfc669414d64e24e7fa827caa65b30e2a246ff30e0a1fb378bcf5f6204cd45c9107d5a99afb41d1301,
  0xcd3885f10593a6ac754ca994a813f883bfda73d8a82546556d8e68c3d231a230c9927ca5638d1608ce14b4945e5b277ebec2f88ed0e1669923414829093f5175,
  0x3587122d9a5a8c34d50b1fd0949c3f916cd252b529d84a1a4e31cff49e4230cff8bc1c5aa24414ca8387921481334b11c4da34c5b3eae4b89fe18e6197e6a162,
  0x50ba49239e9fe0a14b290c793a17057c831e7a6894acd1274a49526e4dd8e5f24e6b31868b346d3f861c9e7b0529231cc349e0af99a92914aa0b1c66c843e4be,
  0xccd4ec939a7559488ec2ccd2d47143c3fe2eafb4d73152a23449593a5e2543fa4e85ad65a48468889208ea5f1a25c9ac336c212a97c86930b0cd42642488a1c8,
  0x3db34f913e4b4fe45c144152a19a87c14913e4fe69b4424e66c2d3d82ae445d0a344cb5a87f528816982d5a27f2e45cc2e0a32df31d13f858e249
            ]) (by decide +kernel))
            (br 131
             (br 142
              (chk 8 5 3 3 5 15 (p512 [
  0x745e033718a42cc5458b1519731fe5294ccb05d52a4d9e19787314879fea09631526e5a94a3cc053e3150b49c46d04858c34688da4c8463820cfcc729aa60ab9,
  0x3c84a0a60949a893d629530f34d9627ac538ca46884cb14cd638c52441b5053d4f8c742c8d2d4549294f64e29616cb0a52458ec513e2f9554f58b3f82845a12c,
  0x82cf58aa50d10c50be736691a99294fe518968a591b2d2616ad16788bb15213445298a68c9c9195b4f5015260a8d18a5aaa53eff16aad89f5cd8a6990520a52b,
  0x2930513993916859274b50fc5b2c2e9052a284a656f6692648b14628815f49165a34425174f91653484c9c82aaa8d246
              ]) (by decide +kernel))
              (chk 9 4 3 2 5 17 (p512 [
  0x3a460a335030fb9395219acb204710e2aab14909ce529f0cd968ff49ca186a49e0b3d7da020a54fbecaea7e38a658a0be9db34ff458c5252fb504c984b1e2a7f,
  0x213150b45890d54c59492343d210ff9ba03274f99ecd05299a99968a53fc669ad3e730952144a91a9f90833a1691a64c90ff65a7ccf66927529f44a53e669fe6,
  0x18afb43d8f2945c5465899629a26796a2648b9a2c51a2b54f891996c7486027c8668c563c2466c047cce67a24e62b1d211233465a2647d94a4c99e42047338c3,
  0xbec4f89f8197d2619c6698a8597d2f33d4630c5f3fca0b3c14c734bd3e4c8114ce954694d388c34ee16c719e4f90b31c8d3fc9f66987211a67d884bed5543d3e,
  0xc2d58a65a072f548af84ad858a9ecb435ad62e2945cb34ff16a4fd552a5013060b279090521f212a50b34c6388d5c90520b212a64e2452f8594c4fe4e19ca667,
  0xb43e9273b5661ec74fe0b3d18a50d0b1867fcbc82a8287ca44060b279f8a5234c519a619fe6707d658e291105575f673968732444686e122e529506062345ccf,
  0x95468cf54c8c235fe6687dc2c97b158e4dc61c85232e53f2926e5c9325049163ab30f45c146598a3359e31cb5808424baa530df2534f948672244679fe3ed224,
  0xc70ff3e9a22945348d5c923272a231bfca615190bfc911cdf69f0a52e490bfd3e5f49927073314be344d6c75190130c57ccf7fa3461aa49ba5a1accd1fec1276,
  0x7f8f92024c99a63096ca5a27cb16461feb522491215522e4911ac1ad8e48a946893f254c114b512a642ff0a53fcd6730e63690a14cce81468b90e65c92214cce,
  0x14349c55532c533cb50f606c30c5cd16287149d6a9f2164fd8a5a99f0114af91211732985a1e244c51f6730f6b9528a51ecb90d13e64f0f48502296cd
              ]) (by decide +kernel))
             )
             (br 125
              (br 63
               (chk 8 4 3 2 5 13 (p512 [
  0x62ac559cc911988a8ca42b349529562293274a5158584b64ea57c92345473132c50cd3453258a54fd2b9093348589abfd374260a3fe2ac71376696a5767a1e5f,
  0xddfe3fc4b62e3fc7390b1d9a264c5295054dc828a558a7e4e5304f91b270c5938c53f4cd2aa1433c6d299c58e1b818b3752bfc258cd7fb1c8d98ecf339ac6495,
  0x13719e9098f0918e9124e7f9cc289092250b41532cd26e26e6792d8e878e62c46283cb169ec733c4167e67c
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 16 (p512 [
  0x13e48bbf42991b2121293a6e14d22122c52a48d05333cdc80a6f277fc142f9e44884914d4a388fa468912347d2b9153f4578b9ad3e42ca512252b04a7a4d9e6f,
  0x1593cf41ae1248a0a897ea7c4298a14a91225563fc21a1638aad1628c8b53d0f7e8ff658270a5428f2408c544aac7fa2cd614a9119a52a1452a2484bf4a64690,
  0x56a31c8146c2fd84853054b6d14d2992d4251b63c164f3d0d64686b3fe2e9398a82a262a22aa0a2e9aa54bbcbc45a1e8bd8491a2e61b444d61e8b91748ca520b,
  0xc5cc72e42fb142658e19e2e24e67529625a82c62e84a4ea52d445d4a5aae47fb16c25314b2566a235860a54acce12244a78c57fa94b58b8551f4911fe619225c,
  0xcf94042564656d019fabf0527a809230db2118f1b828489ff054065b3721e2468d84a02534c72f261a12529093e52332d0163cf60a1a3093e50596c9d179a835,
  0x94056a0c5a4b1c63c9c244c33fe7e48461b3c90c8e6ea1b44242314cf377fa260a43c4b495638d193c24b54850124e0c52354b1b3e432dff236399f059e88948,
  0x1e5ca54a0bfcbe51d3706b468c6ff33a2c43e164a90b3889918c8d2123364280cdcae31d1b14d331153369e3712c389a65f3388d294cd49b3c31e1230c9b9ff0,
  0x9940871489125f0c3235fe6711249c2c64644bfc4498a4a9ac315123e99c2bbf4bea3212235fe20a85a2b3f19a3898a87a6e4fd0f3f5570902758ae41c50b9fa,
  0x3e41fe
               ]) (by decide +kernel))
              )
              (chk 7 4 2 1 3 12 (p512 [
  0xf3fc629fb234154a11d18d0b37a9532c715229432ae4ff6791d4e42253e4ccb50563909264639fc8292d4158eb79ff5f9ec9c224d37f97240c3c99a9322d8f17,
  0x282a79059dbfc42a6a7ca0a121474df2
              ]) (by decide +kernel))
             )
            )
           )
           (br 131
            (br 75
             (chk 9 5 3 3 5 20 (p512 [
  0xd1036a88730ce2b91023fb44355730b5a89f1fc63885c15725f1ad4632cb913248d72d52f4409aa2aa40c9cb97fc146a8fa40d175c9fe68ad4638d65ca8e3a89,
  0xe258ad5a26b0cd4146a9749365917405153341265d48e43055c84851ab9888cd1f4870b24ecc362cce388fe5317d021334047f90902a8c14355f6b97f881c9c8,
  0x6b538a169f31cba2928591aa53c8b55182d53f0b34e0a7d8eae42453e458b52448d3898e528334a593a7cd32d52a2467fa544c8ff4ac147daf44c98ea320ab10,
  0x7055050f14a2fa1efb4f884bed0f63c9e2a414bd8baa52d433622499c44f98e8196a0f39141442ad46a5f18643d1a859a634d0b14a8593ecb2350e30c8d0424a,
  0x69793b879c446861cfcb3a872f1864be8a951f71740d4ad3030d4b216998f5f0cd4167ea5abe9796a186589464fc846ac5ec222d454ee930b0a1becc60c12999,
  0xba46699f41869f34cb590a2e42c61a94b52fd0e022c423517a69170e269d14fa7db561227a58d0cfb0d33e89394c43d1a2f9a721a1c16222067da0a5343cb1a9,
  0xa67f9f49793e3edfe8d216cd0c39f9a21f52a42d3e2366f270b5334be2544f16a5f97860db48d49d3f43908334c72131c8d9194349e1e08d3364291c1442e428,
  0xcb8288d222408c382a54712f4a883e97b272fa8c82ac449cce254fe38829d0c2db294fc9e12b5968b50be0beb52f53e2d5467d8eb443ecc34de4e34c516da515,
  0xa52d4d327643a344f9fc11c9f245aa2c98e71084c9d0b6693b4550941493a2a49da73d5296a950fb88a020994f94ca30f2519fcd308d888b10be9f7f92348a54,
  0x22e
             ]) (by decide +kernel))
             (br 92
              (chk 9 7 4 4 5 19 (p512 [
  0x94f90f234669235aa0a8ba7c4fa1c619a6a9628a524c44889878e2484d52125d06d11e42713356a9f31c1494f61288ad46342d3e038ad53f0f506066397e871d,
  0xab218793f31445a360b3d10e08d639032051743dec5d5292221d5231d461750b414672168b24c28d0e5f05d829228787301aad49f210ff4dcce2ec14a68d2167,
  0xb3cc710f0f5285317c389e48d4fa2cdb1510e8a888cdca18be9bc85174f927518356422971567a95a63542958b11919112c44be2a93a529f22222d1ac716a529,
  0xa12a67a6bed12242fb3888b1ce1e9f152429164a89534cb522c7d9625ac5d0365a1d1a162952a4588d354902ff05f14c7b9f92a42d273c84492afb43d1a9f081,
  0x2bca0249eba794f8d31a75d6788b6388ba1642cf29f162a36690331c5707f99e4287867658cb63a2c32c479098e5aabe414909e5f612733bec8bad4734a92112,
  0x92792a48d63cfe0a2bb272421172144490b2d3e8d216889214bd4b2546297d3eb534e0248438a2e91a7cb184d14295a632e2e5487b28c2f9aa38a2d0922e6724,
  0x65a353f2111aa943c1411a67d856a7d8b0c44162654699a2a44099a8d1e53f211273c849d3ecb46b1c919a227c69897a6ecf27eda8d33643492224859ab4890a,
  0x3e49d3f05d3c922254b53153e5f518ff18ac74847f8f29f0a613f21444c77fa3462a16cd4594334d2f48c4451a8589527d6251c9d0f11a67845bfd4a518b510b,
  0x2a454c8453488a82c793a42791497d8689f72740869444ea398299526319a3ec439189394c2e9023529622671ccfa2429f99c55143908ba9f5536d242cd44a35,
  0xd319621e2349e9f33e430908d318be2c43ea358e21727
              ]) (by decide +kernel))
              (br 67
               (chk 8 6 3 3 5 13 (p512 [
  0x9645c15fed124624305294c545dfe6ab2d1a3fc96c5d05424f918a7fb444b5fe295f231415cfb0568852b15491c5213452a8d16a7914a31521345fe3ca25f69f,
  0xe4619f22033748e2e8125273359fe4a51d1c4f91fe6128c2dc9c33a123d87d2547b47509949ada208b3eb2cb543cf24a511294d52da9c9ab170e2504c5399452,
  0x3691680c5d96425273550520a4988d4ab456216b9fa7a82a2284a54212956996d23a8162c5d4a51864d045252a44b4408990d251a324264d3173458a6b54bfc3,
  0x24e23c04952062470318e4e85a9481a76b11374a63a2527daa4a382b4425484a22
               ]) (by decide +kernel))
               (br 79
                (br 70
                 (chk 9 3 2 2 5 20 (p512 [
  0x54087d2028aa942947d849f282b15aa34468a03091511324a9d4808b4816892165c149e9092f52f4148ac5d8a28b4d68bec6898a238b63448b9a2477d94dfe89,
  0xe8c5304c32f494902619fe5e8c529c75a20fac56581fe51c447fc24d6c50d701489c46898a1f6c58495730e2232d0f8a808ccea519ad130c5287d1a4a5358a6c,
  0x444e7051021111a8a3057f9ac444b5a594a4fc8bc8c672942d10533a04571ccd535b14485aa484cd294d582b2e027d18211c2d4046d618444a651be4ff3985d3,
  0x4fb4abfc0cb1dc5d8a3348b1accb0354ad751768a0416b3743c35144a6629ce2217a81c449fb1e8198435a44338a6134c5254ba67b4549848351744448b52d02,
  0x4510869fb1427e7590a55fe32cc5474914986b09a6586ad128a95408c54854a0ba4994a408734ab162a2dad14f4911055e832cea459332bc151d6893f2d4c529,
  0x5019c85a29e9238093d314b58a8a299662c152188c9dfe0e63ab045914a608e711404174c12f65ad184a543459a8e890a644849bc9ca94c8669172126f1d348d,
  0x8d8e338f93560228e6e731aa40515444409564e18a8117463618455f72730d4a3e4c34042646766a0a93b4419da22b94ce6075348e71140445e2280ccc408e71,
  0x3ec445095f5f64b646ff12280a0ad526e658ff31ccb349867522c9398666911455052c9a22446930e0234491c5dfe811f2979462
                 ]) (by decide +kernel))
                 (chk 8 3 2 2 5 12 (p512 [
  0x8e7371173e50540866a073f18717888318490512b111054abe487c0cbe334a9212255464ccb488a0b3d1a31d9bca420622345177f88bbfc7b84967399c58ab5,
  0xbe7324e858be35a044a90566a3a24f2d336124b4552fca4fa1d47ca547d296918951d4d652cfa3ed2d61a048ea224452a54a2eff0fa7d9528b87d19a80a0a6b4,
  0x49d050d54550593a54294fa66c045454342c891861cc551fd0b3ea560a8e9055eb4424640b365a7fa0a11d29c9ca90f61e8ea2888b358
                 ]) (by decide +kernel))
                )
                (chk 8 3 1 1 4 13 (p512 [
  0x949854c150911b3d2250109111a4a926195527d82b44c5065245f61f240922fb46a94fe0d130cbd4a8e28d29207957df63d87e5f4bc3fa34534f30f62a9516c7,
  0x935a8ff4249346849ad6527d1863fd6a4c97a898eb442c4be4fc1ad3f61a552f828ff09e45d2748ca532bec338f91ff05474be796287fb2d0f2c41f56252a34c,
  0x14a8abfd033e46a8549fcd62a4e21fcfb011122352a8485a9fe067ccf4459374cd27548a90d6a36184aca5222a44688d45b0d09146b59687f8
                ]) (by decide +kernel))
               )
              )
             )
            )
            (br 125
             (br 75
              (chk 9 4 2 2 4 18 (p512 [
  0xaad43287921e2a6aa94fa182fd156cd1024a622428fd60c2484bfc7e8c1688fd44512214ff8aae435b2c32e5a2e4cb0bd689129f18e122e53d8a9297cc9d2b0f,
  0x4f094844a5fa5ac4414ac71e49fb0917155c88aae48490afd2f43f57a22ed521572ab172344b9668d14387c92d1135ad512172d5344852f449ccd6897230ccb8,
  0x3fd4a5ac54fd26a27dfa5ab446694d3362a4bdfa3f622895c87c9fa27e86d132c4059a9689f7ecdc156fd689723f4f92f51544d9d2b1716a4d52949c7e8c7336,
  0x8a8a34cd4fe128acd5722550109f3ec847ea0a4896309052a54992444a9ad3ecb0ca4cc46d560a669fab963c9c559fa6696a1fa9f222b53e87e94a9f6584f89f,
  0x3230d37f9971517a1fab9678d17fc45129513f5348d4f96211b3f18e6e2d40ea9f2c4cd23a3646334751494f96a8913e7d8488920a44a7d5133418d9ad111a66,
  0xe33c519fa67cb4ff0c17fa229699a6393726ec71865cb3e6b2120a3f6126688d1c5ff2368845a1c3594ac76589abfc2369a66ae4cb17ac71fe7e899bfccb3f61,
  0xfccb8aa242958e132428feff4b4fd07f7fad4c727ea36883f53f231338a8a327e46c708d3fd4a5a99b215c85c9fa8d354bd1fa68a8c5e8fe85ad5127d1157f99,
  0x42b910126e7f4d4d319a9ac25fe638cd6585a99b055c8cd26e4ccb99a8feff18e2673550cfd31da20d68d50cfd31d730991869bfcc732c23642b98884699a69b,
  0x99244c7036a5246b1ec268a5e455053f47e8359625aa34cd848fd88b4646116344653598e8d20a679466390b58b347f93e8598e19a63ae68b32c56
              ]) (by decide +kernel))
              (br 67
               (br 79
                (chk 8 4 2 2 5 15 (p512 [
  0x42c7a6ae449e7aa58d55cc3e2a0f2b91730908e2d85528d562e4f20765b132249aa470d5198c5354a9a89673a9ad1aff8282eae4a52125c90987aac68b4dfa89,
  0x448888e698a355bfc2367e52c3e1214a8d1b54d7c8849731b11b80c5c25ac584c3daa202a52542d90232c711ff11468be3fcc325556c529690a124d41e4fb172,
  0x345fe1b4a58b91d8a3fc629a26306d7f91a95122529ad96344454c76292a68bfc7e9968ac242058a4aa42a53ecf425a8dcf5fe5c84b67a51bfcb9559226988d2,
  0x7d1963fcd61328d2d4fa0d64a91b05246fd6788d19e951c5f21fe93c145a98b2d0f2679f491bf4bed11f267917082488ce6d34446be4a51a21acd17f98e5f1a2,
  0x32c5588e2f879658bb2d2e4558b6879225286b7f83cc55721e4d5659b45a9963c92a
                ]) (by decide +kernel))
                (chk 9 5 3 2 5 15 (p512 [
  0x514ab932cb10b1278c64c922d116234ccd5c8a53ea2dfe16ad107119cc2458669fb2d415a2414fd1fab932992c70672258a344e23554a29532132d158bfd2a5f,
  0xb98aa8c42cb132a94fa0913358a5ca8ca5448488ab35b142958a689f42aca54458a65a246194ab9a7893a12a52c442ae61e216c732cf934452a4d9e112d52aca,
  0x82ac42c52a54a96462e5010e25484f3357295055828e2d114a99448f9121549fa96932d10fd68d3c265a27ccf43f4d51c5524ca259e470a52ad8a294d15c8588,
  0xd379388d3f9054b44ac544a8fe7144aadfe6b22a80a7a909172e48aa0a6d3288bcf452882b945894973155492120282cf5a21168d2148aa5482a2aa91a2344b9,
  0x496a2449c99448d33e8652a48aa12d52352f2558a26a829954d23416d1a30a2572a508ba4e951f4ca2089199f0568ac42958a5492a1b5a23442953d808c58ad9,
  0x58712ad228937880902a5244952a4529164892a54d3c66862cfe4ed132cfe033962c732952b920a20a8d5496a84b443f47e9aaa55c9963453289678b911a62b4,
  0x3211a2b122e405aa97a95fe254f90ff6399ea52c61222e4bd4a589a2ff93a644a85d2454a5484ab34fd688a514a58a34715c8d10ba235723ea94ab065a94c25,
  0x3fc67905445fe3f5226d424f911569a4e931123e8892723b9f88d0c548d2763a244867abfa9e174410fa5422cca31cde7d7f8952259ea50de279114044aa
                ]) (by decide +kernel))
               )
               (br 63
                (chk 8 4 2 2 5 15 (p512 [
  0x5a958e7d1fe5a99611c2228291ccb9aa42315a337062cdc8f0f33c26e33a5e6b11a7fa8c619229562c5d3e2a47f8e63c92a48b144abf4cd12a2562248a958e89,
  0xcccd658791fa7c8da470ae68b3c670f2c71aa1b552519952a7106715cff425a249c5291a11ca549c5ccb484444aed14f83f532d10da468f268a7c4a9fa62aa44,
  0x7fa0a21f277c99ed124ecb4f83f32cd10d69f99a8d3258e33cc3244214cb19d9ea928ca532a541f2992452f358ff51839b3479638b127d4d24e639529109e639,
  0xcb93986829464722e9b94a67034b44651cd1a459154889154b1c9e9a26194aa38ce6691706730cd38b94c8b922
                ]) (by decide +kernel))
                (br 55
                 (chk 9 4 2 2 5 15 (p512 [
  0x78d10f2b917268bfd0fb98b9344a30f24298a5191c53499f4524c522b3db9848dcc5b2b90922ab93446886162a258e2e4d125e5c8916897e1e18a5b8b9ae4e9f,
  0x2e6b0d648572689f4689152430930d8e4562e454c53f572898785f3fc5d30c969fa829051c58a890da174712991a6888ad34fd41512b90a617c8914ee24861e9,
  0x7f986c514a36a9eb90517fa2e5cb44fa11a531a290972471fe9ba362f642354f2c74bc9083cb54bd22ac57fc5d122447922e2e4f2909c49e921314a6688c5356,
  0x8982aa43fe0a28e895299d26cf0912e9fa12f62bfcc30912e85346ae4e24fc5b26626665cf4d12f986c74bc489725e8c552c5cd618eff27e9e8cb4dd1722e93,
  0x91529426a2a38a34d629572a30cd628791aa6b11233ae54a8b1324291a2f48d8a94a29572689f40dcb19ac73629721ad3d4693743dfacb0675c87fc15524c8e2,
  0x3c9a28911a17d227f
                 ]) (by decide +kernel))
                 (br 79
                  (chk 9 5 3 2 5 16 (p512 [
  0xa37325e99a974922b55b38c59b8b51e44e2447932cbe6b04e1a715629a27d07eb0515299a2b90a5629aa2e491295fa90852b15f225a609ad4f18c5f8aa261f27,
  0xf9296033f049ae52a51895628d13c9563fc3f501449a2b91f2809565ab14d6454fd22a952c52165c8e2e31434d0248982658c64a4c13f5a222a529ce9e951332,
  0x94b09628314c791c1596909092454111a63a42cb8acf5fe0d196dfd4b03162affa5ab2cb915b5cf4909a24f4fd97d0c5a98a529434842d572754f4f98a8c5354,
  0x4a20ea6552a62aa28d12b3760b4426b05a6a0226e82a02c6b45455e96f525054065a1a25ca6f059085ed9c5f20a6297b558aa2428899c15122a2a6cdc9550497,
  0x46a88d63b2c68a1e243158b84e63ae4f289112628d120acb1f2c18f98d9152f5059f9ac689cd1a12a65c14bd2e4f22e4c72368acd4948bd9a86297b3520b3752,
  0x849a54359fe90a348f0f9b91b19c529014abfc6281ba2ac540586354fd4bd215c8c3146ff1217fb2c933e85c9471529280bfd4a8d00eab8b8914452d1357fc1,
  0x2951a6b28d8a68bfe7b1718a30ca7c3ca0a422543467a909ae12172c52f622ff468d11861472346d1a90b1d2f20a2f6422ae5a4444860a5e98a8d33bfc234d69,
  0x2948cb98a88aa466094ac5968c1182b93fda231495202629a2ff17a53cf99789ad9d2f1f2d14aa345c8d12e4d6ab298f9115204da43d4a7cb144d54a2940db15,
  0xb4453638b9104d117268c842f45c92b0568c8dfe3f44b4fd25ac14fe127fb443f572629a34f8789508d67b0cff25a918d18798ec520a2947984b2e7b3720218b,
  0x1ce2a91a12c514a848c533cfd3e5a28d07fa35a2105aa5e9e40e6d129a9e2d8236586b24c4107d1b8be2785f49b44cb238c511a3f4628c52f99f0991
                  ]) (by decide +kernel))
                  (chk 8 6 3 3 5 13 (p512 [
  0x58ae8d7f8fd2ac528d1254b90c555a26122adfe5f87a2c0d37fa55625282358eb92f49933897d3c53cd6ff548d128ea78cb1c5217f921242a3ae54a4c99d26cf,
  0x751a4f2318f9689725f0be5c9f257358ff2547d14a31a244c98627b4461ae4cea323688aae0f2c51214552aab2c40fd8a589a231557090da58ae67e1e4ab1725,
  0x17c891274450f22b3d104d14a86743d0b46896a46ff2127f97d12c502bc25110ca226822bbfcbe0c7152e47e8
                  ]) (by decide +kernel))
                 )
                )
               )
              )
             )
             (chk 8 5 2 2 4 14 (p512 [
  0x6c9e2e45cc74143f50548d8e679f54a1ab2342c22d7240a163f87d38cbc5c90981c9d6a97045c8e42414829fd2f15e4e41491c5c4fc2ba04ff46c9d3e2958ea9,
  0x21456ae8745bfc234815287eb4460a866aa240fb3d14c896a98ad34fc5c1f57252a661f499a94f2c70874684751ab991a5a49c4c973234b58e1a6fd3546a9a66,
  0x32708294a8d4f926172a2d547d13e1f14a4f96c52c8d0f2f07d3143ea8268c14629aa3783ea7b05688c108982a66428d4f8829a69f26a389a64c8265a29eaff,
  0x3b102247035293e87020ad15ca353e2129f1cd4a20a9f1094fa95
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
private theorem m1_sub_0 : ClosedState 218 (0x102001002000800400000000000000000, 0x2000000000000000000000205ffe000280000800000000000000000) :=
  (br 75
   (chk 8 5 3 3 4 14 (p512 [
  0x2cee2a354fd0bd6aa5b2115e7ba0f191fb132771584a5498937324812f5aa14745172d528b4d1f64aa95fa2f42bdf6a09937d8a85e9fa52aac3f54a9ac663b17,
  0x74b3a763dae4ab82857af62a3dd051f5aa1570552c843487ba565e95f1f465aa4dc7159c2e8f6ab3560a17a95b55053e834e3eab35468a566ac65fa14a55df45,
  0x37899f49a8991c4529325cc7c38c64294b98f9ff118289920b4d11265c1d338e8d317267995fad10b24d51d13a27492fd329133f62a1949d13a5cc44ff82aa44,
  0x1aa9abdc9a9355ca3b054ac2c8319966ea6a8c309
   ]) (by decide +kernel))
   (chk 9 3 2 2 5 17 (p512 [
  0xdcc42acfb7e98b111fa8893a90a9454aa222502485062a50ec98d83ed2b6aa3ad30a521daa8ea631b2a66e1f695c64890be5e913310be43a4244c5469c1d4717,
  0x38c52a43c90e4aabc918a94d4543da562bc5f52c6490aa24e94a21c9557bec2bdf6909ee35b243c93e4392a90895988d544b4cfe112fb34c9e8f243a5f151217,
  0x4c93a5cc148294aab34e3a1feb1af4d31529f1a6791a657a54829aaa38ac842a4898c922648fd1e4895789d12aaf12afb3254a699213dc6aa551d2a4bd988d38,
  0x8fe44a542bd1b4abec9a92aab5e95f172cf15229b67544df4520ea68a16a93a18483aa4d22bc54d34793e8f75cbfc3d9722e59f351723dcec4e92a57a960a0ba,
  0x9371ee57bfc68bf55213145676958d12f9ac828a568a571b08fcee564fbec3fe567b3fa544c47b5194a838da2947b3f87114a7f4f82ab3d2d1148941c33d0751,
  0x650517af4878aa8c559024e4a28d34cb3c7fa366797b311aa891277f9a240c1c2f502329fe64c55461845505f518613888b2b0aa7721d5e20a388c6af27cd136,
  0x38af3fd052e495c6cd38aaa452c8e379f64d49a82faf4a17fc14fd0555ea043493782b559e0bebd98865345124ad052324666ebd2043fe0aa98391b3fc7d840c,
  0xa7f8ff7d88ac14f79aa56af0bd32832c14fd15e3fc5d8297a631ad9e2bcf753435af45793b2a311a6c14358c67f3d82e89d2e69b054482e69a4c951889ff058,
  0x69867bf448aad0534e36d109aa0a5599deebd11f3dd126292713c860d64151d2ea947b6886b2247b0d67baac8dc157a294bd1ed1f4ec5f9587baacd1699fc7ba,
  0xcf2743cb4c4e8a1988be4487bcc4cf1e5a68acd49a92241e0a7e907
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_1 : ClosedState 218 (0x102001002000000400000000000000000, 0x2000000000000000000000005ffe000280800808000000000000000) :=
  (br 75
   (br 77
    (chk 8 3 2 2 5 13 (p512 [
  0x528d137f93517252b45ee1eccb90a045e897a17212f4d78388fae4d17f89097a67354b51c5ee165a68b1ee6489d5a8b92acc99792f4745cbdca33448eb5e3f03,
  0x1869b52b995a54559ee1bc5e8db5317a254d26326669cad7265c847b8d12f67f8d135e66470bd5c9a2f732c9a3fc5f3a9dc7e97a1a2a52e4d36785caf60e25e9,
  0x12c5ca3e6f1f444cf75c946634ac2c8f75ca565585cc149399e84c75fed11723d8ab445a22e4d13
    ]) (by decide +kernel))
    (br 74
     (chk 8 3 2 2 4 16 (p512 [
  0xf52d838db1182b447f99e558a3c9dae112b94b438b4485c24da57bec5590250535295056885e96a31952abb5d271a277af88935c531c438b44da4bcff8395f13,
  0x790520ed520a5d448c140c3f4ba77354294bd82a2b071073ba767b8f88936ae455896c7d090f6bd6ba565299a17a52cb60e4d43da942960e55c8483c645154d2,
  0x9f224b5182bd40c13ea59aa071524ea1c2c3793e2f5038ac241b66a83a0711079838bd16b074ac3b95695a169f20e6b9524f9bc6a8f626307219eeff268156
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 16 (p512 [
  0x2ae57a4d5a21024eaa49f1f6d13fcc96683307955b44a90beb913e3fc9f28da24e9965785f4cd73351a24e9274ad1508f334d5725e84fb44659a32b3ec460a89,
  0x4d42d72459ae2a5a2a524e96a664c8ff2bccb28e5647caf1a2ff5ec460a7d03697288c0ca98e89f2d47d9565a88136ae5aa2a4a320432d3e40b562a27c4b2ac1,
  0x35e5aa514acb0c1528cb35e2618622b58e90327c34d524fae4a32f4a597ad706b9964d44d6a578d7528b9888d77fa2c6b8ba5199a818a8a935cd11729f17a8b0,
  0x44dae689111d47db44cf669032045291626ad49f3edaa45c5a9968b1dcbd2327da7d72103452e4409335c9aea51a2751727da32d57e8ff0fd5495e651133de8a,
  0xf549a26f1ee0a1ee67a0ad1439172a4529524f1563dcff33cce3d84f4cb4468a2e1d45f1bd9acb0a926974ee08157b2cd7388bd3552f21ca31c48faae0665116,
  0x549d2f66b191565e9fa529a64848721c54838732693ab53ec90a56267194ae2252cfb22c47e672b7f9339ac14beb9102217194dcfb898d52271717ad17b85d04,
  0x19c1442a535cbd0cd52a0452a0aab19a829d5a27708a46515528d37e9114d48b829aa47c165170534c862950540cd3678da14a6a886ab1962e8f290883ccdaa3,
  0x546f1249d090e368a4ec5c3049d558de88a7c5ac0c4e8118e6b58e8d2813447d8af27d56484c96a8ab3560a2ac7340ce219a82aa4b21e4a9324cd1c50233c8f8,
  0x4d45ab
     ]) (by decide +kernel))
    )
   )
   (br 67
    (chk 9 4 2 2 5 16 (p512 [
  0xea913a6884763267bf450b557232c4445d1ad3e4eae435536711ae67972891464d9967d26a8da3266a556a2e43e9131d33464bf47ea75524446587288bdd5703,
  0x38f720a9a9fa670951de6a35cfb2e8de731731b678cf2e507344f73d87b9a6d1173353685a88434539829743460a8ec445c9af154491d3f45c8896ba0f152be2,
  0x8b888b506d65abcf764c5c6795e509826a9722ac22c6d2d6e234ae4c9908fd2ada247caf0b92ae2a988ab27cb52ecd49391f7b91657c44c98ba542e477274a18,
  0x55b44579a28f9aaa6804a827b916ab13eb9232b51fa18a50aacb91565aa2e2a68a62399a8c51727da9662c54cd32ca699a62b4452e2a6698a5781dd56c532cba,
  0x8ea17d09629ab31272308a32e4ba8ea249e8f2146d749cba2acb988c5416a82ae4cb2e8679eed5274274a137a6ab945c843993a1f7352223dd3648c157247c89,
  0xfd1dc5c9fb3d1e4c50b96b85c947712659e5d44469
    ]) (by decide +kernel))
    (br 139
     (chk 9 4 2 2 4 18 (p512 [
  0x396a69c853e52c608d69f2bc2555e6997321418ff29f4b11ba0cbc34e5683a7c83956af16a548c557b2516065a09f6a593e29512d71f6af25ea595ec94854715,
  0x823c93d48606cb4f9ee16c331fa793343d8a33266283a36c557a2c52dfe8fa4e12a2f25f338d8a92551b1f63c92ac541ccb5791f35c6b8f2d320eb527a35bec9,
  0x6b7f8f61197e97a9eb04186668da06a527b3127b072f8a546c64c0c73264a123a83aa4ee47cd71118394ac50d66b98a831fa4850383a627d0d66a98a66a84839,
  0x4091d1c4775e851682294cd7bb2d52083b55351b4a5629dc734aabc033658a554a26f73ed5e358d323e7d93c6b156f74f84d5829f18aaf1194f95efd4aa0c558,
  0x4c516acd0c17e98a66a56220d6ab2d4d37ba7c3099a41c77628a5315f63349ab1489888529dc651c5070f21dd4a3693e83b145298a7b946a108ea944d4d59689,
  0xbd8a51cc66a0738e8c51a68a1831d3153a7ec64359aeb50c551942fb5280bdaeff3ee361f66732c68a8c486329b946859ff070a36a99a89408528da7928cbd2d,
  0x2cf3152c890ff8e8a57ec6c98c9c56cd614b35cbd1f40cbea31f61af1d6998a66883b154625e51b5d2b32c659725ea2469a3aaba064
     ]) (by decide +kernel))
     (br 129
      (chk 8 4 2 2 5 15 (p512 [
  0x59ee484f75292a54c64d35093324f212a54b65a7c44ac6908cf698c19b82e4d54f87ea3a83b3d1635c9f1ed23193254a3f4d73dccd2429b9a69f549dc8e98aab,
  0xdeb50bed345b3c5ca164e8d741e6e62829cf6960e61cd2a408f254b5da649c6bcd49da364d8b9a6ed726d733d1824ce9e85a369bd2c7ba0f218c85cb54d73343,
  0x3b52942314fd2671d42d15254609ee659338391b3dd3d166f0bd2946297a5aa2cde51c7c38a164492a5096a4d51d11d6b9f46f242a928c951aa8ea84264b632c,
  0x4f53a1ef
      ]) (by decide +kernel))
      (br 144
       (chk 8 3 2 2 4 13 (p512 [
  0x21e5a68d89b28483a0a8ebdc4dc6c1acce7ba051641c1c97a82a3234bdc849fe348733fca94e5eea5a2c2948fbdee27f8ff4ecd31b08b49daa7b9528ea053eb9,
  0x333b87fc14ab3ee4eaf4fb2c46ca320c9b8297a22ca941ca6a9441d163c84cc15523b26a0dc6719e778292b8e8a5839cccca7449dfecd26e3b91266aad3ed11a,
  0x2b050a927d5e67c5414d44c151d19a828533e98cb0905109027720a8ecad5e50d3b2325a9aa1ec7faa426a64ee334a929a6ac660e41d02af45847d3383866d5d,
  0xa519e49d1b4f9
       ]) (by decide +kernel))
       (br 154
        (chk 9 3 2 2 5 17 (p512 [
  0xb9425c8f7529cc5e8f72e54aa91ee6bc9c3de3e8597a26e128ecc53e4749f1a3455444753e5c8a368c244c91f13ed7264a1519f669cb451840b5cb94fc9d9f37,
  0x2b939276b9275c8b967c143ecd7939277fcf43fcab9397235eaf1f0ee6b8af938c547d472f4fc5428d278294d62895182f749d7a4b46f548a31a2c11eea51ae3,
  0xd54488fb4d571fe34c8667c9c315a6f7172629af0998a7c6297204599c7755b5ca32265192aaf5e8ab56ccf2bc93c4c32d5f0519ea35486bc9d5724e791aea31,
  0x196d51525aa0482ae59e33c2a4ee3064eaf22c97b5c7d9aea3232889464088b4ee3e19d36f752927445190d134aac65a74b90697f93a5caf42054b1d1467b8c2,
  0xa5091f45946ff1463b942812e59e3247b33c57a3234a23052f69a0a1579467b99efd172bd98aa4267054651d7f9464649d27ac2ad4a36b9275c8d750927658d1,
  0xf89598912ab1563da4eb96b94612b3157af45591260882a9696bdd1d49d4a534559123997d4624e51c14fd2f4b967b4415ecb254d17b94617aaf28d1228caf20,
  0x93b14b924e2258533c8
        ]) (by decide +kernel))
        (br 84
         (chk 7 3 2 2 5 14 (p512 [
  0xcc146b334cb4f865bfd1f2e5561f6414ba65a7cfd6890735d7a0ea6b9969f2bd32196af3d8750cc4f44c952e4bd35c2253ed1418a523a8da5669942cf2bd1677,
  0x7865d1c65c9c5ccdd9e27c1fe8382abc45ae4d328c9583cac6594623e658ba1ff07889064cc14fd4f9196b88b33c6bc6cd326e8d89f44a8e3ad11968389e4a85,
  0x67956671f68390622c9f358f6b952419d7265819d962792b275
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 21 (p512 [
  0xe4cf398ab20546224889a651c141a947197b8812399ad14ac17a52a56c13999a771725ea564dcff204d751c1d3e22a28c1c4a53bc1d150e2b596a6d95b155e95,
  0x5b071074f857c1d8a2ac9f6baf62a8b089558b90f6ab4592f194735183d96a8b26c6f5e8699e4a520a7e9aea311b2f57246c529471968a2d9e35c67a92b528c2,
  0x3357a2e4389326aaf5ee35c37b1547074f84be0a26d7b1908168a8cd30a4c144f936bd6bc6d9e4c49ca949926c5297acf1565e9cccd4acee1314ad7ac557888a,
  0x7f8e63d9672931f14aff2f8186969ca94de1ec388fab52ac55cc57a0a36b8cf051338ea722e47382a944446b1c5ae26e627baf499cac82a3e66a6e415a24152f,
  0xc31515335fe445ee9f35d56770a53f55667862aac7babcb55e90716a558f2af0f266c6cd31f66597255b453e23a55b44bd518a1172cf41c2adae57af62a81105,
  0x2958f7578af34cbd1ac2372b2f5fe6ab342bd8a5c86087248a95a235cc11b5315e8c5344369f6a52bc60ae622734f8579a70513e57a2666af43353e48b45063d,
  0xee3c8d0922a51825ec460a1e47fc9df67307fc1582d34f9270a53d8764fb5d560ced74dc6f20e225ae4da744760e6b89bc1cd7829057d9cc52912ab51b442e5a,
  0x220d6d719cf7038b5d37ad8861c48ab16921ce565260e9f0862fa8cde454673dd054ad5ebd1ee5c8529821224f5c87924e9d19e8394a4f18632f73ec314b9295,
  0x28c51c1c6d629728d9a7370d58295618cf2cb0c141d511ac60bdca33353e6788aa0e3dd8266a7ccf28e9241cb9958d7a381ce0a41cf7629725199a3150795a7e,
  0x4c4af14657c1c39ae47fbec
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_2 : ClosedState 218 (0xc00000102001002000000000000000000000000, 0x2000000000000000040000005ffe000280000400000000000000000) :=
  (br 147
   (chk 9 5 3 2 5 17 (p512 [
  0x664d9fc6fbeababd0871fd4ed505e9a650b277faac745097268bfd3a544f953c8293663a56544f9559fc2acb568d4f3e63a2f6129f1aa5e8bd5a92b82b3e7ac1,
  0x4d7b3116a2a33133cb92d4b36a8539726d12234556a5166b58e8a30834ac97539a3050a553922ab2d46aacc528ca69cc57a554c2c2d133dca7b1d5d2a23a86b9,
  0x2cdaa4854b1d50895b271d34c5a8bd64e3a52e26833e4d14167acf09f6aa9e2234f26c21292a9ca144a9ed54e8a0c24a0a74a08ce50525424d54eaac6794690b,
  0x2ba4ea8424542a5166b58e86aa751d638a89ab134767af902e9f31d4156a52d514ac9720ca993e59a56b534d7a21d1d2e4bd2d4b36a8b92cc7b947055284c9f2,
  0x6fa1746725d053ed7a355059ea3a27542a72b24896a21c9734436966b387f62b5c399461a4a5629aaa712b539666a96a8f14e35c972a512959aa6296a9f4e879,
  0x15aac7f23b4b09b344e233941474813fb5c64e0a68a56224f731
   ]) (by decide +kernel))
   (chk 9 4 2 2 5 17 (p512 [
  0xae2e545455763ea76289ead4ab0f784a765929caa82ea95095a88f93e975c83fa22b55998b5b2228bab6554d75994ec12ba5292555eab4d14e6392169cc57b03,
  0xb6bd9ec841674b4853aae9f21654f58eb347cf76a94e3e4b3166295ae8b8a53e53e1ee7f1cc9f988d747a744d966488a56b8d38bd34888b38c9196b94d1a633a,
  0x465056390516cb55191969b3c828c734d092952a2c39d474a5aab05315e889a64c145c309664b9fe3fd175cb552522e2cdaa22f5b33e3ab516a6087322f19556,
  0xfb2e4c7828a76aa5c3fe0a7328a7faa53a1369f0f24d95226d42a51eeb58e8fb20aaaae44baded123ea9acc355727dd2c5ca3a4da8c5a92f4589b4ecd12cdee,
  0x497acc2f662a322ed36292b3149b1eeb318b1711d2cd173dd2e51a74a5ac633cb33de4b3d2a61134bd2d9ead87ba2e9759af56b092b2324b32e5aa2e56a232b5,
  0xf13ef76a87334cf7263252d6559065352fb8a7aa48c156d3db18b8a929e9469715f4aa0eae42c7fd6ccf2cc4a842c1aec646ba2e44d196796644e63415e94b4c,
  0x5d6b1cc559928c8d47ca631128d3a58425d3a5295b4ed8b1f3552fa6d14174f74b8b9276a75087f42c9b5588f26d461471d0c72ce3a3ed3a97156539f64d9669,
  0xd72e93a538a75e94d628aea9ed730aa78e96b5754f314a7152598cf2cd7a62c6467cc6262754d29f1d979972cb194164b4b12e639aa5a98a184972d5662d5f22,
  0x2620ba3c992c53569a56c912c6ac96abfa94a6ced7b1f0b35ec4c29a
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_3 : ClosedState 218 (0x4800000102001002000000000000000000000000, 0x2000000000000000400000005ffe000280000400000000000000000) :=
  (br 147
   (chk 8 4 2 2 5 17 (p512 [
  0xb5983fa372b2128dcec8d9a623669e1583b2dac92df59f4102d4a52e70b0995919475a22e4d190bfc89a568d8fe4acfbaf85ab5cf79d87bb3495ad682485fec9,
  0x459a1665d182ab5ac744ee0e4951d2657a4959a2547f2acfb2e5aa5a9033e507be85cc1ed626c2a3052557a31daaa757483ddc9d9f6bfdf468a565bd6523d8f6,
  0x418b64d891304832aa7d421fc8f55859204d3485496a841e56c6c1440b4cc6a5c828e2c6aad7a2566392b3f91f7f52d4f256ac9a64ba325547134d569f4e8a13,
  0x89b4444e568c9f75f24257d673e53e3f8a70d6b35560e2136755441acccd679055a503575493e5216bcec4aece7c93626c97626e2344c78c8c72cccf20a7ca3c,
  0x4acb98fb5aca37ca571312533d8f1b2ce18ef9
   ]) (by decide +kernel))
   (chk 9 4 2 2 4 19 (p512 [
  0x61114e51247502bd12ea58cf3de36b32cab91fe8491d99967170d72ce222e49f6ac0e32b519e7ba268ba42276062952d3eda233cf73ecd1139345ee67d7d36cd,
  0xab4c4962289a3a3dd663fc7f57c5cb4e561cc64c4c67b4d5f1a71da4909354af97259d1c425a6356a33b0b9699671d908d73546ba0ed38b89dc850911e6bb4e0,
  0x92b657c9f8bcce3b191ae1116b9369f146b92ce47aae4aaa85cc94d18e9211569593f1d4e51929290c6c4fc5c40ea62728130642204ab29e563fe2eb914efb6,
  0xe429720aa7ccdaa4850324281ac6b31395192ea714f4bcfa7fa742937d63abb0550856d4b7ba36c729659a36d5649530e7215c4b8c465a524a98a33dc816254b,
  0x14ba73211076ac0c3dd6f8e8ff3de4333afa6c5469aa094fae88326c5ea5eb1b5c68a93672ccafd1453545a4c6cafa9e5ecce0a23645d572118f0322e638ff4e,
  0x382829e4a68a94654155653d81aaaf40f6368291b45d66d517a44d25485ee20a6abfe662746aaacd781889a3705355259c91d2ba8e98247626974e45e87f99c7,
  0xf923659a2292a949291346cb
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_4 : ClosedState 218 (0x800000102001002000000000000000000000000, 0x2000000000000004400000005ffe000280000400000000000000000) :=
  (br 142
   (br 144
    (chk 7 4 2 2 5 14 (p512 [
  0x758c3557ad350c556bea1ccd2e354f9274a517ad313e7c93aa11f2b533695aae4e33d9a9b165c49133e5555a9325cca72e57a13355514b94e9431a259a654aa9,
  0x653a133455296565cd1aa8a5a56b335d6a564679ff4b4ec539af49555421ff6b0a7b59fd4355c9c8b88b5a93a27c4b2054e5e9ae68b4cb79071f56a52859ae47,
  0x31cb933e96974cc3e92b5757a668ff6
    ]) (by decide +kernel))
    (br 84
     (chk 8 3 2 2 4 15 (p512 [
  0x77c89b56c5e99a8116a92c452e20a5aa5dfe2aabd33488b169a53cbd33662222d72e52507292d14a9acf552568bd354a1029f0973446d4f9ff5b05e4fcc53333,
  0x3c6c698c5414a5073275a25e94e971ae62aac62ad4b3968b516a40a7d1f41ccf19e68bfca1a94b3938d135ccf1a6a78da64689aea1892a8a35c86c520a50a56a,
  0xa2a5b111ee25d9a7119d3b27216af8b309d59b1c7345cd73f8c735e5e17305344889c59e25e7bb5c671372b1ee834f852b5cb54151319e6ba6d460df0534cbd5,
  0xb14f94145d53cb4b59fe6765a15753525ee3e4b333cbd16a59976963e43f99e96acc96b459a524d14ac66b1c29e5aa2be546494b19ee6722292a8d4a514a7d2c,
  0xf92cca4a4b1934c1c57a7c8a341d8a146bca92a5688c725ca588c40a229118f2b59859
     ]) (by decide +kernel))
     (br 147
      (chk 8 5 3 3 5 16 (p512 [
  0xc922bd14a6a93e9914b2d8289712e69af48db55464385092e3faccbd6689f17a669aa7f34d5614653954224aa4ae328f1a63194e465729f0b38290e669fd3ac7,
  0xaca73f8a2be4a4c6dee1fcab8f7a4ad4d5438858ae4099e5590e9f17a5c95d526fe67bdc8fa58cf668cd42d4b17af74ad2eb319e33daa419a646cb331aa2a945,
  0x555149d688cf3dca35eae42b325265f26092b02c4eda24fc1d8a0f9344e70511b31936f7182559fd4a6a867a0f052ad7a20a4dacf2b52cb3a56ab4ba9c2f4cf4,
  0xab0fe136bd2d53e28c4ad3eb5838f727cf94150752b148884e98af9559494156a20a55be5493454a30452956f951b5c182a520e4093ec533df2a120ab3a96679,
  0x3fe0a52546bd0b3d55254b545829058ca94
      ]) (by decide +kernel))
      (chk 9 3 2 2 5 16 (p512 [
  0xca962e2e4528d35cb1cc53fe564ac4e946958f752a9653cbd98b14971a3431454b6d319538689f2205ef5d4ac34d5fa99f27ba56974d8711174f9fec526d9b33,
  0x9ea369c6c296f762a863154b4646bb1ea654cf91a263a0c772168f1f268d7d1fb3868b14d52d6ba1a63fd8b533e4d11164f92e44b5d7a3fc98b14bd232b51468,
  0xa18b843a0ad731e9217a59dbd4b67853c9f334eef92f4a4b5ca599a425425ac5c5399b2b628834acd118a67b3536354c529c53e2e63a1c6b8d745c539ae3da59,
  0x314ab0c53dca7a48c5a9af4f9518315ee68af4f96988c98a31696a319ed3958688cdaea930b0aba5c648ca9e4654ebd34d8f2d0f23358e21ca313eb53344f98e,
  0xec73dc85b449b3159a304cf182ab294a11ae509172f56a730a52f5febe8ea6a8bd69a16970a562b35470919e7f8bd2ce328585d232464c5a4af453be5ee42ccd,
  0x25995d1665094e62d245e94ac78c8c169d2c45cd12cd2e18a5ed747317a9714ea498aff7b86ad2d492d5252b656d8f4326ca4b165e3dc69ab262c5cd131d0e0f,
  0x18a5389b89d7cc7464b18d3466d69dd241fdf
      ]) (by decide +kernel))
     )
    )
   )
   (br 150
    (br 149
     (chk 7 4 2 2 5 14 (p512 [
  0x8a4ac59f6a54258ebd11e2eefb1f58e1fc8d916cf27d0759859a94c950b3446d664ba0eb520a5aabe479a6c51f66299e14f514b91614a67d2d05938bd31666ff,
  0xf91a4a49f23497485d14a9a76a7a8ac927711113858a73453b5c545938b354a94af9662232714aa963a74599168d9f66994649d3334cb3838a
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 18 (p512 [
  0x50615eacc7fa84f95a851a37053e54709f4c9a6a9bdc7cb3c28d2f6bb26762324da5c92aaca93ec3e942b50b35ad14d320f31b2897a7646d7ab33fc83b459b21,
  0x64989a259b169b491fe57e8a3fca750c9b166a9529432c7531ff5f4e88f3447d89b464a97fa26a5424a3925554b3afaa3315e88954cbe97a82b0482b3c4b952a,
  0xab3ec5855782c4d09466a619aa7c6d19a38f755d4b46c9c94fd08c7bb8de7fa0f059790735c46df28395259c147bb153133592334699f6ff414a7a1669a0b1b4,
  0xe92aea95a6af6121a29396705254c50d15ea042cd8e2aeb37c9022cd7b6b23f473fd9a3e4cd3159235c5e9f6f93256b5d14519e53c6c9729e66b1e0a2876b20a,
  0x684c9c156a56bc658f5312a7f8d323ed120aa5a3c1a4a9b2c657a5349c9614e49cdacde7fc149d98b4b4647f9562736b544ff82c4d220c789aeabd98868aea1e,
  0xd9391314b4ee4e4591944dee414b5519a6bd24ef9678a6c244d98a7d9d41ae9634df699d44cd29e82a5e20e9689a2dfe19e97c4c89aaf4357cd34246791360d5,
  0x7c2ce5a2cd1073dc8d9ee3de4ebd59ad4426967da22594d129e68cccf97b8a94c4cd8f8d717af752e2635ca7052e1577829f24ed9ad10f79d8f729f6b55a96b,
  0x914e565af9519d94f4eca78ab25cce4ca948d98e7d7b892b5cc73dc8d92e7bace961ef3b29d3151af4b292a8294a25c67beeae41cf75e8fb2ac41d2b4d1553dd,
  0x8da9c8db33454e4c2a444894f1675f4ecde29d929d2e209ac7a6446e4ec14eea29ca941837d1f4
     ]) (by decide +kernel))
    )
    (br 166
     (chk 9 3 2 2 5 18 (p512 [
  0x267266c6daa3fc53a933942d11828ab3e50557462b4c6ab1e41cc7aea06a715db4aaa12e51555a6bd21269d4e4a2a51744453ebebfa0f252368b98a85d165733,
  0x1ca346d4e41ccf22eb929d3e7b9032967b85998eab34e0640cf720cd33eece52cd3a9af468b34c99284fc5d03a2c24489fe4d99229d070cd4d8b99cac31f1175,
  0x3789d2f43f9250252a543ea8a33cc71ea8ca4bdca7b1ea2ace28ac7564c5959755be926bc14829aa516825e8c733e56cd8d8acb1cf781ce42ad1963a0e45d722,
  0x414cd062b354b8dbe48c98e929f35d7b82a6a28cb24d31414ad9a3dd8a68aac54716a72329594eaf9715592ea581d14294b34460a5adaa5249d45c95a8e31d0b,
  0xeda4a1326a2858d729da7032175d928679ee33cf769c9481c6676445fe1ee46f0a19f1b445132598d2c8282bb3d2fa589b3159a192cd1f3052a2599a662cad52,
  0x997a5192b28d5703103a8a2e5eb34a899ac9ac867cae22314bd3557598c6c8d93b46e3256d3b062aa56fbaa76a8b026bab31b82d5c42d515bc679cccd3dc1fc5,
  0x8a4a98c7d2f46417a43d6455a32f733440aba575926897a29cd32f6635192c0c6a85255305bab0222f25526de17267c94254f792da48cd46765452b2a28bdbc6,
  0x8
     ]) (by decide +kernel))
     (br 102
      (chk 9 3 2 2 4 17 (p512 [
  0x149d8e44d1b293414845594b2b59907628d532481a2f4120a64cac25a4419e85e152b23d8e8fa2efb314629f63149535505488ca33c4da4eb322ec595a964aa1,
  0x6e5633d271aa4aa8e88b1cf724f43a08888ee41b1c599365195622507b5a22122c747cf752c15a22d567574958f749e0b0714b1762883205412570764c946792,
  0x142acb5aca0a33d0720a67c9cf75e87dda4a994b0548847aaabd2d495276a1a176b1ee48d1c5e91248a96ca13f0345e2213685d653b103a8c2463a0f2718e67c,
  0x4a368cce2218b1b4ac3eccf50636346675f07f416d63e52b524c58d9114ec9c8ba4e7bd0e7226c67becb9936c941c295eec59889b277572a32b1594e54ad190d,
  0x66741216555415263688927959139794941d2b62ce45494a49d075e95d958a915552d85a32115246c7bdad667f8c742ccf1a283a0640d8b2747c8dc5c5594a41,
  0x2166295518ebb99f5d938d52931b33d0b166c7ac8c756ccf889277f95d3e
      ]) (by decide +kernel))
      (br 146
       (br 82
        (chk 8 4 3 2 5 14 (p512 [
  0x88c740cf954d4f7d242cea12bd1eea995342efb4f20635cfb989931f16a419f641ce681a7e4e46431a32f726c790da3f937054b888a0a35cb9beaf4c6cad529d,
  0xac5d59946b516642d19638a7c6ca38b9ee1af0b4646b94ec9088b15195398eab8188fa9c82956f718a85c1ce6634989aaa33dd059c88f57c7cb5423cdb050c54,
  0xfb12ea795305554424f7979559092f7d93b22c6b0332399c4ba643e5224c87f909537d829b44c8b23dd022
        ]) (by decide +kernel))
        (br 94
         (chk 9 5 3 3 5 20 (p512 [
  0x7576aa2e47129cca49e8249d4334c83d564241cc733c651bc973eca751cc4ac9ee2335b41c5ac0d3115695b1e4240c90a75473de965846b6a2a198a7dd66132f,
  0x36977b89390349e9e8f16a4ba7e0e25d8e24e9525d9e2a662be51929f0733d4ea32ba2d502574de54d21296a9a435dbe97d2d467a8c679f65aceeb3092ba4456,
  0xb21eea5d0d510ab7b8692e53b27172264b91a35d676b2d78282acb58da0f594668e08a5ad65198b8add643de0a5a8a75999f5d0cfac9195cd96772122247c2e5,
  0xa363791eb31a6cfb3c9c4799e31ccf1ee82aa281c6d17ac86299e5a9a7595ae9e5657d5a55d9d8d71a6cf3dc8ca163de229f13a4b9eeb321688a574f93d2c47e,
  0xb5ba7ccc6887da7ca96b89d3ec7baa54e638832d4d38389d54426e76f71aa7b9a6954b88dc14b534d9e4144b99cf715981a571b5988fa364ed437b8b54abe47b,
  0x1ce551a7a76f71f2678cf4ae724ed522b6ab464cf2d5ee13a5abe47c96acf4a919106255565aa07594ed671b2ce40d6f15f4b98ea1a56b2222f731c69a170712,
  0x8bb4cc55744e51e8fd9c4d9565a4d13e5052830751d11ac88
         ]) (by decide +kernel))
         (chk 9 3 2 2 5 17 (p512 [
  0x71f28ba9e988f9628ae9f60aa72d42069b4ad4f0728a82aa5923e464c1d1f156d145c7b87cb14b32ead505082baa96228871ee6d2e8a29725d5a92b82e36229d,
  0xc735d1f1f34f1fc7ca4259a565daed64246b2a09525a821c9cc55386395290ae49d8e6a7838c69f6f94ad124ac7cab77d4b9592367ca0ea7505666f8287ca0ad,
  0x9c82adf2c6d05193ed3b14137a3ea1938891565d3dd2ea76a8b32048f2568385d559027db143e60e4ad666bad5324ac9ca32910d2b9504909f2484f91c4c52e8,
  0x4c540d3250a9c82aa459a0eb520629e3f33649f44088a14707344fb2e8d30321ee812a974599d56a3dc9790745e56b312b3ed8e479eea111f45d1912b7c9663d,
  0x16682a627c8c534cf91956a14653b4cfb25663c1572166b507c98cdf05548752d4510caf920419e635c9f653b55425645d2a4316b254c1453a62a14c88284bb5,
  0x59d8cf70a39224b53902d508f599a65590250a627cb144ae8e8b902b90baa39024aaa4205727ca0ab5
         ]) (by decide +kernel))
        )
       )
       (br 130
        (chk 9 4 3 2 5 19 (p512 [
  0x758f3924260d5441ebb415c9391079098f59152ff0951364aa969d909078cd744e5464b95d9592ba5a363147155af47c8a9df5555eabb4f538a0a168fd768b33,
  0x93b107519675d52ca5a8a5755357e0e49ca963c845ec6e569d11b9c8ab20c8f5e9fe576563144b9f490a228c8ff41956bd6897d296a1abf5d12756642959595,
  0x449194a94245bfc225196b9275caf48c98e938a8d2d43326aa3e4fa464f92252aa7117071fe64a0e1f6714aaa4112aad4c4aace4e225521aa389bd2f3fe729b9,
  0x984678ab7b921639cc7b93b4d98e85a5c7c8fe4b99ea945af4297538ca3e5054b282506a6c717fae92af90c2c2df27f98f399389550636232d72e41e8348cd74,
  0xe5ca0e49d3b8c84d556a3215182face6f2ac51956912644aa5c264975392246d7246d2a830de418773992e8f6385ae3683abb59146ff44c7ba3631d0650cc155,
  0xda4ec5927554a55589b9dbdc599569da223fd11464ab4ad0b9399d2e47d114e4b90cf41d11a08b94ae732724e4d99e95c6c4a8fe4793b4ba567d8f94ae36a714,
  0xdc5294e7f548cf29e54676a70fe5aa3d2b0d73fccf22252b05062247ca7ccf23cde5ac9c3e54ef70714492a27c7f48aace6089264a590a222ad0b9cc9c3555d4,
  0xb42243e9564fad5ee27c4f94ab30ca35d118d9fe8304ac6d662cd4e0e230a54894f865529bc1a48952aacfe14a7f09f7b8a53f9bc8d9ee35df20f6a2ab48853b,
  0x41dfe5d48b95ad44d916478f92cdaa5a9891a48f144c58ca1689ce44a83064e953dc4a9a6b229ca91aab53e8f705b58e4f5944e721ee3cac727a0939354c5489,
  0x52545232b195b7b91629ca32e5ab210baac9fea8ac6515597bd047c95952682
        ]) (by decide +kernel))
        (chk 6 3 2 2 3 12 (p512 [
  0x45cc111753b2498bec90ad46998a989f6b916695a322acb38182aa32d32ac8cad2c540cb33ee725fd031eeb4a9cfb4b8ab2429591363a9ca0a768face4e9d
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_5 : ClosedState 218 (0x440000102001002000000000000000000000000, 0x2000000000000000800000005ffe000280000400000000000000000) :=
  (br 98
   (chk 7 4 3 2 4 11 (p512 [
  0xeff1fea7a728c8a94088f889613fc7fc462a598445feaf2224e56f4469ef71ae2745b1e4d77f9eea31eea3ced4a1fe95aacfb2567b1eeb32568fa1688a768b4d,
  0xef275387e16fa9aaef72be3e102558af21c765ebdeb6b304958cd38294623e99b5caf2c2c9943271334e5276b94f2f55849a9c54296fa44c17a3d7a5088f2953,
  0x227112644e863518fed71117babcb7aa739044d
   ]) (by decide +kernel))
   (br 94
    (chk 8 3 2 2 5 15 (p512 [
  0xf31c831c5632ac8fa754e35c47b3da229df72725e58d5e67826d1f4ba0a9d23e47eb6a6aadee4152f11f5330425482d8cfbc2a74112c9aa238a9f0a60aae4eb3,
  0xa6972234d55b4447d13c996323e97c859e294898a8a5097c9afa950ab2fd569a64c4451f33cca44a951d536a251cf79da9c4f906549135fd1e2265b559134e8f,
  0xc489cec5451d639eea789d4d89512aab3ee9a67a2b2f047c9f52f0aa7bdeb64ed0952d21a68adc7d1d4665e4be2b331137b8a5a94cf47d1e34c9714652bdd3a1,
  0x60a86ff119a5d7c90c2c909212754d7bc7c3dd12609
    ]) (by decide +kernel))
    (br 90
     (chk 8 3 2 2 4 13 (p512 [
  0x7c74cfae95d52cf915259a04ffa1bdc558cf658f733d5d5844eb056615eb3958af3ddf22ccd7152ff0af5992a9d50867d3c9b2aa1298295a5ea5acc7fa853f27,
  0x9e8cb5e672f14242cff19f2ba58ff23e7fd142e982a5908c150c5492a59c654f97d1ca9919a59fe226de44cb311d2955238c7caa94b2f12e7ca74ff1f8f9232a,
  0x908d751d5caab4c27eb68a997332ae47d152a4cf243136b996ff0a399a7620b1f266ffabd3c7d86533c7fc648c9f6a3a58cb2cc4e9ff5757828e
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 18 (p512 [
  0xa64284a334d0ca44dfa2963ac19789592b2a63e90895c4ca560c15fe3dcc72124c94a828f78ea9c0ca992a2912963e8ebe489a565163e64dfa7f8d152b064e9d,
  0x632c75d398a735d2e295531f4448fc4e0a1ee51c7d4f0eac10f944cb34edee3dca38fa963a44d4f226b1a430509b4b95328d1952c7468a9e529922a4d753e0a0,
  0x2ccc1544f955c747c8e67b966559fe3fc8f4f885a26a7c151d4e4fd63a864ea504ba9e64d34a52cdee0d1afd6d4f0d128eb71f89a562f3332ce2214527ccb35d,
  0x91d6152b63a85fa33c88c54fd3046393e7c8fb11e7dc145e224fd64a9c27d3b8a982409facb0fd4158e2ad155544085e9553acc26483a8a76d119668a568f8a9,
  0xe4b9fe1a3112643fd3288d0d5244632858f74daacb8afa3fc9b42d32a1122485515f542c18e8811cc979f635956c71522ae228f8972ad4e47cf759a547b8b355,
  0x9dfe67abc7f847cbdaf331567c93e60a8ca7a862ad4e5e5095996f2df4f89a561572f232a74ae66c78a9112a4478a942d9620511689361a26553a5c7b9a295a3,
  0xacff548c750cf747c2be3e638b7c7def451467bbfd3390a763fc97a9e5495b9cb1e262ae7fc7cc7958659aeabbfcf71797b98e47cce221ae84cbd134ac558a12,
  0x2231c693fcab18e55c4cba1a4daa71ee93850cad8eb30ab2e9456495e598531dd428f12e5351f559322cc6395711548995090924582fd0fe858f727cd73fd2e2,
  0x28aab2449f18e12e7cb5d275589160b442bca63b9aea119e7c9
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_6 : ClosedState 218 (0x40000102001002000000000000000000000000, 0x2000000000000000c00000005ffe000280000400000000000000000) :=
  (br 98
   (chk 8 3 2 2 5 17 (p512 [
  0xed4aa30a382a9e3e4557533493a3abaa26585a69d5160e3349928451e236911d5d511a5a273128707152256624fa0f3307552a0ebd152a88a92f68e83d35ff2b,
  0x7f1b23b4559abc3ecea1be2a9894d2644ca9b3145692ff09d51c8169c1c24ac23e9612cc9ca960a34c9fa596f236a757626226b34c68a3345060b2751c3d88f3,
  0xb3aeb445385594699b5d4a939ee24e7f28c50d163f8a923cdea3b5cf75e927156a28c928248a1c55a9d024251ba393ef759d2428d053b94e52d13939ee49c9c8,
  0x8a9662cdeea5c9c53e3e7bc4c8a8425eec3a4ea50a752a137d2b68ad1d567dcbc9788f22682a0cfb1bd4a0f682a0cd37b8a91567da947bace3e1228ec7c205ee,
  0x414f722a59a8652a62a3c7c6b9754163ea3841a9cd7a7ccc
   ]) (by decide +kernel))
   (br 90
    (chk 9 4 2 2 5 20 (p512 [
  0xea39fe28a679fe83abc41e3f3319f276584ec2c2755f5799e0fe8399f612ac2623c9d2ad53a5c9c2332741e8a55aa74707f28eaf93c6c8d91b49d9a90c7d672b,
  0xa883984c12945591e970aea904b7ba0e4baccfb1527c91ecb116549474f57a82996ff4d84da771b2747bbe4ff5092f3fc34e87071ee838c1529457fa6e3b2123,
  0x6612e478e27d2247fc14c90e244aa48c8d754b2c41d1e1c556b3b297341c839ee66a76b37c8bd32469cf484a244093a8d9ee3e4993094b3dd134b8c926552b34,
  0x7faa4528e21446b3e87d1a697c1c7f94a89828971cd920ba929f4712255250d1920e2260aa9658479f447b354b46c2ac99649844163640aa4b192f415eea5a5d,
  0xab31666baae92444b32048f53c9b0fe41d66f92fb493fe3b5d12725ef75599e35ccf8da0e236b353ccb19247d1d59bdc9f167077c9491751310644aad7a58c71,
  0x350a544a8fa0fa6f296921417bd25273e47ca0f110af8d9f2839566f2948f23a7ca056610237a0a529f2b350a7c1c4fa49d3b47d661ef5320eb3102a5a85f22d,
  0xd893a044da9f1b12e7da75f27fa84308e218c8f8491b09d3e5ee57d0c8fa0e516930b293191ee47ccd0ff437c88db34ab1f345a4c9c155532257b09598829f2b,
  0x270d73dcce4bccf3dc7e5789b60c6d67491564da0e41e1611f0722a6683f90f27335ee46d1e18c8f4b99e8914a47a364e4974e9f4939ee49ee74b59be44151d8,
  0x3354351e3e26c9723cfa132d738accbe94aa3847a6ca53e89951cab38847d140589a319324dbdc4765e47a174b2968594b33442f2b7d649433063a58455d0e83,
  0x49cc11849b2c6358731ad3945a244b9f48e8fa7128e7b8f735c6f9791e
    ]) (by decide +kernel))
    (br 80
     (chk 8 4 2 2 5 14 (p512 [
  0xa1f9fe53d3d8291e3241bc8f93a6705ae86391b26dfe1bc8f3fe4e2cca98fc14fd1ff1d9591d0e2ca87fdac8f668518ec164223a4e4c1ca91d246fa6f325f29d,
  0x6642a512782837c14a50c7828a5174718e8528fe374959849ca97fc1442e9a82a965620ed691e7fc144164a2ea964246d271bca4aa72f257071ef1f64b3466a3,
  0x51272a898ca4a56a694d55a370b12b4592e59a6e0a29c49f0a44d2f4169219656c7105a4a7c7b93682be46389f08a89a9cf2265ee818e93b26c4ba1639a971d4,
  0x7919eff0ff3cea4a0a72679f23e50b524a90519f64e35e176b3785d7fa4451e62fd424a5a56255922cc9dcad49276a9be64e3e46b4d84ad8e6d14997d35fa4e5,
  0x13264c4c
     ]) (by decide +kernel))
     (br 89
      (chk 9 5 2 2 4 19 (p512 [
  0x6c74558515351d408ab25d05be8971eeaba3af69233cc713a9da5c4ba962ae8ebd28e3795654d92cd1929d8649ec648c93dd153b66aa4a684ca94cdbec76432f,
  0x758e2ad193ec8fa0435d8755aae7d92ea597393df57a09b6ba3eab3ee8e2b647d0cc16488fa36cd19246d1f529134ac1466a0b4153452e0aaaa323ca12157436,
  0x334bd40bdd474b8c9504a099a82a326494b1b102528fb57e4295a744ad3a8cc7425d9b472321c4554490644e728f57c7c8e8ab3ed4a669630ab1e54b0511968c,
  0xc1428a8ac15212a5124f92a9cc6d635399a294299027eb248ec64908cd086bd408cd648bd3e54aab7b8a945539236558c9274812acfe43bdc8f33d16414c9334,
  0xe57e3688b1c65a86af0e3099394583854b1d9e54c11e0e9d553b7a5c7baacfb5e852a86c71aeab24e6bab71b4ec6397a236fb67cad078ad1c23727829920ab21,
  0xbabcafaa657caf64e9634553b1a3e4e9d20a2a5f28c89f1575f466a6ab9053359233cc72d6888f62bd924da3255cacb7b5c959ee9ea3289d241bd5efb93c6c2b,
  0xe8af4b956242af27c63a0b2b2c33b83919113bea5c379413e51d63844e0a4bb5ccb4aebe7f0a5a0ad7a98ab0e2793edf295a7c5e9f22724f9bd118295d8c8f94,
  0x7dbf52a3dd7a8105e94a31d1937d7c25dae9f93aac52857d927da958e7e97a106a52f55e4f52b0bd4b906af33c5e993194a97b58caf13685a5ca195e8b83a3c8,
  0x16f19a678af4149795c1c5bc914b8c93f499282a2aa7054a90b4444c92305464fb52c9c458578fe7b9d52e7d87f3ed2224f533ed4a4647d888a5cfb38b34
      ]) (by decide +kernel))
      (br 78
       (br 101
        (chk 6 3 1 1 5 9 0x294a75750720e10b57c9d1f08393bfd3e0e72720e53cccff52d532b045bde0a66866a0b534f6661f7054755e2a59321 (by decide +kernel))
        (chk 9 4 2 2 5 20 (p512 [
  0x263f5306f5398df257419d5264953224a952b5d1634c1c60a9cc7cd1959392a4a712a54cadfe2a4a512a38952a7344ae827bdd4f050a529cd1259471d336429b,
  0x5463a661cd4b939a7053f46397a1a4c668a952e3ec899463c8889a52b2b24e69be41ff2b39c855e8f0e266851af41bca512a3b5eb5ea651452c75110fb1b06ba,
  0x52c763229d922162f5213fa947320e4ac51a0e65224c61aef941da611b93a3ef92f4fe1f6378f6f918f0738a9e0a20ca307b1a707828f27e87964a9d2a243252,
  0xdf6a74f8a51fe83a9c53961464d7a99467daf4cd3464225c4f992504a3485f2a8a9ccd95c7c3887cc9d4e46da22952b345fa668d729da60a56b94e24506bd1fa,
  0x524ea5539a27dbe451bfc3e489345567da5ea65bc7f25c55a0a51be4698bd2945e34c9744cbe35b451614a8920c53edef92d64094ad13ec829f23e52f4155654,
  0x9544929a252a272741c8384960e5298f2744d4f3e9f67fc147f97a49d0752a631d24afd53cac5e854a4e8ca667ba9cfb28c139a67d9eed110e5181ec3faacf30,
  0x68a52865bcf793a66d720a69a8698946a78ebe4b8a265287123295154a55384ba944951283a9e0a688a320a529468909797b442aa0aa78e90766c84bb89f8391,
  0x506263fc98a9f272ab13a9a9c8e9094a91192b457a1075ea552566d7441e4a2367d35cfb4f543538972367f071829a2831ee829ae890639892241da2955e9076,
  0x71eabb5c68cbe369dbec2f6be0faa528c296a2a77f8d71af5f9389da9c46daf5b978a7554fba7c4c93860c4d1d5353341d4e44d3d2aa89a541fc719392a8396b,
  0xfac9294d10835594d8c92584af49397b0517a68855a949925d05448a528cfb1d29e1568ca12d7127979ee7fd0c4bcc57a2a2a541497d0e3aa709c95241
        ]) (by decide +kernel))
       )
       (br 102
        (chk 7 3 2 2 3 11 (p512 [
  0xb3de3e9714afb12e7c90697aac8f9f290a5e25c817b84b9ce0e2ad217f9491797b91183be42be4e8389749e3f2b13344c854a2927c9ef4523c8faacff3ed22cb,
  0x46c6b069549f463a3c1ce0e63a0c792760fea527e862a4fa10cbd4788
        ]) (by decide +kernel))
        (br 101
         (chk 6 3 2 2 4 10 (p512 [
  0x10752d27093b3ea655c74f71458282adef3341d3647e16f91514149f1e64e1932751e9641e669ecac4da66a58af4ccab3dd3b548c11565f52ea942e3b21
         ]) (by decide +kernel))
         (br 82
          (chk 9 4 2 1 5 17 (p512 [
  0xda9cd14b8d729c9b1a297095539a34b5584cb1c892ad5214e6bc7d7312ea595743063dbc63d2daf0b11e9b276a9828d7345430c14ba6c68c2c5589968aa63b21,
  0x4a3aac419569d911a5de48a23e9531c4a98e83c54fd649431517fd2e9a25d4924ac7106939274bc1c83d1c4ba4e53c7da32b041d2c617d844ea2c7254612324,
  0xa872725e4b0568846e0ac93ed631850be0abaa7a7f0f74155640a6d4e2871f0f2c49824ed2e55c9c55aa4518ab28d3260a6e3af918e31e2699947a58bd13e7ca,
  0x15f4312ea5a3652da30b14e68a6e0a0b4ab1fa5ea3a3eaa2c7132a68998eb4553490a325c79324a9c158e24f1142d0555a8a27aab46c8da3e47cf7a991b9d8a7,
  0xca982a2ac91a216d797d975555562de93cbd5128e8ea991317a2654b44da28489b53a5c2f4d16b96353aae3a3444650953d7a5be3b2fa68a6c557d648bba6539,
  0xcaa292b463f6311d6b94e4d9158286bab6c728d4b559f64e519414fb52c7da9ed124aa78d8d755cf746e7617aab1fe9b3f6662ac833ec4b9f655b463f4d15249,
  0x1831944c92a9cd114e44c7fa9d7a68c441e4f74bc748fa867d96c99905446fe3fdf64bd274551d0d74dc14fba791d4148
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 20 (p512 [
  0x5a65fa1bcab444838da49e2269264959a2345118d98e89a9cff0ba31d2b888eafd5480b4f9a2aac3e8d236895a3f451a4c64ad3b8992b31ca2dad8547a9d9295,
  0x56a98ab32a48af448b064f118294d51c19e89d052284dd55514d489568484bd1d6b29a38a7c9b6bd4c8f9a32b17a2ada295c446883d35cd1328b64186baf5a65,
  0x4d9a3135596b1fe5acff55af4559823e94924eab17a515565c53f7d37b44305223ea8a2f42e97a3ebe45346948a8a11f515f2916097b6b378bed0d277fa9c3fe,
  0x51323e1231c1a51e899f49da8e7fc264e98a9c63a7c7dabd2e25c89424d10d739805192bd0606f22c9768b5ca70d31c5ae53a3c32d549eaea9089753cc48594e,
  0x8aaad67ba2444922710de7fa2b13559d452d210de479fe156b9075195e0c793a3231c8f37946a70b61a6d7489469f0caaf7d87bd4c26c6123c44e3269ca8fe34,
  0x3aac6b9a29088f3ecd7b59213de8f1b4d83fa8cf7484a990655b4502157472648115b4568e40d4e5f251a64b9213dd121c43ed2f31a267d0e22e8967fa248354,
  0xc62b550379f53e28d054cd071fb2b539053ec82a2420e2237a2a9f20aaf28d1e13f211a641912d11523f8a98ca9e3620a7bb5c47aaa68a24a9558d1035a45ae5,
  0x132a482be47f956b1a9aa744c544ecfb20c6b538fb578a799f1152d2f51c49df6419638da9d521526b344a7448a4aa62f1c467a0e20d4e55b450228cd32ac53c,
  0x53bfc4f9562ad136b89b1c47f1fe47a7caf1a28991eab4493944d526f14e2a952448939ff2b54cfa58cc748c448294618f7989893a322f5351e2d6a923dae415,
  0x10722506a724430512ab2a4479562241836b44d124cd443dd125f1328f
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
private theorem m1_sub_7 : ClosedState 218 (0x102001002000000800000000000000000, 0x2000000000000000840000005ffe000280000400000000000000000) :=
  (br 127
   (chk 9 4 3 2 5 18 (p512 [
  0xead1454a78ca54a0a3252d3353973175588344c20da64ccd331ae4476664ce5629506d1458409132127499b5c2960a14b3349e3ad123e20ab935c7999a2d3697,
  0xec17cfb2f4756a96a2862a66a547d94a3d8335c8fb32444c654317408bd0fb848cea51f65299a9d688529dd2b29cd7133a68e2294cd90b448a91f35c713ba560,
  0x4b45abc1731949cc63f96a0a4cbd2b4f63321454af34c5cc9df60befb1ec5e9a6d70a73eca590a844bd277da56b90a790a0e18d155cc5d2a2e49aa9a34cb990b,
  0x2f44097aa72ad467f15698a2a20d4e839123545392136c54508a7286322847582a95074a8651e4c90a541ef65aa2ac519a53a263c8cd4aa850249d96232c18ff,
  0x5924e4c55a8c920afb53845a94a741840a9cc92d4248c95293a5aa54bd14e9899e1ad4a83938d7698c529c62c5c7da3e484c952a632718ad322d5622efb314d3,
  0xa9d1075a94a1aed332e2a668ab20a344e33326c1de662ada22f51d1215e96a811f49d5cb4c8fa8e4dc6c9e0d399a364ce2f8f14369992334a5559dccb33a2c25,
  0x9aa126d02a30fb279073eda6338d312e363ec9acc507938c54e44f4d89398a539cc9ab4da223e7313cd507920e4e6b32d3e1a70746c6d1ecb520e5a94669c9d2,
  0xa519482aad8a5a94e18aa533d0715632877698a5196128393d2a316ab3ec559f6319ac7d98a55c7d3e1567da95070fb150922d63ad722a64a9c539c4a6a0e4a9,
  0x4853e036aac9e9516a9f3cb4c13e50c7c3f132bd32d6a2d59a73226668773889527cbd2942554a53c6ce61124daf48292aab69a443e89ea44691f4de55869a44,
  0x18f8b97ab524e2731b4cc909b57a
   ]) (by decide +kernel))
   (br 131
    (chk 9 4 2 2 6 19 (p512 [
  0xa8c247d3d81b4c628d54157252a8445549698c228d21819671945881889ded2bc195c28da6649676f17aa4a4f2f0b9999470b112528da5a8794e90359c7d2e9b,
  0x6a2bd8a7d3350218e431ec3dcec82c2d66c916a1474457a7cad45ea4482a4249c4f36a75a613a2758a2f99ed32d4699aef940d464150357c5c96a849329c9218,
  0x93ae493ace169724229e0a4167a13a4b9271ed3b82a9cc5318af3b8355a63da9d0b639054253d3348ca864ac7b9398e1ac6f2651f69a9c62a952a1b4b50dac51,
  0x6996a0bd4eb4d3b2d5162586f34440cd1408df3b12c5ea268e8af40e768b24e57c4445a76688a747caf2268b12cc6a58c927284b54cc5360a2851f6996f998b5,
  0x44ea9da613b054642e52a68b4cc73993b4acd32cd5e216b935ca7b0e732624c942d331c5096661334508d331e3259c54af45a0c4e9512bce2ad82763e99ae4af,
  0x3a166b2427c95e7b1ae475728b0ea3da75a60d7274855131c31c7b939175f829050a76aa0b3d1463558e8bc745763a82a7632a10f69584caf40f7054e96ab934,
  0x326297251a2c2e54662a044e899415ae5ca55a631467a172718a8b19c90a4e2f52ad312a45a0622d72a322a3352b40d8a23f2b5ccccdeb524e40cd53e4de4cc5,
  0x9ec53586b45895ae62abd51927111204772b1ed5e4c898a74952247d0ba88a646292a6f204274d23c8de409ad4ed314a14a2392b198183da6503314b93e4485,
  0x1764f592561215293e59c2d5b24f2b6383ccac7ca564ad4e49d733331f0e6f26212b0544616207112f46f3d86f458874f5218e86f445153140f64e859254752b
    ]) (by decide +kernel))
    (br 139
     (br 75
      (chk 7 5 3 3 4 13 (p512 [
  0xe57992032d450940912a72bd7a17b211fa8ec4ca35284d57b0907f5ec845ea4ab94a890a6ad547490a946ac2c8914ebd4ec649592a2b6812cca1254e24acc6b5,
  0xfeb1a9c3c87e1727927515bf897b54792a29d538ce1c4fd57bec3f4716582ea558e508ab32c6a94afd14a4ac554ec908158d095c98
      ]) (by decide +kernel))
      (chk 9 5 2 2 6 16 (p512 [
  0xf12a5393ea547ce632d191665099613c6eaf32617a369f15e8cb1d16166a5344d51ae5792a5991663c648d95eab1322949d908d62cd2ac90f24a8a56bad4fe83,
  0xccf92bc7caf5152568cccd8e2bc95a96294bd93bec57b241fac993a721ea74959f619c53abca6a10c557a164fad63635ccb0d2af24e6585157d3ca6a426496b6,
  0xd510349d029ac745596abd448fb0a52556aaf22d0327c6ab1c63a4e849fac959c6443a1623a2f42e4257e1251e2a1f67b12d4e2d4c927af9464bd2329599853a,
  0x58ecd64a84538c5274bd5798e1aa7ec945f039518c55794e81aaca69ae4a916c91f65ddae57ad43a9229088b31cb1becab3589122caf4aa854a14d538812953e,
  0xe63b546d3341550b578af31cce3f636a57d88ec54a52828d9f6af27a9f5a8f90576abed3a0d6a518aac94af92128114a0c8c28b14a248da45a54398ea9d0af1c,
  0x452ac75987f3f4c521c1b5668aa429908ea58f93986b484fea518a811271cd156aa244ccc749e568d9f61b62a951128daad4ec923a66a9a455fa3f6162645193,
  0xf62f4fad4368ab2256a7e93a22a455f34b3ec8aa554a1c4afa973349c368ee3f47d45902c55786149d156383fbec319fa389129911252c7da97911f68952885e,
  0x2a17afb5294b5048b454f913a335157d84e87f7dd2d1b9e81f95acc2051d5594f4ae96c51f68da564392b5758a95578fb45541314f92cc8a9663994f49d2ba59,
  0xb1d1b5383d922c71aa4eae44aa9cf25582754e68a94539e48daacfe35c295aeab1e43cae43c8bdbaa92a75189aa7498a2a6599a652ad5efb132519567d8fb2ae,
  0x32cb33450b03ca555e4f946c5132448912048b2891ca70565029a8d689af4d5539fc12a1fb1dae12a89
      ]) (by decide +kernel))
     )
     (br 87
      (chk 9 4 3 2 5 21 (p512 [
  0x1ad4fb32421a97774c45998a98af4aaadf359392b52c33044d2d92b36381e4973b96a50e4e49df649d1f8cacc2960a31d9212e9d454bd8ca9c8c91663a86432f,
  0xa5216978c8ee1b14e598ee4b2628a8715e9f243aac6a93a34e36275f229d1990a852a2f4b30b38d9574720c464fd65a5d171f1f6558fb2ae563f6c629e6623aa,
  0x7da571b256835985864e4392eb30a52f512544b32f656a72aa14a4ed8d1b59c644ba72770daa190814d4e17cacb30b55994b191a67704725e56a78fb5385aacc,
  0x29d052df154c66acb0ee46c8da724ee4f6724ea38e72b628c565853224c2a3a51cad4e454ab24f0544c3894689a9ccd5e8fb226971278a90e21d05a4d8c20b27,
  0xc85a0a34e6afb63853cf4c521689a7453a964cc75f25bd0b1b49d0daa790a84b09128c8c919a528fa811b67a274a5277615156f9586aa0ab1d7d1d4c515908b5,
  0x51f6a54a8258f72b628514ecfb28f4931d5d47444d4ea3947474c75c4d595abb5f598fb17a4ac548a93ac2ace43190c942e5659e263e4bd29502ab14a98a2a4a,
  0xfc2599d6aa513a2cc994560a0a795a863b3eda60bc95b150612cca11b2b8fe1791b958a6b35aa542597a4a89d5edf63f47ebec7da9689c2d669714a28d135e91,
  0x673117a07142c1918532b5325669899a890bd16a44acd32628c5518c52f4fb48c54415133e43f9f6859fab3296c5648a5acc66becc50c5454d23e523054190b1,
  0x29a74324998298a5ea9c3247da8653b080f9934b13a5e99a9dbee563ed2b297094747dc6c25a6b059e87dc6c208ff3d41acc7d9fa698bd628c94f5
      ]) (by decide +kernel))
      (br 143
       (chk 8 4 2 2 4 15 (p512 [
  0xf513528b33453a2ad7a416423ecd34ac6cfe13290b4c2f64319232699fc2563269a5e0633c5eb1efb344d30cf699f61962a4acd17ca54998f269a5c4bc0d46a7,
  0x2b90a26389fa9d1e465a564accb4e8f33334c398ab6998512cfb34d3a954b8fb2747917b931cc528aa3c9313253b211f61e60a1e6429544c959a255b4c489053,
  0x558cfb5293225493a94cd5088b5aa5c1e52ea31f27ea62464939fafb20e36327054647c9a31b48898a74c507d244fd95a4205f6acad3a95345a617b05475131,
  0x1270374fae44fb44254fb50b4c34cee8b1a622d
       ]) (by decide +kernel))
       (br 151
        (chk 9 4 2 2 5 16 (p512 [
  0x25218aa7c454975ea42956bad41c91b1328c92a85acc3346b52d197e8fd8590b4a8fd254a74c8a7508e426489285aa669c42949d3d8663583dd2c97599fd8ec9,
  0x8a7eb452151838a5c3b44d16ab081b2cb9a58ce2cc466424bd0c65d3c5ec4e4e28cfb438cf10b26c739384da5c8945666415158d8cf22ce2bd232af9f622d4a4,
  0xa53549d6387314a9114a8b4f89d9088a8dac712742d8e4ed1d336420434d4aa94b893349e7a628c74ecd60a33c8da7df6a1040936bd254711fa29536389dd2e1,
  0xa2a2972722d1546d4ad7378671e56328c2758e51a8b214cc8aa7a4ec9e6b050a7336123c8733347f8d8bd2163896993a5c5e93a90c6c52882a36bbec26a2063a,
  0x1ae5388b424a71ed8e68845c54d590a9495a269388b67a544d8a50f6631c58e9d19626cce42c9b4cd1635d3a296a713a4aacc4ea3a89a4e44e16a50a74b8b9a6,
  0x26d465994ebd
        ]) (by decide +kernel))
        (br 83
         (chk 9 4 2 2 4 18 (p512 [
  0xf1562ae22284bd4ca54938d74a99ea57e893a3232626a510655af62a1a2d320cbd2ad8a314ab8e8c522ad31fc6894b115959675f53d8e2f4a5678d19dc9e0b1b,
  0x56295969718a49d4aa18c957032de52d6f638ce1ed6f57cfb08cab32d2e33c388bd678fe3ed8f4ba38231fe9e1acc535d4724efb51c4c1f9065591132489af4c,
  0x5198d5309ea54a37db1c69b3c9d996559a7219389528c7daf4a531e5747115222a0a2b1914a8ac146998f2b0c94152b638e67b12aab13ecb93d3c49e5624f2b2,
  0x194cf4acc78a8558894957c69b3cbd8c8d7554b3324509af414ee129512e0f67dc15f2988699aa1acfb3f9fa47509bd9743c946892bf3914a7ca7d8e9d115464,
  0x5a8e86b329224c8dac71098aa0a4163a7ea9412efb1fe42558992260a3ed46bd17225c7f28d7a648631fd4a1471932487b18c933da63c9f42951582946c51a6,
  0xf925ca3
         ]) (by decide +kernel))
         (br 79
          (chk 7 2 1 1 4 15 (p512 [
  0xaa1c3eda7218a8326fb6b99ebd988792d4a322515558b55985198f05146909671929659c6cfb2322858e41c254a262b91fa1ce0a3c9351bda68cb5cb52cd3b27,
  0xd9035289e638ab3ee6231d131b2668591b6791319099ad48dc66067dc544d89a974662d50b32ca1a585a9cd066996b20c639bd112d5f21f6359cccd1f6a318e5,
  0x398d31e49f0b29634e6682a867ec747
          ]) (by decide +kernel))
          (chk 9 3 2 1 5 18 (p512 [
  0x78659ae7d99cc714709529fad11723eca12ada61f63dae4d10b55e992d784a546899ecd05d82a62319362e450cfe7ea26d7529425aa742396f7d96f85ace4e97,
  0x4d9e294ab34c7d93c2acb55e98f0521233957131e43396aa31f63ec90aaca333c9b5e8b52ac9b818bd2ac9b3ed1385ae46b8665c96a2d4a581a8490b2c9089b6,
  0xf3054e89d46c7f41895256b3d7e32c793accbf89b2d48b9d89096a4dc95191e6167d8858c73f8e34b8991905cb4c9b178d326ccb3464232ce32b1091e471a5c,
  0xb14fe244c735c42c908fe27947196bad4ab81a94133097d84aa4b1926e368182d52a529fc6f20d030d5334f21b48da12a52128da55921b47f2448da560a1bc07,
  0x462831b1c8b06f639a23190e8e90b5c458a3d36327ea4ecf29e9cadf330a4c15216bc2e360fc51e3650e4ec929645ad40fe368319a35d1b41956d10c98294689,
  0x493b27037c9e0ad10da49e0ab91211ae953368e42c2aa126d93a858e20a2a25513d485f664c258e5a93b273986bc9ccf068b1e4e6f0d793bec8e9faab5196332,
  0x7a52c41a83253ed7a29ed78ea6445a8d9eb512245423af962a2aa39fa5aa4279082c9c7691698d13e54f5185ecc48dc548dd3d16ab12a263134853353c82aa26,
  0x5ea0a242d34668e2264ed74e99e4148b4d89d0794aa04d505d475a645b3c4564f0550ae48ea8e1468147493a072120abd8a86a9f28eb4c19e8e8b0cb49c81b5e,
  0x33c8e8c56b8be448d3095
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
private theorem m1_sub_8 : ClosedState 218 (0x102001002000000000000000000000000, 0x2000000000000000840000005ffe000280000c00000000000000000) :=
  (br 154
   (br 90
    (br 158
     (chk 8 3 2 2 4 19 (p512 [
  0xf22f1564e5e27c8ba2a52b5d2b7fccc1c4d52bd6f2c882accb91aa82905b7e158235c6aa842ad5e5c87dd3d5f4fdf4a0d862a296b3103319a6b9678fb32dff27,
  0x985cac2d78b997031fe3fcd355eb615f178aa072b16355c899f793326b19ce121466babf578a91581cbc296bfd6daea195e182adb5caf8b88cc0d152be9e5856,
  0x8f4b0d74269632d5d0af355667f9f66b9095cd2c599f757ad8a5172d51aebd608fb1ae7f92a659734b17265d5c1aa63b6a862b170d73de973b14b46481455ae5,
  0x3255d544a0a327fade90a9e1eeb3486
     ]) (by decide +kernel))
     (chk 9 5 3 2 4 19 (p512 [
  0xf0968888f9fc9f0c260cbd56f722247d566a99f0307f1d70a8a9aa14b852acd544917354ab95c9c2555e678fb12a595764e33e0658519121aa92b537ba0566bd,
  0x3a42ad9a6998f71a64e9563dd6d3622d5b09bad94a9d09b22dee82bfc8baad1226c40b1aaed643fd53adc252a2253334c4449ac2aae2a5bd533544e89d84a2aa,
  0xb90e24c844a9475196993298b1d548a9264575ee1fcd725e2e908d744d9753e2b1d18a9d2550235cfb1856bb04b0a424d89b8ec543ecd7ada2a4da953eff0cf9,
  0x2e5450f754d66a2d6c54cc52e6b660a75158c852d67272852f0b98e902cf21259b0a8ac5e5623e6b9aaf74da7c328a38a99323b159099e95895a74c5454994a8,
  0x43f24a24af748566628a34ad6d5e26c82a96870533facc14d2b5992a494d550abdf29d172102b32e4d74ea5e45cc50a5ada2a67b5c8abec615ae7d91d8a94e9e,
  0x3c85091472f0a581a43172068b94b33ad8b32062f96633a975b0b352d43576b6608b3939fca58d72558262a1c47d4b51d3b81a2e6092547566977b84094a5963,
  0xbb194b87ca2ecb2cc4ba4f2b10216c64d3578a2c654f22e8fa9ed70f74cd02af11f4ad1322daaa2b3c629ae3126a994b3aca2715a0c7447ca5c956628d474eca,
  0x52ae48a8a340d9f734487f5ad550d5aa94a55b2d4319f13a7a5615f8ab5c45b3da6424a298267bdd17172d78c86bdccb34ac84c9d171566abdca29aa206cf3dc,
  0x7b8af256b26b9044550224a813559eb924e455ae35c43aacd533c
     ]) (by decide +kernel))
    )
    (br 100
     (chk 9 6 3 3 5 16 (p512 [
  0xf8b91322ad53f4639ee31cfd2ad5e454d53f4fea50fb415f29d0b5a75ab31938b344cfb24e8ca26d5227054c44a94a8c85f2ccd7afc54285fa8ca0a4da765f3d,
  0x8a4c8a7a56a732c9b6acc495a268f9f25760a6b996c118efd93a7452cfd7b92199a5618ea59567da32a51fa9d1fa4ea4a4a9aa7f16d455316a9154a87f4654b4,
  0x90becfd1fb2b12a2955263d6c7e8b692b4d53996c11032bcf762cc425dae819469b9788992b14daa82a9c4971a95111528aa8314a6baf69b2b2a10f7a989592a,
  0xde25c5492ea72be3e63ccd2b8283cd3d1f3546aa2f2119735e3f334264a30481994548ab1eea56b8c153a0c8f9529b2124ba85fa0c7539fca7a8b0522e8cb14,
  0x329daa8a8379a60b5d4a9b43dd218fa262132b2ae2e0ff0322d967d87bc0c329373306952c6465cac6b95e53c5c40e2e8f90352def3162812e54bdcaf28e3f21,
  0x5a2c9b328f71ec9720d4225e51d6e4aa5204388ca29c989c6ba448a1196538fe41994658b2458fd50d354a1cc7b8d6a121d8a0cb09142c5408d531d15424388b,
  0x4243546a20c6
     ]) (by decide +kernel))
     (br 130
      (chk 9 5 3 3 6 18 (p512 [
  0x92cc5e982ab3fd3b09563956a1199a5a56294cb2555713938ab3fca1936a52f497a227fb44cb998a52f4445ff33227275c88c996979ff332de6ba5e57c9d3b3d,
  0x217f860a0d8eb9090a32a723244a0c972e8eaa115229d2b56c9f22e3e93b2c7f9420f73fca9a698269294bd538f743a6e669d14f182518ab57cbd3b4ae2aa88f,
  0x514af28c4653e59bed25a68d7adcbc7d865b5cab8c6a78f8a349e5e34cf749dfe9b909192763c9f28894a8cd3c3e63e7fcacbf9f34315b8f9273fe568cb1447d,
  0x11f52d4e2c8c75149caf24ca3e92df5f22277d60a964e16ba98c0b5ca7305a6225462af4512ca357c7c294d23eca944bfc4ab0a29cbea4ab0be4c12f513270cb,
  0xe2828926dee42d8e14e5991295c7cb7c4d5e4ac8917d44a571f4fbe425f132ab11be8a7aeb04348b235c598d72cf1a695f5f22bb1f44463a5f1360889e157297,
  0x3cf6418a345a544d8cf1ec5325cb625e16910a52562a67a257223ef70dac6b268ac9c93ae4af59af428e72b8a822ce3e9d85cdf48fa4b8d29e399460fe6d2cda,
  0xe2a731cc5998ab1ccc733c2675b33dfed10c767a9e4213e459dcab14a55a0c5594a890ff93aaec50be15e9590a76a72ae939a645867305569b8a883454698c73,
  0x95a66a56399322a9ca66912647f9a44d82e9a52a3dc34c55fe50b16ba6d2b60c555d8c712bac18fa76154b6e046d1253b54489a3f931067fa3e6bb3e4e13eff0,
  0x3928a25d2b7f98e294a931cb5982699569512b2f53ccc29ca14aa664cca71f699abd3e26c891ef4f54a563dca11523a8ba9512b42d2a5991154a95564ad331a4,
  0x6942d2b2575f1572a4977ba2a4118f491ee83034df645bfc8aaacb98fa1695963054415c65e9511f8aaa220d2b7f972c518197a57
      ]) (by decide +kernel))
      (br 160
       (chk 9 4 2 2 4 20 (p512 [
  0x9e265d0cf8c898a9cb92ccbb1d09f31caf8a96631cf747662fd6a889be4972cc559a64bc9c7baeb311f6698aa488d598bf53a0d54ea3a84cc4265138ec558aa1,
  0xa64fa2c8fc662a0f9494d54e97b270da5ec248e97a4ea12af5148e97b1514e8f927474bd5569e49d363e656d398b142a6c7988aa408b92bcb322a20d53439664,
  0xab7b840aac7904f8fef755c9c4cc270a23e1a4d52064e5f66649d2b69834d15f69d7c87f28d1d34ca594610cb35586d698af0fe51932ab102d32fdf4f90af329,
  0x92ea37d8fd2248f9f29d69963112b325440d6699a76321194aa26cf2271711747d0e56d3151a271d12a55869b3cff3cd748ca3a544d38b9ff3d5cb5409f8c936,
  0xe9991397a3f195ec54134654c9224e9962449913279194fe1f2adbdd3649c59bf4254c753af48b8092abbea4b3116c7923ef9938989f3274951f4ba745e93a7c,
  0x7a3255a0d661494b9a6d729c5593e494952ad4ec724e69a4a84ae453e4e67a3e47e075398af45584ab1c8495e25cc729c52ab12ad314e44df6698a334c2ab91a,
  0x25135c9333dd176883db5d361ecd12e485a22d331b19424fb448f7424831094b95efb12ad36784a8ea52e32ab212fb08ba3289a3ef7558de7d8fb57a075b33c5,
  0x59aac55b44d309b5595e3ed660bb27264754746bb4e629d09f4a9034
       ]) (by decide +kernel))
       (br 80
        (chk 8 5 3 3 4 16 (p512 [
  0xb191f28ca2a54c21d63a5c547b9f2818f792cc5198e9f64c48a85a81294dac523e9598e45887025f640e324750334cfb1a6fd31502474ea23efb15e7db15f29d,
  0x4e6b9ff150c749cfd529ab130d3544fd245aa1faaf52c5e7afb29630666154b9185252068b9967a4aa9a0616a9ee1aa4a454bb3d1aa1345d11621424812ac754,
  0xe45ca6a96fd5544f881afaab1d53b5429cc7204639944f98e1275594e31cd5b8cc4b34c89f42502957e8639744aa9e898674252e4887957bf54a49d530ccb1e,
  0x27caf2128123e4d9fe8b9
        ]) (by decide +kernel))
        (br 140
         (chk 9 5 2 2 5 20 (p512 [
  0xaa5c12f0318c877ba6c2bd4a8911d3162e425feb9ad889d4d3d18a89a0c909eec72122048ec4506af27b030fe4d92127caf47d036aa5d6612a20d4e59af5829d,
  0x88a5255035387fa76695c8f75e48914e690ff40dc61229453c25036a854d06a5053a8aa555c0d8a18aaf21cc713e4845493ef73444f55f334198ea51966a8e24,
  0x7a1fea72cd2a56eba3dc639ee2cd21529aa5f0d73fe967ba2e260d581d1e760bd84a5cb8d8cd59797130455183154948bb5435d1560a86adaf6673d112419216,
  0xc7c2e9464aa2652d332bd572f5ec548e8915144f97aa514555c0e9a05e9fca953556f71ef035987fd2d2f1fe8995e4ce3ebd8ab145c4b93063a9082469681955,
  0x9092cca7212d15ac6b9665c9d69b5d0b31aec75e88eb54aac6989156ea1ee8bd6ca7a134d1ee4aacebb252f2b094920ee2256899136bd1c2e696ff1722554ab5,
  0x7b8d8991f9dc844b87f95440a5e9b0921269957035ea540f54a3557a2e4659365ca8aa52a65caf6b7332128fa0685863a55823fcab0954ba12b919e8f95eb3ad,
  0xaa44d2d8d1aad2a5e1207a970b99c94e9b045b3caaa922420caaa590af48f9ee6a8518f745d4b1d0a72cc7abd4b860c74bd55c0c27ca754cc72ccab1a2538550,
  0x171304ba5c4a2c44c17b89f2bcff16655cbc53a8dab1d2b644e9653aa66395658c13ed320c
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 16 (p512 [
  0x839c7d3307b8e657af4d58fa234d1565cb04f6194d12e4d54484493e7b903a7c7c6bc2c609726a98a88c9e63551315395e6387b8b94b29b55628af6a9e53ad3,
  0x595c8f72a63b1faa8f728c57e3b6b2f4d114e57a967907a3dcaea548149cda264d58ed558a5ac9b3ec8f9ee40e6260bf4c524ef91aa26cd723a88bf52712ad56,
  0x1514e991fe5195643b54f21475c8d78ecec928c13e63a2f617331ae51e62678a733cc16ac9c4084baaca915651b44fb5e94e27daa2f46794f671ae49d3653947,
  0xbf4f22ac2ce4e97a74639fe88a4259af6aa2ab274558aaf081224a95e86b9564dbf4254a35e9ab6b5c87d9561acfb639f2d55391f2245eb051d3e5a21ecb933d,
  0xe56ea35527d7a0ce52bf4f9455093fcba344d52f45e9ab559e88735cc71724da94891fa254c72254e6bcc43cbe53aa31523fca92949d538938e65598e49c734e,
  0xa9092142d8e2f4c7084b54bd6391f68452dc6fa47dff319392727a92a2649dff31226a5cbc89c847fc7d3b5518e528ea4a847d731729cf20aa84a56aa56c8f9f,
  0x48675464ebd084ac715529275ecf44958e62899446627ca74a78e24c8368e6b931daa22e97132c727c599fc2e52e639b54a24e4bc5d2f47c7f98ed54e9e44bdf,
  0xc518e4bd09529274abf56d14e45d8e3992a5
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 63
    (br 64
     (chk 9 5 2 2 5 19 (p512 [
  0x391c5914efb14ed32bcca041085131567a5d2742e8e285a32514cd1ee22b322ac518a1753af95a82384b9f2d51e53aa72d45154e5aa128acf4449ee8fb359295,
  0xae6b0a6715ab142cc9f3fe1268922888d152884a5c9f22209f3c913171bccf2cacc3889d4b8f24c8baa709d53a8c51932af7d84e98a7ea2aa71fa1c58aaf6985,
  0x2bdf6ab23e43b4c2750e7bb24de1ac548fb2a4f69b2f4669a69121cca2bc8c9f6b31b48e9f666be459a45150f92754e990a7184cd7da94f22748b17c4e9324f9,
  0x649190af0f8db25127be9ff1d22e7f95f150d67bb265e26c9d2648bb4c338e24eaad0e272a70fd8ca94f915f158987d94a51668a735c20abc2748b32c6721e32,
  0xe5992e7f9aefb4486ba2465a328e952b31193ed663710333d967d97a2da8cc0c7b2f56613e4bacc6f5524227497599af1338ad453832e4e7c8db4129aa0ce556,
  0xba24af14efd4ea2a1c59ac90af929aa174674f95518d2e4589d2cc4be967c8a31acf9398b31d0a51eca36bc5411d1f7b90e166871ad972514a4b89765992cd15,
  0x3a4d95ecd264d529df625d11136d58c94a790fd539a20cea7345f629c4654eab35d7a23229a95223ec7db34bd29d526512e3dcd75ea2a2368fa75aad308b98e7,
  0x3994ea57daac354874ea2a2f4d53a8a7528274e24d912cd354a51aa52a9c53a45f61a259af45e873528cb2ccea29e2b193348aa2229d4afb559bc24afd4e8559,
  0xa516652c54444f94ea128a9aa5186aa754e3454afb0b31a2344a251c957a3449d0bd59936513a859af429e3a7e946a514a27d66659d42954f158c87508acd454,
  0xbd444638bd53996d51466a89f2a53a7504d4d94e
     ]) (by decide +kernel))
     (br 74
      (br 90
       (chk 6 3 2 2 3 10 (p512 [
  0x1190fa849aebd314484a28faf71f2af82909174c992a7420b3d2748919e4bc944b97dae731256497a6515345e728f98aff
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 20 (p512 [
  0x333d46454fd20a7ea947eaa4bd6b95e17422e6395efb889a6fd09d9da4a1ed252958e68c141bcd68d8f629492e14338bb54528a582a62bd27a8a9aa5ebe54e65,
  0x9c63a37154ad05236638d559cbc6aa0a3567645d157cc9c2c842828f29d24e2654e46e0a8ac9445df695a4a8a9056ba8c939066ab367ac90615e99a7e90e4e91,
  0xba98a631e4414baa90791bd4ea34e882b1cc528295a5f1b3fe2a0ff90c14378f23d91b31d663154a455534d0de3c9529d36849d17239ee3ed2744b1d9a23690a,
  0x984892bc1746f31e4e7bacc1bd66752a42ea960a2a43e94a54c147fb4d32830e646cf709b2f828a904d63acc53b04398a52cdaa1e4a91c60b4d3e85921c7b2be,
  0xc4be425f0a52a517444bdbe8eb1520aa08a58cb5452b352eff1aa13f1733d665495e294d5608af6988fa2e224915eaccd118a6a966a50bd26dfa6294b118c83e,
  0x71aa5393a276b317518751bc4c836a757b4c6299a6a8af29ca6a9444a760a13651af4af6984fb5c93b14369a26b9d46b9a68b146cd0964da9cde1d4bd23ed729,
  0x760a304f70a76ad1c68a8a6aa942b97b1128e8897a9d8ca5c82a164d87c9ee6f1ee35a1c828f945c894547a3ca64174de3f5331f5389d0492754f1f25c9f33cf,
  0xc9d1f2c8d135dee5718a0a62b18e7b3dd4e27aa76b9ce0a6f14a6a8a5848d56081e8f2d54453a25ec13dc27b2760d64a2c444ad8ea48daa50fa17b27ac86d88a,
  0xda5d2f42e97a57c94599d459a168b17a2f54e20a92368f762b541ed4e23ef94acc70a94d2cd8a2cd5e35ca7156421f4da9d0cf93a2a0828cc9d0b26d820a93e,
  0x315aaa50d5528967b096529d4505fa6aa645299a8ac4488a7457a221f54a6ac147ca3663d46236f913e59c7d5e282a73458e31d9e22a6297475295ae
       ]) (by decide +kernel))
      )
      (br 90
       (chk 9 4 2 2 5 16 (p512 [
  0xe6787c93aaf25d964dcac8ea22a291d5164e274a2aae4a27481c649b5982cc9f29be41664fa764e45a5f2b578654ac57acd150b3456568ca7e2e5b4736b9fec5,
  0x9e1f22fb2cd718dee51a5d1303139459525e88aa2c4ea1c17a3238a7cfa4648da2d0612e52aacd511b8894a9f2b20ce6ba254a49e229d59c5c46eb20363da755,
  0x8c9922ad52b31524ea5ce2166d50e29d12e731166593a631ae35536518f94e9e4275aea53e8a322c4593a67b2cab0a535d3a679aa55acc32cab26cda54966871,
  0x93f27242659218fcbd2555acc0fa794e92e0ce9d2acd521c9733d124153624292bdcaf65be47c87946dae4f8611ae4f9e49d2a44e8c951c9d7b99e59598a909d,
  0x12e44c69a74cf46d1652cff0cf2b93b1b4f8ff5489f1f463224e7211ee1eeff1cd52cb1061f5364755210e9f22c9b25daa4146b3dc49e0a8e9997b95f214e88f,
  0x1053dc27c8b8297493a266b116318e749
       ]) (by decide +kernel))
       (br 82
        (br 65
         (chk 8 3 2 2 4 15 (p512 [
  0x88ee4fa32a7398a744c9b2cc59c8556f7256a8a3a49d150f933bed199e88cc9d1b3ee42464d61e47ec9e2649d4b27a54a4260c64d17b8a71fb131e4f73252f17,
  0x9c144498229ce62bdaa9f1aacf09f93a6227da22bca5b268d95f515388b195aeff19e16dfe3e4d133c9b0b6d7939aa971124d91d909a2192f9464a9328c56a86,
  0x4851f2bc5398a59c9c859212be3e6b8d7549a2fb0650f2af938d58fc64539ae296d7242378c6af4e8af558af3
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0xda16539a313034af64e549ee81a6c7f93b539a31f8c8fd26c1f58ea7136d17d890b04f70d23687d9ee9d32a9c29cfb3998e194f24e9f43c93a1edee51a6e0a97,
  0x55c9d672b25e6bd267a31ca91661ac7d08e672cc7b538a76087d39848c9d8a6f0f92bd8a59912ab9cc1453936aa89a156651f416c7b93a16d756c3ea4268cac9,
  0x4323f3b24e639275993b3e54e3453345958bd5342ec74539ae7fc545398e29cc795a77210f255a669216668cbd2507350cb344c15f5f89a74ab93be4639fe688,
  0xd3cb334449cf7565454ea2a5ec9f39cec6b9ef437c93b50c3ea7468a6435cfb4e8e655a2435d3a55a6c0fb2713d3a112fb50ce650d56a7908c52cca7494b0a9b,
  0xb7ca9cca27ccf27b152931d1f6cd44911354c527a90c944f8fd5398a598b33e536354fd4ebecfa791a229cad9568cb465e5ea4a1cc538e6bd9d8f72f6861ae7d,
  0xf58e7c8f744936c90ca3e85d44936fb0d69f0fb3448691538c50912e9eea7399bc465567d8af356923eccd475f24c44ebecda40c7b9167c9f6c50da4d9f6488f,
  0xa292cbc6b2967bc0c8aacc4f5eef96491b089319362365f3e5571309d63a5e4f9adf62f51d1f4d190a9c5fc67599a21a2897d9362ccfb6b8fb1f4d1608c11841,
  0xec23ef735c7ba647ba758a19a4f6fe4965e50e4ec73dc1767ad727512152338c53547e60a2c99224fac907da8d216499e7b92155a6c34971224d14e982345222,
  0x28a5d27512b324a22d8a90bdcaf13a578c5559662db
         ]) (by decide +kernel))
        )
        (br 84
         (chk 9 3 2 1 4 16 (p512 [
  0x9418f714f193ecfd4b8cb1a28b28c912249b1f2c52f47c8ff46d7aa78287d3f4cd648ab136222fd8ca5d31236fb32432d2f0520a649b428b05539ae8ebe53a65,
  0x4eaf1ae8b8a9053141c60abd18aa0a663a32c5d0f6c5a29310f662996cd454bd3a83520a974c43ea253aff13648a32449a23148da6ca3225f619aa0be4752f51,
  0x19e827d9bcc93a8f723e7b912711397cdf42c8ea368fac91ee5599231c62a9e4a449743897a2cd1b95c460a9d256938896597a628a3334b5d8c156495ec6c669,
  0x18e9717aa717a89378fb4643919a1f60b111bd061ec8733592731f2232f72bd562f499419923dcaf13235112598bd4b907191f288bec3da9a7cb264a1f25ed1c,
  0xcaf27c3dd164f9c43e5ee9910e5f5368b9b58a23af72bd7aab20a6b9110e2871366d166348fa28cab4969ac91ee1c46d27a0d8b1b19aa28770d64cb14752f556,
  0x831f69727c8912e20c9782af4c90ce7b8f71a2751b4e218eb332cee21cd61b506415362cc831d
         ]) (by decide +kernel))
         (br 76
          (chk 7 5 2 2 3 12 (p512 [
  0x91fe224976b9475b12f155e8d7095a7c8b44b053a28c797cc145191728d4e44df64755629e0a3243e4ee4faacbd9888bbe4bd3fc8b8ff4bc8a2da7c4fa1e2ac5,
  0xd720ca7146550f927d561f444c4d211f6649c47dbe49f53b549095e519366aa2abd0fa4f99645825dfe41b448
          ]) (by decide +kernel))
          (br 72
           (chk 7 3 2 2 4 17 (p512 [
  0x591f88906b34ec148297aaf156d508eb1cf92e8fa5747d9a6f91ff17035caf0f5124d8cb271cdf23e5774ac29acebb053f53a68a9c4f9067d8f69889d599a6c5,
  0x35c92b4c889064bacc418639ef7f47c7d915664d99617b191fe9b3a8cb3f4caab09b32d562ccab5ec5412e88b1d664d8ff23663b5cb3166ab5e85
           ]) (by decide +kernel))
           (br 68
            (chk 8 4 3 2 5 17 (p512 [
  0xd51994379fe8889d0c17d89627626a732ca36a9a2344358d325e2b0512e69c657a7d0ba929ae4583e8da3dc8fbe53aa740ca332daac91660deb34e8b37d992cd,
  0x92c753af9538354ab445660b54ebd0d71af7f2bcd22a8bd2cc90a5c733e63a9d3683d1ac369a5a30513a5e90526cfb2326aa2a3460a8e9747913a87538bd5789,
  0x20cbabd3054e65b543c8a70692ec64d35ec5415e1e95688acd7a35c579ae598b35ec847fcac6aa2c3dcaf59be53a485110329f35427656a49592eaf42e86924e,
  0x1751934c3d8ba3dda64500bcba9d6399e174899671703994682f90ab
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0xa9a67d9fe7c9c47d3a89b0ba49492c5cd140dfa7ca9cca0de88accab2b264a3e88a9cff11f7cbdc5997a165454747d53c8417a7cc7d4e7f83ea9ccb90cae0a97,
  0xa2570c5889fe6aa7cac9fe6317a6a9d62e830de6594e1b5591bcff388a3a9c698d52f68e5d0f61a9aa174793f54e6f1565ec446a956c9928832cc1bd664d9646,
  0x989f664c9c53996689214ae627336859c9cf724eab0b37d9a7313245587d3ee628ea9c388f21c5661bd4eaf7c839a36a72bcf72cc609662ccbe1071e8f974639,
  0x2acbd7e87d6a86bc9cf732475828d11d5311e4459567da0a6f0af5392b8fc456631cbd15e599d4be3053109f2cdae2f5fe484d17b93c24263b04f73fe0a7e95e,
  0x85396665abc88982c73fc939fe62837957273fd5e49e3e4dc6e562ccbd181388fb190af599ff2b0da3c945306323e83ec7cc931d2f3fe56a714e599969b90c14,
  0x58ebe41751193a5e49d2f4942ce4f5d538fa3dc4f566a794e5311b47d1d538673e99453916116f7379929b7c8638dea723e579ae1bd4ef923e24ed72bcdeb35e,
  0x5e90c7e3224ec7237117daccb08f74d89b0d64d94f485f664b368a1ec7928cd50d5538d74db4c31d4e6bb24a59aafb928d534cbd0b38ba4eab1aac99e87ba36c,
  0xe228269af45e9aac735829d56bd4d9ec26c651ae62194d50d25e9aa4dcc48f95e7b69863b54c52bdf610329a574d4f5926d0f2348791a62229cde5ad1d1bd112,
  0x3f4d722c4da82bd1aefb0691162aa3b713446897b557e8331bd274e49f2f5aac11821e4be649f62987db44bd22c5eb4c
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 67
     (br 78
      (chk 9 3 2 2 4 17 (p512 [
  0x2a3b211af03539bc6288391231b2c83a9cc54083db147ea9d524a905041cc67d1e4a6c5236379a6225f6a7102957c88113ecb51c6f1f259e0aa7256423e58eaf,
  0xe52f0c663a24978ce978983e63689b1cd14bc9747df6484d1153345f34f2432f40c3e516699a281b5c8f9f2819a297839130e67d9471f20e7eb452f1f228d2f8,
  0x5520c9718aa929cd3838629a70713ef925c629962e912ab04f69a06a72fa04819212a5033463e3f44096a90c74c50cef91727cc15ae2631b42c97c158e1a26bb,
  0x9a28d946a7196689f2978f8ab34c991a65abe43163241d6a69c5c7ea3efb4f89b29c2ad9653a7e063f51363c445a99a157253ec268f29f7c84dbf4a9284b54b8,
  0x6a71272799a49e064ba54829fa6d2064b8b57ba2e3e638a726d031b4fd24265a2c2ab1c45b165e116c529cfb18a539f72f54b2416b17345ee3f5253e4d11f293,
  0x2a45aa0cb912a8b9f665916638b58190762b548d9465aa3e0befb34e8ef9141418c52d5f620c8969a642563e32c5395453b16b297c1453a4a10
      ]) (by decide +kernel))
      (br 90
       (chk 9 5 2 2 4 17 (p512 [
  0xabe9e5dd2730435492b263246df717978b3564a2a65052922e4f2aaa0469a33114f91147465ae65592b4f1ae83a7c88a0ed326c991aa699552cc9e9cc9e073d,
  0xe46ba8cb3444cb242679c42d8ce3ed4619ed732d161c52a631214be3a474d52be2b133ea0446516938a2a3652e2e90c9c254fb195995b7d91d46c45a3b216785,
  0x69c1c0c6f741e0689a2e971a635d078b96715484a79a6f91ee5788fc0d1744e8240c2d8c9192fa263a18a9f05f5c8d338c1c3e63a35d32891122e4d74b994da2,
  0x9519a3260a52d598e832cfa32ce655b3456e0b1d9091d19ac98b86d32464996cd2651d81cbc495ee5087da84c5329394951544a0e45d0322c81a2e2078f44632,
  0x5722bc25d5eb32a62e324f92cc9723a7c966cf53e0635497324b92a4da53c88ae4af0b3a59371b458f91aa8d9072e4f2223193e441319753e7d172494fa3259a,
  0xf2ac83a7cf21364bacca944b3441e2220af735d1d4d8673348899a974485d355321ae9b2242eae435d364cc6d526d1f6192af5989b14f50936f915e6ac863635,
  0x15114f8389bc81c45532714b9d8a09d4995493b50df253e2f25136658f708a9f3e6068b89b9087cbdd4f27d533309a3590633cab388e606f6a9c5422cc8da6ca,
  0x1748dbe5211115c967030c5554af19e579bd663
       ]) (by decide +kernel))
       (br 74
        (chk 8 3 2 2 5 16 (p512 [
  0x8ab2cc9a688f933cb34be7a5d08b15685d34ba9e8b3609b41c5522a8da31d2e7d3784d6046311631e5f3d29e4c9b44592e57552539f5920bab92ac93b1e2305,
  0xf6cd1b5153153d1368c952629351397b24548913687ba671f33d71a691b4cd4349e7a22c45556599b446d3e46d9f3d0e2ab9a68398b4dac8514639cc8b18ed6c,
  0xc545542334caf914b7e91923ea6a8257bf5566688b98e98c6c8babdf613e8fc64af334fb4bc44579aa62857952fd7da64538a7315153799a494d53346aa5e3e1,
  0x242a716bb8c6463966fb2ba3f5255098b411561a4d329ca19098e166c77d941819bc3155e3f4d33ed72538a7175228118a29ca92bdf61c55640881094
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 19 (p512 [
  0xa469a331d3f62e66a84166fb34e2e91345022ac8893ea31117dc6c4649f558f28b102d35c8a7a3f1726cd11a6329aa47d027d0a94153e8fc747ea0a7dcbd32c5,
  0x571f1bc2ccd7559a68b27ce2136c9464d33e8d31ae4fa2e57aac7336837c742e9153551d3e5560ba64d3e371750869c446f48859c64c913e35906671c449e3a2,
  0xa36af4bdf6c90cb1d11646c8a91f8dc84ab31d6615f1f49cc77dc15423446528433e8e97a3e8bbec2370b598c7346d6284a937a230548b3419c9b59a0e324f61,
  0xc0d176994b34c32a844da8cb95387ca9cb331df634c4fa06b948a043389b2bd0731d2e204ab458ab31cfb6885d19efb28caf08b2a8af41cf7978af3de3e49c92,
  0xd7251860cf517538a131d0337a4463a06576420ee7e912b329cda9920e7c85522c3691299599365181f479176828aacca3050a3e5d26cb34847d4b946b98c84d,
  0xd12f47c9b59bf431cf9309dc658f932a2c31d0759c0cdea103f33d666594e5c851c65058e8c129cb93e89729c2e8faa164841d2e67acccb29cb937a24658d345,
  0x663a22c9730469ae4a73e91f3dc8fd1dfa4c47e8cb22cb33eabc5395e5987d4bc7c2e8b331d03a4a432f648c70a6838b38ca165d18e650b331e4e31c5626d2e7,
  0xb31a70345c6f06334c655c8e2304a72a883c0d2131c63a06a4949a0d
        ]) (by decide +kernel))
       )
      )
     )
     (br 158
      (br 90
       (chk 9 4 2 2 4 17 (p512 [
  0x6d53b5a0b1922ea1c44e22850512a2994650c547d6988b1b460b5cb32366b9f5360e64ba0c7d1ff2122e93acc9392b485fe3fca58da842849d6a8b388a05f69f,
  0x8297c0d2e9b2568d837acd2ba5a0a1bcff1674b1670531826a0c9d1ae5992e4e9f43e85d1f4aa8105d59a5481a4212a458c703486d6485fea18c8f745ca1c144,
  0x3264ab328459c14b94a8cf5151b0a3678634bd04d381c9c1ad21a9a9223640d1ba98ceaeaf54924aab3fc7fc84de35c35567493fc4cdfe97cac355fe8e9f7212,
  0x34c34e8e8eb3cd790d0c7d9134b9ae112ab5e889102970c28308ebdd024194aa3a744c8b941b3c22483578574b9bcab1aa55a2f2f59867c85170f62be2a4c8bd,
  0x28acbd6645c9091b92a2e51cc997acca14a93b51ca395f51e764bb3c4ed9e55d3e07191ee2cca2cbd09454d74e4838d51c65e57cce2e3fd0734ccf958fb2e319,
  0xb8b845c5cbd33bfc45556a4a066f12b5cb3caf20e8991564925196972bc4e60e4b890b551152a062e27288a245288ed4d2e815e8456431308b67c6ca2c5c57a7,
  0x14
       ]) (by decide +kernel))
       (br 151
        (chk 8 4 2 2 4 17 (p512 [
  0xedc41967dc9ca0c6d33b8b54b88e266d15250716aa4a951aea0c562e22cb314e4595e6384bc9d66d5414a09f6cda49074d8c750445a36b33ec8da6ca0d0e56c9,
  0x98a735c93a2e4fa74cd1aa6692745d7a959ce3613282b5c93a7c8b9175e94d40a9d46334736785158f7ea9c28b597ea0b491fb2b57bec6b9663895f555faa187,
  0x5562a63cff1ccaabd34499a3668a6d43a98ff9591346cafc669305292a39254557a7f8d551c525aa3568efd17a6a9ae9b3fd563452b82d0445d4ea39fe32f173,
  0xee31550d4c2cd4db897a1faab19697c7849daa5ea5d391965591d2f8c72ad5f8f40c5c7e8a11fa8dacc99b2daa166d54ad242964e9991527444e9e7fa54529fe,
  0x474bd23a52aac1a29d3de3a6a97a50d558a8f7598b359c29cb34ba8f931ab39455566051d25c4c
        ]) (by decide +kernel))
        (br 130
         (chk 9 5 3 3 5 19 (p512 [
  0x3d3c8ed0c41d8e4dae4cb99869ce47f9f67baf4b38d869a26349830714332e3a7da262acc950abc494a58ea7cff143839fe4754226cd35c9973315e7fc6e569d,
  0xc9273fc7fd0ca5172475277fa6c7fcada241c83be4d165ccc44d594964e4744eeb24963a898ab26e9e14ab33ed5e27655c753f277caa61ec9b18e7ca3a7f94b9,
  0x6793f273fc93c6d372b1fe8e8554649b5e919508c7224993e4306567ca545593244af4e253c36abcff20e7fcad922bea1a54a5a68a711653a9ac726c7fa4f2b5,
  0x4644c8da4dbfccf2ccf78d8b3ade59d4e933911d46c68bec57a8423767539967d9c44f84b57a3646ed6b3236a50a5579fec99385799e2f4a58ea4b27a18a30d3,
  0xb8abe53b09f25ccfb39f2d14a8c7304ab232970551ed4b63956f926d4b2715d18e8c90736af47c9a2952325a5f2a5938a52f636a9c9431c2bccf50df3134664e,
  0x609bc8da32a522a53caf15f13265f23444f8c133cf928da23557212d66911151b5f27fa242e9fe995e860c656334c578a
         ]) (by decide +kernel))
         (br 100
          (chk 8 3 2 2 4 14 (p512 [
  0xa4db348c8b5c9d152ce0e7b9ae4541dce626cf74ba2aa735ccd7fa5414ed326daa1fed53e6667e99a1fa4560e8da9c8db5e4a236a732c7caba136f9a09be4f4f,
  0xbdfa08ac85fe7e95ec72663e9fa92a2e3249cff4da9449d4e25c83132d332d5e4d8224f931936a73789595ec722dfa9d1120e21f5aa20e36af057c9d06fb5093,
  0xa111632cff4c8a73fd126512e1273f56640a655e448a1379f4578de4b87b224833fe2a2cc598c7538b37da
          ]) (by decide +kernel))
          (br 160
           (chk 8 3 2 2 4 13 (p512 [
  0x327c818ee2553ef717cff4daac41ca122f51455aa5adfa58d475ac59206bd1516aa74d13f42e5aa88a564a2f46aa4b072be68a93279d8d28c757a237f57e6719,
  0x8e2a1aaa712a5eb3c6789d35567379334f12a2754e51a7c2554eaf12afd92b4c2547ba2ed512b114f86ab2d5e0bd4ac544a93b2513a6a89da7a9ca6cada649d3,
  0xac5195e7e87fa9caf46ec612a7eb54bd2bc554e82aabc9dabe53a7d672709f8d99e7fa6c4c47fc752b1ff1b1174754e9d14f636a85caf48e9fe9dd3454d7a81d,
  0x1252ccaf4
           ]) (by decide +kernel))
           (br 140
            (chk 9 4 2 2 4 16 (p512 [
  0x61425ec0caf166524d15297b271a74f9d8a7d7d5350c65d5b81cecaf9074f94327cff8b8c168c9d3a2b61aa5eda55b819bc638832854a6155b5ea7c65abe671d,
  0x9268bfd2a7ba4217ad73de4a53c52e42d54e4fd8b8d54968658d4f51cd1207219dd3463d4a5ea8620c813fd6b12ecb09f81a6c52b1aab07a3fc9b6954aa193a2,
  0x131501e4a350d2452973171665fd1ba4cec45dfa952069d12744e8e52c5994eaf27e2e24e1965534d5f47b59435aca3b3e77211079da9f336a89788dc4a79ae2,
  0xe8a4e95e0aa38a7cadabcfb15f4754e2f7d40893c851b2cd0353c4b907070a732e4e32c93ace92af9db541f6425e890aa74749d020af22e2651d1ca9a0690cef,
  0x8513122c92a4ea8452a9229451a29554ec844b98e49e9e49ebe46d272cd9e2cccb57ce44864e2ce8b25a39170e65793a952eb21242a30a157947132d29090731,
  0x45c8ba9e5794f2769d92a37115f4a78af53efa14e65c9cad99e29d0732e43537f
            ]) (by decide +kernel))
            (chk 9 3 2 2 5 18 (p512 [
  0x58a7a4efd354f2486aa9f13e3fe4e1fe69c549d3f54ea124e7f9277eac6ab0fd8894a4adfe938715eabe8613aff1fe539aa4e942d30a134dfe9717a6ba8d36fb,
  0x276a9e449d4a558236fd67a4f4713b1722aff539943d8d57e9fe3e53b1f2af3fc1ae2e9da7e4e24e69b548abe5021ab273f532a14a8ff22a679fa69a9d4f22e3,
  0xc9d4a9f0a76a8cd1ad4a22ed57e89d69a047c87ea4e791fea36aa6542236fd49c8db542bd9a6a92b14ed535cd17eda492a5693966495f2389a649cf94c92b889,
  0x53f2706795e7952aaafd4c828c798ba272723613f176aa22fd194af9fea7996cd08163d118ba8f254e8c73544254f63a763e55e295ff271aad31fe8b9171fe9d,
  0x8af518d56986a99ac714eff2bc669aa32bf4d3166bd488a52ac69b3c29e4eff4b8d13541f62e6abf428c6b1fe798b8d79dc9d3e354d113b8a9517fa9e17a511e,
  0xda9daa09a31ae57a950ab6b8b932a0e6894f10718cfaa76a8d57ed5435c9b2e45c9964a5554d7e83e50757a04ab17440a7c8e9fa8d9bdaa9d15e3182ac54d553,
  0x5a237d07d5c9943597251c544ba56206bd4d95612f0353517b4a9652cab1126f0baf90fa7ba7c17c9f266e248a8a5ca054ed5050c1d1b45ca387d8394b535218,
  0x11b1143
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 151
       (br 90
        (chk 9 4 2 2 4 21 (p512 [
  0xe485fe3fd16232a4bdd1b378b30d559d24138c65c89d3e8b9274f6274cd4ac841933390a9259a2d2b09d8397a8ec0d2e0def70b9839fe7ba2d032643ea553e9b,
  0x16a52aa3cd04ff8390712abd28283c5e9e28685b1eb341e5624a8a8a55e9f42e4ff41d16524ff555031d0818ea0aa0a763249d1b0fa6aa7492af5f69f1461f49,
  0x22daa22e36b35788b2ad151f48c92eb35e841e56b317a3dcaf49e0f2140d3a6f119414ff3eccd5e890d153a35c205aebd33caf173052664a950d6295022f5491,
  0x41d47284599170b20e3dace8bc9c4ec66424151551450d2f4b22f1b95881102389ec4094a8b5eabc2a6423e92722a2cd9a112a98ec84a5cac8ec0d2e12e49c81,
  0x5839827120a83c2d2e23a9719b4146432d2e42e8251e332517305678b335c829924b99c2cd7a95c64c58aa2c6691b8291b8e8b3167192c283d1440c9431c562e,
  0xea30b38c8ce3d9fe2cc25c8959af482a9e45d49b4a2b1d6baac167191ce9683a72628730e71d41539338b335cbd20a81c1c475059992523b0718def191fe6b90,
  0x5e366713d031667d844a049d1ee85a0e93acc284b3339ee5ca3aa990835567450b36aa8b1da48ff2a6560812a596f74562e2a46342e0697025e3aa9275ae2f99,
  0x3
        ]) (by decide +kernel))
        (br 100
         (chk 8 4 2 2 3 14 (p512 [
  0x7315811e46d1026392e6bbf47eb362a0daaf03eabd3390c149995f250db1565a2c4ea4e9987d3f48da0683cad4e415ae7f881b556d14e2a49582a7515336429b,
  0x249512a44b362a8109e3992e5491b4860a5144ee32466134d28b6923254877226d24cc940f72146d2ba6ad305598398fa36abd8a24acd534a90fac535e62232d,
  0x378f6c73dcfb66892a326aa9cab2068ba0e6bb142ea5d3a952aa3898a09959b54c57e84a93a44b54cda29551749d20657b1459bf431caf3f4a959b364a18a992,
  0x828a99084d22aa09ed251f5fa3ec639527e9f43db153a990a55987d8ca0629c42d8ecd46452d34aa334e20b6c74ea2429d8a31c8ac6cf75485392ea5426320ab,
  0x3d3f492942292fd538659f5522a4a781a9450b34256539fa6b9f5529d24a
         ]) (by decide +kernel))
         (br 160
          (chk 7 3 2 1 4 15 (p512 [
  0x93a3cb145268f191037ba6d56d513a4252b45cadce5fa629594ae4a0c5bb9aab328e81a5731207150d14adfa6aa7556990a2cadaaff15253919638c795acf05,
  0xda323ed9f471fa26e068cc545ca067da32b39673782cd5b454c58ba3e4daaeb24ae8f25292a3a5645d0951d2b4b846e5659b3d2712e51a37177d8b329d2b0955,
  0x175156c514d4c5792ce92819bc2277340cd155d644c64e8
          ]) (by decide +kernel))
          (br 125
           (chk 8 5 3 3 4 15 (p512 [
  0xb06f82c85171492652e44a054ea32724e69227cbd2a53b908ff938a129a4ae631b117a6a75fa4e45999e2cc9d9cc14fd1fa50e0b4d212c5a2917156a2c9e4aaf,
  0x5549ce3645c4e62efd41425dff219393122e849ae8c91793a5e4aa70868f85f264d14144ac85ae25cd722f21424ff1ae5c9fe62c9d1b47d3e4c54d20a849fb2,
  0x428b85ec2d4745e4e970bd858d51726323273678fd8b9fe19ed745e3633835d4a5ec2e4e9f1177e8b92764213662ce482aa4265fa8288fcacfd485174e917489,
  0x7e95220b5b51d571b26c28f538ca567f852c14cd3fe
           ]) (by decide +kernel))
           (br 130
            (chk 9 4 2 2 5 20 (p512 [
  0x68890e6c2a50a950c9b529aa9917a959085994490a5cab242c48a55998acd1213354a0fa36936a528d3672232a513b90b3441cd12ae428caf44ecab90d366749,
  0x6c68e9aad8d132ca72849754937217fcac8e88ca5d4d7fa8a3fc3794a1c932a91526794e9b15262aac5ea9b198d85eaa4a13542a712289426abfc46c8ea7787a,
  0x27146999ee9b2322a52717a9b90bfc2e4ab31e423fe4e6f4bb4453545638a9516ae10b5ec7926eaf454ee4214e4d9bc65272a115eab8d907c78c729c53ce5452,
  0x2423dc672ce3641d463fe4e9f05cc85ee51a9c858cd488fa1b52ac7378a93354b5148e9364492a5e94666c845398f330912254b275583edd48398e7baa465b43,
  0x91b3fcab14a7f9579549449c792a5ee2ccd78d89555a7c939ee6b956534c10f7559425cc954a2e5fe9733c5ea2a3c89f2551b5291f7fa9d372112a5c91b2cc9b,
  0xab5c0f707379568b14e5987d2255238a5c32cb31fe8993946af4e8cb14ea918e5e89d2f61654a95321b533274bd0bd52e245e94e465277f9a449cde558e4994a,
  0x6b2cd4b0b0ab85d0c2e4cb1967d52aa5164941ccb98ca16549f4a6c748eaacb88ff2954e3fdae59af5122a439a24a1a2c1528b586fa44acd9a28d4b0f6a5a9c2,
  0x1329d2a255660e2ab52cff9390725ca5a9c8ca0eb354b1c5095222a7d1e41e47b6b94ec7083c2cfa8ed142f632ab5283ea4e54a94bd7f8a515635996ff14b3b0,
  0x14f41d251164db14b314b4e5ee8db5c448f683a2aa714b3b9196b94e4e4529fea735d3659a5c538459126924a8fae22e8737d52aac44d72539332268bb89
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 16 (p512 [
  0xd9287e97ac718e57cac639332bd7a6ac862a2ccc52aa525fa534a949555d0a94426eaff0a6bf6ea3f58a5ea04204c1999277f87ea12a5a68bed4cffaaa763aab,
  0x4e7d127494c53fd0254909a6aab1d4ea844253a2aabd14a7914d58d7a5a54d84a268b0a55ea442e6aa52a9a952da5554d4257a817e84d98a485534d635752aaf,
  0x49d1ba498f51e56b318f3fe5663a7ca694da4849d4b8ed45255353940c5c9dc85aa0fb494e48a902928a5bf4816ad352a5348dc7c5c8a940c5d8a2248b06f25d,
  0x937255c57a2054749c4da9c4db2daa0d1529aa5e944aa9aa2958e811ee95bfe3a9d011b89025c46b1f5fa52d5b2e4a498e8124eff18e57cae3a28c971aca3902,
  0x54d95c542bc5d2c254cc7a6af62a2548922ab9295aa555fb251175ca927f8b93fe5644cd729d2b639533fd8d5e85c99717524c131cbd6a8812f5671d059a766b,
  0x4255d412a412457a9989b0e6a72cdaa2f49da4ed529a9517b55408539ec89cac67a2d8efd14a19d09276a72cd7a0fa659aea518e5c92a539274d966bd5b64235,
  0x296d2c8
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 152
        (br 100
         (chk 7 3 1 1 3 13 (p512 [
  0xf59936cd20e41c53c7caf0958f95ec54e94d26d0723e4ea54a5b14fa2bc83921578af8f8af8bacd9a23e6bb14c7053b153aa6d6422ec54ea8c639af4b3369f25,
  0x583b93644a9c52a5c4acf753c9eaf3e9513eccb116c52421c4d34b8b32beba8d9f4575ee3163e8da426d25690d2e9a8ab541bdaa49c45d164b87144abc579ef1,
  0x3fc2544a9368920d4e6
         ]) (by decide +kernel))
         (br 160
          (chk 8 3 1 1 4 16 (p512 [
  0x63ed662f4d56688f8af47eda9d4546a9f2cda28f70babd54d0326c93d3c57cadfa3e51716654d9b1522e55bdcfd92d1c52c5b5e5f609f8eaad8a2647db553aff,
  0x9c136f735e3640cbd93d569eab23688857ab2890d5b98f9b5d7e4e67869d5ca4c9e3e2365993f1f4d9453f6563f450b348a8fdac99aa324e7ca574ba7bec51a9,
  0xb22a6a9153572e8915393a8a81dcc6babeada6c88cac3b91328dae539376b8f8669347919a5e98f1511b6bd2c88ad74517a54a17031971e58d928f93559a5ec,
  0x454f24545ec74d5aa8f77ed6422636858bd2da5ec94a1a56d5939254560f6b1fab58c52562237862c9d5e49c2eb551762c95c6caea576baf8b4d4d5f2d2afc6d,
  0xa9a92d53e45eb5c7ca3ea4b143c9673de3e67c445c8b96293a52c4ac551dcb91d
          ]) (by decide +kernel))
          (chk 9 5 3 2 4 18 (p512 [
  0x62368ab4c8dc4c2aad346d7b213343558f3fd4e509aea34d9153f49b2bc2befa8d9ab2709d284955799e4db343f4f29395f4b0fd2b89950936578fd6ba8e9efb,
  0x134e97a4ab54699524ac5512222a929442d5e679528919e15e679dc8952a8444b2d9a2f290c54fd1478a9fb4b11f33d4acd15249dfa3f69ab31656a9327cd165,
  0x3f51533d42950bd2b3155164e536127ea4428d7a3c82fbf45e9fb25528d5508fd1e450a8d2218efd17b251a631dfaa71fa36a852a14ebd3e553853b86b212951,
  0xa8d218ea74355fe8f89d44c6713a7d1fa79539135584b2855e3545eabd1f3e54618e7fa94d51fe929fa6a86aa9d46292fd2f4f63ca645e8c77e9551e4369954e,
  0xd2c20d5e51ca597d37d35175386f47c1bdf2c50b9aa8654a946bd11762abc5395e990bd8fc44299129f9284aa9c4cb5cf77e8c50a745c9f629faf70d7a5a2e7c,
  0xe98a2f51254d1d5cd64de48454e4a2e62abd2daf913390a3f4da388fb162212a53572bd12ac57fd543f45ed3e4a2562a3e4bd8e94f254d550d215391528b2795,
  0x84652f6d6474993c8bed25fb5916bac9fa8a8a3254fd224a16a8bd88917314508a9488bd4ba8e3b6923e47d4f99aa6939712f462a36f9216389947920e93dac5,
  0x2f4f923a63bdd211e4284c56a8bd8abfc8da4e2e4bd90dac2869a254a11e4f71eec592a2a3ddfb471725e98a495154a89dbdd152f492a2a95cb94d4
          ]) (by decide +kernel))
         )
        )
        (br 153
         (br 77
          (chk 9 5 3 3 4 17 (p512 [
  0x5a7e0a415071ee9f35e3255519095a5e3e4f837c7c9f1538f93ea59389d296770512b40e3e34d3f151ef1d2a6afa56ff5386a912a735c224cb539ae9d3359321,
  0x6d69922f70b65e8ff69c152a3fcb91721c4fa41bdc5ea556a3559a9f1ae92a3a1febd4f9aa2f49d2552524ad11feb9af8ab32ca141c7fa3e5eae4528c15ca0e6,
  0x2e4aca984b9b54954da295c14c953bfc6a88ebe4d16991d8c9197e94a23af90da3e8c51f57b5908941d7a629498abfc3fd167ba946897241d8a52c460a0f2d30,
  0x84e9a25ed4c774ad2f0512b699392252ea328a31bdc4568251993038f8f70958f9eed32ac1dd2b8f94f7bc14bea722a6888fcac294bd2260ad128468b5c82c55,
  0x2a71b324ab0e22aca2c0d497b9bc7b851b5cf71ee668cd148d77ca746baac40b548191613b2b40e0eb98fa5c41d2b69a32325461eebd4ae0a3debe17a95a5c95,
  0xd3
          ]) (by decide +kernel))
          (br 167
           (chk 9 3 2 2 4 18 (p512 [
  0xf414fd1aa2557a7cc546b9ee639f263d4f1d15953cac18e9535eb2a396954a2b2569863c155f0af31e0a3c9b4fd33446caf4ad0331d43acac266c9463c45934d,
  0x2728aa7829a6f957869ad2c145469aad1b18269b5c4ecad8e1a2a9b5d2b0e254a9dff1d24aac8832ada21fea795855b44f95487ba9d07a1883554ab2858e8591,
  0xaa49d425e91f4acaf6488ab5cf769bf4464f93447c8f955906f711934d3ea36b8959971f07a55b15432a435df241656d325648983195396f514cca8b1f062bdd,
  0x552e22958e326066887cc14465a7472728cd7cd1ae8aaaa78b2fa34e728cb543e54e95997054ed146588aa4a93c1c8aa56a48ab2758a50abc95b1e0a64b34ad9,
  0x6d720a5ea94aca7679a4862a32d6af6731505b54a64c66a6689f21969dd4d0331c3696aaebe4414a5b69f36992853d4d252d503464629afad105c0d7481db62b,
  0x913ad1ad9034ac938d1629055486db6a754a274b929c53953829aeab0d73789f68b4c529a2a586bb44a54aa0c52ad57b25296528d31f519518f958cc93c8af14,
  0x3446494b494444651bbece4449a26b88faa70552cd7ae8859aea3aa6d310b69a3263e6e0e35c586faaee0469907446ba7
           ]) (by decide +kernel))
           (br 127
            (chk 8 3 1 1 4 13 (p512 [
  0x494162a860a2a4c55a8a964cac908f6314952a45f9591b41eaa18aa117d51516921ec2fcac8ad26864547b46ca94144ea4f2120aa2cad9212a5e98b0545556a7,
  0x288e8ee62a0ed75095b45425dab1f4150723e7b5ca0ca099a82a4e2ac8b06b6898a9f0f6af8f829696956b88ba9a6bb463b4318a41c6392e8311693ae483b145,
  0xa2549422ad3e1ed5e52cc11e455c84a0921689131d6b8af83d6c2acc528ca522aa09131d6b868aad0735d3e6b1a62d4a90f75496b1d6ba4e35c8f8d35e9dcd16,
  0xd31a68d9568eb5c231
            ]) (by decide +kernel))
            (br 83
             (chk 9 4 2 2 5 15 (p512 [
  0xa31446d4b1934dee3548ac66423f43b88aa2f2b31b4c8a94b194a8c2891274793dc316563b9beb2344a6cae221cd4b1f07920d1160a2ac7828f731d1932e0e9f,
  0xee9d095a74dea925630b1f3deb2bd2a247cf75ea945cb44c78e8aea3a20c975ec7ccb1198fc848db46764ac93be4a957d1f34447d3a286d32a69a95a2c144754,
  0x2462a951aa38a33218faac4ad2a7b91f838a12649112b8fa54d16292b2be862fa8887caaea2a0c7c3565665abc5ad2b504cb8f828569aecaccb57a764e2648f9,
  0x8c91d3f4254f993a0e7bb548a94a3cb1d1b578d53dca3152d323a8a9ab191a63da764ee328da548aa9b418fa8441a566594114b03232bd12f1729a64a22a0a32,
  0xaaf2431f419550cb4b8f741da63b190fdb3a563f47ea8c791471522b21102c5578953dd110da7ec543562b218f851a8a3cabcd714690a071f92b24939ee35cf7,
  0xdf1f2d2a0a55210ee2bd1f4aa423b04ac7e566ba431b2426bcec1fa6ac7e566b1828a93b5c541494a0c5423f175065665b552e14a6a97
             ]) (by decide +kernel))
             (chk 9 4 2 2 4 20 (p512 [
  0x56a2bde3317125a5882c9d173f6de24f4b414f96a8cd2a44964e6ac153a24f4b46447d527cc168b2b24e47d27958649aa6d2d4891ab1d558a949d3a8cc8596af,
  0x9d355170565a7c8b8ee1dc414c93bbe41a67746557178f86745d1f254cd0ab1234551945388f67741e5641c66a8aa942c3b9122051145592668d54551d5a82a5,
  0x6f344a18de5f10b5c9dc274d5305728313b828aea2ab95e862c153a3156d275ab1903cc9eb25e62a2768aa691945495c16ff4183866a068cc5d074844e8e26a8,
  0x8b935d022e505528bd4750588a2686464ab1ac315575b1ef432945594b3de8635dfc464f78d87e99a62bdc7e99a9755c7cac9195ccac476b6a28c555c14ee256,
  0x747cd74458235e2b19418a91aed31068e9156bc6468c14a1448ac9a31763ca1314445a62e9825287bd2d218cb5ca0a0a5151d8c8cd95c7ca0a32509722ad05ac,
  0xb88ba42cb4ee32534cd95a852f1f22e958ab688c12ac8ea835b1ac47582294c12acd7196b8952a4ab2ce34468a562ec7a3e62cac6b9026aab61178fa565d5291,
  0x8ea7290a94952f515356322a4a2a76659bc6595645bde0a32c831a651b5eaa355112b295c156a2a4bed345b156d50b6b520abea7682b912765a7616a81355123,
  0x193f5071fa92b5c95344958cb8c9ae35d6a19acb345034519a4495f484cb22daeab14a8b9f255b54564fd49454c1d961198ea4af7485ae9d23a3451db49aa0f7,
  0x23a66aa4fd1963e4c125ece42490a0697adb5d2b23aa092a9085097da63dd21224776488ab4d411417ca92f708969a3321558ab07e2b9dd17519
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 156
          (br 126
           (chk 8 4 2 1 4 18 (p512 [
  0xf410a58ca229d91f53c8fe3e2e494a344e4e24f1328c6698e93932fb11193d04d357cac2be3e53c5199a89c7cc73dc7d8af598fb4bc9daa12ad52a65529532a1,
  0xb8f65648ba06acb546aa652a25c85c5c6ad25461956955451d964ad3069c5d0b5ed2c464d38b8f79d9170e42a91657a54f74c95f2bc833541eeb34f95eab3ee4,
  0x5d4928c5993e2cc9d6ac9ca9c9445d49a68a515b40e9a6a95e9528c28df74f4eece25c8315e6393a274af4b96947d57110fb9d9562be26d59391728e4b191a28,
  0x5
           ]) (by decide +kernel))
           (br 102
            (chk 8 3 2 1 4 13 (p512 [
  0x115e4b9967fa256b4109b49df6236939bcff2b20c721574a39d15259d6c7ba4eab8287da0b2120ac51ee9b0c78292ab29ab27529533544148144e4f2b45e82a1,
  0x582964e83c153ec524e7fa22d112754a16a6a4a4451f8a820c8959c9cff828972ccd116668c2d56414cf4d840a74a325449e0a8aa2e9f6289f33c2989f629968,
  0x3620a528f6af47e4efb04fad62e7bd2c415522cc93bed3a2a516484839178a9ee1670593abc44c7d2e41c57c9d3ecb10593a3e12ab58b905256922750522d4b9,
  0x25692c1c4d8f641c9c67a447b8af4e9aa8915e638af8b917859
            ]) (by decide +kernel))
            (br 166
             (chk 8 5 2 2 5 15 (p512 [
  0x9cc74a87d909365495f83a172b14f26ca97f83e946569dd254b0529e7b87dbe4b345d038f8a745e56106a4bde0a3e51920f0514940e3e41ca1958a18ba8e2ac5,
  0x7253aae5092aa914a34d7a9b51c54b3aaa7c8fb29cb3ab6c7152f7a991934cf95269e46c975ac318974eaa49b1fe8ac1e563dd079d814241c64a97f9ef534ec2,
  0xffaad046d12234d3a4d8a4a9c9f518dafb12b3e9633fcab5e8ff6a85ae32bd285556986b7d8d317a3fe9719504a14a8b912ebd1749506ba94953e8972ad7b191,
  0x45d4f4ac4ae3e8ba9c349794091251d1725c90ae4a30955094a418aac7cc745e42a73e953050a8e42a732d3b190f77f8f71571fb587cc7c
             ]) (by decide +kernel))
             (br 78
              (chk 9 4 3 2 5 15 (p512 [
  0xf14614b2782a247da9e6ac5c928b6a8aa7939feada3f2b8d9052f4d515f82a326ac9c4ec7b939467da9c30b05939f6adb2c465aa7b818e4e7b9bcff82a8642af,
  0xd531c64d14aa7c465059282cd4137c4c599135ad11ae9ff2b166c72227fa8acb12b379fea120e8c9177b8284df052f52a51c94858b325e826992b8cb564e1434,
  0x7b9216b97d5086f2450753a560aff20a14d037b9aa1ab1b50dfe314f95045aa322ad197b947258b9251593fd118296b550f78296a7f98c6998ac09722a690c14,
  0x9ed4b14a8988da96a544df2958f92a4d363d3e0a2cc60a0a63966314553da96a724e7ba5daa6f0fb6392a6584494a459531b3dca7a0e9587d5482f459ec93a36,
  0xa9c254b3539672d6f728c4bad45652e539aad31aafb92c7c3e5a68c8d34674a34d19298da3e54b2947ca0e8ca9d8a294f95a87cdf45564f592aa2332746cc752,
  0xb9344819ee50a0a83
              ]) (by decide +kernel))
              (chk 9 4 3 2 6 17 (p512 [
  0x38f751c7bacd2a8f90518a59af47d57dac9d93b5cd5448ab27cb464a49c90966632d5130a76991f1dd2b31927898992d536d51553edab250d5aaa26c53468b5d,
  0x7d5cc9d432d759908b52f4b90ea9db4c3196144626af1fe0cf4a8fa59c9ed7219585a4cf5c98e45ea7592a6afaee9ddf4466434720e355f68ca0bad10b4664ea,
  0x1a68ca548f9aa53a8f5acec5431881528991c4812b2956bad64abd10724a7615f13216ab7c96b42cb92aa8995e953546aa858e2bcab2e43eb1d66063c1cf93e8,
  0xe57d654f06dd411237378f741eea46d5b368b91ae6d52c1418e6bc6cde1b56b2426f4f95e2cd0b2b6d32963eab1aa51881224d22e523190a3255a64ee322e519,
  0xf51ae4959368d8af4ad1f46d638c8a50d49555a9c8d8cf41d1f8ca0ab3149505198f8d34659d95a2ec58a854a6c8f99ea32bc33d726291b2e5ae28e9e28e8d98,
  0x191b9d956a723655acc4a9525554a4489b0ab955aeb2b9908ab18e34cc744936558d34ac8451e928bc6c9599d20559556421aa8b8989b2ad2a44d2b23e972329,
  0xeb7cec8d9726aacc57a0e59c539366bd3cb341efaa1be64e2e4506b27fc9d75958296a69db5cb3166a74ae9231d1b57ccf232ff0554a9122bd1b4192b4b927a,
  0xa3bec93a2a51a264dd15f2b55045397231cf916a2cd0745899497bb545786f518992ab15345a627d6ac50d3465ae7b98a539662946f7c883924b5d4424aacafa,
  0x15526d192428a8
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 157
           (br 144
            (chk 8 3 2 2 5 13 (p512 [
  0x9d1f65d1447425c7b8f9bca5599969d93864a25ee0f96a97a2deb33e51d4e89d3552b2744c44bdc2751220a7328e56255a612a449f49d8cc7c5499e69c6d4eaf,
  0xa6a29f7258f85ad52bd3549d4f834e3264b54354bd06d9394669a763e6ba37051025ec552aa728a679f66991b324d352e8eab864a968cacc47cfa8e91d409195,
  0x27ccb93a5e0a67bdc2e493c96be06aa5cb55ec6419daa92b4ccd679257bd1c69925305ee2dabd3ecd367882966d55b4b59aa8aaf41ce4e4d9196aa2aa511b829,
  0x4753a9f1a68c91995a86cf0bd69a367d8793049d13aa30a3829055c902d31531b6bc7c5c9aa8e992172b7a4f1f18218565ac9272a54a9f0e2549365183d9371f,
  0x494b9dbca1a4a2950250d19
            ]) (by decide +kernel))
            (br 141
             (chk 8 3 1 1 4 14 (p512 [
  0x58e84a8d34f99ea3b5c93abc6bbde4a1132ccb3e1cde3e5065a545546930529a59b24a993e59a844a912d38f8d347c8fa8c51927689f30544ccf23e93bdd36a7,
  0x168194667c9dae0c5b3c1541285ee20a3dc7bd257ad720a7b8b57caa69b2ce3e9f23e47d134488fc9e9214d4504a95e3e7b919a2d258aaf17f6b86b912939a30,
  0x4154b1068a937251167b9152f8a93dcd3a9c7ca683dd4b45b5d1328c5f5a93669b3c14b0528c8599f252
             ]) (by decide +kernel))
             (br 87
              (chk 7 3 2 1 4 10 (p512 [
  0x683a3e7e8c9254a3414d39386aac21aa714a97b6691d41d47272ceaca0f094e9070fd8cab23ed9a46464a64c13560a1f664a9d472714e8e8a93163e67b4e8b2b,
  0x454a2a2b2523e16653d060e22240acca144c9c838a2c153a409a71d1ee454d33de3e20e8c92ab33e64e49d152328391d224cd41d02b32a68b491a
              ]) (by decide +kernel))
              (chk 9 5 3 3 4 17 (p512 [
  0x88f969a06f71a634e9e7b86897a6ac9d458fa8e4a40c5bd4513b7d3789d2cc275f2f752c151304fc9dae8999e1a703a7d2c4ba228994b6991f49d7d82a8e3aa7,
  0x2e951515160af720a454a9344aea9a953f6567bb4c9594528327829aa20b278c864c9e2aa38f91512e2a91f564fd52d3a848d535d1f69a5447d2b4b8f969c146,
  0x6a9029b7ba7c3d8e6699ee0977ed9cd3679433dd030d569a329b32cfb4f882d7c6a8d551a26cf9588313a6f1069f08639a5c51437a760a5089d3f46326c4ebed,
  0xad36b99727a59190cd28d9f2734e1222a51ad4cd125358a74b818c524a17b1d4971f0511d819a212582c1d3a2d502d717a5c98a68942698d52e6a234e8b1f206,
  0x34564a8b19ea36bd3c4758233aa24099a41daa5bc953f53a34468945859054652b073981f30593902d7698d705b1bc6ac14d64b9a67dc9c629af155182169728,
  0xd4b8cf2a667b5d4613aa2c14c90f93460a648d52e6a2a2a5dee34425d4654860c9cfd4545aa557ad733d2b69c7c698f7233034594640d531ee206b954e3a2970,
  0xe8cb35c49cf754a8649e1741147193ec7db4c51b464a34ca333444e327dd1c81c1e56cf0b932cd117268b5c7e8d5415825e8d124ad73f53a95112689965a99ec,
  0x163dd054d91569c9421a16839ee2957f103939ef7d8e8d10f74e97245b5c939fab1acc68b2e4a40e569722a35ca30977ed9e32698a4c9c37d0451a0e89c64d38,
  0x1152cc1faf7459894dc743dd
              ]) (by decide +kernel))
             )
            )
           )
           (br 144
            (chk 9 5 3 3 5 17 (p512 [
  0x8f27958caa8eb34ac94414d33eeb2a3869a96afc14a5d3447e9a8ad165628e82c9ca6c242769b4592a9d5e2bed314eb78cd12c82a959e294812acd357c9e3b43,
  0xb5ac91747cf7408f745d1f52a7c29d5193845b4cc7346c649d9aa58bd7bb3e4a1671f41c16ccf59942558b3a3a2f2724e23293c5ccf42d968f88922e93c65662,
  0x93f1f4ed660a8b8c934e8e15982c7ccf1a2414d5539052f54d5159e1058fa9d3ed31a74b17a669274fb1e5649cd30ab2052e415a2d719269a9c8f9ee49cf747c,
  0xaf446ca9828939f7595096164b34ae95d8c9a74711bac87f9f4aca55aa454d51aaff4754a5e8c93ed9b4da4cac32d6b14acf27cb59962f59e344792953e66865,
  0x533cff8c8a2bfcd3a5d368e15f3fe0eadc14a2c543fe0a6d09982882c1ccf5a9ff1d11b2ad661f51d33d976d14557d598282ec163ac6a9423255a2e0a49d075a,
  0x29a65aa64858afa6a5457853c9d0b3e8a74aa746793e7fa6c698a53fe9a2d63aa983853b4c41e4a8ab241667fa3f5d355518caf47f99e47d92cd11569ac27f8d,
  0x16b357867c9c097529f60a66b45fe49c5299acf11b59abe3e0f982abccf14d276ce5754d6aa3aff00cd6d2a69aa999f6782a2b1f5387fad4cd0ccae4b385a945,
  0xc94eb346a9823fd32355a652d6a296b5a4c742c292a95524653e4e82d5aa8398f5d12e6393e4ab34b7a3e83a7482c756632cfb254b59f69d53abc3359e1f482a,
  0x64966d51aa649f2b511f6ab047ba2a414f95adb42cc3feaa59a3ea731daa0f707196ff0c14a9531f8287c966659f74b0ff829257ca55174fa743560a64865c14,
  0x26561172
            ]) (by decide +kernel))
            (br 146
             (br 161
              (chk 8 3 2 1 4 16 (p512 [
  0xbaaccb2f22dd064e649271ee93b451769c7c538a727e4e8598e2b685c5c67c9d1f6686668a6ac5dee5bcab828812f505156849eed51055988bbed0553a652aaf,
  0xb92a52d277d8f7829274ad6aa542c3e4bc8e2a8c1434d7a368aa7ea547bacc6a98f63296cd93a16cf07b9a71753825632c734d3e0b9698e6b1c9d9e85d3cae84,
  0x54d1d334f724e7b8f7539ae52d2baf86bc7d642ac9b939f6959278a905334f7b78d7c7c44a5951424cd939ee4ad6a811277
              ]) (by decide +kernel))
              (br 87
               (chk 8 3 2 2 4 15 (p512 [
  0xda324ab1e4e14793ade5731c5a9f664b348ca8e8396a2cd071f4713ed152958a9508b41ceea395862a2b1731c7c9f6274fd95a541ab1741e5693a8c8bbdd4f45,
  0x9c7b9569733dfa0b332ca7aa4c56692a47d070d2a751c5e2b411fa3191934f0ad68d5264fd4a8955487dc6ccb455f22976753c2556a64a3a1dc9553d0762be47,
  0x1b29d4ba7919232b329c559ab51166b094ea3a9f1b1563ed67afa9f278b88bd654f111829111571d5b4bd256d2476a2192d5315073ed46254ab66c9e562324ac,
  0x45cc70de3554e356324c96a9519262b34a585ed2d4e83a8c3de965a5072f47d939
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 19 (p512 [
  0xa91d3e56a63d4a648a73ed1f6aa8e4e15d46d15acc5d8f41c51e9a29d46cf296604c7206cfb398b4f9584f98f1135446d9efb2561ee67a04d5a09f6b53259b45,
  0x6b8383e4d14ea9cb92d4a5a791b8f8fd45c6ba2eb9d2d3ef70839f6d520e6b98f4f4e9fa1a29d3f63e0e24c9a67928288c64aead53e9516a698fd4ab3c3e58a8,
  0x31c93cad0359b3d9b4129613f4b8d97d23e9731c8fd54a3dadaa3dc5991941d3e4ba741530340c756a8a8d11ee3dd2e9d2a455a55fa112a7b1c973441c9aa9f1,
  0xc629d2c8ba3e58d9d6aa8d4d8a8d13dc45dee8a89751a7c5ed3c51b3c488cfc594f33ca629cb32ac8de5532957e87db1d1753c535771ce2e167175aa0a63a7c,
  0xd689032b6b90d51b64eb198c58d4f2ad237db5af48b9ee818f7a7d343696345dee45efa888812d45a93a62df5113c9532e74b4ad7fb58812d4a92f5471db48b5,
  0xf18e24ed732df258d674ad0b67d3e961aeaf8d18fc9c8f98ea79af1b0d54145cad64e24e638da7c3dc956b86bc9d1f46cc634a46ca6368c517edb590a38d9ef7,
  0x4c93a3646d4d41d4e49d0763881a9cbf4f2a6414b52a78d9391ba3b3ec63dc3271b271f21ef594447bd7e2e3dcf993a7c8ea3269a16958afa3ac6c649535e4ec,
  0x679ef1dba8bed3c8ec143e97759dee4e0ab32d6b93d4c354ab81a2e56d17bc95b51d66a6bdc40e0e25cd346ca78f91f53d2b5ad1b4f90b938d52d59ea3a89275,
  0x18e95065286b2a685aacd9a46546cf192b399a46e334f1ee81829ec57ca0a9d33cac98e42d9e59af4
               ]) (by decide +kernel))
              )
             )
             (br 149
              (br 166
               (chk 8 3 2 2 5 13 (p512 [
  0x56ae16653c55418dabc4ac0e3e3348aa075759c52e322e99b47678698d354c150383d148e8af3d9451725393ad52f632524c714a3d92a8316782a9d5241536ff,
  0x5ec35922ea391159d4950451d4eb3911525418b94767dd63651d8728f03ae8cdab31b23317abd3c27e96316b25a63aa08a35d54b8c9571468da828ea2aa708cc,
  0x1a6a1c555752d032074122aaba975314b1b1a68fa0e147475c98e818ad860d7e9315476364
               ]) (by decide +kernel))
               (chk 9 6 3 3 5 17 (p512 [
  0x7a596d2d67f8cb18eb36a96b3fd33050b5accf241ccf4cc743e99a7c8f94e91f5ad47599931b18a839363150b2ce3b0909d28daaa58b566c0c4f89f59bf68345,
  0x1c51a0a466ba50cd12e4b38e92766b3c54a3293919275053348bc7493aa566424b0c54a3a3b273fd8aaf14f2be2e7fa0a594b2c7482a3a6791d24d4c7ed1ecea,
  0x8ea760a07d93c149715932caf829f646c4b95efb59c55031f709227195a905574fd11f66c547d9fb0964834eb29f3258f18a5198e4bbfc7f8cd2cd8e4bc9c84d,
  0xc65593ec7e9c48ea3241cc75cc2c7da329d51893a3a4bd96261e4c5669496744f893bfd327d22a688ff54b348ca54474c1939612656685a941665c8d53e8cb27,
  0xb0916a33d9b031274ba074b15e558b5888afb58b552e0652e122d62eb313a2d5172ad671b8e89f1ab2756c6484b92aaf192b298a4ada64eb37ed047da2a8c840,
  0x7432d2b285d0fa66d661614baca22af598af1b42eb54ff1664b9d4cd2b22ea853a18ecd0c75a64eb31669d8d84e8a731ed6acc1ccf14f8593aa319ecd16a6698,
  0x5269c1c53a3252ab617b573363f1b82d240e669c1cf90b3aeaaf158295d0af7db34abc1469c76928caa22cc55c54f94245662e0a78bc555e679fe82d247ed469,
  0xc9476b215e6793662bed1d668849568dabc8c8afc7a947d94e314bd69d6419b4f8ab243ecc922e6bc191d5454e16669a331d67c9c38b12ffa5853b4ca32ac2bd,
  0x595850c98a849d5e63850c9e2a8ec66262ba51bec
               ]) (by decide +kernel))
              )
              (br 161
               (chk 8 4 2 2 4 14 (p512 [
  0x51117e9aa9544d8e414c53245ac751566d144648992b416aa8e4757a7d95d2f4d5334fd27453c748a996598fb34d4f458b81ed4e66bec3dacd8e314cb47d56af,
  0x559e7f8a5956a72969f1a27c93ed30d17f8ba9719e4f9514baaaa5828cf31d9b1d20a7c98a2cdaa1a715b68d54e88ca9f1733dfa344f92cc679a3058e84ea94d,
  0x7ba5d157e9632ccb1967151eefd67d0468883ada89d64ff44683510996a96a1e4953e8b523f135e8cfb6852ec684a5d9a5f4a55bd8f282cf47dfb49166538c73,
  0x31c3dd7a6394289d4c2d48faf52a8986b61d63668b5aaccb1a2336229f20eff828
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 19 (p512 [
  0xb52c46e2ab3a26c5141839f6f928288a0e4650ba49614646aa36778bacc244ee3ed12839478cb1c199055746aa751d7c869c76921fb19297152331d8ba9d5f45,
  0xac6b94e45dee2ad471d12e8a88cc554f5a53e2a59f417e9073454f3fc63a3e1feab26cfb68996972aa59a3e222d132e0a2cc9b41d6a9f29613ef982936cf6690,
  0x8b8f7659172cb67539497c8525557ba7ccf59d2e3a14e4fb54818b33798ec922e205a23258e8308cb04f76a9326488bb04f75286ac653a9722a4663e889114fa,
  0x9367cad460a2a829156aaac65a2e638d732d055aa5c5393e8b982304c7518750eb5d828f77ca7445dee6a90b2660aa50cf8ca3e31c68d551f82aaeb3132305a2,
  0xa2234cd5628c8c55055056a17268b4ca0b14f70798a9eed5305110f92ce2a82ad6ba18d47efb6744c41d3ea78c6d9c75a989f7cc153a354f720d0519e2653e41,
  0x1b48c7a79ee2327dddc1794e59b0f1511959ad27da5d3e0a12bbec50a9ccb17f3ba32b31567da1697578bc966bd2a59efd1154c922518815c8d51aa60c54f752,
  0x6a2ec2d2e19a55a0a18d2ed516a8aa97115995920f0319eb30a33357b113453647d552bc658d131e0a51c1caa9a6cf075828a75186d50c55331d0c746692a98d,
  0x5c94ebd35454b34356ba66a846a8cdaca222bd2ab320e89aaaa7a758f0510752c83997631969d6a8cb28c5ac546996acf18eab888b1996d50a35e99b1120e9d1,
  0xdb6a2668d71364a93a29caf255aa6f1664e8af8992a83a9e1aa44aae3696a668f38d276c3597c8b4d9c7518aaac6c245aeab335a2314cd7f885a32d32bc4f95d,
  0x7cd2c95296c944c316928b91355d71bc95916a8ca56c6bd13e6592e4492a4d8cb50992cd292638af31cfa2bc4ba546b5e91766acc13e67a271ab38b5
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

set_option maxHeartbeats 0 in
private theorem m2_sub_0 : ClosedState 218 (0x12001800002000040000000000000000, 0x2000000000000000000000005ffe02a284000100000000000000000) :=
  (br 80
   (chk 7 3 2 2 5 15 (p512 [
  0x98f2818e89291b0b1fa93c5c519171323b15096649fa46c251e27a7321c43a6f3113d899318b904454e65509ea02f749e6f1d12a4e8ee275163dc9536c24dec5,
  0x5487399bc47d3a45e7a24a6d2089d2354d29664c2d3d3f51313f179887ec7c9f4553d2a93754c91a7cfd8487511544efa54c8c919139bcd412529eb30145d0e8,
  0x414fd16695cdc5189d3f45f1f0917e94a36a3c7e8fd7b8f74
   ]) (by decide +kernel))
   (br 56
    (chk 8 5 3 2 5 14 (p512 [
  0x7a2c6104fbdc87698c9459bc4589d51bed8a1bccd0f437a7482bf4669fa34cfb416a63525c589b52a7706d3089d1faf7539f60c2d325cfd648298c24f27d669b,
  0xe888d45a11fac923488911a89475522651c958a1255e99ab119a5ed4692324fb1173159a7ed16632b0f73ec45a0cb35e87b9a639af4b3193458089f13c9d1a64,
  0x33808c945d094766204f62a3b3126666c043166f111931f7b83c93c93c7c62a7ce64451d47c8fa0a85a22f70fb62993090bd80a2232c55174f09bc85111a4915,
  0x1171165190e10ec520e02334bd4a93c7e845cc58a8f0a96292a598a75e9bc5e8c9455
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 19 (p512 [
  0x53353d26c669f61b4cd45c4592504c902a328decd17afd193150de64c152242c5512e37acc648cd80a22c545505141629a6fd408fb454828456989385af56295,
  0x13cdd5310e021249f1bd2e6108fa46694d8f285c844ba1645b222c86724d012168b0de9730c457a26d0b23e4f8d2f723e37a2c27d1f7b8d21bc6193b35661e46,
  0x7b9f627ce645a3502c529a07682104cd1693a0a8fd274f205515ca19866288b34fd4c812d371966234cc53f50b3c90420a92292672186a2c90942c37a2e6213d,
  0x132445fa6693a7713a8711630a3d46404404831d3f43dca23dcca23ef722e268b911859134750ba493780a641e492348a29d11d3c8a25925e8081ed3580a26a7,
  0x68864f7b99a43994849f64c9dc4993209a9f4accd1e53613cd6134ee41399111ee8ac05491842088d308f2a70d28893e9e8551dc6930a0c2a5ee668f230a3d16,
  0x664f10d4e4cd634dd331f051888f285a0211ed3cb90110b5ed0447a6737a79119ec94a4aa298935325318596f89cadee2f46d09f7ba0c590592799a3ca6c14e3,
  0xea02274549bd0929c8d1850e2f484a3a8aa03233c84d20c4ca8a9ba7c6d1fa20aa42a52399c749a8a7ccca71524fcdc57537238ec04138bd9ec4c2026f99a262,
  0x9b1f641a74a90c219228a6c834e8184533ec9e9b0bc6f116830d254a3ccabd09b668f742c8b2cacc2161daf4a998847c45319
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_1 : ClosedState 218 (0x800012001800002000000000000000000000, 0x2000000000000000000000005ffe02a284000040000000000000000) :=
  (br 81
   (chk 7 3 2 1 4 15 (p512 [
  0x713a7727c4f8739ea463baaa336831162a6424e711ce229a899cd525a094a3f60a27d114fd1791b4466ac43f5276299227b411e5238884bb262a4b5413162f2b,
  0x42f81641d858a0f241882c518a64a567a1ef55144908a38b3b94144a2c31512334c522b8125b4d9f88eb1462b353d11d6299a6111a8b99c5c96a461fa8b14a6,
  0xc518a649fb6122235cf44758b251fa4e9394fd375
   ]) (by decide +kernel))
   (br 76
    (chk 6 4 2 2 4 16 (p512 [
  0xa02a7158cb19119c9614f6ba53a4b375049c8e6af9fa9ba75ee4154110544f0244d52739384f51654a4a809fa8bcde662d31d1cc7927e82a269d91b14b125cb3,
  0x12d25ab1c8c8b9428894
    ]) (by decide +kernel))
    (chk 9 4 2 2 6 18 (p512 [
  0xd92340592579a2a51a280a169d9286d2cc0de952466668962cd0954159a9d2aa57a34e211148e4a53a6cb1a261be4e46a7e951fad1141254a74d8e27eb24f697,
  0xc66635e5999c5ea02899cc38a454e405132c49168c9c4a99249c82a02bd2cda24044dcccd137864a54b3458bd26cc940488a354e3246953d4a93d48952bd14e4,
  0xfc5ed2b13880a0ca1289669098117a489cc5b3d91129424a9a6f09d4096350d3e53d4d2f53da093d9bb14b32a63ba7e58b264a4545796b9ba83534ac27e6e8a9,
  0x17a589052276145905324c54851357c94e23dd3914382a5a2f6fab0c5462d055d0c54554345939456f62beb72518a96a47173d8fd5753950482a829694abd68c,
  0xa668be368a17eb243150645c4b15c752352abd4586497a88aa4fd24480a22af25b172ba3f5554d66e4d5159686499a5edbcaf5549f5760a14305445614a6568b,
  0xab24b09013153e1131d0f325125888debd2c2c945cdce33311d4b4fd549054dcbd244b1928c5105bdc9446b2e0a77b41c5c575784aeab155752527b372ab4120,
  0xda4a93aa0a6ec50c55dc8d4aa42bd14111c734aa425f4584058a7ea5695689010de7eaf5352c4d118a66a2e2f4cdb08797bc8c7b850d65316299a202b58f28b4,
  0x326827b4592f4c44a9432d1ec96c8e2e254c50f25891591a0a12abd96d8e4aaf24a8e97a474bd1dd3a488a0b14bd1fa9188850cbc7e98a9517b2122ab1578fd0,
  0x23446af51622c91538c518a9d244b3324f741105445367e94144d8b2518aaba2a54ca1314ce152809427725a20ac54d429d8e2b4f0a11dd8a4b5392c715a78c5,
  0x17a7319262c0459c4c38a44bd942629fa27aa8b149bc06d688a26192584895e9c482a7d4e54446ad6a8a73014469e8b2a6958a8b1505
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_2 : ClosedState 218 (0x12001800002000000000000000000000, 0x2000000000000000000800005ffe02a284000040000000000000000) :=
  (br 70
   (br 138
    (chk 8 4 2 2 5 17 (p512 [
  0xd0af9385e43a7296c5df60d38b9f64594ec527eb6a3b112465623a3550cf4c4824d5e62c9e7e9491e314a111ebd8494e2bc8ea565ecfd17130e2479114b942b1,
  0x9a43b14bd28a528c29518aa34be2e2f54e2665065ec522e97a3abd45c044aec28ea0252a8449d2a24469475275e9a6534a508b888af22d02c518a4a8f625d1eb,
  0x5e525464cd174584a430a9238a06c248e22af0849c4a7186c2790e2a32224155e4fa2e56c512326d2f5058a3357a2547113349d5e51b144b8d248af5f60fb48d,
  0x204610e2bd1052ae8122271136158e6829ed
    ]) (by decide +kernel))
    (chk 9 4 3 2 5 20 (p512 [
  0xf4a81959a9ea2745098d7d2e9558c444183c9852a4f50b4d51d2168b9454d50524849abca39cc9c8988b53d3342e72f72467d88749c30a55463dd1711629faa5,
  0x8345b15019e9137e8f71948993f06b01a7d46c52a51212724f092f8f6a312b9fa2c3995f27d2e4fd16bd10b12f4127b234b4c226236936614c9fa6149928d16a,
  0x45ccd2712b4584ad1393a623db448b51cd58a2f448cfb4d52b6694689b155e116c518a48e6256e56cd12768a5657a8c3bc4e3a11320d5e1ac8f4e49f1ed461dc,
  0x2967b97a2dc4c4a912629393f48951c5d1e930974a882a1271588f70669a545939ef0b0776254d80a731d15e7b917132565791d4f52399c5d8a7ea0411e65668,
  0xc628a334f1f1712e7712a629468b0891d5464892e284955886291d173f08b9161c4b10ecad2a418bd44abcbe4d4c50af2b1dc628a7828a75360298c74579530b,
  0x14f74aaf44ce0256e2ec557c8c1dca7254399227114d7a5193f29c77628369167102c2cd248b24522c6d389629512a4dc048ba0c25484a2ec538a255e28c66ca,
  0xdd618083cb4e8629e9fcf62e4e482c043454f25a544151d93a5a29dee710be3992e539ee7b5e895c151706a6697c952856241445e56809369528a8293325a714,
  0x44d0b0af02c7b9387d9ef391258989989848b7a870911f1325b14899131329cc
    ]) (by decide +kernel))
   )
   (br 68
    (chk 9 4 3 2 5 21 (p512 [
  0x551853af4c5080af522255167b0595792e8f23aa3898c53f482a3c7e98a7da8c6295244dfa409058e89a8b1165e98ad352c54539924b9a24c84c8bd7bcbd16b3,
  0xd0910d2549228ec057a7e84260a918ca426ab614444157a3c8e6fb628649bc1e44d5e8eaaf0d2d305742ca75e8ca3a92a8b3d90520a359a654c0488b151e23ac,
  0xf72be0a45d110a323cca508b450a74792269cc1516484d140498a0288a4f2d227230af3a8ca3ca0a195054e8af24d111bd16712125ed169392e4cd1754a3d7b1,
  0x1ee47cf58a102c509262c1462a8c82a653a22c990bd989322f54f111330b24e4f4c50f2a195c5dfaa5126889524fa66848812a5ee9392b4251391895a4e84a8c,
  0xc69326421b434e8680a752d1010d471b0aea9caf45ea5e462dea5a4e51bf44891e38af438840a4d4362992950c52f67a80a7627051a6479365492d1a64daf60a,
  0x69d1234452140488c2c91a12446027b05a34a028586f48c493d911153451e51e652226489b4791750d11389d57b2d12e38932a684925e5626a9cb1501326164d,
  0x2699923247995a6a716292a4c9b448d17212fb4ad8a3f5923246894240b142046562956261bc8134d353884f256f71167bc4d320fd938fd8b88b21caf89b154,
  0xa0aa64e1ec6490914d1e444e27514e37844c9e8b34c97478d33d9957a2640d2aa3a8f43d8ea791a634cf6bd4abf5350650e2d12557a4d226b28a92bd1322c459,
  0xf2951948f11138a62152af28cd11ee249392a4a0d541a8b899132263f1cc2aabc
    ]) (by decide +kernel))
    (br 159
     (br 149
      (chk 8 3 2 2 5 14 (p512 [
  0x22deaf4dc8f62952938cba4e9348d59322a9a0c4c929a25e92d283794f5512c8c5256865053d32464a835b1a29ec4c2957b25b0925334c912a92cf449b166f11,
  0x6d2e08f1dd2640c7482a5b4193c244b4b7a52fb12ea1a4f094a840a4b61628d328cc9509454752d4a6660715e9929531462a049108f52992a145c549cabe8e9a,
  0x2f49d294132d12bdac40d6464a8662c8c64c844752d344fd254c2a112a628d11a3234f53125521668c911e4fb14b0a534324aafa58c924afd16599a
      ]) (by decide +kernel))
      (br 137
       (chk 7 3 1 1 4 12 (p512 [
  0x36108f28d8a588c195c629fa64906935783d93ac55ecf44e9117ea4e9c962d111e7e9a2324e223dee2f526971432bd26548a95844558a5e95e9319247bde968b,
  0x8710ef72f47d92a9c9ee8f17c4c9774a8fd509dc5e88f45c99389493f5172652a274bd3de4a3f54
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 20 (p512 [
  0x5938a99ee64cccfd494c51974b4933dd01669fa5ec9e2249434d26adcb496ccc668d3969f73d8b884c941324727d614e52acd90888b145ea866998b174be3b31,
  0x4a4952d88bee662124bccc5197a7ba662222fa129cb14bd929f76b91890c753d25afb0d35e9465893d62c962f3725e7d9414bd2525a92b2413249a74af629fb3,
  0x1c5267baf458e2a8ba9f3380c8c8ea828297a64a424750924288b24688f784af4445055eac64a25c0763d4312eb5a4c4f4ca68d6df624b114844dd7d513f5092,
  0x62a889c4999982c5a29eb349d5189ea933324d2e455093dd410f638af499a2a24e125ae9f612128a91525e7a7bd144ea7b29928fb3343dd3a66a2ac522a69abc,
  0x725a79615151d11558e4efb1f6a08911a2a55e94f64c96923ed4b4948f2c33356e86062a2aa3b9a87271321ad436994f2ac945ec04629a2fd9ec5c314862f452,
  0x718a688d15ec944164b1d17a8ec84424fb5ec8e425254f925a7c567b270a38aa3a296fd534b11b4d32feadad6bd18aadb464a564a2a3b013441a6a0af4c7b269,
  0x7b15b08a31e48ea12bd688d12825e8416d629a9657579a634d3f25126fba78575bcc920ab4a972512697a18a6c9449a4aa5c55014748a8934bd0e9209362a8c9,
  0x2f58afb8885e94569c053d8e8c527c4dac30113e62a6a334872ee2f6a1a6a712a6b2bad3d3d45854af52e4f546fb8accc60d0558d97bface325113f484a22bd1,
  0xfd315264099226d3d24cd32f63b250bd17b252860a8e99b2115b3149f92c542f4fd192979299a2bf2531458a4248447c957a
       ]) (by decide +kernel))
      )
     )
     (br 167
      (br 138
       (chk 8 4 3 2 4 14 (p512 [
  0x793654af43ccf58a17a48cf2af52c9449a163b840b14f647895284a53248e9925ecad016984ac6537a545e9493159a71027af45ea7ac54a8a94d4c566a3e668b,
  0x7e670107908123d2a336b617a953cabca6a8b2729d8a2c51d28419a95286c24a69a5849ad1672af33aa6c9e932b038a1647a555e12a80abd222c5521434d1235,
  0xbd2a48b92a388f619ac52de954ce9220523aa93345d279eabc584bd30649abe4612b4129c5e99b6193893a96af9784d65e3154b4d4a9b3abd7b246d30f247a
       ]) (by decide +kernel))
       (br 153
        (chk 7 3 2 2 5 12 (p512 [
  0xea7e132318a4b5371539698a8f7b8913ec3ccb43cc8d5e0c996a6e6f1923ca5aaf528989a27126464b14629924786723ebe43a94af9f6968511bc9f38af51711,
  0x99126ae93a0de9d9b99224cc91ee4fcdd7b2510153464a74cd62cd4274c919247af64a66a5a27468b366b091a2508c5928bd80c7419a5
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 21 (p512 [
  0xec94a157cb42f64a8b8bd8e8bd968bd0776297b1d4a423a3bcac83629926f105404bd4de3a2f6168f445ee24a5ec2482c7484c5c858bd476124d4a196cad5e8b,
  0x829bc9f489522a51ed32120df0188bdd7a40471202cd414889a68f28280cbd925988bcc52b21282a222cb313891ebd12788a3b013244248f1c50124e7bc44a95,
  0xd3127699dc81106bd2cc4ca62416af2f1253450193a7d3a44480a4669a2e50c9d52314a11624952b82a472725680a8a97bdd5e293279cc7424c978f69d2a44a8,
  0xaf0bd95a528890b29511324f72224459b352ceae9012c50b3dd7b2518a7d99b3d0732658a9287b3270258a9a5ec164f39132212f72129388f5094a5e962d33c8,
  0xc5064f119a847906b193280c9d1148e7a0c227a798ba224bd315053d5e84da74c91849982c9c2858a648314f32752c7118b234ec245e8a69e84aaf6127bd164a,
  0x491ebd0cd7b9a60f7255ecc44957a66cae120bd69c264613e4789362c95294262f4b2224c529938a6c9c91a4f2b4060a19a2893ea0932334c584c9c56e1249c8,
  0xf494b346292a42d226684f45da67b19a993787920a4c8f65487b5ec9ccd4f9cc5e8ee59a6e9482023baf6399bc9f4eb14b333427c8f92af64e09d3b93ec53246,
  0x2f28aa09275154197af537928a699a12a649a69d24a9ac24df274a656f7093aa4ee040a46794a53a54b141dca74aaf49e66809584c9d8a9d0953de4a1230982a,
  0xbd07b5e984aca1294882905aea8abd13e8ba764a09d62c2d099a94d09f8bc967b2709aa7a88b149ac064e948a09537b1dc54a3cad8ef
        ]) (by decide +kernel))
       )
      )
      (br 71
       (chk 9 5 2 2 5 18 (p512 [
  0x114d0b10c97a4c9c8b7a63654e68296ccc9c99a3353da09394f65b4b578a93444dce23c8eac518a1a2cd4b6724fa546495e4b495a2cd199901344c593a954717,
  0xc24bd5250d9a34d333de3a34e7a4cc6136b142799a7d8e2288f244d114898b20c6f24552bd458a93342f52a1d59a9728d633718aa48959893d8092b404ee0b64,
  0xb64829a12912a57a3dcc92f40f57a9117aa91525e94b1d699010c31144c4fc2499a12c93ed4610b82a54a51ee3c9a29caf52e2becd0e2669fa6d0a51ca124ac,
  0x12a66a03413ec28d8a4953d64a870519ab119a5292a4894ebd17a406228ecb469a3a85b4672444c50a94457a4751162bdc2a58aa34fc9c4bc9b548a75bc84a67,
  0x425e590fcde53af5ee4252b49495a4a37d7ca72168a8f78483c946c5344a249643411ee80a56669534ac5b28ede404d128cb4284624bd4327beef61a68eb14cd,
  0x298a9e8bd1953d4b52ad319a1b9f6689622a49562a8c36445094aca7297132665294e489330113250553250af2a4a362a84b783f4a4ee44d4d4867a32a5466ac,
  0x22c52c424d094464abd8594189bdc62a024b8f24c8c514a66932af25cda24c7dc04a1548a368962294a92bc975e8cd0e295203510b6a5cb44059a5eabcc51525,
  0x2031d42c6294b80c54949338a94b82a3a89ce42a5a634d7a519629f0da9997a5884ae0a80a66c52c452962bd8e880a3a99a12bd90941888952569994b36a
       ]) (by decide +kernel))
       (br 79
        (chk 8 5 2 2 6 15 (p512 [
  0xde462450188a5448e4e37a0c7b8de8b5e89125d66710992a88e873094544ca564394145d014153a3a952274158ec8c2566e5ae464adfa0f628a663b1162962a3,
  0x3a66a042a8f7418be8b62966991524153a3dcfd274fb24a7dc14ee1cda21a305285162544092a5c60a9d2a45653582a2e560aa20a0477369234442c89d244af3,
  0xb39294f270bd1aca725e4efb12e7b99a144cd2bc8b62840abd4268cac85885a0d5e29ccd398c51ccd3408a745c5c4b9314a89d19a2a49d41bdcd32547e85f155,
  0x8ed2c3164a53d7c66d5c424de2834b8089d25448af4b12ce4a1ef0134c629672591cbc809424d52d50e121029d12a4eaf5432c4
        ]) (by decide +kernel))
        (br 158
         (chk 8 5 3 3 5 16 (p512 [
  0x1b4417c518e9fa2755544d92a119ab197a8c45ac644cf74253a3dd339b8975988bc9cd33dd093224cce64ce72425ef7d21289cd489c8cb12ce5e2229b3f55e99,
  0x4a3688b2758aa112748d257ba0d5e12f35b4cadabe2e7b08b185236284a9168eb1489a4afd8b8c4a4269a5464a064e2746b19a7e98a274cd98a55010d24e8f29,
  0x9b45e02267274184110944d2a418818bb14b150abc314a79199259c1da9d6f2ce4e1cc3b1dcb3246212c592a6280bdc22d438489722e2a98b4e5e22c1de029b1,
  0x2ccc94051d285ee44c4ebdc5be5698b4d8a2046d324bd1bc92bdd160a5b0a3a68c948ec051799cbc4084b1bd234443085e772c49122e889411e52366a052a31e,
  0x5e9fa4d9133351545d8a79266698697e93350a2c34d2a458c534d92811fa3358a5ea0cb30e6325fa2a849af4d1285a6
         ]) (by decide +kernel))
         (br 87
          (chk 9 4 2 2 6 15 (p512 [
  0x8a864f2b14a284711465491328d428b256936296f0e2518f2c52c4888de33a72bd1a723296334bd1cc99858ae5254134e664ce46774a880d2cadb3f3314d0717,
  0x1690a0a41509628fd50a2741978751e477061398b271292cd039a54f23d8ee2747b24d02c50a99658f18b5f92b22316621e5533f533a4a6c5283ecf638a058a5,
  0x7da4e98d9c20c7b5e98a7791a6c274e25192342ca0a46c52c4bd4a9673153644d1d48c4e94ac92c54217a66a541fa9562a84456963244eb168a90c9499246fb2,
  0xc051d216b59052c68aa6677b389e62ea72510166962425a62f643319390b5548e9333dd1d3bb1f0107b24d8a4043d9237d63cc924d7b251ee49a168ecc65e4bc,
  0x7292a8c249985e3c4ca4a494993790926462c9533afd4e4e1f64c901a0ce484a02f70e23d932570a9458ce5192350489b352a13a45b154361979dca08952848a,
  0x28516c509ec78a97b91683192324c523b0152525998405254192ac5132a99189924a4cbdd33152ac8994970b7f18a4b53184932544c2c946
          ]) (by decide +kernel))
          (br 151
           (chk 9 7 4 4 4 20 (p512 [
  0x3297554b8bd315272cc938779704f45da6a0d864a48c738984097a1e48125ce20f2c5cab4e5649429c9528656d3203334592d2848e88b89a4a58656c52c54715,
  0x3a4cc2449adea320a808ee0ee6f92bdc3464a8ba3b33629914e49923a64bdd661dc7b9bc5f2568082fa4da667085a4d2a1bdee711a23246f3ece3335ea2c1dcb,
  0xfa1fa2850e48cf2d1067929f666a3a4052559e461f7398b9dd8a33562274fd1a613cd352e127bb1466ac656a314a4044ec95138290b1c5136692514e36cac16a,
  0xa567b90942d36bd2c495acd227b0951ec4a91d40502f712b4094e254ee730f64092a548b9ac24f4adee6684ecace6494773ee666f17d8a59a64292cd4b48a509,
  0x52e7101cc9e9b4ac84b35ee1a32522e82a869d6984f22ed33350e31480892a82c53353af734d022167ba6c8087b97a6f3ed2a689dc1de972b4b8f712a9b4c44b,
  0x13ed8b3317a629330bd92aa42f5fa9d4a5ee17c54a04876986689d4abdc8703f4993643b4cf2226951a21d536bd07eb3488d1212c92c48086d4a93b0519a64bf,
  0xcd2314280a4af73ca44299618b909495ee68a1c9299a59992314cd12e65939a269a049c9f6918d61f627a6ce624b2b13c537b9dc1a6d121668a03615e869c954,
  0xd325cf7246809420c2d3344b33252a12a733dd8a246d31ccf7162528b34a8e64f4d9e434d2e7b868af4a1379012c4c9398959
           ]) (by decide +kernel))
           (chk 7 4 2 2 4 15 (p512 [
  0x7458954b9c43342d99e4eb31024a83c9ddee3dd163dc8b3989759a64689929597a17a64cace63f445931b0b14bd26dee4941da6c62cacaba564d92e712666737,
  0x511649d7a90a272b1221dc9b1cc79245ee0f2951a291698b0bdd16504a71ee1fb2748d7a953452e7b0bd17b174aa422122da54832844e906652449b7b933266f,
  0x49d3319a9b09b20cfb939ee22ccabd24a16744c4f5393a2e4cd16c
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
private theorem m2_sub_3 : ClosedState 218 (0x12001800000000800000000000000000, 0x2000000000000000000000005ffe02a292000010000000000000000) :=
  (br 87
   (br 76
    (chk 6 3 2 2 1 10 0x10502c1f4ba7320a44a023d0c64047d52a5c829e482a343889334cf246a545694a2744da343da5df682b34a1 (by decide +kernel))
    (chk 9 4 2 2 4 18 (p512 [
  0x320234e228d0d3448c63092a20d5217a2ca4afb325011f65b450a380a754a3165213a7148446c043154a4e9b43154a63101485455ea2412b3e94e715ea560a93,
  0xa9928c7a8b2726e2b3f095468a941c5df62f41b48d224f251b142259a7b8893c935274da20cc6750cd1e51b15648f73f489b34a305264b4c6499a3345d29a0e8,
  0x3c92a715e8899eec927262c0416d3328d92969a71105d6299a2487b34e22615290929c5399aa51760a8d1121e4193e98f52cc7c1c8aa234f24b2f28a24f45968,
  0x4c72f0893157a79699ec8b8d319d17368ee1b5011de6a22eaac0450bf484b14ea314a9164898a915274699443a98a808a269c448a880b35138892afb262629ee,
  0x64852729dee125829fa2ca94c50c5369fb612088b0e4631ef85134bac94a54216192a128ab2448a948a84ebed091f4a55ec842132542d152ea421f4a1314da2f,
  0x90eaa994a91212539f61235d3b8c53f47f36a7592314bd1c463192668553157a31c1442d7a66bed060e491136319d44889a4ec04136756494a7d1c52e1848a8e,
  0x144054b050fb315925705ea0ea52b52e41d0663459d4259f688911484212163f9f753116405452d94e134597d8c53f4633ea9426df63e94f29cfb1c5161c4ee8,
  0x33e63284fe4e89525c1d06a50fb6485297a630e6fb698bd334528162f49642cc7070bd7d8c6534182312c4b98c449eebd4d83f97a26ab45694a8919a3ca5441b,
  0x4198c0c914e568594e7db4cfe3b8c912a509122d8897d9dc2d8898be29b247bc14da6345911514a32021987f6998cfa3f5152f4cd0b62599b4f0d2318965307e,
  0x1524ad847309d2447d829ee9b18a258913c92e8b19a1352a48a0c1524ab4cfa4b94e16c4aa5d1612c83a2d0b
    ]) (by decide +kernel))
   )
   (br 84
    (chk 8 3 2 1 4 18 (p512 [
  0x6c049295a2945289e18c951d80844cb4d3289011f42b4fa390de289b482655ea5c989fa8a8ba3692b14c538c2872564d9bc38871458b64388bcdca29f6291aa1,
  0xf724e734faf4956982032169a26bd335f62021c95a629a633ccd033dc3dda69f459bc28d924c92621c45b24932986541ccd44cd35ea0c455113ecd35ea344582,
  0x2a4390b10b41e4a80c84359923267e699114f94e8b14551d4b41d1729d139299b272c3155ebec538d6858ce2d93626c92a3a3594f7d0d67ba172f1368713a358,
  0x2962a1f46d8393a5343d1f41b22c5b21e1628d154bc97a64a51362da1c53a4e3a4bd152641f6423f0ca93256988859168e8fb25405ee0fb25406429f5eb4c92a,
  0x5ebdd4b16c7f26e53a9a56a8c9b9ee52a2c45461d375eccd16938c2334873ea6cbea6a4990e0a29f
    ]) (by decide +kernel))
    (chk 9 7 4 4 5 17 (p512 [
  0x4ca3939ee46889a95fa8ab2424c8b9b8dec5568b0adb274a44ca0652a0b1d455112224cc41928950fe4ea644ea946d959ac8aa223e8c21c4a520d054fa2da6a7,
  0xf51625cf722c833f893b44484e23f9fb25818649ac57ce67b0649ad067f21424c1998e6e41a8c5291300f331ed924ac9bc0ca382a2d8a1ed2711afb24c2227f2,
  0x3ed92a32f4518c93ee6e85468fb2344aa2ac9042e6e7dc944d3492205c45aca310c6939cd929b28d2ead0f67b893906632352e083389cc97428f71094152e64b,
  0x4586312a349fc929113fa2a24c6e12c3c9127514516a30f20dd461dca33f828c9537121454633f45a6d922948708b7b90e9f28c0ee1bbec8b5187f67a2ac9508,
  0x93e9134520298a4e24e2249531225019089720cd34c63a8bcde5a1054949585a22d320a2648534d169b12a42d1196a0a0c536971122268a48c55f6a51221229b,
  0x2864a6c674b87b48964de3443f08b4fd034860a69a229b10a22e0ab4a7e6e0f6d11f43f08534a7c9341848b445922495a62689214450b4dd4c4a8954f9363449,
  0x544063a2887337e3e0a8d09d688fa1f87d2628a87d2c9332510568d244cd1549d93014d87b1b493aaa3d4f8484996992264d743f19282915525014592e9b1a68,
  0xada664dbec475159e9f652c4393c14e66f10b4aa7a07d4464a7922c82299370d39ea0f2512b157d8d324e6f14593a4d0382a0c8a84f1318ea2a79255a62031d4,
  0x9f52623a92a2a42b4e22791034d98a7d89d2141ea5a5d1e44e9224590a2460705161275a6fbae81f13a3c94b0f293829157d96cb20d51d206a5a9f3d445271a2,
  0x91144892c315117210fb22e4a3ec8b84a2b6b121474e2212d10ba7d42a4c42842dfe02b092590c4422531345a638892b4ed6002398aad30e22ac1410b051d
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_4 : ClosedState 218 (0x10000012001800000000000000000000000000, 0x2000000000000000000000005ffe02a282000810000000000000000) :=
  (br 98
   (chk 9 3 2 2 6 19 (p512 [
  0x69a653c9c6994f33a795d5443dd8e3e22aa34ad1f0a18188494a8d1e4a151ab67e16c6f34c1826f498fa731254c49538a748ba84a557851b4c69a64a52855323,
  0x36a11a7310fb1fa99d858298a754a4d485b4c819fa8e906379f640e6a9f29553371264195a4154e8a88494b6129cad4e841a8ca727a5395a9dbf8aec544553d5,
  0x50d743067a47d1734d2afd2754e3ec7f40ca75688726693bec20a8b4993ab5a9c3ec95a4d1f60a8c50858e132549d4e42547354f91f42c29e0a9ab4440e72939,
  0x4ea84939099ea8a7e869c25331f7632754e29d5a34d52126378e71509d58e133d22a4a89528c579529d4989537b4c50c153f4128e9787934d269aa3e4bc49e0a,
  0xcb0aa28a84e92aaf29e0b354f9c481a661274fc2d1da5cc4828fe8f8a33ec7f34d4e568a71163fbecd321c538a724e0a20a4da4e5e439cd3e22e8aa2682a9d4a,
  0x9a0d464251710f055391356b447d895a27053ec84926274df2f47d4e5682b8e6a30af4e94e5486896c6d1469d20a6995a7346906931f68292a20a7da4c832b9b,
  0x13e4cd54579462f94eaaa9a14e41c9e7a27b2745e0e28c9d22ea7958a32068b1324fa9e3f6108d264a54cdf74913e27426ca23e87334a34829948
   ]) (by decide +kernel))
   (chk 9 3 2 2 7 16 (p512 [
  0xc30a7296a4ea56890960994929250ba40e4b05679829d50850ab49525a9924a508cd20ed196a752e27c6f2549d4943060a8a93aa109d8299a16d3e57a5e46b3,
  0xfaad1fa4f515538368c7374da84234835194e36b4446a758257a94389622441fcde48946a56890910458b3c58c95494a93d4b4fd41c9aa2a54ab4d11254555a4,
  0x2daaa2262c4b73d4ac15824e99a414a119a56c1c5095cfb1073ed5b5502dc158266cf65a24f3d256ad5442652a1455acd919a6af04dc8d3a56882d8448d55b09,
  0x1f43e91a96b352650c16d3653947051748f893936a31ee0acd2c2c129250d274b55a6999b15a3896aaaad27447c279069b27c4da5da21d51556b3646b109f554,
  0xa7422f1f4252afd1431513f4ba5a7ea3a25a7ea6a75255152aafb257234fab48289393643cf49d10525e3e84bf52a56a3a52449df6ad44e2aa722a6689720a95,
  0x4dc831264ca849f11f688689752d4c88fb453e951d450
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_5 : ClosedState 218 (0x12001800000000000000000000000000, 0x2000000000000000010000005ffe02a282000810000000000000000) :=
  (br 155
   (br 69
    (chk 9 5 2 2 6 24 (p512 [
  0x72f8998a181ab440d7a4caa4de1f61752e498fb4254ebd678429064db4c971591bdee81c1456a028294e4750542b04235a629e0a8fb148294129ca962a853e73,
  0x66518ae678f740d0ea7828bd18a475ee6087d4394630642d32b49292d8ba0245e16fb10325c8d20d7a5188d3154f054fa745091f25ea721c9e4992e0bd959f6a,
  0x2958a5e9271742c29e2e7ec75a63447109b20d4a7eb0464af4a946843a9c4dab46f304cf508bd2cc60a8c598bd2cd3b8fa3b3d05ebdca340d67252128197ac51,
  0x50c745ea428fa3a2f4b3808224a2cd244305fa5e9373d26b6119b0112a1455b25136c56490933ca70fe53982a37d867a5c5e966752026892ea51827d9bd06099,
  0x93d1a4fb4148fa5e25ef74cc96a522250a6a82a34296768b9f687538a52a4a749b140ce9b25a99a9d7a518d11a305598a725ed3234cf334b3548bd5684cb14cf,
  0xd51488d95fa4ad0b146818a340d21c89745ed960a3f5052ce9e40c67bf4ad5954f9a890c1672c115a1eea515cfe12cce2b49943837cf4cd26a3dc7f50a0b1f4d,
  0x465954f1bd0a9fc94cd0a24fd36544fd3fcf4a79ee3886f216be36cd5926882665abd4b838b24fb3451a40ca52125945d92b2542ad1a65952e3092b52d8527a5,
  0x8fc0d0944e0a33d0540c7f9592d7da9c2435f5e9462f6627b8fd4d49b9e91307d51aa7251038fa273d828d114a7d33d424c496af52eb30de133aeab27ea5ea59,
  0x4047dc852f3dcd313669a5c9325e15d3799c531fd3649a9440cfd6492f24c
    ]) (by decide +kernel))
    (br 81
     (chk 9 4 3 2 4 16 (p512 [
  0x144c21e9717978d33ec33ac4b34ea940d22fa34876290633505589664495a18afb12a3ed8a7ecf466ac4a91f63c92ead068c14ad6085d2546b514ad62cace69f,
  0xac63af8972782b52d415131f905314c6fb1f6d13f8319673b1fc9b0c94da4a688fd478f85f0c2919a63352d7d9267f47d2b8b93b4fd4b1fcfb438d12c4b318b0,
  0x9e30451d624ca229b8f89b18256a54a90637d8c099b09486575715a45d534b979cc5156267a4a41449d42b11a499598934a891cacfb628752b5929d14bbb868c,
  0x96892b3d13314fd40c22b2458c5d424943f90e66b25f6ad20630454b2481ac6562c4994d86349df625a60913a5aaf2b40c54a0717b784b55a60967a5c9c64c4d,
  0xd2a2644ca34c9608d158c144387da0a59906d158b34468935486321ca92127b9532f0a925c7d32c524a4685999a4acf484cd4918521b8bab2c95921272ce12b1,
  0xc92544a94267992c113233
     ]) (by decide +kernel))
     (br 89
      (chk 8 4 3 2 5 15 (p512 [
  0x347c244e21c4833dd9f253429ec048f8562f4ae4063a9b17a2f60289828571137b92f1d0ae3fc14fd30542405253dc41b04cd24e25903959522c53697286469d,
  0xacc94ff4f0fec925e4f4b1922c4c90b13f8b68b95c990f764982fd568cf24cb13252a21c2b4fd40ebe7f264795290945cfd2963aa117a266162564aa7d2f8491,
  0x3f8de81922589139ccf52b05256858633fa3e0de4cd7d1f060cf6c6688b658933050ff239386f2c51f81a5c184fe7b91d0ff038292e09792c15171bcc9978950,
  0x2b9fa4d4fd56a63031099ea629a842cfe5792c9c8fa4a16266c0d573de1640e76831265385393327379061a258a94911322649b5ea164a2c491282899e8b1244,
  0x24289cad0b4c4
      ]) (by decide +kernel))
      (br 79
       (chk 8 4 2 2 5 19 (p512 [
  0x148d95c5c8bc8495c75a62f44b8c53fa4c628532b64b0b0959698b177d884bec6b1219d9f63ee2e9334c84a2f2b918c5294b11f453202588fa294a744a0e0a9d,
  0x446d3f92710a4aa6c6b1410c25140d11699432b538a11ac35a4d5a6680e9362db4c7b90ea120d52c50fa1ad0b4192d2647d0a5264535ec942c45e94c89858bd3,
  0x4aa4a8e90a82a0d7ab11a615475968938e9faa91257d962508fb25a7db04cf2c435a5d26ad12e26c8340e0a41495968975895acd183264954bda6468930d6469,
  0x95829fa8e91a933790b24d2e266a4c9cfd5dd1d1fa8eb4cf242c6f445231a7211ac4690a3fa070512a9714b42da27941af4499050f24d92a254d11f65ad325c,
  0x12669a542149128a420547e87f968f52a49485344fa222d348d054682c67f23503829f6c1
       ]) (by decide +kernel))
       (br 78
        (chk 8 3 1 1 3 14 (p512 [
  0x5113053ec90a12c93787ba5e82af51a1fccf438a9c7d1d203055287dc5c8ea2ec1698bd0f71c4c1378a5242bd3063e9b1173fbec4bb3c6299340e767d9ad06a7,
  0x758aa90fa216d1404fd1a258c946887d346023463e1fdf6c10fb3457a854da9489897609fa0c4b1192fd216255932510ec51631d4dab4678fe3f48a979f648d2,
  0xfe3887511a82af4c90bd96a3a92a0a713053642c9b69ac426c69c948e907015e92f0fb1f4
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 19 (p512 [
  0xbc993c9037b84bbf51d3151aad24249d921f7678886334e5e18d4742d118f864ab4bd604d325cf740c4b9f682b44fe24b05445332469734e3ab119258a853673,
  0x8a6f2ce958c9819a65707d60922630cf6098a9320625dee0ff03446428f90b9788199cf734d8aa90fe12b2740c4a99a6f648fd0de9799f094b864a7b27968649,
  0x5610668a3e9712ecf14e49c14cd58862a4c2658afb2c5421ee898fb4c92d4bcf75e8fb58a9c44b3d521f631b3d4f45d031fd5a2640fac11327ba067f5e8bd325,
  0x33d4e4fc9b26681a9c33d0b47c7f26d7a66ac4698d153962c14b90325c92ac4c53dc62aa296a9cd354a0c24d7a4a9822f41fe4e69cf493a25f61fc5e9a6a7a4e,
  0xeb1cbc439533f31e1bd3381c7c69a0a3dd521f71147cbd369fd36c5026a068f872c11054aa6238ac5364951f20621cec306061826f1fcda698c69b1a64b1a6fb,
  0xe8970ce75af8ae950975e92558aa46786f5e963608bd699b4fe234d32a456a0297a5c88cc44b91a828a14159e66ac63a9b0266132f0d67d9fda62a45493c34de,
  0x1ef70fe5e1334baf4828aec110e4ab2414b5f338c62d90e2f4cd4b8fc44b3e3e1525295a9715a809424b4fa4050ec10c133b24de1447519a198ac5895c6499a7,
  0x25684a5e5a64ab44ce567d8cea7a06a729454b4d7a0d397a9d629307e0b7bed7a60ddd2e2b8b13050e2847b8cd17a60cb62250a0a162ad25a6a976789194269b,
  0xc90892142e90a4498d7a970f73fa66538
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 78
    (br 146
     (chk 9 5 3 3 5 19 (p512 [
  0xf19289a0690a9c5e9faa92ce822cc6893690a160f64cb452e649f64c475484653ece2bd96845d2ad3324fb15f84a6ca926268a2e7da8264b144253968c764745,
  0x454ab122e81a3a4d82c60e9b2bce22bc3d1952a1696894468a02790d7c1d0345efb3162858457c2e02c53f59220e8ba13611a55a4e262af5f6242d317a1458aa,
  0xac8fb8bd4e5a1e6463ec41e8e9b27ca31034d9469390b13699c9c97b08cf4ab244bacd235683692a3ac9d43322b78391e4953e8b2c92f44aa460a54d0548e3a3,
  0x64e81a6a40d0950851a0a426f0f72267724d42909228367871404fd344a533c68a844a8e28084daf52e5ad43539689ab4646b313658662329227d92a4249128e,
  0x9012a44aaf6420ba95325225842792a62c5348cde4c5213c96141af4e210541a26751f4828b23ed84a931542af09b25e021e521389011c50341884c4c7524c4e,
  0x7e71909617ba6c4da5c809137d92e8ea9d7a67825b31289429b0d23edbc4dd8464942c556aa454d8a31662314bd4cc628f27b0f264a8c314c93d89f51dbc9980,
  0x247b8e32d1ef233ec388809a4713d90a919097da6c3f52e7da2cbc9f64c4c94cd03426c2835e828b249f33d5aa70a7648e2288f713e51a0885508fb584831a62,
  0x5290684c1452a6284a42fb1f669c8ec29f13e26c3ed462e92ea1216818818c45d51a2c9564ab43c942288533454a45d32116d31f682d853e0e26f25d0112a4bb,
  0x7d86268a6c68a821bcfb24d2a24ca5181938e31740d014841e6b2
     ]) (by decide +kernel))
     (br 154
      (chk 8 3 2 2 4 16 (p512 [
  0x28294224cfd3043b9263f50542506af212425fa46a8cb0a0aa7649663349ec1456bed321b44e55e53a85010fb53a0a99628992424cabcd125c41916a72cd4b13,
  0x34134a56295a25656334fd989bc992632185901415330c982a9c998fa3a0e29f2a27dcf46498b3184abc2459e26602668d1131849326890196a7d2e41542b321,
  0x1f62a4223efd3ed5a405234b63aa71924c9a24851d48c3292740d8a68a471f1a32b60912a526227ca5264809431d48c26d0b64c7d8aa90c54f4a193a8a908c53,
  0xfd3152106580a5699246d123a91c244ba4642c513f5924249b27d8aad099b591f345fa2de91c2481a0a6889f09b37e04d3
      ]) (by decide +kernel))
      (br 142
       (chk 7 4 2 2 5 15 (p512 [
  0xa2bd5f4b4b198b4c4ae0e515099690516f8291a69af4a919aaf0a782ace02203054495a4b6629709ca1253c159ea127a3453dad8d14f468a7aa7958c54862723,
  0xe84597a4dc044ccf6a6c51533360290a246893657a861525ea7c9b17aaf1324ccde49d6c2a4ba49d0e0225e609c462af228d07a9a8ad19584ee0b0107968cae7,
  0x29c459348d1c446893a9c9ba9af438b34838bd27e0229c8d9
       ]) (by decide +kernel))
       (br 145
        (chk 7 7 4 4 4 12 (p512 [
  0x590cf49889560a12225174253226c4d95e59a247d992950d198a7a4f6b627d2a3253d3448d8bcb415efb505124ac859a1a6a7324af3358a2447d585512c60b45,
  0x29cc28fa4ac9c4ad4e7db1456df653c85092842862e838a19ee3ec04a10a73ee0258a955982893a0f01314b1668a
        ]) (by decide +kernel))
        (chk 9 6 3 3 5 18 (p512 [
  0x31f67e93d4060aa7468ad3f495a4c7320d0515a20b093ed062b526af0c14060aa710b3f57a58acd2e414c50f6b0a0c45a0a9ea8c28e5645a9c93b3c84ac54313,
  0xc8628fa316123f62eaf1fa62a8c245faa715e1fe7a62bec2547d099518993f8e3013164f054181de0a52992890fb4259a7ea0a831066896264a8c18a835799e9,
  0x95f2f62cf5f61823246f4a89ca45133d14e272bd314a73799301828649f6891b437a2ea721c254b0becc957a4c7ea02b31fa98a4232482b14712d945325f6a33,
  0x4e53685cb6023e9faa54b8fd25a1f4919e98b050a382a544d91acf2c5431f1223f49e8faaf4990e458fd1fa6286e305165b5195f5389333ca30af3f99ea1851,
  0x941b14488134de41af6021324fc9d8b4127a458579bc7d27e82202629bd4e958285995e24f59a087953c0454cfd9690129e0a4055342eea9508917a53c060a85,
  0x8b222c4af64a8296cf59a17a9f28c26566518f35d2bc3ca9e0a2bd4212b3d56c84183014c65a7e93d62a822f4c54a826ebb3b4bd3f25e9f96353ea72d2df3d15,
  0xa54489ea6327095b453f4c53ed33252abd968a329d4252d3931460922c910aa17ec5c1e418a95125bd4b1e52a19445ca5576629fb254114a4a945296032d15e5,
  0x33d4251da3619e8b33ec5e9925096295136d109598d4e5b09064abc9f2cd3340e623456b3250927257e6281a6684b367a3ec4a967450559391b3d34469869952,
  0x85292669932af2f69f05809a3392cb2d0c925a14aaf7d933456698a2f5fb310a18295a9881a53e588c53f6da955fca38fd415927da9c1929529e568390529c95,
  0x5160250d8414b91828a0
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 88
     (chk 6 5 2 2 5 10 (p512 [
  0xa2f6bd4551341c53a9e84cf60a9521248e3a98a2627d056699e13ecd22e66cc44ca9a66cae5ad11a2b483aa7c933c92a32898dad553465a1d47906132a552f25,
  0xd344e9242d1755493a96aacc65
     ]) (by decide +kernel))
     (chk 9 6 3 3 5 19 (p512 [
  0x9a9b27cde831fc2f51d69851c0d2744ea3236284d906cd25424cc64f9c44697a990633258a5d1927d8712651641c4c89a5afd19234c83174e244d8a4ac955ea9,
  0x833faf5120ba26d2b4cb144f897c9d7afb0ba2472b3ed7b0542a9c7e8ea428649c451eaac0c8513928649a64d97a3247e4fcbc4d94e4ac9f2189b289126f1a61,
  0x4593355d4349df6bd132fd084a068aa6caf9fcfd5ea5c4c99249e267d93d53e0212ea4a472b3ed7a4f50157c152a3249f4884589748e563f6624f5317d8649ec,
  0x3a88d12b68bf475488fb3f4fa5553327cfb3247d99244b1444bf427a4da34fd4a99b0557a8c4b87ea5cca44e0a0ca9b12c6b27a5ebed8a27a4f9f42ed348a8fe,
  0xed308d4a8ee0e269a557a890d34ac950105e99b3d4a92d5049592a027d4cabc9a89333c4fa0c9b4689f093a7d2f9ebed8a4ac4ae0a95315fa1fa828ca9520e83,
  0xf4cf4a88bb24fb8987d7e901829c51a1fa108be2689b42d06bd1dc1fb1326d7a7b0955e830a2267a5501468bd3d893629c5120de1bd2166becfd27b05043138f,
  0x84ba10549af41f57ad325ce22f49f2932b41d1311544cfd2f22da9b3f4b73d3158288a543085d4a993310fb24d8231515649054fc041e4f73358a314bd8a831a,
  0x699f6990fc7da14169ed2a34d8a1f7254b4e33112d42d7a4f60a14996af49f4b84b15c9328290cac84a429ec9442c8230cc4591f6cf33883314550831bd7a629,
  0x25d3309969c9df61a27d9a6a0a429596853cb697b4cfb91c9445cee93a222545d485117d834c2d689329524a7d3c81858295444c54690548506710fb3b936358,
  0x126d341482ae290cf445cde49d1d2da9ad11a2c514f6883de9295314b690c8c45d2f485a64b885a9e4ca54c593bec688ba456829092788891
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 83
   (br 146
    (br 79
     (br 144
      (chk 8 3 2 2 4 14 (p512 [
  0x55086a97d38c256a54c1c2cd1f41d6a1ab635d62a20eb58487d9a2b588854a4e7d82ae43c9a66a88146cc33560a1ab275a9722e45cad60e46c8141ccb2e61e9b,
  0x24f9939313ecd51a27732e1f090fe8c905978394d45ac04b3464cb8b9354ed4332c65b4e3e285052c71734c80c7e4e49cd518e42996fb87a948c8813f8e224f0,
  0x3e4b7a5e3792745e026887f10d010df2d1f31b8f8d187af44cb54308899b9312
      ]) (by decide +kernel))
      m0_sub_0
     )
     (br 87
      m0_sub_1
      m0_sub_2
     )
    )
    (br 142
     (br 90
      (chk 9 5 3 3 5 19 (p512 [
  0xb10545bfc96c7c399fed108c92e0eb35e85450159d2446e02f90ff80cd47fa37111422f5fe286bb21528c52e48b1f28aa5a5ec7c909a2ff55937514ab3e62f13,
  0x7a2ee7f2369e5a66e59c858cc040f9a65c8d34692f075293325cb341ca0a5a26643a5b4134d16b38ff505431514af98fc5c4051b4d50f599232e70743e421368,
  0xd234d414d4b4ab32f15942549a5a834332c9b89bcf5196a97ab307b2ad727fa5cf9808b9077211ac7f91e44a1ca592e7b080955027f83e9ba7c7faf60e04fd0e,
  0x5a25ec155640d1517a214d530846a14d53dc043097a4060707528828fe46aac5599683a949b28df210f7caaca51a33d4d47f8faa388c7c6a92e7f9120f4cba6a,
  0x69acf47fa8e231907b22b35598bab45332a50312f3452d40e462e50359c0482a7a18a9b9aa0e4b567154f83ec04414a380a6d7a40cba9aa287239792f0107f5d,
  0x28197a4dca4a069f35646212b340d055754a0f2bd2a69aa469f10725da3274e49acb49ea4f031aaa37f8ff294bd4d61e54d3515aa98fa7914f5be0e559fe43ea,
  0x222aa6c26ea5c9c50dce42ff4f825f2140cfb013457a13646c84b33e503069a2c9f3e966b90bd11b2140ef6969f2891292e56669929819f2a152c1c345055ae9,
  0xd12a4bd4d56391ad3370874794b9794b4f4a58c3011027fa1c7b9089ba5282b447d4f46a81f9ba470111a91846c8503808798a92134622b91a2819f290c245ca,
  0xd51232a4bd9a9a34f0
      ]) (by decide +kernel))
      m0_sub_3
     )
     (br 137
      m0_sub_4
      m0_sub_5
     )
    )
   )
   (br 87
    (br 139
     (br 71
      (chk 9 4 2 2 6 18 (p512 [
  0x55924bbf566314b31aa5e967093f4849fa5ea5d2a48448a54791012a51a87b555a0a1a25561f49330d0ec525c792c46297a3aa34839fa5e966951227eab62319,
  0xcc49d42659662e52a27b152a49546bf4a9af44aaa692859a1c934cab5f70f10262a4e1f483b148184854a26892c458a5dfa354fd4057a354bd1135e9ab090873,
  0x8aa4afb324659728b13d8999ac50b91b9523a9f28d13d53df67ca5497a7a44d8a32cc592cb5fa07f3f5f68b56a845899a4c8c52a5aa494b944432cb98aa54f92,
  0xa3459972710cbad92f93bf5f69720e80a4a8ea6a1f6649c4265070ca4aa05f665a344c912839fe2a115406671f44d0910944cbac90ab8a8ea64cb58a16346c89,
  0xeb17dae4858449e495468ca585fa928f91fc80c2c548873f4e62e9948a91283a3532ad0ee7e866a24954965a1925720239599563557242d5a166bd029af55a65,
  0xe92a657e841224b13f4c965bec2346e28833cbc271013e45d4e48999d047ecb63e49d393f444952c9212ad8cb2d89aac4490142484cc4898988b8f915334b0a0,
  0x52afc4cb6932be0bd2dd3c8924e264bd4319a84d2e0e26602b31aa628c53f69e21c81226928fad548845c05254cb2c24e714d413fa2c2e2a889e4655e85d3345,
  0x1071fa84c4c8710e80a3e41e26a922a20f4b4f47ca
      ]) (by decide +kernel))
      m0_sub_6
     )
     (br 140
      m0_sub_7
      m0_sub_8
     )
    )
    (br 140
     (br 144
      m0_sub_9
      m0_sub_10
     )
     (br 137
      m0_sub_11
      m0_sub_12
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_1 : ClosedState 218 (rootR_1, rootB_1) :=
  (br 70
   (br 71
    (br 63
     (chk 8 4 2 2 5 15 (p512 [
  0x52d63a12c7b5793766996474692948da3e5784aa95157fcbc17c4c2bc9516892cd62a045194a9b862a2a4aad4bda59271eccb6788fa2f195386b26f1f4855703,
  0x9c5594e3c94697688972fa5e96a52c9c90abc52a431b4ac5c6897a17ad72425e9a31f17a68bfe9209e68af4da25d7d17a119a2456365f1262e22aa735c889faa,
  0x4ca129c96993a5c62a3b1b286d37f92746c4853782a5ea78f8359f6a567b443d857cec4145529c84bd539ae19aa51e499688af3ba548c9126b96a4c853aad194,
  0x13c13c651acd244a9c2f8da4cb142254e2c98b111464150b318ee2ad373ec
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 17 (p512 [
  0x51a2cd9b8c53446f444bd27c35e0e52ad462a84444d65187b41da2224cb4fc653a26c33935456423c8794ec6412ccb2e946b507934cf685a5465a3e33aad2f03,
  0xb9848fb57a16954bc5c18b2b46d4e558a741d9b0974b2ad4666890c1c5197a9ea2ad707183b144541f6ba0f1719e838d31bdae8732d6a354629aaa30c58394ab,
  0x4aabc83ad4334bd2d55f212362bc5d4aa1c5092ac90956496a5590e83a8e2a29ca302fbfe42899214245d53996354f25199a810a566a3e538f251a0ed1146538,
  0xd652f4cd908bd3f612d11a6849af0b4aa5c528a72de83a54628a13154a83912810f2cb578a11e429df664abc7d99257a7452ad63613e89344629aea541d4617a,
  0x99a4ac6319e6ba8c415ae415fe4f132793f42754acd25a34cf707132669d5a21feab324319ec578dafb14a8396ab905e9b96ad723293a3e668b929ccd3c9a61c,
  0x495a0e3890212c7b3ec7dcad4e669214445f0a7238ee29e42a505ec9cff1790e256a790c5453c1d2aaf2562e66a8884544a9ec9c5ca2305173211aeff278fb51,
  0x5502a319e1a2d711c7f9af151a635cd685b3c4ce6e0be9dcad4e6bc1d461a2a72e4d741c2f8d141e5655a8ccd1ccf209f27972d3368d71fe6bc545c9af075aa5,
  0xcf5e866a9452cccc56880faa568b5d1f2f499a3e5ebfc689128aa9e3a314d3262239a48894769a321acded1216358de9f8390720e5299ad126ca135c68a7c4fc,
  0x34d41e0a7eb44b53c8d135d272f427c6eff17268c1d3ad31a22249f334f25e8cf484bd5a898bfca70f29394e33b4435ce633a7d3b1b09d294c59aa4229c62c54,
  0xc535cd6859f6454a50d70784a7c839074c53e5ea746b871225155e90290811
     ]) (by decide +kernel))
    )
    (br 83
     (br 129
      (chk 7 3 2 2 5 12 (p512 [
  0x72ef4b8c9214bd2e9d1314658b370de51848c54b94c5fa4c498bf5074ea6e52a845065e4f84c66ac52f62e7e8fd26a4aa43194dd418f91f34d2152ca14662aab,
  0x534cc92668e95234d072458a23b4d18aa6cd48e9fa4bc454b45095628a5c559253541316331b19e8f86723e970ba918ca82b90da44a0e14ba69027ecd5924750,
  0x15123a552771
      ]) (by decide +kernel))
      m1_sub_0
     )
     (br 63
      (chk 9 5 2 2 4 19 (p512 [
  0x2185aa13f1b135484d552bdc6b9524fc5c3454a8abfc6898a3156a5f1a2cf4590525467578892d45a85f90abd9627d170f74f97b312944fa8e7bb2c60b455683,
  0xa49da947db344154a33d46650fb52a05a227c7b9ae3c902a51aeb521d8a3ec7757a546096a548c11b833334ee314a97b8f72ba9ab5cc51f7313f4909ef174e89,
  0xa5116558924c97c658bd579ae4f9b58a77132168b227d1b40c5ea0673448a928cca116a927cbd3b8771947e97b3d1ff138b8fd054bd408994244c97aa32244ba,
  0x25cab368fd05f829cd323dca52043594a409529f11b52a2dae35cff204112a97baac8b6589f242cd5791710c668f2af35c2e8f22ad054acd7a88af27d9a10d16,
  0xc35ccf518cf4fb4481b2caf399036a8af16a35caf5e8d545c558a11d54995490e61cd113fe0a1eb441cd3e45b14d5529f4549564b8c18f88b2ae263fd1333e3a,
  0xd4f85296a2ec748da3f1522acb34465b36062f4528b58ea265eb5ccd8b8ab6aa244593e328654de06454fd8b85ea8c97305a21124cc14b56584ca7ca33f451c5,
  0x3049d4a5ab5e969799a27d0e7bc5c2f5520e6a926481274bd1f6a56899619e65a5caf9589a8972a53a2f49240b5ca8a76cb0d7a294afb0d74ee0a52c546892ec,
  0x5e98c939ee5e9a29f1a297a2d2b1164f937a599697a570
      ]) (by decide +kernel))
      m1_sub_1
     )
    )
   )
   (br 155
    (br 154
     (br 150
      (chk 8 6 3 3 4 19 (p512 [
  0x5a689749c3de4e898747b8cf93a5566614a7345212267b8f7449a2518ab12e55994014a91d44e42a5aaaf4465117b85eadea352c8fa6a4e07e516b6a6bdd66c5,
  0xc9f28da23ed0564c54b2651a0b850e695538d747c49d131cc8ea4f4b6be159311347e4e50e128ea9d8228cf747c7b92fa99f688b5eb63dc7b91153a166ba3e9,
  0x9124e4b8e631c8b2a4caa54ec149388b27d9e27eb64ad665ad135563a0cf549824fb5cb31f659c9d4a35cfb50c7d9cc6b9672784ad4a992a54c9f1cf0a25cf75,
  0x86f3dcd744d2e7f26c90a26a942d1f1ee305aea319e85a2260967271613068a9da3e95a1623cc78897113447a0d5f93a7d4a2acb329a329f2a724e196a249e22,
  0x3912e598d73fd57110a1639f3431cc7c8c749d9ea70d750b046495234642b88a923cba2694d2a511304a14893b3fd114ad130e67b
      ]) (by decide +kernel))
      m1_sub_2
     )
     (br 158
      m1_sub_3
      m1_sub_4
     )
    )
    (br 150
     (br 154
      m1_sub_5
      m1_sub_6
     )
     (br 71
      m1_sub_7
      m1_sub_8
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_2 : ClosedState 218 (rootR_2, rootB_2) :=
  (br 85
   (br 86
    (br 69
     (chk 8 4 3 2 5 16 (p512 [
  0x112138c96224942b8572f91f3750449bec62cae26444a518a8525d1b3f064b150b3ee661f649a6a719f8c5518bd52d134691753c5ed04cd2cd4bb08a0b165315,
  0xc91744c934468227df67b9112228528250bf43363e7164a8c324914b4d12f49392a4247c389facd52c3f5256494a49a162e132c525464897278c5224be3153e7,
  0x3e25d1e8fc2c9e99a4793e334c94f69e4dd2b5063e1c642474a8a4299c7c62c95ef1113e2987ea628ea5a4f5be3e57d1f95c5c2d71f23c8f91ec97bc4c3f4e23,
  0x3452d17a648f713cd1628c92ccd138c9521266494973dc7bb14b3379252f5
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 17 (p512 [
  0x4c8f48d4188b15a210927b149992544e5e479dc38a54616128aa7df611348d2547cbe1e51ec513347d8a9392f47c892f8c52251e772543ec495a32362a7e2ea3,
  0x284d0ea8a9c48511a7e8fd898fd8489b3f62abd2aa9286ec94bcfc44c5f6499a58862c453e468a0a4d2d18a66cfcb10e2952284f8e64952b2364624c39a1e262,
  0x4f52f5ec9458892a457af72221bc9312e4ab2a2a455227319a424fd9e859b169792917a4b264f2d18a556564aa6a24e4f24e264b49d1b4914c862c449348d2d9,
  0xa6b092659a4448f5e8af93e9acacfb48d2f02793f33979ef250fb97a569b99a94a3f0b1924dd237bc445063ea5c552e4d45ec2d1d0d15997b111f694c543f50b,
  0xa68a743ca444bcd147ce6238bd4fa5c4fa127ea164449d62966f793c94a099248ac29491f2827dac72752c7e91a3ed9b614a49392f48cc923e8649c252f15098,
  0xbc45170cd7b9a24d4934b97b099bc74444a14292b42c9f5e96622688b16464251d27b370f27e827cbc8f47d93332127ea16f74b84a9426f47c3798a9f0da4f92,
  0x267128612539092264f4e92249c979095064e7bb349989348e128f94ec94b913246f750c3b89e25c93254de1bcbec939cd431532539a28492152c266bd334997,
  0xca445274bd049b98b291fa4bd2b848a8c7d212272b9b8cd9187bb14505fa62c4d179392b0f747c4d2348517a584bd8b2712a7e8628a31f7bc451799cf4958892,
  0x4793e97a3e2844eb16da29713446ab312
     ]) (by decide +kernel))
    )
    (br 66
     (br 68
      (chk 8 4 2 2 6 17 (p512 [
  0x4a2e02254a30e669d04a14758a4f54952d55504d37e8d31aca35292759c5422ca37d9fa4052150c973f49fbec3792f23d27411faa8a430910b34e029ea2d7b05,
  0xf4dac50a98ea944cc89a4f4134e624c44f8ee69a57111ee5268269a5e478954c86b13c41d04d3329bc47a4d8a45d1122f13649313153d266c98fbf434e7a1a45,
  0x4f3709d9aa168b8bd889311a48342450a743d09f288e33513e54a4e09988bdd272866f1d3789d1c51d3b9114c498a271d478712842def734e22212898a48250c,
  0x4cc8b50eaa3ca
      ]) (by decide +kernel))
      m2_sub_0
     )
     (br 143
      m2_sub_1
      m2_sub_2
     )
    )
   )
   (br 64
    (br 82
     (chk 8 4 2 2 4 21 (p512 [
  0x990562a250614e4491ec5304628fa1e58244bed1620e9591e53aa3050f67969abc0ab030de4fa0da2b30fa8e847c549ba4669843ca62a48cfb20cd393a9d8aa1,
  0x8d033d89b27d06cd0fb23d8aa90fb23d050c282b051a09a53a2e7da3479018b118aa34797da46cd25cb10774151ac13d811f3342df6cd4947d0ce3ee0a3cb149,
  0x99a464c9060db053ed154754e7962850da22cc144f89eb460a44d298aa34229322660a1663e89bf52a4dc29c87699a265246629fa4a4c58aa34fac109b44d464,
  0x24682c9c91cce3a3f48d27d0714e839074ac369162519cde26d1a585134186f29c8344d2b9bc148a88d20a8a984d6fb09b9b8ca27a9ca96f713727a18878bc8c,
  0x3d9015851a2748741c14114fe8293ad30fe4f93349cc2fb0831ee0a45961275a67d9e420c6d4692740c9bc7d139ea6a4e523
     ]) (by decide +kernel))
     (br 88
      (chk 7 4 2 1 4 14 (p512 [
  0x34e87125c7f22a81a84339ee2a8fe954690929d821ecc124e95494849929ea750b0512b4253749e3a1b4839490a49c4ba4ea327c13d2e4fa6e467d8853ee7acd,
  0x688a4d35252bcd13e9030f684a0c97244284aa0eb2492a068490964cf4d
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 20 (p512 [
  0x1a843790e50bed3e1017baaaa5c74871f44e99a334a232bed32474478fa338ba1a65d4fb1464866a7d8b150898aa345858a50961494fafd578c922a91b3566a9,
  0x393786f1e481d85519e889404714953e4cc148987720e06429271fe7aa14eacc45e5644e4a91a0680a6a26a8b8f9018a87ea1c7d4d8a0cac94835137279b91d9,
  0x2bc4f9bd82585330510124a721e4de3eb3484a2aa294e1bd09669093353e974a901084b24c19e837a12c966a54a292266992325531930947542fd4281e8ee26c,
  0xa8b3688bcdd3e41ac8398f6793dc9f2763a0e273089a0e73628550ce398ba4bc14849253ebf53a4548d47b249957a841747d0facf829920fa3c85d1f5927e95f,
  0xd28d93254eabc27a794a8438ca4189a155fb051f4852751d6089d23ab6a232b0790f2309346527a95a763b0527a99bec378d34e906329f58a9911744cd31ec22,
  0xeca32486b0109a93d8a668fd3150182a240c5809243518afd3d9f437a7a4a8f7254829fa7b9ec5d62a7c9a99a4ab3c4189307962a7a90a124f4c57e9ec539065,
  0xacd14e7db059e11a11afb1c52a7bb1505334669073ec7dd553f62889182ad8bd219ea4b231f6475278299a3146f34ccf3352a48ca53e107054d57916462a2e1,
  0x4591199bed3ec50a6a0e0a0ae2e9068389348d3f0508327c9319e2b926a71860a3f62b3d5252a3ea8c8993622b011ee9ea2ac53f51a929824888089b20d2a94a,
  0x20c670742f26c8fa267b4e84ecac4126d2a4dc4ac7c8d45448da71727a413f87b92a4ecac8b049cac9b6988b828fe8d136254f66f20a358f64da0c1cc4d9fe4e,
  0x9d11f44c5d82823e69a463b939ee678af054567aa4a544d51544d16
      ]) (by decide +kernel))
     )
    )
    (br 71
     (br 88
      (chk 8 3 2 2 4 16 (p512 [
  0x4c6333e4aad2f5f6294bd8288ec15a2146fb4c4ad46849ccf56c948d2951d50885a0efb1927bc248294ad10c94755a52a844699a714b8949925ec9494a862a9b,
  0x8c8d538a11f6a733cfe24ca7818208fb2e89665324569a250896751a2950c66695b1109d50abc7ba0641496a0b250cb09192f740e567da9d2e7b05b0e6635685,
  0x971a2cd295f66483e90349af4c924a8589f4994ad1828c950818df624caf8291abd3252a33492d85451619f8c7138aa0c7b99a0fa710c68ab24cd578fb4459e1,
  0x6692d4dd0507d66cec689ac66becc68d24aa913a1e55e18c772a5152bd9a2c23bab5152559245542344a72bc53a34650ee4ab247db360a930c6388af19531344,
  0xe69c8facd4144b4c9928a2cb4c9668fb3254a4b4c98a8cf324a182c9c2e82f8e32d0ed05
      ]) (by decide +kernel))
      m2_sub_3
     )
     (br 148
      m2_sub_4
      m2_sub_5
     )
    )
   )
  )

private theorem solve_leaf : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H2 := by
  intro c hc108 hc121 hc217 hgap hdisj
  by_contra hno
  rcases hdisj with ⟨hm0_b91, hm0_r93, hm0_b122⟩ | ⟨hm1_b91, hm1_b93, hm1_r97, hm1_b122, hm1_r128⟩ | ⟨hm2_b91, hm2_b93, hm2_b97, hm2_b99, hm2_b101, hm2_r107, hm2_b122, hm2_r124⟩
  · apply main_closed_0 c hno
    · intro x hx hbx
      rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr93
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr93; subst xr93; exact hm0_r93
    · intro x hx hbx
      rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb122
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm0_b91
      · dsimp only at xb122; subst xb122; exact hm0_b122
  · apply main_closed_1 c hno
    · intro x hx hbx
      rcases init_r_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr97 | xr128
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr97; subst xr97; exact hm1_r97
      · dsimp only at xr128; subst xr128; exact hm1_r128
    · intro x hx hbx
      rcases init_b_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb122
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm1_b91
      · dsimp only at xb93; subst xb93; exact hm1_b93
      · dsimp only at xb122; subst xb122; exact hm1_b122
  · apply main_closed_2 c hno
    · intro x hx hbx
      rcases init_r_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr107 | xr124
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr107; subst xr107; exact hm2_r107
      · dsimp only at xr124; subst xr124; exact hm2_r124
    · intro x hx hbx
      rcases init_b_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb99 | xb101 | xb122
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm2_b91
      · dsimp only at xb93; subst xb93; exact hm2_b93
      · dsimp only at xb97; subst xb97; exact hm2_b97
      · dsimp only at xb99; subst xb99; exact hm2_b99
      · dsimp only at xb101; subst xb101; exact hm2_b101
      · dsimp only at xb122; subst xb122; exact hm2_b122

end OMA.W315_121_R2_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H2 := OMA.W315_121_R2_H3_R1_H2.solve_leaf
