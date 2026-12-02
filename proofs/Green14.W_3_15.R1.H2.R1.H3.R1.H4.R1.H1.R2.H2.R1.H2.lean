import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1

/-!
# Proof of `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H2.R1.H2`

Credit: @Goodideax. Builds on reduction `R2` by @Egor-971 (@Genbox, @minimumnz)
and the 512-bit-lane SIMD `reject3` propagation framework from
`proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_R2_H2_R1_H2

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

private def rootR_0 : Nat := 0x2001000000000000000000000000000
private def rootB_0 : Nat := 0x2000000000000000000000001ffe82a280000000000000000000000
private def rootR_1 : Nat := 0x6001002000000000000000000000000
private def rootB_1 : Nat := 0x2000000000000000000000001ffe000280000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 121 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 99 ∨ x.val = 101 ∨ x.val = 107 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_1 : ∀ x : Fin 218, Bit rootR_1 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 97 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_1 : ∀ x : Fin 218, Bit rootB_1 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem m0_sub_0 : ClosedState 218 (0x800000002001080020000000000000000000000, 0x2000000000000000000100001ffe82a280000000000000000000000) :=
  (br 147
   (br 81
    (chk 9 5 3 3 5 19 (p512 [
  0xfd6ad5808c989c8c5aa0a2d45a89b5ccfe4ac160e192cd26c26ec666aa25267ed527a3f92b1b246023e42b93a270d69aa467f8e8568d64ed54b53450141612a1,
  0xa28310e164de6886f2d4c616b073ea046696b1b066d64a547c74439363eb5443922a7808a54f4204833e94e5296b014ac1447676292b5cfc4fa0a2e9228108d9,
  0x3d21cb529c20cb57ca567d14e89928488fe41af4a92d4419075956a7e9f4a5a524daa246d4b3fb0ea517a5a90e4894b45688b525a4dac6a58b6958f307296245,
  0xe168da1c60da2449711fe5632a948f091f28492d1550992892be5219e89b21c8fa774129c594894d99b1b0fd4d99a334fda28d28116a7bc248492534a9602c91,
  0xc53d24572663612d528fe66a3cd58ec0446d9a3364a41d2520ecd27f13968909f20b1252e93a96ddca78ec4453a56b887f476021fc2ddf511838691c5131fc12,
  0x44cd14746a90e4fcd527a6aa4a556691f25b0b4d54a4a
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 17 (p512 [
  0xa846eca3ea6c639296a2b4a18494352c05927f2ae425119d8a99419da4b634d8439624093b0b4eda220a9d204a113a9320e4f8dc3353d27a66be51183cecb70f,
  0x3ecd2942d8d70915d529222967b0548c2ba843e51d3e89d215420930ed0b47a9450a460ad120b014183e64a88a5a5553d82d8c4b5257ca230b0564dcac4459a9,
  0x1b8a6274494d8cd2da0268a845469685a7a809a22941b1ac9b9592b1f4cd13af942482a94354ada0a5701345421e48ea2680cb49d5ad7420aa14ed0b83ca4de1,
  0x5a843c14b50b52da4d2329440a462054b0923a94962475252c5f216b0542b442489da469ad05aa52896a124940c05422162d9f45e96a23b01345522573d4ec14,
  0x4809a23d334fa8488da7c2da464169acd3444a4b6404d19d90107e168d88091d5d95a94444fa4f94a2374d1648e94c2424cfa3188e1663620a7d3365652e1713,
  0x7ce24051331cac4751e2b9014fc6cb6b504396a0a4144f10e47c6e02c90ad474cd83a268090b958929663616a4cdc44744918e0e09e029f0ad80a265f2da8450,
  0x244fd2964da02346567d4242da9e85885c1d2ba5a0c85883a1c6b10e4709996a0e96165292e2669c48998cc8a029ed142ca8a23c992
    ]) (by decide +kernel))
   )
   (br 135
    (chk 9 4 3 2 5 17 (p512 [
  0x65b1312e5fa7ca12136fd484f9424ee1facbcd4a94ed4e212fd2f42f4fd9dc7c8493616b0997b0f250fb20c7f7e93929d7b316885abe50917a9b143a5c160e8b,
  0x42908ba7c9231326c38912136893c906471527d97a2749b25a814890520cfb52b443b93e27df6a5ae66a20c389aa5f2a4a49067f07920da25097313152a8c1e7,
  0xcbceefb66c8f8de3cd6d362b4932947dd45070de3c8a99ddf63360e9b142a59360e2fd355f65f3f84c9dca89f2a12962e3131029b282633b9bd521e4cd244529,
  0x4f90957ea427c8ad0e58c4894a2b3bbed07276849acb18b1aa6fd7da769b899fc05317eeefb237133c95344cde3ed264f90610a9cb446f06e1948e3f444ccda9,
  0x84319a3b26c426964b536870a923b43545f284c1e761fa6693b3519a444561fb639fa43750be831fb491924d9aa496a2a1c1c20e4a83b4662284a51f44a9123f,
  0xc688d71341c89a6c8d8fd346268390c508b5284da4189d26e3a125b18dca199a92b269b838d515a419429f13643a24216c6b509d4fe4a58e5a26d094d642cd7d,
  0x46
    ]) (by decide +kernel))
    (br 159
     (chk 8 5 3 3 5 13 (p512 [
  0x7277284914592542491285469b8090510a7920aa10fe22cb98290595909544fd92d3da226a5952c48977a0a13010b12a60abb942d110eb51fa52da2d1a8e271b,
  0x6aa6ab6a6c7fb1a17454384e4cd52d2d85bf52124a90c24af935a5c4662fb0b24396f4d89b9887f077c9a6c53c77a590591a1d161ad413f4a30f248ac2334872,
  0xc6136d52661232685a6c1aa9b66a1363a28cd445390b74ba7880c8480cb54f10a1889e6688592d13093b836a9252501908d596b3438a929193242c241aafd2a4,
  0x1215491d4b616afc1456e12a195b44a0a120fe4ad2c80cad6a9192b648859aab50b52861691c2485d04131474fec38d353858f715d4595b4547130d54d86aa6e,
  0x11f42d0921684a0492a830511648a5aa12be9a9353563eada976310926d398591f7eddc828fd515312863e7b93553d459190b2234f
     ]) (by decide +kernel))
     (br 141
      (chk 9 4 2 2 4 16 (p512 [
  0x59fa87344a751c7c7b8f754866d052d264a7426a24b5fa0f25088529547050fe7b8fab56887d1a4911aa38936872d4829faa894b2466a7c96a3f485f62d57313,
  0x8428d9ac94d8d10777d9a24163a9b548b9474cd18c7f09f5bccd84a3a5ca6e6b2b2164d8fb6689b136fb344a70f8d11129b4ec9e1facd2a49bab850692cd08b8,
  0xf23f44d9bc7e59413d9a5e9e47ea02278fe6f4585494985a42a8c041fe4b09509354947f2824864aa48a93365b0164cc41dc7f07f7d8de68c14829058091d68a,
  0x50ea913da89fa7f7dd2449536668b924a5c98ccda88849729b24a7f7d87da0a9b22282aa5a321057849728e8772ae8496458e12a705290f63a59fdf73512a378,
  0xbec4e4a2aa50b16a12a2ca6ca945d7e02cd082b45367e8f25ac745059a0aed116a91a0b418e850c2c9b3f523848fd538669dcb6a1c4493d2559aaf972fd0fd40,
  0xada8
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 15 (p512 [
  0x120268a7b132db1d2028ec843f89f0910e3ebf45aa5683a7254a02f7829054e44d94b3460a336032d1364099a41482d460e68c844296a8287f838cd80c2542a3,
  0x52f70a5d562280c765a23a871f49d24a8510a0e2408fe859a889d2e170124b07848473348726c44a563350bab9ee81129968ca48447a132d4f6964adef076490,
  0x7ca84c9858b528a9ab34b2a172d2031d95901474f94dc4c42e3a3343463a8f913a899b0108b54aa3119090b44c44e6a95a7b1115583a92f920e4850147d9b571,
  0xc9a9fb2f2dc06b76329644509b6a3a58ebe4a6a22171da491da9848841a850a30c95070b592a22b94c5a34f25a8e902808b55c94f16a66cd4fd2d884cb51d25a,
  0xab6859a22228ec1c41e8b6b45a1c40516849a220f05107404b64059a82c2466a033121680c75429b20e1019ac254249501c58a8c1d114769626c6691e1029b1f,
  0x45a9642c7f95c25311164444fc25025cc0483
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_1 : ClosedState 218 (0x8800000002001080000000000000000000000000, 0x2000000000000000000000001ffe82a2a0000000000000000000000) :=
  (br 137
   (chk 8 7 4 4 6 16 (p512 [
  0xd9fe36930ff54a564a92ba0a9e35612304b111eb516250a0424f2b52d215094142d5db3a3e957a8b3cac3f49d2f4813e91d3f6ce28662836891147482b4636a3,
  0x7af7478b553d0923ca7a12b93d4d63dcff3556724ef51ee515524aae44b9eed1958909214b6b29a91b4b66df61fa2e4c7c866a829658ed2c9b878fb1056896a7,
  0x3d4d13fcacaca3eb79522ca47224a94e6a6fb242969529cc3cb62e77714a3ed625e9fe365645ecd4a9db4255711fe6aa0c3ec69b05ab45ee16ad13d4b92852e1,
  0x64698bf4717db4442cbd2942f4fa3447fcd8fcb72b1eaac91a212971ea7f142d19583d52f050f5939ee5c952a10ad4bd4c68a462e4f51ea5cc24bca5a82b452e,
  0x4e91ef929623cff7daf44850f4247d5eae42d5ea2447d7ca847e8504b127
   ]) (by decide +kernel))
   (br 81
    (chk 8 4 2 2 5 13 (p512 [
  0xc154244417562a198b441ae4ead9361329296a5685095b0b93a66f91625a8b580c85ea20a7aa8a812a4ad2f450a745ea1642d168f6892726c8296a98b46371f,
  0x114bcb5239590b2370949c93bd5231ee26df293aa32b10e1fa8296ab1849095063b25aa84752523d452dc9c4453723b3820d6260bd42c4c159dea1fe4b092466,
  0xa116aad16b291822d4c15094b5655b0913395c75f249c309a68f4f88f12aa89a6a112a45891a4f554c506c113691a4e7fac642f508121252a3d6a91909212425,
  0x24447cd4d55ec244ad3e475f24a89541ad47e854ac29aa3c953e56a48d091f51d5ed04848f964884cad275e85e92a8321ece32464c9cf798c9428567858b1162,
  0x2f4
    ]) (by decide +kernel))
    (br 104
     (chk 9 4 2 2 5 18 (p512 [
  0x8d2788a7c5c9362e51abd1825ea4a939eb41908aacac958e2ad8ee974cc8b8ea4c22c1e51650a623fa1458aa48ece5361798ea624722d26554bd2f29b4c64f1b,
  0x4829274ba7a45cae2222c9b4ac8289b3ec8b4fc247d93695c46465145c937274c45a8bd2d53e34c244d91723929253d50526a2e5294d52d82a3491a6a2e60a5,
  0x4dac42c4f57d8b68f418771323c942b12a42953641a7d160b6a8cac95ac62c4831be0a87a6c41a7d7a7f2022aa7a96cc126c95af4fe16d2e2124dcb44b49b93c,
  0x93e952a6a091d5e96250d6d4b92c3c4387727cad529053f4f521e3b4943e9c47da4a7ba4f63588953dc57194938a51a52eb51f64f87abec9f348fa24a9d3d4a5,
  0x2508ea58bd52e7b8389527ebec3f51d224913dd721a4995888947d7a9b2ee2e4bd1e4a14da7d1625a7ea6cff09f85a9626e5a26d5150e42f54190554d430f54d,
  0x96e56858415452dcad4b10c95a0a1ea2e6565b4d8a5a8a5b7ea5d072707a4384faca77428de216a8bd4fd2f4b19c8b154840cb5292728ec7c8e8a08ee2896d7,
  0x72f516264ca982ca4bd25a9ac45367bc2c4d8b15096a26d4595a964051f0fd41d2d230a53fd3615b589825ca6cffafcad2f1d1252d91f44484c952e25c59e0a5,
  0x1140446a6a7ea636b45c7c60e0a7a95b92a623dc95dfd31a888109694c86da1ea92c8c45c45fa1628b3dd2916d4b60b21468458f988bec5a88db5c8e6b0910e1,
  0x15f3dd2b3f427d45459ee136a5bfd7a26e5b2126a415212664340525a2882c85297f84e5372d98c4458df691891c15ea9889abd4fd26b
     ]) (by decide +kernel))
     (br 143
      (chk 7 3 2 2 4 12 (p512 [
  0x98b13e5374126a9384eae4b14d8a52c4b527d430590bd42a4bd085244c14da2c4db4c9399b215c9273ec9b242b3b4d5a12e60ab48b11669ad434e4e90ae54301,
  0x1a5c5299a90a222f53513354a4a9ac45215c9433119a46c99a464152346d229b2469a9a7635cd1487ac693899608c10a127d2e17516b112750ad5f21f660cd46,
  0x254418a12b5363e511b
      ]) (by decide +kernel))
      (br 146
       (chk 8 4 2 1 4 14 (p512 [
  0xab90977c88f1a6458a5c9d5150d06f515234ec6fb5a8a88cb0943c276429195149c6584a1ef55895b2542145d80aa459e02849f72b109458b14ea029ec8572a1,
  0xd826d26d34163649d77222a2d9e5626d0f09bc3916adc2458894dde9690cc44db4c5449f504d3889fa84d15f61f68313526e0a4154187a4f2134c22d3669cade,
  0x9224cbaa6c5ea42a5988a9668d31a67da7b692132d5044da5a34e3684b260243c95b2501475ea3d4fb0f9256027da0c87b4d6aad1054d8930d34b9ee2da0e96a,
  0x4852313e91c250f136162a2a6d635e9
       ]) (by decide +kernel))
       (br 149
        (chk 8 3 2 2 4 15 (p512 [
  0x89a72127dea26d333d47a9dc80b4cf7a7ae420c5b34d6a5e9422972d23b45bc88334ece28b1d09f2f50669d9d723352126c609366494aa129b5511e69d9deb27,
  0x977c92a4fac542254324954b9a69b3fd5af510b82a5a34d511a6fb56856c2d237ad3c0974d9532148d1b82a222ee7fa431d2ef452124252efb1ef678089cabea,
  0x2c4974d95285c14d512658b341fcd59ea8a19a69c465a24cd308ede4fb20d7a6499a9b3fe02ad2a29684bc744faa32148d626984fa6c859feb5324a88
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 17 (p512 [
  0x3299a95eb213ed8225287a3af551454d1d7ac84a95889552c69c6c9ac8488a428dc051d5e955515350b6aa5fb29484909212a5a62a54248541424fb9ac057331,
  0xfb2d483608ad64c0448d0f52d0924d16ad95b4f89315f829059ad849527df64753d3ed0980ae642136b91a64594f2e5f64dc04ad3e4c954a84969f67a9594041,
  0xd1d41a5e96adad42868b43d363feb6a5ac429452ad4545434b93eb17a8d326a84d2c84dbe5a27284a6cb54f4c946c9566bec23dea7d8fb9689f5294349d9a2b4,
  0x8f935899a1aaa5554f49d06c13266af5060c257216a5cc9d238084bae5f63d423c8b56dea58d4f46df63d47abecfab532424f0b43d1d7aac5f220c84ab43e43f,
  0xb34c5ad953d87a029511a8ea1e22e1226c99a129f20a956088b5aa949193e9394349c8d5c89b57d2349e1252e3a5461eb19088959487a5415cfb4592e93a7c45,
  0xd4939369f26aa8a2e132180ae44264e94a3a2d4b3a872740458c3c87c755a11a69877545362752612efb2a30f49d3eb912e87a028e90f58d2726df2ad09d5c89,
  0x6a878d8fd42452dee84c74234d33bc6ca7897919a7271f61372746e0a414fda288b1a645a3e3aa923a93a828292325d3e48d1d54cd482ab6b5a3619a9ac15f64,
  0x849a7214788f3ec5e63ad38dc04445527fa12109416c29b24c88a6a8497a8b9188326c26d43b0a2c8291166a1335136b1a122ca84d851669d164234c829aa7ea,
  0x3d17ad311d8594b50e4e698939f6bd3350b4753617a4dc9cfb425261ee7559c8e9f6a917a957f9431f2b53edaa334a589b34e1627e132727a2a4f95a99b1d09f,
  0x2f45ea43090f94b906cd0d57ca420b196a36f93f59a2f5ff5517a4b4fd8484bc859b
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_2 : ClosedState 218 (0x800000002001080000000000000000000000000, 0x2000000000000008000000001ffe82a2a0000000000000000000000) :=
  (br 149
   (br 141
    (chk 8 3 2 1 4 15 (p512 [
  0x6a3dee29c9b34c8e895699ef790d38e91d0d69aa18086094b51d774068a8b7d91d89862c27a6e02f729e4eb908d1729b808772be7dae51623d511f49f28546cd,
  0x62549275ec16aa14e1f56a4d9523dca758c142129b58c944e87d5a92729d631d50b44a79a2508699165e95a374f89a8d56997d4e17a5688b53a1536fb0b5478b,
  0x91425464951d45a9c4156a8e85e90a54c153624e2a63aa520a8eac457c438287f5a9050fa45ad4b1848b114a45ad63b8b4784fa5e469627ba94f929c4d87ba35,
  0xd332464de4849094748d6757a8f182a1212b516b6a9925a88caa26b1925ea6c
    ]) (by decide +kernel))
    (br 153
     (chk 9 4 3 2 6 18 (p512 [
  0x461b5d760a414539464b96785d752d4a84d8b53ed9c519168f1169392ea14f860c9d0911193a1325282c7a231d0b1424c182a84b2a82a3a4b451118ecb5a319,
  0x7a9734d731113e27d4667516296167f8a551438a5ca32eabd172c11093064e3048b85952b52da8594faacb44194e0fa4bc9ca95a87fa6d0b49d62a168c74c483,
  0x4dc254e42c9b242d125c2aa479370b4bbd468ae3095cc9c9e9827f8608b6d1d3654c1485cb5a249cd12164d8a97fa9f2d568fb668b6a0e66c153d084db52782a,
  0x87d4256254909485255ec148494d304978294592ad5a24950924aa334c4aa168490941d3ef5212d156869be5051537a8c182c840aa41b0571518bd5c4963d4d1,
  0x168db6122755b4147aa4b091f74f2174d575722b705545fe22d0928c5896a15a9b3fd2e2349b51bd59b290fa255624f94a20c9b27c2e9f2b52c54225c859364b,
  0x72b628cc97a90966a6d5a1470ba790b28b096889b42ccd14d4dd6c58a134520a7a9a74f5cc942c53613669db64216b6d12e51e76168287a85d2d4973053e5c4c,
  0x164ba6d62f50d37a84dbe4d31aabd84ab47d84bac29b2a4f7b6947698adbd6a2b920a84896adb055453654b442d6126994e4aa8a62c5949f4dac5ea424849537,
  0x424828cd9ea8411669a94a34d85f3fca15a99a29c335
     ]) (by decide +kernel))
     (br 147
      (br 83
       (chk 7 3 2 1 4 14 (p512 [
  0xf23a40912d560860932f52b4bd4e95116a5ea039d17a80b0468c6612a32822d64a2d490a7af98489d1ea83ad4a98e84fab62215db3a43018c962d31524d9a6b9,
  0xb0d6f534468868d2c4f274c62194b10cd68308e35a029b1ea3d626888d53d6323fc7a9527cad4d111d809a2aaaf4689eab1968f5414bd3447aa0a5ea045e902f,
  0x14a7c9526
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 19 (p512 [
  0xcb4d2a41d011ee3c9264ea5c1847d80a22d312e4d84d8d63ea5cd3b3c657a475515153513a4dc14499a711549070e20bf052ba0c244b69b216689ea21a5d3eb9,
  0x24cd345524b5052b264be47c9ea9f0ff7a8a38287a92c817c93e7f0d69520a255eb1958a84829054d8b890982a325b4b89d10d4b107c9a9624c9b80bdc406168,
  0x80aa55ad309534449a74ff7a832be48d56832b454a4f8535f27f92a9327c409fe34c40a8c9f83905356267d1064ab341fc93689a6a55a828d5a4a9fe40bd5923,
  0x5ea28e228f1aa88c4c4b602445093fd621949d608f50ad929b8cab44b93e2e260c0525085c064a4ca42950f54793a9f1124fc444956527c9da5603191362f4c9,
  0x32a496ff0fe4b92a2651d4e9fef55a8968fef51f43d5266d049c1cf547aaa952124c8fa2ab2d83af44d89b83aa592126d127c7f9acf5092a5abd13eb58089f42,
  0xd499aacb42e9fe3e936444889f56751c6562d11825542962289ac4c1689557a91312a54a3c51c1c5190627b1d446962228f14707668f9346267d15268849d2ca,
  0xb5306f220c476f2b5478a6bdecf192aa8c89f82847896835a8591f58297528f7155513fc53548128fa5b23a425452da8c7f94a5557184c1484945414fa297113,
  0x7f42cbd11e91304555671fd6a4bbd49b4f82cd54a32aa62d55305467baf482aaa479657b8c5a350b08f96ac3550923de767d59d463dc7f0fe859f53eb520a106,
  0x324992942dac49f28aaa85f24440b167b9f55582855ecb6b446322332d4158217c233094b51e23a7a97c83329f43d43f8e27d41a5c594811d4fa9d5a8
       ]) (by decide +kernel))
      )
      (br 171
       (chk 8 4 2 2 5 13 (p512 [
  0xbb45214049aa02d38896b2430124284a8e333b1458e9450a72e63b79286125e5111a6a7968a33e451aab2d4e5ea4b42449b84a847d4e4286325ea5af7689f74f,
  0x7d012c4bd22250a027aab43d51d51b4488bee5a9b172a89a23446a935689355ec8c5e89768a0f1d0a34f97acd848d13de5a57c1ead33455150ace575f7099084,
  0x3e53ae42b53e499f6cd27a5893e3c901344895191d41d19030a32bd84ab45160ad17b8699dcb920e51bd460973010f75c8b941cf54f952a1232b0b44fb908952,
  0x464539f70534c8394ed51a642cd31ab015692168c742f4956995142d
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 17 (p512 [
  0x3c7d294b5514cd17ac9bcb3b017b9214655521227a50ac2a6de55552ad44851984a26b126a2229ac4ef27baaa284a73d4849ea1528f259fc89bde9f4b3eda32d,
  0xa8c1cf516a929bd5a5e4a912256a127ac4c159eaff53a8c8e84749eb52c54e568539eb475347aa031d25b4c5094e465ea23b01699f74fa58a123b3b44c34c8cd,
  0xb9336433923a9d8fb589093d49523b772127aceeb2163093d67a474b15669e0bd80c648ca6a548fb424f5508bd3ecf52a55aff1425e9071321289a4a2f37744c,
  0x27c7a95c7d9ead323b6f08ca1269a3f1689af22f52544da21dc8ca3a89e5cd35cbdca7a7d2c4d9413348cd15132274f809a2182465ea89d2cf71057b90169a22,
  0x58c952a323a4bc45c74bd2ba2e542bc8b97d92eeed390828deaad27a839195caf45b6ce4f542d126a17b35689ee4d573792427b8f5a8921549099ad762610ad1,
  0xd97a5ce3c8e9f24fddda62f5192544aae45e9165cb44159a6839a29f0d11a28b23a5688d304bd68a4e32ff7b8aed1c516027abfc7ad44a919a3d5fe688a5344f,
  0x3b2189b46484a768fb3894a0b093e6aa15a5ac2543251365e848e12bda8a8b3568bdc2d5a2334fb2323c962d17f9071167f29c51d01a2a93770feff519974a47,
  0xa8a4c8290950a6d3b232475972a7195be42425592133d536a2464d312a8ceae8b012128cc4d7226c1825ca34bd908a311a5ea3e8b192530b1364ed2e42546425,
  0x7d8464da7cae96a83a8a8eac41f24fcbc83ac64a8ecf42d3255253d465355e919908bd26b13466a246447a7c7da2826da7093e4549f22a6df51202256df45838,
  0xb51074da329daf4
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 141
    (chk 9 5 3 3 5 18 (p512 [
  0xd88e44c18c8e53917092168ec454ab568849ca94dc148d2d42d60b2523e98c64584235364bcd544a9d1652d5f136439cca8c3d3efb0b2a3b8f29ce71334d7335,
  0x246ae3c42525254a545a9d7a14e8b2b56a44456c24b1ad53e47c5391f899138cc1450c7449442c7e0a96a4687927496aa21e8ca3662504a52123ca7df6bd2aa7,
  0x22d2627a8b4154e0ee8b17ad38e88b3dc9da1319246acd453f010d524cee8ec4d721270908d84a32aaa3ebd11388a0b2d4f426d01416b2a0c9423e031d68c844,
  0xa3a8b34c8ea0a1cc8b4ed6a2357a9f538a93352524c829254151689a9c828771828b44d2620a7cac4c14da849292598a7df60934d95305334828d54164a848d3,
  0xe94b98a2d7aa77d8469267713e22d4efb2b214547a3f191f689d044789b8fcf60a4c63ad15cd24479821fc609dcd3c788f2d51f246994953e08d52a8a5a92584,
  0xe55519127405fa8993949e3e296aa44e62bd28496a26b503bc4e0ab120a538b5478bc9dda389a631d688b513da8abe7e84b60b8f898a5af662d121298a5a27c9,
  0x8a843eca1152668e78f3b93e182fb28450a1266a7d2623a68a7d46ad27a6a92a354852551a64849a7c777c84fad4ad3244f88d474a52d5094151626d1d51af54,
  0x6a9f1274da12899135aa8c929f68992d476e2b109b4f9168fa267d87d9a293af6623ecc134468ad468a4e849f70544f0aa714e6a9f6344fb44d6a3ec26da3055,
  0x22c7d91a1f5
    ]) (by decide +kernel))
    (br 154
     (br 92
      (chk 9 4 2 2 5 15 (p512 [
  0x4c69aa4919a6bdb598ece14287a6c699fa8290534d36950d14b9a653b06a612a8347c970e65349b87a0a414669376f85bd4495615a8c18282d616834bc053f27,
  0x8fbd63298c3d3f210b6859362d685a6ce614e7ad2da612626d4b24e0a1ad0b5aaca972965060a29d6a859cc25ca780b4c137738585e9ea6b44d0ba584da16d13,
  0x116985eb0a5723260d4cd51431d1433ed172f1aa3d5828e8fb9796d4f55d8cc3c419ea54df697b4e9613b419752f13b7aa0a1f68322c77388d1548a922cc14d8,
  0x5eb1987a7c53838bed314585b28eb0a2c9892a568e2734d8fb1dc8b475262135335676594c123c4f6328fa3b013ec459f6466029508f2b602bd17a5aa4aa9283,
  0x749c4d7a25298becd109b89c147dc451954c3c3f5297d9a23ba5e26c41937252a220c4da864a26e3af50f5aca9697bec9499aa5a7a849ea3d63b3b0a5d5e2225,
  0x980a3254b4c98aaa7d8894d87ada55d20b1f42e8626c538b28bb791d204fd1fb05ac91119b254244dcbc2d92e26ca7414e62eb444b84e3b8b58ee734d94b4147,
  0x4bc7da2c83474445f68988f4c632bd27654a5288a263ed1382bf484a2247d0
      ]) (by decide +kernel))
      (br 94
       (chk 9 4 2 2 5 13 (p512 [
  0xd89f52c064ea71124891e52d2192a82294a9936a35391311f451ee26d4625f4b4798598c24ab9ee3dd3652c8452e86aba3f2d09b42ede98931474ff88c3da319,
  0xa273096a3a58a94444fa4c1ea0c4dae24aa2297111989fe5c6128b27612e82a6e3e12f2556b3ba6d4b92b461e165b3aa7134b58b4ed2512c2596b25a82d4c9f4,
  0x1e26d8b2c296d548491f6705f82c2c0fea53164ac151e2749baac944d81eb894b1311387cc443d0527ce642cb54ed471f93b444c5094d91d0ae5492f54ca9809,
  0xc8d2f7b828e172544d1da584251380a4af7089a952f4b9091d42d3b29713226fb47e5a2943ed5a52a0c42c8d61c7f39882a0c6f52a6c4192147d1d1372539a7e,
  0xd251be4e34c64a8e13411fa46a22898ff44d062233125f0910915dfe4d91152c848fa232d6984b92642c24425113993e9b10b4b9264fa94498954da461efb0a0,
  0x652162a8ea1cccad32ca26c84a8c958594b42c9b97b244d9221ac4ca6c47cf49184a346492e4f88f84cb4ab84fa6
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 17 (p512 [
  0x18590b1654da762529b84a5a2ab2d514c35d23e29ca13e45389e4bc85ead31a21eb214665e4f8d141d2c26e123e49f53a822749514e8fa94b523b1968c3d16c1,
  0x7ba1f1315743e3a9b6890953c43d36d110f68afeb6c84c9aba9f7ad4e763e420c9b8493220c994fbd428d06465054d8f726e864666204ea327d4214687a6e3ed,
  0x8996e9649cd509787946938a19ebd49093d87a971921e3d67aba8f590c7c8492725d4e4245b285192d5a2594b2be4d11424b9469f7ad9c8489f13e4aa6d4e10e,
  0x96d4b4f5274ad2b71d68c8487a3e9382865a5395ad33f50543dea29c2b5a6939ce029f4d9091a64b946a72ba9e95a2b5f240bd411a8ea853116a68868c7542f9,
  0xdea4247ea26f712259d65142b3d4ed72711fb192920489b5c3c488eeadc747eb16ad8d3595ea47462ea72725f2d80be482a4e89932878a7809272036544cf77c,
  0x8d1f44e171d6889292d1a2872953d9d945346c709222ff2cf1313d53cad849217fb4c849093e55d968b1a7a9f92c3df60f9a990950a5d9ab521234c991a6f927,
  0x2729d2343ce611eb6a7d1f29d2f52c9452aaaa190f53e328f93b42e272d09687adaab85b22c21e4eb989645a3c23516a70b713a584bad88f142ad852a0d5b47a,
  0x93a4209f8355c6596c7509439fe22cd3117091118ea5a8fa267f9654bd1d2268eaa49fa5ad67313ea553880a26b38ff45d2c84a270b03b22c9f14f6750aaa2ab,
  0x153213f4f921e8484252673669fafb24e92a5a4ec9b52d1ef512d08f
       ]) (by decide +kernel))
      )
     )
     (br 144
      (br 142
       (chk 8 3 2 2 5 14 (p512 [
  0x60979394669943609235ec04a5c4d4e17a54d4c80a7c80a2d721272a56b0144c44a7a13f5d7a9a22758258e3c6a90660a1289c8cb9508b9157809f35d346633b,
  0xce865bc49e87014cd522b53d3d4809eb531ea84a7a7fa66979728b69d2c2bb43346971317a27c8b34c68de51e40445b447aabf23b38a505aab4d193c051144e8,
  0x950461594a0cf4b69a653ae499962184b950da21fcd34fbd42f4b96994668c0434d5f7acc5375b084aaa9f839ea54c2e97a7cc04f5358a749d0710fad9175d4,
  0xbd142f92a691cf5312229ea1250a62b927a3e6be13345a1e4f9dd72266773e562f531e4f9ee2c6a9d75f30113e50ca334c21d6aa95693d1a6f54c54e34cf55c9,
  0x2c4
       ]) (by decide +kernel))
       (br 102
        (chk 7 3 2 2 4 12 (p512 [
  0xfad48b4f9134a52a41552a12f49392e13c1dd3a8493f0f4d84ec3c4b9dc3992e9f498f54048d4587dc251113652d712c76d8297184abe297054f6228b49e66b9,
  0x2d952327c7d87f25cee27b014b509a98f958d090f9255467dd4d6a52d331b4a358843d413fa0c56c9ea090141cb6b54fab43ece226c4cea2a1bd5626489b06b3,
  0x4cc8b0e23
        ]) (by decide +kernel))
        (br 158
         (chk 8 3 2 2 4 15 (p512 [
  0x9ced275885ac45015c85ea227c9430949d921625cbd511a0c945c84f83a3e1731334d1faf9674053b10f7aa029f9387cbd45cd05234ed1fa88c15d493c9632d5,
  0x7ac45393628562949014451913e80ab48ca84f55a8b6bec4ed07889f280ab57a444f54a5a32d0a569856a329b404d12956549d7a4b4a72851951cd128ef51096,
  0x144491464996a9909923526b7846a4d73291464989b28d2a42be46986f5ca949190f68897508b291a52a6c8326687a963bb
         ]) (by decide +kernel))
         (br 150
          (chk 9 3 2 2 4 15 (p512 [
  0xd8176a2b1354c187a32f5233019da7c3989b2d4956092558847a6e12414a387382a6ca9ac913b28f52f5512a5659d8ba96d54562f54265243c5ac4cb6c2622d1,
  0xc87d90e971eab13243fa322fad52a2b2b554a84ada9617a5a936d37da020b1adcbd33304a3266519594156a43d191fca358d7458df645a5dea9882f55b114247,
  0x250849f69728d4a34d4b98af451936f956919415432a47cb4c358d3b5a8c594c9a59a73b53c042c5ea8096a3d4c221ed32349b2b45aac43d51a1853709193317,
  0xb4d190d345abe8cad44591a5aa32b17aa9caba6610f4d94673589192b56a1fea744e963e44dbd56541499a9682b0434d432a54eb512a4255abd7dd4c528a9153,
  0x67dc257a548bd3e47d8d6932b654488b4df6971f2a90f54b8f960992549113e5475ee3ceead0d356d363e50915ab541482a762949b45c95f68c93343c97a7687,
  0x182ad93333589467322494a8e88a3213
          ]) (by decide +kernel))
          (br 146
           (chk 8 3 2 2 4 14 (p512 [
  0x39a226eca0c53f114e8569a6f53dd27a0ae427cc96992734c4ead4b915ac9848ad52cd1888849f2b2b4c54cc98494a53aca5cc0484b457a2a6a2c04a5cbe333b,
  0x88256a680ab64ec90a91b5aa5897a848d5101acab4b12f45ac265e1f709828d12a5652d49f2b2a18974faf6220714652727e0a1169727d62f52f458c2441d629,
  0x699f6a0c444cdf6f956ac42c4994db228c8fb4054e1fd196888095aa515a41ec29b9390926687a9cd198af4839f67c880af49d538ad5087c869c269640552ad9,
  0x29cf934c5760a9d2b45055a991054ea94b69195b53b0915a7a911574d7271a2939655b52743c22d275a936d107da6d2ea14e89f3d495504
           ]) (by decide +kernel))
           (chk 9 6 3 3 4 18 (p512 [
  0x7cb14d91af520e5a92a54ab4bd6a845c1d01226b3a6222e8641ea2d5109254a92f5aad312f446868c897b55a74b20a89a22a0b1629cf59d9074ed11a5c9d7345,
  0x18b6839167d845bdca313727468519574db45015393a20a7ca9cd12b497afa18a0224e3b5653a5057d275a227d5ab511609d39a6d3b938a72b54b51ac5ea0a34,
  0x2d4a7256cb191053993f431361cc8525c1da868d45ccc359164688b53d2c9d80ed38a12344e92f8d4dc9caf936ae89b998ad2869627e3227daaa358bd48f9464,
  0xab4439165689b5185d0968108f7c8d2935a849937055ca543ed4e5192a5687cbec52b44458e69da4ea72556a22c4ac3d275ca7d3a26c8d13626cad23506a496c,
  0x4279425ad1f44df2499a2a32528291a1948949df22fa38a828d688811393050ef950ad43a91a2948d41927498ac8d2a51bc7523446a4d16b91f64d9264ecfb5a,
  0x7d534cab4295a66890534d413e6a256d744148b5396a68899999422d4a556b0456842a4cada088b11743828a1a3652b9b6865414d11362942f459a222e62a728,
  0x5331ad47727669abece8792d5723e5821e4c12d499aea541cdf29190924e523e58243d2721e93a4c9b5ca7d5a545411167f1f6a5916a7264a09f61fc8d7c869a,
  0xca1c5431fc99133413e56a24e69a6ca10d345abea710f6a9a2b91a68c96722d264b932b516a5c8a58cabe3064e12eb92d5a69534e5a8d3142b52e6b29fae83f9,
  0x3ed422962c933a8a5ca343d4e8d097116bd998a59368d2f633090c9a98d1426c27c91942414641d5dacc054e6ba5c9c26cff3ed095ca7437a52344d5a08d322e,
  0x26cc124c4cd0f34a9c52d2e51933266d128ca743d3611cfe7d9010fb45926b954af4548b126c7d96a549636d5297a2a826def012a56d1ee8792e935c946
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 84
       (chk 8 4 2 2 4 14 (p512 [
  0x3d2e1c57242d11405075ac751607145c144bc944b9171d1167b88f96896a4f0524f1d808f788ad526234a722c5b47232a22a544c8891a49d1152a264dac546d1,
  0xc64f91a8e893a3b2d3dd5180a8d5a049ab63ab550be44e882a951e568754147ba94de5084da9e2e4b12345d99c14428a24684bbfd62fd1365ca4a82c3c98cb42,
  0x46415ee6989895b014165a44c80ab496a9e3a44c80ab44065a5ca9e334916289896c9cd380913266939f680b24f707db2536668f7244cd80a2649d072363a930,
  0x1411f624a8e9faa33dd5a25f2d53c044e90f4e5014584765b013ed4f0515a42e4e0ad969ef0151c4c34c5d24aad25aa78090f0d556a8e271910553a
       ]) (by decide +kernel))
       (br 79
        (br 125
         (chk 8 3 2 1 4 15 (p512 [
  0x544529689fc44523419264144ca9620e1efd23e91d46b2505114484955a7324488a465252645ac6b90d3569a2a55e94b62d51344a104f9694199bd49134df297,
  0xb5257a92f4f43e4d1969fa8fd7497d2c2c5ea605a24451f5eda42f612999d8f53f44b57af9304b998896af4b510b4bdf2f5a4c3c588f535440a849b878b13f4b,
  0x12347d112124d9724f24688dbc91a4a47d255c888ac662bd0b52f64a989268f89b88be442cb12f64a8fa22d31a26a9554f46ad765a4b64a07316b5d7caa69cc
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 19 (p512 [
  0xd10a46ab4a72967b97a24e2f696d134ca12d8a31a27cc9e1628cf745ad51e1f32734caca22a53350940884c9cf712626d824889da3c9b22dee22c774bb457301,
  0x89eb19136a994e49d1f7c83547c41a8c8fab456be42147d419278f86b12e3ba0c4d9a71f56af4cd24e28c2b90e2d92e45a0d1f68ad4849f24153669a9ce64148,
  0xd94ea0b247a0e4a0f2734abf454cd2a78febe9095157726c839a151d3c409fc4dc9d4a56e4659cada6c8b49c145c9164d895414f2185275a8774b8a54c6d3116,
  0x4e70f20a16287182234a1b4b06a78791e8b25c85a66a368c7ca4953828c156a222944ba0e4da167d24e18a3ca12f298a8b2d276968bd23ca18ec9459d4913647,
  0x24b8858fe98c2485c454a48936d15e845a0a13b54d0683c2c094b649c9d6a08e714bb44a15cc945aa5a99887946b1306d649c5aa9ca313650ac5025044292224,
  0xb8848fe4ea0e4e51ac5ea22d535744a8ff053e4458fea124e9da8245a5c52d559387f545163dd8b276938c628d0e348e68314247a2e1643d1da094eb568847a6,
  0xa450d649d8732761e94a4c51a1e22d4f1fc45a9c1ac3d438faa15a92d4a47f0f29b24ea70ba3e936a158a044150f15a9d23d271d7cbd44756a1a693a854120e4,
  0xb9389b25c8b116a391852c2c859372713349cb15290549cb4fd8e9055053b2b62168b529371d2766090257539305164d91d4ccb61e33466ace4b6772716785c,
  0x566171d16a8e8a74990f16a49d5149be5531825eb4612ad116a59410b6832357a12787af612b909d56868c74cd5ac442d54627b3b41451983265023f9052854b,
  0x87c2441a97051169da12ad927
         ]) (by decide +kernel))
        )
        (br 81
         (chk 9 5 3 3 5 17 (p512 [
  0x848f9888588315a748f8ece4478b12d47e92d0641536856884392958a34c116a489371911a41bf4589fa5a95134d097a8d380be44c48ca730141d367faf54e8b,
  0x29aa4a963b093de336785b448f9621f48723ac1324b6ac54223282c254510683ccc119444be7d4c60f4b0160de3ca05362042c95cf7418a54798442d6a223192,
  0x9bb38792c4c118256a84b50a1414bd4d9312842aa8291ebca051d29506b513a3e936478fe1fcba072aba0d4ab113d4c21827a0e4a8fa267a91d4942896a63508,
  0xced5b06313382a26508633788752dad3b9398356496cbc80c7eae9ba984e93c8f3dc7e84956a50a0c8f93d2c84a26094c644d1a226b150889a0c9529428c9632,
  0x34a97aad15a26d4e2f532c108f2b49b26493c7ca7476a72d24af780be423ab5c9cf74cc2f94249d1fc5a3b494d92724e3f47113a0c2b87e49cfd1381bd2cf747,
  0xa84cafa64d4d670b556c952985885c9d338f8b52b626950e6275826984b23e89b044b64e99ac54e4b41e92e7d03d216a61d8bab150a05ea14ef52f44756a2cf6,
  0xf489c7464a4e8fc948fcb4848fa47c2ea622611e93c264b5383ab409b64c94cd2d6a622685b2442d4253ad44f64e8eb0421439ab59210e6f32582284a75ad4c5,
  0x3049dd9ca889292a7616b82a27274dd4c8486aced0bb3a5a282fd4
         ]) (by decide +kernel))
         (br 69
          (chk 9 4 2 2 4 19 (p512 [
  0x69fb0f7c8810b1bd61e88a0e8ead5012c5a6a710f475194054e20a7fa9c5c94a5a87a9fb2346a3b331255aa0af76888d21e3048d3f61243e3aa70d35aa85f293,
  0xbc88bec2a296a831f41d254760a88949345078490752d4f8cccc6885cc7cfb7ea3224afb3461247e230f084bfe327d91b015e8355057da6d1d3d4344f54d8b54,
  0xd12e542972863f5fe54460706a7c1425d454660a7a911465fb6b1114960f4b99879414832c4205822c50afd1824ac649dad42c8b516502439c45a9727fa361e4,
  0x2665aa962e47d30458c14b5388b10752551158af484a94294b15ec14999eeb547b4632294f725e7d9091372f3fdeed13e60216afb26cc93047d4044789d30536,
  0x4f95052d0b15466282a52234b12d65b0f151829eaaf9ef2313648ca5cbe124bd5320e1f2525257e3e414b59289b7cc447ca763e47e91b4b4edea52d0f92c75a2,
  0x7c65a2f70e224af7266ba3d499305119c8953d505294e63f44b304992850a3d4d3244c17c88d1c4f720a41a94148ee3dc7738ae57b0f098bf50948d113e5f654,
  0x4c8f42511838ee2c4279dc589647d2163fc817e8b18487353e0a8d08d58846ae4993050e7968905192b2bd5f21a2b12e543332861015c963052847ea125c8a14,
  0x25602a4a0ebd23e5
          ]) (by decide +kernel))
          (br 169
           (chk 9 4 2 2 6 18 (p512 [
  0x4a68de6d62f43b9da6e4e4951d23af94145eada4250568ccc5ad0568c9c31c0449e02425017d84dc3d017c831c3d2768a0d2e1277ac3c3d5257dad51d2c5a6a7,
  0x4758be43fce6262839290551c958c9252256521266c3df64160ebd0f9425195eb4e669b07942a7249505bc84157a58a6c6b418f90c97aa02415a25e880be4d12,
  0x39b560c4b29dec61fc8ca5a3d56260d012960a731428296b31d8e4ed1ab905494fd2ca44a723fd622d3595cc3c7f8b9488acc3ec3270de25d9225c7a9a2811fb,
  0x2414c939dacc7271926092e14ac1689092d2d141d7a344f53ec14502429326495a529cc7c9a3653bc3ec63ec3b43d2741c399f669ae43f8b1294b916db493367,
  0xe12ebd0ec589fe52c14b5a772d167b5a77193984bac47fad6a7a5b052c250e0c96a1e50d6726d12027cb4e4e20e8faf45894a324a59d9722f4c925cd1109415a,
  0xa896b4519415073d45eae4e69512d41d7ad315a34e82a8858c24f5062b968c961e1cc18d922dab46a8e21ccc625aaa9ab1359cb156af45887606284dad2e2f4f,
  0xa32d4a5437db44b1a768f8953f52756d3b42cf7809f2d3041d63094e57a1bc96b24408f539ac40ad4a47456d0562d12aa2c50568a0ebd1f68483168ae45c9a27,
  0x44d1d42d2d0872848144e16a1bec44e1292895938fd13df618c408fb31c4c7724f015caf43f70e0fe82c9e4a23a96c9cfd80847c047d205794c63221e762
           ]) (by decide +kernel))
           (br 179
            (chk 9 5 2 2 5 16 (p512 [
  0x7bed361ac8ec4c3451a9b24692cec52cd697082dada210653c754da58a72e48eb467727246fb1f67cc3d26bd13d3f602085ca56af5405111625ea1688c95f2d3,
  0x2d9f74b899dd2e1ab0910f1dd1a4b889d15851454ce86958c88d8f89d44e3a9e818c3c7ba131913a4aa0e4a11a379ee4bc9d331827b9de0ad123e66a4a47d258,
  0x3060af70828654ba0e96ad89b29637a76f71f29da5c9e5b286fb49b4447a1e68a66354330a5a58b9358d17dbf50b101a587c9a34b3ed1d43e266310b7d8b6101,
  0xae43aa4a38ac48cb062334b4ecb62473b21e888817ea6e4a7d8fd1fafb17258a6e0a23249d1388d2c2855ac1a6e3a9723c4953199a2621e569624f39a9d06414,
  0x4c38712b6d24c982254a5496322c458a5e46204a525cb18293e4e162509dc5964612eb1506323e64afd1813ba4b057b88d4743de0aa50817e892c3e3a3dc7782,
  0xb4bbec29c539420c6ad2da4e4f011053d4fd47646415198f8692945292ac12124eac44a9726090a4c5ea424a192da460a661e424a2a329d24443b047c87385da,
  0x29c9944d1d073595621cd6360c9c28e73595624151d60ccc4793b14e8d5a88992e7316d829325e9494e47d291ea4264a8fa8a66ccc85a862c64b4
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 17 (p512 [
  0xe63d4ff7da969753a0c1ab493e4a113368e2dee15af98785dd134a5f30f1f22357a977d84bd2c733ec545ee4bbe4d693316a5a165c91d445292f4b17cb4f1e77,
  0x1051ea335d688c17c96c589f25e9ce1e414c14041f6d13d4e62dc3cfe26c7f91d2c4f92664291ca14db443fe97011115884d8e6b17c8d15ebed2e3e4d10d1998,
  0x608b97b8d13e4c98852b4acd24f9689f697998bd2c49d3fc6097afb17b0705168ae4b62f4589f2388b1468f2d141cf5071215a2b939c3c304592c4a1688d1139,
  0xc2e6648d1962d0b3ec4750f4a54e58be5a6232828bd56692d128a4a97a6491f60be489a3285b167c8426668f5e47fc053144c48d2f2568892b45012e542f70f9,
  0x29387977465931ea345eef920e7a8ae9f2d17b88ca1e3e64ad14be2c4f5f2688c12d8212b13368eaba6c2c5a2fd11158a0a94a4b434bbec574f92f47aa5d0f4d,
  0xc4a17c8ad3ecb95e96c7c9251c452a347968a0e7a8d15c9ccb28e6554a11d8ad2f4cd3065a10568dae860965b3fc7a9f6734b89ea0a7353a0c7d83992ead305f,
  0x23b590564cffc5a268590144d2d42e92d117a80a2683be5361a27cd74cd05e9ff5d68e2d261ef2d20ab29ee415253d68663452b44bd3fd8c5c8b9596ba1f67aa,
  0x4653a9b5884ba0c7343d13122ada6e3a17af743cb18589743c82e2c43d2e3fbec2dd2c2d8f541536b116220e971d1273988f7bc2e92d11234658b42c1b632929,
  0x84ae4fb1724d8b939a9ca694e1f74b26e0a414fb4c5099683ee964dc144d9f79b0da838fb5addc4c5ee3c8ad294a75e98216d6b653490f464a70f27aa0a84909,
  0x22701107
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
private theorem m0_sub_3 : ClosedState 218 (0x2001080020000000080000000000000, 0x2000000000000000800000001ffe82a280000000000000000000000) :=
  (br 63
   (br 67
    (chk 7 3 2 2 6 11 (p512 [
  0x753daa28c531c451a04d583a6c2e90a2548395285408f520a52c9b83c9cc5c4daa8d9ac35485a76f54f53146c7d9eb47a78a110b668da8107187b546aa560e8b,
  0x3540ad89d1e368794b3560efb29e1a34f9394b0d557a560f0b20246cf5328a51c4950ed0246c8da4e4
    ]) (by decide +kernel))
    (br 43
     (chk 7 4 2 2 5 13 (p512 [
  0x5d3626cc934a054607591992cd13a1d9f60707246334755099248c69a595181a277f15e26e560a3a7c2d3b26d2b7a8ad3d5a21ecfb12a551a44a505b1a6e0e47,
  0x8c95a5a564144e9f5293d5a3270895e95a414831743eb34794e9131024e9125b42c4e8f27b5083eb351326d2a13b48e4e9b1a4509054d8d29d0f64589d4ec64d,
  0x950ecfb22c256e651a261029aa469d2
     ]) (by decide +kernel))
     (br 35
      (chk 7 7 4 4 4 12 (p512 [
  0xb6a92485a56a785ec9d0f3d4a9294d5838692946ab343d8ce389051249c1d936334822bcaa52c1c49d9a1ecd5269faf521ea5a7e8dbed2a1347119aa12550a81,
  0xfaf546d2a38c6443e4e3a88994693b34f649e363d493a0685c1cd63d5074d91b7db54193072690a388a515a94c9cfb8d83d937270a124e964dc1c5097b01236f,
  0xa142c278d61
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 19 (p512 [
  0x7698d2e1e458a14154681a7457b56a248c668f21534d0b9ec6692a71296919530f0d653c6e918c6a31516694b034093b1411d9f2456774b2569689da5a8e177f,
  0x8219a7b404672a9274649b8986a9469b19a4dc2dea19ca352a5503072f64588b2f6af295aa2850520b0f40d3a09caf946b6a7450b553628d0343c90a121119ea,
  0x19d462a4822a49b359c4334755094a51a1e43d7a03b2cbd4d119a714e882b345093a415232d5eb270ce6a93b0f448a11947142c4c3185a09d7b28d36076af26c,
  0x90b354f54251210e0626c45936d5214d613a5918c3267231a464d51c94578a3355234d95324ed5448a142c044e93622e02275124150319cc9508458868095237,
  0xbd4f69d85913246a3cb5154ec6a93a4ad5cbd86e0892da76be9189d0dc4ed7d2350993272464153aa305297a174ec3d36294a9084b34a5509ea689341350b50,
  0x5e262064fb696c9da9e91a323452187bec878e28b089928e23c94621efb285056692711226c4c957a9ed3a28c4ac9c4b4b52164e45b5449d4b5291628ccd24ec,
  0xbd27232674a8529272740caf1422d4a140d2617103529ac57abe5484c53da5abe1e8b04991617256967b3edaa17aa089e2bf2795a7607da599a1c5118296a508,
  0x81102594a43d8a52b49d85a56f510328c953d8812d94745851a0aa523694aaea39f5a222d1b4f4849133ed1df66709e509163346e1ec932a50a2
      ]) (by decide +kernel))
     )
    )
   )
   (br 69
    (chk 9 4 2 2 5 17 (p512 [
  0xd9ab1d8c85090a668f55ac7c5c9aa4fe722ebec53e065ec7ad2c1767634bec81c167e2074b54c9b87d9c8f92951adf0705d7aa0e43cf5405076a9728da561687,
  0xea79a397548c92a22e6721a51d91cfcd509955df71b41c52c3d360d5a2a1e1952afb202c928a87a062826abed2b677e880c6c653d4819b49b2826abf41c5724,
  0x2be8f1b8c98b54c4c97a9b2570b838a920ecd1eb0b8195346c4b17a52952467168dabc3090a5f17a4ca6d03879dc2e99a8e972688771726ac1cd1202404b9356,
  0xd1d5e2f4f50891789b58e7eb395ecd202529e4949eac90a5578be85a962955f2bc83a3c168a3d4bd2168db35471e4529013455285c14c9349012431f27a4254f,
  0xf4b42e3ed05cbc1d5ea9068a8ccda78a53341543568a8ec8495c56aeaf53e0eb3c2c2748c8997d8cd2f496a2b05286c6af13a5e9321bc3e0e9b19a8fa0a55c7a,
  0xf258be1f6cb8c3075789d12a30861cbabce31912afd2ae53d314ee0e20682c1cfb6693f5c90f2e453d72336026921f19cb8032068f53ca7d5c572582e8ea2850,
  0x1712550134427b2e55d072074
    ]) (by decide +kernel))
    (br 45
     (chk 9 5 2 2 5 18 (p512 [
  0xac0e0e571075ed6b8fa8e18d7b2f707a58f59f87ea334b56c7da330761c4eaf7471029b8797b1362747b3f52d0341cae2be4cc05231192a49b7dc3d038d91e77,
  0xe8f54488f2247d344b915ef55a8811367ee444d89b51bd59226c9d1e4891053e93a44c654216a8f19a7b8189d1363087a93a50b3696811e47b0f22248f668c97,
  0x272067d91f0710a2bc82348532259a714988c8e2b52ca7e96a648f59da8e2d53b40e0e8f2843ea654613a429527d07e5924a3e942893d99c3f523408a3478b94,
  0x5199d87a87d38c9d6f151b8872a9a5a068f51c1c2a49d172b53240e49d348cd7cd1e36838f910a44aa444e3681c6416489899012be762bc8195e5a8f250d7e57,
  0xd26536371f61ac76278791e464a9142548dc4ac3b93a4c3c99a8f8194b2f56f2a47c8fa99464a894f0c33993a469b0b520b3d4252393942206818ca741a6be32,
  0x92bdb2f4b939c4266967daa42a53a4c8dcf609b5c913211aa611f6648f2711520f34b09c89938ed26264711f6a915a4ca6c1a5194e932226a91523b3ed3b498a,
  0x942d11f21ecf9409aa405434911e4e88f5a9431d1426493a990aa388f58296b4ad236a89d9faf5345030329668c3cb913a6a94790a2a414c94ec82c8e4e2641,
  0x2d4614844108f2156a2
     ]) (by decide +kernel))
     (br 81
      (chk 9 5 3 3 5 19 (p512 [
  0x39a281c7d470d2354f550a0a8da6d0e0d6bd1114152a4dd1434a3a4da168f1159d93682ca60e2950b1ec9b1363d8a724e7b26e3ef524288a5a8189b84c1d3b19,
  0xdc1c8494a8fa16216af0cea54a86aa367d50895a3f274d90942c52a6c4da85a22844da3c7b12a3554a50a049da0647937292161fa814a52a40d1e4dc7dea0fa5,
  0xa0b45217299392d1e414a112950cec4ae0a908a29884a9434b389ec2c8e20e290c9e0a335430b4e884af4f51874aca4848f28f2f62c2c3c954f48e4f050aea14,
  0x2a8d63192120a7d858cd5490b2a45ed052315285cb49395243c168a325231c4a099296aaecdc2d2b0f9358675461629656a9948a51031a50b4143365a1cb0e38,
  0x5294961f4f542942d19388f354d1424a5a393d3444d4c911c135354e9564ef53d8959252ba462469d294a17a8bd295a21f5458ec9d364fd4b23a9b29d0f05047,
  0x91c52711b3564e6b12713a6c1d5aa2b93b1d50c8c8d85281b47d3b0b2563598c2752a9487d1d4d6a114a8fc84204d5858a291f4b226529ae5628b4b1ae7b010f,
  0xd825c2cce538388fa3c88135c9c4e05f2bc8e3e93a2ac9c0d8d6631274d5026ac052a21347101939526890f411ea43b2606a12029aa4e1ea80a768dc9cd6202a,
  0x9b59ca751d1e023dee4e43a6cb512a5a8f99390b3d4083390b18c9b8092b26e632729c9389290b2729d2a3f5328125a4c866a54b54086798ca5eac9216355368,
  0x24eada1e8212a12a631568b2711f3511e438ae40aa65b010964397d52cbe94a472163d84188a8121df2205328e9543e487a28f94a98e4ef510e1e4ae4292b42c,
  0x109474672261ecce7d24e85a1c28b2b14a3e9ac7b939094f4af5395b4383595e631ec66aa53519a33c2c644a793a6b09
      ]) (by decide +kernel))
      (br 129
       (chk 7 3 2 2 3 11 (p512 [
  0x59483360e4b0714ae0e7b24ca74e88329d4b27080b56168da1c8f9a24e9013448f274838594529f0b12b93a3c9d2587aa5441d9a7aa14174aa7ea7480aa4f667,
  0x10915ca70f5334f6336361327d33490a0e9
       ]) (by decide +kernel))
       (br 51
        (chk 9 4 2 2 5 15 (p512 [
  0x98a11f481355130512744c82a230f5ca548da4e1478dd3d677da022250f83b355220a7ea4eb924e54a0444c93a551223b134991950849943132032766c6c8e7b,
  0xfb83c3d0e4792c878d18d89ca7418a65fa10640a74104b589a64269061f4ba850823284ea04851061e952a8d522a7e9925ac6c7ea367cc3c5a93b21142408594,
  0x82c2d6272943c6c4a9322e6ce8393b46d4e0e223bed070f218ec18cf93552a2044f4151210d1305793b634a89e62c86fb8788590d2358cb1bec344fbbd8863e4,
  0x60265df6a72321525296529898a9688294b30129ed114b5f3ee8e18ca9538d11c53a8f8d83f63f571ea8c8634084741c2c68a2694a8e2742788d4e113548f227,
  0x869310762c6310a5c95e438788ca84af26431cfc66c3c42d1e368706e8f10f8588e47a7649c284598fa470119a4fc16224392ca1e19a96aa68efb079938a52e,
  0x4e9c4fd2a44668f1b15263
        ]) (by decide +kernel))
        (chk 9 6 3 3 4 17 (p512 [
  0xedf281474b925836c04a76a8770792a54f89c1d3f05ac1d4f1dc9c548724490f2044492496991723545c9b4761c4b5276a7e2c96431578383b2184c8fc6e1687,
  0xd2a70815395c538a0bed0ba5c1d2a1c52715a3e8da4ea84810d5408238aa6ac1d06950769321c64388ad164a78091b172409e4349fa229b430899409720b7d84,
  0x9454568ba26c8124cf3490777da03359e86110430a4e1b4bd809ea548bd1b49d82a24174ad5093a831f60a96a9ecfb276968da4e4215b013d4205aa12d01354,
  0x26c3dc1c1308aaf6961ed1b2e94b454f30f0892848de54a5a489b95c9e263ec8d9f74b0a726e267a8aea72a2c04f59391b4563f2b101a3a974911b3da3f35829,
  0x49b4486aa6c7da9c3716f4dc1d26154712844ea9c3721e4ec1c405322c94e4e942810b55389e1ba4c5a8a7829274da24f6791351d8c61c51250902115cbd2c3b,
  0x3895224a183a74e226c30936951dd322f5451ea2aa74a107a369327a94244904f6810fb13a6a8f54b4c81da9cb93552a1429b1361aa9b1249699408b92b4539c,
  0x3a891054ac82c853a2245d329056a9ed521dc4a8ee4324e285729dd2c218b5414a196844ad5051a6424aa76170709b20e0e1429b20c509049219a4a8969b20c5,
  0xb3f5060ea52aa45493a5c9c466c2d127709924cf629c4acec430972b388c666cfb2270f1056a972334c22e4d5368554e8fb4ad8d3626c26d3a5c9f44c9dc669,
  0x370534ae027a880a6c3884b53a24514b914e0252dea7b9395c2a4fdab84abf45e9fa7187bec20992508949ed7b46cd514201aaf010fb2793a993e8fb40463087,
  0x105225369320c3d8c67e8891ab0525602132448cc3f89a9c
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_4 : ClosedState 218 (0x2001080020000000000000000000000, 0x2000000000000000800000001ffe82a280000000080000000000000) :=
  (br 140
   (br 154
    (chk 8 4 3 2 5 21 (p512 [
  0xca0640eae3ec5322c27d4d033b88113ca540d4f0f4e8849935712140eaf1f51bd4424b393af5a58a7899034f63e5bc2e4d1aba1f094e45391e6acb65e515ef1d,
  0xd93d4c40adb7c969630c25a30f1724788f4a882c0d392c30f2962061e5da6857d2d034a48f5692f28ea9a8a94d2cb7a7289c3e5a2433912f2954f4b29e8fc0c9,
  0xfb1f6a789cbc17280c552d5789b2bc8acc6369da071f0c2574bd8a96751d2d116949733147c6a94e4395a2e6bb09444898bd5caa6948af2e529538bd88a133b7,
  0xa28a1346771b0a71a31b4ee9690d5c41abea5a57031012f56a9284194a2790f4b1845ea8b018495e98bdc12d579ab4b33ea78c2aeb46128a8d51aaa33de02272,
  0x4250116c3d8b6a3080c252d57cacfb27a0474394b4b4e4fe4f5152f57241553688676a8a5beca9b461252c53d7caf
    ]) (by decide +kernel))
    (br 78
     (chk 9 3 2 2 5 16 (p512 [
  0x51ab09079298b5e14a55abd43d53d84c4c4acd5295ea83a9ca3926d19388b3441dc837a9a27bd6c7d9eab90fb829aa45a5449deb1315e7da0e89a4ea74f64721,
  0x4ca380b50a2cb5127555024fa3a1e5faa781bd40f54d5e95a2ba4f968716a9251e483083a390340ac43b8836a936a529652a9dea4bd1f296fb3dd07829520f6b,
  0x8194638868c755b5d9185a9fb4d0bd6aa5b071aa38bed030925a28d2da5a720ae5b52c829549b1472d94a4d9fc20ed6a393841a4a4a99c929dc48cb950a4a879,
  0xcb64da944b24c4753b68cae4e1eed14ac41882bde8e345264f0a6c951d41a0a3454327ae8589272751c3552528e7707818b387ad10d54960e7bc0c3f5a32724e,
  0xa3a05ac4ca78dae60a7bcac8595214b22d065395307a2afa2f4ad21638ad64a0ea7928dfa82c0c829aa259123554a4ad261aaa512c9315e3dd2652cac7a068d4,
  0x3ec839f641cfba394a3dcfb40c14878a2a1eb549ca2a1e94a964a4da5a21e93a76833ec20d03537eb445c92796
     ]) (by decide +kernel))
     (br 135
      (chk 8 3 2 2 4 16 (p512 [
  0x32127ac85aa5246abecfd3451114a48a8e174d5438fd3554ef514a6ac25028b05cd262668890bec485497dd2cd184a231b24a14b134ecad277038aa3a7e9ab29,
  0xf6d53fa045c9aa2b5426496a40e22a907d2557a2f54a29c4b59295295ea1264a8a0c54f2bd444f55ca444957a1e51d3d46949854936d188883284b5528495eb0,
  0x8ec456ab924e526764d88aaf4a514b097d8b8941a9af4a510990b5626294d57a9532e490bd5090fb1eea65cabd033dd115a8c92f45ec1c77125a6a945a9ea509,
  0x1257ac0caf212538a11e52d29deb2127a1f453a12793ed7a8ea220ce84a954135457c54
      ]) (by decide +kernel))
      (br 69
       (chk 9 3 2 2 5 19 (p512 [
  0xe30941eeea795e2e8db054b5ee40cf77ea0c2bd067b8d1152755a9ea2a54a2125890f0354d2d2725497a95cbdaa47cf74b4fd948b5414f72a4612067bc451f1d,
  0x2c818b71f3f546f520e09e4b17e127a884a9e68aee671dc2aa031f11e3bc1e060ef0114348d31426421fe930709e3f84f1fc2e1aa5d13d4e62cef57579014240,
  0x29e76a78fe4daf42f5735d918ae8c264cbdfb0925ea9a422952d3f55e1f490a06a5425422f593312523d9aa4ac51cff2f42e965b55d16c91d2491c7cfd81891d,
  0x285ee9b20a27a2a52cfb2bd0726d4a202389f6b51e5aa126d546c7f574c5a0f0316a80973155e8fb4bc43a0aaf095d1d07a5c0c6a984da40cd120683a5ea09b4,
  0x6414a590abdf61b490a9eaf17297a94fd121578fd5ca5646872163eca19d8a51075794a795e8650fb32942af0ea32942b94aa443f4a33555e0f34515c7da1e36,
  0xa7d82bc0507107a9a42a3d2d1b9d83bd5c9c9524eca3d2e2b0744440a9254c0480bf68aaf095354a55c95e294da2e5fa25e5ca84c95143e51d454846492a52a7,
  0xd113d2860ea79a30312d40e0e2f992a31aa828158d854a9495285ee41c0ac6e2a41cfb5e8aea7ab5111a7c6cf736853bedfab922
       ]) (by decide +kernel))
       (br 141
        (chk 8 4 3 2 5 17 (p512 [
  0xd14b034f622b504e67ac3abe56d1cb93de26504f7939139d8a5a0a2b52d89c0482bed319593d4ee0623f3b416423ec3ea9492962a0ab61209ec9d4b052b5a2a1,
  0x4e49d1597a4ca320693a2428ca724cc91e4fa1b54a8f22a90a0693a1e1224f49256a4d2c514a593a8f5f13da397afb2e45264e53b4484c84f7899272f452e4f2,
  0xe42e4913ed7a56b44afa968f949a2a429d9f6414a2a0701344127689760b4d2033d5c91f5141f68a3697a27d2f9394549e7b054ec5153b80c554a1ac790ce406,
  0x95c7b8fe8f569414952a424a752b242926ac26ae44c89a62af538a92624c52154a72af8f9512733d2f44ad6f3fa9709a3bec5797a4890123efb1f63ed2a913ca,
  0x4d8fa6047f4487ba4ca313644
        ]) (by decide +kernel))
        (br 148
         (chk 7 3 2 2 4 13 (p512 [
  0x3c0dea7bcacfb1035a85d23c92a44a928a81a4eb582b4449cf76898713b81c9d4f4bdea1057bb46224bc4ee0e95abe2a49c52b25faa324e2974f5adea7d9a32d,
  0x89bd452e2685a0a4bdfaaf28a7ebdc3fa8e53a4a61d6a0ad8acee0e7bc0c52ca
         ]) (by decide +kernel))
         (br 71
          (chk 9 5 3 3 5 18 (p512 [
  0x135453bd44a9ee568c25bc5141c858e36ba297253a44584d52d9fd062e493c7452c143dd72c39877a9e47b94615a5b28ea32aa16388f53f8a31fd0b52c256b03,
  0xd9054d89ea565edcc959372d12b5247f848a3cad4996d2d471522ab0853a8c673de021ab273dc939ee4860f13126889ef1d216b95a9f6a91722e5ea4050729d6,
  0x2d35480a5a58612405114b4d51e48e87d30c24b72b2561f4613d4b620e88d452d14aa3c256a4b495c25933b12d64a6e4e20d0b26deea309312d7aa94b6424b53,
  0x4332708ed2cb6889856a1843e94a5b19c7e9115694a91080cacb652e167f41bdc829ea7e9073265a0ecf216c968dd091fcc240547342a3993511e561514a2aa7,
  0xd45354344b52e962191854a15c68974b51e55a5b1264a909489ec82a6c4892a14a83c2484a45923085268b254743d85b92a3a5855311d54e97010a52d8f67f44,
  0x4a
          ]) (by decide +kernel))
          (br 64
           (chk 9 4 2 2 7 19 (p512 [
  0x9e0a88c041f60a4465a7eb444ab268a21c8907a818baa10ba790fa830fa53a471f6a896d3464bf452962509aa7d2966a90995a432f083939513560690c7deaa3,
  0x6b45688a4c1df67f0bd534d193a124248495f27928244c92d57b01968b9a9653abd0917a8292a4954b018a868a0cc97e8b5504a74450917a82a13152432d07d2,
  0x13979ee4ac7bcb8fd20ad5284be143093b8a51841ec5096d5e4b4bd52ad42949f1c47b5a9430983836a84c9052ebe4ea792da2a06b57a8a52442956a50c9c2f5,
  0x1586e3087d324fd17a4aae60620b03185ee40c49af4f70f74199281a54ba2c43e9a281af43ea54f691126819aa578f73ed4a325faa90f64da564ac9b52d03a39,
  0x88aa5ad51ec8492f1dc84a12949f14a7715c19d264f8e227cba355112f4f2174fa1e4c3272d8bd20a5d1ec4ac7b92a5a0f4fb2714a5ece488985eeaf0b93ec32,
  0x851396cacaa1ed2726c1ee9649dab052962f4b93547a5d10b25aa65c92790a1cda16b26e4e1b8ac2d4bd3d8b53ec3d2ed2cf22546a9f4791ec6d16a64a225d30,
  0x503d40cfa4394a444a513e52d164a29a88c9e5af7096bed231591f10e8348e2a4ac7b9392d0644d87da4c9b90af43ec9b5ea9a1f4fb29d2a2d4fb2f48a9f4ba4,
  0x35493a7ca
           ]) (by decide +kernel))
           (chk 8 7 4 4 7 14 (p512 [
  0xc6471d5a842d0ef710ea69aa16b058ea84fb5487d8ce2eabc84909899a27d9e42587ddc4ba3da5482bd52221c932a48287123a795a9fa54c0c2d4f689abe22b9,
  0x6d7a7a883a0afb1845ea56859f52a1ef2b26c2f4fa938e85d2466d0a2d2e4249cfa9ec1438a7a4f6130313d0d2a09f60af720640c63684d14994b42527212449,
  0xb63d949a1a764ee4642d3bab88494a790d67f8189dc852b1079092a9ed5c4ed4a7ac0c2f4aa3fa8e8e455073d45ac0e3e833ec2846d3e827a4c2e8e254dfa892,
  0xc7ba5a1d5e1c606484a10a584a2408541a5a1ca08e30380ad41c42be97130a5aa889569419ec056a26cbd2564753d818e230ad481949254b5809eaa13e9e45ac,
  0x494a757c552d12a5ad23519532b06156a5b210371eaa3254fa54c0c358f65244e
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 65
    (br 63
     (chk 8 3 2 2 5 15 (p512 [
  0x3a7e52247076a9f657028e0a3096a0c9a7d2d031dc9e162c4932942b89368c145694ab519f93a0f032d85f4589581b83c2c15e9e49d1353e565b0ae8b7b9f68f,
  0x520e10b57c1d6a9f8ee4553f82c0406752e5691c1d295794724c5445fa395e771299dc1e1efb1165a9a203d27444d13e88b2f8391eb058985f0ec7b96ca785b9,
  0x5a943078586713b87b45051ea2254a19cbeb50752960e7e8ce7d2d843cf75297d169d2124594f51d6249909117473b85aa133b1ac81d0c0ee970b1424aa2e0ed,
  0x20e3396c3385b4ac8b16b0b838248fa6728dea3ba942b5224aac4294a143c508fa5abd410c67
     ]) (by decide +kernel))
     (br 69
      (chk 7 3 1 1 5 10 (p512 [
  0xb17dee2a6a514a6940cee5514e14e8f13cf7316a7922772585b1d55e34501244990ce489330b349c453a06324b148d6740c679f93d2bc77277032561e405eefd,
  0x17a4c95c649ee5f03c1724f83abca78bd2b95e176a67702b91e4b838829a24
      ]) (by decide +kernel))
      (br 123
       (chk 8 4 2 2 4 14 (p512 [
  0x4c9d3557cac5ca0e20ed150e0a49d922949510709c762bad444d07439ac20ec7a268f1451560e5793a6a5b07cc9d4383abe9610b3f64ad1ad82960a96b46574f,
  0x5d7721c8993caf859292872d15a515f2a4c944a65aa120ec99389295eb53366a23dfb4b19a5288389d11e0a64dce4e2e468aae9fa070b127829c48610ca0a0a6,
  0x2453a4860247c4d03226a1a469285b50d726b20614683e1c414cd4460e06783acea340d3a505735f938a39fc2c48e4a1
       ]) (by decide +kernel))
       (br 135
        (chk 7 3 2 2 4 12 (p512 [
  0xc87719d3a711677ea17297dabc838bbbd447858d641c68a526aa1f0e3b93b5388749c9d8856a8539ed3af507193c1ccf030c619b0752e4e52dfa3f54b56cee5b,
  0xadf62541e8d2d58e4478583b02b2e5f6358f4859a4e24314ea191f036a190e169d949838a989334ab67ba58b923e21c672ad5c102875c94e4ebf45e833a25075,
  0x3d489aee2ee879fa8efb29c7b24f931536
        ]) (by decide +kernel))
        (br 125
         (chk 6 4 2 1 4 12 (p512 [
  0x9aa5b0b3f47eaa7930fd484776ae163890c0cc7b15827d0b2e8d23b54c2ab5311c4b858a9915fa812ee91ca50e29642eaf533bcfc28b2dbd8b94b69707
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 19 (p512 [
  0x5a0ec9e8c424ee1b127a585d1277aa0e9d3da9c563d46708e19c2386e563dc9cb6630634894a334ad2b83ea4499408a74788723ca72bd038087b24e89b460afd,
  0x2256a5ea8e0a8105b57c8e0228c910d2409273e90b48c53c1606b5689c493a0e193074fc7641c089070653aa73d92741c1f9ee561dc9392723eb5bda0f0b1278,
  0x9491ec915e84881649f291a844ae8614eb94a429d72aad152593850a8b2751c160e0af29c5ba58ceb5042e96b5415468f0a123d9a4385b3e843a8caf648bd284,
  0xb0143ad49493a5ca023d5013242e64e479fc242e8873394b414c902e43954f60d9f55f0b13a538694d54342e0a49e464251114688a12af40c2e4cd93c8c92925,
  0x883b247aa025685c9aa4724b6b53c9583613d5c52d6f1d8b98084796c9e0e336218ac83a02a33388a9f281295110812967e7cbd4a5b0e9f97313083b54b990a5,
  0x659d92d1f1ecaa1ec3d8d33b23ad419c7203a3f05438f5404a2a52472cea79a292a3e49e0a8708e8fa962572727ed1829276493c0e5277a8939f494b460a6781,
  0x33c9c8e8124e61e0f296491f0b54e8be23a532719a4089493b2733c1d422a29cb161ca0250a4a19c273ea1254d2968c9e0a0f65d15447a8a83929a088392741c,
  0x46203092d8d13d67e4a4f56485a8fa539a32b82866a3b0791c0c55e5a8a84a502cd25a3d68a4ea529f14a8f9387d29449ef288abe0ba55969ecce2b4b50912b8,
  0x29513a292a5843e96e0a8f03ec4e969da0e1a5a3290b63da2a7c86729d3a414ca103531941ed0232d14957a8b5326024042394e1ecfb0548d72af1729496b4ad,
  0x3d509123052845090525469808b52542d9f5ea10eb52f4a5a290542466856f54e88717a528ce47185a28113a
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 145
     (br 147
      (chk 8 4 2 2 4 14 (p512 [
  0x29b0d1b0a92948b0d259f5a8d54a5613d4d11a38b50894d8d2d14257973019e949648809ea670b6355466b18716cce41d015193641d5ea10b6c9b390fa1ced1b,
  0x314f89357e1ece5053f34494d24b9a796c1c5724e8518fe57c4d8b2550782a0229227f41425eb29405922bc41cfe519f451dea68a932915e7b87fb5a7457ae54,
  0x162409aa80907286aea316a8090941d01ab9fc1a4be404fe15d4644d452e47aa8b493448495e68dac37838c7dc441d
      ]) (by decide +kernel))
      (br 141
       (chk 6 3 2 2 2 12 (p512 [
  0xdcd545849317e8671dcbfd245fc957ed3e7efb43c496be26d091095153d43cfdf63ed5142503a7d1c7e95940ca4cc4b948490c76029abdc21caf51df687a9ea7,
  0xa93f4d1262292a
       ]) (by decide +kernel))
       (chk 9 5 3 3 4 17 (p512 [
  0x39fc40d3f92c452d25a66a8a3ecd14894553c16a224295ad468a97054fd15a189b4fdea2071f053c163e9f5948a90347eaf3f24ab2bde6a47c254779fbedfb29,
  0x1651a6c41d13a1a6a7f40c9f90729d51969ee818fb564b5474a790c1458a0a5c87b94f6f4766ab0c25429d1aa2bdf619b1341d7298858c15a224545354257258,
  0x1141c90d8c66952b7cfd5e2768396c838ee9b212425ea8394f0513641d9afb3c88b20e7f4d4a1a6a1fcd13d53527d2c45890c1d573fa6b3940d6a43c6a90a2c5,
  0xcabcbc9f40abdf620488a2721454579ea7f296212fbab9ef352ca414fe9aa135113f5c8fb8a8d12560aa95a8ada924ad5d4708ad5d5efb3dd93451474bcce3b9,
  0xc8795e458ae10a8b2bc91438871eb0f1deae1ea89c3caf5388ec4dee797eae41ef4353cd1839215468e28d03538978d22bae4d52a2afd1caba0e5052f4fcca41,
  0x3f7b45c3c45d2c368ba21f8b4fc573c9dc459635793b494f58790f40e3ea72025a9a27d87ac0cfb8f88b27c8aa06334a5b0a1c779f8f587d5e6a21c9525eaf29,
  0xe30f4d8f71f6691139ccbc81a5ea09f6405432520690b54414ce6aa262bc9f95e7daea9b152769597b29f2f45a062d8aaa7e89c1480c55431d54882a1257a2c2,
  0x715390f2a2a49fd0383952b5109414ce15ceefb0af8ea9e8990514eb5888af8a884bdc495aa16c717ba84fb142544fb1c47715d1615d5f3f04d438ee5bd421e4,
  0xa7f434d4a77acb42b8ce28d4f1526a8790f24281a127f20a9b838b10038085762e3a89a8445c3cee2853f28c878ee4fd033ea127f27a26505809c68e790fea38,
  0x1fd3f11653c85030a59a907136990e2a790c041952b29e4281c145783f
       ]) (by decide +kernel))
      )
     )
     (br 150
      (br 147
       (chk 9 5 3 3 5 20 (p512 [
  0x65099a88a9ab4b95bd452c9d4094b4165229636d1898f747ca71fc57daf0ff4b0a523a9e5657c958fc6e02a1149949a24e89525268c1e7626a275296899e170f,
  0x2a8d87b57cad4e584d54551b346624250b07b1fe0e51b54a5aaa6892b41d4b84a169d29f1b928a341cd146c82a0e5ad1bc396e3e415094a4a5a5e85abe13651a,
  0x4e91394d942132f5051e44c9d1fcad23ea62a47f3dcada291329d1d9484465689a96374b68ad48d89d5855f3554b7a88ac1d09a492942c95a928ac1d2a147071,
  0xea64ea365ae7a6ad7c84a562549ed160208f5323c9d4a5eb4b2024adea4d50e4ae7b511615160311898811fc3fbd485a1c3fc6c809ea4385b899848490e858a5,
  0x8a0d854515f1ad5794b1b14b532834595a87010fe288b0d4c2570183d1502415614ebd4675453d656a4a0b5113a4fe8b119291b28d07101526568d96e3e46c4a,
  0xd29457d4b57d056b8d8cd57ca5a991b52ca7a290b28295aba47511a2c04a4a02ad22b3d838a5d2421281276a6a2cac4acfe8eaa34f7a92b192888af1fc8f4ba1,
  0x2ba2d2d5f8090528c80d260e4243fa542d9f42dabe1fcf7a9866c4d0547e8b0110595c1d0226aa496ba7a72f5949491492dc7cafa9653cae36c92122bea5abd1,
  0x1611f5070fad114b0109e9513a2bc8e28d89534aa7ea9c8494e45509585453f91f14314f2bb09
       ]) (by decide +kernel))
       (br 154
        (chk 7 3 1 1 3 14 (p512 [
  0x9adf0f2b7217a8f580866c7e8a5551b9d91fa78fb1dd1b3de57471421ecfd7aa024752b4053b44c7ac7d461431314ad18d91312c7b2bc9cbf48b15e48aa61ea7,
  0x2a134909556d5428aaf7d8a1d856f1393363e955261e53d4984bd4a7a868f91f3d692d122b2b0af7dc044250f3f4a1898286a7134452b2968f80bdc52612095a,
  0x142a
        ]) (by decide +kernel))
        (br 126
         (chk 5 2 1 1 2 9 0x3247d94e64c3cf710ea304acfdf64251327ef564d2c9294a2629529df67c9a2a913f47a5339 (by decide +kernel))
         (br 84
          (chk 8 4 2 2 4 15 (p512 [
  0x394f65226f710e21ca78d8a5458a741e3a44deeb54787d3dc3e82d9547d07d6a29295c6d422bdf616e22cd0faa540c0411b89c450507d8291b88c756a44d42d1,
  0x951320ef94451255ca7c1d5a4157541c53c4c85a956a44c9fa272529282a27154ecf91133e5ab3150bec4959a829134ed6a15ac9508b5c4d1f444ae0fa952944,
  0x3aa1414c925242cc957a1e174d55160b4925252cf75a823b55614a54222e1f211aa49ac252d3b5a9932b22a7ca4a828670d5bd9fc7b42c83a0a53a43494952a4,
  0x47498a
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 17 (p512 [
  0x95e8b3dcb191ebe55d3b1f282b444d99a24acd3e54242d6a9d12a5aa4a89a16d587897a0e0fb070f88eaf22644513a2a52f70d52760e345137b8f79fc2e9743,
  0x1c8dac24091368a5283bdc23e267ba362430756e5f0ba585793a6aa52f5236859ab0511e2748f3ea9a4a457c7d1323e16b510f23dea94b267351136445ee8588,
  0x8dc450f0b2ee8989d4d8d5859137b95f4ed130fb83a6c3ed0e89c6d0b29207f7ca22af7dd5c26d024792f5cd2b57e0ef76680f88e3555f0746c7712b92a228dd,
  0xad42955e047579547f19c23a8d42284fb0f54047aa5202cd3c8a08ca473ec9292acd2967da0f3920f155a89b4ec8f8cd7d9a3773de1e810cd9f88f1a3295aa1e,
  0x582ca451a3c578fb345053c8fb22c454827bca51b509747da0e8f93f7a8a4bd51541daa8d91ea51073ee976b11f2e9211a56b1a2a5328ac94aa16a8f7478a58d,
  0xf41c3460f4b0839fc8b26d5e6abeeae40432abd073dc80a369f9ee8988e44e0ea12523dc8ec93b83f97c7daa68dabd3b236773de1e21efb55d1341c7da1e292d,
  0x92964c3c80a264ea52f71458daae838813450744dee4e483dbc9cc6c9954e1f5f16a649423e411cfe3db54b893a6ad155e1f34b4ac2274b84a62d17ba360c71,
  0x454ababc1b4fc8b11b4389ca2caf7d91b4fcb6a120e2bc5bb9b241fcaf23957116875
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 63
       (br 125
        (chk 8 4 2 2 7 15 (p512 [
  0x8a1287a8b1b19250a9e4f4676247ab549ebe66a3555215aa6c6d0f3d6a3292360bb3d3353fa4901344893d4da81a390f252979255449b22b2987a04573560e87,
  0x528112a92a75364bc8285d2864a9d092c14f91ec675149d668cd274ba3ca041d49f4e91526d029557c1c3561e9792115256cbc52cbf0f8d84543b1b5512fc3ca,
  0x9b878a921287a6c5f1131b53d164e491514c5aa645511529229dc3c58e269dcfc13b2587bd444d3b8787527636a909d7a89d2a4fa66d44cf472127a9514be762,
  0x2b8fd284f521e8dd6d3a15350a02cd25efd09af54083c9431b6a9dc9aaa2544f22954214b2553c790a54d652a1898d51d49324a2f9ab51226a913a2745ba9a36,
  0x48479335152568d9fb2f2124c51b4f67f4f0f22c62a
        ]) (by decide +kernel))
        (br 135
         (chk 8 3 2 2 5 13 (p512 [
  0x54250749893044a75eb0917a0ba4f4e84ed13c925475050d63293b073d56a14b35ad4849e44486e4e8c220ebfd4d6af51ea2946921d6a5e89b274f27eb450313,
  0xd41349d92a0e812131b5088141c7146cf2d101b52a724e9262a3293c949649274944d64a45b54c97a892ca47946da3310d19c9ee04ed14266a2366520ed5528d,
  0x490652756a959d852b54a9244509923293a4246138a927ba593d2533b2a6a8952af125255aa3d4a140a1c3ca6d17071ea318a51f53a42d810be63408f520ea54,
  0x4f5531ab572a7472825a89d1dcd5908ad9aaa4c84adc968e3546a91e4f43054a041fa76c613d40d4d29bda861ad090b594a13
         ]) (by decide +kernel))
         (br 45
          (chk 8 4 2 2 5 13 (p512 [
  0xa593277a87d03ec55aa4ed2caf89a898d113b2593c140cc6b92b24649260f745c14c94246b409c60e15c3e95315c47a589322c7d82b5422d092d59a31a0602a1,
  0x4b7aa9a31c9c2ccd56a41c5a94b0110152a251615ab53247112658992f53f45a94b013e89d126829f49126da27924e20aa55a9034fc899dc6693a3e9134ad6a4,
  0x7ba8f131298391e23d293554a104d14ec9c338eaa93e883a42af0a518c7b4793e2b893295024ac5f4ed3b277aad429602404e249e0a11e94bdcf513c8094a0bb,
  0x4fdea206a3c9511949273de367d15a4f8cd13aad2255e4f54a0e244a0a2247b1c51f81064952892b51e6380892bdc5ad5d92a3b27103056895b3442bdef07141,
  0xbaaf46c8195e8d8af46f0e53081578ae4788123c8529602294814a456d449b83c24455013de8e8b10793916
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 16 (p512 [
  0xcb544adea7bca41b5022bc7cbd4d1c0836a069b4119a20e4950744e52cd4f56a8491d688b54a51b01b19c3f408caa536c1481a3640892a0f2946e12afb254247,
  0x5d408ca12a7b42d1ef55a90120e80d544894b0508f3555a9e87b4548f326022b4810f65d7a88f2548905d40aa2f5a6ad417c875ab44f226a66a04651151ee027,
  0x4464a23e3a42c8182836a046543b4406f02223272be0e23c6568caca188f858f7af88f0eaa99aa47c1c7b95f5f347031314d4944acb32913e6d0d649c5552cf6,
  0x56c8dab70141cad93b83a035514a48c161219cc59128146ebe56cadbdca3a4e828a547e04908653555e2050e2254a0dd271aa873d86694a81194d70710941d4d,
  0x895282f5404296024aa2c2457ad12369a93aa1147838a50a5938aef54e90706c819163b20e7b47880a94af8dad6be332028896246c8d8e487a090319caf46ca6,
  0x5688573545f0f63541acbe218dc57a794595c9c47d1ca39ddea2bd013449a94aa102746e5f3564ea391e495017bad6260ec8b2a3470a9a3c143dcf61e5168f83,
  0x63277aa023460e2054aa12168091e83a3629ead8c4f71eeb0c1e1246c8d9acfa55d16c924ead8af324ee9588f2f835a1680c9c7d21c7b8ee1f9271e51e2d6530,
  0x53c80c9cf70fad12929580e57c1c0
          ]) (by decide +kernel))
         )
        )
       )
       (br 135
        (br 69
         (chk 8 3 2 1 4 14 (p512 [
  0x2a855284c1c4e972324793a892aa687254b91dcaa494224f2b93549d7ebd48383cae4712645ca724ed4d1b0f2649a4ee41c6e4e41f5423ca046520ef746d0e9b,
  0x754a112fd42e12770795c93a2e4a1988a751e76424438f2fd294b57d911284a5c251b4c64ad10bd8aa0a1aaa1344b58e9154455e17224d118ead4af23a3562a8,
  0x13b5296a84a1c4ed2a14a951fa795387d438549f49d296fdb099484857a6b31425fb3d1fa3f572848fd2a54e57a240ba652
         ]) (by decide +kernel))
         (br 77
          (chk 7 3 2 1 4 11 (p512 [
  0x6282af426761dc4aabdf62b67715a4aabcf7899a32922618caf55cf73443890a7b9e4ee43c6c07b071b889bdcbe2bc424c62584b2da844f10256972389e4ee9d,
  0x1dc318e24cd8c4295e1dd3e1f96c870d11dcb67d8371dcbd3d8838877d857a864acd2f4e2b92f62d8ad2543196ea
          ]) (by decide +kernel))
          (br 141
           (chk 8 4 2 2 4 14 (p512 [
  0x4a9735354a15383f6bec3a9c9abde261434b92853cd5933119a335f282888becd138887605fa8587ca0b134ecd1548a71fa0fd43b36ae7c94efb57866becb71f,
  0xa23ecd138905549de6a7b9fa2bcf7438a903cbf5727b1fa7da4c1ed72af53c4c549fa14c53bf5f612254c4d1d3f5a3252965489a942cd2a421c7732942afab85,
  0x4f52908764cce57cd451e6a3f4a3cd6aa12aa3cd67acd1a220b972c69317c339
           ]) (by decide +kernel))
           (br 148
            (chk 7 3 1 1 4 11 (p512 [
  0xb173493e4a58d553cd43f6226a9f2a92c6a5a8e56a7f1598bec2bd7b8aa0a3e60e22a5ca566a2564f1310e428a7409522453a41d1313584c9442ccf1d5a9f6d1,
  0x13d425114542be2aa91fa92942a38fd2d95e1950727a83a5483ab44566a7ee5d0b9d90
            ]) (by decide +kernel))
            (br 78
             (chk 7 3 2 2 4 14 (p512 [
  0x7152fb2070b50857becf25ec7ca864254b9aa8407a53cd5f6791f70ba99dc2a60e8885ebecf5908fd41d4b9383196afb2aaa1928b7a0e6713c5f3dd271de2693,
  0x124c96a6741dea89c9c18e2690a0a3c9050f2fd153271526333a9c3ed0213c7bc2d031eb273d8f53181b94ef53ec42dea7d98d071f649e0e713ca7c48853d2c6,
  0x51d071529d8632a6ae7b905838f738a8418cba7ba0e7909e7ba0eb515e2
             ]) (by decide +kernel))
             (chk 9 4 3 2 5 17 (p512 [
  0xe55ed50cd548a1848fa2453241d275789dc9cbe7b07983a7c25f137da9644cf5a3a0e772d91349c7da264358c7e8fd7dae4529721e5225b688899432541dee81,
  0x870ee43a9bec9386754df62fa273b067499074f86d19ac9194821126718c910935a942b9126d52e91341c9125e1ebd4a118cf27b57822cbc3c9a4ad9f60f8be2,
  0x4a8a7256a65c9e43290e288f25ca441c6c69daa5f62a4fd0f2f51527eb2654cee49897bf4a943bec43926099533b89818d0e3bc7d430438ed8b338a72f80e4aa,
  0xc4c4385b3c96ad19aae456cc97e8c64ecb38a121a1c770f2d585856cf2fd18ca9c2cf62a4714449ec260e21c848f9426a735544b90e21c49585972174c97ea14,
  0x2f515f4b42c4fb4468cc43d4ce578af85a96b52762e94a485ea85a8457c4e4e2172714a84a167914e5e82e96a651fa38a24f5338b6fb1fab0a2a295ea25676a5,
  0x4cd147e3a8a8fb88844963554549529662797e84499c89a842553b899f62d54b1522a20e9f9a2675aa0b1114efd548b52bcb0becd115e773de16454a54751121,
  0xbec4c95252912227271c449aa5425796c8fa167d85054b9ad9d4749e268394322684bece21fb413ed2a7913e499422b6af3d85ac55133467614ebd2951123e4,
  0x13542ca910b4392a4ee0eaf15e455099dad49290b2a4715450a5456a226851c45ac2ca95
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 45
         (br 59
          (chk 7 5 2 2 5 14 (p512 [
  0xf26c8f649f6630bd689161ec5342542253594054b22c4fd16a5d1d077d88151c4d95f0141d92711f62e55352d5e0a7bed431b1019f95e8ba39054560e32606a9,
  0xf8be8b192f715f8fa8e97a0a9f8fb41427a0b3f2ba364bc0fac9444af3f12f1431b7d875266034741d16344335028f7ba6c7a8fa688f51f4fd344573c9351faa,
  0x3241138aa733f22b537dabc9
          ]) (by decide +kernel))
          (br 123
           (chk 7 3 2 2 4 17 (p512 [
  0x2c05934b1929492141cd18284cd044be0e8d9a305928a524c5cc063aa11114bd92fd1275a8a148a26a08a2a0b4b324912be033516b83a566885f2027128d429b,
  0x5056b131ec8d9a2839013445193e498a32395eb58290164cac68a120591ea5ea2c04d1132404f6814a4515a29e87b89a566311e4f9024c9c56a4144794a8
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 19 (p512 [
  0xdc05922649f52c2ebd4d11131edea688d14f87d345362d52580c148da52c9508c911ea29424ea0a2049d959119da8c648448c2cd5194b45aa484a0a9b839f657,
  0x5257becce471357a91368a023e8b904fa3ecd2e51e23e8927c3e51147cb947aa5024cc0413a6340bd56a26c7d40c6708f26447933918d85a932a31f4a94088f4,
  0x3f60268a7b1307aa048f64cec579ea54d0114c68a7e57d7e0b2b1094f63657c5acad3b10595a773525629932a98093b18deb4715e1c457a06a964a5682c1c389,
  0x56a9316a16a9324505809ea6357853e069f324a31263887b5194f5797d42414a31935f0812bd115ad2c818e25788f64cec8199257aa457af682abe9b839f616a,
  0xab18ce22e2a49bed5206e8aa4e0ddf60babc9f4dc1c3d4b9344a91eb055a8f5649010e2b54748296a790551c56a9f16a324b57aa025f5194f11b3d465649013d,
  0xf5088299c27e9695a8c4fc0d6a1ed29648690919d99c4f27c414ce27abd03388a12bc3391ec931828e76a0c0d2719c4f0ce2055e81b24948bda4eaf8296aa128,
  0xc6d9a1ecf93ead4c980aa423d5f1464991705808b19531b7d9c4478f6f513a274918f92b2569e93b1347895a7a22c4c37498b3a448da4d5e61d4663a399c3e8a,
  0x3d55e284a7d94348faafafcac8d90323e2a9fb1b1bb0e7b828b9cf414c7d40a2440e76f5648a108d92b166cb411ed6a14d930116a125336271b7d812b898f69d,
  0x344aa23c95bd60a19593031729a896478fa18751927015785193ecd3d8afc6d671ea7b09d40abcc61f4519ed521a31340429f5f899a2b522668a84b29033696f,
  0x2d44124ad107b4916b1d07118d6a9f142648d5138c91147ba28d25f04edea7b
           ]) (by decide +kernel))
          )
         )
         (br 125
          (chk 9 5 3 3 5 16 (p512 [
  0xef1b41412ca59fc2d0e0714554b9f9a28717caf0388714a979516c248cfcd1438a53bd3c5493a52d946215ea74485f25ea71ea688fa7714a4c92a872e995fa8b,
  0x6a94a314e536878d843c6c8f11bab91b204f5439442f8d53891b52c2c8fa38a033f344621647d1c4d12e92947caf46c8dacf013b8524ba44c7d4e791491c4ee2,
  0x2103723eb1d1cce26ca91f4a096281121a4a9e9aa630b4385714232b548f47cef159f8ab97c49abc53aa434452a22314e4ee9b0ba3699a3341dd9aa1325520fa,
  0x2a6225e8b1c143c96b11389072a45f15c3893254a1d021eb21456521dc225372510b95c448589b55cee284196c27aa046696140a534d4f50e10eab92588b3553,
  0x4338da252abcbc1967e838a1abc849fc561628552334bd896b1994529e5fa810950f65c902a924eee0a57e8509666acd0b59a952282d58ae7f15abc6d0eaf152,
  0x68bd3368a145611371b508a13345d329012749b3ca047aa5e84a5689a964bcf52954e83ca4ee42c4ab34fd1fa1c4fd3c92254c148f890d2e164e51558dfa54ca,
  0x3a0e19b1b1264eaa50b242899138d87ea729d2d456274fd2a65ea72c68a8990de17073d93e485361c49b0fafd4e4a10a144c842259aa59421e62a1754f1b0ba6,
  0x4efd155524936687b2743b91e49b3448a9cfd89aa43348f4a9265093d334e24542f17eae095a7a142c8ca915ddfa2d450a9236b34fd54a1c97a361fb1b52ca95,
  0x424a513a0794a334a5d892651d2f2e54f131aaab92623c9317d575c9135649355d22710ca27437264f664997498792df2f325
          ]) (by decide +kernel))
          (br 35
           (br 80
            (chk 8 4 2 2 3 15 (p512 [
  0xbaf99c21c7b42d6a7a92726af5344b516a4d5eb4b0f63c9a2a0935a595cd594abe21c4d0cd5a9ead519a2e8f5a5ca5025dc53cac4a9134acaf5ad2c4db4636a3,
  0x154b3babc8d97229c3babc5cbde0a648af4245c9b45d40853e17037a849bdd038388d8a681c15a223ab9354859ee5cc1503324809a2244af2e513172cd829931,
  0x11b4250ba58b942d1b82992871093460a770c942c968d824e8392e16b546e962027a8367912c6d1d49b0ba4da04c609940a6cbe20484c
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 18 (p512 [
  0xd23d0910e5195e23af72bc5189e57d2e1628f4b57cb938ad45195e15f27454f7858a3254e30583831a8c589075e95f7ea148193e23aa33dd0e102a37aad5a279,
  0x17a8a38991e2e48f09e89a2449d5f73439ef0b1ee57a1652d2b28c36a044395e5ccd49590f0b80840973277a98c27ccd027a36ad2269664a1e02715a8ad2f53,
  0xbec9115336824acae255024788f4a54f29c2bd038aa174112a5391f5f7a84f86757946f515e12a52c9dea46ca380a9e0a1263549e51c0451a9657bd451a56505,
  0xa0729146578af858af58e76818393f3dc57a0685a1345809315dca99ee53cae365c53f3dcaf14ea393b9385aabe027bd142d442bd64e8f0f64783b5794a4dc6e,
  0x2a38af95c14e30705d519265790919caf31866c9c4fd0366df4426975923a2055ea585bd4668875195e21cae4950315e81c544dc2d020cf274792b3dc579ee95,
  0xf78e99e3657ae44492619d72d1afc4c11ea32be96958a31022189f4b19ca594b2b54857ae5291054391e33a94438f75195e504ce818587ba1257c45472163da2,
  0xc2794628cf62949f8593f8dc148ed064a24b2747442d1e949030595b449e94757827a1c7b23c49abdee2bd4e11268a8cb910eaf12aa2cf64e14a7b99c1dabc0,
  0x6bc394e46c8da3c4f9528142e0aa515e81a167ba3646d0b8288f46c85a4e8d8dc5189e8ea24a724e8dcf696870a38ea0a3de8642d033dc23b09519f34f10b7bd,
  0x29688a8c11f11a0a972b50c24e3647bdca18812e6675492f354e3472167ba36b90e22768dc9d262053eaf102358
            ]) (by decide +kernel))
           )
           (chk 9 5 3 3 5 18 (p512 [
  0x38d524e54a54a49a32f172a583a8429caf21c7aa2cba2bca722e7221dee49c631ee97c068a20e5186e4b1ec8b4790924f2b56ca78d897a4e89a1ca794b243f4b,
  0x82a363da1e9e0c62f9ed4f2705d83a0246d92a957843bd497a4e7b9f49596251b4497a2c958d66894628d170707b24e4ea709f1ed09579a2818a9518f5405165,
  0x52a6a4fcee4bc8f7e94ea3bd47b9523593d4ec3d9ee8f4ae2213e8e1523c942f782c1d1625e873dd1b13f3d51155d0e7b925295113260f0b2861ee0e21ece0ae,
  0x10e388bab9324649942a5720ae2fad4c961d1e4b05746d0e2b07b5a992839012d4c916b071b93dee25e4791d1b50eb514f53cad3113f4392f3dd0ba1a570127e,
  0x4ee8394741c6e5394f23c7aa229e90b478636aa361ed1b649471277a8862fd3e0a8725624e9592c3b7a95c82922193353f5ea11f2b80a9c19aa2c9c970751901,
  0x51724b0a93d88651d1ca50f6518b94a93a1ed12b514ad1508751eca50a5859367913e3dad55e5387ba6c52a84b523f6309a3c8a78e93650b4416c1d17051aa32,
  0x6cd49596344d5228e4e1d63747039339ee51d1144e82808f72147aa8c9b6887aa0ea31ec259aa5c88f28e368508f1d4bd1a49644e2228d4a8920281946955a92,
  0x21745584a92e42be4e44c6342e8a2a6c224f1d8dc4427c339d5726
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
private theorem m0_sub_5 : ClosedState 218 (0x2001080000800000000000000000000, 0x2000000000000000800000001ffe82a2a0000000000000000000000) :=
  (br 69
   (br 142
    (chk 9 5 3 3 5 19 (p512 [
  0x42b9698a53fd369acadea424388b2508a6c0ca34cc5d82a72514ff7eb443fe06bcbd6321ec51606829a61ac1f49a1419d1997bf461cb946545a5bfc91c6e028d,
  0xd343d4a90ae66af502a2154a15e79499fe1fe712ab074f4a115f07b5c8865683895bfc9346d07194e23fcbb05126f910fbda76fd6893548490bfc5ca743fd6a2,
  0x3e4ba8f5a885274a55c82590e2e56349c1e421a31f7e95e58933098a92ff95a77038c91f3fc52cac3463eb92bc6a8f93e8aab14d92b1aa3993a8fa94f91033f4,
  0x2f23897b331423fd075297a5347147c250f0b95a86d26d4a54c44fd0b52e97a9d688a9af5053f44493ed525a95bfc18cfda595ea580c647c9aa48ca525e8fca4,
  0x1352a4fd1fa9d295a28a87eabcd380901203454a4ff1015caa7151a72d0e254cce56097809a2bd20268a9468a75364444f61ed1404d39dc7c529094157a17b2b,
  0x141d0632f2b4bbfc4a552285a62f536274bd2952968c3cb4885356467ea0a1c4a914a4da5c54a85a2698295a6a8c0c9b4e60e52c4bd075caa64da52d146e1f25,
  0x31722d4a54ad0114a5a93a28603213e5a6519051aa4e9628728c915485ec84a957854a02d31e4a34dc1c83a02256a1c050720283aa56a15301152d1508610e30,
  0x26cd0c14f91352a55f5aa0a57c9b1524dcad439183456b4b40c81a972b4bc04d
    ]) (by decide +kernel))
    (br 70
     (br 141
      (chk 7 4 2 2 5 14 (p512 [
  0x5962bd0c68aa02a97f83726c4f1fea93e68e17b31152578671d886ff51d2afb20aba9627f8af3fd5227b159c85ac04a142c7c9c9523e5214646aaf3093fdf70f,
  0x61d470d140e03231368089b2d4d584a625bd7a4152d174a52d531579357e8614b43
      ]) (by decide +kernel))
      (br 135
       (chk 7 5 2 2 5 13 (p512 [
  0x5284fd1725ea7cf9bc9212c49abf4f95485a97aff3552afb1055c94a849fe2e53b424ffbc90554b442c49a3c85c96a6720caa3549d7c9353e53e2e5073fda2f5,
  0x17a5a94b154146a8a6af49f3543e462698a89f7e8bd17b1
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 19 (p512 [
  0x4883ccc4bc8e970517a9a9363284bd2e027ac552a3d418656838fb5e92a35552af256a1a5e320718ccad452a448e3efd11948c7995a3e2332b47d625abd606ff,
  0xa841e3f3368857ad6022029725648d0968a0e2f4d141ccca60977da3eceae4c91051ad7252e02bd105485722f602a908fa865ec14fd99b44d20b557c046892e5,
  0x7912352d1f7a9ac47c7d465ea68ad483af4be25e6b24c42906a514a25e6b13d726497a10a3c97a27ae4be818086334c5c8ca8f8b9324fb450d63daa50f0314b7,
  0x55e69cbc8c95e26da7636427cbed2e41d3509a405193eaf469942f98ac2428f2b7a8d312b50a3e204b94656a2e50747d62f51197e94b82b446e34c9f0e27a8f6,
  0xc1c5e9f295907519052c5a62bc5e8e2a3bec50642689625ec1e9626cbd17a588d74510264ca43eb54c24bd071ea83c8c2f65683962a334d0a0b3014647d3d43d,
  0xd4ba9c8989eb213893c809626129e7ca02a957890bed4f345014b6322a4b927c8f9f6286b5578b57aa6258c8420cfb57926bd8a8b5121344a17aa04bd17a9d51,
  0x5ea50a55ccc6022e54717290c04fd1a6f97ac54588339aab9184a93e4b11eb31173019094f09cae4652c642688909a3392c4611dbd45abe45caf66648490a5a3,
  0x4bbd49d34ca09ea8c8389a74590ae63f051722e447e8ad18c8292fba2ae60afd091af5315c94a294a1121a2ae5318f8a2a9e3ca044da763ca9e358790ad26b91,
  0x12127cab92f1f51c97a8a7a8519a7358f85295eb52f65b013e4579a24ad357a8b1266a7ae4a79eaaf91863642f58c88ca42b923290bd68e404
       ]) (by decide +kernel))
      )
     )
     (br 126
      (chk 8 4 3 2 4 13 (p512 [
  0x2a322761e3d6071f688a5a072f1ec47d1597a83450795ca3ca5b560297172a5a0a5251f43cb14057a3d47a9018fa1e73819f223d0f275a209d68a1f1947dfe83,
  0xff1907d64c7e06f511e25ebd2a42bd7afb34cca173033cc043fe460bc958c943254bd87b4423e97ccd4b43ca693a4bcd54492b355e9ea7c9452e49d13b250718,
  0x81829948ca627909b97a0a7114a3ca542e53a2e4e21c4448bcf264905254c9548bd4fcd4428c91
      ]) (by decide +kernel))
      (br 78
       (chk 8 4 2 2 4 15 (p512 [
  0xe40d050f64f9c4630f627d4a38ae66a3ec9717260a1c91a7c4fa422d4c131a944fa42d501bd760aa094a242fb40c7d60a063210f27c849528c8714a7dae536f5,
  0x5cd2d0f46df63e93c68c0c1744f1c5f6978c8304b946cc91c60a43becd14dc244f882c8d1f819f23ec304d26aa9482a06811f68fa7e4240c8520a7cad482ae61,
  0x568f99b634b58d919999334f47d8389a9365494212a671dd6f8d89ea3f334bbedfea7c1431be45182f7172f514b97da9e1c4d11aa872424f9ff0505d1c53517a,
  0x232fb10e21d4b250b94f92a3d946bd3
       ]) (by decide +kernel))
       (br 141
        (chk 8 3 2 2 5 14 (p512 [
  0xcaf4b517a54b0357578a94d454a6a8aaf43395e957f83cc56622722f6be3fc6723cc71917a42a6d4b1f17a494a91f2d50ba5884f3c92d889f23e552bd7da0b0f,
  0xeeff04d5eabd5206b224e2bd0ff415214bd822f48738873429943692a794dbec346028c9012a60630f5f12d909522de64a6c39abd7b2f137477dc8c1e5155e83,
  0x125cd1c7fa8e4f8ff4bc8aabc7fd252b5e96d272ff2f52d4f5259087fa123fd2f318732bce2b52e46492a3fcb9294c64bcaf3fce2bd9a897a62bd16a648bd498,
  0x17715268a
        ]) (by decide +kernel))
        (br 135
         (chk 8 4 3 2 5 15 (p512 [
  0xabe5212d4e210abd4d8fb2a71926c428855a9624dbe42e536bd17ad183c24071a5937152324d9351318ca6a7126cb98aa22bd17a3ea522f622a916252bd5f6ff,
  0x4cb94d5077a8f51478a9477aa0eb94a63f3b09b7a9250daf5415724c652d11aa5a95d908c12d53e4d50a354b5484b8a5335464c6172969eb210738caf4852a86,
  0x529b4819218c9363ecc92be6a48483905357cd4c90a6ad540bd45e94a4d9526a8af4b42324fae62a96af49ab549092a698b4c649b4f93588a95f62428c9366ad,
  0x90a93151111f57229652fb2427d9620aa20a066d5c8
         ]) (by decide +kernel))
         (br 127
          (chk 8 4 2 2 4 15 (p512 [
  0xa464b1284b517a4a95f01969454646492f4912d99cacfa81aa4162bd4144c5115ea6a7120a8aa145e92ad515e356ef3d7d89e8db211f5ea10a258b29748da29b,
  0xfa126b52e4daf581c643ecd14ad6a7a9aa54ca53552a354af52d7a07b7dc844ab44bd38896cad872425eabc7aa8e32254a581cd45a895a0f4b223332025cc557,
  0x2228accd034047d86195839bed7a50d2b4a86b20c90bd5462e4a5242f54a4809727ad1c714ed234b9a229a2f52f2b4f4cbc8c18c
          ]) (by decide +kernel))
          (br 132
           (chk 8 4 2 2 5 16 (p512 [
  0x51ea9f10781c64fa7104cc61409a2c152860c14b14c4a51ad7a162c11c46a9647c9acda27c439726a9315eccca3428f907158983332bc455f2f51464fc04fa9b,
  0x622e5ab213447d92140caabd83c644d65625cd33ee5e4660e1073ed592e8946499e9a2424b912489f26d6a8b5414609625c90e304f52e66a6d4284091ef52e4d,
  0x780b4c3455d9097a2f9679d8f557891c0c9db4e9e324977d89682be6a64d4cb95abec0e69d993332bdf6bd53c9a8d57a84ece6a5bee6680a7c5ea9ed1978b11,
  0x25e4949f40d3d485eab52c4ba284b8982fb0d64ed9d958b5277257dcbc3e4a57a9123ec8928582588b13548f5cc1cda142b54ac5a8a58a99292bd4b93e869355,
  0x2bc4f45fc5bec2f8bd7dd1c27d4a284895a96227cb10ca44ad47a93e7d9f2859e86aa4252bd4a1
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0x8c14fa05e41a04485f264a3e4a63260a6a4d572f522a11fa987d3493ef5445a647d192573531a948fa9695983053688fc6490a470141c17c8fa0e558ca957b03,
  0x6b508f47d6a60c65357aa02294122a53e487205a6f5344415a31916a9a8b116b29514c1529767a24b1122a6495d1a71f8cbd40b91949440bd5a680a9447e325,
  0x96c8632102a525452a0eb122a90897588a5205a73d2e44a95e609517c9f435495909f28a8fb1e47d25666579b5362bc5d145609730529a9699248573199abd41,
  0xa5da33123e8a8737c8a15144ac150128e8fcf46a9b64225f1528a54d292554b8a91547e672b07396a7a4b653215a8949aa6d5c95d4552d1628f20a97a7c60a82,
  0xcec958b50352468cc457a36ae4f999946d12022e496c447c95f0726b195e8fb1f45d4b423c69a7cc99590740642a51aa8091e484b15c86495e4bbee32bd8a896,
  0xa4d52b2a62a7c8bd2322c4954857aaf34c9089b24295b4e2a57a963e9786ab4c958d597a3ea288fdac7990abd2d136a5808fb4047da035322a919472b152f983,
  0xf1982b023ca5e4652f4d4795aa04a51195a94b291f254c045e9a62a6838381f48f26d06bd2421f4bd8acac5486855f2115e4ce3ea3c549ac457afb4068ab926,
  0xf6bd21c9ecbc60c1c2661ee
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
    (chk 9 4 2 2 5 15 (p512 [
  0x4792f46120e30a6a13e96555a8279625eb0485182429fb054dc9c428f92d4bd2e5f64d47926a30954d61fa698ed3b0f11e49e123d50110294c650560c0ce683,
  0xf520f03198bbcbdf63ed073d493936850e25e9729d879e4e67b1822b45cb06763543b27422b0f90a56fb4043d64e32e43c3df6b50f987ac5a624258a6c8297a3,
  0x6a5e9124e8851022d49d5c93b2fc3dea2d43d56a81444fa1c5071051b4ba182712750e4990540ae47d21e4bd0724e3293c244269607e3681c04879f6f502ec04,
  0x8790a0a54064ec12e60a1aaf5405110fd8f8fd1b60256cd46a92f7da36356023bcac6a8e68f9874bd0f1b5f62b6032125e7c8a52b642b16991a9b10734405c6d,
  0xcf5818911aaf50b553e46819ac5e9f23f4733e5a230471344bd2e6571b938829ccd54acfb8388d1195cbd45c96a5246abe45eda45cb0f359dbed1b87a4c7e895,
  0xc7aa3f0110f58df69391b80b04246128fac48f8b52c44c92f2b61211ead3d54b2114b357d9cc16b212429ac65057d83591c7c8f9bb8f9484befb0b52fb463648,
  0x5f14a4790f84be
    ]) (by decide +kernel))
    (br 149
     (br 141
      (chk 8 3 2 2 4 15 (p512 [
  0xea590551b4482864a0b5f11f4c6be6f809510ee8aa723dc7c82cbdf62a48acc4a551cb94243052a909525cc05a623282c9cff4bd570ad64b4d460bd23c15a29b,
  0x122a3e94225471484a9339052a4675cc4c5e8be1f2b511a49e0a8c9c54d3e9a60c993b4c6f1ec5451a4ca62bd0ce22496955789548a8c0d2b5172489bc5c9ecc,
  0x1c3564e49c8cabd7a29ed31ed27818af15e0d2af8ca0669a4c7b4a8792545cb4c7b2445ea145797a81aa27cad51a24c93a9a7f92213c955798c349a648a3d530,
  0xa91526aa4c49e5c548ff2bcf6a28a9294afabc7c41509359452eed52f5261f250c14f72f1725e9052549612aff424bd3d90969d
      ]) (by decide +kernel))
      (br 147
       (chk 9 4 2 2 5 20 (p512 [
  0xe848a55825897a17a56963657fa8cd63d45a8f540c5451dea80c84479aa3560319698af5446b22234d730708d8292249535a88ff2465a65d1357c0451b45534b,
  0x5d7244410590896935792e3d90796c045a8c14d4c92268ca2b2d5187b4b87b4ebd52a4d491123535847f91d1a4a3244c6976890116a239253fd26d11ea34a543,
  0x53d4d10d14b8a969c857241cf526c5095e17ab920c86970f53456a5e8f52b4bd41a8e269d0af28c579061dbfc2bee20dd214563260d843e94b5380919514bda,
  0x27a58ac26d698a1495192be34d1d80c84d10824daa31354ae48c94a5a852b4ca10fa50a5a82e5c3da8a1ec817c9a234c7b4aad5ea15e305ea549ec993455a153,
  0x4a323c529224d9471d212a2c96322d4c126c911465843d4bd60a6d029796b448289e414369024fb98c11c468a06930da4157a7b2325ea6d2e44d194055e27af5,
  0x2ad1514b4c951897479aa26d5e25a57ad4c1a29512bd3d3546092d4b95e957a8f51ea64906a316ad556c4c475517a85e9fe9728c25dfe2d4b147c260a12eff51,
  0x15485f221607455a8359457ca044ba544152e515f29b58bd412af5295926a9fe28af523aff152d55a8b516ad55147fc04f5968324b17fa545152a3fcd590c063,
  0x3195e9729502bd0851f4a48e2811fe409014152d8ca2a34d1990a54337673792e90c0d821a48f484af0c63c91e9515e96a06ff0c63c846b4c9747896a8c977f9,
  0x9106a8bb051f4a54553d6084b051abe0aff5aa5452c0c5aaa44a8a30a33fcc652abc8f829032bc92a547f9aaa38c8d5a08ff1ff3d968630d5318ff35736a340c,
  0x2056a508423cabc
       ]) (by decide +kernel))
       (br 153
        (chk 8 4 2 2 4 19 (p512 [
  0x541d25464699f68cc85528188312e7b7aae453cffa19462f4979a952305093fc8fa8d360569ec937fa5ca35a8a2c7c92c251141e5a515532e54f4c4a2c7e32d1,
  0xda84dfda6a89522f426d354abd42c5ea7dd168f2522a819ff1d22a8495d0c92c536338befb29f037a888cc49a95d82a2a81bd63f190ff26ca69622eabc897d94,
  0x632120e4a41f696a048f53d1f4ab4d5f7a9290f5a3a856798c546a8fbaf92d3ed074d9a625a8197b478ac247fa2a45425dfe69cf47ccc5f7112723d46d4247aa,
  0x2a2f934ca30ff5788d4d4d31aaf97ac144b8770314234d050d56992d1aa7f93ac111ab182a55037a8355a6f940e
        ]) (by decide +kernel))
        (br 150
         (chk 7 3 2 2 4 13 (p512 [
  0x62f5313d4d32a45f1077a9525ea3280abe97471eaa288f548b520ba728c455ea4dd4d6120282d16af1f07a143192352e24d5e4d45f5457a2d4ad3eca12bd52ff,
  0xf67adbd614eabc6991d44c9b5853aa30579465f496964d905405534509b7aa32cfa025149d3554612af522a9da128c8f97ab547a921abd4c82a327d93154d15a,
  0x7cb55612a4489522b53a9b12a2d55a1
         ]) (by decide +kernel))
         (br 165
          (chk 8 3 2 1 4 18 (p512 [
  0x65ea405ab2f90ce49491923d534a5ea23e6249507898af12e304af212a38ca6b4707b57cbd7a2260e8d550abd525dc2787651cbc7b51e061eca323c81bd69f15,
  0x27d97aaf8c85eabd030954655e819a72fa18af59d2534457aa292c04899fe82c4553211ea92aceaba9e978c12bc414f557a07670be3d5463d606414f557c1c5,
  0x6897e5e0d6d328d771ee0f031fe1f6bd2855e4b89728c81bd4af356a216af52ce92c14bbc0da650450a5c44c689013d4c63d92d2e51d1c2cd5c51cbc97b4c98a,
  0x4bc648d0fb4b9469d26a48a320b93d96246d1d2f4bb44d31475444093aa8a6aa37f95729e28e02
          ]) (by decide +kernel))
          (chk 9 4 2 1 6 16 (p512 [
  0xfbec831824292f7c8b1549724ecf94bd2e51c7a95e951624aaa6ded34d8424fab52f44c8d37ca06f509b2a60e8ca272926a7c9a6d51073e5037a92225a3d4715,
  0x770303b91abe238a2972d37aa272f1292ef032bda650c5aa54bd468af34d5307498713e48d23258e4c3d4fad320f03419051635518c7a9f793232a78bf033d88,
  0x46572f50c1275357fa9f05496073912e2f84b3ec205ea47a545caa6de8192f04f7a95a609015c97c254a983dbcd664c4a509294b925894a0a4b2bcb9b7b4c34e,
  0xa58c65fe7d2761feb3aae8fc65054bae4f703107304f97a9aa13af53565e27a5abd53b2e48ca0a838f97aabc829a234d2380a8eae7f82149d699356088154535,
  0xc23c80a0e8d3692a16a94982f54097c699a28092e23d3b838977fa4ca7a76b991e3252e1bc977fa8c25cbbbd5fe833586706716a589a6329abd43d5199da9e20,
  0x8e50a92af2127aa8cb3d360a574a6c05ab2f136579a626d521372334e5f1dabc848c897a9e5f698de51cd3418ce41cc67f851e76a793b2320e8332e41bfd464b,
  0xd8b13090520a57c7d2f4b9f241552202a98e85abd53b3e482aa452a0a0d5ea1435d8384f1f27d9a6978f90554abc8fa0a68a0e4c4a127b1f7aa8c68a028c8f52,
  0x11120283af47aa0a3257a445191a2649ea7ccbd2e2f45ec14b142a8c929ead30f583b26133454c6ce9
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 141
      (chk 9 4 3 2 5 16 (p512 [
  0xc9268d2846f689dc244b98c93d48c93d3cb99471f82a3a5cd1f1ed5b928a14bd31244a5172649a6fd16a5093d698f71d0b52863a48a8c9ec942f57252c7e0303,
  0x1f259087b19c4d9bc8d1369307b329a6b15484d8c66f19c735c8670672bdf626271a8d248c882a4afb1bd7a69882a4abd47553211317d873609a6f98085f43c9,
  0x221282a1eb91578fa12a791f23f0f319cc52d6a41522a30c11e60a1275e9630551a6da35315a698952b562a2a6222aaf26c7324d7a1fe952844d927352c52d2,
  0x9415363ea7a8c3ec673d91347cfb4c482a3ea34d9a64be3a26522f913651a8e8f851a6df26989b226339468fc64d34a8672e531494496629d9ff1f44d1d54c86,
  0xa34d3147caf7c9259097710fabaee7321e6f0b944cdf4717287279134c4ff152b799456913249bc7c9e4c69b7d87d0d682aa48519212525319eca6992672aa47,
  0x7cc5a24f06f5e8bd3da422e50921298aee872427ca1287abc2a5fe234a91ff97578549cd0e3e4bd1fe40a248f21eaba54508b9274892e8f93c9134a99cc67b24,
  0x5e23f0590ddc274673e613477d93b0fb4d9c54d0af26c1bd36715357a324378f264a6cd360915226fb56be4968a94c53b8fa3a89c86020469bc829cd371f2468,
  0x519bcfb34e3f0126a3fd4247852a850f89a022e4a308e1e4e69b8fb4426d279aa425bca92629ee2d0f152425212628a90f84cd4e69b12f7ca1e44cb99ce1c4c6,
  0x210a17c8a15497d5450f324398a99aaf430a2a89be465d57828a52e57b2149817c3d574dbec54ade484ce699f249c57ee657d05379f6f93fd218984dd7c44d73,
  0x11917b51285
      ]) (by decide +kernel))
      (br 61
       (br 59
        (chk 8 4 2 2 4 16 (p512 [
  0xfb7b2251a50ae61e25cff097285a27c95ef51eb079985eae47aa9e7fccd0613aa91f2c109d2255ebd7d99c3d5631eaa78d283095274235eab91f5fe9741eb703,
  0x444e9aa2f6cafb2ca7dc06a64cc988d74b21e9b1a4828d62356264aa4998c9348fa957f88caf457bec4abd47c9f489c04ba971ea0af46a32f51525e83fda25e8,
  0xbd80aa4249ea0faf53089d3550736a02f920a4e63e3250505124cb168d6dea52c90a2b7b07e99282d1e96b190f52ef7398993506c93183397d90f0c44257240b,
  0x4e4589394e91a552025c91a4e9b4409324498452e0a2357a9088d2b4928ca56c860e494650dafd1fa5ec544697a89c15f60da8d20a
        ]) (by decide +kernel))
        (br 129
         (chk 7 5 2 2 4 14 (p512 [
  0x1a8d0f232a8a0a7303ebfe3246a5c4095a5ccd63ef508d7aa3220d0e424f51724695237cecce3248ed0c455727ac3c7a9bce707067418b54b8bd1727325e9701,
  0x4c94304b182887c157243c7c90836c74988732773f192361e43c252c92c52a59ca3485031921f519d8ff9a8814bd572967306d1be766749e9e182831bc61c8e4,
  0x43c25ca33292afd425052c643a5ea7a768
         ]) (by decide +kernel))
         (chk 9 6 4 3 5 16 (p512 [
  0xd458c1d2a13a813544ec25315e8890b33516a569095ea5da30f20e2d49d7aa022d5122d4392745d6885d324d15e868a74b5408f913a5681c569a4bd4a9e4e663,
  0xb609550e962363d1f56c4a9f2f54b9134cd924707ccbe12c7a62255ea7f9352f55759c1ff192b6a7134be96fb2526a9073d53a1f2485fe98bed521f3213fd313,
  0xf626aae92a68bd46897ab91ea5c947070ff17a7d87becce17a7a95251893c84bd64d2caf26c80a3e899013d69647d4b56c28da38f1b91e12a41134ce9710993a,
  0x11d4bd49939fe20ab92be2628c12a189647e23ded37010ba209052d4609725aa05a247cc97cbd52e27497a66bd2ca1ea98be4a92e4bd99a6c4e92a3d5f25e9a5,
  0x54e5ea80a6df22b6f541c7aa0f4b40445536948c91aa871f2f52491d461534b0a9a5c14b513a88909409fe1fa84c4c5aa33335c8549c4792f47fa5496a04d2d1,
  0xd8c3cecff2127fccdf63e5ea671623e47cc1d195484ebd4ff4a854ced7a732322a51939b461f5311a4cc4d93a3f41a1e23440505468fb4b2430f5489ace4ad16,
  0xa41e7641479579bce61f4873fc2e57a409eaaf0af3455273a588fa34a90a9979ff4b1ea4c6ae4265e7fccdf64552d3fc552a4468a647c7d3ecdf071aa4ebd49,
  0x3ea59fe274d5212f9254ff2a61efb2024cd5720268dee3e8386730f5f1074188f275bc8cd5e764bd07ad8bd2e43ca0a6f06d4dbd55e0ceadad447e4e6891c41e,
  0x2f49550d21083232a08f31f4264ea5cec878b528d0f8f8ada8caf15e64a1e9b7cbd42a63251543998a29ea7ccce
         ]) (by decide +kernel))
        )
       )
       (br 129
        (chk 8 5 3 2 4 14 (p512 [
  0x352dfea312e3f61ea7a4e545279288129f975dccba46a5aaf0f49dea4660214a46a04439b63e0f5399592b26d9dca434dea9397a52a044ed275a8ce5ea3e0e83,
  0xe87bd491c9c9d92383a4f0940897d2c6f4789719ca095b4ec8210f4bd6d72f57fa4c47c8e9392311f39d6d4b94867304b515183a6b0949d021199dbd4914792,
  0x11d47c9496387a9e254ad304b915a46c863ef550cab858a027ad155383d2c41cd15a84ed5b0720ed10d35a95293d14bd39869a874b16b2756ca5c3d72344306
        ]) (by decide +kernel))
        (br 59
         (chk 9 3 2 2 5 17 (p512 [
  0x1ae4ff0489e5090dc575690a730b939a4e1e21887a3ef525cc92c458972a923af969810a1b3985c9cd270f10f324b1162a92e6427cb4c9e2e4256427cb4cce6b,
  0xfe5c89569c05524645e8629cc7cff18b8f9ff2325a84c944a63ea982b4cdfe48c312755a4249d304e24a5533fd0a2c4951625e9c485264589e4e70f68a6c7f89,
  0x4d51f999a62f61e4548fcccd343dea971f669c05f24bc4a90e949626acc42bc738aa0aff1f65c89d9c905918b17c85ca057b071727d9153f50712eb92161f131,
  0x4ff578af13a274852c5fe4b9ce1efb28627a4630a7307105485636a9ff015e87d2b4fb2a6272fb97a9ea38f583ccc60962a7a86d31ea1cc569eb534ea530f143,
  0xd7a1fe9734c7faa642266f5324bd44df29316247c2591a4ebecad5788fbd4af698608e71f10258a4afb3252e1ab312be020af144932cc3c3fe460974be8a7327,
  0x1f264bd4b113aa28f97aa12730c143cb169a86454b14689d154fd2464495a8d14a8f95e7fa5c7c909409aa23438c55117fc3d7a830ff2947d0976ac3
         ]) (by decide +kernel))
         (br 53
          (chk 9 5 3 3 5 15 (p512 [
  0xd58badb4cce55d4b24e69a96f5519194552111553da72f3fd1f08cc85594b50616ad12a4bda5ad72723ac5a4e11af52b433b45070fa995b107ada8d0f3ecc63b,
  0xa22664e69a0c49d4b5a992a30796990a17258a6d52264939625aa05f220d7a2028132441c1d47533993c93a9e2a4830f97ab4d0117aa19ea1eab59dc9ce643c3,
  0x58952d30fb87946939579d8aba8cd3a999d0224c89a1e498235265ea1f6754e965484b21a5c4091ad35c8d52e4d109b549437cb4cb59a7274ec5aa1e549a74b1,
  0x7c891548932f4b117a7d12e8d4a8fb162f515a126f55a962f909b428faa9106484f5236ce226a32bb465226d092d4b3922d12ce49df226cb190bd47a90949df2,
  0x65ddf683a4ef91157da0e93aa5a625c68a6a2c5223e8574dc9d2f2aea9d6cab85511d234dc7c939a61f49b34d5ba9c1d466312e89a1233a0e7d8499b451af4b5,
  0xf9f23f4f04b932409c61e69a0c7c8549f2fb979218fa6c10790a6b134be96aba8c7ca5a2f4713c823a1e7f8791846d5ed2d0648c7dc3d363ec3291e6092ef52a,
  0xa952c12d4f50efb978ad9ce3
          ]) (by decide +kernel))
          (br 77
           (br 144
            (chk 8 4 3 2 4 13 (p512 [
  0x555a4a53333162608af3d52ad30957a95a2e52917a56a74e70f278c62a75713a5ccccd30b931cbc544c6ff18258a220f5abdec9f0f4b839af495264ad21552fb,
  0x8c7fcb6622b4bd0c15e972205921aac11e633270c94ab4c5c913238b225abd3246a94647164c6af8fc042755e0ae37b04b121d2a5bc7317b4093a952b2a18bd2,
  0x98bd5119190f263094465a2f6320f24b52e51c7c93947194960ad102e6477b54e4e254af8383190691c9c93b4c2a5726495e59a194311a5eb2450c592a58f31c,
  0x4b494ac63e9884710e34d4a4b89758c7d2a5cbd443e623e4a92c82c61f1f7a887a22bd5cc4c5485e95b1f1660e4a84b88e58c7d137ac645e962304b10564f4b8,
  0x2fc5525152d30e60b93218c3c254a931c8c274ad6990543d7ab910f
            ]) (by decide +kernel))
            (chk 9 5 3 3 4 16 (p512 [
  0x92122cefd9392799cc40929da5ca9a76a39389712e51c151199c7e32102418f2c12c4589c43c8de4cc794e8134ce524f08ea0ab90ecb1418714b8b13c9ce1ed1,
  0x4e446672d4b91f06f1584f18c5e9c485398516a694c7d472703c90a732345e982a38f8974b64b338293b13b4ce4f4309d409fe10246aa69d3fd7a4a4551e5625,
  0x2f4858292a43bee6a2e4f9135649a620ad38a834af4ff96d4c3fea6204ff648875c98e02a922680a52475574ccb3c4489c24bd8f59493a4f23e44c89911b598e,
  0xdf647c8795a7dd4e0e73318950bd939a6d520602f91022bdf61f640992af4b4858a8fb0c6278d582962afa48454278df255785ec94d598bedf2102971153e61e,
  0x4409329488aa12c12c5a651d3334c40a0d2e25ed343c40ac487af4e64f7d90f0fa20a87a056247c7d64bd47a97a445434d666fb21e1f6264ba3e204bd1625ec3,
  0xf1024192ed53fd47352a66490f13a94c7c30992589f4388851aa4ea5b1f2128aa26879f582234399f5628115eaaa1e69896a3ad33e9b5ea2bc9934c57b2440ac,
  0x7257a0e5198c569463b8a91f23ab189720aff60913848993fe5b2780d4c8aa2223f273fe022e5532827f8715cc3c6a9235cc9e26274c11134055e879c60a24f1,
  0xa3568ec93a2aa8a1249d6354451c2483a3f8f319437fc04bba1e83a662bcff55df641d1328c899cc25df657a0e5198c518ee121c46d12e899bca31f6730c1879,
  0x7e92e6abec82ae45345f0921213397972af43df7672c621e977d86d83946630
            ]) (by decide +kernel))
           )
           (chk 8 5 2 2 5 14 (p512 [
  0x4caa888d5525fa1cd533884f4686919cc70f10e57a7621caf4ee1e162873193951d3b18258c3d024246323ec95166a486861624a55e3b21c630c71346be506fb,
  0x6a2f4c63d5314247a8f984a324f1524268a426536797a0e4544549ebd17a9dbfca5a5f2987c852609d33286bdc1c46a2b1f28e23aa63fc7fcccc69714a49a2a2,
  0x899924aa34a2a272f172839fe4bca694a634b9673fe1e22745584534713992ed507631a366abd1352c24bc566657a2289a0e18c98c4d15142569832987be454a,
  0x47c98c852f5490716294c3c92c447ac542765ea188f4c49d16a64d143d60e8aa7687ca52a204b1102b954c84549f24bcf9295095a8815ccd4e62e4899fad504f,
  0x41d1311f89a0e324fd7c90768a0c54b4c97a4c4ba1e44d07202f934506485a7430c154cad7a8c911eb50fa5896b094c5f2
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
private theorem m0_sub_6 : ClosedState 218 (0x2001080000000000000000000000000, 0x2000000000000000800000001ffe82a2a0800000000000000000000) :=
  (br 71
   (br 140
    (br 75
     (chk 9 5 3 3 5 15 (p512 [
  0x26ee7acce3efb064c5535226123fdf627483294ff04a528fb273dd725048a8a89ee4a5aae4a3bed52296ad2969d1e4f7053959ee3dc9d31a0c494b556a8d2b13,
  0x1269892ae4a13d667054f42e4d13d53125aff95826d7b093d53b99ac68e22c459ccd311669a6c22cd352e42f517a2bcc417a8b52a573b9792f4f490a0ab913b2,
  0x418b15186d1f5162944749d364257b0533245aea96c46564ac95a2c5ca0282c9c4ea433324e9996a94962a38fb443ca124b509b2a5213abd22a3d6669da54346,
  0x172416864163f215abd44c5ee1366340e4e23a92c0e7626d274c53b9789b2ca5ad4d450b556892830ced88fab91c45353b5e8ff8e9099a94596c042d5fe2d4b1,
  0x612ad09d34c8d5c9254cd5a14a4091b0511692a544a909a39fe8f8a145ac60650cff47c4ea2c5290246a544592d4a845c0d2fa1a3eb190846ae445572a495b03,
  0xf4750952cac81a429396b1f25f0b2124da3434d463c92734d033dc2f64e5ca5e7bcae4a2e5035a8bd294612d4ff0a59296b2b47d2a22a96a825c8a548912bd2d,
  0x4eca296aaec845a9aa2a502495415e8bd4d88b26d2
     ]) (by decide +kernel))
     (br 73
      (chk 9 4 3 2 5 19 (p512 [
  0x9a29d5e8fe9b109689f623a4fb454a1ee81c14d529a46c05152069ac7572a112a34d034e86d21c9688d3390e952569f5abd4848fe26d52405070c52a7a942c9,
  0xe47d87b1a6227ea7572234b54ac5c8d2528b92d657013ec68a062e4ff9093b070e65aa1d5a4843da744e88d5a97aad89a543ec7e95a4e9bd52468f24f8a52b42,
  0x4617a9a8b916e3b011fa3fcb980d0c5cd6f1ec6ba5c1dee0d640e0eb53ed0ead0e617a9a8ee733dd5228c405115a8877daa55b1317a52921068c851a7e9a6a91,
  0x9ee40cf783c7552207273dcf210f2520e95a07051255ea0b090f7416069aa571d3f53ab90c28a9278085e9ab01454511a6420a9818dc77358a53fc7f88d5ec1d,
  0x52f93893c6c819e481848bd1edfe28d0513a7fd0ca2a527fc1e3a20f1d43ad43191a0672e8d72716b95a0ef74f837af4b501d82a3492b544091b151f6fd24e69,
  0x40c73146a53fc2a480a3
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 16 (p512 [
  0xa6bd1b51b17af7458f246883c153ab90de324fe7d925454b935552ad909477a8f7244a92b4bd34d3e0e6bd3ec4e9e4829fa1fb055e8fd2953a8d23a82a85a29b,
  0x39ee7d905838731f682a449d378f74686907a8ac1c1ad927f0aa910e6fb56882af450c4c82c1c4bca35e90764942ad12f83a2643becb15484cd25379f6404da1,
  0x252a1a5683688a323ab534d5b11938958f72722c10669cee4e52a6aad7a81b5029a8f734d4a295058e90334c7b21e12102d37aad47b8f6b124440dee8b50a7c9,
  0xb01528d140c1e1220e7ba0c83916d117aad34ca58ce7ba3e95c44519ef358e8d1109419a73b4a44ad6a4045ad464eb44ad419a6a51067b852a8da28120683887,
  0x65642c49e0a80a94918fb443255a4090ef5098bdd1b20f034ae2220c8b116f740a6a3dc819017ba0c7ba3641e7698b44839eead528a5a02f71a6fb11628c8b16,
  0x525b15445522f4b54ac1c5897121cb516b0123493c154a4886522d7d51c39a5a99d16124151d23a49cf75e95a5891d2768e95b011c90318612a528e42c7182a4,
  0x106378ae691069125689922234bd8eaa46496a952a63187a236063fd4
      ]) (by decide +kernel))
     )
    )
    (br 137
     (chk 8 5 3 3 5 15 (p512 [
  0xbbec4e9252760a3c85acfdf6b917b104775c922a12761737b52e564b49fd0d3549e42f53dc4e9ee2d43096aad13a5612c29cac8639a0c16a929bc6156a8d2a97,
  0x7258aa45e96a234632a57216aa9509ec1f263569428303698e8e2f4b5122a12e67e0c62f5f2ad284ff41d2df61c5250635a8ee2c592ad15a48a85ea2d45e96a3,
  0x72930e619c770e69b2f68efb0bd3e4312268207d958c6399ec3ea3af95a87bac2c98484d9bd091f492a4e4daa42b697cae7eb55c84e9fa58d018487d56af409d,
  0x4ae4e1fc4498c7b8994388783aa4839ea978f646a543d507318f721c46c1d523b8549bc832352ac91ee3ba0ebd5691b3dd111ef4b0ce2e9027ba542a4738dc15,
  0x5e9ea09cf564c9c829fcf70c64aa124551d11b49d0b43aa4f72556a2126f5e8929214ad6aa90858966f64a5437af60e414ad15ab5136810b556a55eaa307b
     ]) (by decide +kernel))
     (br 125
      (chk 9 5 3 3 5 17 (p512 [
  0x555a10c1b52a29bfc9591637152099162392d724bc4a99a5c80fe7f1f3317297a2ce64ac66ab4f5344fa7b07ab44e2256ff3f82e4a511e567a92d1f85a0d6a97,
  0x8326ef64550b9c8bd1a2fd545112a6671f12a15a5eae536254d1388c3a6d4346952ff5891f4bc7cd1c5c8fa4a9a2a9162399726a9c4205730b2429992a848f92,
  0x2962b71022cba23c2ca925a54595369de1c8aa12569517c9a2548a8a6ca91491c5714dccd4b95d1c3e4a8c861222c95a427cd644ef2245af68185cbc5c88e4d8,
  0xc1e47b2349f9ad83bbc7f0f2118709b5de8b2182840df5055349d14a9ac861211628666a59a6a51a645a06172f5c845a0c6b0d11fb9f99952859a442d0590959,
  0x58ac7c3362226d0b22a92ccd7a468a12354a1377b1748940826e662ea976d34d517f8d342c829a7113d44a93f58e8b150899fc063e3d41e4459ec8d9fb07335b,
  0xf95a5293f4ac8d3fc95c15523d52b1526a10554cfe666893525657110a9828f50a18a8fd3b4ac2c2a59a6888b4a90569987066a0b3f4aeef119982f28aa91ea9,
  0x5a0e27e49aa572648d30d22b5f20d2a93e477bba4c9b8da1c47cd209a731159092fc39ac790e699a542e8e67b2429fa6c28f2b9da3e18dfe39a0d5a414958d67,
  0x2f5c84ead42d8e25292a257334eae4469a27ca863634cfe6702fad4ce1f4a4a842046f1e642b92f53617a770955ccac116958dd72568b93ca6da7071fe27e128,
  0x46c5eb4c99a367308b8d9a7871426897a56cfc46c732a4d1589fc254bd56a4c415
      ]) (by decide +kernel))
      (br 75
       (chk 9 4 3 2 4 15 (p512 [
  0x117a568bd3e9053d4ad929053d5169b80893bd45cc4493c049f845bfd275a93622c7b23a7f97a10c915cccd273985e96a8b28d13050f54aa3a2d52780cb5a31f,
  0xa92b172711728d12722e067cc2d6a1bc993fca5031a08f944b243367e81ad4928fa484b5153051e4f616b41414a54190520ab529516b910534d72568a564922a,
  0x213494be0a404a6c9e5b1d17282a527f8b0cb5412155a414bd3cc45a32b1f23e47322e0a34c9c9124151590a2c6f5c905649213e50312b5cc14285624ad730b4,
  0xe0641440b4c9996a8d4aae5ea3d43d87f2357a2d4da22c791b537054b4939fe3e85e96a518f3271ff351625ca6e0a4c452ad492ac65b09109938b9a09fe2c4bd,
  0x2416160da8ecfd1ab517a409035ac2572494f91167c8cd1169b828693e47c936532644da2e5ab11298aa1220d4a3ead411d82cfd334da767f96a34cff07b40c9,
  0xaa95357a826da28197b277fc7485a4251d613fd099691119a52c94993fc3e9367fc25921423ab35095a8b4a2abd23449d527f9065291622d254dc14909055055,
  0x6326e4e9dab492a9ab980c444da769f8b12d6ee40d3f446027bc2c528a4d35598295d40cad925a5a072f27e296762e53727808b9264ad2c48191634d725688b5,
  0x4b2b7015c897bd5276885cbd45cc05370524e495369da0624a4156b215c850ad4c90a14b67f2724a59d415a9630308b4a54140d6b217ac545292796a0a14ab50,
  0x45ae45ca96b516a11b
       ]) (by decide +kernel))
       (br 73
        (chk 9 5 3 3 7 16 (p512 [
  0xf5a6274b52189d33a0c0fad32d53a4d9e48e9218293627452cff95a765b206828e67b2e834cb69d1ec9b3c87b4a8798aa348ea125349d1531d5a89b82a857307,
  0xeb528494b24415115290e0cf2740e3ad1549154cc81a15091f481a740732ac9cd32d8962de1b974f6b514a6884860aa9255aa256a925477348771ccf66f2062,
  0x2967f4ccf7689f451cf71fd1a97a965625487294175ea3e90e4aab493b44475a28d818a10a51f4731ada28d4f87f25a829f444ab57a3d49d285920febd4d8f71,
  0x5734b20c4eda6455050fe8127c8ef51fef73447a88e773dd0c3fa4a5086b24e43b248d284548699bca192a12b90f237b46021a6b97aa6c1852a11aa31fcff109,
  0xd721a6b97a9dc9381b8eef51a61a27a91e4e7f1a6f708305856a47a5907273f9ee4b9586132423ab55c850a1c770b993cadead30ad0cef5699a2833587f92110,
  0xa56af4b0946529ee849eac90ce7b893a35350ce9f23a46aa60a20622379a096d2105b485ee9ac144284108593c755250b4e021a62949f274cf037aae434d9234,
  0x9e4e5480d4bf0546905978a335f052232d8e8528a527e0a28c7f0ff2d8fe378ec9cfad11a64548ea06ff1fe82a06a2a764ef50834f8fe23a818a527c7182c9cf,
  0xd54847593b341
        ]) (by decide +kernel))
        (chk 9 6 3 3 5 16 (p512 [
  0xfd7a5486f2a4959ac771e5a61532734c77398a32a4773fc1d9227ca386f99a2c358f2d30bebd93e0a55191c9f127af9ce0ab106351927398a31dd5a45b25ea9b,
  0xde405117b8d62a47f90af4f9334405115ea42438f2af95b66c14a4eaa4de30b4c275527326619af709869c849fb28cd30a2e0ab983818509518f327152871dc3,
  0x7903d2151f475465ca360a256f71ee9ec9cafc841bc9f939ff0524227e7fa22bd485ee3c90e61c2f64ad316b46d437ba2c27d43939ee1ee6f8e9ce0ab98083e8,
  0x87d408a54cc4094b3b25b2b11a85d2d6a1f22356a9527d5a18ccd25491324ad5090310a8ac2cd345c1c64a1604fa34d35a96c25c2e0e877aa8c52828e4ebd284,
  0x28c27d11b62e4e9aa46130520e58a1248a85a22d63cd4d452b4ff284a9a8a3354256ac40de954255ac91a240d0b295010bea15a99216a9f0d625a555b1f266a5,
  0xf14aa2852a8b0921e0e4448fa1d099688fc46831d0a2d2d2f8392b998cbe4c95b2f074185b316831e52225a58a5e5ec9c8fa1c2964e918e9275652d11b939274,
  0x5125cac54821a5a95aa56a5e8a2c9ca96996c698755a8bd1b8b52b87ba125acad0318cde6b0fa648de5ac2e0e11193a122125f52696a5202849114265aa0c1d1,
  0xa5c0d062f4831ee5a8ce7345c1c2127fad2b52846694ac9939ee1f492a12c9284939eeb59685b1fec90d72d1fed38f869abe2d5452764e2d4379d8837f8a12d5,
  0xad4d356c0423839cd4f64ad0b1ecad6984ece63dc9cd3438d33bbd4688ad2e56a509021554b81896a9682c2c8493a8701ee4f112956a1730b23486344e6f711a,
  0x2b8b521cac737ba0d1b47c9d8852133b95a628b29640c730f72d8e741419163dd1b22e0a4254321c39c9c4ae4e8d91705688818e6af88f96c7341
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 80
    (br 64
     (br 104
      (chk 6 3 1 1 3 10 (p512 [
  0xe81a8c970ce42cf9419264b9f4938325f106a5135418f61543d1f652296369f20a7aa4e22c7b4b8f54d83d5371313419d0e4da0d4612e8b1747b28c7aa6e4ab1,
  0xc65d24
      ]) (by decide +kernel))
      (br 137
       (chk 7 3 2 2 4 13 (p512 [
  0xda748d21e1e9f56207d46abc856487f10eaf2d4188ba20d6a9726a937dbe497a6a24c9726e0a1760212e579370510f15ae89721c3390e35ad4af0f6777d946a9,
  0x28d5e49c9d15294c92c441a5c4688324dea85ae45c866c550b405062528d9eeb54981f66721c55013555e2bd472110b24ca325d3a274973e8579464
       ]) (by decide +kernel))
       (br 92
        (chk 9 4 3 2 5 15 (p512 [
  0x195e10766c1552429ecba24f0725c2bc9322d098392742e021c52f2b08b82aa4fa20e3da02a927c854d8970ea8326c6b08326d9a7b8d7291f6b112e4da94db25,
  0x5242a8e8d25c359b48f9f6849742d63e42657279ac04808ee1ea838f92f10ea951c85a55f6484b12529f8383b92f2b12e33bec09f2d8ceb525e56830474b8ce3,
  0x97418831dc3ec0c5aa0a9f2bcf607d83ad5092befb498fb4d826d2197a32358839f77f298ced520e299ec3ed3685458556723e86a24d21534bb0521552115579,
  0x42a3ecd4b9434385d2152a19b1554c847a90e9f7dcd41749b136859592b4641f52e9f7d85aa4c9b2a2a0a9a9f83c244b86708d6aa7c3390b47d6a8491527df6,
  0x3330954993f1b959413d4a51064e4a94d9264fc1c2bcb166a1c388cd3d4da2a4d32e85d1b50610acd294a94da5e42fb19a13e9b0ae33a0d16234cd19a4e60aa9,
  0xe3353d1b490a069ec14a541849a0cd62164dc152313e81a4626d6235a34918f2359b51619a468974ac84def52529c87b8a89f8f642a54a907d234cd4a952466e,
  0x4cc37a34b5174ae9337fa7a4f64f2b27254a4e4a88b4f89534e5622c7b8188d49c544989f24cb
        ]) (by decide +kernel))
        (chk 9 4 2 2 6 16 (p512 [
  0xacaf2ea1c5293343dea466130712e1e90b155f27d0be5290721c2ea5c857a8f521421d6a3eca51b29612b14f871404410c0b34f6699dc38a02498d67fad552fb,
  0x7925d5e4b49d12e85bd4af438578f4973ead49b2728a90e235394d90a15ef526d094bac5f217c7ca1d0703941a5c41ac4a513a13a3ead48d2eabd2a2944f4f51,
  0x14cf940e0e14d034b8578c8ce8b41ac4418d61e8fa116819f48d21562a501c44e8322a5f5790a498b12bd0e3390125a52ac49b2bc4da3229a0d2e41515041974,
  0xada35a2ce222c42a8c9726c83929959f29f116359464dc864a1f52a2349b1d4438724e89f3892b31857cad038cad43349b4b94c819364f89f8c64dd4d297c9f4,
  0xd5b95abc8ba992d47c2dc9c7d50e52f9419051f27d10e3ea7c51a563344fd6d25838a334c8b24d072935ad44289b2d48b52eda47c9b27c8193e3e8b67b20e4b,
  0x624c49aa2a193e93ca4ff2f87b42c3fe061eca98fb0b4a93f2b0f3070fa83a8617ca6a2a9527ccd9581acf56d4b4cd90ca485866c1d2b948be991a642cd34ac6,
  0x2864b8ae9b20c8f92f4b5239583fc950120e429f07d41a544d906c90f61f52
        ]) (by decide +kernel))
       )
      )
     )
     (br 84
      (chk 9 3 2 1 5 21 (p512 [
  0x4a7da74cd5c9930520a8dbe43355b014d90506725e0a19c978ab348792e7da74aaa4b1d236878b919d1b12e5b35a0eb51ee4bb25262d47c9ff0751c4c439fed1,
  0x4d0d6fb469366a893a360f052527fa0e938ee9d5c824cd5828eab93fd6b1924a6686f1f5724a5f62027d9dd07298fb4a49d07795ae52e334669aafb257070146,
  0xacc164a2e51b1728fd645c936ff262f911a0eecd7f95a524b994c56420f669936af2d42151a90ae4a38d6524af3e50e3bc6e02fb046926558aa0a3ec1ecfa15f,
  0xd653c9b43d247728e3585ca2caf1fcd32544d95b35438ef153e6363248d2542da35a349d5cc14f99485789a4ab365a26c1fd9a3252a4ee567cc549fab63f935,
  0x4778d8578ff499170511a27c7b24e5690890c14ef0708b334ee4bc7c9b5cc0417295a7f4982941354389470d56693382cfc98e7572530ea1ddfe952626a9fe2a,
  0x2d426d9a141494dec92d652525ff15141aca163364a2bc9b23b2549e5626c4da566f3fc9f24e2ab919a5a833493c95929b2d
      ]) (by decide +kernel))
      (br 92
       (chk 9 4 2 2 6 17 (p512 [
  0x9a968dd1df61845a9f61b51dacc84ac93d2128d1b53e476431513d959252d47b256974fc9c48d2f8e91a1279ea96831de5703809151ec931268d8f64bc862735,
  0x3a9726c4da764accc0ce6d5291a8b1166f8f91942c8faaf03081c7eae9f0ae4ba3f2724e9b9595746d150af55d1a2350f105a0c652b210acc152e19d1a36a7c9,
  0x43df65d2027a9ed3e25c2f88d7f9dc698ee8c91b011a612a8d275164acb622d3e1e529234f7071ea416b223682415159488b43bec9b2367bc4d272109f4589f2,
  0x1dcd30ef0113a36a031f81899c744da4f7120f2923a46b54234da6708b20c45d660e16aa0a2d099591522a8d7dc8c2da4a84882c7d077a842eb2b5426024fc97,
  0xe32294791b48d085468e44391d52d660224eb1116939a68d1ea58c5492c043ec8d2c5070509d1e46d419d4828d37a852d6505808b3a3efb40632454a589a5d2a,
  0x62963e25f2b47d1a48cff2941dab252a1c677d8c6a34b8a5f0b213511f634e46878792c4cd3562a848af43cf782a6e0e11b052d452c944e51a36bd491a6284c1,
  0xef012e29e92a4588b1dd3a368954be031f4b8d311a5925427d2e33a0c8e89f25c7741c049c894c9441cf4fa14a8b27e3a4e833a54f74751b0749c0c50d5134e5,
  0xb592aaec048fbee3224aa1a0a8cc0460a323ee0b0912e406af1591a7c48eae2122b90f238392722c3c96a45c1c4ad1f2d8f745c050642c673d8259dcd314a938,
  0x3dd271b11a5887b2942ea823796a6b4b87ba0d0749c9ca5a0e38a1642c97203271ec2d8ce459ea4ba4c3dc6146cbe20e4e4da960a19c85a5d1b7d9272bcb8926,
  0x8cc042c48d41a0a4599b330752c50645c5434dea7ba0234d0b2c62a97119809199987b4fc60a5ed38aa4c1dd161dd13
       ]) (by decide +kernel))
       (br 78
        (chk 9 4 2 1 5 21 (p512 [
  0x5a6a1c47b9129b0f27d9589b20c7d9376726a4d9de26977c8912def51dc234b1688f9234c949c1e0608725ab14b92660bec3b9064994628d36f51ea5ac1d1709,
  0x8c64a592e114851069726c918baad1364bc75621751a41c7716a930ad2d4326a725839611ea9b0b56764b07958b52c43f9932516a58c1627271ee32546851258,
  0x87ab48f8b7a4e0e4d626b515a7aa362bcbab17c86d1dc49c835a962f906d5a917212b2af82c74908b52c44b916588b13bc0c8996a12795abc8b40d62957aa0e6,
  0x8767dabc2d4757aa8c08af95aa4d2a0a2b130458a54d50b116b4ae4eb51bdea1277aa0eb53264af990c4c28e0668892b450311668c8d62578aec956a4b425c93,
  0x5a325042c952913695c9d62608b50b593bd4fb1623d4633464e9b1ea3d5a2a30635898285146107274d56a2b592930b12d4134ac777a9f6977c87c962831dc96,
  0x43b96229e53e0a8185d8790391ac5ea3e45790b415f2414f590ac42c616ad7d8fb20e42c81c9cba3ec57926439760a10e9712a83c9d62f55a887042a8c9b7aac,
  0x5ab1988d10b51e4a34f4b121658a076d7aa0c24c5321628c938390795a0dea9593be4106b51c442ac4368ef0312e8b083588b125d5e6085f2d54628d26957ac1,
  0xaf1ec8b4aac481b04a0883c0d0b9489740cb6c9e42b520e1aa9712f1f12a51828ad4ad43962578a3468a32c5372121687cd441d032e90740d63297a857acaa7a,
  0x9b0a342ac22ea0da22164d92e8316d909c5160fa
        ]) (by decide +kernel))
        (br 141
         (chk 7 3 2 1 4 14 (p512 [
  0xa818a54f8953e425485455167cd5d4727df6415a228c4fb352d136d193c7c6485896a6ad1df62c46728cf70a38296a0fab549c9da234468ad45aa8cb12bd2b13,
  0x4f9325372b2120cd3babcc12d485ab8ad26c456ae571ab317c8334ef5716a66a4d2a294f94fbec2567d97c9527c8b28e0a3ec49d5a45a6c82a8d6224d6ad110,
  0x324425823
         ]) (by decide +kernel))
         (br 148
          (chk 9 5 2 2 4 18 (p512 [
  0x724e121f70547457a1e82ac4d505f518634ad266aad5f23e4b10ae831feaf1f22d5a2a31327c9827da4d2a4f4f523efb07fd2dead10a31052b7a8b568a564313,
  0x564266ab57d915246571eb352a28c9eb03084a5caf7da8283be55a2467cab4952943dd0e2168cc1ccab568c9432893a8c934696a163277a86096aa31053d5625,
  0x3e4d88acadf6839270caa505d7fad4b168c643692a2a269c1d1f1f28f9956a5299220af93543ea7a8ca556251c8386584a7299cacc929a5361257832bd4a52be,
  0x8cd324b14bbd60a0b17c8b12bd2a4d4a52b4b54fbd64e25ca32449b0be4894a65136ff688ff5241464fad4d181a5a57bd4f98ec7c8aa663fd062b4a1ad52d49e,
  0x89717caf292870fa52895578be65354455164bbfc4c94a1fdfe4b9aa935abec2d45890b5aa5c4aa8e06544a334c69c0e4221681bd5317c8419aa2d5464d88357,
  0xa49d1d68cc44aa0a415fe6a8918fef52947a86552936970ba9f22ad55885d294a3be490b04c93455a26cb7be45f5247a94aff20a7a99442e567ca6a419a69557,
  0x972830b58cad2af50a0a0c4ed0b2f92240d2322c4a9accaa324c93bfe0e3e54b4d44f8ff41e869a8b14dc149a9ea5ac8e56d12067c85195a4ab242c6069ac8de,
  0x828ae9f1f24593e41c83bfd4741ad4c90ff41890a0eda3e4d58589f326a2b195858a0c71106295629f3e5363e43dac4af11620c8420ca0c2cd35a8ee529922bc,
  0x454a323a96be47c9232ba7c919265195a0de83354717c8a32d45fd068b041ad9ee4220c
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 14 (p512 [
  0x5cac588669de425a83b9171948e562c42ba0e261ec5a9628344c6b14a58a56fb0c6d18fa5c829ea3ee42819a222636d045d5aa4c908faa68995a90757a8d2aff,
  0x57238ee56a0c8b20a4e52725e3a3d4995892b25d5a9b05f44e3a0ba3da0e833ec7bc4d6a25d5a93689350ee838b133506fb05a914fb7aa024851f4645720efb4,
  0x6b4e280a1cb38a5336021e4e2770e23c89283a0c7a8995290a9b16aa099a588cd294ee9716a937d838ac4c12d441a8c3396a2d4912952e51cae062d4b10b116a,
  0x4ae0e8583b87142e0e5197440e567c9f5820b69190a85b344cc95959f491a5a42e0e5d5890726658a55353e5f68b0c138a0234d6a14ab5419192564b9376d588,
  0x66a1c483a02999081edea4bac60626df277047c95c1cc32d999034cd413e5193e903215322323fcb4579f44b9ed6246891cad9a10769a0258a95f69512395943,
  0x42949b1ec938a87d19a2be0e4385d48cd38fad60224c95a0e8308358a6a60a640949b2647b58c9426c7b589f27d7a8b51a72b4d5f69f0fb41dea41cfb8a9ee30,
  0x20e5d1f4fb087899f6b54c
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 65
     (br 64
      (br 104
       (chk 9 4 2 2 5 15 (p512 [
  0x28af050d2399452749ea0aa39ef8b3eaceb524aa58761f68a4eaf6264642f5361146b194675292725deb2b1292332d4956a5e8f582c1c7e86119cfa35c4d62a3,
  0x3a9485aa5b534a5050888d304bda488aa512e52d6f5164ef5959494146125a6b2ea2747d4e65a92d55670fa4e8f5416aab3b044e8a592a0abd839234b5353d45,
  0x96bed07495052464ca6a92bd61e1e42da12959ea87ad44e92b2eac4979387d97293c142693af552a7c2b83b22d8220aa2af49d2d428b7942c9d5e96b09125849,
  0xa543d8735aa75f60e4c12c44526d4a414829c4fd26cfa971622b8b3cac279623cbec4d8e27c9f52e838d68b10e21d0520e92ae4fd26dee17c5c96af74fc97458,
  0x9ea36b04399ee468d24ca943b9ee3dac44688d5a8ce5e932931367a8c10f64d8bd2d4a71316a7acae8616a7f972bd1ea5aa74b22c417a638c8e2b53d42f56a58,
  0x164fb7e
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 18 (p512 [
  0x84a6484796086d1f6bd0429f3888d1c60707014e7e319fecd9094a6a81f9b47d5e8cd2d43c9b5ea0e7673fe029720a18ce220e9f25c9b49602f71fe3099d16b9,
  0xf60ce3dcac4a99b07216abbec3d90b43daa41ce3135eabc838ce24a2ec2cfb4aac442e565ea94998714b8578ec6b465ee12f2b41e069f3e8319a68789f01d0f1,
  0x299fa0d70325cf727e7ec9435c24ba14c23a0eb516b093dc0499a1e1b48d52e561aa528f26d3f52e109b69744fc6ac3ecf3543bed3e40c83869c1d193dc7641d,
  0x56a84c04938184b92725cb235cac25c7ba1c7c11d9a4d89491cda335fa4b9842870b0f27bcad031263699a7b5a9254ae123d423936cd40c6d30c1c4693640c97,
  0xfb55f634c951ed0144d3687a5c931157d9fa848913ec858fb494d284974a28d27b5786525c6d4d9843ecce488af077579ec6d14c734d8e26f2957a42c36cac4f,
  0x794a7abec8aa027aad51a26a670ce579ab3f668fb08a5a8ce973dc19a4fc1bc87077d99cd557a345aa4a2c894c1df646a7a4153d2d52e234d549976567e80e67,
  0x5b2b90e519f562f90f25195e12e591c5622bc58a5cd343c57274a37ca2c6087b16c1899a731e5623554a0cd99a1eb1295169f04fdf631c155e589259e833abc5,
  0x7d8c32d2752eb107960a9457925185624699a51c843e8c10c920f3337a4b1f159a992efb0fb43cc13260e4ad3f4b9f55e3ec228a6668ea4712e09e4e879cc49c,
  0x28c5193ac134cc90
       ]) (by decide +kernel))
      )
      (br 69
       (chk 9 5 3 3 5 21 (p512 [
  0x517a997f858c944d8223ccac305367d1ac415190b588a32693e66614a42a6c4d4fd84a0a719f8f53f4486feb3a329d4a61efb16213ab17d9dc7d9725ebfd2ed1,
  0xc8f73e8b92745c8829c44e2d4b98794a731fa52a0e2156af74f85abdc670be48c1c289f42b85719d6a609234151942c4ea624b838f74dca5460b25c9dc3ed728,
  0xd515e1c63e879ee2bc2fc0c1d8e2bd838a0a622cc1c8ca5c83bee432320a7e8da0f2318d23153ce27bc444063e355f7354fae4878b14e8ae13a770a68520ac12,
  0x5e8a5426436747c10990cfece1c63f334d9597f98c5289d13aa590bd427f1f4d8ce0e439d9c771371f52c052e2744e8db1f0e701818730f282c1c8c9ee879f6,
  0xb0917a3a8c14a86f48ccd0f11a235aa1e460bed36235221710f2c97a4892a7708d0db21245aaf7578852420e6b11368519d7a691626a84a97b15414fd348a2a5,
  0xba46bd4bd33525908a51e5094445ec55a69192147e32224731823edfea799b5782ccc3a8ae379624a51a2957b0f83882a1298c842364301465ee4ac9512b2117,
  0x49821d48d28ef91aa955886ab054a7710b99a2a192b17c81892323f3343d3ab11b458b364297060965193b8278f230d75390da5ec550910a6aa3e92a222957a2,
  0x57b549d6092127c7ca4a8593e3360a91ccd0f58c1c6
       ]) (by decide +kernel))
       (br 79
        (br 125
         (chk 8 5 3 3 4 14 (p512 [
  0x43535dcd1b3c3d2e2b447e0f0b4648d48c4fd0fb3cd55e1fa46ae42c49aae4d19fa5c295625788d5cc3d3a2b4f915f1f1ea5295e4e9355c8fd2d5a30f399a687,
  0xcc4eabc7d0e6a52a622a7ecec578e78799a1e446eeb98fa5c4d9a63f95e4b84e9ab0f2661fcaf58c1cbba3e7aa5ce6770b900fd9d7216d4b0b60fd9e76bbcfc2,
  0x7356d2c4a4d5608794a4f5578b509ca539884c648d4ec3c6894a1cd5e4d9fc3d6163e9533487f34c5297321118266fdb7aa685ae55e13a4cc7142ce7674ee1e1,
  0x1c9365eae420b694847917d7217212471214c4f2958b9454
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 16 (p512 [
  0x52427e9334960a2d4fd406d655d271055ac066a24a6b4ae46610f6218e681895c8d190e705809f5721f32935469a8a8cc043566a528cd94bd41c4c191ae5371f,
  0x9a529ea6b26a7b6a91148d190714856a58bd6522642d532351333548c3e5115ac1c7d4e84156b294ba91d0c3d9056aa17072b225d0315e56416430112a90a0b3,
  0x721c4d321448d5ad52e4ae344b3933231a22e4b21abdc66c3c829634f0b230932568b914d4a2b6227cc1c6897a7d39a6c838a34ecd64d511295078592b334b11,
  0x5a26b1f2689722be322e6b20d63ead4f9888b516a809ea82b454b0b39c1c698b1234d37aa32143838ef19125a1c14a191a8c919414c1909a2f71252f60e68c3d,
  0xf0b2960f213a16af82a4618d7a68a1e2d6067d5c8cd2bcc12644c8d45c9a27ccec5a9723f964528adca5953e4e2484ae1830353d0e3d41fc4ea33dc564f79dca,
  0xa8a30eea50b6872c90f0e23aad4fa9d68899a96af4ec1195e594c4389719391923ad11848cced2b9896c82898c9c98c642c8ee22499ec5aa9e9882cc15194c5e,
  0x6a4b85992bdd4f5c82e47d2fbde52d1141959f22d45a8b67f15e1c4615aa34276879f4fe2d4b63dc65aa0ea7d24e2dc3c1f613194e86b24688ad48eb044954a7,
  0xbca53344a88d465417b8f725cae12f270d62cbde4a25c2d6f26b84a620aa46bdc973eae45793165caf4b85f12eb993bd43dd4a1ea52ad4fa0ad414c1b3c9c49d,
  0x7d5aa
         ]) (by decide +kernel))
        )
        (br 81
         (chk 8 5 2 2 5 13 (p512 [
  0xd4e9074ac46bd4839cc23496a3aa52b493c260e6b14a9587acad535896419d595a8f98ed9c5a9ea569828e88d2d4c12467326c8ca76aa3e6ce7d1ea8ccc652d1,
  0x96919ac4052d1f56a11193c752d8ccee0e1e435ac6063f53547484ace7c82ba0ebd2c47e94b6f2ceb58c9193d4c12d44ad5b46d8646590f61fd4a24f1d3f6327,
  0x99a624b5018fc8494be43364e8cc0e0e085209bc892446192847cc27fa5d2715349d2b48e124ae67075eab41d893d4c93a8f3114f17d67939ee7d89898a1c54e,
  0x14a4cb04c913116b1f2b8b54b90316aff356022d4f52229d266a0ca45556a
         ]) (by decide +kernel))
         (br 104
          (chk 9 4 3 2 5 18 (p512 [
  0x48abdfd2996c3df63fc4cd535c9fe11ce70f21e43ce69fc8c4fc92a7f312d92d3d814a58a5a9b2cc3ed629c4c3fd7a2747315a5e9a562254b113a7552becee97,
  0x7659e460792c53a178e6bd8c8448bd54c2f7f7fccc969137a8572e60a4d4588b5cbbd4e248c4f09e9d7e9130ae473fcfc7e9314d6327a80bd3a36bd519446429,
  0x4b64a275291ef7f17abf93e3215cb913a5cc652d95ccc24847988bd3e84e944473fc8ca5b3117a7d9596c8ca0a999cd364d53126afd4ac2129a91efeff0b94da,
  0x96214c11c47d0eaff938a59ac14294ff9ac8c31cb40367bd9c2f358fa474bd2eaa89ef7f7f84a94b05949293fc2c8fb094ec66564ac239b4713269d3fcbf905,
  0x8b39fe1252d4f7b3ae4ff358974b3183e8d74b233774ecff51c425514a6cf27b588c8ff2796ca62d4fd11c9d94cb38a6633d9273fc4708e3eccc11cfe9a97341,
  0x71437ea0af70ff162469c4850f29910a4ca961e4645c90a6091c5911a58c15ee7739a6c2d64696a9649d3f3fd5b23a7ea5a5ba9821d9cb78ff23ab61796c4b27,
  0x5cff3e8877d8a52352b1fab11415c9622b13a08ead11b055c9255896dee1dc7d97aff057588a521e82ac5ee5b3f8569620b343279192864f13256943278ec8f2,
  0x74472d411c9e15592c6423a36df074145c85a96c7b92a5a17367839051055293a96ad4c1958b59dbdc568569949d11c3e964fb5a9073dd827f08e3b97749e621,
  0x5b2
          ]) (by decide +kernel))
          (br 73
           (chk 9 5 3 3 5 16 (p512 [
  0x84d52355a7f4a8c912ed54a5f2770ee6a9fe2546b5c8b53dc4b8ce3b96ab98082792d270fa9d08e35a1c10992608f54a9095edbc9583da54be438763bae60f03,
  0x8d3fc1c5799c579fe26caf438fe1acfb3383ed2795ae46b3053183c85ea41c1fdaa4eab5f295226485fe2e89d1e50f404970f7135c85ca7479172368f2f719c1,
  0x90c04338852433d21da687c560e4848c9365c87b235ee6ac04fb1212764a5e8f617aff3544c96b21808369bc484d2af1fe2b070af349aa87568928fb30531578,
  0xdaa25c4bbd457c1d3a41cfe632864baf55af906b274af3383390eaf242f78984b3ec67085929f643a6ca58084dd9c88982a48fb07b1dc9c7dbfe430524e698b5,
  0xc2787c1c13a4e3fa1e1952e0fb2160e1952e4f174aaa863f92ed50994ce627dbfe4224b0748434e4a7f9aa9735ab44e87dabc648fe7ea5cf716a6ac1c404fb41,
  0xaf294338f6239fa319aa52a5c2e87b0c69d2952e37c4c1f48949c3ed1a4899d5e52c0450d233ed05b390548e5623a89236422943a9e45d0c6528f3216994919
           ]) (by decide +kernel))
           (br 129
            (chk 6 4 2 1 4 9 0x1aa4927491a32304b590c7c62efe3b83cac412ad63eb93162945064e698a7671dd72242d5246a08a55aae63f01 (by decide +kernel))
            (br 75
             (chk 9 5 3 3 6 18 (p512 [
  0x4639a323fac5f608ccb44356ac4c24156b217aa542bcd519457259921f48f96b29256d53248496a4c460c247ad847d3553a0912eac4b54d652fb1127dc055af9,
  0x532d6564652b3ec4d722d53324689a17251275c858bed272d55a7b07fa6d62608ff26cc23e9d415ab12e5f6938faa516251d5794c54398b2295292bc5c93a7fa,
  0x3054b1509e2f62b0f136919121ec9e31bf443869cac732984648abd033abd7a52c8432a32fd7d8fb1a72b3e9215ac042990b275f6464455019fa1efb0f6b5908,
  0x8a9fa6a81d57aff3545e99230c943dad60210e52c84c113a3e9252526a49535466568593f414ff4d6431125631885ab46d15c635884b3fcf62c5054387f94c67,
  0xefb21e859fa13c637d90184c4c4ec2791c637d9e4c209c8290580b4c475014154a34c3988c2cfab917a4fcae2d4cd4e8e6496521555bd197fc850b2432916287,
  0xfa9a98ea6fb3fc8288942c31a751526a8090b4d62b217d92b11523406133f04f7d87b84c3c8a8a32789882a132120a4ecff26d054ad0a424928c7054484f26e1,
  0x53ac89491a1f4314a4e99e4235441515b3d14888636949d19e128ad1cff08b1f9593f0cdb3905a39fefb49c3d94a3346b3ed1995c24214af114a590a0b1f8081,
  0x1cd6235c25aa8993f4ac8aa5a44d361147d8c8739a9d4a6a430f7fbec7f93610ab1414d2528329744714c8c8a64d9ec9e5fd15424426669b19aff31892a8a222,
  0x4c9097fc851328e0c8a4691
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 18 (p512 [
  0x4c83bee1e425252946f08e631413790a84c041ccde84c4e4eb95e90f47466ca43192a4ce4a51cb194becd540443c7da1f0749cc1579920ca39d1cc958bd5f29b,
  0xcc919f61fcaf44e2ad509544cb1354ee1a693a5513809cc808462c882a4733839f6239071078a9fa950a583a03052aa9f8fb4ec85a610aa52bc13b6b9285984c,
  0x1ecc17d88d214c21fcaf18562f513a34caf274e6327227b8f73d90a23301414579bdab25064a4e7b8aa3c9fccd56982999087f0fe3ed2a59642d3115838ae58c,
  0xc545ca729285c3edea808314e62a771ea476984ca623ec05137b87b3550109d8299a43bec6110e34d0f1bc7f2be0e10efb89a021859a6aab43d98252912988d2,
  0x8c65f605ec1d132362aad1743060e93c147dc04d5858672c45d4d4d517b0121e7dc44a697b0592c852ab90fb1f69493a929ab9311a2e5826accd5e4e5250629c,
  0xa90b0bb052d45e99e4e11b0148def2b0b54ed41124cd20e80a327b92e562f47510e692c4338ab99e5610c39304b1405051d8368d2560ed2b3484399eaa3ca265,
  0x98713f482905426563ec6f0c72590c1c82a1247c593b9f7134e88d1844527482a164550ba9c1d471dc2ec9c3d63e8892544477858fb8c88d23e7711a3ac1cb18,
  0xd51fe438bd9296b010ee2d53d13b2583c464295122324b50fa5abd44392d3b92afb4e8c12d652f908d11a8c9258298c449e60e80887c541be4a7742423c9cfb8,
  0x3c8e6ff1f68990f1e5aa9110712dfe859aa266ff3547f9aa80a2b0716b271aaf7276564a4872520ee32d161695c1c9494af5274
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 59
      (br 73
       (chk 9 5 2 2 4 18 (p512 [
  0xb2063f91c459bd1a212a509f17d01849febd3d4a97d87b15a304b927e7bab4d61fead3da5c5e8fa829ef1b06b4b91aa98987ca7248c608f64f7ba346f1fd36d1,
  0xb07bca54564a363f92314f7b8ff073ed1a2130f09b4893a4a9528d095469526f5c8b91aaf97a87daf49d3244ebd4278ba3d8c58e72554ae52f130de14a5497a8,
  0xc1c54bec7d4e860af4da3c93da62f4256af211ee8d8f746e43011930710983a6ab904aae642f50c9879eaf9398649a67b861132fb1f6ff192f54a8fb66ab4fe9,
  0xb25ea9681a567b83ae46095a0d26aae4bd20f393d480a1f15152994242e4bd988bd1148e244791f9843557a41d722b46b1445e984993ed52371724a9f66482c,
  0xd7a494952a52d3d593071520dcde1f64614a3ec147b95b237f8a9bb9095052e08b4e95b0327cb392a4593e6b7a83e896276ef8b3fc1953a19c9d2a51a274fa8b,
  0x24a8c91945117aff398ff4b99a6d1fa5492213b0f649f29921e609fc6a92252a3623aff609920a97fa5cd37d897514c97acac84a067c91d4e88d7f81ad22d31f,
  0xbd21ccd0c1324e6950c93990f2524
       ]) (by decide +kernel))
       (br 79
        (chk 7 3 2 1 3 11 (p512 [
  0xe3544c9aaf5344fe3d484c64fb1a2569018a9eb23084bdcfb43d82a51015c839ae5a281468f730484becf569a6c84a027a885bd4c3bec4ad5a409f6a9abd2e7b,
  0x3ed1b1f7093d4424d15c8717a8952b51b7d8ad2e466a5239172a518242a061
        ]) (by decide +kernel))
        (br 61
         (chk 9 5 2 2 4 17 (p512 [
  0xe56513a4097237c3cf7c58b92b45c962d109158bedff134ba541fa9d15c3abe592328d35c8a93d4f74da0668a1c20e87aa51a256ff0ff8fbd52e3fc3ebeda28b,
  0x66698d1334f5205f67be2c298fa58811a6da23d4cd7d92c8f8fa0c182c7d0f6891f808688d31046d34922b1334a97dbfc688fa1bc5d5c8b92b4f7948b94084ec,
  0xac49d3dd038b13a4cc82c7c87a324168f135c9f623e9cd6c8ca0a9b3ec6958bfda29711a2a4853d4b91aa4e9ea0db1f5c93da6262d133434d7254c04286d11f6,
  0x50245423c9509c58650cb2554c4d0315af55c9053f45c9233511f5c93a6f09b58a047ea0a2e5052a66a28eb92a5292131906294c14c7bec9626c65274a937833,
  0xb23af4185095e82caf60eb93e4f56988534ca97b8b11bda29b1224e9621bc948fa6a9744e9aa5497b8b1aaf51370123e7da2680bfd5a34d633fc4289d414ba42,
  0x97fc1c588c6808829be2647d3a0a0a04fa8d18118c5da988d90a570711934cfa92c0552b909db28263ec4a592379f59a10f414de8d5c8c132460993397a85891,
  0x3e4668ba3e4bdad9c44689d669297c97b671fe6a8c97b99b011aa4ebd4192a92453a6a8d35e8c
         ]) (by decide +kernel))
         (br 75
          (chk 9 5 3 3 5 16 (p512 [
  0x354a85039468ea711363d49d4cc7ea064e92c65246998df164152d46414ef6389330f1eb03398bd2252317258c0dff1f105255821fe849c485588ff54beda28b,
  0x3654a121fbfca54683fe566b164de3fcd32bc4e84ae3b594fd25588b166c84399624ebe4468de528692346f1fe25c0cb21fa46a947e936b135ae5ea13a39a942,
  0x11fe30430ac64243cc12c4c97cbd4b92da348fe2890503f198c63984d0e4a2ff4051a378318b69d424ea5648fae502d138a6c4d8ce1ff2b47d4a47d2b424165,
  0xb05a2089c258b4cd72bd13af910952aa6a0a1e4688d1d4634e8452342691ab940b447da260ea4094a451ea28a028d688814abfd0a2bc4e9aaf91b4a91aa7fa13,
  0x87f9ccb91131e49d4a8bd3abf43a94a114a58f875296271d1310e7134a8bd3fc9407e5105e694691f5445050144c66f73e4e61653a254922555104d15aa2b940,
  0x32e4ff2a44686d2e5093261e732524e8bd2a4e67fc8c84bdc5787d4fcff43dea5cb06261ccb90a55cc947fa270925647e4a2f4fa84b54c1046925fe425aafb80,
  0x9ea504f58584b95ae4b38ea2f5fa7c85897aff516224850b3f5118c99a1f2b12f4d5928ff2cec13547da4a3786f609ab2115a6a8c13247dac52a3264af97a95,
  0x1eb0b0ff489eafb1fe62cff488d5494fa6b0991f6af1f491474f58f9cca
          ]) (by decide +kernel))
          (br 77
           (br 104
            (chk 7 5 3 3 4 13 (p512 [
  0xca2dfe275027113a295162e4f97b8bd28852bdc8b80a141c5167b85c95b0f3dc9e1c4a53ee72549bc2e51a3e93a5683dd2ab92749911aadae87e9ea812b50a79,
  0x1cc80a722744ab02734e5ee878950e69ca9516c103958a642e4e69c873172912743992a5
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 17 (p512 [
  0x12022bd011fe7e2be56fb34d525541bd5e99a1e39bec92b25f24ccc10f246a2c579fcd31aa3fa1e16260bed05326ca204c13267230499132b12b4e669be5ea7d,
  0x4757b25f23052d07e3893a6f18460a641c449234d5578af698c14ccac424993559a6088d1e44758be502f5226808fb6a94729aff3562a0d7010ecf7398634290,
  0x5cc54468c12c5157d92d35a2c8a98264b4c7fa2a7f0c14ca0a15ab946830ae47f3a83cb054a0aa8aa5a8d58c852a0d54c8ea94abc94ac4669620d8b139a729d1,
  0x8b8e99a848374147bdaca55ec3e0e40481059389092551a6f1e626b91623546b22ab1468592c53a4150f264d5528389431ccf2b9428b92c59a162fb1e48d334,
  0xe4a48c48e62bd4661212b15424f711f45a1299c84849398a9298ecac48e628fa53252663c8a903691c7cde2a52f45c1419ad5214b24cc98c248b5e93322d2a8d,
  0x4cd8d9aa34def2b0fb4957a668ff64c852a34d133dc69c6ccd11b34cf75e9cd5221cd57cc04ab92b6a9ee12459242c114a3a92146a15162564d52b51531a3b4,
  0x9466a4a952f4999a67fcae224548abfc85848fb1bd1d2a27dca4d57cc1c3a96b3edaa44d1b1a66b8a9131ac69bdce63ec7d9a71b42913454f73548aa6242c6c3,
  0x8499b1b4ce8e43be45799a649a63547348d224a4d3428b11a666a543a94a851527c9fe8e43c945787f2bdfe1fcaf29ebd0af2b4a8af2443153c731fd522561e4,
  0xa1c552d464579221cdfa3fd1b888af0e7478984aabc6d2b26aa44e21ac9542af44bd92192cd4a97a0730f1fd1b21e26a917a4c4cd15f114acac9492957a664a4,
  0x43a62
            ]) (by decide +kernel))
           )
           (chk 7 3 2 2 5 11 (p512 [
  0x67324a3992217a4acaccf010c285bd47d915202a92249d908a914180895a666f1075ec95729531885af443c2666a96d5d7afb1930739ab4235524a853304fa8b,
  0x1212672b0674884ec14875487d4552a6321
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 137
       (br 73
        (chk 9 5 3 3 5 19 (p512 [
  0x246df63245a835ad44e46ab44e89397e967b94b3dd1ad11360e69b1ecde33ae60e3446887319cdefb0af7da0e1ccd63ec90ae636b50ad358fac11ee7ab250e95,
  0x525aa8668c1c3ed362f5014643593683c55528190ae45789b16a8120a5ac6c5aca5a20d6b50fa2d45a8f47546b45ee14a5a9acce59c23552670af21ef737a6d7,
  0xd110f21c712a253549a2974086717a4694a54a5c319ee3dd0154ad417b274ba367bc650f08d0b6a952cd1283499f827878889a50efb282688f27d90e54a6c929,
  0x27d2c4267e87d9d2e8d9ac9b16bb3a7e2f48d34537279a826e0eaf3448c9525a9a2f7127b39fe2c2cbc9cf71ef250de9697958fb0d67b9279aa56671f6bd21c,
  0xbd7d492349fc6e4ed117f16d6341416c9e0576331d9d2e39af4d64ee0e3eca927e688d11e5ee839bc7ba1d3625d0f46c8db449faf48d8713447fd2d0f4b90e47,
  0x241c41d7a68883abcd10bab4a5469f69b0b3abca7d24a4b467e13b3f5e83da5c870828db445295ebd2388a9fa9746ca4c9cb8bdc3f67e4f4fd7b8e68d85753f4,
  0x5c51a047bbfc21296a3b4b3dd6b2925a828b57bc6c56a6449c0f1ed6a9d17a0fe8cad4d28285f4663a24e7b92e2cad51aa53eb449399221c4e9f3073d55a2f5a,
  0xc613cff5e8f9324b51525e9fe6f15264a1cd70710e1fe972d47335a0e2f86b1fa8d92eff1951a0f546a36b53fc992f44757a1cd1aa52367faa5121ee5f0d6ad2,
  0x3fca1992f92466492e18cc97c91b3fd520e63b18d0e6b1fe0be1e43d3f359214fc4ebe431839aa4d6b543bec358fb25d3a6abd4958
        ]) (by decide +kernel))
        (br 75
         (chk 9 5 2 2 5 20 (p512 [
  0x5aa2a2a7ac64c9b396754c8f2795a6c7f92b3e5ea49c2951d5a8ae588e7294fda224a82c9c4b5278face5547d7aa021a29298cf739d142c5ea7bca47abfd36a3,
  0xaf15f0f7c96718cb114a6094357d2358cfcbdc9c60abd2b217a8d11f21bc7d4c5a29d1a2ff0b631a8e4560a98ae496a4a5c8b92b6027c8bd40632f70f5344829,
  0xae67e2e496b464f1f808ff05304cff879354147fa9487c767e59cc6b913f3dac4849623988fabc25ac53a2c652f90b93fc9e5894114a58a74bcbfe7e294b1938,
  0x9350da42a9248d2d9abf43c8da96c16f7276885e91c2f20449da27d95120a851ec2f0b6bba62a38633364682dfe7e4eccd41527466a6b90bda723362a90a4682,
  0x45689d23311425721029dcfc31c3d63251fe279357c848e6a451d4ff4b67e52c74949827f95259c9e48c892c6848512a51291ae4ff9fc144163e1b431d7d43b3,
  0xdaa407931a768fcfcaf4a9522be4a378495779fbee23210e7095c959233111ee516232d3e443d72548f92f4a190e4eae4a908d36ac52a0dab13a89aa22b942bf,
  0x111bc5d9f8a9829278caf57252cf71624747dfe6b19a47dfe43ce61ff3f918b28e67b2142750a0ac73444f72506b13cf66f09543881389931cc158e7250266f3,
  0xfc3f93c3fca9059329eb3f5c8a914cf513f5ab449e4716a7a8f51f45895da22c46f444468b3a3eb5278c6d108891a6343d059f84f33aa48284fe96a993a5f2b1,
  0x20ab428685a8ab92b51a3f8484bd5cd9d1f318b91f47f2dc
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 18 (p512 [
  0x928ca3ef537ab48f8b5c9dea0de5a84697a5491cb58f8fb2741e0a3f5052d482a7654ace609fa7d4c632d124e494b55686313f35a3e8108d5aca49d68c8d2aa3,
  0x5a1024290e4ec9d3f0ce49cbe21d36b110ec168bd4fa040c149d468938d2469f48dc7c46a5a2bf279ea466b5ab44ad15aa94483eb042d41acf726d9246c1c49d,
  0x21cd1325f28d24e4da4a6896aa95686b0f75e9f22f4f983a3413a879688e97a49e3e2d6132d0cafd4689582a48c9c278ca163074297a4897c8710e9b82b44589,
  0x37a12648609632721d0247c790e698a3e3f4bd4753a948186bf1f51c87829454a51b4ee328d6890921283af4f50be871a243ad459d1f939ee838a516b1b4a5a2,
  0xa236ad7ca35ee2f45892a688a192b0714a4f4fe1e793ecfe2e4b1254f9060bf6f68d8ad1396096f42ae4b10ad6090af9192a92dc3c568b1415a2379f67f43a6c,
  0x6128e8f54755a0f29d1524e92aad9097a4c525425730f838b12e51d33458a825c837ae435ab4569728da428ec3ca0a7291a5a1f63a4066b195e8b91a256c052,
  0xc923abc379ea1bd723444e9a25686f425728d324ae1a2569728d324398c637b5c3e4e484a99239298c9088d3e55a5c87ab243e60a6495b8714390c8d5f2709d5,
  0x5f1b42ab091f6be2f4de8d1457ab240de8d5c8571bda2304c990c642e4de344a913cae59c3f0ded72323e20a8c9bd72102c909946a55ea49509304828c17cbd4,
  0x1a8fa9d21c27bec488914057a5f01ecdf
         ]) (by decide +kernel))
        )
       )
       (br 143
        (br 75
         (br 77
          (chk 9 5 3 3 5 19 (p512 [
  0x2204a52f552446426aa0a09c8ac8d5a4a4c920a588af2c5167cc85ea2b43d9ea56cfca2cb482abc485728b80845ab640a522f4b14ec3d0110b0513aa2cb5a325,
  0x6b155c866abcbd3e8d3214af242669fa57a54a90954bef64fd2d91852dee427cab5f628c17ac182c9c3060a7dc8440cb5a2242b90d35ca14711055cb4517010a,
  0xe22f4a96a9151525e91c31a427325723568b926696a2a859fe2e4fb2c642957a854ae54913a6092296ccc293274091194a8c88aa694c3da3190ad6497a414a9a,
  0x96b449089d234e22f50a2542560a5ea92a5091a1f435ca144a83fd0ab9305fa71688b12944141c6f71d5c962d1252f91122c62a87c842c4c1909f2af7aa2c4a8,
  0x5298784ea555b48ca18953cc14a09f33509d7e9c6222e45297a38b042953504d7239c3c13d3f99a1f2318222287dee469d8e8950f2b12a4bd2a63d4ad5897b0f,
  0x299a7eaa495a49213547d2521cd5a6abe4a919a3d90eb938bec14b59125725e94628c853892a12a46ae4a311a90c9cf23043ca863304c631cc2c5357e9f290a7,
  0x519a3362a9793382a22416422bc88ccc9ac3c66a0a69c543dc855212458972f52bc2e6427ca5a548fb1520a7a95e39c2c56c44948a95c9eb0f4a9151452b2bc8,
  0x14615a57cfe5a6a9722bcfa4847d3e4909f31543e669
          ]) (by decide +kernel))
          (chk 8 5 3 3 5 16 (p512 [
  0xa8e268854c84b17d87abec68952fd1eb15242859fb050f5ab9f6a9a76bba16a1c3c235ea1c61703438fb4ec2908d81b049aa226888671398f534c897fae5166b,
  0xff012067a8a522282b04b194b4546504d52c7234a460a067a9cc569ea225353d5151ccfd7d83ed6d8f4fc7a9f76749e4ab96985894a3e9828eca44a8e254bfc7,
  0x114d498c3c9289f7d90511a82cd5115ac049abd49c88e4b12721ac66f5c8b1c842793e9dc3d0313b4e4de3d66a88ca5a20b958c0cad7f896ca47d354ff0b56a9,
  0x7a9292752a4488d7f8ff3db443fcf50da548855290258ae4c62c425ab41e50e2b53f1a33326731318c118d3e1cc5d12deab90d32b4c695bfcf6470872d5aa329,
  0xb13fc733044e9a634c637a9fe7b334
          ]) (by decide +kernel))
         )
         (br 81
          (chk 8 5 3 3 3 15 (p512 [
  0x6a9497af94a91b26e4b27136304b594c760a20b292743051a458bd4a95a3f493c15226b12a4860258a162032782a6e3226c46503838f54b6af451ea96ca646d1,
  0x7a4ab4d2d16a90c644adff0715217a7c952669be823264a9b809233e49b2a50ead1ea4e527968409534054596bd4d611b071829b11283945c389b2525f13e469,
  0x304275825892721d92f92be2564e2552769a322c50f210735a9a61cd3646503133958bd4ac634dbfc25af5a0a32aea22a7a4b290c92d52a4fa760e1
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 22 (p512 [
  0x151ce0e5f1726b10e9b88811d724dc1d02793d9a6294af2525cc3c5c94b190c2578fa16c738792b484a51f632792923d5320ce6b0d6ad5a9ec484f556b4e4e9f,
  0x8abed2357840a4631abc8e334850e243c1340a368b439e53611caf344f51295c95e08eb9242ad88c1c10eb9339ac56835a1d07205729505f217072e8d64d8415,
  0x8b43a6c439292969246e0218c14f82c654399aae1c468a428d8794346607072462f96a3057f1c42af231c94a8d439ad724492b11657a04a509a94a8b5c95a870,
  0x56d057252962d1192a909e3065a44464ce6423d5f22e5522349903ca15f628a86b92a4c90b937a46c1999392a6362e4c10b9304f946993391412752968c8e1e,
  0xb9852ab9095c14de2f7213e46b3355a3341860ab980aa64e09e1e5621725891c5895c5297a6f149468b13cc3c3c8b93f48e923014687187c64e727689075b549,
  0x924ab1082b04b1578d352a547c8f939a4a292af1827c9cd2553e0e13f4852ad3464f933602ad266504cd16b57c1cde3550108cbd4fd6accc82a1f250f2429822,
  0xad908579629522a88915445a63360ab9222ad95856d49a8abdf33315e5288b54c574e852d4caca0a6697a54a63215c866ca42e4f927a53212f55b0f83860c14c,
  0x8a8415523d982fb2af411a7252b2506ae3ec44d5e0a69bd44c873468f6ad90abc91aa652895569055043aa54295a6a89aaa1822d9a4ec154154a32b91526997a,
  0x9ec8783ab450d534b44a919414714e454bec7b0974135452c95720793ec8dbd93d5b211162b4f515df62a53915b2daba832b116959a617a7cded5a1ecad54d2b,
  0xf61ecd321645a544aa760e5f05f25631
          ]) (by decide +kernel))
         )
        )
        (br 149
         (br 92
          (chk 9 5 3 3 5 18 (p512 [
  0x888b42484cc4a88b2a0d0ca1aa2fb838d50cda1a1298c1e8e3dd572becb8bc1eb05475414267e7bd9c40516a0b4d2f2109505745d5c809f7472032f4bc56469b,
  0x459aa957d9bca291551666424b2a7315444a0c75a7318385928ad10a6a2cd3a193998c0483945465ee15e7e1ef012ce59cfb5167eabaf52e405a7092de8488d6,
  0x86e52af4294ca40a54be0c25f42526d31f6578fb22c7dabd2a3ed3e792422bd2a4f83515c1893efb57d1617afb27e128d09297a1889c5769890953051e4568f6,
  0x922666fb2bd3128e52cbcf7b39ff194b88096c1eec5ad29ad9d2568a02972bc2866b80b4c6889734c69a8691584d7192333193899abc572d62ca224154108126,
  0x98a9a2849a64546aa870522a2ba3a84b4e42f50623dd57358d34fcf7988f72ae7b95d530cd4bdf6a09ee82e5c5f0109786290d94894c68e4c5ee25efb1780c50,
  0xecde9334ca7070ae953734944c52169a868cc05ee1ee84aae6b16459c3122622354d184a7216507d2fa29ff05426424a44a83765183391824ad1e2afb060d953,
  0x4c3e96a4f84991b454bdf6af13f033d87b8b67da3448d514688d54abc11a37aa49f579ec3c8579ff3310b2340c2be46b9d451a23433ced524164e48d050b6f73,
  0x2bc979757a1848b1f4b54a89540b4c3ecba16cfb1a298995019084f1763a10a40c862a19c8b4aa34388fa408a51f5312dc9d262542e91a6891657d274aa4cde2,
  0x7f8bf885d9d7f546773f34cff35a5c17d2a9f99a1fecbd3c6897e366982f1a73b3fd2f47050dee9dc8cfb46a1613e4a9e4b50fb0ed3ea392a8d579a6242316f7,
  0x52533a7a76578a2a9f1b34d0920b490a6af97a4ca89a60ae2f2584cd1554a876715cd35782a57782cfcd314a69a469ac265e
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 17 (p512 [
  0x466616c249830125482ccc8e254f51c4968e291c7458a13254e92d20a2c64644c245893b111f697a4a28cb182c65021ff0508b4260a4e94a56a3ab194b452e9b,
  0x96b04af26657ac63291892a32b1335019087dca62a3544488e305aaaf2b44149557a752913a11d02b17c8ff18264abc9d23238ada928714a8317cac516f50495,
  0x51d93c647fc8d7a414471057b95d628d3ec55423ac60a569e5a219b1128f1522a06df2549c43e5625ec941f43e91c31a457a1f77b5fdff010d52764e97899a76,
  0x5315795a10542e822b4af99837ccc9983b04cd4a869b053f27022ecaaf11d5f8389d0fe95938814f8a351e46b17a8f717aaa8faa32a47b9468e840a8c102a327,
  0x591c0457a122bbec7dbe51a3dd2717a64bfd4324ed53ee3216f102a32b58257857b04909214555e275469527eae25442a2ac113a56b36670713a3e8649827d27,
  0xa592444fb425a651d5c1f3655edf64c511425a611d464fcce0e1f53d3fc238b70727a989aa908bd8393ad3939017b86aaf46ac54505460ae83af4953dda6254d,
  0xac57212858d324e521c4cd07c25a762d9ecd3298bf92cd63d4932a4d31a73ba393b24b2927494c865e1ac66896a124719b333ddfdfe977dab41f4b1153292744,
  0x3a1b43d52a57b4c255a616c7b28cd15ad0425526519a32308d91a7e5224e5aa8d337f82d9525aa4c379233dcd32b8d5499234fca491bfcd61a61fdfe6aa4c9f1,
  0x12ab14085ac8e529f05e96aa52a4ce42d3e11d19133bf9ea11c5aaa48925ddc96ced2efb084a2ad31f457ad5263d8950752c8fa3d895a29aab50da4ab2438a7d,
  0x1f52913b2341482927a294550523949ac5e8ff2744a4ff3e9fc7faa56a266ff4a4a982a4c4a91a5155325451912c1
          ]) (by decide +kernel))
         )
         (br 161
          (br 104
           (chk 9 3 2 2 4 15 (p512 [
  0x2f058c905908a0c8d314d5218884695a978eae4b388d3082747187a0af54646d1d4ad4b8ff4c52d7bac47fa3a25c4be5c25e3298d9d4f5c88ca5c7f58c9cf29b,
  0xf64150b11d0a2744ea8a7126562f51722e6424bc25c8ea7c9e3a85c0449d0f3992e25d2a254c1458ff29f2722e0259c753fd1d0eaa8c9e0b194688ebfc5260a1,
  0x98ce699916116b13abf459e8a9dc943d8a560917058c8b929493c942f583052032d13f80a6243e4b2324a52a7a97a024ce0b198e9214fcfd43cf91fe85a0a25c,
  0x49c1c529fe5c8939eab954e4a275f64b496c0493a5a82c962217258bd480a4b1107322d725496305918a50f5a2c152921e5164b1117301909012032d0da15880,
  0x69d8e66b3fd16971727f8ff829338c8ff16799c45191119f9fe6b4593f3fa4c1ee35ad47b962733e9123c87f1ea534746b3d93b21c5313e414537bc8c439fefb,
  0xb9a6687a2c99ddc4bd33415458ca527f9ea414f59092f4c50f4ec90a46f513f43d3bb385ea5172bbac
           ]) (by decide +kernel))
           (br 77
            (chk 9 4 2 2 5 18 (p512 [
  0x94ad4b9a72127dea25c66c149f2668aa0a42d0597a1e4ccaf34d0f4892122b3f43c4f83d0e4ed3127698af68efb24e4bd27122a99f9479a88ca5cd390c057325,
  0xa8b94c42c5a68716787a5c8290560a626a85296287112977aa2c20a8acbdea93cce431917a3f4f94e8c9949234be8a1a6919ee7daf4c980893aca82ac41aab12,
  0x7da4e999a64ccd348e2a87bd53218235ae421691cfd72fb1aa7aa66032120e21f2f7d94741d4f5055a93891a66fb2b501a487fa1e43e5e27a954bd5afb25ef59,
  0xe7e05f7f13aa9d9e1e977d84bd075cbeca09a66a9f23560a8a88b34c97454ea3eebef51ea4bc9c45a2b1d1ea6a9075ccc6662527c9aa1cc64aa4bd27e2b07129,
  0x4d316d469294e9052944a5ea9d2f68a9887b43d9ab907f578ae87915335115c84b15e2bdecf938ab44587121e69a2d726495a87059c8b5cc2cf50f55662a88c8,
  0xb294bc82c8d2ea927d722e4ad3e54725dea2a4172fb9f9fe9725f47809ef3522a888b2a08d343c4b9a6750d7451623555e698af1acd33ad05ea1623d982af29,
  0x2a9796754652977d8ac99a87a7e91c552f12f8392e3ed0791901889078ea2c2360e939119fccd7ab919254c25d0315133274752958bd40c2bd4b90e22a97a5c2,
  0x25d010469ef0143cc94c94712f93c041a6ff8ac1ea61fefb264f79faf48790f455f680be47c8872f43352ef97dccc28a1ab23296
            ]) (by decide +kernel))
            (chk 9 5 3 2 4 15 (p512 [
  0x2140cbe793da7c7fa3a18ca51e62a14a8b25e8e91d8ca4eb50f68d0f69d94e061ea8d2744e964468cb4b266a59ec414954e95a4bd572aed3a2a62fb90a4e0eb9,
  0x88d54c7da2a3fea68b2a6164fb45a162548d11d521ecf52d53b2120623451389120e22032343ccd2951a19a80a34715ac84388a246c0cbe4a4fb204222408e7,
  0x43cbc04b3d91c668f6a29a623d9d2e0cd38891abdea35d9c2bca927c4b9aece239ec9795ed343cfc9f96766c22deacfa332f2af0f4b84eecebbcbc94d050e939,
  0x6b3a5cd61c50f58c43ece975ed5c459a6335054bd2e274a52ae8aa66975ed1e6a135336ce45abc336ce23a5c34c471ad0f465ea8089d88b11d5e43d054fbd501,
  0x33fd0f2394b4fc7fa471535a5c8a8cd4bd525292fa9d1d7a4fc238d34986b17d0f1e485a5e879ed3e455231ad0b0f592a330f23223cbd2f671338a9198788724,
  0x4843ad5aa1eab5326524ec8527072ee267772387bb39fe59c8d088a4d2ead22291a250e0af299fe48d13673381051669a1e9e1eca4a4c8c95925f454eece42d2,
  0x792f3541fecd4b9933f1ea64be47ca5e87c8526870fe294ff10f2957a998cd7c91d2f4708788e9f3d8d61f26497a7b28a6a97a7f8b54f8c9439acfb14a8e9325,
  0x3d65e73152579fe25f01334719a8cd7c89d4a50190a4c399625644ea53214d5ea2a4bd579fe7b16a648732c59a7f89f5
            ]) (by decide +kernel))
           )
          )
          (br 77
           (br 146
            (chk 8 4 2 2 6 17 (p512 [
  0x4cfe468582b57a51cf922ea69da47091167c9354863282b4c7c8a95dd215c909568a9414f93d45c95b21b3cce5e19ab911256af4a9a5f2187a5c3d96748d7ad1,
  0x3a2b46d2a5a60ca8cccd0f7d8ad2750f98c1e42b914a88965c3ade2fa82a6a88d9489b387c91d83414cd1551ec855e8bd569f27ad9e8e1512b4d54d57258d455,
  0x4fa8a93c1e4251d019ac641fcc9438c90b17d9a72127e0ef50bd1ef316988b13ad327c577d8d322a66a0afb28287cc46996b295f62954198d4e0e15b61117771,
  0x14564cc49f1091fc914057a1bd094a5924fc1c266f92f60e43beca28c98394721df613f0790cb421df683c8c46d528393e5ec3c3ed07a98
            ]) (by decide +kernel))
            (br 140
             (chk 7 4 2 1 5 16 (p512 [
  0x293f0529482cbd2312b315cc1c998d527e124ccc22c484b5572515150e2870878aab4d10d34cd0fbface4be0a0a5234ce2a977dc84454b90b1b7a5a9790a8ef5,
  0x10828923dccc3dcbcff43c4aa02ad1094c5fa20a3ea5abd99b448aa0a6892f59c6b4157b354b8971730f4b48aa0a6893f353250efb1aa8a992aa86f24effa98b,
  0x27d3526ab924eb38a9458c13c8b7871398fd9ca2c9f0c14fc9d1ad
             ]) (by decide +kernel))
             (br 131
              (chk 9 5 3 3 5 18 (p512 [
  0x9ea7f99a415526f27d090f221491a1cca66a2c49a5ea8a8a2367209369952a8ccd0b15ea8c8e9287bec99a12455f619b094750f455333ed1a5651d3ccc642b9,
  0x688ab24bd25a484958aa3a88cc490d2490a8b015493343c2b97a8d4fab482a2a43cd3939098e891ccd2f7d8cd28287c551d9882b9bd0912b3114a98beea6414a,
  0x32494c3cde35532f94a848d1aa3354578e68891a64be4878c948cbd21e9197b3337a544aa52fb318c10faaa87d59dfebd0cd3d49e319213e4e2fb0d5275f2793,
  0xd9c49d338aa3b531094cd474b662359f7217f8afa5a7dc54d51478a9ea0d31ceaa6f1a6f54466619a969ea4f7d8af1e46695e3c93c7a9aa80d4d33212be13933,
  0xa81588a4a0257b04a88f2b14584b6bea5274235f68aa4eb11f6cd4a8a535452ac48d4f8af0de22d6257c1448c9e8a9f24aa4ed351c841fd152bda67d8c919291,
  0x3e8609f5313255f274a4424c993a52b147446a0a6087311
              ]) (by decide +kernel))
              (chk 9 5 2 2 4 18 (p512 [
  0x4c4693f5dd9b218d8d12a44b91a7b0a94b9c442a2e1e354a94fae4c913e24699ceccd43c3555268a473116d42cf94a8e2b14b9928d87e9631b43c9f3fab50efb,
  0x1b0529491a52274817c8712664211c5f3fbd48292f7e88d222979988b1234452f3334c459a60c4d39ac55520a925e477b0cd2a51733116549c4d3152319ee423,
  0x11af510943d72cd0c1295eb2d0cd2f6b25496d7ac569225b0942ca2be49f99a5e8a254c56622162164633662b92128aab60222c2553a94cfcff9ec852e54c25d,
  0x2546923d67b3f0d584cbece22284ae454aa2b12a3751012c4adab95ca3cf72f232a6abace152a8d9e4622a84933b3ae61648dfe42d5387828c150f978a927ed1,
  0x27c9eb150e2569821ad054d4ad549a32908e809fe173314f5010cd2c662a93e62a2c555346531127e6882eaacdbe7f474c5fa4fd2f9a8d1082a12b9255a26a95,
  0x7a6b555cc14414d35c95a5e42bd1a69a7e4ea3c8c5164e3e44e1a72748cff9fb243fcad274a490a35469294952166212b314b5354f501568a2ccd052544aab55,
  0x8da7a4f5727bc9c870a5939fe237273fd7a5492746c3464e9
              ]) (by decide +kernel))
             )
            )
           )
           (br 125
            (br 75
             (br 53
              (chk 8 5 3 3 5 15 (p512 [
  0x969852526b98787edbc1ba2c8d10b90b4e7e8925e08d2f0c68708e4b5c9356a8a4cbc6d2b5a63988708910e7e87d9c59d0e39b45169527618c930f73b23a46ff,
  0x3311152d314a2772f14e7e698b127e1e8b36ae4568ca6a97a0655ecfcd11a25a93e57152689a66d5c9f44f88b2a6d35c82c6bbe5c84a5f675ca2e1e730b9458a,
  0x224bdea1c52669ca498ace6984fa1c465273b1059f9a72597a460af3f27d6713e93878713d446ac6baa9323091a350f2f13e2a51b0f4584b2f44f97a97cd429a,
  0xcd3e4bd1
              ]) (by decide +kernel))
              (chk 9 4 2 2 6 19 (p512 [
  0xba88ae50e4090f21c9fa5e8785493e5d4450eb9204bb952ffbf93c42d2f51d0e4bcf5399fe2e45c9aa39266ff0b5439fe21c82369755a5644ac3d2f6898cf647,
  0xb93167f8e669c04f956846ad4a968a243189aa0a8d1f53e13eb93055a15a4fae5a2714987d01507e220e4a649ae49d8fa9787d255a28109327e8590c5b5c827c,
  0x6316a2d93c4291a3f8731fc80b442eaf480be4ca08734ae4b2ad0fd6897a24a7f9f25b2793e7d1254665e7fa1e43c735485b4ed0f4f8a90f29f2ef0f9085493e,
  0xa7c0ba88a7cf627d26ad056cba3265cfa21d263db44e200c24e7e279a23ca2c45b4d122f276a3858c84a917a54cbc25a8e4fe5e7fab4c63447909c870a66896a,
  0xe978f2bd3e83690b4bd3e279ec1393e8089fcba4d5a1727a9f425a4c2e43ca4c7b9fe5c438962b6889319a97a328293f4652f90aa43d64221c1f2c47b24cf59f,
  0x1282a6a5eccd162f5776987b56cbc242b922468bd5170f39d9c4051a668f22949d116d319b0b1628d5e8878c52f5cc5d465055490b0acd3278979a76126691a1,
  0x2a65cfad115260abd1656834d5997a1eaf13f43d6a9c909a385c85cba88a1cf62749788cc151199aae87ae42b70997e5c4588bc5a1c97ced26112bd9733354c2,
  0x7fcccc64bd3e7b2f67f8879793e27cf6d325e4bcb28791543d215aa461f53e3d4fd2547e9f5a28b1012a4b127c57316a98296772127c5613cbd471530f11a4e9,
  0x16f10e7f8b9bdcccaf09e9fd5c3f89e10e
              ]) (by decide +kernel))
             )
             (chk 9 4 2 2 5 16 (p512 [
  0xb19c73242ad344398af29e5f5ca2d1a09d27ad4689153693a3549fa0e82c8c6a8e335468713cae43e8be3d61e57911466ee2bd098387f0c64497cf27b34d0e9f,
  0xa6c95796a59d0787aa4839fc4a94b1990ab45a8b5349f23fb450e9328a8595217c849eb0f688499fcaf5682bd2622b21344beb90d145c2c7f08ead3c817e425,
  0x2fb460e5847120a892c244a6afd274112a96686998ca94ec844065e6a8af1fcc915e5a94c6b9f84065acd1aa948af51e37350479f8c67f7c8710e2f91673fd07,
  0x8b54fcbd8dccc12a7e8e28b2f8fe2374f3fc7335d5da21e454a2c63294426664cd099782529d2792a5f458d346551c78af91c842a43d545579fe35c86cead0a5,
  0xab42fa364054a46d3f13c4a94d52295492bc5e91a6689f211164689e3194a11b9fd3d675485f277679094c90a9238820a2d4a6bab82785297d169fc6c255052f,
  0x12f13c531bc4889154cf634d2f1532312a4597c4790c1c45827e4f82b4c8b5489523a1ca58fe1fd0e2b
             ]) (by decide +kernel))
            )
            (chk 9 6 3 3 5 16 (p512 [
  0xfab945c6422d730b0f61c481689acf2146458e62b9f49d304892f44c49e2985e8828c61e7d2620393e99c71919698797d16b90b29094615cd52f4d685ab51a9f,
  0x9204933db44fa1647d08e24cf690c64355264c9ad5a15a6b039b445f3ea2c6895a238d62e5027b388cd15a8c8d6aa9ec51c2d2a4ec174811d9ec1ed5a4a9720,
  0xb787d32e8d14ad31da2c6895b818bd5783ec0d214e9ec5a95216d0f468d10aa7d0073fcb68d05f81c3e7643d0322cf6535ca4c1ec8586b1cc5117d161fd262e5,
  0x54562e76a58c9146276965b0e6489ea7badc0c632427c9a22d4d3a28b56a8c63245496ad53782a4e7033250e1216986f6090f677f9ad5a10ebcae640c879d96c,
  0x8a542352d5aa25026b68a8c52a5a4a83d6067d3f9523fd1222c93a5ea50b2a9828813fcc10a35a8ca409fe5e9f47a94a95468bd3447f97a689ec48d0f16ad55e,
  0xee12bd3e4d614a144a53ead48c90527693ad4b1b983ead6472908c9ecfa9887b2353a949cc5885746a0a12591a5ab54642d4fb059483da34469226f0c17a97a4,
  0x1ed5b116a92543791687d4c4592a42c45aa49d98c841aa4f18cf64aab44641656a7b42d2a5e8b52069da4b293fc449927faa44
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
private theorem m0_sub_7 : ClosedState 218 (0x2001000008000800000000000000000, 0x2000000000000000000000001ffe8aa280800000000000000000000) :=
  (br 74
   (chk 8 4 2 1 4 15 (p512 [
  0xd476671dd562e5277d8b917b5321c7783c3c52a4a4aca928e7fa36b93d4fa0eec52996a19cbd4c861264b518a5a8be2991516af52630133c9c4958a7725d571f,
  0x4a3b52c4152b3ea9f0b17b54df642480c947dc56560ee4b9f52585af5721253192624c3f2dcac9294a3552d1aa52c951917a95c54fb0b62893414f92f56b0703,
  0x9325c671f4991dd7afb0a53558a7d86acacfb2b57a1f6b990c642ea1225cc27dbd41732b8a9f218cad4c97ab50a61531525e027a93324c8722aa57dbfc4c9262,
  0x25cc514c14d8aab126bd212185565ed0c990
   ]) (by decide +kernel))
   (br 64
    (chk 7 6 3 3 4 16 (p512 [
  0xf277010da448f6418bac526c53c5d62b248708741a94fa13b82a5e9aae5f64caa4a10fa6a8ea1055aa7a3ecad0f0fa88a3a8796b07628fb202529aab531542f9,
  0x4fd2b22a9719c2260e87c243da564b85f1d61628d2b415f619c754fd2b809f419c8382b14b52642e85d21c839ea8fcfd2b629360750
    ]) (by decide +kernel))
    (br 59
     (chk 7 5 3 2 4 12 (p512 [
  0xcc14a32d98c6a9925e8ad4245e89afb3d4a13e4ba24a29a6a6a91d5e9077c8f984b14929aa4247d5eae60a7b090bd4c5938c58783db14b9839f63ec3db15f287,
  0xf0dc8d0449aa61829ea4caa406162cce56f9136299052645328e023d42ad8a7a8c544c15520ea55b14bd7c82e912bd285f6571ea4248d22ab9829460d4f511a4,
  0x11
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 18 (p512 [
  0xfa4baf64251ab421d0128d8a21c7b54843b14a64ca84928a61eca58ce3d9f57ab9838278e67d10b90946ad0763dae4404f5176424cd250fab98292f4caa63e63,
  0xd47f9279fc0414b92a021c4617cb14b93dc1c5cbed0ea91462a5727c942484f928dea194912a4529225499c871ec194873d94c85a56213254750f7c9845e8990,
  0x455490f620e7b192529a49f3f20ef962841acf074fd727d0970fc2e8e33f5cbec8a926354ab5c893264629f6414d8892ae3e2948d17262a4e0f2b829250f655b,
  0xa7fa0e8daf4b94760220cb946e22ad11af50f6939425c888ab4b983976425a4f92970712f3d93c41cf6419727acfc1c43f1ed8a325361563db149b92984990a5,
  0xc7d84693cf64dc1c3d907010f629a1213c1ec539fc14939ff157d89b0ba7b83ae52ebd1251f58a4951d7c9727d8710f649bec532acd511212f3b7d8a2c5493a2,
  0xf87d146ad26c4bdf6808fab995a4c3c8ba4bc1f50b27cfd8a24c8497442527155c8c518a3d06490a0a5c855314713c93c84af6a58ec4e7b8388349c8f9ec4d95,
  0x7a829f33f0ea7f8693e898a8d5b0112b8ca3e59539174192b89b33b164e0f44e8863707d3c87527572830e23f8ea9b03e93d36484a312f495f6b92162f826c59,
  0x54f65643d1111a30b5430a22a583b14fb1324843d8c990a94992ea848788aa73258fa560b54e49e51c7e0247ca989e9588ac255649b14ce126830892bae45ca,
  0x9914d203
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_8 : ClosedState 218 (0x2001000000000800000000000000000, 0x2000000000000000000000001ffe8aa288800000000000000000000) :=
  (br 75
   (br 85
    (chk 7 4 2 1 5 11 (p512 [
  0xb371212f5a24c8308deb92f45c90a64d445e9d4ee14a9897aa68de56b460641480af4c917a5345c7c3fc4d9fe6f22d7a424ff13624902612c64d9fe6f22d72f7,
  0x4549fa3a8893f93c0422d275c8e2809ea64c64469ea206d122e322e5193d63
    ]) (by decide +kernel))
    (br 127
     (chk 9 5 2 2 5 15 (p512 [
  0xb8f2254ce4184cc8501113094455a6891f8eaf60e8b22212b0722e424148f906849172140c7d86f1b46b1751a242f53460a3ed423442120e32414a183a95727b,
  0x441ef3b2328ecdc8a8f78ec7d7ab9172a18086b1aa4aa5ead27426cd240821529aa37ae5f61bc2747d52ae44651d8fa6ebd03eaf4815cbed522a482942a50d23,
  0x723ec3ecde30ae49935992508a5172569bc5e9f46ad0437bed361ac834749b68aa44453b4157a0ad5c8ea3593abd8c93206f3553f50d4ab97a8649328fa3abd3,
  0xae483b24de6b11d4146b688234145697240c84358fb27a128187d9a24f56946572a68186b54c777d877839bd7a14c7d64a6c378921516a8d26320c184813182d,
  0x6691f4733a83a9126315c16ad0c618d3f5193a20d4a2b5aa0d528ca1408e26305ae41222f8eaad5e89d28c42a94809aa52a35721322e4914fdf6bd40cae2b47d,
  0x1a4a98631cc920c
     ]) (by decide +kernel))
     (chk 8 7 4 4 6 15 (p512 [
  0x9264e60e2b93ecf51727904d3ec615cc14324fb4457a0c2b9408ad3e5034695c3dd7a104a3116a50c2811e48d5c9bc24264af55a232a53545ec14795c9ed3707,
  0xa54144090552e2cbe8b232978d53c8a53560a1e51a174810ba9caf4829424cd3fc1a9503939ed724aca91f6117471bcf622c951427b1849d09d909a30560d4ab,
  0x909ad4625f0908f1d03da23254887b3dd6552c9c1654a4897c49d3752927548a54ab255a1aa5ec9c3184698c9d28ca53564e05f6a94a6305bec35502528de254,
  0x32547e86a53daf44591a359251bc48881b448f9bd3626cf7271461bd363dc248fa422b6128b222b188ccd51156c757a1f5930124e1ac1b22cc617c95378f6414,
  0x12f11b051f27e9054949e819210ee95a071f378fd414b486352cec2964b094592747c8895c90a3e6f3586f15c8192f37a6c82837a6d771ce128b8c821
     ]) (by decide +kernel))
    )
   )
   (br 131
    (br 81
     (chk 9 5 2 2 5 19 (p512 [
  0xe67a849bc4ad0b1fda27c9529352c74569524d83e8de691e4710371bcd21bcfaad3457a01fcbe358dc671bda2b53154a8d04db15520d13145c98e165b26d4a87,
  0x244d84a849226f1727588875116d14088fa6d4b7f85965685ae46b3fd262b4b925662972858d65f3fc2d4be344b5418615c8f747c52d6f359ee8fdc58b0f8bd3,
  0x33a95fe2b4b53e45a98a3721216e16bd3ea4c1bc26a2c3790b1a4fa26d171524e49e5ad15e8b907542c615c8d1418b94a9bd4a8109b2deafa5f2b52eba22cd14,
  0x85ea2cd2a50fa5ebe5366f20a214711d498c95f637834ab5ea1a30b31493ae29ec45190b93396b1516a4a952f50bd68be54a1723a8f2bd1a49517af9848fb152,
  0x918a5cbd4d3712573d0d193be48a9a2459f23090b09528fb1f622d398a92d5698abd0661f73f22cd2a57f8388b222c1f424d20fb150f46a1c48b454bebd24254,
  0x2c8b5c98abd0ce314b934a95fe630fb92a222c8fb22c2d9162f95c4ea8e691f6595c84a3ec16cb2b9246122d4a917a916498b3165f08c459f6938d645462c9cb,
  0x4516454f97d879246122e48b1fcb509e96a2b093aaf42e488b457a1d43152857d2f2194a568eabd3e8f94247d9a23ec4449cad424592457a5ca94c92f8458fa5,
  0x262a38b93
     ]) (by decide +kernel))
     (chk 9 6 3 3 5 15 (p512 [
  0x448d7da0424d7a548c252cad7305132628a556505455011aab923a1724fbdbd4324d6fb14a264d55a9932112792a228e8f51eb1d5abe5525ec4989352ae60687,
  0x93c94ff222a5a9af427b6b4ce4a7a90f4a63af9152528a92963a7acad8a29434841378e2244f6bd0894049d54917210857da340cc79378c2771522f4a5458c22,
  0x52a224eab4f6405091014caf4848bd4247792995204778eae526f7046ab4b9206067c828ead44606314f545ad532649e454916a886d2a5324b59249489202528,
  0xc0d5a6b1325c91a23456a662214ca12a461408a9274b515245854af4a520ae42f5165a8d52648d80a22ad0b65a8bd2d4a9569acde1254e9aaa9284b50b52a4de,
  0x4bd4ea4c40552c92564743d5014998a889b4338ea6aa2d6a4c515465091398890292cf5015e8731332f25eb29f637a42bd0912a5215e96a8b0bd138de978ee90,
  0x1fe52a648c96a1ea8eaa47aa77062f51d80ae41f91a3d88b528b588ab45497a968ee1326d23b0117dea2d5722e
     ]) (by decide +kernel))
    )
    (br 143
     (br 81
      (chk 7 5 2 2 4 12 (p512 [
  0x515a1ddf67ac5426cce7ba96422f493c54a51562f94a4596aad4f93b1ea62936673dc2ad7227d4717ac5288c526cf552c5552454ab1156a9562ae42a927d12ff,
  0x90b90d18cb160a56a944d972315213460a7e8fd4fa244f9394948297a5ca4ad152a02314d127d13111f68885694a62d1c5ac9e2a4cc88beca3a6a938bf01988f,
  0x26cb
      ]) (by decide +kernel))
      (chk 9 5 3 2 5 18 (p512 [
  0xc1b4353b8be5284e15246a9427cc503206ada03371dcce2374d4c5012cf15938b9294fd1222e49136c05ee878c516a2f66218a50c9e2aff1fe9bbd482a953e95,
  0x728e871a894a26664a0632536830524e13652d6d259a941a9c44908c5284308df3129a2f55a7b4d9124446f4c4079fe37a248b5c88b0c254916b928523017baa,
  0x97881c5682121bd93c52c0d1a2eeadc852f9b921132459b5053b99c8198a2b6693b92158d5b9b9fc8a9634ce42454771a34d8290326731cd9058dc9dfe2f4ff1,
  0xabd2d676f71fa222a54656a1e57b3d27e88ab68ca023ec7fc057b219ba7c4760a3c915315ea4895b4bc225a299a6e1331b11333bb88d22cf67709c90852b44c5,
  0x2ad7b826eb6219ed2b13639a562dab43da56404ff0da71454822ec153d0f79383d9a2f7485361f72726cf77faf4ee3ecfd0a6af4b564c5aa225ed6d363f5011f,
  0xd4a52a5371112722d395e9424ec9dc954a4145ac94152c54f49d3f69a52bfcf698b448c9169d8b09ff2d465362f5fa5284953652cd55324a5ab447f90a5ac062,
  0x157a20d0134503294bd62852a06f5344a99f6bd3169db161e4fca5122505197faa4b506aaa69a2da6c3d84d9ed525ac047f94afd052cec8b5e8939eca92d66a4,
  0x4ca253120a405127ea62d51528183091b0568a94de06f5e9aaad18a68ad44e92568a943fd8a274ff8086b344a588aa4f6f72768d838d8df6416026889b3453d4,
  0x6b0a54f5315e845c04d1568b5508a57a86726a9791a9ea0abd202d55cc8493a3a6a8fd405034ac93cfc40b5512988894c53215281af4ad88d808d14052f239fa,
  0x1a28197a5718a68a032717a771032b8d117b6740e4e354eeb909962972689e43794a20b274dd2f5e992
      ]) (by decide +kernel))
     )
     (br 135
      (chk 8 5 2 2 4 15 (p512 [
  0x34f9094c49916a5e972a57b8ab0f788a94688872048b5292629a98bdd3e3ecd15a8d15ccd45593f03324689724d511448f6bd1f66497a688bd4f8a57bc86329b,
  0x6aa4bde6eab16a5c916475a21ed3f5493d26645956b929a9fad4c99b821d5268ad445ae4bd7d840bd453e0a3ecb381c7dacea7c9c9ecdd6a5eccc3c9ea5e98a9,
  0xdc4c96a4c5a209c7b5484f22c818a568cf4f52065e9a2958c85aa1cff1525e8575ac9d3e1177719331534a1967b58fdadc645a92225ec57a89e92ac52d6329f2,
  0x14a7fcb4d52b56a21c3e54d7d9211d93f4cd0b45ad5ea484fd444b528454852a5b094457a5ab4452bd64a294fd0f721c9585887256365ad3b4f516c5116b58cc,
  0x2f41ea9393cec1ccff8ca2c2b87ca5f351251e4ff4a52685c847ab443eab46893a6aaf64efb12f484ae858909a3094455a
      ]) (by decide +kernel))
      (br 123
       (chk 9 6 3 3 5 17 (p512 [
  0xf50327e9ac50d21b4de43893ccd3e1572f5dc84a4e9f2225087f40c749aa1d8aa507740d8a688d140d4a4cd27a19ec157111378895654972959faa562cc6329b,
  0x211f2b54f94626552d10a1c9d1d88a4223a2f2752125b4d3d8311b4a944662ad2065488750e229086923454a06ab355122a4d598ae6025044ac4f5e9094fa062,
  0x438b53da969e49d292e42952fad85ebe55b9b8e21375ebe4b993a422e66309958f91fea9277030817ccdcbb8e72b24e9884fe4ef94c66f1142440e4e8491149d,
  0x2627fc045ea0216aa584a631945d0c4c93e207119f890a2296d15293d851d7a4cc4451a5e52ab61990f0914a2f52616a56c9e229f3f66e1f26f4d43906b49a66,
  0xe15256a94e6c514d5593e50c06332b24e3e6029885ea630907319da2a514a424a55e96a5b95849e32a94248c8f98494ab50ad3161252af4f628a90aa630c2511,
  0xc839284c54154a7ea622d415a7362a66a52249696a20a96af4832d54b274c5298485ac2499406429f688bd216cb927054bc84a7d310a920aab5291220aa54c64,
  0x354aac45856da6127e9113f51d989129f628b95049f80c64629311cc912d4c5848892629092744aad722132718b7c85e92b2716a5ca161224e5497b0590a947,
  0x8b84885a96229f0d50b96aa264a4c49a97b2d34449556b90b95593e918885fe6309908bd484ad2849f24262cc4f98ec0485899c253e9885e952a522445911819,
  0x12f84a4288a9449d4a16a2d2f94d4895ec2c
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 16 (p512 [
  0x72ce59e6a3448ba4cbc849a222e5e8e84fa3a81b45273d6623250118b092d5133710e51e4e8197b56c1b1ad03a79039b8f506f629a481c75261dd373fa6e32ab,
  0x2d03528879894b8aa364c6424d54f21c848bd34687271275ea6a26b119b977a7cb496c845493e0d6b917262cc66e3445ca633743c748290f1b80903262d12d54,
  0x193254222490ae496c44a1116a78b544c042d516f52921eaa54c66a4c643199b8354af371f63394f59c5f8a94abd0877d8408fa871ad4a3551280aa536a324e2,
  0xed127e06b525eb3a8e2691d9b827ae5377d915173051f7218c89f484b980aa43d49e90b250e9b0ae40495324a52264e5a834a5e2ba7ebd0bd354579fc9d72439,
  0x25c9e44dd03278fb0bd2a513372b9acce404f53eca127c4058b054846a86f0d662ab4d15e9215c9b4569727b3b88ea0ad10da287274dd5b079186662f4f824c9,
  0x553f2665b93868af4688b52749f277dc141f64cd0c9e40c2249e4467f214be6e6b2b824d6a5c8af3705e3154d2b926264fb206932949e0d12b92681d0e4f051a,
  0x270949d1d404fd0d54b5117da3a8cab57a21d8b37119224bd499925c866172891b4f216d4340c7d89923b438287d2e4f293286a9cce4e27e2f53f36cdc818fe4,
  0x5a9a32710e939265692f203273d56a7b22c535350faad11982b448dcfc52905225019a85724c851cd5abd93bec7a9f63d443a854a1
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_9 : ClosedState 218 (0x800002001000008000000000000000000000, 0x2000000000000000000000001ffe8aa280000800000000000000000) :=
  (br 139
   (chk 8 5 2 2 5 16 (p512 [
  0x1af47dac5722b30726283c063b2b27e2e4c9a294d4fd1d27ead2845e962b97ec2c518fd28c6f4a851a24812345ea52454fd3fc95c8ece225469e8fd8ca558aab,
  0x187b236c64556222a7eaf50653ae46aa2a9693948d0145462a325896a83a022d52a45552a71fa6497a1ce2a13f155aab68a2a4a0a32a7a044f5594aa5e3f5155,
  0x58c52ca49d4b496bfc628c592a024a9921932117aa3254ee454c54b5193f506ad0838aa62a10836496a98a9c5
   ]) (by decide +kernel))
   (br 83
    (chk 5 4 2 1 3 12 0x2346f06aa04a139a944e84db149d8291a484ba2770509b83c85aa0fa4ec145d4c92a58aa4b5 (by decide +kernel))
    (br 74
     (chk 9 5 2 2 6 22 (p512 [
  0xb264b10d241d1c5cc8c89338538397ab5242202fb7f8916a831c05193d46aa1655833157674ee666f1063986737962fb27e83a167d8f52c50590953251f57297,
  0x94d562932a90e61f68d4b5598085e91a235ea6f0ad809ea4049cb54ab3786ac04fb331014553d5e9eb2520225bed7321063454fb5cac4369621a4b14d86d7d8a,
  0x9b20a8087dcfc324e9bc63159998fa1bc63354cf2b5cc9c406f632e9b42ea69f94d2753f28282becde414c60eabd4bd4748c8297aa526657070f55592922448a,
  0x88d378fb011350eabd999151b4fb2b5c9dc46c9fd66024d8b0c552940480c9421f31205418a8accc60252632bd13e44a9a9894a263674ee2a51d678ccad8a7a8,
  0xcbe36a6c116ce294c683136928bd2ac42cde83629eb470738a90f42d192750146c7eb55290de8d27295a022f47d4ad478ad14a0a662257aff629ea1bc7d10c9f,
  0x2565c86f298be730fb5e9323e
     ]) (by decide +kernel))
     (br 144
      (chk 7 5 2 2 5 14 (p512 [
  0x6414d54d4ac96d83d153ba090150d0720e80a0a9b2aca31f69d9286f27455847378fa415554464a60e824f1aa5d06f11c73278bafb54ae41ea41a03275a972a1,
  0x4548aa020831075b7fbecd50c627a7f010e292a0f112031b5e9015a9eaad2224be0a25ca38a9154465634f279f8a4a7f0512e93cd44d9569ec54236aa83ce66
      ]) (by decide +kernel))
      (chk 9 6 3 3 4 17 (p512 [
  0xad39282184a367629590228fa774e95771354446e2ac9aaad93a7d4624e1f60eb958851d9d3920a66e6b2725c92aba9ca8e9396f4ae0e20511495057daf67b3f,
  0x954118aab1f4fb26aa4901446664445d42e823564a514fabd5c882a228a9dca7a4b27131474ee2e4ad93c045c553ada5654e8f070de3ba162b32741ee2abbec2,
  0x1d5294d9110ba27c9e772b82962a916a2528eaa4bd4548597a95c1d474eca885ea3695d854d2a5f61f7355c4d52226aaf4a9a08834d47b5a8fb46cab92c9d8a4,
  0x9392f4ba7c18d15294831f683ae4316aa2094b4908920cf513b9290492912295152799c5d628bd174fb5ccd48094a3a93e124822e9333547d17a835c80deaa49,
  0x6455814acbdb389ece4232919ca2a4ad136751b14b13b89592b555538a88352a5220c8d2628a94a94cd420d4a8acad46c508d11a44cd45a9aa9ecad46ad162a1,
  0x7ccc489f5235c848a95232cf0712783a468aae4889238aa4ead51899c451522b4926288ab4a88aba0ae67a0ce4cbf51516b079787d22afb3f51958cac7a8a30e,
  0x2e41e0a7f89728e2afba4880a9b551e4518f2611054ba2a4151593bee6ab91f68387d0fe3e9dc83a3431a44808bb27518fb41e5ead1011c64e8e883a2a4dbeca,
  0x15a491523aa55566b3d1f682905a391583cbc4469a49e6242c9b8389710727c15f641cfb1f6972aca38a9054bc859370720efb20f3d9290513651c544da17071,
  0xa9a6c24e7f99d124ea948ec8c38c1c20e823895749d07998a5455079294f29a9148ca5a488d11a79244a59aa8c3b8793890751e4a2943194b
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_10 : ClosedState 218 (0x2001000008000000000000000000000, 0x2000000000000000000800001ffe8aa280000800000000000000000) :=
  (br 149
   (br 151
    (chk 7 4 2 1 4 16 (p512 [
  0x326c49ae4815ec24629625c892ae4813157b150bd5c992494998aaa47a9725e85ead62b3905292e9ad15fa584ad3151d4c4629aa2e57a40c24f9838fd3ee3317,
  0x3ed4b0a17a96295324bd1625ea3ab924a9e923494c5264a52c458ad4c8cf52a8e89
    ]) (by decide +kernel))
    (br 159
     (chk 7 4 2 2 5 13 (p512 [
  0xf93264a7415d271b568a90760b85ea6cae4ba4cc9872908b56a90758c2c3baad721f29296ac528b312aa9ea42a5bd68e454629ea9096af911b80d2d6741d4327,
  0x925a2d5594a8b9255522b4b93e4a98e92925258a03154b4f920a58aa68b6f0b5498fb05b8d86f4da4d0b1452e88685a0c3e53a559aa776288392a9342c770b54,
  0x31452daa2c56a3558a950d52558a9085d5c962a
     ]) (by decide +kernel))
     (br 131
      (chk 9 5 3 3 7 17 (p512 [
  0xd11a85a4a4c498c05aabd282b52952a2e48a9749554ab4629465896a1ead50776aa12c52d4994a891a42f549c6a96a3198a951731716a628c57cc750225552a1,
  0x373306e935e882b541fd46bd2129190225b23495aa8aa558a2e45ea4e94894b24b927c145ca54b154a6c454f28ea0248c6aa2a448ea79174504f290c957220c8,
  0x426d288911a0a0b255e8a2926a3a47054444e4755e92b1528a84a2f25588b12128a9094568aa9af42eaa48acc63ab91aa3d527408f55a8165aab929d2a4c44c4,
  0x8fa934a90548484a429540899a4e49e0a7aa567a4844e567486c31550491a2a454d552cf251a43090be12767b5ab21e44d448639cc9c8a83b1aa8adfecf31101,
  0xc91a4daa24cf9294234936aa546a87793a2a793993908d4cdaa9545482a2aa9948348fe7729c8aa024564e950ba8b92a5e9aa8a9e502c51054684ce9ac6c042e,
  0x989ea7d8f540502f91aa24f25828ba58aa44489d354b1202817c92ab50a5a29ea1c5514965a1465e9bc93938258612a515319d
      ]) (by decide +kernel))
      (chk 9 6 3 3 4 18 (p512 [
  0xd5f6889158c8b3a547922afbaf89a9ab0142519a7ae66241509272f51024ebec629054844098afb7c8934aa9c90841a4ca78d9aaad2327d8f53e4fba5a854b27,
  0x72648b928f013d62b194b8f5162a911b80af4b5ab23c8797a9118cb147a9523ed7a588d51e43cbd53d62d7c506027a8a0c054646cfbac941a59634f09b4a9524,
  0x4729c6a9464d90554cd554838a42bd24d2a5348154d054f91b58c56321e4ad2f42853685ae42125f26c670bab15cbec82952156954557290bd490871534f52ad,
  0xa9eaf5f29d038952569464daf62ab97d8a5cb53d1054ea3a9ea96c51464c89f5098a53ad4a9a3a3e4c99eace47643152e4302918d8a18a8b985d35ea4151120b,
  0xb55ae4629464a95635572a18a8c52b43c8794a95a9314d2b59262a9c568f91e4995394d9982654f1542cadb78316031552d05a7d141461353ec522e90932a724,
  0xa3ca3a45cbd59c834a8bd4747951879a58c916728592631e4995383e5aa56ad4bd13559d3b8288d2d54624a4d1e52ac50ee53862d2cc94168a49557430955e89,
  0xd54a9471922a7cbed8a1f63ca128e98a812556a58a9ca6909a594e23451a96aca7abd11a28d7a254a35591b146ab99a167729e0229f154c4fd7d93158ae426c9,
  0xee2eeb3a953110991a62778c8a53e440697157db147d885bed7a112772d45f23229636bd51943126fb2d52aad0f97da1250a621f6fd2b4f2548a30f946902d50,
  0x4e3c9155187911da592b1b22b6122aa0d14
      ]) (by decide +kernel))
     )
    )
   )
   (br 83
    (chk 8 4 2 2 5 14 (p512 [
  0x1ac283c0483ae4b1549794ac8464a467c9527e92a4c92d26a534ad92d7d2f0ee569f29ea33291257ca747ca2a204ad224f2949fa5292a205334522b312e5f717,
  0x374f93862a622d4c5a9c1c54a72a7c6d3b0ce2932754d25649325884f49d6afb97be4415077da36ada8e97a1e2846735450a029da368118d6a1155691afb1f2a,
  0x84ccd31252abcedf613b2519296a12324ef232a662c3c948b53253afb8384960ac5192771254f49d649321e449a94991d8a289ac93bbec828ee808c52543bc06,
  0x62bd43ed8b1548c89098b25f7271674b60a3bab64a8994d84abd44392a
    ]) (by decide +kernel))
    (br 161
     (chk 9 5 2 2 5 17 (p512 [
  0x5d5a53dfa83499350938a89556d15313f899d2c3ed6b51d7a6a8529ec936285cd2cfb50898c852f2969556c54485f6314a7af4fba5cf45f4752a6971d8395717,
  0x7fa63597da22928629f648d2a935be02bd1ea16ab92643d5f64c936ad1f688c95272193cfc4e902454b64b92f2428c9fa9796244ae4505298aa220f2bd5c8372,
  0x2a721475724851597af43feb6b59054843160abd294b10f590cbdf61fe324b121bec9b3e83dab532a92d669d2f498fb264bd3dd2e0e0b9495f64ca4c4c95ca58,
  0x4cd2f7d92524d33263572e41ee8e2429548eae9b87cd45eaae9782b92e91ace774d93355c98888d5dfea9972fb878fb162b52423fe028883dcccfb6287fccd39,
  0xd9f692c9d7a5aa555a1ea43a7cc92f424c49a67270fb498934ce4ea38eece3eea6b924e16a95838b927dea20e9b8aab65f210b65a92d51e027a9573d6662a757,
  0x2426c9d5580af449d193d52530a1e3e90743df6a95c89985b26f3e8784324d7307026aaabd3260ea927c2b94b0e6fb13e9b5e87da02bd325532711a1367dc1c4,
  0xec865ad262554b56c1c43d2f7d8c51372f49e0e2cf074ec839f72f988fb92d4c24e9f5a90f132951294fa85ea0d549a1e9b3ec9384192e4e90c79076938388ec,
  0x20a4bd058cb140f32755dfe079939571dd9d72fb05b1
     ]) (by decide +kernel))
     (br 65
      (chk 9 6 3 3 6 18 (p512 [
  0x3568951465aa7cb1142c93f84fd7a549f45e9522c4d5466630b092912a7af62afb115858485263fc552d7d87f9ab3f294792a4fa5aab4216d55c99256a860f17,
  0x192713a329fe40a4cf210c9309333a052a0ba95101446c28cc84b7a8c454fd5e92ab15c894a025ca3298c2d421e45e96a3297315464fd0ee9512a5286e4b8ba9,
  0x13f3d629728712a1e44a8f2ad5e962770bd3b89526685ad4bd4fc9df62e49b1eaf92a4b58f29f87d3eea66aaf45f4d55c96a54ab60f0f14a17471499fe0cb0b5,
  0xa998faaab564a484610bb11404caad5e892a7223a3a4947d8288a965aab91123992aad548d57c829946f52b40bb251f5aab91f69f92ab550c1c4a8858ec4f909,
  0x65a50b5066206d9f9bd8f7dc940979f93c5f18cf60df2517df6444935245f8583191ca33a9f42623dd9c5f11a319f62a28284c843e9e5aa6447642d3127efb12,
  0xaca10ad3d696b5a4e42174b92b4875ae373f93bec2da1659d627d96a24c37ccd0918c93a4231a7e1f8498f63bcfc633797c28c9508d5ac6a4abee2a8e9d4b4a9,
  0x2a5191b3fc9b2b56a216c54397a4ba7c8ab1e9495a5089f3e44eaf45e0389497aa2b146497aad859627714b25c87498774ec8713aad076a1152b9858b94a53b5,
  0x3e99c043daa62e4529425caa49f43aee0c5326af331fcee13f55e763baf52e2e4c921c951e5292c47c95a4d8f92f43f335bc2e6beb79413e4529f26f238ec2e9,
  0x4149f9
      ]) (by decide +kernel))
      (br 59
       (chk 9 5 2 2 5 18 (p512 [
  0xc6492106f5cce57a2a4bd9f8c57c827eb95e9f30720f27a787fb24bd46df65ad194cd0f1572f5fe87bed5b178fb10f8ac1cfe5aca2ccc4c57aff4fc7f43cae9b,
  0x2a43a7c4eb245e9ed1a494879febd0ff5ea5264a8c28d7a79236955687f21c7b09d439f221ca340b24995091b043a7d0f6285e9e49556c2c45d927f398fd58be,
  0x6f0fe7fa7d2a2f491254f242d0e2247cc1c2b9fe3fc5c4392213a9f2f6164d4f999c9d4610b4a6c28dc9cff10b4f9173fcc944a8c83a527f8534fa2e873d8891,
  0x6a9ea082a5c63227029faf42eaa4fa3e53f13f51c770b1174fd0b5ea8c6a89d7ca1d8a3245d0d562be4314a9ada05423242eaf4a3569ec27cc91f64e83871488,
  0x9734cc6328d114a5f218ca38b86aab63b9f8bd45ca305b388ba51cc42d9465e9f5720d58bb142d962b9509110b67928c5ca555a53c8b8ec90d6ce70b122468a9,
  0x3e
       ]) (by decide +kernel))
       (br 131
        (chk 9 5 3 3 5 20 (p512 [
  0x26ad5e86aae4ad16a5e96c5f4ac842e4e24c8994a8b93264208999927052c4f61d4892daa67e1f23248495abd1096295a90d6c772f056af4fb8a8c27ccfcfe9b,
  0x8417a6f99e2c1089528288c9491a4a30bd5f217a4eae4ad9093d264147b1fea326297a4e8e89314606ea67b2264ab911a51ab45e9427a8c5408c56abe45a8fb1,
  0x7a98a1021fb39094444a95264c86a61732107a5caf7671d89c2b56b5549e0de1de043d842c5a98c5192817c82f57217d5a4f0b22e4ce2f8ee420799862be47cc,
  0x4972a6f6d517a314d55bdf22f4f94b8b09f2fb1b9ec4a8c55557a7c99c2597c2f8ff172629f26f0b8d5252b93d4ce18aaad4c92a22f91ea5cc86b63b0fb908c9,
  0x5b558a5ac5d2a0c645cf62d9f61ec7f9f97d0221cc916cfb11d52a1169416a63d4c591867879694b56348d0fadad62744ca04649e44c9728906e5ca342d6a627,
  0x7ab985ab52a234378931fd7a9d1f6a30a52e93a274f2519f44e90249daa95105408da5ea25f25f0a5b547362858a74473690b3ec9d13ab510b6a9535ac846a88,
  0x634bae424e429785b42c1aa443ca34975cab44153a2447d2422e73f82a4c975c9151d55a895e9054548aa967dc5c3796b19c634992e19d62315174c5aab93d41,
  0x4c3c84bb557228c791023544ea8a71b7cfc4fc512c82c9845d1f5020dc813a8c618d234e4b7cfc84c5d2209e9ca4631a4c6f1e51a2676f45c98c853a10233bec,
  0x71354f6256137b279093189790e1fdf67b0e2638b8fb0fa529120bd7a7b2967d9f27f9f90521c5b0971d49109fc5c634b994445227112246a24f6bd0b6955c9,
  0xa88cf213e48717aa890e258f93fcfc126bd378fe439f2a32927c8394f4ad2e67e3e4b9438ce3e4fe5b14a2a55a5c9cc224de4a81c6666aa527b24e73
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 20 (p512 [
  0x488da52a31fabda289f2d54298880c9c51a333528a8cc8490ab3314bd721e490a5e58ae462a2a8c972a140838a4c732842058a5c99c5ea5d2a12ac53f97e2efb,
  0xae9f1fe4f1271cc7f15d3ea11f2549261cce25191cb94384d8671cc8e126378863dae41747b5ccfc9f93af52e2debd25e7f9f27327c4329e649fc4f9014653a9,
  0x9f22a2f4de3e4279324fc14b1498a49f24a62a3e636c50dab90f6a12f89b2989307121694dc48a9f33d49936c50ae0769310d0b37ab40e46d5eae48f3f9383f8,
  0x2f92b93c7c880d54a50e237945102934ccce28e922b84d2964a424a59ebe426d2a858ae25457495123fc9d99cd58a3fc8095c24cbd2bc855a42c4098a3c95d42,
  0x5aaaf4a114c408a6670bd204a94984339890af4a9568a0c5572471122fa527c8993c85497a9304f33378c91337c83ca4d335eb141ec9b8aae4ce08926c54928e,
  0x29219cad2373f80c9c0e63dd9c7613a5191
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_11 : ClosedState 218 (0x2001000000008000000000000000000, 0x2000000000000000000000001ffe8aa288000800000000000000000) :=
  (br 143
   (br 79
    (chk 6 4 3 2 6 11 (p512 [
  0xe22e4d7d9faff14af520a8b8415567dbfcee7bb447f87fbed4a3ba8405192a6380a224bce6fb2adfe14c3312f4ee42938e62953349c739abec3fdf7173dda2bd,
  0x22
    ]) (by decide +kernel))
    (br 83
     (chk 8 6 3 3 5 16 (p512 [
  0x1a56bd5012f8ad39ae4295eac924a1ac60c84c97a8f5464c982c9e061827eb45631037aa2264a023d48d274c98297c7a8a55c9cd1610122e56f54a86523562ab,
  0xd590ae4c97a8a9c5419414f54a4414f54ac85171153229c8bf21458deb97da94474f52950527a88844a360a3d4ad29642b96899226ef540494c741ac9e414409,
  0x3ed52631adaa1aaf51f5012c5928d0d508568bd582991722e6425891d24a82ae6224550523a2328b40e2a22e0ab9839924bd6f2b33720ed51363590568867234,
  0x7ebd4839f62e8fb8bae481b248a84aa6df617d3b3ec1ce228ba064460e7dab4d55c92364ac47a9173f5721aaf51eaad649bc8a8fb7e8
     ]) (by decide +kernel))
     (br 139
      (chk 7 5 3 3 4 12 (p512 [
  0x107da2d7a7e9aa55bfe2ab90b92b62a2561e4a32c5f6325035686a9933150c560e495a2a50ff1026a90645a4ab90ab7b9fe50982a3346021727f8ad95c1e2b1d,
  0x41c4557afb324ab09aaf556d113264a843dc8127e5ecc4ff6a8bd9a8ff404fb7e87b9574524335888b1af4a928c95ac46a9633
      ]) (by decide +kernel))
      (br 131
       (chk 9 5 3 2 5 20 (p512 [
  0x3ae4b1054c8f7b22572bd24e9082e54b2b7a9211ccf50ceb98aa543550517a6ac5572a97d825503589524151d405115e8f523b052854ab90d549d2956b264a9b,
  0xd57ba46ad284528ff829ea4fc9597a9fb548ca94deb9998472c4bd3fc81c74184ce4297a46666a0c548882352f4cd19bda83211c62aad1054749d5cbd51620c3,
  0x5425ed57a8bd7fb241fea560952474a55c8a5408c14c8c928c858c2b92a602324b91825c92aa58a88eae562a112356839ab49086a5493f4657ab93782f4c2378,
  0xae44c4d53fd7b01488fb18481305ea3053349d25534a92c47fa4e12c8d1a50b184b12f906b90811845d2f906414d560bd43d96225692a2cfb2f9065355b1552a,
  0x37d80f2311f8de8b399278597d7240c7d8f698a746097aad41a941edaa274d52c46a91a58c9e0a17d27163459f6b18a8bd1f63ecb135642b92a458b45fe0be92,
  0xb1f69f8650b5ea0624a6aaf50356840a8da29124281982f507d56925489827aa64358f6a495240c45af4fb3455a928631628b0416bf8b1bcff45ab62728b2f4a,
  0x597c1b881938d139905454ac8a2b1354befb1622567daf64e8305f5c9a22e4d1588ad6a899af499b543e9826b1aa7bad915172a99a2298b9345f6bd45bfc1ecf,
  0x12b39a2d5b1415e9170b17a2b4672864547395ac5166aab64948b8
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 17 (p512 [
  0xf44d8d7357f9354064e41426e0b2795880a14ad0e71126a82a5e58bfc92a6b271ee76bd035bfd7a990197f8e695826ae4ff5852d4d962494bd24a6b88a95a2f7,
  0xa6d04deab1566a877378fa3542f4ee6f1f6828110a569568b20a26c7d6a9568d5c888a0a519052ba6c1bd3645899c65397e9119295d316bdc644852f56d37054,
  0x72445150adaca0a96c84a90a2d17dac43fd7a6084d4d58ea4ebd25ac99991d4dcd592842a6c7718c245253b9121ad0a6f155359f49193f4864a7f8954945e92b,
  0x2f6d55045dd41ad846afa2f55199b446f3ba0645aae42b9063354a922d41264c9908b98189968a84889194a90a09522a4345828654163a5d51d29488a9290c15,
  0xaa8882df5519a9056a551a49dca88be61cd63bc0c2f67a828b28b5590526251e2a4cd124ef23532225495a8d1a32f1ea2e83099ca4bec7dbd846a52f52f672a5,
  0xa3ed4697a7a4d49dce64e1ac95415fa20a9b81854946458a98132e4c51549df6bd505036a8d120649d331bda29b11549e0a9ca5efb20a7aa0d4a414308de952f,
  0x52952f9aa7b211fa82916565214f55a4e94a955eb44344454f590a2d4a5183ec851126a889538a880937154b53d10141a7a954bce61e4359bd12ad5ebec3460,
  0x9995651b045ed2181952146632a4469924c8fa5352d4de672180ab435a422260a4151d206459ad4a274a54c86b08a4d91252c149bcf44cd3bada02445
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 139
    (chk 8 4 2 2 4 16 (p512 [
  0xfa46a94ad5cc54d114a9a9218a8774de0208a98c545859b9ac8572595a2bd7f8d53fc7fa527eab4d11154056f7f8ff295a24aaf53e1728cb54ad2c5311fd4efb,
  0x2435a62d10d707959091728e94b2b4940beb9b18d695c1e5e09556c24529324e9020f2d155b04fea71aa4842e62a7ccc6c6b7a5e2e41348e2f8ee6a90220f4b0,
  0x93a577fa0c49b1624c4f1fe9783fe2b4b4997e860dea542cd614ab91cd06ad45c1c2f53e1924e8bd3fe2d2f8384ac1c1ce0ec12acb16882fa5f075ccac1ac953,
  0x527542ff4187d59c569724b5e9ee962f42a4952f4a641c54294d641ab6161fed525e4754a50c251122281c94509523fd312a57a3fcb090a5f57d4b15010ab15e,
  0x192204935cbfd0b344212d5494378809d5fe2c51d244bebd13ad11474cd1d7fa5e1aaff3b8a1a3a2a49
    ]) (by decide +kernel))
    (br 83
     (chk 8 4 3 2 5 13 (p512 [
  0x812a5398a8fe565e4b48df7b81a6e5e3456313795ac64da94b11f61eb2b4a91d425a36f0732c52a4c9a32f0957d8b2812124ddea11a52a555a454d558b24ff07,
  0x7d2553ac13586f18d5b13c93becb912681cac49a061e50350c1628eb054a5f0a1b04bf7bb1a2c7d8f53ecb90811f83f60a2e423245f1ea7d9726f19248e12254,
  0xa5012d0afd2342360aa597ae44c99237c042553a5c89583554a64bd5f2c12a4b94d84a8
     ]) (by decide +kernel))
     (br 125
      (chk 9 6 3 3 5 19 (p512 [
  0x14bc485278284e60b2117b11529aa2f48d2a6cbceca1136418d68b8aae5524149d254d1292909274c5218a8ba0eb1556899485a24451596af44a8718ab0562ff,
  0x2a22a84ab47328d1abd1722b632d54a896a84939eaad28c49e328897749d3f90921445199a911404a51a42b94c2b92652a0c3e9dc499cd5abd4f93f08d8aa232,
  0xad2320de6b24d7a047498fab90d69b17249ab48390a943d93268a8516464358fa1f52d3d58256c844b71e4d5274b63242460c153d0a584cb64210a51921569a6,
  0x62a1a5531273f528b94e88120d15115358eead518b92673514656a77154d88d4567a4048396c857a25e9093abd1152ca1cd1a22c843ca43192332f5e92145532,
  0x43789e6ac9c9b43cbcb784c6427ccfec63d716254d52c5367f04698305529351a27704fa98ee5264f194444fd4697cb45c93626ca322c549da629f93f3a93b23,
  0x72785e8c786e662bae4ad37a6c1eab92b642264a12b44e95abd29a6a84a9a3678485e965b0c84d182ae64e20b21464549622bae4494a528b055caf53617cb135,
  0x70318d6a52995a3b92c8aa0a1f543909053d5a2305425f0935cb3e24d15284d11724f2b8bd216498a6b9344df27105296425488d6aa1c0fcae439471ac5e9f25,
  0x2f47
      ]) (by decide +kernel))
      (br 65
       (chk 8 5 2 2 4 16 (p512 [
  0x194728eb7a6d5b41c6b68880cdc6b0d6a1c1d17195ebfc648ee8183489d258aead4d852b4483b25ee40c9da0e359320fb3712b0141c6b68af5fe7f1017fa569f,
  0x45c75197aa033715256c54a84f651c4095d17075c9052b488a5a6a92128e3b370c62b4ea15d36475150c4891744ce428e8b915c7e3bd2d170706341e6e4d8ee8,
  0xad60992f71a25c8194812852635cac56c2cb99391621c2c4a35e9f28195d363444755a484d1829fa24e02b9325ee5f22212b0790a0658852bd4f74044a94a1a2,
  0x21644ae4608a5358f65ca172707d11a069b15a26cd1829aa7e8ad80852b44
       ]) (by decide +kernel))
       (br 77
        (chk 9 5 3 2 5 16 (p512 [
  0xb8f714a6a8ee7b9ac5937a2d5a2943b8d592a829589fc05150de92cac3797a30c852a1d4953d46aaf606ad3f8a928cb108b4f5aab93046084b1fe067ca954307,
  0x5e9fc0c17c6f9f8b14c5159795522b312cf2b06f649722cc852a4dcc92e607251229ba5e7f8979f46f648236aaa4234750d8f71ef2f3fc75258358e68d25e752,
  0xa033f4be4b315c9411fe97a570911a1de3248e831d0912fa032d1331f64264c549693f80a2a25e7bc253395837b54f52870106f99c5642950367b98251cf75ee,
  0x294b7952939eb3f2062fcbc7f9ea0af33474a39eea0a672f0bd8abfd1628e7b8b32b294ff84d0c9792fa2823808a9266a525ebca42bd8a852bde3a2225894a6a,
  0x93b1f4d12ac486820b14be863eaf5a3191355e9a2969091e54134633010fd405a3110ea5288b0d1559ab5b80860a2cd12adeb1d9bbfc4bcff1fe97ccc9bc254a,
  0x214a45274c793ab90d282a557a40c688d19f89e40ca532516470c12e48eaacd63f9ddea2f860c14ad11d415a22e46b45893a351d99af44fd7a64aa43ea12d580,
  0x91722f5254a47f8485c8e70590cac56d274c65f191372226aa8e50d02b930495a86285aa4397c908b9989be7e4fcc1344ff0125e206abbf8ee2b482ac482a957,
  0x13724e9d2224265e425112f8deb
        ]) (by decide +kernel))
        (chk 9 5 2 2 6 19 (p512 [
  0x91ea6a90b40d72689923e51595835ab4b942c7a9f3331033d4adb19628b3467e5f17222c15c4145a12b92a4ad326422b5a2ff14a7a828cfa4ebd4ad609fd4307,
  0x4be570b1dc6b39ab40d5259ac7b848de24b093d4b1689fc228c20ea6f1864254852af4f56885cc84d12c4753d890837330bd5693a549626b45bfd2a1aa52a56b,
  0x232829854a6a9f45c93a26e812765a28660c851912595c9e0a2e5ead12128a8989bc4e8bd858f52e50b4597ec64ac4ac6b929a33f2a72f24a1dc6b37c2e4e059,
  0x9830b0a64e8a18ff424753eaf55a689328b06d81a16c94484f22b3159c85c9c59d43b192593cfc22b318581a934bd2c49d13f2393a2cded165f1dc2f890c1509,
  0xc24dfe3983e8e2ff1ccd61ea5cc6b3d68a818bd2e56f5ed0b978df630d78b08acfc6b5e9a2ff2fa2d5a17a5c8e6ad28c0918493f404997faf55a519ac0fabd5c,
  0x457a12d1d3d44ecfc930be39a572f0bd6a93a6f819ac2457a2b66f3fcee7b1fe193213de9617a2f4d2ff1cc9135aa4978912e64a1263597d2f3e93249c6b54c2,
  0x3ea4e9894e5f0b14a5e8a5c9d8b0dc9e14a651f4d57f84f2f4de0d158bfc299aa6f3b9ed721bc274fe1aa4ecfe4e5f1cc212751aa1a25f48dfe7d1fe26a947fa,
  0xe20ef8b266354589c44f978571f5fe0fa5ed843ea8695cccc5bdccfa562f7639f9437fac48ea0a5897a38a74be0a949bfc6f3ba2c3b9272c43790f339f81b22c,
  0x11d55ae49f17a4593a9b902399090d645c74f71fe40af4be205464dc8127491304ee548
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_12 : ClosedState 218 (0x2001000000000000000000000000000, 0x2000000000000000000000001ffe8aa288008800000000000000000) :=
  (br 67
   (br 79
    (chk 9 6 3 3 5 19 (p512 [
  0x658b371826aa9dee3f45a909628c58d9674c4b1102c546cb7371ec53a62fb8b83da6cfb1a2628ae0f6d13144dc56321b44cc577dc56022845f10c577aad5fe83,
  0xd89d2122731b53b04398611ce16a18f64dad5ea2d45a85b1eda281cf5212c45abd6322a41b4a5858f559d275390b3d9362bad5f64a4d520292982137010b64dc,
  0x34622484137377aa1242e4e53cb4c514e3d4c64da54d57c8298be62a2c9b9f87a85f30a844d9eaa73147f902958a8ff35468c2c7f3dc3c5387f7fc5d6afb0f64,
  0xa4213c7f49cf75593f1ee7b4848954bfe029b12717a168b8a50f55cd3b9aa225289b5ce4ef945d4e2845726a52d43999a29fc9c4454a2bcdc849fca68271d612,
  0x54a935909630f07fcdd3388a72828c5204c14a5a2f78c8f52ac345564ca36c51a2f7928465090cf1d629fa6acdd4304ccde3a8123a8ca2a2b91d11c7d23a7b68,
  0x5cab5ac766e5b493ccc7f1525a8a0a12c12d4ff370a940840aa66ea7878c1242d11a24247e9eb8340e6e7f16a62a6e5714a4565e3f44454b3d689ea14ac12acb,
  0xc88d0e48127af726233f4b8bc26024dc7c93a5591a5aa0611e6e537aa2c3145718a52a627326a9096aab7a8ab18a538bc6c2d4c18e9278a8c1182548ae284d11,
  0x345174090ac148c6aa0b0962c642d51a6a8412063a4887ca431d424b57bc04215421fcf94d58a1452d5abd44e8a52d61e4f4f721288ae71716a50cc15ce1ed18,
  0x8bb145a8
    ]) (by decide +kernel))
    (br 77
     (chk 9 6 3 3 5 20 (p512 [
  0xfaa5162d461274a93141f58246992549625a8c94e8b53250190a9cb909d2058a4c501909312e50154bdd2a4fc5094a5f10a01b0f6088acc57253c9980a9e0707,
  0x4f4984cb14d629501264b132642ff548a725ed5264611825c9ee20ab9588b54cce4305417a8d55c90f53c544948e9ea1fa948d2c54ef91aa1dc5c93a6f7b8b97,
  0x3891d49c354c9278c26f629628107d40582629012d5253150a6d53848d1d27cbc629930f1aa5897321172173053e549485012793f2645cb54def718a5c8ad856,
  0x87f28cff285823fd6a990b593c7f9f8f92e509a7a061fd4eab8090507fc8d6a0fb05314b116a62a2d032067b529fad129e81c0632f70be5196a4044293b0f2c4,
  0xe988fb28cb18cc44818629f4629726d7d8c5574819f52d8cc54909321eb05484b92ad47132d13d9130154bfc4e8955c862a754a4c85f27ea1c8445a9cc50f653,
  0x2ab5325f7211622e58b0ee51e77377ac0d163249acb462a071927e98c6c978c54be6e51c74249566a933210c52e5a2408a4a873f7d8d124e62d0cfb8cc145867,
  0x5abee0a8518a99689054745894b434dc8ca4e2aceaa2817d9c5f299211f49924294942b59bbd6062d4fb0fb4660a8ea949921e84a3221e1d716f5406722949ca,
  0xb92c5f64043589ba94fb2ae4e2729e4dc4ea4d4fb3a024dd279f919474fd58893c151d1823dbd54a14af53f6724f099a6f2718539608e2275627705a9347d234,
  0x325523449ac842592b532ba8cc0c4e9dc64aa66ef5156689724c98a16ad11dc95314a942c947c8a93253242838b24eefb1a27a8812e4e23d4fb42a2c2e4b57a8,
  0xa5889fa3890a58b443b8f98d9728193a0fe326624eb05191a281a16f2
     ]) (by decide +kernel))
     (br 85
      (chk 7 5 2 2 4 12 (p512 [
  0x7a7c04a7955134c91e4ee3049ea1471279162b629b146b68857187c585124cb993a6e6b8187740cb92b64a9a293a8642192772548b182d148424d829bc0e62f5,
  0x858238829479a18a2c52e45c91271928fd515112de4be973718a4758238d3c529fa7cc962ed123a234d51a3092444087cb14b53c9a31d0c53c96b1e64e9ba66f,
  0x14b25f095151110954e5e88ad687cdc52d3c528a25c96a474571fb2f4
      ]) (by decide +kernel))
      (br 81
       (chk 6 5 2 2 3 14 (p512 [
  0xe60e7ba360bb9ab6116574dc5cc5df6a724245d42ff06a8fafb6296218a9d7b9720ad4e7714a7c899378f69d850bec4dc57629078e91a2e4c53eaa5fe46d4e83,
  0x631ec8b11b06497e9e2
       ]) (by decide +kernel))
       (br 63
        (chk 7 5 2 2 4 12 (p512 [
  0xa428ac1d171226498a3153a5d529294548aa32809013de131722e20e53278a58ab0484ad5aa58a2c45827d4c4bd8a5a98c319ac629628b0a51c56b2187a2efb,
  0xf714c45d8a299628398c41d028d8a789df240c81917a7c245ac6e02314a58c681a2e5aa94b16892f40c81840c8337c5c3d1b7a9ac206024ddea4643
        ]) (by decide +kernel))
        (chk 9 7 4 4 5 21 (p512 [
  0x7d6c4b582354c93f4b980a331b21e39a373ba7862c5c81a4f2f2128e92328b0325353a788ed4e5f5b838454a5255099ebe4a922eb948445df245d7283cbdf66f,
  0x84225317aaa4414f59092d267251626493321cfa4f07262489fb1797bec23a623444559f4c557485037a9252a72f2d5a2345730f359030a591a2b171874ce1e9,
  0x589321c4b126416790f562a74912524a8a55a962857c820a62a58b9722c45aa5a8aa546914a38c84b9173174585abd4b9549294ed2710a649aab52c43e4715ac,
  0xd2c87ace8ad6c205ea1834f3d440c1d4b033597c4c4609732127a2726296a6307d3168f9fb3cdc629aaa98be6b12c82ace628a55ad3dea3562f1b162314d518a,
  0x129939a1c3ca18a67c89d2e83e91540e874f14d0a22e90ae56245c909eaa4892b15f37b6ac1d162ae7bc5c7a94f68a2f0f1ee324b1162b914a9d8b883c5cd197,
  0x62c560f430c58394c9f4b02d49f37139ef3b458a9b4493bd483d6cd72f0c67b8530d3094448e973010536887cc04d1a7bdc3d4639d93b45e9e09d5ae6e62bd4d,
  0xf8fd2a4bba9e87b44f50d5278f71f82c93c1a28bb14b96347d5649f8fa195314a2fb9c1c5ddee2ba2e7a8bbc1cf753c58aee631171463222ec518ab91a3050b2,
  0x4a4d52c5f307bd858b449b8294c9138bca6f59da2c3549d5e426f035292ab52a481ae5ea4f5231eb734c58a1825ac0c8d0f53b98299172b168d6c2984fa19ee1,
  0xd1131278b4a9b539bbd47ea2a137a194262c1c2c60e8cb463a22a7eae4c598891324294513245e5329e839adea424989524cdeb4f3452320a7a8b911527b0642,
  0x14a
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 63
    (br 83
     (br 139
      (chk 8 5 3 3 5 17 (p512 [
  0xca427bb04b11f2959428fad54a4253141c315ee9c8f2c12c5231d025a2daa0d7013989527e3622c4593a32a360968b27e3ac55285117cc12c4c9488d5455f67d,
  0x8b2b8c8318cac51aac948880bf51541c4555a7eb24809a2b539c24405424c87c91707495192728c82ad1a613449d264bb2f0f9204be792127cbdc55916569073,
  0x20ec51773dd8b113047d90327c956288b27d831518a22c654ac81838a5b14d11a2ab1
      ]) (by decide +kernel))
      (br 131
       (chk 9 5 2 2 5 13 (p512 [
  0x3254c93282754a46b14d52d4909a21ae06272c122656f51f26885a368a55ac2502174324997ca54f7132304b54acf915b034a8c540a6c629ab47cc54abece66f,
  0x4a6aab42b52a7c9a28e922b12f89b93b5f47c6096256e7c5bd2a3ba3e6892c4258a58890a8e57ceec93152afb3998c52d4f259362b59226c42883368c6f96a90,
  0x315034d8d5154b545bd5023f103a599260ab64e48b7d8d54849ca96688f44ac548f91a4187a6492152daa1ea7cb14b140ddc960d6c928cd534408c9e45502c11,
  0xb044ea9ab51237cb25ea811a22e9aa2547a8612d4857cb54d1182628656890336a754a16b211f6650c53454a64a751a414c526cb1354345825ac245294f35476,
  0x1f6688d13e43d2154a35444a94c92451a9d0b1958b13b8f921eab89a55d4b0914af54a83d4b18fcada27309126d8a5a8a5355010c152b46124b52b4547c8d124,
  0x43c60a54184857a88b184856296af9
       ]) (by decide +kernel))
       (br 125
        (chk 7 4 2 2 5 13 (p512 [
  0xa90860c85357a921989213f5019ba7c979095a8f51e49ea523c85f4dcbc9e89c89f2d7aa2a4f58a2249b5aa548aac5317c81512366ef97aa12b530494c56430f,
  0x55c9d98a5a9932f5042fa3446d4ab1115529622b482a2ac12d52b212529a93
        ]) (by decide +kernel))
        (chk 9 5 3 2 5 17 (p512 [
  0x4a3a88cc488a7a8292a81c7c4ddea0c6a527da2b512f9bb2452a9a8a993212c64a4bc954548e93f031223dc7bc454a1e47ecbd5658b44f52ba2d5ea8ac86330f,
  0x82ad4c94be06264a5194c21564fcf62a791f22851f1f43ece4c23549f42a2a3e47d1369f5a90356a54136a5224abad85d7c8ab8a85f1571560c85ea1ef094148,
  0x52982916885356c81a3640d1bcba6e1375b979ac818774b4d18d89f51d1f5597b458c530468c7d5b9d99323655d24306831f4dc1448df25a99251c6f1568fc14,
  0xe8ba7a4a25e20541abbd5015a9630315a4e8e62b3054049996a721513d65b054454a465112c662d18ec7c8aa0a23b3d818c52d50505f8e9fa44941474b198a6c,
  0xa3dcaed64512c662d10d15290134468a03396096264c8676174f524648c047ba5a20a96b04aea958a58896c15115a8f54062b2b1567b85f4d98b4587b8be9b0b,
  0xac6aa229f4dc047e89b88852c458258b46623d4f726245a2a8db14b50fd7a96228afd3dd4a1faf53dca6a627a9cc7ea753f2b24a2a71b5160a9c860a725ac6de,
  0xfac1908a0cbc97a7aa0d1c9e8c12d52a5353f2b283218a92f26ac14848d8ae8c62ea6f2f12f28b4f4954afd81864a8e9ac0e2a88b14354c960956628369bcd52,
  0x8d25292ad67a05a9ce0ac124a40d2982a9460a027ea65a22027e8a568916c140c40ad52a1168d8474f10361c9e3c92a5aa6c26d87828c14a9cd3e20a33a949c8,
  0x3050190a22d10c614f5154a82b14e6808a54050231480d3d2f55826e56295119a92380a7e3a27a40d927ea3a88b16631927294a4a4a46296aa516a898295348c,
  0xd512b4f99227d2a731564d5212b4b54f909a191d1564096a9f95931265232d6069b2062f8953e48560a4439909
        ]) (by decide +kernel))
       )
      )
     )
     (br 79
      (chk 9 7 4 4 5 17 (p512 [
  0x8901344913fd7a732d85ec8c3160268d3c629a31f1f63052a818f3371ea304c59b82b4fb42a2ac1314670f1823046d13250902412558a212bd688d17cbdd3677,
  0x8258a6dee0c15a95c52bfcc57aa0c959622444091b7f98539454d23fc85a56bd2c4fa34495a027dc24f50b17dbfce63fc8b9ea7f9cd562c434582959424455a5,
  0xbd3144d95dfe35434962368f2a508c458528b6b57d92d8fbfc589fe23685ac46e738b8315a2a514a62bfcbe909045528ae5b42d5a589cc3546d2956a29529355,
  0x2db16b19162443994ab5298b515cc51eb3f4d8571aa7aa6cc50b590a6a589aa1758a477f8d514a3e98a68873354c529bfe2efb18a315aa13c7d1ccc52b86d202,
  0xd8e9353e66301928a52baa497a81b14278aead22280a5a295412d58b3728a4d54d184a6a8240cf66f090f6608511ec92a958b1d04254a8ed6c9562cc632f715a,
  0x51358fb443486297b5d214d5368398c31f05cf6ad80937205292c22963e408b4a8b018eb141cd1f809a23454aad95911414d50f95e96294b445e9aa5a97d3e4a,
  0x1503338b12b8a52d58a5dcfd2231f14b2506715cb63abd4426328fb161f3730281935889fa204608f6c090a9e8c515e22ff22331688ff26f091328faaca11feb,
  0x50d2f0c59e8e28083aa54412c47e98b834063eff27a429874eda212ab57a87e9ea612
      ]) (by decide +kernel))
      (chk 8 4 2 2 5 17 (p512 [
  0x18c8c11830913aa34c4b51aa4c9623b81ea5ad55e8bd17a4c9625ac0d16494d54c52aad8382958a5a90958b451f11608181aacb5629830107b22d5a60c1d429b,
  0x3a58cc65621292b143455a6291215a731ff0318a316ba81a16120ad2ac7b91b163abd1165e9023052a2067b28a9bc2460cc5a2a50ff1fea54c5a255a4c7f97ab,
  0x22d8a60c749ca06275391cc3da7a88a6eff68a963e1fa84b450135440e02ab0a568b04b1988bd48501123304a2ab51f80c7425f092c4f968a3aa51a22031f62a,
  0x889374a61227f372d481c2455bfc7fb448e91d60a0614332a5abd255039193b1ff433dab60218a918d1428ef7b1a28b16255c0c4b57a398bd20413c9d28d7a7b,
  0x88b146284aa6e40c1d4a1fe32b15072121fb44fa1aac59c9844195a7f98a354a53fcfa8516b808c51cc6b244a58faac
      ]) (by decide +kernel))
     )
    )
    (br 83
     (br 142
      (br 143
       (chk 9 6 3 3 6 17 (p512 [
  0x35a30580a7c81a5628e228a9237a89909983a2b2b219153d56a5557258aa418281285564556227b152c51a40c51c04a10c73141d2222d0312b2adeefd3454b17,
  0x7b8b2f29b56c8b24e9693d4a6068a9fb2b25e8c98b357a85aab216b45919533d52952c144cd2782cf511222b168898a47371ab2b40c60a069122a40a46304912,
  0x1eabcaad2b979ef3152915414c12d5621023baac631f4911ea6894a9b20a8093d87942c12c533031fa5352b8288320682a2c7ba0a4bd3b2b528fd13b95c15222,
  0x8c12e6468aa6c2fa850248d350be56bd51612468a7a829ee9b15791bd51a4c47aa0a42b05223d497a0a7bd454945454e0a7a8f59c905949842760a415167abf4,
  0x11616a8b0c28d91923054c439cf49ec9c24e8d5cac48ca9243d0721f314a5ea2c622a509152a4e839054ed0f21e9160962990a588a5e7e92f9aa93390d21ea9a,
  0xc5
       ]) (by decide +kernel))
       (br 139
        (chk 7 4 3 2 3 11 (p512 [
  0x2c260e27c629e6627ca441ad2b137bbb163217262a7a8b252464c597decbb8df2b839370814ae5e58b45f212c9f0a15c8c2817e897a2c90a7aa4d2c58cb62aa5,
  0x141284809a24f90150ad44c93e46cd56285ac1cfd3055a7d2028390750946116c5344a1207310df1555817d170758ae41432b688c5156f728e020be6a8de6
        ]) (by decide +kernel))
        (chk 9 6 3 3 5 17 (p512 [
  0x450240d5b26d2b3785e56cad9bc40a6c27cad8258a660e0c249662f90c640a64d520a52cb181952b916a62ab5ee295311170741456d0f84cd49baa654cae332f,
  0x8b304b5152d502e4e69bc84d1459031219bc2515509f2a5bbcac81a1e3160a2b64248503958c51b6b6116ad3e5052d5625edaa484b154a6c68a065de564d8713,
  0x56ac4d506d6885a92d4990915304b5589313d5aa06ba8904a4a4309414a9a8b151a25aa0a5495f90ac412c9e8ab56968b0f981b1e8a9052d569454be12346ad2,
  0x13b2b43c9b2b63d53695b04a7903a5848e06c12066d4d89d2e656a50b990b560e6f262ad89b4ecb1a775754ca9a7a5c93b56d3d2093154a4b377a84ec0ca9d6c,
  0xf6f09960899245f254d3e025c92313646d412e5254c458da292cf646a993d99bd5192629ea333b09927cab157032e4d17a84c556aba768dbd5199e9ef4f87927,
  0xc4f948cde02156c51a21833b459574f0c1adc8498a4e9b9429092149d37344a15a92762cf47b963191ea314d12c54a98c961e9f14a2ac48e4b2b4f952314138b,
  0x914cb446a962a9928a514b1105695da2a4ac4a93de330f052a1248da65614b374466a30460a44b518a5a9569b0fa5a8559fac52d43eb55312053625645b14ab4,
  0x3d5669e316b1e3c82922263434dd4a2e4f56a98b02f95d6252d0ef68b1597c9624c9262b440d8a9924cae9b839431ea573145285a95a8b2856215d5f49d379e8,
  0x1012f658858a2da248c5ce3e07072acc38999dc98e1ebeab95b15b68a833d9b91b2a49324f
        ]) (by decide +kernel))
       )
      )
      (br 157
       (chk 9 10 6 6 5 18 (p512 [
  0xcac5a2454b94c482a2a415354f8ad2c52aa509ea7d825c90543c4e8ca8da52b520ab952bd45a84f9024c9e5365cc04529012bb056095a2248d5c90558b46431f,
  0xa7e93787bd41760a889132704467a4ea7c7a9fa26e0a6f6095a9915d234a4d360a116c5416225699349d118ca942360a97ae42ea4e41457dee87c8c495fb315,
  0x2d5ea7b90528b153dd4a950b98aa027aaa444880e4c5f202910f2f54a83d44d2b68a6a9013d53ac122a7ab153e4650520aa99ea6aa551152c9e56234468c148e,
  0x1aa7a9b915414f56296a1825a8c194c151113d62c564e3548b159415367ab14b58089b06d98a4e8ab14b5549724bd052c43154a7a8f5a9c5480bdc8a919454c9,
  0xd1f33d4c52b35067625f23d5159e8f5a495a27d39455294b58254d922c573217d8fd40c46d3e29498ac5a27dcf47ecbc98ab614a4fd4c9d7d99268c86330f20a,
  0x8c842d52aa99b86f27d53173152f298c86b64a5150f52253ea98e66496a4a4f32f16ab109ecb4b1979153d4f28b27a4f539554b52c65a98a2a28f3d45652950a,
  0xd5310938e735485aa40c249889b27582914f8d5a7973011263256a5682591696b14819f60a54c8293e49aae8b46e7a2ba98a5426aa1b798b1b13f271824bd429,
  0x12129293a4294c254f4bc5c8b52e497ac42166e38a7e122e5059084ea7e23250c52
       ]) (by decide +kernel))
       (br 143
        (br 147
         (chk 9 4 2 2 5 16 (p512 [
  0x6c839abd46aa45114488098ac9cac62a0290cd4a0bd62a10539b14f50689cc9d82c6c828814a4d52b5ea589052558a9b23282882b166a20a94b053590bed4a9f,
  0xd92a1a27a9567d89d95a4305095368fb48a035925a5686a8de911cc4ce0a8097d56404404ab20c9bb3c16562f24e9eb058dcd426d8a68c45823548283c97c96a,
  0x83912992ac4c9562064279282a6bd62a952729aa52255033567a355293ed2b2d64217c8d2c41e59260a544a52146962d1828c528b05888c948458b062aa51014,
  0x2c5f72126a2adee489aa324d52c468c1d4d1f60a4c4ad41ca9045326826ab04818c655ad5ea182d120e60c045abd64230521256908c141d02c9262ab20eb18c8,
  0x22a5650595bec26c1bd6a892460a989622574105bd0a4ebd4c5609730524b0181a2aab1a25c8c92664a8a9ea6a93140441512d15583458283c1482b551595899,
  0x894547aa0a41cf7414b9aacac609ee26c60bd51b27b054cc0c4b496c6c9d08a4ecad8256b442228acae0eb1
         ]) (by decide +kernel))
         (br 138
          (chk 7 5 2 2 3 12 (p512 [
  0x12a4f55ca3420f2f609565898a41c2e672f551464a0e7aa8e9acc6064acc53ec324ce2ad2a81cc62e45cfb1726a9357dcc4aea72f5908c515940e3690bd53ea5,
  0x7c9b4a8318f2952a656f515a7d952628951b4a937a1e192c12b4c52a5ea992028898a7a9625aa7c3258a6a9622a49925e4c8aba0c0d217a90520b01354569f6b,
  0xab56a5ac9444d520a41602444fb3f5623edaa54ae4bfaa61
          ]) (by decide +kernel))
          (br 79
           (chk 8 5 3 3 5 14 (p512 [
  0xa50535405390ee529f69cc653360c846891943d2111b464fb398d24ea9487942997a87ab5602296222652b2acd50d57ea6a8ca541d9367ba22a520646bd58b31,
  0x6f5316a8d81cbc2e9059180a52ed65a30514f82cd440d3582d05396084b6b252a5291c1494a4b0320b2b5acf44d8da4b47eb541f71bb38fb50a067360a5494a0,
  0x26a14c51566a9335069a6d0be7da752d09d9aa8a94c8c6a93a96a243066a4d63294a945052982862a5a9b3f66a7d84d53960c6cb59589b22d7f2
           ]) (by decide +kernel))
           (chk 9 6 3 3 6 19 (p512 [
  0x61064eb162e345031725a92b4c53d23461368b513a56ae48d458732248d6890f172614c67254d3d1ab394abd6422acd14153524b211168bac44e58a7ecc622a5,
  0x37974851acb94692f4abd519515a248c94c14aecf49792f2ac6f4d91a20a4d8fc6fa7b1494c1c4c507415ea8cb444651b62840e373126a82c6427a06c97aa565,
  0x7b46e5e82929272949251568dcc529368c645cbc48c139366d18c8b97cf4978d256a545aa35ea2049556c8b838414aea666d2fe9d29e83cb65e12982cbd0f9e8,
  0x68d9be06124732843ec9b43c666f4ab04102671bc912070f285826492aab1364a98aad7aa647e8415fa928fda797c2b5fa46cc44da0a6ac1c7ebed72b1098a9f,
  0x5ea05f2449b81bd480881bd5292e58a8d18a7ab54629ef1198aac3058a6a89b9aa37b05fa8789aa56c53262226ca90a1959f70725e2160a1cd2d2768243c4da5,
  0x2464a33054497946497a7b2318ba7881398854da268248d1b0325250529828a0a9a812367a4a426d6b051129ca35a21e529246b52852b2b2722bb054e4d560c8,
  0x829091af54a81434d1c656fd8bb542b5a2314d58b88d10268c05124bcf74164617e0605d6891b0545e9e3f50124654ce7054a44aa344660a2067a4be460be4db,
  0xc54449192909e1fcbe069a90318c4b4d52a28b032a42d4ad819531b206316632937856a542d54f819fb2f4f51af524241ca3415217a8c91
           ]) (by decide +kernel))
          )
         )
        )
        (br 79
         (chk 8 5 2 2 5 14 (p512 [
  0x349c819a256cfb60a4e79978969f260c6c46aac969a2459574f8291b25a9b12d8d93668a06b52ad2a26ef950455c552326e49c9b9ca0649d398c8818ab0642f5,
  0x571709b245570f8c929404c51825a92b15a4ab04c58aa32a5052a54b51e4b17ca428c8d58a9150d58aa94910f258a4309c9c3df72714a2956a46d532d5032b76,
  0x4213a48b162e14b0944452c144d88552ad64a3147d1099ba561b4b2316622d4fa9b20a4dd2b62a445a9aa628c548c5e024043160a80cac9d12b4d922ab222245,
  0xa9a918bc046296a0a55acde6a2d642fb1118b911355178092b6891713a425112761e8bc942ce9babf2384a2f0122e4d47ec3d1545d4a1569b88c658b310c59ba,
  0x237370618bb550518a3168a94a422d4c58b8629028da94b12a7058c8b5295212244894a45bde4ad124248448937355373591a82a68812648aa82a69f438
         ]) (by decide +kernel))
         (br 55
          (chk 9 6 3 3 5 18 (p512 [
  0x5d92ad18a90aa4b9878525f254d9c315831741c274a9b38c52429598a56a54a9a56a983a6c306428b98a3150f45d277c92743d172e502192ad314f9549ce5efb,
  0xf2a26aa624e8be22ad55ed312753624ac5514a293a90a5456aa64e5c8c13e4b91823e64e5ca962e21214b274267af90797c909252a4c9c52c5d2a3d51b90b044,
  0x54c9968bdeb61a3271ea84c0ca7c5ca7d6c92909908c5182246f962cc6f69b2e60e2a51720a499564c90526536d13d43d5f254921456065c8c52e4ce7bc1e572,
  0x15396a634f1725a8f54c54a4c9253d53127a4ea948d2669ed18dc3c3f62e1a2ab26d1b8c9ea136558c59888dd9e923e4a92e642f502958f23499b393d36d109b,
  0xf4da424f18a5c8be774944c4989a5a34727a98a5b33192628c59a2f5829ee18af54c5191eb15229aa214934544e90a489ac9ea5b317cd3d564b5313025497321,
  0x4573173d55608d7eb54991fac916a7eb46374f2063d5092d4b92f82fa2af59981f5ea1e54a64b047114a41490ab60e505278cca46286893d4a3891a9d2e53615,
  0x391893d4e67070a51ab01496462e62a3560f17359253446284093ac52e44552c648483c903092e60268884b454b173d6561e45055395c64849a25a919629013,
  0x721e49520e5c9a2988912e45ab44a39397c32491809a222a21c9d313c9ce2f2b1014ce1224ec548d091279e9ee8ac0e0e424a93e5030b5425034d95b08d2d53b,
  0x2048d7cc9f16484b52a6a69b1375b35c1cab46d671ea628c5a8884a42f91277cb14ad18aa9152b56a899314628fa3c9224c899485ab271aa4ccc468a953a295,
  0x9b0a94c4b58c131531a9be7163e4a90d52344b68df25c9de462632145c5f
          ]) (by decide +kernel))
          (br 151
           (chk 9 11 6 6 6 20 (p512 [
  0xa9fb256897724a24ac59e92244c9d194c5f631429a64ddd4f278c53465a1636296aa52c6f614ad552c7395c260e4f4c51aab908bbd961116b9a58c596a962b17,
  0xe44c9925caa440e0eada6b0f8acc499a0e0b52a4d1a5a866b26ea60629833d525f254becd1b3a068dc9c9b8a52ac528da4292c6aa5612314fd1355c8a562cac5,
  0x76484cb444ad471aa56c85ea9ea330710355ab629535325093f5370f60883982ad3f4d15894d4d4fb354c515a46a06fd2a5724ac5765729484d50ac9632145a,
  0x903103595174331490aa5727ac560f450959094c8d127a849eb2b52c1c83c3e46424f7132a5c1e4a0ed9f8d92b3463211badbd44dbecf713695903206f54655b,
  0x98a212b9928d5314689ea3552d628f93468709139829eab90d57a8a5354f55a8b516d50d170526cfb3d573210fb316127a9320c54592a68c254b251416298240,
  0x154a25681c8d1562a3425a848e6a7c8d152121f4891447990a1ea7a2ac127a648a8c19086154c998193aad7a92511558c0c90894c0d4af52974f345730727a7e,
  0x90be495256c540b546a93a649a242482a753791a524a49d9284aa53538a89b8956a9f23eca136d747dcb45e46b3ecfa9d163a9a0a94ad642a507d3ed021ac9d2,
  0x649cc7c96a90b564a4b4d52b5033469a0c5aecb42d54a4c96264c96521634a64af92b4b526f039e8ad18b038a836cac8aa4694a0422d2b7c92a4ad8a6483ea1e,
  0x3709bcb53dad896a529b7d83ebd47ad76425ec6b14a7c8ae469622e4a5ae90a9b68c2452952092a46b9306865098a204b928562d184bdc6a9f2688c907ca958a,
  0x4cd412b34904f55b448ca829c98260693210b57c8458bef953536fb2b68d8aec84d12b75340c4caa53618ec7
           ]) (by decide +kernel))
           (br 135
            (chk 9 5 2 2 6 21 (p512 [
  0x2a0e14a49c1cfb2ad1654ae64a1167dd8d270c14d527a38d5a0bd493a8e7ac545c8a57a9f69b8c82b6b584c944d6a6f512daec14828b97aa34b1a4e82a65a321,
  0x5b25542ab7a88aae49518224ebe4dd1b4c9525c93755bd5365745c9566ac9ca0a6a4d5825abd55a182d53ec529396abd66214b272b4f52ac9891b445157db245,
  0x7c852a2ac52d66a957d82673db3bd54740d1722f1913d34633431633755c9c173157d92711a9eae4a38fb46cba17d27609723051b2e526a524e9912a15e6e5c9,
  0xac451e0e68cf47db54a95ccc47aabe41cf5a9882a869ba656710383ac4ae41c7cac483d7d47b58b915f294796091558b0e34be535117564b52c427a8e6322e93,
  0x5593e4c11f660ac42a64a8ad7c5695d3620625aaca9304d17a88abec4d9f6f912983c0c15d47918ab81bd4528b0aad1b7a962d19e91708b40e2224ad17e9178a,
  0xa68a2e2acb2982d122507849357ac6411599bd4c925a5a88dbd49eb14c92d612952c5f28bbec55a0e7d8b168835632c52b4c114f45956f71153e5f668ac54a34,
  0x8853e7b054d60648cb51a32d2e53516a95548afd6cb914f55ccd2d15681a562af50fd6896326b5f15c81de45c96aa11f5ea2acb52b45727a22d72b184a2f2526,
  0x2357caba785ac6c2baae921826b14f26e0a9ac8e7a48c91a5b5f13948c856096aa112d609f52a08d62cb54123628246c8d1b5596715747a7a6f3d0815296a956,
  0x16ad126cb940c1f65a18a96c6d
            ]) (by decide +kernel))
            (chk 7 4 2 2 4 12 (p512 [
  0xd4b81a95162b282c8d2524c92c0491aee64c0d370705687f155c8d67c8238d68b86b93a949b1177ea0a83ae5a2b124a3543cae46aa46024f4649ab012c632ab,
  0x3e4949937714a354938487b94662982fd0f239b2602494c51cda31722a5671e1ce2e6a92545c9ea9652e2a235a22d4c17c9235
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 59
      (chk 9 4 3 2 5 19 (p512 [
  0xab0108584b457a58c949ba8a6a97f091289831d4144ce3a534fd98c7d8b2b15a1041d49168882ff2ac955e823eff49da2bd2058253440b04bd3da6258c65ee9b,
  0x310aad244a916354923053f44e4ad99a8254c458a58842922d1314a91bc4171680c9c2a47b62c757b1f0f9354ab5491f4240e4a273429115150f3f425ac59b9,
  0x570c1315f67a8f23146098afbcfa4e1e49d2d3547f9aaad2a44852d84891304a918a60a12ad8e8c534622304628ad34c742358a3e8c57ca6b11b5cdc4755a1bd,
  0xa1419d7a58a4d2a214ad2544a984932c4f23ec8ca867dd9c31515558792c6627d8957a8ab4c4b11835712a58a6337111559632719c7c5e9273d60a2c4ad3d666,
  0x782b1552214d5254c10c11ce2a6a8fa68bfca124562fb06124d82288a917cab3058a18430a4f233143690aab17aa9198bd345621051bcc2bd2c42c63e9115a5e,
  0x3d090f298982ff48860bfd170ff4aa0a7ca44e6424ff414fad15e9421ccbaa66304891b43c9f4850f24a9cd7a68bfcf50bd1f5fec55689328c4cc3ec55fe46d2,
  0x568bb048d8ff42d1d1ed7a22552d12852246d631f0c58d8a9305ea3dc314b16088cc3d7b373d48dbfce683096a2aff3462e10aff212225fe9523e93c14608f94,
  0x829424d5031cdee1214690aab46c955682258a6951b04689125692a5184aa4ed139839957274e455d3d338daf5fe4ad0b2172746cff1fe3de5628e163fe36a92,
  0x2847d1aa232a34882da44c58a948909c79cdeec53d46895a629521f4ab1cc5b2061f5152048954c1434a541123b08d1b254d23ea8c1cc891d4345299aa06c5
      ]) (by decide +kernel))
      (br 65
       (chk 9 5 2 2 4 17 (p512 [
  0x152868a2c0ad34a2e819ed8b1f2c5fe355113f490a52d11827f9aa286ff5a91f4dcb554c047c94a2a5aa4a96a949632515a06d62a9582588a55a90594c6536f7,
  0x7d80cde1222c448be0dc4f2c4a1344c549bed1f7fc5c4ad19609621f2b53e8c122ca915305084944a1399024ae4f1918a305024e8750c1444f9629cc62a066ed,
  0x465a97a266bba22a3485a2274d53eca7c7d8a444fb23e7db548e9f662a048e2962b8e71b297290715a9fa8112a51c044d5028098b190371cc5714b194c5a2344,
  0x637998448bebd2d4aefb0ae2b43ee7e8191d3315d6a0d14fc5f7da02575ed0c2a5464aa064147dc54a522a7da032140d6a588fb46c4ddf699b157b1f93bfc939,
  0x462a953b270d13d54a14a6aa4d1f5e8b562868a242fb14b52b97310a998b12ba6d4b16a548f25e89e202b52c492408ad15abd3146e04fa5adeb52c42f5372c69,
  0x1409aac12f45a94ac51f260860ad45e982fb34642344b516af53c98a571f662a0a3e4b53d4c52948fa1252ca4e61e43d92a62ad462aa4b11f65894ad1408c131,
  0x950da52a04d50d
       ]) (by decide +kernel))
       (br 77
        (br 143
         (chk 9 5 2 2 5 17 (p512 [
  0xa97ac54edee182811ea68a7f1d0b188cc44284a99ce631636a59b86296af509f317d83db049aafaa9931c58f51bc9e2c5772baac5a98231623370c182ca64f0f,
  0x1493c94fd4c4ad854aad379f87f8a9d7a33334dd419a8475319aaae4ac50aed15271376893292cd4e69483dcd48d55ab42f66a38a6e92c8622f712a2f4c59889,
  0x8d8082c5a28e94a42c144fd372b63a4c51b017e8fd4d53d14b274c4809fa26e614f63a4064e3f54a98b14689278096aad8c8ff49c4ed3d49cadaf7337f90294c,
  0x524bd2a454b5440982ab628ab4dc9ad54374fc810797f8dead3445a97a9a8bd2aca11b4ad608c598c9c2d4ab918da9889a912ff205a20a17f97c98983231bd5a,
  0x5314894c468e0e02674ac9c81a7a3f5623d4d54b4609e4b1446424cd1940d571ea5a9f66887ac8602674acdc48490a823e8c35b07d90a55497f902306522d503,
  0x39aa3a62c042baa6b04a514d629a33518b031358094a62af60a454a511a56b0456af642454d1525622148a982792062f9b45b1ea90a065e852b44f545722a491,
  0x133524c511b5aa9279133309127e8b57a8ea0e70540d8a9516ab113
         ]) (by decide +kernel))
         (chk 9 6 3 3 5 16 (p512 [
  0x5a266715ac85f7271aa2a65a484d13f563370bd316922f8bd315119bbdc93a66314be17ac516a4c8fa50ab66e1a29fad4a926a9fbee0a1a24b49f3790c05fe57,
  0xf9109429aa6d0e6c19b8b52f8a9205a22f4d5535310be1f4a19bc7455c455b010d2314c29e92905b374ae4e15b2b2d4c18e8c598c65ee2c49d9622f468ac5351,
  0x61337112ab41656c509aa0b237f8ab9593d49d1115b1d224c19bc0414ac12158a818cbdc9285aa4b377d8ab828a13d6424143168b2530492ca4811824584fe3a,
  0xc429173708e221aa5a9b47b3eab6023057502f7f17b370f65290529582589cc939234bd491125296a957f8b505c448fa6713542a6252952609cc39aae6e0a530,
  0xd91a62214c13fc469163a8c195cd4818e85aa4af940c278d33588cdc82a7a26b3793a421f260cdd052a4e640b44609378e8f63050948d424748eb14d59889abf,
  0xd9354851994c9c60847568ad2d5ea304b562cdd270f0922928da28c593a422f60a0c54450f9baf4a92c64a94909409fe4fca6cd491b54815142ad4517cac494f,
  0x7c819a3430792556a5497a62963371221589562d5c485a2485151a3235a94254c05266716a58ada53e4a3d47b3ed4f038ab2d47d8ceb122e6e0a52f49aa42477,
  0x1014ec5e89562b16fb2dea1ccc10a3a8fd3c96cad498a662d17371ea7db5ea78fb314f59b8c1d3cf5287270387101b279
         ]) (by decide +kernel))
        )
        (chk 9 7 4 4 6 14 (p512 [
  0xb1ccd13151725a18a2fa4d3393896af64309049cb55a62c44608fa4492a62bd5fe15d174bc60a2e952c4908274a8f23d509254849eaff45d6a22ef95897d4337,
  0x2a7ec7d4a12ac53e5190c193a22ff4c47e98aa148c5c25e90a7f2d5a91b4498215c4f14a94a36475689d97d8a2245ab446094c7a87d3d5268591d2a2b62e2248,
  0x151f7065ec9cd8c374b41b98a68d4e3e12ac50faa122a62915314fa47498b118a7d22408d2a4499c445fe47252a28c52b62a456628c9fb0b1354e5532b45ecc6,
  0xc8452cd4bea108e94a3e274fa274c14483ecf4398b62d4a614a9323a558a354466526aad4b10ae4a95253508f53446aa555a3d49d92c3c2862a524f28094618b,
  0x935e8959a91c53292988c12944cd7a5a99d2a17a9538815d2631862a0b0947cbebd2a512d10c52c4f62b8c6404fa528f534501254a6ad2025892a3d44f56a7a,
  0x14aa6a7ebd
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_0 : ClosedState 218 (0x8800000006001002000000000000000000000000, 0x2000000000000010400000001ffe000280000000000000000000000) :=
  (br 142
   (chk 9 4 3 2 5 15 (p512 [
  0x669b4ac7aff47cada17170872c6e30f32d2e4848fa1692a5ca1bfd1710ec53f86b25ca30de87a665c9a28321f13142689dc7f638bea921fc97afa86ff46daea9,
  0x168d216d34b88bbe460c2cad9af6d99933256d145cb587fa6cd399a2f6d52e4234d0b45cd78da8c41482a2d1b34c83a3ea32421194669a1d3e1469f13e98c842,
  0xe456d2eae9961e8b51828b1375b16ab2d2c22d6acba18cf12f1731e1631c26d0b4bccc4bcb51bafac442d4957c609f294dbc85d2cc220e50b4483a26c79c89b2,
  0xa5e2e25c7cccd1b95845a267ca6cb6aae99d0cb5a96d390ad4688c14f6928f88743c94ab74318e68d7c9ca9695a1ed328717909051ff215766634d0b2729f8da,
  0x19699cf44ad8e8b9af1b2366593346c8292eb2db53645d0fa19074e54b69c846593947e5a57d439088fcb50f4ba37130a16788dc153e26d2e252a130460d2489,
  0x314d7252bfa9629a6125da24e58305
   ]) (by decide +kernel))
   (br 148
    (chk 8 3 2 2 5 16 (p512 [
  0xf9465b52f6f2174b1a241d428fce54a194ff0fecb53d621f70b2425196d8ba7c42d1750b1c7cb5c99a86ff548668a554a2c68942a3628142a5ce54a5ac2da72d,
  0xb7d8499b2967a4a728db687f94a8d665052dab0dbc2d5658baa4b2d2ea2284b6aa2a909bb6aa2b566a7a4e4a94f5a7212e225ccd50e428b885a0a4fdb465a163,
  0xd383864aa62f2520640d4b629a73d16a1bcb133cb599a062a462942b53262e2db0745c7f50e4acd0509ae9fadc7c3264a85ce4c68cf21539142a928654ade152,
  0x8b28cc716a658c9a551e20b872553e6059367961604a927d8f3340c81b1a1feb121ca30ff58a128db68fb32cb152e9b171435b57d4e96d534
    ]) (by decide +kernel))
    (chk 9 4 2 2 6 21 (p512 [
  0x2d1743a99073ec28eda5b581ad8a950ed68dc146a962584d540992a8a8717af95d594c995921698c95acd11a699d84529523ed4b6990395d44a19a2a8c269b25,
  0x92a36088399e33e9e65d6456eca65a4296d0ca1a3e1967dc5eca1f71747ea7512ca3ee2e85a5a65a375f58cc443d435b5523e490ad2a911f3ee0b5116282a723,
  0x326b30b8fce48f88da970f28c67c7e167f84bc855d0ca7fa8e2e10e90cb55309f85c7c63c6c41d2e3fe4243865324ff518c966c5d5245c9d242a5cb48589b6a9,
  0x9fe6a8f941449294d5b28b6c5d2b3fd53a5d455210fa9aa54b69c8418e959a260d553261f0b54d5f9695f50cb2b34afcf56d90977a68af9728593e6bc16360cf,
  0x12948d8bdb5572da5459aabd4e864149d0f92c5f63ee3e50c5c214994f9f27f92d6bd4c224b5378fe3eca51fe2e27ea67f9af5f16d8baae8290552d1752d0cb6,
  0xee2e8daf88d1591f60a8b91a3eccb4be6489959b6a576f1f2b09aacd07f584ff8bd2ea257d6d1aa8d146879fcb6e044d91a57d5158b354ba995f45c7da965c8b,
  0xf54d64629177cd4eda54e8623c549a2971f22daa131616a499717af85659e19b594fc2ca6d0c879aea98fcb43360a4cc3e9654b99b0546c4a949b596d52a5a3,
  0xf4688a163a0e32ca52d4b498e4faa469d361e0c15098b595a431c5aa3c7f43eb2655362e56d615253d2165a8c196a83c2cc5899fe18aa53e62e16a65c2d62525,
  0xc90c16b98f1b44ca8cac81959a48d13e58a1ae4fa9681c6ea2af88d18a536a263b2f1b44c62abf2b84c
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_1 : ClosedState 218 (0x800200006001002000000000000000000000000, 0x2000000000000008000080001ffe000280000000000000000000000) :=
  (br 154
   (chk 8 5 3 3 5 17 (p512 [
  0xf43c7327c2ea1e5154b46b4c97aae54b02a5aa2a7a6854a94a2dc4f91f34b21ea5a6442a0643cce28eb2a5e353a10e51c2cf956e3b310724c54d3449f6391ecd,
  0x4a33ed0514e85946f91aea5548c12845d3145397349484f912a7d883529cc6388d26c83538fb2ad2a851f282a42a987a7c4bd67338a121ca352daa225525451,
  0x8f6b9cca897f21eafb1df231cd740d824beb765182c39593f85364b834be067d87f2ac8491f398fe51b044793aa54b5ae2acd723c2a37f2564ab59f68563885a,
  0xa176f31eb64246781b5c4394647482d6d6923447e074d5387f4bcfb6baa41bc7610a4e92a54d9c0ecd3929570329a52c3d198fa5647d2f23e97a574d23e97b04,
  0x16f34c7f14d66e4b031f268c3d4b03d87a5a3fa5e2ac4ee1e8ca9c7f56d0b4292f16353a3e06c729a6096920ac12550a3ed093084a
   ]) (by decide +kernel))
   (br 79
    (chk 8 3 2 2 5 13 (p512 [
  0xb9cc7c887819fe3ea723aa49f22948fe0d1e7d8c54bc4856a54a0c529568f69898c84f9ab8a50df5734c52a9a7ca0536414f94bcc1d3468a431f2927cced4f0f,
  0x56698bd06535f630485254a915654b44fec70fe4ed2f4154a4c92b4863a202a55ac55c0c46a0669a14bea07192073b2a58e534d52b257e0a97a0620cd340cfb1,
  0x13a4cd1e2069a82a94991a690ada85c744149d3ed2f529328ecac85a024cd0ba690b8ea0a4ce5603b85a7681a951e2
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 18 (p512 [
  0x2cd7529f32b042d354a7c95703538a31fc4aa4297b5c6386b92cfb26ccab12ac42a9e819ae87868a074d2765e40e7657d678ea9e621f23b10a4e94655c0e3e8f,
  0x6b9ca970b25669a17330726991a851a650c64829fd4a2ac9ca92959494ad8e5bd6951ca3818c59070b4a92f90a95ae10aa59f690a9469a76f90f963a4255d9c1,
  0x6a896c7df26b857df30198aa69a3e4671cc90bec9b26230531908ec8cacaa59192a48ccecdec7878f926cd718e87b4c989f2c52035f8ea9c1fdf2424fb0da8d1,
  0xb1c929531f9d89ccbd5f1514e5874c44ac663e34d8e31ca34bcab3169f0308294739af95f9789cd3cfb6bcacb3a564bd5f232a7ce58f490d19fcc58fa9ef9206,
  0x989d1c80a122348cce4a982d7c1f4ee2135b379553f884df6632f639515b5671a640d6723331c39f72f57c3e503d1acf478f83fd3d672261bd064a8429bc5f1d,
  0x88b688875cc3c0dd7c295af2fa3850d3c54a0a284b987abe8335e664261656d474c48b116d72567dd7d2f3fb1ca794fa38c5121adcbd47958952a6ce2a48091,
  0x174d4853197d245191613669d6d4790d9c4aa0a51d1d28ead9f74f3f90953cb7ddc82d365f2b14f7d9ae4265e40c69dad770a321daf2f1796d2351934c9693d9,
  0x1312954f0e247cfe588ce9b27a46889549628718210f57a6a76a31054bd1dac8671fd4a4b5f64767b2120622d03207930a645d3cfe1
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_2 : ClosedState 218 (0xa00000006001002000000000000000000000000, 0x2000000000000008000200001ffe000280000000000000000000000) :=
  (br 99
   (chk 9 5 3 3 5 18 (p512 [
  0x96240aa63b1914a3ba968587322d212b30712d466168388d41c838784ad2d0756ecab113e85aa5422970f0a0c661687a3c85c1d7243d562948b2b290a7daf43,
  0xa4948674e50a1ea94a7d6c95a1ecf0a16a8c118d5ba0a529db692b0c9958c641a84d70859754f5892b20e0a9dae854a96d54a65a5f452d0f4154b5d2b68114a8,
  0x80a42b4921416b32b8e82c4a32e52b47c2c8356cab8bd7c6b94e41a9e83905334a30d6a50d65590666a053e2ac2341ca787aa46b956ad9025490b43c8bd151a4,
  0x1ac50a5ab5a3cd72ae161af2b29c8369a7c8ed3c2e4ab4f5a6a58951a4195415886b5ce2e170f0699728f0cd41542b39af2b85859edabba06a39a6a8cae42216,
  0xa0e4b881a84d739ac492a3aa3ac2b908792a3ad3147535175052d4761620644c2cd3958d341dfc516164857f0b4a729594c2c90a12aca8f5195885cae3acf22e,
  0x12d22d0528c7c
   ]) (by decide +kernel))
   (br 135
    (chk 8 4 2 2 5 14 (p512 [
  0x7a352e2e4b520c859735927aa53fd3e25c4093f193154f17103206319066523aff4b93952481b34f921d3e3349f10e4fa0e2e284d123269a54870d74b2c54ea9,
  0x4cca5395d6987cd64989575d13ecd1164fa5da32d282aca725b6a6ae840b04c52ac9715665a9df31d136658815393f191564c4659730b2965c9971907e32c234,
  0x25c4bac29b09f21c8f858a74db44d30d1564536a2a0cf481c960a34d4d98c7d492162b28b5
    ]) (by decide +kernel))
    (br 143
     (chk 7 4 2 2 4 14 (p512 [
  0xd6b95f398871925089b82a9c9f33d46558a92c2828ee7fc0c29ceeab4b903414ff4e49f0da4face51aada21fe90c05a75b2de29c9f518a713e9e91e53a5d5717,
  0xb5129c8294b4774b9a64fa9c2249f82b3c2d4d1a98eeb385ac152e2422874154cf93459f05404689fed745dac25eb29087735ca1a5dfe40c4b8e78b5ad4eab08,
  0x14323c9f10240d2ea982d5828b378374fb5c5
     ]) (by decide +kernel))
     (chk 9 5 3 2 5 17 (p512 [
  0x2d8a35e8685a3c2d9965592b32d0b4b8b525d469f8bc7453e96588b12174f959419095f102a71469097d4a51d52a7e2e2724e60a8483ea5a9520a9f4bcad9f19,
  0x164396251b446153111651a6dff216b8d71625298228c3d25d424ae5ad110b176569f6792b15352e62405219594d688a1a5d62ff548cf7c890abea912f433142,
  0x3fe5642cff2a5069718a8592b42d6a42cc52a65aa54f92b2ac55a5c33897af86762a3c55a7d4f1715622c46cac559168f256a768855b4c69a6d434f8a30a77fa,
  0xa84a1ae52e143073fcc59ae5aa0f0311a858f93444a9a28d42e56a30ab4c4c5a35fe65a5d1e22d03256205966707e2ad5b81a847f8c1b788f33ad4aca5a839fe,
  0xeabac29696a4acb5a8a2c224226075f3c92a35d629709540d77b695f95ad6a34d8852b6a12073113ad75486791e574a9b5a6c4bd6da6ff0a922d0356cce11695,
  0x2c2d0510b22a5c4a98151aee4b6daa884ad7d514695741da72113aa39814969a2d59b2995b3c82972358fa25ca35390356d42988aacacab4c6be0ab3599c818e,
  0x671f32b16b034790b4ad3f09928d328250547afc0e42d702e2d68b4c4a127c9c9469699b875bd3626d9634e4a3e56728c58a5cd330e6596259d4968ca61634ca,
  0x8b7c9a290868c95211fa2c92c0c28d2b29e0a20b5192a1611692ca6fe9f29242ca2b45032076f92d3c294b1b7a624b8874f88b27e9e2556721cb106e58dfc819,
  0x4845154792a432b1
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_3 : ClosedState 218 (0x800000006001002000000000000000000000000, 0x2000000000000008200200001ffe000280000000000000000000000) :=
  (br 165
   (br 152
    (chk 7 3 2 1 4 12 (p512 [
  0x94d6a2a182d28fac89d509943eccf636a2a75364b0f25a2950f35ca9106c7a69aa908c514d54d1c4198b5b9a93594c64576160add5e6aff65d43908d131e1f1d,
  0x33ce7090d32ad1e31c639a2cf968cf3452f40e13250d53e59e526072126aff15
    ]) (by decide +kernel))
    (br 135
     (chk 8 4 2 2 4 15 (p512 [
  0xed45636389d3edfea92321a3354664a8e8a8c951d2a5194b84b9963fcd4508fb19608639a231cd13191b3518f19678c10cea0e4a82d4481ce44b8ff092a69aa7,
  0x3d132241ac35c4d16a12d2a69357d8a1dbd5141a8eb922668a16abb68a53e48ead70b51c90bec9a91a53e3283c1b1c39b14254ca5b48e8476955cf94e87c8f94,
  0x2c4fe85c5c2daa11f62f194b9561ccc7a5d0e8315625868a2c2aed27cc5c9ca327cc0cca14a7f50d4d18b8cd1dfe8f23a4d51da48b98c91d4bd252ca85c67322,
  0x1324ec8490a4a8c82f08e2e9724a59d250c1909f3174bbec60ad6586a2a196f33cb7d0e3a575498cc4c1fe4234490a4a85a2c31a86
     ]) (by decide +kernel))
     (chk 9 5 3 2 5 19 (p512 [
  0x77559acfea5304cb12ac58815a46d5599632cfa464a9509350ccac735546b660c85f697212a69217d8d660a8c5595b3064296856e5a9eadab4a9a7f7db1e2ea7,
  0x5db3d2433d4f639ae83316324bccf40c3ea5a41c6497912415196790940c82b1d1952c864a4050560d29344a9256829ff4d56c56e6a69c863a08493a3c88f324,
  0xc73fca94ba12424cf1fe34c8d6899e4bc8333d0563d44ab8cbc99a64bcc73fd03ad967594cb2ad8335096a5e0aa99087f98ea7c0c8092b2d25e7faa446a5a549,
  0x40ca3a072b9788f3e4c156d2b1a2808f944ea2354a3549a656e332da78c2c4d2529f1920aa38cf41506a4c850323295a9f2f25a67a0a85c7672c71a25dd8e548,
  0xe3991254b5c1ce16a3929354890d3929aaf9536de4a4f953492a9a7358a3c4ba0a4145d5894644c9591c52a2542cf96882d75172a721202202a548505bba9a8f,
  0x617ca6a3cc11f6508c1b0a0651e5a9718262856a37fc5c475f2414fb30482b5cfe44c835251d50d8355cd340519125a3aaf2b6787c8f935a9a8f8185f182fb12,
  0x111e2d34f51ca98ca562a485a94979287d4f642484cb34c8f2ee8c8d7add754f7fa5f032b67c8459fc50a3ede14a96ad26083cc847dcb6de7f2df2f0fbb7a3d4,
  0x514ac5c9aeb5c64276b66a8aea97f8ff1dd131fe3fd132d3546b9fe494ae1ae459fe93511fea926a35e9319518f91af2f1fe979726bc643055b7fc7467beda72,
  0x7f87fa84a98c9a6929ae3e4d73fe3b2b0c3c2d3530542294b112547a8da28c8f90b52c52e33c9751c95196bc2431aae424d725e6bc656d2a6562ac8b15645a27,
  0x85b44f954c6b9f644c85a26a368b3cff26a
     ]) (by decide +kernel))
    )
   )
   (br 156
    (chk 9 5 3 3 6 19 (p512 [
  0x312e559a6d120eaf88f3fcab5ada721518a144cab41452952106ab42eca5388f0f15d858a555cb58e4bd2108d41d0f90a5ed328683a16c720e8ca16a358e631d,
  0xe221f2fa6b1e5b191a27c96b47d369e99654ccb23a163e54d54d491a2c15d521b28a9be4d1548b7c3d0b4f52f06b2acf9ada7ab5a1e5756b20e5d21ecb21698d,
  0x68c4c89ca58f2d14a15b52c154123e068799e484b5d74a52d643d035a5aa954c53a40ca50a35060690a36da1a62a260c142ea8d4a28c9547c0d2fa68d312f51e,
  0x61e5197347e7a66be485aa7290d38fd35a234e5623d075448d25ed1106ab2d646a9d431f6839a253aa450e16b5a8e313474161eb1c9425cab45897dbd46538fb,
  0x452ca5258fa0a83898aa683a0725524f94be1e89b2485827d42a8aab0b27ac7d1c34e16a8d3413655ad6a7b4d4f538790b34e5242e4a43d2f51c97a27530a9a5,
  0xe99a566db43908d314ec73456941c5d59e83a64255425aa165460aa592a9b0f2427ca4a42c40ea6f935485a5f0fae9071f2abc3d9a14285c0e9b3125229a97d7,
  0x8eb50f9506bea1838d513d3e96a152d729c6b9fc85a0ec74a907b2d64b488b4aa3ea592c0c0c1b5d052f1532347dae6a9a76ca8f8fb9e96b55b4c55ca99f49da,
  0xf95051322cab63d0c5384fa6ccb29eb62beb6a6d82574a35b53d6b8950d75b1a6575414db5c469364bb361a69555a9e3e4a6162be4be5629d5721638afa3cc7a,
  0x83ca52f2de9ea3f5f105404a0aca9e95763306be89b1c4e8a53e48d0c7174a3c3aae4aa7494cf60ed30cf838
    ]) (by decide +kernel))
    (br 84
     (br 135
      (chk 8 3 2 2 5 14 (p512 [
  0xb32e3a31c9f28ea8c851324282c951d83813b3543aa3591f72f15155df321232b123a97ace58a36624ec9b13ac7197170fa46a77034b93b277512d6aacb69aa7,
  0x93579692f4145ca0f572c6a25456b7fd3440ccb18d2e47cfb12166a0acb12e52b44559fe9b4f96923487459fca88a113aa88ce9dd4e421a7211f6a1544b19689,
  0x570b68299438ac6a27fa5c8f8cd2c4ca42c4192ea141d8e3348925c6f29443bed3e25d477f8992148592ecb1076a90aa11a31f46cc4c3863a1c95698872549aa,
  0x35a16f941c90a0a8fad23340e50efb7c86b839a69f3fc8caae819493e44a9951660c8ea4a8c996c627d170cd2c4cb0b0588bccac1d1c4593e68c7e5a41503047,
  0x4752d
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 14 (p512 [
  0x7594ff07f3e92a57ecaf925a0fec740cd33e8858e8d34e9cc819037c9a69f232cb2ca9aa0a228c78e91a89101465033793b32e8e40d1d45cfb4666a7fcc54f21,
  0x538b92d236eea52066393ef913e1f51d6ba2e7fa24818d7ab89f40dff310e65a8b94f9ff075184bd3e8741d1f3fc8f9317f9f27da0ea3073224714b90e956994,
  0x839f655d8e2f2d0ee4be0e4385cc5c9b41c92a2ea14f89d6b89720f2f1ae234b935cd62145e9f1317da263b8fb6b9fc3ba0e1c48539cad8e55d2b0fb63a065b5,
  0x839fe4048f93e8ca02d741c7dbfda627d2f09f6b92f8389dd76c725101abac719252ada620539ceae6f1fe9a42d4f6a93f1d14251c4d8e1ae539fcd528c9aa7c,
  0x45ab34c09f4c9a2c948faa614aa791b19a6a0e66821e5e9d23e8c8ff8b9a34d29ab1336a21571711319a292f28ccd0fe53ac464d164b312a65d5196b93e53c9f,
  0xe5b5658b89f83d44605714045199a97d463e4062ea2a9f3529ea8a8a10b5129a892ce9746829c8262d6d3b1914a979421735b4e8c76686f838c922497294fa2e,
  0x6b94d8fe1d070b16b84b9f253e1e3
      ]) (by decide +kernel))
     )
     (br 135
      (br 139
       (chk 7 3 2 2 4 12 (p512 [
  0xa4f95658ca52c4659568f688a1b06478a6fb508cb3eca3ade859c4504ff479f68d5c9475cc60e830b1fd069718b3f9f604f9feca6bb1ae64f44ea34c925d96a7,
  0x50ab65d340da8ea854a5c8a9b065ca1c4a94a8f7d816e86fb41b1c459f6418c15a996206c15c9031cc833ec8504621a164adb4ff1f67f52a7c3c84650d192356,
  0x2ac659215592aa
       ]) (by decide +kernel))
       (br 99
        (chk 8 3 2 2 6 15 (p512 [
  0xd4b496a6297a266d227492771d9a8b1a5cd340c4fa151a4ed4951e32a720a8e91a2353e25c954e846d0d195887346490a4a8996246bed4e14e7364d1908d5683,
  0x2d133ed7511a45c1c9da171d5886d5d40dc4d1d55a844d55151c4aa753d909138c9418590b12afb41e4a2df3b42e3ab90e6428731ad56486762d3254bd3b2069,
  0x6892164ba8623c873eac489aac4953569a0a3ed5613a98995415887146a5434e7a9093b42e3a8c8d33ec525acfb929254c48d09f69a6b214652a2351989896c,
  0x40cbe8f41d132
        ]) (by decide +kernel))
        (chk 9 5 2 2 6 18 (p512 [
  0x42617d8529acb1aa6c9bece69f042be5f6658cb819214eda647e324d8a6c7ccb3ed191327fa6cd34fa54fe121b1b1efb12c8f883cf4b99289bb9a329dc0d2ea7,
  0x67224cb4da7606182302409a27323e909a2852ca3998df353043204d64c4f965a76224cb17d370318a4d94a4c5199d8cb0f996a42813fc6589cc22ac9b4289aa,
  0x3e4d169a1424297ced1f5bd3a27aa8cd4c54293154d561ff35464d6734f88cb2c32cc2a999c1f642c10ae4f91f49536d318b4c6433b33641d311cd960c7219d8,
  0xa0e41ccfa09cd729f0636086316f242439b4817d9569d3987334d0a19655a746130426c76856893b26c7ca14cb90a242fb2ada68c9cd2a1f633b04432622552f,
  0xe52a6c4d956a11364392e26d0b5a94b1f27aa99075a93d54d4b2518298c66061c51929a60abb353445a93a47d1a20e3285a5c4e94a4ba0f032062352e9526a52,
  0xb242678def93fc309fe9b3156a16f1fdaa7f9026121634d1e730cfae90b0711e268fe658fb32c3ca048fb791c4bc23ab9fe970233fd2e399a625cfe95528a532,
  0xd458ebaa0c7c4e8fa236831916941c23a88a8d8e825ce9b2581a5c1aa7a338356690a44982284c50e61a91a8510b46acacd9887da7a2051acb17d1f4b8d3464f,
  0xfc588969093616c5064292a6afb42ece33c731563fd3568a427111d28482a3a9a90321a09f2328cf7fa6c5cc64679630b0ca344de85a35160fe5051b512825cc,
  0x962730b14d8174ecd12f89b37c1c5a972399368745b3c486d6688e651e764ee062d69b3eea6c1868a07470475295731535fe8f1567d90398a9a22c9b2d4a5679,
  0x10a7c9a6204b90857cb4c215a273438b117258a145c
        ]) (by decide +kernel))
       )
      )
      (br 150
       (chk 9 5 3 3 6 18 (p512 [
  0x4d1920e495194a871464fa73ae8fb116658bd8c2550b3054a5587da8c7daac55cada235d0750a7d2e0e2973e4b78f94c4fe9795fa795f5b497c2d4350ac59ac7,
  0xa3ab9a60a347dbd571bccf464538b16b9fd2a29ca33e87135d1a730d744cfb5594233c8f518459a6abaac4092a7c8a19aa8f4a8923a8c89aa0f21476de20283b,
  0x8ba329511e53847a95a61a68f304fe2c50629e3fa94714f9467dae8529025187fa8dbc28eded31a68c96d235196b91d4ad5723ad3509744ecd13fa1625ea1344,
  0xc85434a88bd854d14a68a9a44a84d746845b448f0e292a56b129c7ca3ad321646b2453946c13e94720e8b20447a9c859a6d10c9479fc67a86b1a6250cd32c642,
  0xf634b88ed642ae169291d11e8b83a3ed119e8ea3e42e5f350d6109529a35928d2e8ecaeded30b4a86165392f698649a68f224fe2130b27682c950107185ca467,
  0xda772f398cf41d9147d1d2d51913b22d314764222cd64ed2a73b18d114e4d9dc6ba7c8fa168b2be3ed9e83cac2169526dae53aac559365ac9b4ed164251922d3,
  0x5ccd95b3ca78ae91aa129c9b6792f0719a26c73284cd4abfc26a7f9cc976b8ee182d183a7c0d54f9f2cf35eb6404fb8f9fe5667a27a8fb5d073fc7da76cf42ca,
  0x3ed532420fd4f9591fa9916d72168f99ac79054bea620468a
       ]) (by decide +kernel))
       (br 99
        (chk 9 4 2 2 5 19 (p512 [
  0xf89f25c894ec84fa1bc53a7c52a634f29298a3c53931c082b29d41af9514a5454869357206a4d8c42a0d1b1922e89913468406ba4bc1da68294320a8d34d571d,
  0x88b4252fabc4c296ae5742b1428514a9581881ae51314ab4b5c4f91e294ab99e2b90dd44793bb1895a9eaf5f25669a0d3a294a311e4fab6a729e4493ea131ea,
  0x7dc84cd0834e99b459a90723cd711e6b8b6d8d43091aac7a6aa38d5545434d54b212b65595b22cfbb1cc51b1728a4ad29336a23ed5144816cfefb28455cd5439,
  0x7d45215293ed341429542abac94d33592405519ac0e4b2b12b5395658df6545452e44799255c0e163ed5b516862564fd744e9176313d55a926ba1647c0c28d56,
  0xee67a9283ad625c4e99b09a888f2b6a3cbccf0b7d7ed661d6f5468e8d11aa895b81a02829fe4226a2e7699da8f5917f326b229556a3d454548434ea2908a509,
  0xb2a2534cdb49465c8ef0b41e063e4d50fe69c0d052121f666a86da8293d336824254f5f1f6b6a8269a877520a8314b079089d3444faa2a72e48490683ac68b25,
  0xf61cc854047c9630353aacff210354dad3ac93e50d071a2b0a94e62ad9a32473336a214b3d5b436a7a973344aa6256d3b4b99b2f27b07b181429f53a766b336a,
  0xf483a154aa11073990ab914612d2e27d0a8188525d56a74688313a66a5e6b51c468a15889d5cc1e8641435895414d77da952f276274b78e7057da024ee06a71,
  0x47a930309f4bdaf5714a6a883b55412e855a77033ed3a20f2f27cfa1f66334c81a76479f75f20c2be9f23e073d3366a51c1a93aa5106ab16285102988835599e,
  0x294b93357513e
        ]) (by decide +kernel))
        (br 162
         (chk 8 4 2 1 4 15 (p512 [
  0x583c0c98a5e9e85c95653a5c5a8cf9dbe4818cf4690940cb9aeadb41206405033fd1b3590a1641d0927b6f20e4c9ab0313d1f5aec99286ac84c928c81c2632d3,
  0x5c4f5ae973e4cd3fed23e446b24ab4644f4cb4b9f3695391945ca08574b9f2b52c43e4892b98aa7a6865bfc648c53266a234c58ca9ca4a168cac66232ca3a6cc,
  0x60ab67cc147fc4c6793e7fc1c63c85234cd82cd42153ab696556ebb1913aaea029ea3289c250b0c96b96a1464bd7cc53e412a973febeb12e6b63
         ]) (by decide +kernel))
         (br 144
          (chk 9 5 3 3 5 16 (p512 [
  0x49fcb392f41d1f4590761e56971fea390747a3e3f959679cc559ae3e46bad88f35e569dc0c3ee5e2ac9b8f9ae47e3267a9c4d84381ac27c9f62353d84a7d4ad3,
  0xf67a07d53c1cff2ac5c96a29ccf25e67d6c839ff6539d741f54e5597233cb94ea5e3a147839fe98c0ccf141475722e4d5368a7174874ea5d1a28cb533c6ba2c8,
  0xf95a8971827c973030976ac64478a721ccf2e4e62e52f070f933cfb539466acc53a3ec83a3e3e4d54ea9cb53e90704ba852a5ac041749d83a3ed511f41d4e5a9,
  0xa92b29496aa95318c89f0da4ca944b97252a3250a9c2854ef92ac5c9422acb925ca14e91747c8baae7ac12a6508ab4653a2651a66cc66b0304aae4c127cab6a8,
  0x42e53d7faac3e88b295073e56a304ab295121f48b5b4cd4fa85362d5171fe8ba24af94755543072a22860e53907b6855d462ea54c51a304609129d234256a69d,
  0x3608ab989f6ff16d4a88b3fcb6a551a4fc1c4b90a21497b687d4055b526bb19162528a74accb558a51bcb0ada4ebfcb6a9c47a0e8f95d7f93e669613e4a5b6ad,
  0x2c29b07dcd49b4ea7a8ea0256cab8fb5c4bd9e8f8ee4f48d8493b4ae02a744c4d87
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 16 (p512 [
  0xad3b6b852b14b91ff054fa8c4ac1f52e47c15677fa54479fe2a29f254adc7c528e6d7828c51af2b4ed46a708d4b8fa6091f15d4914a7d2354e294976bac63303,
  0x83cad1f4ecab698296a31f1a7074d89b56c6494b5116366d5664997172df099aa9e4a27433a6aa52244da5c8f11a4f88d13a47a7d4ad713129481a88774b8c54,
  0x34ea31f12e2c6b6cd84ea6c28876ab538b16bd5e622765614265d44478c1a3c9f1a64f9ad37072162745d4b95d5a96334d3127a82a3f5152b5c8b8a58299212f,
  0xa76a79a8a088d42c2c51a85aac7fabaa1a892f13e7faacada16a16298356d6958c65aa2b1cbccd9ac5c9ab2e5fe164d4f91a6a54f8cdab6ff1424b8b125d56a7,
  0xa42c3e8da6ad469aa59484fa953d504ae99b56ea2ff1426b8aec2cc92ae031714dac852d462e545af2913628d2fa88559014fe2eba3e501a0825c7fb9aac6b8b,
  0xe84492e9b22cab0f956d3685d6683058f8d70a7abaa2812a34709b56d0b0fa3993f518f86599250d462e972b707068c5c8ba3f7d4251a45e7a2144134483ac53,
  0x232cf41c7c9a22accf4693d1a23454a55d65611a26bd44689f235d2f41cd19ed8e4a8cb4d170cb42e1209ba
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
private theorem m1_sub_4 : ClosedState 218 (0x80006001002000000400000000000000000, 0x2000000000000000800000001ffe000280008000000000000000000) :=
  (br 135
   (chk 8 5 3 3 4 14 (p512 [
  0x518e7b13f5257f998cb39c551e8329e233354b496d3c33a06cb4ce9a2f665d3c8d9a2589f640d968509aa915f339894b2ea90a96fb32c4854b7d9964aabe2aa7,
  0x7e57b4e859127340c279626393e855294b5b47f8e657b2cfb25457adaa116a63ae62a8f0c74f90e06cffa3a163f8c55785d2429f255962145890b311024a93ea,
  0x6691ca7a862196799a2d3ecb2867d8a63597213ecd21503103559926d988b5264d127ca1206ab20639ae5123fc63ae4a12bc57b2cf62925c9217da9e65d2c32c,
  0xa12bc7f14257a1c21d8e57a5443ae4389355ca922e6163f90b2bcb51fd2a9f0fa4086e458b7a169999c
   ]) (by decide +kernel))
   (br 83
    (chk 8 3 2 1 4 17 (p512 [
  0xb1d7d1dc9512d2e8fb4789240489bea05921ad4b254d18a290a5e7eabd033144092b3ec651ad1e7e98aa30a6975f685508beca498afac90a394a428ea855315,
  0xec6d4b490d1e626487d9072d4cd0383aa43694f20e327d9964d4559071923651bee620feab20c6393efb52a0e850fe818c7968fd25258c6c314beaf102a37d83,
  0x63d34c246cc94ccaf15f1927d2c64a968d956504da0d6c924258c64fe2b698c65074ec0c596964acfb20721448fb83a62a30509acb98c9212548744903089beb,
  0x12b6395e65a36c918a4f98e7ebec58942144693448112a639b43d8ba791aa9d528710a25cd34a5448fb325192326483d8d75b7da9440451579a23f51b
    ]) (by decide +kernel))
    (br 65
     (chk 7 4 2 2 4 15 (p512 [
  0x9a66ab1f6951131957b1c294b17d852a549f6b89f23c58b5d8e6295e7f15e6b8a92bc65ac592454d718a6bcb5562ad3e2429f19c62abc4e9fd6a15e6ba96328b,
  0x864262a7c438da3b8a523c871b542951525794b3ec9f438b9908673fcaf58c6c899152248aa66399adfe2e47dc853e13a5f27d0e20547232b9478fb44c2245e8,
  0x44c2ad195091e30ac44f3148aa421d5fa41e665089e44aa42
     ]) (by decide +kernel))
     (br 63
      (chk 7 3 2 2 4 13 (p512 [
  0xe16281946d712152b4481aacaf0c73fd03529465595f492f8d740cd180a3c438ff4258a47c4c5a94a52e0223c7b588a528c9f408a92943a9fad73fc9f68a3295,
  0x28d3d52b5c4f94b2bccd8085794b154089f689dc4045f425462a50e156a52a499688d140cff62a24309628086aa7c81a2d8a3fca5689f44098
      ]) (by decide +kernel))
      (br 138
       (chk 8 3 2 2 6 14 (p512 [
  0xe3e8ab27cbe0fab532464a24fbbe91623e8ea52af35d032827da7ca50fa8b629212c51f21490db464c054228c52df40be5d578f651a852a20f031cc8b31d7281,
  0xae8b2647b15ea31323da1c7e94a9f4a84fbed72a11ae29665abcd74a857a858e2ad1f2847dc6c50a8caf7f851a9a58bec3692b2d5285f16a58a54af1dd928f11,
  0xb14056a7d1521ccff648af2ac5a9fe64a56824f8af42cab968cd254a527df6cb131404a54f8ab18516c51f66390eb913e8fa0625b29426da236c980839abc639,
  0x5045a94652c04b11627b141a6aea98a24588
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 18 (p512 [
  0x592a3fcaf6594b2d5a8af05f6b95e4a51b31caf2d850b5c6b31e5aa50da52cc59235c6bd1cc703e9ac77285ae1974b2a55e16d3ea51035cd96558cb4acc6328b,
  0xa11ed5e5d9a85ac0cc72bc36aa592870d7b69292167edc52a19e261424aa073144cb795219a54cacee89cb556404af21c4f95e35c7da39432e5ff410c56ba263,
  0x6a2bc399f6a52246b8a54c643032425186b44aa6329f15e3eca19f9034652d3ee622bd032d4b915e63b554d2e854becce95e54cc446cd798a9a31d7232c9510c,
  0x95e9514aff1a218cd1295128112baf8d7285f70747a8c4d662294a0a6a2855e4d5472125f1b7d8af2847d9ccab156cd15665aa65a294b920e485f61c49596bfd,
  0x85f19c472d43ebf45483ea947fa26df2d12a4490309096a94c931d07ad95f9f9fe0ccab95cccafa7e81c7dae44d072555e1f6a514a4d5a2508a134512c70d752,
  0xb9622747dc1c3d9b480a259a14a8397ce6810ee80aa4478a514b213b8b7cb4a983a55423ed130b55065280a6acd1858aaf085a944f7da5e3fc3fe0e44d565f50,
  0x558e1297d99296d34bfcfc96ccc39a676f1570b8da3c295075887b334fa448529f47123c54ccc52912770a97dc1d0212154eb67e8a5478fa774a847a0e5f44c3,
  0x17c17e5e5899c294897fa5e35c893da26c740c338588cdae8fa0e20ea11923469221626a5242b9090a747311d4a98c6452e5a29612294da3ca
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_5 : ClosedState 218 (0x400000006001002000000400000000000000000, 0x2000000000000000800080001ffe000280000000000000000000000) :=
  (br 159
   (chk 8 5 2 2 4 15 (p512 [
  0xd8fb5c8780499b318da3a1ae57a54a38f8fba881fdf625e3ea1c3d1d9091b4bd0b15f1f828c73fc3458e8fcb51d4144395e32d2e47cc73fd432123a66d4626a9,
  0x3c90c768624284c3e7a43cfba78c725c6399e33d474392f0f8984ba070f3ee3e23e89c8469c768253c8190a715854d29b392669782ae43fa664f63aa1a5a414f,
  0x211fa9cc768609790c3d0321f1d65865c7529a78974cc4d47483142af43e3e0851c8af4aa0b3942463a8ed11479ca967da5b210d14e91e63a5e26a5236979094,
  0x42c33d8e8590b4fbec6a87790a8f1f1f64b505254da4b51214e431325a9490f12b1390b2c8f8cb3eecec514b4e63615f5b20c9590a5a10567ca487a67
   ]) (by decide +kernel))
   (br 152
    (chk 8 3 2 2 4 13 (p512 [
  0x132d9aa90a3b2d2e19d010d2a513e50996a97f9716788ccbd01033a64da4ea855e1a26728c689329752cada3f03404b090a6aaa54e1f63ed3b4f912a750d8f21,
  0x563f0f12a2af3d2072f27b0f3383eca72ecbca3254c76a8c7a5c6c47e1e2368789f8fa84cb57b344394632d017e92f28a9dc6c8dbf4529123d92f0f4a90f106a,
  0x3260242ece9ec7cbeb26a5a071923e7e92f2034b69aa28cc74d6a064f92a50ca19437f98f3d52e3a3
    ]) (by decide +kernel))
    (br 166
     (chk 8 5 3 3 4 15 (p512 [
  0xf4653e4660610382acf1f31ea30f09534d5125acd59e3e14a95334898d9011429540e3233453a85518791f1518fb44611fe21e3ea108792ec747ee234a9e0aa9,
  0xb1054bc95508792554b40a0223eff5592f3fcc2c7d0153c0c8d92e4bc97c6d055858e8481765b2f4153e5c47152d0181c6452c9cc6d2d7d919a78712853946d1,
  0x3999c7c4f9a2b78509f69f3450aa590b4a5059c850bfc9cc7cc23fcfb12da4a3e4e4cd4f92b051af094487ea52ff47d2d1129c90964972c71a2355729da54f71,
  0xfb4fa026899240485b44202d32bedf05156cd9692d2de6485152f7982c05
     ]) (by decide +kernel))
     (br 75
      (chk 7 3 2 2 4 14 (p512 [
  0xa024ea94af28c8192aa76789db4c644ad4722dfe2872f51ca963a3f130cd44e5a8e94327ca94663e4b51da88b90b645a06cb1f665a9c53c7c529fe96a6d9f0f,
  0x831f3edfe3fccb4c91f578a723f053ec829f7432025791f539ff2d67c848fad23fd1f14e4db3d696990125f5b5a50b96c7447d4e578af7f92f3fe3a2750109b4,
  0x405a627c344d782b4c95abe5a544a920ab3c06664f505406071f23e2
      ]) (by decide +kernel))
      (chk 9 5 3 3 7 16 (p512 [
  0x46268550857a3a2aa9ea9c9b8da0689a66ff15e215035bd2d53c7c2befa9e98e96d1c43d964f5f62763231c63cbd33a1847a8ec718e9528e2629c858fb3e42a5,
  0x196bb3c9c8d294da4c21cc6102ea0b393ba7c414959c8c223cfb3984919c46d0f476725d36b1c255137ea5a203391b59e8b1713465e82939415294259eb491d3,
  0x808f24ec642c94b4e5030f171344fb40a1487a3280c0d9e425b158442ca53920b2db48d747c94a5a8cd843fdaf011ad176724cd0942b448092d214a7689363ed,
  0x544d6a184e5a31b475197fa024750b4148512a5191b7da05016b8a8a02ff5789540c5465ed726682a5a5188e28cd14aa7c53abe3e4b4fb15e3c91f69a0457c04,
  0x86b254638ee9f26c4296f638a5c4c855092aa702549f96a43392eabc659132147927c4fc7d0318e81a854e6ba743793e4592acd05531c85275033454ea340b3c,
  0x14f644d096aa154e32c4fa74089cb521b89747da1d8e3ed6f52d0b4aa841f637c4d0b21d8e4f8c795b341dd1f21d428b578358956991347e0a8183da8632a751,
  0x897a32c7257030da9550887919398e53e4251329644d339cbfcada572f23aa3a3ed307da3e9d254d39ca970f1423090543d214bcce80c0c34499284d6658c76,
  0x464751f539ad54b5c01d952fb8dc85fe6ba3a4be16236b7ce4d50d72f53e26c718e6b8ff1fe671fea953c0c3ec8f22da28194719c89dbc1cd0e421a687ce5368,
  0x2a53944c669524aabc2a4cd3b8772a4955789d2a5332bd4eff13e27d
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_6 : ClosedState 218 (0x6001002000000400000000000000000, 0x2000000000000000c00080001ffe000280000000000000000000000) :=
  (br 64
   (br 142
    (chk 9 3 2 2 6 16 (p512 [
  0x1c8f268ca38cb56235d1332caf11e448fa65d052d5a8fd47d0323e53936ff13e8198f4d8c8a91372109f5c93a5d0d14794e89936b10c740ef63993e689e61e97,
  0x8e38a7d7213e6b4cd363fc97c1c878fe7fa03151fe87aad4f211366894e1e47329d72485522acba28d211e490aa65a45455c8513a082cce49f1965d136794e81,
  0x6f22644cdaa70f6ab27c9f9629d41b1c4650a7e88c91281a9d462337154626232a71f4d758aa4838ab4f8fe478ee41cff0e654cb458957412270f5088aa0e8f0,
  0xa743fd56b19689da966b07d538be50c1c27ab5a966b538be8f8785294e8f22c3d94e83c3d725450f42c29e5f5b8c91511b979fe579170f25eab25f19898b144c,
  0xcee3fd2f1ae879966723f013fc0caf0ba96a3241d438790f0473461e6b2925c9a2799e8529128cb5d469f14d95a9e1e4432ac27d4ea114e9d698a31e497a8483,
  0x295a6ab16752d3aa71dc62a3c2254e4794a83a8c538ff55a7e879fc4296a518478deb528458c65ae2de3eb4c3c9bc1593aff28d4e0ce851c
    ]) (by decide +kernel))
    (br 135
     (chk 8 4 3 2 5 15 (p512 [
  0xb538b93fcc71f48f29c6591e53b54b19085ccfd215483e9ab2110729d72479e4b1818c94fc32cb9465aa58c850312153a067d4a87d0b1ba90b21325364b5a297,
  0xfb41cf6a76390753d1f818cd6891546453cb48cc0c65aa69ab10fe44c5f11e45ac50325a97a264bd13524da818f2a7638cb0b144cf636a9c7f22d52c925e3eca,
  0xa98aa9c15e53dc4951972f9089f2844e92d3c94f32c9f4e50aa713eb5272afa094950463cb69a28268dbd4d33613070248b2954fc35ba90a11e1754f9fa16a10,
  0x89d5c5b5f6388cf1acd52a4a58986b33d2a2828f44c8b5c92d68b1c3ed8e4a88934442ae4a12568253d2d233032a69a12b71585490f21ac90a14af5092a62d04,
  0x10333caf15e48490d054d46596
     ]) (by decide +kernel))
     (br 140
      (chk 8 4 2 2 5 19 (p512 [
  0xd314cb4f8cb13d52af196174952c6567da262c5ae56d0944cab11e54ae42e58ea5a66cf13363b5e5e25e9dcce3e152a726ca691640d2da8d25fe4ac7b32d5e97,
  0xf9fe0a353a752d514b9678ff092cf1128adf683211fe1ecfa479f633c67aeb392c4a51cc979ff1507a588e652a2b2b485422c45194a39a2a90a8490b2d2a4585,
  0x51b5e068b1463b8a31847d1e45299ea12e58e292ff404cf81a54112a728546899153fcd52145127cab07fc548953a8c7f91252c4d8e224a58191532cd758aa48,
  0xc70d72e48f63a7c55867a9e9241c4c3249d22695a84d79787150529455fe29cb52028f9aa3e9eca514e8923e8f2f69b8183b4053ea314653450973151eccf638,
  0x66cd50fab10852754e6b8ab2e97253d8511f4314f2d1f56225aa72acf227506
      ]) (by decide +kernel))
      (br 144
       (chk 8 4 2 2 4 14 (p512 [
  0xe1567da1483ce4d55c8cf27a96c1c2e90b0915e4a97255917130a1aaeea9c99b1550d042c247248e6658a932c957d8675a88aa7e24a5a1add4ad96a7da1682b1,
  0xf5f6b91434a99a41c9520ea33886a42a84aa8cf41d3f13f55be8a5af2aad1cff9e88b32c458a4a572a30d1c53c251b44e5ad5095275035a9f64f9564d881a254,
  0x699567da942a48e4f90a38a9c3eca983a06cb0a97d99a5a9f411fb099b2d3ec925a8e29514b1e495698952d50933ab0d
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 18 (p512 [
  0x4ec76496b07518c925a55cacb917258a5284b447f98e68a3e59d2b948c764a552e0a120e5a64972c74592941c4ee2a44a0e22b29355425cb1c2bd425ccfd5313,
  0x7242915504cf7ea9c7d86b12d425ca3c3fd07539428314e52e82ab6382e8b66594eaf184d12d52a14ec70ab6892b29354fe1fa11eaf50b1c9b1126794ed10579,
  0x404f644b5e364f4b11ae7db3caf2869599e6bcbc2866ba84b96390a95cfe2a35ca723ca11425c92b2575f53b1c818ba9490a9f18e958a12ea560f090a5a7e5b2,
  0x97446e76839064ecfd5c9034d8a35087f25c79539ed2a1348940483252b0afa8087d588fb34cd6a7146419038087fa8c8394a84b954c543265633cb59f92f19b,
  0x6808f2d7085529625c9ac51a6c5593e83458971e413cf23e92f0325ac71fc9594150abc3e9568093653864cad3f40d42a3206958972c2b153810d8f41404cf50,
  0x52ac518ca9694a3f562a7156b68fd11b3ed461b48535ce47eca54ea11922bd622ad9a831f6b96383ca94948b5284cda0c0c3352f50972c707680a8d3e2e4c514,
  0x4c6ca0aa697859e6681d04d59c84f59252d346a90364a2637010d3528a08a11250a3fb4d4e29cb5518c928c854d8c92d4b914a6496b7d4b829e831f55858946a,
  0x724e463a8c1fc96926528f4a82a5f65aca562146648c70a2d729e962c449284a918e54bf5f72918e688ff2a54b2d3d8793ed394b45d19a9ccfc5ca94da14aff4,
  0x3688f15e970d45f1b4dec919e6895e83d3c549925199a2de511f68233469a7a55c0c9fca5fa4e4b79a74151c9c9a70b28241da254cfd5396c7cb0a5a35c9b51a,
  0x40d2b0cb818fb68cfca09a21533f96c1c42962558fb5c9330a996a73071b44aa9542c71a65a9fa9ca06d71ae4fd2b838c5
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 84
    (br 83
     (chk 8 3 2 2 5 14 (p512 [
  0xc912ff4b90727c894c63e12cfb3fcb14662b2112129eb2992b121c96a54f64b52147505838c947444cf6ff2e62a414d544883b1e9a2547fac50522a57c852f0f,
  0xec1c518fb1adfe8aa5e28d921aa3da853b4aa8e4cd1b5892d1a747414ff68869d543fc6428e9b0513a9781c7c5f51d7f8fb143392069f839054487dc1c4b0fa9,
  0x34bc6481a56404a14a90e35c0fbfd462072f3fd631525e0a244d34972572d465ff1d0de4492e4549712f2b345ff130afab8a107b63b24b93fe2a2724ccb4d38,
  0x21c254b17f9ec829468920a284897f9ae25e7fcad
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 17 (p512 [
  0xf4fc7b41e0a15e4590f071b47b4a895a3b151ec4f90f075c83fe0a64d34fd19303486023fcaf0daa3a427fcfc639fe8ea423fe531506ac2c8b1ed5e7fc1e26a1,
  0x74af242484a268bfc1ccb9344426f8285193e6b1a26f0ff2bc430516f688925cc863a21f316aa24438cd1ae0e4a46f3240da6635c84ce42883a1e43a3eaf3d8f,
  0x32d0f689ae6508ec74b82c8c2971bc4b92a0d8d6cb21cf67d0973ed05949058e825e73054760231c970e46923b019083692e6f43ae4808c240480aa371108a22,
  0x5016ba8ccb25232c7609ad1638e69f1feaf5292935c6b8d449006ca4353fd5e4fb2c35d391254a37a8c4f95ea399299839053248395e4862b290ce6b92aff101,
  0x84ba3643b462614a6bb2c438ff31cf629996d14a8d74753912a83c0c7fcae024b47da3b3914c16266a5dfe991f685095578fb27c973560ecb909dc1f6184d125,
  0xe3448b21cc787881b2cd335c528756ba8c830d74ba2c6ba1e0e2627dc1d5e9519a256ff35d621bc26c6ccb27234dfe37c7458c7da220eb120ed131cd71ae8741,
  0x10ed74847f9aea5069458e643cfb4155e6390e6bc1c439056593e6b9b47d865578de439ec0f66b20d8e196971bdae1ae65a5d1b22cfe14a4cb5e3e35d0
     ]) (by decide +kernel))
    )
    (br 144
     (br 83
      (chk 9 7 4 4 5 18 (p512 [
  0x19c90f13703658cf136614c4b6aa283c3d3e2daa54c632850a56994134ca13b8af4f45195e2e5a64b25e7f639412c429529be9f5014a91d40495504992e53f15,
  0x2d10bab14a92d404949a244962952023ec0e3e1564f22683b1c4da328f8fb030fa9587a5c5153dba8fe8d8a12e722505a21a30f3ed05a885bcce6a8fe8db1cd,
  0x33a74c723a7f819851ab31a5c3c348c25885d0ba9ca74e2449723e863a0e7fa3c96cc5a23fc4c99d011f5078184f41d3115669a0e80c0cda1fc7d049969a4792,
  0x8ecc45193657c6995ea551e722ab2b81c1c07ba0a0a9d818509bc5bd03509a295518074da41a95313f93957c7c8393126283a7c7f20ec7236af07f9ea5672262,
  0xa944b6668d93606acaebec70d6a3146639a261a5882a3b5f2da52c667254495c64ab81bfc899962bcc75088e206d32acff13b19528614e50344d1c31d396a8ff,
  0x272a5a128190313b7d2bd0167
      ]) (by decide +kernel))
      (br 163
       (chk 8 5 3 3 4 13 (p512 [
  0x58b963d062b4318e40c8198e44eca4a931a2b55150d5214c797d06fb1912a558ab4d895132d132e5225caf20e8fc3d09a08952c4ab32280dbd4b508a0cad8f2d,
  0xa8b96991f4a54b113689aa63c3c2e90ab5be99a10a6aa3f555945ab3683511078790944d0fa08d34251394880b3c9729441e82d131eaa0999ea921733d174cd4,
  0x4aa06255aa63c3c4ba063b90f344adaacaf9e98f4125e5552e2546d8f8819373d2e6562e4a12d54b948af3171f2564ae3f3da0b4c6
       ]) (by decide +kernel))
       (br 82
        (chk 8 3 2 2 5 17 (p512 [
  0x695f294bc7c8185d96a2a6a8952acff11d21a5c7a0724497496b54f20d657b3c43354da50c25a37053551d429dc1c84eac2c72e9299c881975393b8691850a7f,
  0xe63924a5b548ea873967907045ac495249aaa1578951f469ade9f94733172c72bc99bfc69a86cf4bca4b78ff6a8d3275614b6524e5155793b17305344356c23,
  0x6391e4b18f1b18e8da7d0a1749b40ccb10f418de31d129d04244942b99cc7469a064a83fe72d12844b60e89d443995743638c710c50cfb9c9aa3118e21c6d3e2,
  0x52c4d9a29796c14838f64f55146e760e76f1f65e09b4b99e6892a63db41e6c32d82ac4097a8a7b0f4152d11e89905555134b4ab10d161722ca2cda49ba8c725c,
  0x10327b2b213432765c9430f25e7fc6441d2a52d424dcb4405724496f50d4b2be555534ee6680d2561049baac351b68cf25f0731c50ec261
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0xf344b9045b3d72579bd0e504ab85d58a0e35572ff12c459bc3fd3e4a8e61625d4e62aaf3b880ae49f344a32bc58899ad4a32c5366a9015cbfc9ea0aa09752f1f,
  0x7eb7a5f4108b638cf4bc4ccb7f91519f6f062b799cbeb543396b8388b89ad4a5996af3784b8df5721cff0f13e22c6888e8f2d67fa7d72146ff5888b34d43578a,
  0x9b13a43a2c4da542e60e9f13e3fe029689b3ea5d6a232950ee33df633e2614d6f83a847f579bc8c9a265907b78cf5bd074c503a885b5426b33e2a5bd2e25c526,
  0xca367a6c265567f4b95b27450972d526297a0ab118e97afa8ad044da5e32ff20e4e60a7d8d34148299c82c053a1ad054f834a82ff8c827e0aa8b1c8b1ff19508,
  0x683a5495a0e81ab627f2b56ea2b111d98a2aab1a23448ba8c4d4234c4aa068f2ac9f5c88b28c83a3c6705e35a7d3610c4ae0a7dac4d32a269a026aae4988d34c,
  0xaf93b2c58e8ea2b2b46c4e9626890547572578fb22ca0ac4b950c1c5055640d964c4af11e5595e51ac4b5a89a614d2f1f
        ]) (by decide +kernel))
       )
      )
     )
     (br 74
      (br 140
       (chk 7 3 2 2 4 13 (p512 [
  0xcd1533d43978a54b4cf7fcad420e6a15cb1c45895a73497fc0c2855e968af29e365066629c7d11733404d557cff81c7c2c54e51ca74ccb9a98389e44ba2e070f,
  0x96d1d3314e4b97259ca78dbfc1fc97589921f4d538867a872f3fc0
       ]) (by decide +kernel))
       (br 135
        (chk 7 4 3 2 5 12 (p512 [
  0x92d51f0723697a663ed1341e7eaf1677d93940c81c560e439fe9f082cb47d68a064146ac0e3e9711e358f640c89a5ac73c82d1246546cfe5792d40d2e2bdaaa7,
  0x344968368f32d46df623c459563ccb51b89b1c689aa2946f638733347
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 19 (p512 [
  0xe5a88f3fc7f98e68a3ea714e63c1c68cfd4628c7da9ccb2d4fe31c770c23ba947b0a363c544158e43c1d161fad10a568a572d0e2689f43fe9657c049fc7d2f13,
  0x63ca9464a0a8f9ec9598e4f905699362949235d1f9da24a583ba84b1638c728e571553c6c33d078295650d0b29c53972829922851e6a8ab29ce26d0e2689e58,
  0xfe20a97b1c3da96379015a962558c741b5c1e58e7fade34c7d3fbed1f478588b18193ed747d0e06f17d8f2b5793940c81a96979b4ff0c735e9626cd31fe721fe,
  0x93b28501256d35397439a06998ac245592b5a906256ab324a12d51634d463ec3d9aaab2168b116836390512d94a0a4494ad7106c73ed3e4044069a94b44b52c4,
  0x764a626694d578cd31e532b18f0327e29cab95a06a31ae31cd72be5635e068b50c54528973367e6b864c04a512f858f651b1cb6a5b2b1623096527e81d356150,
  0x5a085a9574132441d932b8094954d2f2929f95e4ba3c1af3f4b9fa399167b045d04770347c7da969693252cfd94cac4ad5e459923265b315892f4fc2be7e8f0a,
  0xc50117268bf495ccc669011c606688fb7e9e43d8ba8b0ea5894666cb52e4144b53334cee4e4fd53a855e252d1354a1252b12d4af1aa4a60eb99fc7ca59a60fab,
  0xb514e5c9415a99b451a73908f809aa7f0d733c7ba089982a2e06256ff324a514a7f91f072a67ea06a75195330e69a0241e5b412073116acd0d395a0739999054,
  0xfd256af4b4b512b40d62c9057a3c53508cb589a2a525653a72294d17e8d729ccd28258a02
        ]) (by decide +kernel))
       )
      )
      (br 54
       (chk 9 3 2 2 5 20 (p512 [
  0x322b2d25a55cac0f5928ecfc2955631c8553916d18988918eb5abc21486308c5184512e85591ec72028b35a06a5076968c7214ce103216a2c7274d657a9e0aa1,
  0x4ec7648c718e8b12bb89a25bcd18ee3c958a768bfc63b244558e41c31c8bb5a96e214f1d47da2455933d35895a36948f52f27c6390f47cd6ab6696f1facdd454,
  0x4b91282aacaf1fe8992e4fae4cd388511954314f3130b1c0d74be5a339c54e404658674054e4c96b2f33606c9021a5a2e672b0a6280dc54a4c92b3448abfe821,
  0xc75293ec44aac47a953a2952e1a485224474f235a0a3b539474a4a59689f0d62e44bc4d4a55b453135c2e53a831054bc42b4da298a9c2832f5ca62652891343c,
  0xe414b56ba948726438887415ae20a677fa74528ee5ca5e0626cb9172ff0ba711ae4d86b20d4a5ccad3e35c315ae87906d140d5641d5e8b08f2ac89972695287f,
  0xfc3d4f032bc6b99640551629722bc828f31b2a2a0cfdfe1aed6236ff6694116acd0cd524a26a8c2ff25e30a0282a9434e026f81a7c7f92e41482b5c97528338e,
  0x96355565ac145c9562961e7915637a1d2e1746f2944054152c52cbda61c60a9d1a64063e0a3057f9fc27a5d21da62660a8507b5591f82a5c839965062a51d6b8,
  0x5ccfcff8986f2e4ff414a514e9f95652c761e9720a5a882b5d470eeb9202b50529723dcf5a666c1c5ae0f0f478892743459e4dae50e61477559613554943cff1,
  0x6b84f1fe851e54e9928e7f99e5ca7e46c879564f9c855a1ce69d0a239a5223c558c2399a4fe2631f105538c31b11e7f43d0aa527e296667e8a50de7921e3a848,
  0x1fc428e2308f2a70a75050ab9334
       ]) (by decide +kernel))
       (br 79
        (chk 8 3 2 2 3 18 (p512 [
  0x5308a72d70720e5392eff14669b448c9a7038089740cc7224344f22ebfc94a9268a1e4a63b3d15ea30d1449334bc14e23442ca94ff059529130520e6b335426f,
  0x9768c0546083c3e5e51a333117222cb2c2a850181a94474ff978793986713c79428b94b99a1a5461754928c536368f8d28ea52d114a2151e3995e6ab14cd206b,
  0x9c92b3992b8acbcd607fa1e8fa167a8e88539873968cb2152ed12929688f6895f010854b5a2a1829312a280a7a82cad853c8d70732160a84a0e4b91b47df6d10,
  0x13d4e95e8294739173150c52e693030b2cd44895b44b50868fae52eff1428088a1858e46d2d4e49cc75a231cd143e924a4fb0c7b88ff0f2566388b1fc87b1d2b,
  0xc7534d51ae69a7e68c74819a31f25629b0f559415ab342acbe4b99e6395ea30e697b0aa4845539534b60e3342898f498a8af
        ]) (by decide +kernel))
        (br 69
         (chk 8 4 2 1 5 16 (p512 [
  0xda724cc9980b463e0868fb4626971058f9395249d2c54596a1214ad135c5c94268ccd091ae5cc558e1724e94252a5ed3818b91a45ca5e50b1c2e63a98c0e1f07,
  0xac7711d50c56262c44ad63152e4b59fecf41b1c20cb21648389abc6b835cab9993f96a1f1d425a21964aceecf26c52656ff1ae67b445a9730f818b91f5010ee4,
  0x4acb268a66a1264ee1f44dc543e9ec325199889d809a25460aa5285ae32c5d1bc4d8fad73250e5cc8787c0c0ab2f97259508689f4a1142ab6b858a84308d1429,
  0x107311399693a3090aa5106212b91ce0acf29a46d1f5299eff10e8f9ff0f20a464
         ]) (by decide +kernel))
         (br 59
          (chk 8 5 2 2 5 14 (p512 [
  0xf60699c7d4e29483c0c52b445296269956590ff51e9281a0e4719b50da22cc7d729727220ca8c4cce388fd1b133c546690f852c8e64bc83a5f2b2968ad254eaf,
  0x5468a0689539fc7f882b2c4f31c13da24d0f27f5299a648d131c2e8e64d9a34923a6397c689924d8ba7108e4dc4d6225f0314a988fa324b141d2f81d24d11011,
  0x8da3ea50a78dc4da285068b1cfb46d4a50820dae50b1d1f40d562ac5d284c9439cc449f640c639a2a5164ab478ff47c22affa4a3e6884d0a280c0cd1d3884229,
  0x23e0666b1c8293155936224a7a593d8ab4c589aa1728f21cab2c8872ac67a0ea4a9c8a15619cab2ca842365947a940e2671448aa763883a9c40e3e8dc14fb185,
  0x4151b2ac5594e3447a15635a9c87
          ]) (by decide +kernel))
          (br 99
           (chk 9 5 2 2 6 17 (p512 [
  0x3c64b235d19428e630a5d3fd1920eb935c46d1d588b143b453a51495a14c91fc8991343d0a3fb454e184851fc3f83ac92e69229b0f14e429a3492e657cad5683,
  0x3c7116d2e0d142a948c98c8c85f2da5e862c46b4bc23c4758a5ca1398a714e4e8e24554b3fca3850a54651f4308e7d99cf651c52636fb0d650c4d0eb90711624,
  0x498e91d0d6d31925890ab09fb311fa58ca495abf190ca2148c9f56298d262aa708e5085d1bc4e8f2a5454d620e3794ab891b43d1d68a744fd4a838fd33a151e2,
  0x41e1e524af1a2184d1a495ea523222a240c6b13269268a5c84a1f078986112b3788535a847e92e83a9a41cfd3fd0f9887b13c7f8ee82948ff5ae72d114a4b43b,
  0x2a32148a2948725cab0ab8ea25a3131fa818a692ec94e46494a1da48c91a252d625260a3ca942c65e3c9fe324b1a4cc49888a68a263627298d244669268a5b4f,
  0xb4382b1bcaf0d6428df8506f1ccba2950ad1b6a845c507509a2174838f6d730aa1478a14385d4b8a15590719e8388fc29655e712d61595e388de8388712b85a3,
  0xd0612c496a2a4da48a8a32a3184fa18512a514aab0a325cbe3e86125296a1e8e861a497c17d464b6927d1468ea254a46c52bed56d106f578b12c9a2558ab398f,
  0x623d8972cd242ead67
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 16 (p512 [
  0xe4fcd330a414d3338fb034e469bf482a945394a829bc2c54b2d8ea124b48fa951d14a5c9bcff878fb20a8ea3f0f12937a57094b40352b1ecff4d94e3ea962697,
  0x95ae25a4793ad75195634cff0ab7f89f1d42513206808654b60a2030355c7c4b60a0c6ff46d2d47e630f5381ca9ccf1bd0e7f1a68294134d67999fa5165a2267,
  0x87d2cff14661539e469a1e2e5072849b20aa77f843e63414243fd4f052e92930a43d1b33a9ca3378416671f3ed0944c828d729dfe8fc6d0f52a14588fb10527a,
  0xa0aa737a8c20e7fac51e67867c1c67b5d4643cff668b9174ab334a31bd0e7323667846c7369aadae2e60e40ccd34cab438ab5188fa8e83b4cab0dea3c3c2799e,
  0xcffa0c3c5394a19d414c61e558294556bb4c53c3e9635c33a5b2f14f1321e731d1ae538d343d138ec6c6788729e3e9f90129a9ca364063ed7252cf5288f1a6b5,
  0x4b5299790ed3425130969fa67d1c5c9b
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
private theorem m1_sub_7 : ClosedState 218 (0x6001002000800008000000000000000, 0x2000000000000000800000001ffe000280000400000000000000000) :=
  (br 62
   (chk 9 3 2 2 5 19 (p512 [
  0xd98af940e2e0f237c6c69a764e9ac4ba2e7e8637c92ccb1fe4ea6d2a2c4599fec9227051324ea0c1a53a97548d306f359969d2a6a7bfc4ea0c279a6379cd3f0f,
  0x372530431a1c5d214ca1f259a3c9b2bd06b10b14793d615199088d8b318cd258d448726c2cd3a429bc90979c4a25f265c4e9fecb1fe9b8184185f18c36fb1ac7,
  0x19324994183f58ea54544654afb2652f170de1c49b64a328e9321a4f931c7cbed193252e1f2fb464c941844bfc31a271f82aa44798e3e48da54a93f49b21d921,
  0x950562cd2b34dae06c529324ec6e3e46dfe9f0673587fa742a26b26e42a58283ba54890ee99648cb4bc0c1589e2947a1a4873288ca249925592274a5314af15f,
  0x29d8f90e6b8d71671f4491f4c98c15ea58f9327714a1a505294634e87344bfc1346325905454d61e4d5265fa1ab1f275361bca0a571f21e32264c931c971bdfe,
  0xd3325259592c6b2de31cb3a79052cd218db5caf20a57844c6c2b1ad671f1a60d
   ]) (by decide +kernel))
   (br 135
    (chk 9 4 3 2 5 22 (p512 [
  0xd25c9d4aaa43ecd326ee61e4399063572e59bec8aa3a8c9974f9d86acec13a6b54e7b5726e3e47d4f13d559522ad3da7d5c9b8d846e7aab2545ed73a9bee2e9f,
  0xa63e53afb8b89cc6c971940f27536951053786d4c8f94547b4d81cd3a4dbe5152cd060b38986697a0a9d4b846d32830f66f4290521d121f26f3243265a579b4f,
  0x6b1f647992484d3a992c9e5256f26af948492a5aa39218c9fa274f2cb0d54672ea3c4ca396f51e369dc7cc62751f34e06135359e51b1921fa631cc6b23d1927a,
  0x236274c5a59e4558f64cac44486b4ea1e9f172423ed137c86abed3b69a321413250290982d512f2d1842c4c996c644e66afd2a69e8c26b59837c6c4793acb166,
  0xc52e9eff4292f0b0c7eb23394753df33d28f534ec0c4b906359f23e53220562232a52046d3e512242f92cc409f2974e87ce9c3698a3d11963d02730da894294b,
  0xaa949d4484e8f6b314ac52371f32da246c4781f1325b1f09925c6f21eaed5132c514746e262cc6b4ee3e9d7c98c33a3e52d3b3171f528408c52a9a65119ca7d4,
  0x6a7da756609ba9a9462b44b32c4528a2629321751d599a28528e44c924ed2e9d7c8898a227464b544c93a51a9be5024f1473d84f25c418de9c92f214e9620c28,
  0xab89a425d416733512d534ba3c8831e4c930c6512295193f56214b0cd56850559021ab2cfb21906298de9d324b14b90eb3058d1c87a7a2629458a5c87135a38,
  0x3c9628984ebed1335a0462855e1e9e51e3ed10ab408c219cc9184ba1ee0a484d120432ce4348ca7c9353e5f682906854e8f9484c0a9b571aa64bec35467428c2,
  0x21c7913262c4c3ca0c6b10e
    ]) (by decide +kernel))
    (br 139
     (chk 8 3 2 2 5 17 (p512 [
  0x63512522754db790b2f7e8a95443890a1b304b3908a98abee961aa4287afb5193562e063eca9464d523e52946588fb305319a895274515489d8cc847da14f697,
  0x891514b4b15f7dc8452ac636325192c55e8304f4ad5627a7ea2b47485f62acfb8989d3449510a979aa215132cd1eab18f564a5b79825996fa686165a92d25411,
  0x323681cd512c925694956979923ec9aa3a64d74a99684e92b5d8492d1f6ab90858aad218192d3f498912c940d461fa64a42fb57c640da9d225aa3ed153f50a5,
  0x22515428734543e4074e94a1212e90f7d5a50a8a8f258bee36274fd81aac599f25888118d2a5484ab0480a825292b150a29ecc452a63254c828bec6b2ad0e1cd,
  0x12a9a912a5092c504fa59fa9d12a25552589153f50a6293a4d4893154a2549d2c4871ed5e65035a964f3f53a5451224238a629d
     ]) (by decide +kernel))
     (br 143
      (chk 8 5 3 3 5 17 (p512 [
  0xa26b572af0510682c64c957aa48db0e274f2484d5699152a292b4c60636aea4281c155613a7f885559363cc14d34190527b03a08331ac486a2778c91546df69f,
  0x90d4d2b55947412a651c144167a97147194ec0c269f68e8c525495bf4378ca9d29e9cb263681840cd503324819479320690d453b8c8a340c1d089abbe5254ee0,
  0x6492d82c6d157c95120a8abe49534e5625afb54496c6449496d390abc80936478c94149aa0a649faa50a2854c8464ba82a951225ca55892b26ca0c05194a9010,
  0xada9ac6c974ee564651512b80dbd87c78a52c464a644c9b4ee95135414c53f47ec650a3e62a20aab0ad151850625b134f5212431932487232959cacc46e723ec,
  0x156415a6414c75318a529dc69a0a429013fea29dcac809469712d82a268a905354609634d20a96a729d8dbe4968529823cc14fb908829931b7c8f98a89c
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 16 (p512 [
  0xe46d562cd2e25d1e46c4b88ad1df652cd6c718a25ea2a92a2a30c72a5f64551e957fc4c929511922b8d89d3d88dbec98a7482962a90651e5f69513a52cadfeaf,
  0xa8cad4a6a90ac7082c6eb665a5625df67712e7d98c8daa240cc72e8c7358a51a4633c9b4276968ea36464c9819a281065326368188ccb48cc050395a54beff0d,
  0x2a4c727477535f77d01dad8c91124fbec8f2e9033c87940e9e53cfb5188523d63518d9033443ec798da3b2f0f28ecf454a3aa31fa52a5ab11629494b21958114,
  0xe4a90dbc495214658f5f0838da0669a334fa3b5c3b91922a8edf490d458e3f5151568ec0ca3a7951659217d95b35cfb1f6952068a9e496ac4a79036491529506,
  0xd4d1a71592cac649a640ca8c1430c64379ec54c9e4b8d896c1469a0b1b14658a0a94c6437abea5a5a8ca4b159589da071b0560d8967d9030be9dcae2a2cc8aca,
  0x73b10952884c151959a63250da4fa3a466a642a43151497e956829030ef7d0ef514ee36233312c469a4b4d8e88934cab8ad3c32662a68a5564d39d90948490dd,
  0x9727435c244b847039fa848d332663510f
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_8 : ClosedState 218 (0x6001002000000008000000000000000, 0x2000000000000000800000001ffe000280800400000000000000000) :=
  (br 139
   (br 65
    (chk 7 4 2 1 4 15 (p512 [
  0xaa329d63a3c4d5664d5520f31b528b33fcc555890c6cc5254af5a8c78ca7c628a91d4a5b155e166474fc3c529fa27e5a3ee1e058d45474d5f65d3252b59a1697,
  0x554a0f29d62962af11b2d52a4ea32d7264628b15492a115529525ac6c9d465ae4558e2d541465fe8b1ae294b109655916ff8d8791855e29566045accbab12bc9,
  0x2c4f910a969527d94f8cacc324ba0ba60becea9513a12aa94
    ]) (by decide +kernel))
    (br 75
     (chk 7 3 2 2 6 12 (p512 [
  0x57f8ab1492556255bee1e8f282b1b3621889cfdf6958d522a928fb4a90a3ecabd397451d357da33652f963478ab16cbfb1647956fb8790b1570311c7743d3eb3,
  0x7ea42254899fbec0f2c19dd1f7d9fa81bfc14cc77da7c294be55c3c294fd1c5f62c4a
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 20 (p512 [
  0x28fb7f9f47c943465027fa553eb513150da24842f9e45a90e9524a4aaa4194b52a64a4aa747d9416690e14a59d0ca93ee92c5579432924a88dc949559d3d3f0f,
  0xb12655251a86d74a828cba36a048189e2594b16cfb40a74449ccd62169514b8e8da8122c3fd4d40d02455327cb141ed1b7da9645acd1e2025994a6b1c43993a6,
  0x34789692157bed0327d2b190e22049d59840a2427b034eacc17566449468b6b8449024593a59b5d0e1013fc8921451a754a58b5cc50a3275ae873e929166458,
  0x5787948497a9eab4ea066b90e40d3e15255a2c8527c27d4681a758a21c969942c54ac93e8a9484a793e17d8aab25a52b25124c464a941e4be64accab06157b15,
  0x7256b396a828b21454a1c57a64fa21cd71f63c8c6b31354c551638c728c656b98aa544845a947c9ae4090a4c9fec52cc0d9f62c5aec729e286b16b9fe9547b24,
  0x23fc57cb4d13ecb347aac338ca2bd52438968d6548e28b2158a27a5d53ca78bafb0a94d65a1752d9e8872948b36b5d2a262152a31b4874ab5d3217452962548d,
  0x352fa276553c7e8be90bec89cb53a4395e7f8ee0f91b45b629dc4eacc3ed8a599ad3e2a5032148b52c42a07412827d952d110a819a29f3142fabc5289f62bfd1,
  0xff8a9a227a7c294f94a912589024292d23651902d7162205a2a547881438969fa9aa7454a2487092b18b60ea6295135a791285598a54a44094ac52c55e6512f1,
  0x2bc51d3559a5459871588a7accc53fd9a23c9e9d0b16b95ea3061454895998aa516652859a04
     ]) (by decide +kernel))
    )
   )
   (br 135
    (chk 8 3 2 2 5 15 (p512 [
  0x19038faac3ed432fa06ff4d8d132c5586a419638f84389accac94a7fdec9fa424e9aa9a865acc9b7c9433ed1f688909eccb2cd2a3444b1ecc61977381d1d1e97,
  0xf6b306f10c89a3ea1cf4fb5993e2fa25564c45b1ecab7f8bf8bfe2df6308b6b328e05d96688b358a7489bfd2a09e13163032cc52afe1bd676f09d2152544d668,
  0x1f0cf21579668f0892a56605ea91477da866585297eded132e2f9065bc7ddfc36205472dacc899671f4e86a8d4fb27c8f8be16efe50c590671347e7a2c7474bd,
  0xe8e9d2655e6704a93a815896a090c6cd54a8f6b357a1c0f255d3d964d94f1367110269a54c18ab15630a063f7743a7c81890cc52d588ab40c9b14ab12d4ce44d,
  0xbe31b2c02e19aee898069d11d6655cff2041e99b42e9e216b332
    ]) (by decide +kernel))
    (br 75
     (chk 9 4 2 1 4 17 (p512 [
  0xe14a54cfd473fe863fc9925aa533ca33e83b8d116268952519dc89414b57f91f3f4d83d82f3f658fb0fa3790a9ea125b2fe3b85b2ad822331542cbc8f59a3f13,
  0xd9197d882cac9595697a871d14a0f75b81c7cada3e95beda227f4347c8e952a8cac518f21625ad74e247d2b1a6754a80f354bf034dbfc5496251d2f2759e4fdf,
  0x34e5b6bcec6bc2e8e32c2a5024e8cb12e3a2c4b547b5e7f030de3d899152909fb2940882a33031064db4d3a4ac2d53b0334ce71f1626395247d2a2d88fa56953,
  0x82f90cb4a3aa18ae164150950cb6b3638a1c251d20a8e9fa84b1c84a4a8ad147d9a6829153f54a64ca5af3f21668b566799622a2b8cf464d794cac23c4ad1e7b,
  0x4a36893e65895a944b1dc8ea2a10ac12c4ee0692db550b14c3c8d25d2381a4352daad3b42e865ee56b363cbc3b818ac5f23ec47963056884aa3d962132b21282,
  0x1154245996a4a5215162b6f26a8c9a663b3c2c5191e58ea58fb34d4b096ac48763a9715b7c2c518fb41482ac
     ]) (by decide +kernel))
     (br 67
      (chk 8 3 1 1 5 16 (p512 [
  0x735e6a34d5720254a863ed419fb5cc72ad029f1f65a9524f890a0a7dcbd136598aaf1755460646d03162549853d2d882c2c9b116327371b3782e9f6b3579571f,
  0x25f6c71ae8184ab1df623697a54a36484ab1c4ead4c935c6740ac44bd926893a2964c8c31b464a303e40e9e9fad4454898dbedaea9166ab1215a966559f6638c,
  0x4e9164cad44da8c458cf23285a749b141205a73f8186f1922d46f8d91b40a55662330351b5c50d1940d923
      ]) (by decide +kernel))
      (br 143
       (chk 8 3 2 2 4 18 (p512 [
  0x557a3c558ab1adfe26b011c4954f4a928c4fd155a9524a566570a3829036993d2da748a946549cc90a7a51a04254836089d59d044d642519354192938c65ae9f,
  0x557715d15518c12953b4551641459c6cd356c5a8a544a6cb6243052a4f9455073f25264a262cca91522956689264953babc629a23449557c7940cd33b841acc9,
  0x838dac4399024e95340cf611cd3314af9a75b16a34e0a8aa5656202d145495c847fa56add5cafc0d3648519415159d8854e47fa547720636a309581a0a40d6a2,
  0x909433da2c2760a20b8726a838dacca29419e88196630c148114b29116999092117cb32075b9589b42c2646182a5240c84265172b4aad41c5928caa44a9365a8,
  0x3252a90ce51941481a24649031860a3fd1b4a88da070510719
       ]) (by decide +kernel))
       (br 59
        (chk 8 3 2 2 4 16 (p512 [
  0xaca4979034adaf25648d140c214d144b1caf5589b1014d8324fb4b45b5c7da7c28cd5a5a2a55a246792b46d0b6ba54409fec53c832abc5793eff18285b5d06a5,
  0x898e3e51e22c656786b4f92f0ca41bfd4757a54344ff35d1e0749b4a8b36795e0ba5890ab325497bfc732024aa3c638c71cc8f9592d8592b192a23fcc72f8b14,
  0x3c26d9e578d133cff4147fb24fab116227d5635d46850ff2bd82628d75986893ec555a24c70da4498a32c834f8b1146c920d216b98ea92361b49920c89549025,
  0x2ac9b4f8afa39aeff3
        ]) (by decide +kernel))
        (br 163
         (chk 8 4 2 2 4 21 (p512 [
  0x94065a54543a084a532d72368aa5aa18d733e56a52bda626c7fa56832d44e96a96ac6322bcc755c844d99e11514192cfd66c77d84656641b1c8f558a933d6b13,
  0x5a8a9a72b1a2212fb3f5af1b9f91531d5f251665a8d75295615c474a847b1ca92565e21697a12b30a92cdae9792fa4c6ca5abc95a9667c0d631919e54897c24f,
  0xb34a94b2067d4b4fd588b3578504814a87d58b5c2cd2a54956c718eaf8aca45a9a6cf12f9e8b12cdf653d560f25ab5ccf699150b5a59a67ddbc7ed3e3631c45a,
  0x4f99eb0450d1e4dac48088595269a7e9563cb5ae7f86d1f48d9ff2d18ecd9c866c2c64a5a69b5cff9889eb1e5e31d5619ac757c547f98e4bea23ec40a9440ad4,
  0x1a32d13d6492d699f69513f5995653e5ec70d320cc94a852c0cf95a92f599568f12f59abc639531ff493e65ab1064a96fb85842
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 17 (p512 [
  0x2a3c56d051e4a0ad452ca23ec560617c3055182a9652e424856a5128c92a421a2a5454c19c9f6362746399b5dd4d8da52a513e45a06b528651a0656d72bda73f,
  0xc905119d39829fab30a547936b1418fb554c510b515a977564c90ca8555d39292ff19303192fd0c238b14fa324fb1f664ac45ac847d9929554c6dae2368ea429,
  0x81ad4831438288b5aa77210a95a9923ec82a94c995c946485a9f74b94a8a504a5abec9819294c5fe41c546487931c9527df6304b12cc3ed4a589469613e4ac14,
  0x48bbf8275fafb41535a79bc57df63ecb1185214a912a91f63796216237bed054a89d1bd52830fd426368588da7626152fb2cc52a3e0ad1638c12cca51fe20541,
  0x258a0a7fa1743a7b5c2cd053ed9e2f95f1352542485a54a089d3c9920c3134866a196a257c6490a4494b7f22a8f85bec6494a296a23066b05256899f62550527,
  0x583da943dac4bbdbe3634cb510569cac81c6e168f09520a9d818952c5054f47ed4c6496b038d89529485c1481ad656b310585a5a8e8c934c8ebf52d9dcd469a3,
  0xa21e435a7e3a14b014084a8ca5aa947da2552a30b58d94633c4707c8292a6f22ad39589d34d1b8592b1929520d528b0f2458f62d4d33f46394a40c645a963159,
  0x7dca4a9ce460cb42fcd6de1d55113ebbc6c3cb1c225524f8909d52aa30cb8ca362d4c9b78de8b959152b32b10646d0b4acba42a94a91a61ad3e57c95818b1295,
  0xa6b4f19e9ea5466a2e0a0f607d2ac9478ab11666a8282acc8f286d368840a3a890fb95a7c416268b7fb1c40d534d95b4f8be20d161074b1314f5375b65eee3ec,
  0x166fb13e2fbfc929124288aabf3d53d2a54832a748b01fbfa9f530b19692d2054b3d558a54d452
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_9 : ClosedState 218 (0x400000006001002000000000000000000000000, 0x2000000000000000800000001ffe000280000408000000000000000) :=
  (br 139
   (br 150
    (chk 8 5 3 3 4 17 (p512 [
  0x8d2cd1a6951b496952e2644e422054f3454b485139faa43c8773ed131ec895089747ca142d5643ccb27c4a9964fc2d665349962913545895352910268d2552cd,
  0x58adaf6c73fd618c8a8d351356e560af7da9cd78f897284fb29b2b4653f4f95b44d4d18259d4559a7d7435ca73f65e0dd5e133594f9292855115143d4a7ecbca,
  0xd5464b7abeb628d7158d2f12f35eb76f608ff08fb8c669a294b330a59e24a89ae59ab76fa794f9fd2cb78ab1fe89a5e3ea595b304305454a93a52a5e332127ea,
  0x51a945294f50a1e612821ce9287cbd130a0c7d2b5a5a53ed934a90f4cd6f23cb1a8299c7c1f749c9ac3199785794b3f898c1142c93547529546971327e8fd314,
  0x9d5a464b04
    ]) (by decide +kernel))
    (br 159
     (chk 8 4 2 1 4 13 (p512 [
  0x16999f6a12ccc64bd8aa54793d5647ed04aca9751a7c3c52d41b78a92940ed5e6bade6d099579af3d6591b40c66c956d5351211ec728caf15f4115f0f40e9ec9,
  0xcd04458cb3ed5e25c92beca190b4f92eb30b3638fb4fa943ee8665abc6593a25c9f598975291b57a0cbe166c7bf89d121a1a8541133486867dabca3acc4c6162,
  0x35c9f51c53d66529fe294652cd0b4796d4fb1ca8879908c78da8c948cd2a479908cd8dabc4a6ca6593e2864297132b0946909aa5
     ]) (by decide +kernel))
     (br 100
      (chk 7 5 3 3 4 15 (p512 [
  0x883192c77aea54894b9b4285fa1166718250d441e58e6b996269664486b3698d4a46c713052a142c71fad7428892958b3d14f4a8a906e3590b312cc31a2542cd,
  0x4d0651a942958e39996850cb2854a42a5cada627d8992244c94b2f3c85790a99314a94394f4bcaf89822556712a429e0645a9699a1f5d4a852952cb284851cc3,
  0xa12b665acc31e964bd1e4
      ]) (by decide +kernel))
      (chk 9 4 3 2 5 18 (p512 [
  0x6a192881a48958cd34485f6236fb40d63978cb3ee8f31538fb17da8a15030cb3167a68d2ab1cc49e93d27a852750e3f49d4ab0435662cd15d50a928cd369f0f,
  0x8548542485494f5477d92147632a5212989434954940885a127d98aa1528a58cd351e1968cd2d4718e578994752e544659f6634654b6911b464cb59b04659f61,
  0x1ad4752bec659f618e5797c3652d1b858d650d3eb341866d0cfb216a39034caaca595e184812ac99a3ade4facc55972238c62ae62264256166359a5c256d25a5,
  0x28662ccd5e2ac5cb2cafbec2635d214be42d2e4f50b2ac6b6596359d0c859f71b0cd2be97a1ccd3e11caf3fc484be9f15e7f93f732677f27a988a94c91956502,
  0x24aa5c438a38a4c2ede55d9d7f4ba2566534954c49930485acc3c9729d0c17ea948e93b19332a8aa5961f73130445859a5c8b2fc2c17a16a58cb22c8725d6747,
  0xbbec27633090f2a094b47ca58cc855e3042755e90c666614e792541fa3c9f15f53abe368309d5452e5242a64a4aa866210262aac4ba969a21c45d0c68adabfa9,
  0x5ca14e99356d6914232ca7ad8a735d1f60a766614e6bbfd4f81943063c9561ada05311029894aa30f2b990c64909f61664b93efb4251912a949aa8ec858e0a5a,
  0x18d0a66952becc41495b4e9a210aa52ce52132712a662a18d951167411669894aa11574be966391e4fa3e970994c54271252a990bec52a62609424bd130e25ca,
  0x31d661669f608c15787728cb94bc2c59b14315328ecc4a7897a3ea727d2e4f55725f4ba692952894932b3142972955e294b09e5252d2a69663cca44fa9a44d44,
  0x15b142c111e4facc
      ]) (by decide +kernel))
     )
    )
   )
   (br 159
    (br 150
     (chk 7 4 3 2 5 18 (p512 [
  0xea319e7f94118238a24504ff578633f4ff528a098c8f599a33963c4c27c565054855f578f9291f6899dd8e43e8e44dfe6baa4ad9f631e1e43dfe584d156e274f,
  0x5652f484668f94e463a9665ca61631cfb43e425bdae4e5218ed0ca392e6b866c2d05133584cd4850554c89aba8ea113ec55789735c894e54b1f0af0d74fc163
     ]) (by decide +kernel))
     (br 100
      (chk 7 3 2 2 5 13 (p512 [
  0x6c7139878d525ec7928d747e52282c75151f89a5c18e6d47d9a3a98a415f2134fd2264592f0f29f1f529391830f4c8a1294c5448830c59cc7d2f43d5249596af,
  0xb2c6d0920a53636849b48f88d9368b59cf46693d3ec7ea7b5b8dada56d4335d2f20c6bcce4a19423d432f12559a0e2
      ]) (by decide +kernel))
      (chk 9 7 4 4 5 18 (p512 [
  0x51a49519e639fb1335c879fab7cbc8eae4a30b332e1e5bdfa69abd03928b31aa9710f40d664b8d5414815cb3c6a92e2ce4256e66af1aa579259cd1c82b5e3f41,
  0xfa81a0b1b0fd8d94f27e0b1f16d7f9f281a431d5288ebfd1f484a33e47ebed5246c9712e9b59b5c4bd3a2a7213f5472f651e428ec3d058990b34e9e42e6219cd,
  0x5499a4b93f052164bb4c89a162375725e1e0c76782acc99899a0d5b226add9d0ec55786ab3caf07125e1ea911b87887aa6d339a3c7c40a3a47d2182833ade52d,
  0xcc787c843ee42ff2cf1d4bc4c4585b5b4fbb386aa8620d52574b9131aa4b88b5994b0f1dca99721dc973ed3e4ce9f052424fa863bb4d9e21c54d1bab92e32bec,
  0xb415424aa0c3295e35a167f983878b321d4f8291d51aa58e2726693957c6c5991f4b09bb3aa4cb2ce2136d639fefba390f31c33ec2b790f5f4f963c946385c95,
  0xbd67599970f8e93394d3c43d8328d9e3ec82b3cee2e50543c5093a5c88f1dd0b529b43e5f67e8c65be0a8590543d66af1422851647c74415725789db3c579fef,
  0xd117b1e3697890c3d9e11e7fc6e8e85b4c56e0a255712cf4b3361e416662630f0814ce1ec7929fe9490531e1631c24a79286629c94b32e430f8ed0c63a6618e0,
  0xc78ecf41e4975fd968d867c3c17aaf1b4a463c2d477dcc435a6658487a0b2f4ed336788121298c6c2b6a17da0a94acd8e2e4cf32cb08b0a630f42542fba3c940,
  0x2bea38aec73fc65d5187ab68d9655849925d9b2142c84a8e4250f598cd99a6ac3e42296fb9484bb2c
      ]) (by decide +kernel))
     )
    )
    (br 150
     (br 102
      (chk 7 3 2 2 4 12 (p512 [
  0x430b4155ecfabc7c44d216384baaf0f47e9a11318d5ea126d9f2f11b43e9a6799662bfc8585595ea9d0d4f29e7cb1d49878a0aa2af8f857c3d9e5449733dff47,
  0x18e33d0c67885d0d4f63dbd33067d0ede99a5cb1859d6d6d18b050f95792f0f027d
      ]) (by decide +kernel))
      (br 163
       (chk 7 4 2 2 4 13 (p512 [
  0xb42d664055229b712575156cf92b7398d91994d2c2a6c68d8ff2a6e6aa8ff33cf96b9531564dc3d094ed334be862e2a0c24b8c7cf94ed1bad9733fd2f56d9721,
  0x723687a9cb790f46d2aa50a135e3287b1ca0aaaa4a722a6af3145d12e9d8ca3e8d94346edeb31925c4d143aa2256b6a91f62bdfe305711f66bd355b6392f4ecf,
  0xd
       ]) (by decide +kernel))
       (br 167
        (chk 6 4 2 2 4 12 (p512 [
  0x25e4f91af51ae8a8d5d530519333e5e19ea34bdff1d0cf4bd8f130c70ab52aa6027d8adc069656d4b89c648294d3995e4cc54e770544d8e5acfb544bfc16af0f,
  0x35d571164f8c1a996134ca5314c
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 17 (p512 [
  0x110f538ba3ed4ad12164d8fb23f9356eae992ae3448927d2e213194769644cadd84add4e72a109b25d4e47c556da8ec66ae2cca763a74a68e628d4b4eb5d9f2f,
  0x7256ca78c8b7b1682d6e9235d577dc6c5297f3ed96a198f0f08f204a7528d346d0f36b169a5bd1f5844bc0425cd32091280d446aac3210f24b8e650d1f9098ec,
  0xd423ace57b5991d29d3ec72e25f6a2a08b7a42b344c59d0d8e65abeb62ae6b99301272405fe2cd5e53a94d50a35271629701af88f3ecb332c63a9d5f191ae3fe,
  0x4b15742d1b8f9053f499869c15099089f2cd3a2a31f2b3498d8b7c063a46c80a1333a9b5c84a16a488ea3349538b7ce4975ee2635e86354609dd532a621c549b,
  0x6a898f0f1565293a2760259a335b18f132a33b4b81c53a6abe4a514e57a7cb3224354997cc3cff54c8489a42afb26ab8d744c8161cbfa375f55cabe4d8246e9b,
  0x6a198e6b8f930454e3ea1a548fb54e23e4b09aaa13fd0f309430a0a9cafab9ae3e4ab5acfb4fc7c61f26ff2ae2bd3f5bae828b6d4a933538ab55e0250e331f28,
  0x9305067dbe2682b1d334bc3c8096f8d90523b6f44c256a76093b5d16f95a87396396f4749743c878d729cc2296ba43e7243d2f054f8d5294879ad82d3552ff2b,
  0x35d3a47d745594a4ea5c5293aa94fc151311b8991f3ece64cd5e2da875854923e6584fc7ccb4ea765463705ab829d6f89ced6357c67d0d33638b9ac31f13a9da,
  0x438a3678b6d5d5f0b157a9957b0825a9cd70794ab0441b0ea5b78c12946ba752e284a75482652a52a9c87236479842cd3a9714ea9448a321c2698a5291e6112a,
  0x2a36f236
        ]) (by decide +kernel))
       )
      )
     )
     (br 102
      (chk 8 3 2 2 5 17 (p512 [
  0x6650a255e1670f4159e87ab90f16642e1e62956afa38abc85330fb4e91e2cc9f55c3c95b3d2f1f1f687854c150f4491f2431343c4e91235552a14b91343d9eff,
  0x64225424db26632f25e878bfa9a98c3ccf92d3c20a89a82a1266c55790f32409950a557f879923910f90db426e1e85d050e121829fa5992aaf073b68b3254a11,
  0x46d92a998c3c4e542b08c924a8791ea1a858e089a36b34ad42c9416b6274959f643cc713a6ac2d6651a849b6794d10f0524b0f548aa9970f21f4115e4f95267a,
  0xe429755885acc0e9563dc94c29f2284e3213155e226f95254d28e0f5057cc8533097274af59a9b251969f548a11671b15e6654b51d5681c94494cb51d216a932,
  0xa3a16284950da9b9090b16d039289d485714b84a93ab33e52124292a7c8f0d1b4a9a26
      ]) (by decide +kernel))
      (br 87
       (chk 9 3 2 2 6 19 (p512 [
  0x2f67538950e2a92cc97448cf3eca714e4bace724fc7d3a3ec299824aa9cb31f6698fbad90f3ed4347e62a115b69d067a2753d4c5432267914ed31a699d063b21,
  0xb34ca563ea91a6549416a941414a13052a43d09988a9d9cfb2634309733e1e51dff130e656ca57fc6c7fccc5396618f094051bad91e1e4a198cbc2b92e46cfb1,
  0x40a750e13aa1828fb4a90f46469a550521e7ed35317f9132667eb1c87a3643dfb4d0c743cc65e43cfb23685a332f18a1c4994ec14a3a9e448898dc4c5096f388,
  0x1f27f93f6f3992b13b65216b28fbabd656fa5945314a520a4392a6d1f2c0ae252966494b4a8b615c6da9d1595462669c76731b1fa92a3207a559b4551d44c8ea,
  0xe9f879014643199287be42acee4b8b645a7c4146315f25cd382a329595a9c55ab61dd3ec599c7c5389f7fa3a64850ab27f8ec565553563ef911f3b90e55d8a9f,
  0x31666595785a670f31d3f2f087c4cfb21e8ea9d8e34d0f4f9134bc9527e32ff27a9794e565137d939648fb2ac630e75318a8b1aa53aa64bacc59854df76d4950,
  0x53b3c95194cd3f0f1573f4aca86197554e5aac48fb52ea633d3b0f5bd6644d1d0e6b7a86574cf4c47b5386159c241cebb0f52c8e91387ce58e29e6634cfd20b3,
  0x9a98885975667c892994f94c8ab1671d4642e8ab92a8e8cc4d055295d4c453acd8a28238a62c73e42ea3a43a0a7cce459a5c734e89d4c5253e47d94ed34a93d1,
  0x4251319e53a
       ]) (by decide +kernel))
       (br 141
        (br 79
         (chk 8 5 2 2 4 14 (p512 [
  0xca68a798ab6858c7af88f9095267a3053a34cd721c7633dbc4eaa60a2745b878d743c2f2cd1f61c6bcc5f72f085b8a0643c62966d540c38a624099c44aa53b19,
  0x8433cf49d829f63ec83539490a1316a33d27521475122a30548549608b4b5cfb98bfc29d0b428b65bd392a4354a94ee62529cc2d916878f85994b677d8a763c3,
  0x155484296a290c1461eb254894a55fa215511534ed59a8cf45ca744eaa60a14a732a4fd7da9c28d696b8d12
         ]) (by decide +kernel))
         (br 67
          (chk 7 3 2 2 3 13 (p512 [
  0xafd12f47dae8798e43c8f1ae879cd0a2cc87b1daa62cf48994e699af1d1ae8198e31cd714f1f6083d94681c7cc77c8464fb39c7cc735c2a54e4aa1e63cbe629d,
  0x3263e8798ec131463ae447e1e97a0aa9063509722cd8a29cc72e52a5d0a929e1e2151e47c3daa4e6306c
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 20 (p512 [
  0x936740eb31f21e8f95947e632f538ab15caca424acbc90d1dae052e051244cfb9ca970f206257314ceb289cbd8e6ad3b1ccd3166b3956518971f25eb4b5ede8f,
  0x5942a063fd0fa597d34d19284c954a9c42864a7b2b35c9556d0b44903b2b1e632f2b22b8c2d368e44c074ec7334cfb12a81bfc4e6ce147214153a7e87c8d39c9,
  0x1f598a3414aaade3d9837d0d395d2cb314b555a25f54b599528cd35ae216898ef67192426be82a325e6975b10a4591944949466734d638275f664a32a92af4b1,
  0xa69133fe3a28455ad24669afb12a4cd46274fb55cac44acb3114da38a6aca95565217dc3d8f5f30e6aa265551952c689527ec7eb68795b464fb20a8cc7d0fa69,
  0xe51a1eff1a6aba767fd1d4f6f2263463e7f84f4155207dc3ece95c7cff4c52a4e5054c5664c51f294b33fdfa13c4291f69a54791f28c9fe879665d256bd9fefd,
  0xb10636a9a9ed1c45c2d8e4650529e3eb314615e0a34c59a0c44a72909be3ea3855acc5725618d36419661062a5f26090534c7918d12734e4a337c7c4a95266cc,
  0x254dea9b4eb28cc0c90890a55ab9314d3693aa91f2830f213b0f4a854606548922a61e6f698d351a2436a321464ad9d034ece54f1f2762269d4f68e2a6c388d3,
  0x5babcc428e51df6a14c5565c94b484a93e450a629e93d90a543e48311a760469dbe4cf1353c3c5595230254d65122b29d9c93d3f49d147484ff1d9aa953e4378,
  0x22e8e4cd472ad8222559306b6c70fba992b52d4a60a32242b4c653d3068ea71524aa96aba66a389520c89266a307641a2d8e4649ca9654a336753d344e983699,
  0xce8292aa5266a316952aa4
          ]) (by decide +kernel))
         )
        )
        (br 144
         (br 142
          (chk 6 3 2 1 3 11 (p512 [
  0x1ab672a4a9a7b3b2aa5b54259d36479319ed0c4ba76548cf4dacc52d534e626a7097a5a86cb0a54bdfe87b4c4f4c2d2e1e999af41
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 20 (p512 [
  0xe2ccc729c65a3f57182989f2710f94bade53a6c879318fb4e8e34c87cc55b3edfe227472a67ca3e266f955ab76f18e34d56add0c558d347e1ead8ab89b56833d,
  0x7114e9b2a52f0f1674b94f1f28c4badaa3a3eff89a74359362555d25d4b55844d8e6b528a1539572c660d2d55c98a119ca72aad598854d567da76a1c3d138f9a,
  0xacc0dc798fbe61e810a787a3281903678a751b548ca3e33ca74bc8fcceb66091f6aa62ff5084384290d4e1667cd2c60acb3910a52a258e11252b1d52458fb172,
  0xc149018ca554e255af1f0d729cab8fbfe660e26d5f48f87a8090e6996651be4a388fdb61e2cc9b3ecd747e0a47e52750b33e4cf3ee3e079848da80d6e5e23ec2,
  0xf8f855d0d19ae97341a38fb09731eb72f1a656cab3ed2e5194f1f2321a75b8f95687d1c879f68caaf317f82cf43829a650cc7404d7adb272f13681882906559e,
  0x107da9eae9d8fb208d340ebe34ca74ca8e3e50d1f07c4b1c4b926ca1a02d3031acc752961e8188fa0c57a9973190e632d433c90e2630f40e5e56e3f5521e8190,
  0x665e35cab2e4ab88cdb44de1d4e6b84ccd8a7879a63ecd721f394b9ec1727dd5d2e25d9e0f244b3cc10e68195c4ba7656cc169d7c6d539056ba5454eaa356333,
  0x55867d9d2e952cf4b31e861969764cfb18e51d6cc111952cc459cfb50d9e1aebe8c70ad2cd3ad97d232d598d7c1495b2bb6f5860a5b6826d26234d9e6b95b82a,
  0x47c144c9312e47c9654a47cfb4150f4a9e42e52e608339af53585a643c87917535bd0a1614ccc5053055b4aa84254b96093226cd350d048c9533ecb3d456fa58,
  0x43cd30d587a26a930447d4a5483130438a1495559a91649b
          ]) (by decide +kernel))
         )
         (br 137
          (chk 8 3 1 1 5 16 (p512 [
  0xd1028ec661e172cf2a482af687b1e5e0431e4c12ad8f0f7f94750e3e970c72771d4654708ea158e1825710d2f8518ef9879099785cafb478fa2c55a127fa96a3,
  0x7ca74a554c7452e8e408d252a3b190b3b49f28f87853855a9c838ec3dfe16c82dbd0f97b1cb794351c52aba9ed444a99e59a7431d8227751528992ac63b053b1,
  0x21c1ed3a478a1314278fd3150a21582b32f6f9166a9538b34399c8c89510268acc5592aa51414e53a52835a9c87318
          ]) (by decide +kernel))
          (br 142
           (chk 8 4 3 2 4 14 (p512 [
  0xc94f53885c7d670f266d3035582a8accb3a9e1f4b4391f2feaba07314cc8f99399a1f510cb8790f35d2b0ffb7c7d33699e9191a6202d38fa3333256a7bf54741,
  0x55936a732ea2f910229eb33cd244c94f6a96755cd55597f63cc61f3d23e27c9ea9e8fccdfe859313fd1f4be32a31fa40666286a7aa2b329e1e35c26c813554f5,
  0x87a6d4bc9a0252d494e519ad94332c8194b4c9aa87b4d199895b207494cd39464a19970f2a240d0f69a333160cbc95a7664d318f8b4bfe6632ca51696080e31f,
  0x8599f4353c9759898d3d4f0f34c13e5c99f1f1728f07b26e3ea714f85a86b38790346454460b54c5598c747c3e968710fa8a728c8
           ]) (by decide +kernel))
           (br 158
            (chk 7 3 2 1 5 14 (p512 [
  0x964c43d054e982f94968220d3340ca694d43d3bb78819476f355f2a72e443d03a6ad325a885a53f0f53d937e84fa7657556d50a7295a687c0e631f0b0c163f29,
  0x65a55a2504a5aad0350da4a894a5bca59f66ad45434d161a6abb4787a9f250b492ea787a6615753c3d334f81567353aff0f6889d43cc926d823049d2ce879749,
  0xad8a4b45512a2345a664d7cfb978fb4cd4b2a2136
            ]) (by decide +kernel))
            (br 151
             (chk 8 4 3 2 5 13 (p512 [
  0x90f4ce3269b3c508a0c3d094c83ca654a81cc53a205055248499e87bf41c90969a1ea09b450e1e81a9e3f6b667acc6b96623cb367a74a88d5aca8264cc58f25,
  0x53b0f1a641666818a4d9d47878a921e3ed0f5b54a82a8482852d453150d75413695b47c85a3f6f16667a0281a1f5319eb97e8a5a66d71414152e43c6d4cd035,
  0xd728c7f9459894567854c155fc58d385c0ca893aa08c92a280c16b73314a4f94b18ea5d7cc50609ad4e6b9395753e31d53334ec6451e862946a94acf19659b
             ]) (by decide +kernel))
             (chk 9 5 2 2 4 16 (p512 [
  0x6c4a91654a8501829f71f28e8fca46aa0a26654c163e5046987853d2ca940c650e57c5b2ac6985f52aa782cccfd2836729e8f9569d84060b1f99c650942d469d,
  0xd126566528999894b4c6330f0e66989f2cd034b85c99e970731ed0282a9d2b1f15912f333f63e4c61eff3c90b136284817dc3d0519e87d3c81855d64a92e61e2,
  0xc48f71f12e67c946b92587d847f8a725cb392f335163e84a1ec104493e978fc048fa9e2e4b33d9564ccff426fa12e35cf647c0cc74e50923f0f3aa860a52c5a4,
  0x87854c3dfe285531417daa7678f91f23f3342453939b3c3df242ccf3fd1f23f599492543c87854b38ab85a1231af94961ea11f6358c6a59828096655a5319408,
  0x32a48b1e50e9f1127e8b1d0d16978790551c41597818cf35e671f12b090d5106d2a0a0a29b052624ca0a9ca829550c3e4a6d2061348f28260b1b4b0e223d4325,
  0x795355ea34d101abace5a551a6ccc808a7b4d412bb058189cad35914180ad35d3f66695192304a982847c154199a1e3e848b951c2cc8f828ab23d2aa70d54a88,
  0xb4c952b3fe96a121640a57414a851e52409091a74329d332a284d1c87d3d0b2518210a3a92b0f2a2fbacc7d0e0a919285aaabe7dc7cff51bf4998d70a1d4d644,
  0xab98881294586b2a1929438c9094c519a5c3c284994c4a1a961e7f8989e5690d751ed30b0a56998efb424b09aa9c867a05692629992c3c98a168089984969948,
  0x2950b0ab57d82628ab508ff516569dc1492d2ca38516b229d57a89f3058fa97331ae8cacf0914e23df29c8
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
private theorem m1_sub_10 : ClosedState 218 (0x6001002000000000000000000000000, 0x2000000000000000c00000001ffe000280000408000000000000000) :=
  (br 140
   (br 142
    (br 75
     (chk 7 3 2 2 4 15 (p512 [
  0xf5c9fe63cff25b13508a32e4838f8c757418ae4cb2051e294b8b0aa6a044e8faa95054953c5c29e5e8f90f09d3c90f4b1fa4eac463a1e2c65a81df50240ed6b3,
  0x587f8f655a02a733c509af2d4ce5e17250c4e1ec71338f92b9783eb5d469f0a735dfe07b53cb4d763a66819334b4989469cc0e3e2c4c744e1ea913e87a6227d0,
  0x35c5ae822026a9dcab51c7d0f23e47d1640ac411c7b40cab9
     ]) (by decide +kernel))
     (chk 9 5 2 2 4 16 (p512 [
  0x8a034d4485a51f51b5c34d464060a9f20aaf1ae5aac54a0a1404de2032f43d02c70c740d02b5a9c4089e82abd6631cd309b41916b10ea8714e3a8e258a8e62a9,
  0x855093a47b1c9f2061bc9d23d0f63a9c15d0b1858e8b0611e9392b685ad74b2e90b22d0eaf59a048290622d5e4398e4bc8f93e57a0495bfc3147d40a0a4ad97a,
  0x58d354a294cb2e4851ae53a1c21ca36b863a075328d4e9d272ad946c2a7c5893e9b6090f1fe43d3321d8f4b2b699a933940c5791e5594a6082f2bd6aa34480de,
  0x968ff2acb517263ad67fc3c7f94aa6cb563491469788b9fe97a849bc7841abca30d3428fa4ea9c9b1469f055b1cd314280a5a879e65e8192d40c9b518c740d29,
  0x74acba2a298a2ca126ebb2f085a2c8963c4c3ea52b8a8c8aa510a13e4d842c11854a5f55320aff45e062d35142e1e5c47d4a5055a82961ec19c8c513e59a94b5,
  0xb4ccab22421e5d4595643d1ea16393343c99a730520262a8d3e31c35e3f0315d53d8f0f598af20c7f93e4c6170f1970331ec2a97338b845d74a70a763a5622ec,
  0xcf51a844590f9790e628ab51a250522dc422dfe9c8c75ae6620b1f43c5c8ab6b966abcac89947173a8558b926d16ff2ccc758d743fd1f28dae4e44da84ab3b90,
  0xff296b321eab0fab11feabcac3f4d77fb1c94aae87c5c8790f2077d3787b7f87fca539828b32622d47da5bfd622728191740d0a4c4
     ]) (by decide +kernel))
    )
    (br 139
     (br 75
      (chk 8 4 2 2 6 15 (p512 [
  0x9077312196a567ec954a1750a404174a37eb54c93e8074851c52a54a42d54e8fb4cc959f6a340e3e001a8712950d23d9f46392a81a4aa52143ed026aa7652a7,
  0x2d3318395a06ff147a693b0f5c899cbd21192af65858cb4b53f451cc9a5a3eb198d668f1f69699244847a047b51a4228450a047914d5893396e25214a83ca064,
  0x529d1aa5287728d2d4cc8395921898a9599f48190b224fd121abacd5e9994d274ff14a7fa84b34fc7c63a0647d2528dfa52d2f18e7fcad1f44e5a1feb13553a4,
  0x978cb28e66fd14a9894b51cb114b7f93f2b44d4214b4ad02a3b54b52c5662968996a4fa84b394cb4a5a422a57f409fe3fcb30c741588b95285ca9547172ff2ce,
  0x17d263472630329709129a59432e692d1d4a3fc9f429432bc9f494579ff294a8af
      ]) (by decide +kernel))
      (chk 9 3 2 2 6 17 (p512 [
  0x1946b38a360b25212929098358ad3651ae2ff2d5b61681ad3295286091281112a931c848c75291281a9c0fa96df5aa94a7eb6282c914690a8aaea7464cb66333,
  0x425994f5d0b329d630328d453ea4243c54ac529162b3a534710f42521b2a953a0ff51d3451962a996cc44850625ea114e9528d921f49d588af576ca3056728ca,
  0x31ca3a04955296729a592f2c47e8fa5a91f43d024a68eb30c5579664a98e6ba942554a89a244590e4f8d544a8d532d10faea0610b0f40ca35295351485588851,
  0x25660d1cff589039492b207254842a521a8b5497a9651a072952a741f6c7a1ea597852cbd8351d9251c7fa8e2a37756d93711fe97aa63fc9542d5e3fd474d12a,
  0xd4a6092a23d29598b329e5e20cff4bc9f508a70c0bed4e7328aa9578a55197d14a59ca606534a6d0427ca77da872f87941909f49594728f2559a3e909821e65e,
  0x7928a115b63847b1cd743d024facc4793e4592587a06a508f52a8d0a0817fa9f294bc5cb0281962c118e8795eb312fa688b40caf9495d40d3e51a4aa54abf435,
  0xf2ba52e86a08c981c951f4ac588a913e47a958e5ec9f23d4631c52a8d5b21cb32ea57906b1948af31c608c140a1c399529f0f628caf53a3e8f9794356ca75254,
  0x1571d56331f4b2145754b529930
      ]) (by decide +kernel))
     )
     (br 144
      (chk 8 5 2 2 4 14 (p512 [
  0x7a1e42a1c40d4b678fa40c4dd76834709b929ae2cc951c5f6166675ca5cb39ae7f8a582aa5629d13a32dfe89867cbc97bfcb9a3f0f4b91f4acbbc3d5b44d532d,
  0x9eff15e1cc836b89f2a4a0a8a952bd4e3fc3ddf52f1f829435952506faaa4acf28c9d8a2a18ff1ff4b0a2afaec156d529672bc608a5b2b1c408c797a668fb5c9,
  0x67051fe51c6091c9b58d045a9428108fe4d0a819036788540d463fd034b8b3548b88d21ec691c925425024e473379fecfc68add443ed2e1d5411751b14582635,
  0x15328eafa932f4c5335144cd1f0a726e5e8fd6d4a31d
      ]) (by decide +kernel))
      (br 78
       (chk 8 4 2 2 4 15 (p512 [
  0x1afb03031dfb4b95afa286067d25e87c244ae8e97c94998fd1ff4b95afa2ce074107fb3cfb2cd2a3c89581a5daa35cff24ab08c2c95617ea5aa509f8fdf65281,
  0xee2be8972cc091a48dbfca5828d54144b966829f44ce5f252965225eb32cb5d18e97a3e57cac63aa70358aa492a6652e561f6065f5454e4c694796a672b12a5,
  0xa0c7e562cca38193328aaebfc92df60a40d7d14281966988eb470eaff948b915e284ab22c834a58f4714b95a5a9718e8758a545e46963a06024692944aa272b4,
  0x50a4152ec7196142d75192e2ad0f0306725c878198eb1458d725c8fdacff028b5e0a4b90f030c12960ac74f96469a260f4855096633c732156b23696bfc98a8a,
  0x2c43fe5699933495630310e37a060629740d623fe0a1542ba164bc1458d0452ca441cc5ae51c854e4a0a135d30a848b1615faaecad035991b14a828d541
       ]) (by decide +kernel))
       (br 62
        (chk 9 7 4 4 6 18 (p512 [
  0xc90f35d06c73069796b4958842d030f29651d8356ee2be93912aa92c54ba490f3fc87ab72fae8add4d7d89b1c42d4d58a272b648cf0b3409624bd47a9b1e532d,
  0x748fa4a33c0c42caf64897a76c758d24aea764bca0c96924ee06a78796b32487a6c94aa52eb31392a4afab75d2ba54d258e5744acae9652cc75198352c40a8e3,
  0x533c9f0a121d8f2f29e9799e40ebb476b882962af93e3e28ecf11b9787c8199e6396c33d8e834587e9298a9293f59f2f25e82c7d5e33d47106898cf50d3992d,
  0xd760a31c8332498a844592a57a5c7e96a418811854a8a87b508a892b2b524c74bd365213643b5c136c920cf6a758aa414ea3a1623c37a84797e8a93062b2f639,
  0x89714a4b99e8f8a533ebb0581873214a6a52d72ba828623ec834a8951748740a858e9f10325cc75192a10e57d34c72264aa943ba2643a5d924ad49224a8c0c63,
  0x5dff0315d52962575335095d25a76648b1326071f2625769e576261ae070f538c94eca6b3cff0977fabe43c0d0f4da54829298a83ca9c9728c50b5dfaae8b57f,
  0xa62614ac70ae304cfc49a6af18e67a8c63a527fa5e5610e4b94677819132768d9054cd15ada272f1faaea2aff147574c933e5e14a42d2cfd575ff2b07929b1b2,
  0xa34b88ad753153440a947d8f640a5c5298228c8a850f251a254e1626a94a4ad312be64cbd0520b33ae914539ae20d622c50e2955d898ff51a0542c72ba4955d4,
  0xa84812d546d7092b5d0f50936870b11fea551dae0e2ff4da3c47e0a438ee40860c7d46972baa48977f8a31cc9740a9c23c79415161ff2b4ed33518808f32f414,
  0x7712924b054596240858
        ]) (by decide +kernel))
        (br 150
         (chk 7 3 2 1 5 16 (p512 [
  0x2d7480982a886b25c9f2ed265eb30a9952ae91ec74a831d2b2ea54b5b8840b1c2698ea915b0e35d5258e958af8fa5485ad69ab11ae292812a454e5e7fa558f29,
  0x5c954c52b3255244d2b02ece59e988e6449522ea89bfe56d50955755b5392f54d2ba584a9ab5357626a5509532a47928daec70cfa3a262944595f3912aa952c5,
  0x52c7c6bbfc00635bfd2a6bd2d1304a9ab4b44dfe5461e11244d02a52565e2
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 16 (p512 [
  0x7d2b13163d0c52aa5634d0b35358e256c740cb30ffada66a16aa03411fe409335292f2e463a06a56a8ff2567f942c7a197d29f1f5987b2cca522caf54ca52afd,
  0x2b40c81c7dfe0c14be972b15303a390352c95ae539285023ed4323ca38a78f88da9731305ff2b18eb30d251c0c304a322a1246c63a36a591b7fcad031ea054a4,
  0xabe3c85733b1d0340ac45882194a39a8cb18d8a3458d7524c743aa4628539ff2b31e5e9f4292b31c8fcec33e9231d2ba2d1c212813069298cbc8f8d267a1e0d3,
  0x92ea321e62a1c59936b1548d508f7f94e6bd2c29329409922bea485d47cbc5ca8c64c4d4ac7010483509ad8e4b8a4b552935d4e8facc5990f4bcc5dc69a9482b,
  0x13552f0306b7f9036281ea04819651e47d36a35292531cb3206750cb26cb34590645256818c740e52815890f31c1d5aa528a5102d51166bb8c4c315036b94e63,
  0xe1e457994751752e8ff4bc95dc682811024593ec55082194e7944c356266ba2c349022054989a3c4798e4bcd725ecf47d16b32768d8d54a5431ae5659a7c6b90,
  0x50ff5192f598a16383fcc75396701257434aa0463a5659834b1c8e1668122ca31028f1425c98d0a5a845c0d0910f8aa1257d0d2ab11fe4ad0328c959469f6a98,
  0x125a8e220a2b906a1106629650b7108b324bea2b01528795a851304a528d0b49041b395d47e0a5754a22b2b40cb30a12ce2a34a9497a3f05808c719315426869,
  0x29447e0663c1481903314717fa8c454b5508a50c55288f5ac0c34b1c4198a852c830a94b922d745d602419093143d0a352915
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 84
    (br 87
     (br 144
      (chk 8 5 3 3 5 14 (p512 [
  0xca5271509070fb38a842bacc59c7e0a952367d90705194bed3a6a8cb264971326a8f68713a6ac4cb19683d9f6872c61e1ec4e8fa6f3fe0a2647d0964d2752aa7,
  0xed2d89a848fa2e1f652528534bd1f8790743c63a1e4747e5a15d1f82acc4e99a4e63a5289d1667511459a960a20acd38a2483a2687a863e90747d66164a9a747,
  0x9d556b6510771bd318384be0e52d6df655cb4b79ff0522e05395a39f70f083458cd5bdf611641c14fb9589d3e49fa87054a63e41c8fb
      ]) (by decide +kernel))
      (chk 9 5 3 3 4 20 (p512 [
  0x54cb4a4df2d0de1967520ef9b5bece22ac3ecd3969fa45994b34c8309f70b15c50c7c96a2aa70fb53906d3162639aa45c1e1e14eff133012cc2746d38a860a95,
  0x564e93f7fc141067292a962641cff8e8832cca98c28114e711ed0e890ca3ec83cc65a46ca71f22496b9491b20e26c7d1798cb5aa354a73e42c4ee458cb29dfe3,
  0x9598146d61546b6274a64a50543e5e7b898fb2367dc7c7dc3c20c563dc5c3e9a74943962a725a4b52e4c61e43c878cd274425454a9fcb42aed652c960a21ecd1,
  0x1063f14c14d425999c23e8398f57509c4de2cc598c2671dc839c43792e3684b93a8333bec3ba65028709d418833d8ff4c897274658f919d064cbec13d064cc6c,
  0x68fc148fa8f1b12f20c3d17130fb1f7174ad061dc7d4c91343cfd2e28345ac46980d125f2589323143147b25dfa669d44d11b5092e6288e7d1b43ea659225ca1,
  0x38fd8b90f83a750619655a053232c3e9f6405669908219d074ea0cf64e4fb2ae65c554b4149488e11d4265a2f2d1567fc3d2e52cb7a168f8cb314a18bcb4b7a1,
  0xf5330f1422ba3e32c6594b2d43cfa27cab1719fc7c8f98f33167454194547cff4c92547c2663e92cb51b0ca38c748d9fe184a11c65ea29f517050611d45094f3,
  0x3da0d424cb244e96645cf91f27b324659427d4b83daccf932d1622b073fd1b1ab1f41821184a1948711f5322858b2d27e8b9874bcc79c84b93f31205f22cd921,
  0x4546a9163d843166aaa2c
      ]) (by decide +kernel))
     )
     (br 79
      (chk 9 4 2 2 4 16 (p512 [
  0x11968396741d5135c850216c485025c9552d1f69d20a8b0838299a971424d8e25c90a878f8fb0da4e8fa429ff052368f91f9daa27f91ba4c848a9127ca1d4f0f,
  0x9aa11f67e9fea78bcb4339f62b936998928c3051ab2152865c2cc192d99a2b0731c838c297242fb378d50b52acd685cbc65b34668fb41d0e9b1073ed0e7c99aa,
  0x6aa944164a6a9bc4ce0eff03ec9e9728e0e5b44cd25457f9848388eccd1f7fcc423b311dc613e93aa790921294948ff5a906c532c7d99a9724ad106b9f9fa7f9,
  0x65240a8e0e0e28335c89112a519a8163869112c708963a9481068a5d052d4a14e60e6bcfe5e2b268c1487538a128c712ea66a0b2b142989318ecfdfe31c25d8e,
  0x290a15fe1470725cd335cdeb527e2528aa4297b5d0e8f901518a3af84ebe43e95d275f26aa1c8a9aca322a35946fd7da045187d1dc812948719a4094a43a2c29,
  0xcfc3b9f65ca5e0a1f4a30d53a86728c713e9253546136c14fb27e7f8fb98a748537851b4c9290b052aa47e0a7dc6c92c054b210835c871067529f4335328314,
  0xf48703394f1d44a0e156774b88908b8ebfcc70ee30a026d1969724a95a028fc1cde237392144e8db0731d4b0507e9f5464389d82bec4e87729c63947070fb3
      ]) (by decide +kernel))
      (br 83
       (chk 9 4 2 2 5 16 (p512 [
  0x265a4ebfc4c4269cdf21b47b47e9a449671b4a8a393b0712f47d4b4e91d8dce489a3f3b13a184fb51eaa21d433107d30aa64c676a4cb451d49969424ba56430f,
  0x1285a484b3ee623fc81a6c7da1497588449b44d0fa829a2d340c205a637a14689137c8fb98a750e112c73e42258e438fad31543e5176aa0a9d25a69d2431c7b2,
  0x3d912951066992d34e724e8519bce6449f52f1f12e8a846e771d4952d639a21ecb8a061acf6a13460a41d033444749b2e4fb83d465e45431d4d97a0a7d1a2a89,
  0xcf66f51a0620ea33450320e68a068aa549ca628ac84896983e9bcff06f3fcfa4ce3aa32e70329ed31fe1f4953790e89829334e4fd2426d09e89a743993927503,
  0xd2b7d97d54483b5a89bec3da865a484a5a5652e272d3252e10ec910241cc746d316492b296fb4b93e5f1708acb49d3f5f64b4a11fe64bec41d159ca9e12ac93e,
  0xd8a8a11122855183c16421aa8941cb113a3ea5c998e91d192949aa8e92489a535129e98a8489962204c92269535d432b26623b6b98c865aff262a589d2373128,
  0x3631e266d649077d8b323b075347d23683b260a3250534c4b92b5d1aeae93ad129a89a0e5f63a92d2428f0746eb6659f66bc865b2f0649f67b20a898d95d3f47,
  0x10a46d2b4f25a8a9054858e2e54623b579da2657c99abe69a068a9139c9accba7c1c8e92b2564dd7e0e6b8c50b38da267d12a21e
       ]) (by decide +kernel))
       (br 67
        (chk 8 4 2 2 4 15 (p512 [
  0x73ec3ee432f379294e63e0231f52d2e4fb509466f6382335c51864a3e7d275ae5c98e4f09b14e0e6b90735df66f4b815e267d972a10b6558998a89e4da5e1e81,
  0x4c4da8e5e354d78f8d5878b326c83ae4a31aefb1365a98f3f146599af1f20e4bdf68f9ae5313647505275722cc85be5f70f37a5c7da424d8fd3ec41d2e7e1847,
  0x226d5475133f3792d1926d34c8920a648b90ad1d50acc324dea3c4e5e20cb901f9f9fa952163e4c9508b13e53afb1922b93f4b5152252a51d3b1387b1c2b9154,
  0x47e5e13ce6c91164e8969f6753265e22d1b3895552ca58a147ed21f1dc7cbed0a6f0a3c6c6b4cc7ea2a9985b34d6f1ad33a791d23b6d544b6c6cd31133bc2e72,
  0x4a4f947c3f63627e458a34565b598f8fb22eab
        ]) (by decide +kernel))
        (br 135
         (chk 8 3 2 2 5 15 (p512 [
  0x93ec179474553337993074a8ac99325276639f2c1a7ea395e260f69d0ce4718e7f984c189da3ae4fb9093f1f61951220ce69d05b59a0645aac52a0a6aae63e97,
  0x7a621ab3f2764a4c5154fe2e27ecb26ca13442ba166726283a765a334f924a8eb44a1d460a292525674313b0708385bec4d8f641c95621976f25a3fd1661142b,
  0x3241b0a79be96142670df4f06e8e8342c4a86b59cde16290a144ea05f614285898fb15c6725499dfc2ba3615d3d063ec5744aac9
         ]) (by decide +kernel))
         (br 75
          (chk 9 4 2 2 5 18 (p512 [
  0xfeae369425cccd6a1aa66a84d11fe6bb4cfb26650a065cc1499a8ce63ec4f25a5aa945ab24969f6ff8b8753e4d74744087e7fa8c4ccde8192b45dfe51b55131f,
  0xcdf22523eb4d339086b9ff4d3f6065a47d5351d1169f9a6c91fe3e62a7ebec2b6b6a873f948956b9aa7fcb6724b44754545437a8f2183cfcff0fa82c0c8ea0a3,
  0xfb256518474195e26ff107296ff32c4f6489793f4bc875b0ff9fc54fd7d8989f6cb0c94ccd114a7d98e3f83cbc4a92b419297dbfe5b1725ab388aa67073fe564,
  0xb5225364c543079687711df613164d7d4b2ba16b4d907070f7439fcb4a1bec998a84315c2b94341d4220ca12b2713ec144fe56b78aea305acb53668ac63a172,
  0xe8a9a64dccc10c21cae0e999af5f0cb3ec532cc5e51d832cc862258f3f0b31473f8395e4213a5ccfc204fb1f49fa8e7244b1e266f20e62d2b13aa182850c156a,
  0xf9f32d1f610263cfcee4fe6681881d7cb51cd472507d42d69184a396c7466863b24a53d8ce4a4a52d473518d38ec560e24a716b8c734c69d1c8aa0e1de8e4309,
  0x526a8c710e0a770653e8ee1dc7b6392c1ed8e6a9161ecfac90361f4c96589b1dccb6b98e41d7207590962699ab077da049f2f012d427722656475662ce5e0a19,
  0x2d554b5a387e494cb4e513455924e4b92d4d732d03070d785a061153eb5c31c6accc5f07528a32526aa1651c943da8a559ae45c559213a639f42e60e7b18e486,
  0x814cc4e9aa273
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 15 (p512 [
  0xae72399ed0a2ac6f1f6b91ec5335cb30623da7502274a30f6559fe51bec1ec6baacde1571d355ff2d4482bf2b3eca3c6e7e839bc8d842c547b274897faad06c7,
  0xae5090cfa5992b12d52a8c279014844737acc82ae4f629428ca57f92a599dc6f1051ac37accee2947d3f5462cd2a2553b3923a255a6339cc7f9563786b1a2a32,
  0x28df6285132d979dc42a6609b22df2449c41b592349a2852952a46c8b13a3e8ced3136fb1961f2d346ce22964b2d909bc284508d2c94141a65aa5519aa1bc349,
  0x1f47d8fb2d1f2d39091b124570fa7e838c6cd348455aae69a7f3396942ff06b528690da449d468a96b24b56234e431f4a8fd14aa31fa3f636fb142454b355abe,
  0x2809ac34cab96abf3351851cb562ff136458909169587ed33596222c13525404fa40a943e90c52a25472f1f6818a53ec7f9428f9f47fc74528a53e8a544cb546,
  0x8bbec8b1f6418ab3ecd62242ae9
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 77
     (br 83
      (chk 9 5 3 3 4 15 (p512 [
  0xfc0d3a262f941c6893e27cf23599c529fe2ac673fd321a6813fccb034287920c81156f92a2238fa8fc0c7c8ae1f31fb798c81bfcbd91f3fcc65b51f81c852f0f,
  0x5a64ce4214790de528a63ba55a69f8fc6c5c88927cd18fa0e27d020f2d34b49c8da830c67b03cc6da695079698ce7d6083132c7c9a21accf3926251c8e9e60e8,
  0x8aa059e0f2408c35d4e485103158f84152ac1156529fe8581a7c0496090ed315667978852de81a8dfe184818c98aa54b91921bd2a1b8c9204ff51a245556969a,
  0x8abb4d333794a7fc152b212826489915640a54c92527d06b255a65351da08ab4ece4318da4a90e32546898f842aad1532482a8c4705f82941a3a5dff03115408,
  0xd2f252f93fe2a4b496a24fd227392cf2b1054bbe63e950d32254a428679af2b20e112978fccdf24b50941c25b31838a58a9018fb4c41d1f69a8c2949d69bec8f,
  0x4760e6bcac838c91129ca5e3f330d3149969a71d97a2623a9d2944b90b0544e3e415fed125e256d383a2649440a6651b3
      ]) (by decide +kernel))
      (br 135
       (chk 8 3 2 2 4 14 (p512 [
  0x7c845a962144675cc0d1e1bc810cb998ae7ddec5bd31b3be43783668a16b3266a3aff031f213b672ce723e50344c7c204a5a39438fc855647467a8f2140dfe97,
  0xc50514b1d11f82962b31623da8e62d4a145030303c92b595296282c85723e52f1622997b1a28bb89633465f610d2408b1415a2b923e7c91650505474a89bf3a9,
  0x3e67bfc3e54a4a96a1f467598b13e50223f5951c818191f3eccf20c2b2b1259025790838ac54117f19c7196be4a3902588cf6654b211665b5717ca431db78a0a,
  0x51c4a94b2110eb30de2b90e15c8742a74378ae2157213d3a8145b3c359568d8c147c6f15d3314219cde8f08b5296681838f93ecb92cd0e9f2428192140cae50d,
  0xd289a94b12cc5a9a62c4b5a98632cd3b030a52c606b916619cd230f534bc8ecee068b17237a8e83966295a6
       ]) (by decide +kernel))
       (br 79
        (chk 7 3 2 2 4 11 (p512 [
  0x5414828da66ccd03839bc4bc81a031f15da634d9e839f6810f222ab5294c1908ee20a3a9425ab5e06287573387947c6b19c418e233ad4b94584155190cce0eff,
  0x4150681c1c819a6d72171b095698b53063e14ab
        ]) (by decide +kernel))
        (br 127
         (chk 9 7 4 4 5 16 (p512 [
  0x3e064aad4de29452b4cb12844b54a68b5d063449689518a032119282c0c345033c92a47d6d50e0ab9038a7e4f2564281ad44fc9faa32b90a2a81a3eb144d2e8b,
  0x56894b83cc84c940d464cca3075224794bc865a810676b91f35ca38d62959e4cc8ea2b8b6b9338fc85036991f32cd14ac8aa0633a3c50996478ce64b5c8a91e2,
  0x215185b34c3a9bc58992828a56a82b924fa978183bb4d2d28cfb8da544e90125479688478aed3326061f53923e8989d3f4be354ea9522acd84ac7da62c593031,
  0x9dc8fa4235d1f3c9b4588da574bc0c5288393c3bb5e424acd314a5896a2672d3547d82882a5b3380c842dc4c52963154b9333f4224528f65a25cb51bcfa35d3b,
  0xd7305a64bce43e882a5d1b5284bc751b4eccc8289cc6c9752a143386b47e0a64877589425196a1aed311c34e8e6728d1e4ac99c7c4e8fb1d14a294c23e8ea58,
  0x20a44c8425c4bcbd474fe42d31831b
         ]) (by decide +kernel))
         (br 64
          (chk 8 4 2 2 4 18 (p512 [
  0x8cd79fa5c90b4d1b7da1c67a262e4d1b18ab29496b46662c429562a1325161724c9427cc84d72acd16988b8d8a535e0619e4bdec7d1f66b86569a948eae5468f,
  0xce5a23e85cfdf6212ab4fcfb1f27da8d1b0fb036b98b678b915f55b5ccf699dc45823ac4b34b92916259a5e378b12cd2f1be82d76495620eb92ada60d12c4b32,
  0xb90da5890751bec2da3eab4b8a32acb91f27d8614b9ae55ce45c956cb3793c6985ca5cd3839ae1aa5ca5cd75184719e6489723c1ccb35d62572524844e67ef92,
  0x2acd36b8a2a8cb3224cb1f6b98388b2e4239124ea54cd08eb140cbe9712a4e9f27d8fd107658f68fccc33c9a9c8c2d311f96ac441d57324d316c8e9ca8c214c2,
  0xa54a9f2d30953e5a62e5f66f06b255a622d665091555b5c3ee2a85a2699913405a21f6b17c865c24fb0da66c54529f313909331bc94bec9d
          ]) (by decide +kernel))
          (br 71
           (chk 8 4 2 2 5 17 (p512 [
  0x5a394713252972d34ce0f03113969f611305999a619b958eed314a1a47512cde8b1f281a8c459f220a7cc8666519a634e069783c7c528a39c90a14b47819171b,
  0x3252ad4b104d0c54a16a5280e6bcccd315d2e2e4b537c842c4b596a0ab383a2c528a2992b7cac202a568cbdae1bc6496a17d0144d1d42d4af983a8c69852a82b,
  0x57839f6859af63216485258399e35c52a0282cbda33328e295a23b835a0aa51bc778399ed30d61629734e5a14a58a5e0a41480a2b2f42d4720a4cad5ae415131,
  0x10733cd10
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 19 (p512 [
  0xae5a41d93391aa59a8e7c8ea414d51aab3284de649ae4ad56891f2a38b3968f9529920de952cdaeb58f91f11f829a69d28e0a55cc7ca11bc576992964c1e0697,
  0xa667b5cb6aa285accb6a567d9a6518529723bcfd9e6b8cf0952bc1e664ce5f21378fd4cc5c95651a67211aed122cf91214567e2526aa54d169956252a528cd52,
  0x7da5a6b9564152d0370720ad74586d354ab35d2b210a14acd32164f83be54a4a4d71256aaccf96485191544d2b2b3e469abe2162856a51cfdf3074bc7c92f275,
  0xa2b2123a25562d72ce5e1dcb11ec909672f8393315c952432f2f88a9f6b113a1ed6a2d4cf7c85cc1daa4f058be5219f97e8e4bc69a5b6f2ac9fa5a7d9ae55b44,
  0x72935c4ea1d4634c58882c85730735c9786ab4d2a2e4eea507769d1c52a0a22ac135c2e5a651a564241df26f99b3c99858972bf8af2b4cc5cc4d9e3b85cb4480,
  0x62546742c82905324a569c7e3646c951c441c6569cbd1634c45a06389571f1172f999bc84a16243392260a25aa50b99c8c28a83693a82ae52b213e5a63e4951a,
  0x56a5156c9338a32acee2ac808eea50fb3ba54b31fcbc8d956284d32ae722544a5921f96c832ad0f1f202224f2182953454a3256a55c670955a9131f1a638ca60,
  0xee95314459f440d6a5994a6528e52a74455f634c833ee7299c6c699923ecab11b699
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 161
      (br 144
       (chk 9 4 3 2 5 14 (p512 [
  0x2a2a87a9461daf3b8f87ca83532e4d515e638b56b9a27d21e4a95e47e4a2beaa9d202848f921d4135cd1aecb443d15a99012e5aa43df2172734e50994cf68ed3,
  0xaa84a9682cce5e22454d6a7c8c723cd72e54a94c54476a682905948a531c6badce494a0a1af0597d2e7e1aa6b9329d1f42ad3a3e92c2bd2a80a1e81252574b98,
  0xafad9164a5414a84588b5090e564a54eb3d72688fb5f461f06679735120e2957243c561e6b8a131c31c955290243cfb22b7d50b3c2bc9783d6cbdac6d708196a,
  0x8b93d878cf9795d3542729549499a4b592ec1467a3e82cbc44cba41d031d0b1255032950abcaeaaeaa844d5ea12e5aa32df232cb7ca421f7150996f996d1c7c8,
  0x4d740896ab06d5095627aa12ad056a88b20a5d3ed3ab910723c969e99e20d4b9f822ca51d4b427f5941e0a4b63a5d4b8cf20a34ae4306b283a3aa187ad42b6fb,
  0x544fb12e54d1f878c72768ea2c97b59741cc83a3a89cb44ed1d89a4b0f509968120a7da1e9e90f28
       ]) (by decide +kernel))
       (br 159
        (chk 9 3 2 2 4 18 (p512 [
  0xb22b4b8e93d4bd0520b1d1f6af2d65a534f92fe679aa31d5e5a9515cc76561a32d3f42554a5794b959f31594895a5ea125f0f41468d9e4a27c83ab282cae3ed3,
  0x49493f4879af2f3150b09729e6592ec97e96a84ca62e2264a88b59b1c9725a92a5e949c4cb3144565292c5c7f99f2b57d2c4bd4d529f220e41d726b96a8b20f5,
  0x8e475157f88953ca6c9498a4b3911e85cbe1e196cf42c9ca4afd4ad09b391d3f46399e8acbcc56b91522a96b1c6798f2b3fc9596620acf3fd165958e2cd6b2f9,
  0x107290cb8794225d0f85acc2ba661152dc2df7174a94d47452b246096233c14849927e96f47ccf514ff96a5cfb95abc49515bb97d3e5655352f495130a185c75,
  0xc978593312f45a3cb322a92897c2d3efb05e2ba4a23e663eec75f8b8cd1164c529309c4458fb22c893b91f0b116948439167723e17390cf45a16b3639092b339,
  0x1564c94590f2128ba2c5b3887122a4560e8ba2d0f85840a2c4791687c2c849c6c641c972a32b43c1964aa168f87c5e66b52b2b391fa6a529795b41d0f6290743,
  0xcb4b9394588a91ec73553987a542da1e4bc1616a511d6061e4ad0724b0f84a0a43c4f9fb2551487c56924752524afb4167223c8719e85ac6972130594ae421e8,
  0x94a5afd7fac46395b33df69991645cfb31d6b2931523b39878c70b389ce65a23c8ba0e6b92b8fa2c796298756cd12cccb23a8fc4c324a19890996a527dcbc3c8,
  0xa16977d933828a135c839af4f32c5854265c2c4bbf65a1ed1500a7142c2e90b59df43f62a4ea0a5265b6115d455167dd4e1e47423b174799e63c3d292572d262,
  0xcb1ad1f12b45d424c86b97b2463a732d4a445b15050c723e1e8392f0b29e4b85f2b76532ebe04c2da1cad99e8a
        ]) (by decide +kernel))
        (br 153
         (chk 9 4 3 2 5 15 (p512 [
  0x147147c3d6b1709743d39b5860aad072953e4e71e584455aeab56df2414255a65bd2e25d3f0755c285a6cf1424e5414aabc58b5e5625c80a564755f415a62f1f,
  0xcb12938a174b27b5f4090b63b24608974f91625e8131d1e4ac3d5e2e5290f644a0e4c8d27cb143150b4094a2e4c57f9af4b11e18aaf3fd164bb2462afa5ca3a3,
  0x7763d1e25cc711e8390b6b996c929265c3d62314474b165c3d723f4ff315690979fa3a91d2e3f50b2c49547c3d4a5f5472547f92a8f2172b18a858628de82284,
  0x99e83d1cff52e2a2acc71964155660cb61e35c2e4ab68c3e4a4a484a1f2512a25d4a5585296292c2dae43d72c797d247fa5632d2e6386725d9225e1e19c6b92e,
  0xe3eac62a42cd331c96ab3474be4a162ff4bc97a16c72d4638f32b3e63ad714a32682a58a2c256952d0592863da4cf87847c3cd7196f94acc78ed9c678cf2e4bf,
  0x29592b43d1583a7c96a1643d0725d4a5586b4bd072bcab10f4a9f295a0f0b15e83a5642e52715088e90795b4d72c720e97885d3cff256ae92b3ca94b54bc4b58,
  0x83a4b0f47441e1e33d07a3be45b45cc54af839ff2b1f
         ]) (by decide +kernel))
         (br 143
          (chk 6 2 1 1 3 11 (p512 [
  0x52e47720a8ab5d2a6788ab5d3f2b08f4b8972ace225d6662855b0e83db4714f850a1c9da3c2e52a52a4a9f20e59a5da30f192829053992f27cc569abc7ea8317,
  0x47441d4b2d4ec6b8a
          ]) (by decide +kernel))
          (br 87
           (chk 8 4 2 1 4 13 (p512 [
  0x72b22755947a0e3358b6322a5a54d5f5155164a8e90994d2e160fbb1bf54b25e928fbb19faabc2eb632cb3314a8aaf0927b152832b151878b3b1c947eca68f17,
  0x64a1f5d45c2d66c706996662c542c65b1d838cf97a9631dff2b2ae878fd43c95a9660a84e25988ad2d0f629613552f18efb0a12fa9e7308fb9a2ca09f645a1f5,
  0x4bca9c3d0727aa394741e2a898a3a270f929078e883a270b9788792d49529389fafb20e47a2ea64bc324
           ]) (by decide +kernel))
           (br 165
            (chk 7 3 2 2 4 13 (p512 [
  0x9c566242cd11c4532ac63d5f85a5e2f0f34c21638b5e9295a2e7f91508abf6168bb24a4a2a8ecb58e1aec74ad05698d342e12454fb2fe2630b5bd1ec765e1f2f,
  0x11733dfaff0fb12b8ba2635e5aff1928f33dfa85b1c315f28a905a484bb454d14aae9415352a42d3d1c556c7928be9ab0b10b6390f1d55c192c75
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 21 (p512 [
  0xbe172f24a42c9ea5f1d3e48aa4a81ac8c535e4a9670b52a7cae98aff14228616598d514a5994c51dfa47aac7e8e24e91695928a53ed4d5448aa636397a5e1f17,
  0x2e4568e67cada72f0a8a8b291a251d57417e8fb1faff57c9fab8a51f7294743268309b18b3294598e268aad492c64e8e29519a294c9226b2c18ab38cc41668f6,
  0x9d8b3558952ccb95c61641c92a5b514c4e2c725a388cb458e62f6628b6b3a692d8388eb1cff98d261e22ccf1ac4ed1eb922a8eaac1ae3a4b50543e4ad111547b,
  0xab30d3b3a7d2b4992c3c84a268a9152128ad0417ded631c447ac75f648cd454a999f492264f8e35d1150e35b1799f7b217639692d1fb4112d38c1c92cc4478cf,
  0x662294b112a8f44c85acc5352ab91562ad62255415c967530b3858b9348b325c4ba62cd54c85a9556216a9ac505216a54ab4431cb34b8d131d3e14a82962d11f,
  0x920a2cd82166cf23c8741e5ab1282b8852956f9456733d19e1f5a23fce285966205f2978e8a52ccd10b3295aa63be458d2465863bfcab588ab43c743f4a163c5,
  0xa7fdb4cb4f8fb2cccb1a22accb185f2713f52e10ba0a0a42d4ad13147e98ab316347a489f13b4793f072cc8711643887678ab284a563c4c388fda0a165aa0b5,
  0xf99e83465b074ee3a22a67d1e4ad30d31c44e6790b41c8344c631c6ba14b6d33d077c996628aeb3c8f41c63a0aa51f2ab688c71a2fd3156631d071f2a090b66a,
  0x689726bc744598344d1e4f87da3c4f9f7573262a09525ce6b1a3c2c8991335cff9690784896c4d0b559095c9c4949fe2d32ba3ab64a70eb19f24396f28ea6cac,
  0xff4ad09226
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 98
       (br 64
        (chk 9 4 3 2 4 17 (p512 [
  0xcc1d5e454fb27e7ca3c2799a718f94135d0720ed1399154f5073e41c5f2ab2e4af2cd161a242d66344b3c7ad69f15697abc44df259a9c7d8fb29e5a99c5e1e87,
  0xe494b3433a0f394e8f913d96c5c22caf9fc1cff478344f942a5b0f14213d3a51506af53c4c3ee2e266f94fc7cc1da627c8aa84a70ba9d2cc1769a38a243ee2e7,
  0x41c2ada63da9e7b1d4783991e66a845594a8b23a3999a59a029d5784d25f1552ccd14e274a13355e284b6284a532d0745c5c53b465a791568b887a2c89528fd3,
  0x89a992fa264fd8e8d380a74819ae4bcce5062a5365285538a0a64b90a77ca841fe6baac7e99aa1a68b32e4eb2925e66c0469a1e458b943c808c2b5978ff2acb9,
  0xe5f1d1a63251654d3a35c9f5a8aac0e7a45c454fd57d059a7dca454d167f94e399a61169f3fca734e7a2d45256a4e90750ca59b2d1a27c8831aca51426f4587c,
  0x423d0334cba194d714e16b033e51e5d42881a7cd745883a9c9f4e53a52d51142a4c3c479aea596641d5eb514e8b96641cd75a90f27cb535d3a32cd335d4b459a,
  0x103404cd3e53d8fa1f3920e2854e5c656059d053ef92859a22d3f0d72bd564c8d73594ec93365e27cd752c5
        ]) (by decide +kernel))
        (br 66
         (chk 7 3 2 2 1 11 (p512 [
  0x327df247da2226a1368d1292689e46d0da68cbc7c9a31327e1ea70388ee36aadae68966878699a2878daf92cd4e3e4559a68e8d1b5d045a93246ed6fb43d3e87,
  0x40c8f88b28df236aac22e2e5a85c9b60e1aa6d7f9a28f2cc668a35a9663551d9791d21ecd28cde2ac38a92a3335fe9f0a1504d
         ]) (by decide +kernel))
         (br 67
          (chk 7 2 1 1 3 12 (p512 [
  0x64ce967d9662753e13e559927d975461f659abcd74b49f8d9152e6ab142af27d171709d18532542632cd5e174a13247d264398f2d12cd4e458539f6af8b93f0f,
  0x1be5f1d216f946d3f1666492d576129988b8ac1c94a623ec55d062a23664a0c6f192ab998a768889599a35cc99b45132cd171f1066495
          ]) (by decide +kernel))
          (br 68
           (chk 8 3 2 2 3 14 (p512 [
  0x8a7c8f2bc1ce5a8ad26831d1fe1a69f1a7492f99627d0620ccb2127c93940d3f5755869be4c920e4fa2f4d1f283ce55e3544fbfd1f41e1e23d0f41c9f2ad6731,
  0x54a50f43094243cde83ce65a19af9264a38aa7c458a381820d4a37b465a5a82acbe38b44509665596af9478b908330b4455a853e45c9f0ba41e72a1578d11666,
  0xa122e7145abc0a51eb44f9559070e265e7ccd0de519a73f172669a667478c911f4ad398aa1223e0ef92cd5e771ae2860643e824ae725ac9d3346f29612184993,
  0xf92ac9c93a274d665a2c22d4a671f247c71459bc184d11bd16831157c9a2196a531889a94d1838797f88b2d4b93688b2e5668f11b2ad424e94159844e2e83906,
  0x46c
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 20 (p512 [
  0xcfc99b5e3e19a89d1cff20a29427a72f94e9663e51b57a9c82a7e1e2d457852abdf211e1b42cb329d0fa59a27913a7cc4c17d3d3c855a84b557a1e4fa2e2e83,
  0xe2b516a9d0695a8f30f26230b25161950123c4e9463ecd33ba9c539f6b327d327d0794e8a551d3f459337c84e9a6d17f95e29cb334c8b082a848da66a757be45,
  0xaf1964fc5e1e21f3f10f28ca1838a2d2cab8babe268b14628d6a1aa9d3c8d31aa405a69d348d3206b52bce2184b56484e8de5ab2c274771b13f0b8790134c1a4,
  0x83835d57334fc1c4a1185ae4fcb4285016488f5a9574b8b896a3b0b454b893e405671f10150852aaccb2ce960c2a52865b175785297259865a94b94fc1c4be0e,
  0x6959f2ab1463c96b15478f94ac8190382a5aa53b8525a63c9924a62aa5358f91424ecac51cf6b538832e52a50c234d0380966389035ca3cb585b82850a965a9f,
  0xe2648191b7c86f529669d2bc3e59629e3e46e262bc7559d1c7f94e2751b4bc4cb34ce166793355f170e66494b0787a3cb98ab46e02959490de3d96b1d4251b07,
  0x73c8da771a68189d28c8d92c7b538a53b9cc46d4e83966af0796991b7c96627a689e60689d1e3e2bc285464e95f2d0a5519663c932c91f24c8af3d8e24fad62,
  0xb4da2256ab4fbfcf92ccaf8d8a31425194a2953ad122a528ee5390383a7c9da7e8aa66839565796af915eb38e8b38993334d0313a1a2d328cf23da9c859fe173,
  0x28c1e4a35593c733e5031927f8634ea9cb325e3e47383a7e28cc92941b607072bc4cbfc57ace2a264a329452a742960a5ac0c8294a9f0ae53852
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 56
        (br 79
         (chk 8 4 2 2 3 18 (p512 [
  0xb07542cba7ea54458e64a85d538d67d1fa4aa15423041ca847d91b50c2cb95a93d2651d34d0b2b2264d57da0e2154e8723f2115e3e67a1747d3f5425aa561e81,
  0x61579730b509bc20d8233d4234847d2b828d3590d725d07829be16b5051b4d3a449724848595e53becb92888fa9c23ac14ea524cbf4558fa2bd970b9687e9746,
  0x4225d5e156d711d65c3c9f9832d1ae45a56977ebfc3b8893e434d1241a74d51f21a982855595e3ec8314c3baac4ea3afd538973f5723050325c4a9d44289525c,
  0x23d3a44996d51fab90c64790140daaa127e879fa4849f9faa132cb9225aa8584491ef93f450a652b6b0c741439a0d0705139a9d42689f44740d53aab6b91e7d9,
  0x20a8915e8323c5195f0b146fd1a247876808a72bdf22acaf15ef9859fa4ca54
         ]) (by decide +kernel))
         (br 74
          (chk 9 4 2 2 5 18 (p512 [
  0xb33cd35a8a112e50c24929a225e3ea79970b5887ca2e90bed1341c969facb57917524d140c9911b4eca6b98d60f99ea932d4bd25485f651e0e345038fb4d4f0f,
  0xb0c798a12212a77d8fb47c9d32ca1968af35ca7204a394d408971eceaa1948750ff4fd42d54c8ab18eb7a2ea1142b79694fd2b4ed2f2d58bf49e98e509fe698f,
  0x7d8faaf0f2426262d49d94a5c96a0a2d4ab4ba068765880974c925aa6a0482a3645a0e41cd74bac47daac1f4e623b1c47df24fc69d1d33838814b8da65abd1f0,
  0xad4771f6184fb5ab5d2e33c409f6872ac839dc458d74099297588b59dcfb1e43792b40ca51b07796a97170fb1dcab958732d62e8dc7ca5a7e84c4d5e094cfd09,
  0xc7c4b642998b63fe362732125d3f8f9078481bc9692cad1b0994a54282a431f53abc4158e2246390a7db5d561aeab41ccf19eb5458d73ec5c5016bad4c14387d,
  0x59565f6b9334b5074152913294b444ee0a94a732120b035386f33d162ac6d156a733c948f26793d3f3b813e569da3655a9c774fd1e29cd51924e9aaab157294b,
  0x6c97c85f633c679dc214814e8fa6f2590525e99c1c13cc7979aea7c94d6a709657c968db2f2561dc14f9405ae46dfeab2564ae4a564ff9089d4b65226542b509,
  0x771bcff20a67ad67f8de40c84638c74ac97c
          ]) (by decide +kernel))
          (br 83
           (chk 8 4 2 1 4 13 (p512 [
  0x5a36f9259f43049731d023551d16f1ae2e5099e81a053a2528107b408818188194a8467a629908328502b13e89933da2474d522efb0b1819aaa4a2e68c3d0afd,
  0xe6890fb1ac9e39a0c908d68187a743584e944d537a8e1bd0e34835a370343d0940a14639027c8c2485254151b20e82b1df610ac71b47c89981a04d6414c91219,
  0x1ad02a10c24b8ca25d3244be47d90337a8e8d87c9a2631566d448990e42e9bcf2344ae90746d8e689bd062bd1b40d1f23e81ca483a071d4087cbec818
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 19 (p512 [
  0xa3546599efd19e3fccb4ba0e43e2e90c745095625ca18e9aa6d4287b06f5851e4852e5ed17050ea5886f4587dca5a236c2c94a1efd10b4156242d173ac753ab9,
  0x8f85c5c34c69a15f2ab40814cfaaf4ec2056a57c7481ab69f95e7c8eb292568f90ed508f8f9ae7caae42a112e43a0a2425d408774595653443e0e7fc74694156,
  0x44c7af92668da068789d9493f2964bb42f996a3a4b5031edfab125e438d725e16b50e61f65d21d2e1ed6212e4597c1f32d6a9f6af28c8fad50f1927da1e969aa,
  0x54ba3cb41f95e81ad43e4ba25bec3e68e64c3c5896a42898a747ccb68e6489936a3c60862368d781894a4a96d2d0f45bf62e41c750cf668e6d513b290fb28c9d,
  0x44bcab668fa2ada6450866d20a518cf35cee358b143cfd34cab47a0f030b12ad3a1b50a40c873ea1e2ada6f94593152d2908322d624ca3a2649652d3f6483bb3,
  0x50a41aad8e26463851428f94eaac8592eb5368973ed0310e81c2c44d0723c2ebe55ed51f269946639fa1b4c19c8ab2c4e6853b864a1e698b1324d52e8ab4296,
  0x2f0b17f40d02cb5aa3c41d1e4195e518a321cfa253574adaa28d0a09d83abcfb43cd76985190eaf096a3c855892f578b12bd0f0b060abcb1162972cbf47d99a3,
  0x22556439470b34da2081818ee7ca5c81a1d962b655be55e9919a12f3f534cf1f655b2c3ed0f4e905519561cd2f0b589172c49d3f48b57883c0d4d1034c962559,
  0x418d11f4cb1f63e996fd5889708b67c0c90956d35a89742d5e9d20a2d4fa7c9fa25c2fa74c12148e9624392e429f5a2a30cf5a89d698ea45cd3419627e8fa2c4,
  0xab0812ad2981ad4b110afd34c409ae414d10de43df70b448829fad7
           ]) (by decide +kernel))
          )
         )
        )
        (br 64
         (br 135
          (chk 9 5 2 2 6 17 (p512 [
  0x5a9e4220e830f97d8d6a7344ab20e7d96a55ae50e13d3465a8abed1f25e8f881c54893e5569d8c73f636a70fb96c246a89d3ca5a15e5a9f52d275425cc852ad3,
  0x3a83272b90b34ba8e25b597ea76954963e3ec59a2e7da7e9f0b23e8391f4ce2a8491f23eab22cd6282fb9791f06bb8a0c22daa8e956b9276979038f92f838d65,
  0x32c474bd1c2c69aa09aa32e3ab99297f494a49492ae4afb418bfb2d25097abd518b855cb52f25f4ba4863ac72daabec659f64552eb947896b351d0b325df27ea,
  0x61c5519655abd2a504688b25109559a853b391475b4be8a831e5afb25acb0b34bac496831cbe23cb5f6b3a569245455d246a98f4d141525f668a734b46d33156,
  0xa96ace823ec96a2f4149612a109dcfe3a96c7caa94d54c53566c3c0c59a06155733f5093d11d50a5a2ac6b59c4d4a6884f92eb7acc96aaca72bd320c4689672d,
  0x127e67a76832508f529324e8fb14b490c73f4bcb42664a8aa665054d424d53c909504d53286127e89a929796a546aa3aa691345cfb29f4d1f651cfb58cfc29e4,
  0x5bc6b082a7344b927f1514965ccc5469231c8aaa2b5d3c29e9658a0cb7a5e7699c744bd7d32484ac6b25463a2ac668fab
          ]) (by decide +kernel))
          (br 105
           (br 78
            (chk 7 3 2 2 4 11 (p512 [
  0xd1d52a1348fa1437a8d4e20ea73fd0b05a3aa54d63f4579ed0b1d5072915e558973e60227caf2fe5f15f013e8a53e44598ea13450647d014bc4bd2d95c1d4f1d,
  0x15512e4a93f2d1ab0109a4192a2960680880abd4b23e81a554e18e45c1d030af17e0ef950c84819fa202a76a9f31b0f615e2
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 19 (p512 [
  0x793f4be56c708f35b4456e0f2121d7225c9f09f3c835b1e5e1ae0e1e63ea51ae5091e14152d4260d34978187e9e4874f9077ca14838c727e5e40e3e609f54f1d,
  0x463550f071014590e6b3e8a14bc4be7a216b5a48b5808f940532d747c819f22f885d254a57c1d1e0be55a84d13b899294f91f23586b5295ea13450641d2f1ac9,
  0x3f63ea51fa31ca78da12859e8b91425ccf56a11f459aca31a2648af18b47d463d9247a7ea54b596ca49e8723582eb5eda20e35ad602134a316a4cd250116a579,
  0x9569752d1b4044be1280a0e14ed52648728ca5425014ba865b210859790e52c5094ec727c638bad252ba5a9450a82ac92f50476957e91b5642684d52d7d8d835,
  0x863abc9f50899a7f0725747142538cf29d552575fa3b543e92a4adf240dab411aa8fcee7a3e4266b2a50d7285f2a09f44f9723cb54da5844ac242830795a5e9d,
  0x39fa8093f1f50829d4a4fc7da32d2061f4b511b4ce921fa7d9ca94a0939b68fd2945796a7d4a8f94ad06a1272b98a8f94ac9cc7cd196cfc526820a2992554e5a,
  0x2f9e9f6731b25614aa12d4c914d8abed410fd6a94a51a7c539721faa135d414ac0c7eb46720993262b393467b1f276959f28d89f8f84a8da3eb1c9f3e51b3fc8,
  0xbc538a135cb0a94f229495c0cf9358b52e50e6d0d7958a72547ca8d4aa087cabc959f2a74c9f4a68a7cacff4be2a3fd2b4bc97bed4b9e8f92973d146809f235d,
  0x95294f92027c81f25d5352a52d1e7a295fb2b1fa2b695a7a5d3f5921faa74cc
            ]) (by decide +kernel))
           )
           (br 126
            (chk 9 4 3 2 5 19 (p512 [
  0x132c54a2bd2a638b852c8f6383b419f93e970bbd45294b92b53ce6ff5082cdaa648c997c4d2512f89a52cf19e68a571f14a67bfc16653ea7135258e8fc76732d,
  0xff9598b47c8faac7b12f58696fb8ba9c27c27df62b8bb2c9f84a9325d13f4eb2c9fa7e2e4fe3eb34b81f54e99648c7534638a31ed2ca88638f6a712f47daa479,
  0x92f175788dcbd3d4fbec4ad3da09474bdf6ab2564548ad2d92ff15e5192f1f94a8451852c5ccf4bce616628d4f17226cfa58a534451aaa59d2d560f6951f4688,
  0xd332149d2562f414961220653b2431c856494b152172512f6494a928d18f8c97fc4e722763a1f4238b641ae31735c2cca7639af4b06d53c836387331d395388a,
  0x73fe9b4110a2c31714549a0d2cb994aac56d3b1d0c72ad333ec598baac31735e2a326a23ec12e8ad6d92c727cd79fc96822a21ec979e88bd062ac9808fb1622c,
  0x1959292948da9e5eaf11e3e917454202d58ba06a712ed74c8b142b24283170a759c949545562214cd4c84bd6660d053a495094e54a45cb327cc72bc8a96645cd,
  0x232b4ba944ba7e0b9a48ae97194a5478b937a3ea314e534d58d9463054a4f51f1dcde45d1f4fd0613259cfd2e9f24a9c939a6917a085052a43acca7949a55554,
  0x2c51b08529cb163a543554e4a9a266982304790a72b9071758a5c12ed553a6489a2e504599d45d354f231ca29d0a74e8ca1951e0e6a723e36252c73
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 22 (p512 [
  0xeaf146899075c93a45e6615f174fe966accb27e4fd1f0b13e9aa77202a3579154793ea10a52c4ee4f83bc4c872c56665a5e5a47c8f9aeb50a31de2e6b955571d,
  0xb33e65a4e875294fa142b8cb5414aa646693b4b04a90ceea3948458d5a5a64a52969523f1b16a41d1f0c74a9ab3945c8912e25daa5a9765a3ecdaa12ba4bb2d1,
  0x44cba4c82751a847c8b328d1fa291f8dad450946ab039a084cd0549a2956639452ae2a84bed2a25ab3554999f44fa5a21d137d89f294c20eaa1294ee67142284,
  0xceb52128da74c11f692b2c06c394e845daa8dcb4fb1e85d55a8506226c72d44ca74ab24b331671b0c72ad4260c544acee55a362d4a546d6647448b30f908ed5,
  0x7957256696a5d1566a8c73565b13508a52d41a99e7da84da1bc971f64bacd3a3e4c92c444d1750b1c4b9427ca744be4b3315759c6c529324b856cbec750c54fa,
  0x34a33a8a34cefb1731d561dcb50c767a363ba8463a5ca3968b925c2947d18b06b3b1df69f28aaa84c93eb51f6a5599010f2808d595a7e19cca5ab3410c574249,
  0x628aa566594645a94166954b9162e946d520eb596899354639166b116638cb18ea196c4c8189e6a9e455a1cda46cfb2549928c973ea3ca294d214a3949454c83,
  0x564b636871929781dcbdae4392f47c4ce4a8093f41ad49767859a5cc2505728b07797a7e678c7162cf50972a316a2ac8abed4b588142474256255a5ca31394a9,
  0x1f640cd75a9621dd4231d7259cbc5ac7c8e97077378731dcfb6ba3eab0574cd42449825c93a52c730b17d96a2b16c8f9668b91d2e0929ae8fdf68259b3e0631d,
  0x7da148312945cbe839ae8f8599ae5297ccf18e83c4d01508b335d062d4cf44885354b335d2a17572
            ]) (by decide +kernel))
           )
          )
         )
         (br 159
          (br 105
           (chk 9 4 2 1 5 20 (p512 [
  0xf95825c834eb5c771be3e9f1925293146d29495f24551b9092d4556f11e7cc2c7b8389f46e3e29485b549d12a639464f9076f1fb1b13d3f49d4a9464fca656af,
  0xdf2133ca3a0ef95aa1c40eb6999034cd1656c2fa66a5242a8ad636344952164847925d42455aea50f943ad5f61595ab5ccf2165088f22dae4b9f667906a514a6,
  0x81c2c3f6b228c54378f620ea550aab1d5c90514a5ca548b35c40c3ab452a4a643391055ca263e9723683841636c743c7d9421ed1f075c84c942d7083a651e458,
  0x31d314a499ab71d494a3a67210949fe631ee2a90a0e3ed0342cff41cbe18e94c550792a848292a41d05909f6d10508bd33839fe8599e835286a94a4f6430718e,
  0xa4c8de7d35411f052e9aa7fae5467707fa95ae3b90763834515909f25a93248542284992952b070d64866641cfb5ab5c42942c747a0c378f623a5f3e9aa1ecee,
  0xb6b8cf35e3e13c6f24a6092169d2f1bc37dbd8e35d4747d079488f6a99ea51291328f6b8de67ad45086f1b4378d25929e75478d6b995a2c428f64595b1ad1f23,
  0x168d828a951d08552c1656c70dea394a3452131df6456163dc1d728f216b989c90aa5284d62943b2e5731737b479470ed3316d9ea4a8a9465a85f454a4cbe966,
  0x838deb942814b15484f93597d12c733c274899884a8f6421843e8dea327441d3a51c95a250861125359f2a10d6237051aca31db450a1ed030956b89583a856a2,
  0x14b213e4d14a456c6b3fd2a2b90a7c9ec5c8c11bc189e47b2f8d10d6
           ]) (by decide +kernel))
           (br 133
            (chk 9 5 3 3 5 18 (p512 [
  0xd8a8b5ab3053ecfd4568a47d0f46c7ec567210e3c90a13a632c52e14afd51bec9cc165216689a3e83c144e86f1b56a1b45b418a0aa259508e48fa929cbf63ab9,
  0xaa28592338a1254deaf097678b12855ea59481a8eeb38d8a121413ebc988c210e9550996af33c3e489c5d42974786f0895796a9d2948f4fa0ca692b5b60a368f,
  0x508ee8f92f255169789a3c1fa9721d2a4caa221ccd988cd54596184752569729e8fc3c528de8b5088bd2ccf20e8fa1e8ba546abe42852e8b10ed14e84bb3cc91,
  0x8c795887abca38f84e8e445e8e0ea11f622d4a51b4435567958a687a2e57a0e59a5d2a29e4fc5ccf25d9615eafd04b152c8b0763e6e28ba5e28d2a45a84cb075,
  0x52d4de2c59214c67a654a9594a843690e4ad1f27d42294de26497a85924acb328d2e1e48754464d045292eb113252b46920de678a530cc4b11625518c2bc6398,
  0x6c14fd10f3f52b3105d2251f41cc63559a45e972d12d89859abd078fce4968b3b69393f6271d4e82f8ee6393eb38d8c72bc5792e4393f5b2967d92e20ea327c8,
  0xa7ecc4829093f65b13226989fb394a84bc4c28d333792e7ddbe564ad1f2ba95ab7315344bada43c83ade3cc7d2a31d1f89cb496ada898b287c75aa2c442ac26,
  0x362544aa147d4e94a21eb3295a22949765a7c4f8c146c87a3751598255923c93a4facc7da8c8dad4aa890fb7e92d2a872b69054746092e439132d898adc54519,
  0x96a8531a5c3246307e96379f631d2e770563545d414b14a9323ecb525e8e87043becd52755e878b345d2ecb12a17477255625994a28ca51f69d0a537ca59ed12,
  0x2bc1f33c6395e274aa6f15e6392b0f0c12e9924c9622bd4913b132548796f41d299c
            ]) (by decide +kernel))
            (chk 9 3 2 2 5 16 (p512 [
  0xbcff2f9ae8ea3e44d172cc7da7cc76f4b8cb4245994b4918e31ef74f1fe848c7a0c4c8b993251964c52950c769623eb334464a82ac9a3130c73462687c76732d,
  0xfb8db566218e68c4c8acad31193251aaa6c7e721acb347d6b8e9171074b494b893d3694753d394a8974e55e2552f4f8971e5aefb94a844f9a223cff0cb27d334,
  0x99474879bcff4f88facc58becc95789d1f664ac43ba2e6b992b31ff2b52a0c4beba68933a69174ae820b28795d64d944bad64c9934192836c94ff4ce2a132fb0,
  0x4c83398e6aa3a2e63e790ae638c69723699879fe9f10f4a52a3ed0f4c8975c892c4ccb47c1725d4b8974cbecc95893917259a14970de197474a5625cbed3a2e4,
  0xb87acc7728da225c57a1eb335cc947a6446e6260895a2ea52cd2e14ad7518994c55e6896231d1711b98b5484d354129aaf2c61e950de262a53599e14b1746e3e,
  0xd262d17da748b99659860b5cb32a28fa581e562b91dc7d0b147acdf619d172e465a5c1f66258a14819665ca3e1ea514112e8fa62af33c325aa8dc3c87a956611,
  0x2e4214752eac4af17268992a3206428b33192e2c44b8df851aa6
            ]) (by decide +kernel))
           )
          )
          (br 135
           (br 144
            (chk 5 4 2 2 2 10 0x40d1e43a5e8b1f2a0bec256362ae8282c7c5c9514f5492554113a99538a78fa373b (by decide +kernel))
            (br 152
             (chk 8 6 4 3 4 14 (p512 [
  0xed30c7679f64751b4ecae9aafd1827ea0ccb9e95d59d472bab3c742cd34a78cb527330b588aeace65c751b524a79f70ba593d0b1a49a2fb34c7dc1c4bb2e5f51,
  0x4797a9692fd2768f91b7c8a5324f9a491f4ee0646c8fb3ece41c7ca0640cf93c91f358894ed1b68a9c6891d7ca0e7a4b4c9275674f51d31d03344d2aad0e3ee5,
  0x4bb2ca181925638d518219c9712e5d589aa46d034cd644958ea55989e897c754d81a947fa36993541ad2a31d030e50a284833eac54e1fe59a369918e107594a9,
  0x5068e5267649549a58cf46c529934b51ece45d49236b3a7e9eb328e59d47166974a8a0a85071f15f53ec26a973a386122ed54bb2c4b9fe12eb1475562ac53e8e,
  0x334589572d12a97962494f91aa831ca84
             ]) (by decide +kernel))
             (chk 9 5 2 2 6 22 (p512 [
  0x29a2a4a142854a608c1689668b89d4413d69a9c9755a16494fd2167ea553d9c853ac49920a8ea829da0ed313b0b0a5699fa9f07d8ea5da21aaa0897a3cb5f31f,
  0xaafb34c7dc1c4ba9acb978b333d696152d1974132a52ae24b6d2a6cf4a3d5434a3a96d3c22cd10cf68d064a25afb32e92a7c2d6225c509627d09763a9492ad2c,
  0x7ebee9e236a74ec21e9ea4c2e0a46d3b1829dbed0724a8187da84d1306ee46e9afd9e92530a609a257682791f68da3a3069e8729e9c9f70ba597733c67c2ca49,
  0xa09594951d13e83a4a8eb4cc2bf4216a3a6566609a65c9f341688d14b4af13d96a4a9793312a4f9a31b20b3b1ae9e4be0ed353ce4509a24952d66d331078eae4,
  0x241c8da9e934f69cb49692524b5d698c68593d46df213f4f20657592fd598c722e0e25b71576264bc52d3c7db4d8253d2525a4a91dae94f81bf483b4c7da16b9,
  0x4855d25550c6aaa5c47a3858be676fb858bbaae68a55550f94954921d4e68d1d1b4bc6aa5eb5882dacb545c1cb78a134455d7453d4c456b2575a260da4a3d05f,
  0x1d151ee0f331a68399631e5e5ac65a17493e4d38e97755d152923794b1d8985963b49266d342e373b14268a9e6584f90f17344c23ec7da8eb5a67494b8bfd24a,
  0x85a9b254555534d071a313a08a5474d342c3eda67ea835d08edbd831b24a65d2c53682b1a4cbc579faa583eaff4953c304d184a3a22a4bc5d1dbf8b9a7bf5963,
  0x33d491a2d316612afb53e964568e52c58852d56d1524955992e156992c55325d646f3248ba9268d1dfa454d169d042c50baca0aa5889a373d42cd363a2e1f6
             ]) (by decide +kernel))
            )
           )
           (br 139
            (chk 9 4 2 2 5 18 (p512 [
  0x713e57a067d9330b144ea2a3cb4fb509575ca952e08739916d7236818aa0daa4bed1357d2f63a3c2b72d8992d1921cbec418ef5b59abc94a5e3ed1b57d3e970b,
  0xa396a953e31c5998c96c740c46d286829913a5848e255665cac418d5e999462bdf65a92c9498e97a0611d9620c6391e4a4c731d0542c909d31c63accb93188f4,
  0x57e6683236ab0b9ac75944e8efb2363ec830fbac954631f6612568390746d071550996af4784e99a4ad054d18efb25a4ca3aa123a599425c9f6b526225f49544,
  0xc734ca247d81cd7450c565a506520c6b199a36835790346cc718e8d93a8e932af2dea7a3e11f654773c9faaf969f747438c712a35d6a0b34cd92c723d7c28f2d,
  0xe47b2c6096264acc27c9d318429289f0960e93e634aa844cb452f2d13345a3641c8b2ad8e1f63ecab658ab2825068e52a84ee952cc89a0e59a2c7c8a13aa3a28,
  0x77da5c265477d9fe5099246cc22549f12a92a84cb14661529661a2c128e8b14e5888f274ab22d4aa6966c72573313300c979ff6f60a9aa3a58b11622c54a9515,
  0x7e8f29c52a7c2858ec98da661fe28499a0b249f4588f1426a94ac914e8fbed5e8312f5984795e5d32c52a4a23d5665a9c3a82136a859252c52cbd1f27caf23f5,
  0x3347847a94cd59889a84b345abc6096610aa57da7c659ae265666aa9a29c9f10e354b14793ec728c58a92a516250abdf6951734793e7f88f4564a11eb3456520,
  0x518b12649d28df610b152cd5631cb8b0a588c74b3ed4a8f1259e90322c639163f978a78f8854782151f153051fa384790ac735c36bed4a34450652c97fa8429c,
  0x5049d294c90fa598c93ed4e99025e948e54a51b5d928b1f63ecc38a728e967db265ea3a3e8714e
            ]) (by decide +kernel))
            (br 144
             (chk 9 4 2 2 4 18 (p512 [
  0x2bec529391cc8191eb67b14a8b13a9e9415150196aac9595613a9ee25a24fada4ad16992026b94f3b4b90514e99132cf15ea520a4fa5cd50956acf4b1cb6531f,
  0x595d15b5093ad55b495c152d14f3d4c8959af05455479d92f4b4aeb035905cd752dac9fed52069c90740c961569520dfe9915b81d1caec56821e503414a51418,
  0x3d91697892a84ffaeb27074047fc6e5b47105ac8ab294a74144154ad1479062564ea07054e4a51aabed1d2d3133d4a86bc14d5266294d597a9d3e41c2ae8b054,
  0x656b93febe354f9a08979fea52bca725e57cacfa29c50516afc1c92c6c2860614aaac1eba80cad3a35cafa821aaa72d4b92959e6bcad1b3fe7a2935b0a167cac,
  0xb83ccc6aa2a8193356e0a4c90746d034e8c735e3aa73e8a4dcc52a135b15b3ed4a1ab5b3ee0e296127fd742aeb656e0e3449f7d9fe9796cbc7c9aa3e6aa06aa9,
  0xdd65422bf0746cff504829033fd42d54e9071a34935483adaa112b47ae41e51e3550ea78e827d4a7fa2ad741c28c4ba654a5a8bc2651d6b92b458de439ac5757,
  0x4c25b4a54f6728a8a11ed5f330a36095727aab20cfb2beb64797b56c25eb7571325295b46d07ab8abafb5e66ff4ec6aab214ecea62d54a9055a8d5565321ae7,
  0x4e54abda9c272f95454e524c59ab6bc3a066f14181af612aa728c50a76b24752931d1540caba064b1429952b3c12e9ca9eaeb3ab6af2ce5
             ]) (by decide +kernel))
             (br 143
              (chk 9 4 3 2 5 19 (p512 [
  0x320220357968fd99a0a54e2a4b43bb4e36a108b29f1b4b5fab32ce4a4ff4b91b59a0e9f57cac564b1116b32b2a0a02a3ab892a525a91e55d04c98194755e36f9,
  0xfb57cc951c64a852a28caca7b694b5056bb4e365bcc920229c4ba3daa4153228305284d74553e1328ea9cd71ae4b6893d4555947505528a1414d764b4e6614ad,
  0x94d1d5512f4a606c93edfa1461936f536729896fc3b4d578a8d1101aea7220e53d0551272a51ae53b26ded361e5a28c51b24ff35d2d15f3ed05978794167a518,
  0xb5d47a09921ac414bed70d752a5c7706e14a9583a3cab14a4b8ee9f2825bc7d27e5e25305264c92dea14aaa2a71054a531ac945a38a529d5f4ccf5a635d0b1aa,
  0xc24b0352903949038eb4e7255cd714e29d5645a16d3a084eac2a3861266fad307d5760a7e99b5396856ede1563dd6c8b14f3bae82160a52a9eced399b44252a2,
  0x16369569a9c3f44c89581cc497a8f2914a94a62b781beaea7cd9fb3d4eda67d85366212a9d948c11ae2093e7fa9494a667ad311efb8d8b79034e8fa7eb4e8a46,
  0x3a0e9f0772ada685a3c859a642cfd08d2ab5912458d31ae6a93a47c2c8b50869d6c34ee68f41d7259a5c4f482e6c25305b8c6ca0d6c4e8a14054141556294c94,
  0x59c14d328c4a9a64f50552882a2cfd5996251b5c379294be0aa39567ea1c829a60571b1825994b0b13afd6b9054
              ]) (by decide +kernel))
              (br 163
               (chk 9 4 2 1 4 17 (p512 [
  0x622c5a28f6bc951b09296ad73eccb2bd07a4a2b2f858d12574b14a688d1a9a3695c95fa3445265ed342c3343eede649ab5d526165363725a88a09f3153f6532d,
  0xf98da75a689ca483a7614a68b5e364cd1b438a529c84b465e21268a3caf31d0133c639571546e5652c4c44bac48763a3d0714558d5e295a62545295613a4bb1d,
  0x4bd62c7345fa0d77ec2d074e513a0c948aa4a0d74acadf64bd25a08a7a847921d2541c959f31525e46e929d8a75260614ad72be56fd2960c71e54aa18da0f3d0,
  0x6690359cc44ad9a11547b1df63e52b5a86b98e67a546b9f34b133839ae294cf639072128098e6795e9595a84a6a933113252a0ed10d1849f72f69825ea164a62,
  0x8a7cacb14ecff202aacbe2a3fd2f12b264a56b9fed34ee7a14a80b5d2f344a5a5f0b3e6731b1924e5fe6795541e17131534aeb2a08fb0ab81d052b7e8c73f4cb,
  0x14f41ca790e7cb4c6bbf42c5f68395d2073d14d809425369632447a94ab19e999ea55a67ecac539fa858d71fa6b966c92c50b6390195cbc97
               ]) (by decide +kernel))
               (br 127
                (chk 7 3 1 1 4 12 (p512 [
  0x652c55c6d2d4a4adc565e1b49512a41d745298228cab8dd26660f63594625d7b97c560e28ca1254b97d89d30a3e92999a94fb2e427b3352c75076882b23e06d3,
  0x40c9590aa4c7495aaf13149948a19c8a719653c549781b2429d4a44ea605bea31d4ba9c89a36a1282a6a548ea7e572d04aa96b
                ]) (by decide +kernel))
                (br 151
                 (chk 9 5 2 2 6 14 (p512 [
  0xb54d8a9074251594881a12a756e360359564cd2d4e83c0e3b5904d1f5255284bb052a534c718f1541d2553855a9c1d48d9751e3ea550350885b5c9745b2656d3,
  0xd78d84aa94b929c83a145ca76526f68852c6d077d8689fb254c48294e839fb1d2df1510540cd153c6c8aa37391498ea9a8d9aa57e3ca0a0e2baa1848ccaab3d5,
  0xc741e061323ec746b8d225ca74c92c5249ec15ae41d3346d0329e3a42c75216adc1c8529e5226684c1cd72a2a4cb64aa512a41cd752a8214e83a94b98e852a3a,
  0x9933192883d44a14c5594563a4e51b35d1d14a35d07949079ca84306b75121283cc6a61252ae16d729d09133529564150953c6c4297282a0f1da480ed563e8d6,
  0xb528a14288da2c8725ca8a1566c929294a5684a2b416b8af6791d272a5b1caf33c46c55992a75291b13952b1caf33d66475a34996bf498a9a254a7649513546a,
  0xd2949d56464d7d8e29467a9ac720a67a832981850b362b2b252588a129452d4a5be2a3915552e168b1625292b15a5c10c6b59a1c284daa4a15922372b08f0734,
  0x289cb1c4594725969f6d10d120668e0eba2674d94a260ee2ceb6c70b35882168c942c6b22c47325d4b2925215463dfd66c99695b324a696da5b5caf8dd245795,
  0x19331276a5a668a91558a632512e559412b33950c4c438974a60a1932546d0563c0c9990749436a0294a95418
                 ]) (by decide +kernel))
                 (chk 9 4 2 2 6 16 (p512 [
  0xb72d50abc5c8a72bcb5b4a5a0a35293a8f6896998842d2aaf4b82560a8f2b264a85314295341672294429555354ac72662a2823e6fa9d454456932d94ccda707,
  0x42b911e37992b51294762a4e4c755d459688f5352d4a592a32068491557492d467a40d099883ea7b159c8bd93a6aa7b5f55e5aa52624a93a495324554d505392,
  0x2e496a86530508b50841abd8f95ad45195e2d906c9047caede4f82e71e57cacc663a5e662035f1f4fb28494c542e992254892750355cdf3d2f68e9330527a4a9,
  0x12e3ed9e1464aa953e58d1ec79d8b7cb4c115ebdd6c8999a35e92a697294a8b571722baa6cb4ae93e94d5d8eb1a933b8aa9e20d873347cac4292cda55063446f,
  0x63614681c6cb142ea32b0fa7e847a541daac8ea16aaacf1b1f2a59467ecada609d8193f0b5a895a2b1b96ccca4a7228d1db7b0e2bc9f25eb62bc6ac76ae51529,
  0x99f329859157dcec2750b3f60629228e768eb1d452c62a0d3a69fb159487ea16a2c0c4fabea5c54b1929153ed253f65a305310de52a7cb7a3cb3b1e6493194bf,
  0x3a7c10d0b4c5a67e83db4cfd4c60634d8e8f04390ca76984f9a26394914c9528c7614c833252d7ea9e3633cfd2964393a4a9062753f1b20a589925aa3c5fe926,
  0x832acb510585a94d310534e0668a741d55655e167ea529510e4492a2951d7ea9c40c6fad94a21ca2c16162921fa06d35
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

set_option maxHeartbeats 0 in
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 103
   (br 155
    (br 89
     (br 140
      (chk 9 4 3 2 5 17 (p512 [
  0xe41c0875a93d4fa5c24f71fa83cc4a4884d2ca95bd39689fa3dc9b55e031d5185096b3b4ac27c242d4be4da7642542d14c636242d54447e9093f47938b461e8b,
  0xd5a20fa9e93a93c14bd3f5731b23a24487276a5c1c58a751b569212e5aa57440b44c97e8f71533541e230f1018e91d445091265490e4db4501388308bf4f26d1,
  0x12a31574256a184a9a093b5392d20aa0c9d0928ea6d16563543f1dc84a8ca72768994e873dc84a6e4252d2d3f43789f4bc7d5a90950cac82c842f60a425135ac,
  0x4c996cacf7113474a996cd6222827bd249da0a4db45fa194d513a6aad5053244894a6a98482992474c9294c35d04b69a7ea970a5f4a15acc99289b4ae0a6ac9e,
  0x521aa49b47bdc27551939ee858b5a4727485a24b42f4f796a0a6ac4ca9a823de4a5053b9ea5b27157a8aea9c9257b88196d145292d9a9ab1d808a88b54944db4,
  0x7a929a94f95ab683065569054ea8453d132e9135683e9c4ad95ab6b52d8ad2d492a264d69e4754f44d6a3c92744c8329f059596c2bacdd3c89e4c870b007c96b,
  0x94b92130b1264fcac83811c76d1a78814d47135a567fa58fd4745ca0f8b49c25a272b2d6498d195aba9ad3c21d5a14a4a95b0b0d72b238959ad07932182ec9ca,
  0x2dd4d8b101a4829b07b5b1f53253492dd2c3f509a4a529ecec354879d892d85134dc84415020b52848e8296da32b16a4e9065045ac7494c9cfe1
      ]) (by decide +kernel))
      m0_sub_0
     )
     (br 159
      m0_sub_1
      m0_sub_2
     )
    )
    (br 89
     (br 55
      m0_sub_3
      m0_sub_4
     )
     (br 83
      m0_sub_5
      m0_sub_6
     )
    )
   )
   (br 71
    (br 83
     (br 69
      (chk 8 5 2 2 4 15 (p512 [
  0x787ba0a9f18cbe81629215c8a0a6e4be065f5585f0be84a04ab64c3ca79212f8b93ed2b3e4d12b4c5142a49f22e4212b4c51897c56848994e6414a15c98d4b07,
  0x63d5035aa963a48451475030fb344e62fa3a8198d722074f3174127c6887a94e0a8aa437723a5ccdd571f0e64248a9f2f53453e4edaa1cc9d85a97dee82a7ca,
  0xa25c8d203c7331b449b8e217437418a55aa7cc92028c8316ef1907f012fa0480aac455054f9150cc2d4e66322a7a9033dd114158a56a7c64906695291529268a,
  0x1030
      ]) (by decide +kernel))
      (chk 9 5 2 2 6 20 (p512 [
  0xca6ec5484953249ca4e0be79416064f88ec5440a94555a90164bd49ba9e938f590a5e25c3c96a89828574bc15d474bc9d4f1a3310471581ae45ca0268a463eab,
  0x35534814549324ef927e7a46cd140c9327e0a3e449b252a4bc204937cad4b91725ac0c2bad68db266ef513e295a214ad1979ea7b8a52d4c94a8d190c661e4140,
  0x3e58a9f87846c5435a548a846974fb1ad4a57ad47aa6213f050c695528a52bd1a29532c58f91128f0343d731b14a13e81a1c91808a52e49122444ad449a064c5,
  0x2d1529aab51cc9107a98531689f61ea8d6aae63e6b1262b29ea97471925f95854b25f613110f4f4ddeaf9484a78b5254f9b3863255f6a51f2649f657a643d5f6,
  0xd39cac6298c48a123186324c6f528ada56d12046f5ac0c34463a99035a9f6878384e96a34a94a7868d3e1281c1c37a5e909aa64c641bda2b93ee1e254a507aa2,
  0xc695c265e888d32552895266026488292a12ac534a3aa5406320d10de9e9395aa52449396a6f3246495c5a94a14b654e44894a9cd7c6aad64e3546a94ac5152a,
  0x48349ccf512b484e652a555a494a11430f49c49d61295ea80a047a98c90a1e7aa5495a1ea901b5289dcdc9d525f29f13e4154a57c7d6a45487465055cbec4840,
  0x6f146172a9256bf274bc628b54a88354abd2625aa513251324b91ee8fa06324f752e4e6f172324b9348b556df28e83d2d4f96aa4ce7072427aa4a8aa1e4149d5,
  0xad4c54446291d5ac0c7e8069552852522a51114554ab54f8a5275320aeaf1f49124e5aa55931f0ba568a55c9a2174a92058a16aa526451df2af418812bd46255,
  0xa8947012bec5254b912a3244abd62a14a958ce4c1a6be1f92a5f1272e4b526e56a429f848c5244b9808c916a1cc634bd8aa522632f722a4a839
      ]) (by decide +kernel))
     )
     (br 87
      m0_sub_7
      m0_sub_8
     )
    )
    (br 87
     (br 143
      m0_sub_9
      m0_sub_10
     )
     (br 75
      m0_sub_11
      m0_sub_12
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_1 : ClosedState 218 (rootR_1, rootB_1) :=
  (br 155
   (br 159
    (br 154
     (chk 8 4 2 2 5 16 (p512 [
  0x542ca8ade81a7e36b93029891d5c9134f4d74c61225c87daccb908b5c8490cc4a6c5e9644c4dade9f14ad78d8d72b71f1af1b8192132d4b53c5bd12a7a8e5ac1,
  0x291a2a53e65a3a47513b2905b78a5c3cd344e7a43d0b44c50c5e122c26ac856553ccb948b0c8484ca484ad325a896b4943563ea8c3c8bc26823fd0f21f258196,
  0x31485514b95f21e8da0c87c4c4babe8eb458e47dae324a111f51a26655b43ed1310f4f8e6db218b9612c238afb6524251cc44852d8bca43355db0a9b517faa49,
  0xd2eca43c9765889a8505b7c8489abeb28d33449b5bd3e3edaf1b159988d72547943c97509177f83155fa8a52b8cf49528d03030f941551abada3ee426988e8cb,
  0x4f4a8c951347c3ee4a89c245094d68ac32d21e988c727e13171179ea3aa59a63fc9b22c234d37da5d3e142b5
     ]) (by decide +kernel))
     (br 160
      (chk 7 3 2 2 4 15 (p512 [
  0x3496be45e1e3ed1f05994a4ac9564ff416a25bc4296f46db44ca4acd90ac42d702aea3e162acc5c60ab66bb1c69b46662be9b34c5aebf9945e422eab7c86731d,
  0x7c90e15035bc90c5d1a0cb5bea269c84b2ca4b6c96fa5ad2baead443d253fe0a2165cca487c952bb3d3425e1e314cb7f99ecd266849a234517424c740e164c51,
  0x20669a743153a48490a2eb7a0684db5394687fa3446df652b92b2949322
      ]) (by decide +kernel))
      m1_sub_0
     )
    )
    (br 141
     (br 139
      (chk 8 3 2 2 5 14 (p512 [
  0xc9426a90a12a3cc252d529834d206b388540cc93f90363cc4b78ce428c7b2c3e6a1cc0b0fe21e1e952c55216f2a5126098f2f0367f0767da3c56d2144a3546a7,
  0xf6418a140d2aa5b687f04352952a1156519f63f9de569f1312e93a60962242a54c4429935f468850f281a62439f27f62903324e62968494a81d6c508fec112a5,
  0x9a52cac51a9e29eb6a1ca37d91652cb6d3d5f419312e442a06a5479471530142656c71f63c9ae2e4a9418a91f65196a95314b6818ee304cd4f542284b52a4479,
  0x10e5191628c7f2f1825894a519f6294d15b69e7f1561170b1f67f52a9a8f13560a
      ]) (by decide +kernel))
      m1_sub_1
     )
     (br 153
      m1_sub_2
      m1_sub_3
     )
    )
   )
   (br 70
    (br 139
     (br 75
      (chk 9 4 3 2 6 15 (p512 [
  0x48af1a52afb87a9c57a1e4785b226662bc9f13e7e952351a4863fd0f295a20a3409fea9027cb467258f2a519644b254e1445f1930723d0f27cb58596f4fd167d,
  0x5efd149296968fc8454c55f653456e42fb31a2ad3111e57bed03b993c891a4549029d156959f71f8c84b0f21e8cefb163190bec95184aa3c1e4b140a628a8b15,
  0xc2e86485f6534cb3ee328f87ae41a24b25e55d45679586d25596296b1cb4213d8a39fe99cb535326621758d12a55a263e44c9495263cff01d63514d42a32fa59,
  0xa561ed12263fc8f10b47a864f9feb5a08c7107526b72113f2fc55f64cc47ad4fb8f92b32d1310ba1a267fa3c90bee3250c9526a90bec254ba3c93a2ac6392a58,
  0x992528859cd2a1923ca04cd0e2348f69587a3c224957f82a5ff29505353f5f62a4a886aa5968839964e9572d08f4fd0796bec52a7c23a8d02096ab204a929438,
  0x791323c9524d1d422d3a5a8736483ecbaaf27d027113e2acc92d50254a242d499194ba6489f2a49fa05130f0c938a821aaaf4fc9f9089f408ab87a549f
      ]) (by decide +kernel))
      m1_sub_4
     )
     (br 154
      m1_sub_5
      m1_sub_6
     )
    )
    (br 63
     (br 83
      m1_sub_7
      m1_sub_8
     )
     (br 154
      m1_sub_9
      m1_sub_10
     )
    )
   )
  )

private theorem solve_leaf : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H2 := by
  intro c hc108 hc121 hc217 hgap hdisj
  by_contra hno
  rcases hdisj with ⟨hm0_b91, hm0_b93, hm0_b97, hm0_b99, hm0_b101, hm0_b107⟩ | ⟨hm1_b91, hm1_b93, hm1_r97, hm1_r122⟩
  · apply main_closed_0 c hno
    · intro x hx hbx
      rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
    · intro x hx hbx
      rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97 | xb99 | xb101 | xb107
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm0_b91
      · dsimp only at xb93; subst xb93; exact hm0_b93
      · dsimp only at xb97; subst xb97; exact hm0_b97
      · dsimp only at xb99; subst xb99; exact hm0_b99
      · dsimp only at xb101; subst xb101; exact hm0_b101
      · dsimp only at xb107; subst xb107; exact hm0_b107
  · apply main_closed_1 c hno
    · intro x hx hbx
      rcases init_r_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr97 | xr122
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr97; subst xr97; exact hm1_r97
      · dsimp only at xr122; subst xr122; exact hm1_r122
    · intro x hx hbx
      rcases init_b_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm1_b91
      · dsimp only at xb93; subst xb93; exact hm1_b93

end OMA.W315_121_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H2 := OMA.W315_121_R2_H2_R1_H2.solve_leaf
